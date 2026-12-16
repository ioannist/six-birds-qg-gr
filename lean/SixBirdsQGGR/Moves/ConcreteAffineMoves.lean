import SixBirdsQGGR.Moves.AffineWordCells
import SixBirdsQGGR.Moves.CommonGraphGuard

/-!
P4204 source construction for a proper component of original T7.CELLS.
All evaluations and branch equivalences below quantify over arbitrary REAL
capacity vectors. Rational source-return lemmas are separate specializations.
No compiler, axiom, executable correspondence or milestone receipt is supplied.

An input edge is an OCCURRENCE, not an unordered normalized edge. Every raw
output occurrence gets an explicit zero-bias rational row. Normalization is a
separate grouped sum, followed by strict-positive retention. Its discarded
branch is <= 0, including zero. Source makeGraph? also rejects self edges.
No theorem states that these equations alone imply move admission, preservation
of native cut values, complete template coverage, terminal isomorphism or caps.
-/
noncomputable section
open scoped BigOperators Classical

namespace SixBirdsQGGR.Moves.ConcreteAffineMoves
open SixBirdsQGGR.Moves.AffineWordCells
open SixBirdsQGGR.Moves SourceGraphDecoding

abbrev RowVector (n : ℕ) := Fin n → ℚ

def unitRow {n : ℕ} (i : Fin n) : RowVector n := fun l => if l = i then 1 else 0
def addRow {n : ℕ} (a b : RowVector n) : RowVector n := fun l => a l + b l
def subRow {n : ℕ} (a b : RowVector n) : RowVector n := fun l => a l - b l
def halfRow {n : ℕ} (a b c : RowVector n) : RowVector n :=
  fun l => (a l + b l - c l) / 2

def linear {n p : ℕ} (rows : Fin p → RowVector n) : Affine n p where
  coeff := rows
  bias := fun _ => 0

def rationalEval {n p : ℕ} (A : Affine n p) (w : Fin n → ℚ) : Fin p → ℚ :=
  fun j => Motzkin.rowValueQ (A.coeff j) w + A.bias j

@[simp] theorem rationalEval_cast {n p : ℕ} (A : Affine n p) (w : Fin n → ℚ)
    (j : Fin p) : (rationalEval A w j : ℝ) = A.evalReal (fun i => (w i : ℝ)) j := by
  simp [rationalEval, Affine.evalReal, Motzkin.row_cast]

@[simp] theorem linear_rationalEval {n p : ℕ} (rows : Fin p → RowVector n)
    (w : Fin n → ℚ) (j : Fin p) :
    rationalEval (linear rows) w j = Motzkin.rowValueQ (rows j) w := by
  simp [rationalEval, linear]

@[simp] theorem unitRow_evalQ {n : ℕ} (i : Fin n) (w : Fin n → ℚ) :
    Motzkin.rowValueQ (unitRow i) w = w i := by
  simp [Motzkin.rowValueQ, unitRow]

@[simp] theorem addRow_evalQ {n : ℕ} (a b : RowVector n) (w : Fin n → ℚ) :
    Motzkin.rowValueQ (addRow a b) w = Motzkin.rowValueQ a w + Motzkin.rowValueQ b w := by
  simp [Motzkin.rowValueQ, addRow, add_mul, Finset.sum_add_distrib]

@[simp] theorem halfRow_evalQ {n : ℕ} (a b c : RowVector n) (w : Fin n → ℚ) :
    Motzkin.rowValueQ (halfRow a b c) w =
      (Motzkin.rowValueQ a w + Motzkin.rowValueQ b w - Motzkin.rowValueQ c w) / 2 := by
  simp only [Motzkin.rowValueQ, halfRow, div_mul_eq_mul_div, add_mul, sub_mul]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]

@[simp] theorem linear_eval {n p : ℕ} (rows : Fin p → RowVector n)
    (x : Fin n → ℝ) (j : Fin p) :
    (linear rows).evalReal x j = Motzkin.rowValue (rows j) x := by
  simp [linear, Affine.evalReal]

@[simp] theorem unitRow_eval {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    Motzkin.rowValue (unitRow i) x = x i := by
  simp only [Motzkin.rowValue, unitRow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

@[simp] theorem addRow_eval {n : ℕ} (a b : RowVector n) (x : Fin n → ℝ) :
    Motzkin.rowValue (addRow a b) x = Motzkin.rowValue a x + Motzkin.rowValue b x := by
  simp [Motzkin.rowValue, addRow, add_mul, Finset.sum_add_distrib]

@[simp] theorem subRow_eval {n : ℕ} (a b : RowVector n) (x : Fin n → ℝ) :
    Motzkin.rowValue (subRow a b) x = Motzkin.rowValue a x - Motzkin.rowValue b x := by
  simp [Motzkin.rowValue, subRow, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem halfRow_eval {n : ℕ} (a b c : RowVector n) (x : Fin n → ℝ) :
    Motzkin.rowValue (halfRow a b c) x =
      (Motzkin.rowValue a x + Motzkin.rowValue b x - Motzkin.rowValue c x) / 2 := by
  simp only [Motzkin.rowValue, halfRow, Rat.cast_div, Rat.cast_sub, Rat.cast_add,
    Rat.cast_ofNat, div_mul_eq_mul_div, add_mul, sub_mul]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- The left block is the declared retained input occurrences, in list order;
the right block consists of the newly derived rows. Retained lists need not be
injective for the algebra; the actual source lists below are filtered finRange.
-/
def replaceMap {n p : ℕ} (keep : List (Fin n)) (new : Fin p → RowVector n) :
    Affine n (keep.length + p) :=
  linear fun j => (finSumFinEquiv.symm j).elim (fun i => unitRow (keep.get i)) new

@[simp] theorem replaceMap_old {n p : ℕ} (keep : List (Fin n))
    (new : Fin p → RowVector n) (x : Fin n → ℝ) (i : Fin keep.length) :
    (replaceMap keep new).evalReal x (finSumFinEquiv (Sum.inl i)) = x (keep.get i) := by
  simp [replaceMap]

@[simp] theorem replaceMap_new {n p : ℕ} (keep : List (Fin n))
    (new : Fin p → RowVector n) (x : Fin n → ℝ) (j : Fin p) :
    (replaceMap keep new).evalReal x (finSumFinEquiv (Sum.inr j)) =
      Motzkin.rowValue (new j) x := by
  simp [replaceMap]

@[simp] theorem replaceMap_oldQ {n p : ℕ} (keep : List (Fin n))
    (new : Fin p → RowVector n) (w : Fin n → ℚ) (i : Fin keep.length) :
    rationalEval (replaceMap keep new) w (finSumFinEquiv (Sum.inl i)) = w (keep.get i) := by
  simp [replaceMap]

@[simp] theorem replaceMap_newQ {n p : ℕ} (keep : List (Fin n))
    (new : Fin p → RowVector n) (w : Fin n → ℚ) (j : Fin p) :
    rationalEval (replaceMap keep new) w (finSumFinEquiv (Sum.inr j)) =
      Motzkin.rowValueQ (new j) w := by
  simp [replaceMap]

/-- Endpoint data fixes structural filters before any capacity is supplied. -/
structure Frame (n : ℕ) where
  left : Fin n → String
  right : Fin n → String

namespace Frame
def rows {n : ℕ} (f : Frame n) (w : Fin n → ℚ) : List Row :=
  List.ofFn fun i => (⟨f.left i, f.right i, w i⟩ : Row)
def outside {n : ℕ} (f : Frame n) (z : String) : List (Fin n) :=
  (List.finRange n).filter fun i => f.left i != z && f.right i != z
def moduleOutside {n : ℕ} (f : Frame n) (M : List String) : List (Fin n) :=
  (List.finRange n).filter fun i => !M.contains (f.left i) && !M.contains (f.right i)
def key {n : ℕ} (f : Frame n) (i : Fin n) : String × String :=
  (min (f.left i) (f.right i), max (f.left i) (f.right i))
def deltaOutside {n : ℕ} (f : Frame n) (u v w : String) : List (Fin n) :=
  (List.finRange n).filter fun i =>
    !(f.key i == (u,v) || f.key i == (u,w) || f.key i == (v,w))
def restrict {n : ℕ} (f : Frame n) (keep : List (Fin n)) : Frame keep.length where
  left := fun i => f.left (keep.get i)
  right := fun i => f.right (keep.get i)
def append {a b : ℕ} (f : Frame a) (g : Frame b) : Frame (a+b) where
  left := fun i => (finSumFinEquiv.symm i).elim f.left g.left
  right := fun i => (finSumFinEquiv.symm i).elim f.right g.right

theorem rows_restrict {n : ℕ} (f : Frame n) (keep : List (Fin n)) (w : Fin n → ℚ) :
    (f.restrict keep).rows (fun j => w (keep.get j)) =
      keep.map (fun i => (⟨f.left i,f.right i,w i⟩ : Row)) := by
  simp only [rows, restrict]
  change List.ofFn ((fun i : Fin n => (⟨f.left i, f.right i, w i⟩ : Row)) ∘ keep.get) = _
  rw [← List.map_ofFn, List.ofFn_get]

theorem rows_append {a b : ℕ} (f : Frame a) (g : Frame b) (w : Fin (a+b) → ℚ) :
    (f.append g).rows w =
      f.rows (fun i => w (finSumFinEquiv (Sum.inl i))) ++
      g.rows (fun j => w (finSumFinEquiv (Sum.inr j))) := by
  unfold rows
  rw [List.ofFn_add]
  have hc (i : Fin a) : i.castLE (Nat.le_add_right a b) = Fin.castAdd b i := rfl
  simp only [hc, append, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

theorem filter_rows {n : ℕ} (f : Frame n) (w : Fin n → ℚ) (P : Row → Bool) :
    (f.rows w).filter P =
      ((List.finRange n).filter (fun i => P ⟨f.left i,f.right i,w i⟩)).map
        (fun i => (⟨f.left i,f.right i,w i⟩ : Row)) := by
  rw [rows, List.ofFn_eq_map, List.filter_map]
  rfl
end Frame

theorem replaceMap_rows {n p : ℕ} (f : Frame n) (keep : List (Fin n))
    (newFrame : Frame p) (new : Fin p → RowVector n) (w : Fin n → ℚ) :
    ((f.restrict keep).append newFrame).rows (rationalEval (replaceMap keep new) w) =
      keep.map (fun i => (⟨f.left i,f.right i,w i⟩ : Row)) ++
      newFrame.rows (fun j => Motzkin.rowValueQ (new j) w) := by
  rw [Frame.rows_append]
  simp only [replaceMap_oldQ, replaceMap_newQ]
  rw [Frame.rows_restrict]

/-! SERIES. The two indices are the actual incident occurrences in their source
order, not two normalized pair keys. Ties satisfy both weak selector branches.
No strict choice is needed for the source min operation.
-/
def seriesChosen {n : ℕ} (i j : Fin n) (second : Bool) : Fin n := if second then j else i
def seriesOther {n : ℕ} (i j : Fin n) (second : Bool) : Fin n := if second then i else j
def seriesMap {n : ℕ} (f : Frame n) (center : String) (i j : Fin n)
    (second : Bool) : Affine n ((f.outside center).length + 1) :=
  replaceMap (f.outside center) (fun _ : Fin 1 => unitRow (seriesChosen i j second))
def otherEndpoint {n : ℕ} (f : Frame n) (center : String) (i : Fin n) : String :=
  if f.left i = center then f.right i else f.left i
def seriesFrame {n : ℕ} (f : Frame n) (center : String) (i j : Fin n) :
    Frame ((f.outside center).length + 1) :=
  (f.restrict (f.outside center)).append
    ⟨fun _ : Fin 1 => otherEndpoint f center i,fun _ : Fin 1 => otherEndpoint f center j⟩

def seriesBranch {n : ℕ} (i j : Fin n) (second : Bool) : Motzkin.Cell n 1 0 0 where
  weakCoeffs := fun _ => subRow (unitRow (seriesChosen i j second))
    (unitRow (seriesOther i j second))
  weakBounds := fun _ => 0
  strictCoeffs := fun k => Fin.elim0 k
  strictBounds := fun k => Fin.elim0 k
  eqCoeffs := fun k => Fin.elim0 k
  eqBounds := fun k => Fin.elim0 k

theorem seriesBranch_iff {n : ℕ} (i j : Fin n) (second : Bool) (x : Fin n → ℝ) :
    Motzkin.RealSolution (seriesBranch i j second) x ↔
      x (seriesChosen i j second) ≤ x (seriesOther i j second) := by
  dsimp only [Motzkin.RealSolution]
  simp [seriesBranch, sub_nonpos, Fin.forall_fin_succ]

theorem seriesMap_new_min {n : ℕ} (f : Frame n) (center : String) (i j : Fin n)
    (second : Bool) (x : Fin n → ℝ)
    (h : Motzkin.RealSolution (seriesBranch i j second) x) :
    (seriesMap f center i j second).evalReal x (finSumFinEquiv (Sum.inr 0)) =
      min (x i) (x j) := by
  have hb := (seriesBranch_iff i j second x).mp h
  cases second
  · have hh : x i ≤ x j := hb
    rw [min_eq_left hh]
    simpa [seriesMap, seriesChosen] using
      (replaceMap_new (f.outside center) (fun _ : Fin 1 => unitRow i) x 0)
  · have hh : x j ≤ x i := hb
    rw [min_eq_right hh]
    simpa [seriesMap, seriesChosen] using
      (replaceMap_new (f.outside center) (fun _ : Fin 1 => unitRow j) x 0)

theorem series_tie_branches {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) (h : x i = x j) :
    Motzkin.RealSolution (seriesBranch i j false) x ∧
      Motzkin.RealSolution (seriesBranch i j true) x := by
  simp [seriesBranch_iff, seriesChosen, seriesOther, h]

theorem series_source_raw_rows {n : ℕ} (f : Frame n) (w : Fin n → ℚ)
    (g : Data) (hg : g.weighted_edges = f.rows w) (center : String) (i j : Fin n)
    (second : Bool) (hb : w (seriesChosen i j second) ≤ w (seriesOther i j second)) :
    (seriesFrame f center i j).rows (rationalEval (seriesMap f center i j second) w) =
      GraphAcceptance.outside g center ++
        [⟨otherEndpoint f center i,otherEndpoint f center j,min (w i) (w j)⟩] := by
  rw [seriesFrame, seriesMap, replaceMap_rows]
  have ho : GraphAcceptance.outside g center =
      (f.outside center).map (fun k => (⟨f.left k,f.right k,w k⟩ : Row)) := by
    dsimp only [GraphAcceptance.outside]
    rw [hg, Frame.filter_rows]
    rfl
  rw [ho]
  cases second <;> simp_all [seriesChosen, seriesOther, Frame.rows, min_eq_left, min_eq_right]

/-! TWO-TERMINAL MODULE. The full assignment alphabet is the ACTUAL source
list GraphAcceptance.subsets M, indexed by its list positions. Distinct full
assignments with identical row vectors are retained and make a strict branch
infeasible. Gateway u is fixed false, v true; the literal source Boolean formula
is used. Legal gateway/interior disjointness is an applicability obligation.
-/
def moduleBits (v : String) (U : List String) (z : String) : Bool := z == v || U.contains z
def moduleRow {n : ℕ} (f : Frame n) (M : List String) (v : String)
    (U : List String) : RowVector n := fun i =>
  if (M.contains (f.left i) || M.contains (f.right i)) &&
      decide (moduleBits v U (f.left i) ≠ moduleBits v U (f.right i)) then 1 else 0
def moduleAssignments (M : List String) := GraphAcceptance.subsets M
def moduleRows {n : ℕ} (f : Frame n) (M : List String) (v : String) :
    Fin (moduleAssignments M).length → RowVector n :=
  fun j => moduleRow f M v ((moduleAssignments M).get j)
def moduleMap {n : ℕ} (f : Frame n) (M : List String) (v : String)
    (chosen : Fin (moduleAssignments M).length) :
    Affine n ((f.moduleOutside M).length + 1) :=
  replaceMap (f.moduleOutside M) (fun _ : Fin 1 => moduleRows f M v chosen)
def moduleFrame {n : ℕ} (f : Frame n) (M : List String) (u v : String) :
    Frame ((f.moduleOutside M).length + 1) :=
  (f.restrict (f.moduleOutside M)).append ⟨fun _ : Fin 1 => u, fun _ : Fin 1 => v⟩

theorem moduleRow_eval {n : ℕ} (f : Frame n) (M : List String) (v : String)
    (U : List String) (x : Fin n → ℝ) :
    Motzkin.rowValue (moduleRow f M v U) x =
      ∑ i, if (M.contains (f.left i) || M.contains (f.right i)) &&
        decide (moduleBits v U (f.left i) ≠ moduleBits v U (f.right i)) then x i else 0 := by
  unfold Motzkin.rowValue moduleRow
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

/-- Generic strict selected-min branch, with the selected row omitted by an
actual subtype equivalence, rather than the impossible extra row 0 < 0. -/
def Others {k : ℕ} (chosen : Fin k) := {j : Fin k // j ≠ chosen}
instance othersFintype {k : ℕ} (chosen : Fin k) : Fintype (Others chosen) := by
  unfold Others
  infer_instance
def strictMinBranch {n k : ℕ} (rows : Fin k → RowVector n) (chosen : Fin k) :
    Motzkin.Cell n 0 (Fintype.card (Others chosen)) 0 where
  weakCoeffs := fun j => Fin.elim0 j
  weakBounds := fun j => Fin.elim0 j
  strictCoeffs := fun j => subRow (rows chosen) (rows (enum (Others chosen) j).val)
  strictBounds := fun _ => 0
  eqCoeffs := fun j => Fin.elim0 j
  eqBounds := fun j => Fin.elim0 j

theorem strictMinBranch_iff {n k : ℕ} (rows : Fin k → RowVector n)
    (chosen : Fin k) (x : Fin n → ℝ) :
    Motzkin.RealSolution (strictMinBranch rows chosen) x ↔
      ∀ j, j ≠ chosen → Motzkin.rowValue (rows chosen) x < Motzkin.rowValue (rows j) x := by
  constructor
  · rintro ⟨_, hs, _⟩ j hj
    have h := hs ((enum (Others chosen)).symm ⟨j,hj⟩)
    simpa [strictMinBranch, sub_lt_zero] using h
  · intro h
    refine ⟨fun j => Fin.elim0 j, ?_, fun j => Fin.elim0 j⟩
    intro j
    have h' := h (enum (Others chosen) j).val (enum (Others chosen) j).property
    simpa [strictMinBranch, sub_lt_zero] using h'

def moduleBranch {n : ℕ} (f : Frame n) (M : List String) (v : String)
    (chosen : Fin (moduleAssignments M).length) :=
  strictMinBranch (moduleRows f M v) chosen

theorem strictMinBranch_rejects_tie {n k : ℕ} (rows : Fin k → RowVector n)
    (chosen j : Fin k) (x : Fin n → ℝ) (hj : j ≠ chosen)
    (he : Motzkin.rowValue (rows chosen) x = Motzkin.rowValue (rows j) x) :
    ¬ Motzkin.RealSolution (strictMinBranch rows chosen) x := by
  intro h
  have ht := (strictMinBranch_iff rows chosen x).mp h j hj
  exact (lt_irrefl _ (he ▸ ht))

def rowValues {n k : ℕ} (rows : Fin k → RowVector n) (x : Fin n → ℝ) : List ℝ :=
  List.ofFn fun j => Motzkin.rowValue (rows j) x
theorem rowValues_ne_nil {n k : ℕ} (rows : Fin k → RowVector n)
    (chosen : Fin k) (x : Fin n → ℝ) : rowValues rows x ≠ [] := by
  have hm : Motzkin.rowValue (rows chosen) x ∈ rowValues rows x := by
    exact List.mem_ofFn.mpr ⟨chosen,rfl⟩
  intro h
  simpa [h] using hm
def realMinimum {n k : ℕ} (rows : Fin k → RowVector n) (chosen : Fin k)
    (x : Fin n → ℝ) : ℝ := (rowValues rows x).min (rowValues_ne_nil rows chosen x)

theorem realMinimum_eq_selected {n k : ℕ} (rows : Fin k → RowVector n)
    (chosen : Fin k) (x : Fin n → ℝ)
    (h : ∀ j, Motzkin.rowValue (rows chosen) x ≤ Motzkin.rowValue (rows j) x) :
    realMinimum rows chosen x = Motzkin.rowValue (rows chosen) x := by
  unfold realMinimum
  apply le_antisymm
  · exact List.min_le_of_mem (List.mem_ofFn.mpr ⟨chosen,rfl⟩)
  · have hm := List.min_mem (rowValues_ne_nil rows chosen x)
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hm
    rw [← hj]
    exact h j

theorem moduleMap_new_min {n : ℕ} (f : Frame n) (M : List String) (v : String)
    (chosen : Fin (moduleAssignments M).length) (x : Fin n → ℝ)
    (h : Motzkin.RealSolution (moduleBranch f M v chosen) x) :
    (moduleMap f M v chosen).evalReal x (finSumFinEquiv (Sum.inr 0)) =
      realMinimum (moduleRows f M v) chosen x := by
  rw [moduleMap, replaceMap_new]
  symm
  apply realMinimum_eq_selected
  intro j
  by_cases hj : j = chosen
  · subst j
    exact le_rfl
  · exact le_of_lt ((strictMinBranch_iff _ chosen x).mp h j hj)

/-! A separate exact rational source specialization. This does not replace
real feasibility. It binds the rows to moduleCost and its sorted source minimum.
-/
theorem sum_map_filter {α : Type*} (xs : List α) (P : α → Bool) (F : α → ℚ) :
    ((xs.filter P).map F).sum = (xs.map (fun a => if P a then F a else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases hp : P a <;> simp [hp, ih]

theorem moduleCost_rows {n : ℕ} (f : Frame n) (w : Fin n → ℚ)
    (g : Data) (hg : g.weighted_edges = f.rows w) (M : List String) (u v : String)
    (U : List String) :
    GraphAcceptance.moduleCost g M u v U =
      Motzkin.rowValueQ (moduleRow f M v U) w := by
  unfold GraphAcceptance.moduleCost GraphAcceptance.moduleRows GraphAcceptance.qrowCost
  rw [hg, sum_map_filter]
  simp only [Frame.rows, List.map_ofFn, List.sum_ofFn, Motzkin.rowValueQ]
  apply Finset.sum_congr rfl
  intro i _
  cases hm : M.contains (f.left i) <;> cases hn : M.contains (f.right i) <;>
    by_cases hb : moduleBits v U (f.left i) ≠ moduleBits v U (f.right i) <;>
    simp [moduleRow, hm, hn, moduleBits] at hb ⊢ <;> simp_all

theorem moduleMinimum_selected (g : Data) (M : List String) (u v : String)
    (U : List String) (hU : U ∈ GraphAcceptance.subsets M)
    (hmin : ∀ V ∈ GraphAcceptance.subsets M,
      GraphAcceptance.moduleCost g M u v U ≤ GraphAcceptance.moduleCost g M u v V) :
    GraphAcceptance.moduleMinimum g M u v = GraphAcceptance.moduleCost g M u v U := by
  dsimp only [GraphAcceptance.moduleMinimum]
  rw [GraphAcceptance.sorted_head_minimum _ (GraphAcceptance.moduleCosts_ne_nil g M u v)]
  apply le_antisymm
  · exact List.min_le_of_mem (List.mem_map.mpr ⟨U,hU,rfl⟩)
  · obtain ⟨V,hV,hval⟩ := List.mem_map.mp
      (List.min_mem (GraphAcceptance.moduleCosts_ne_nil g M u v))
    rw [← hval]
    exact hmin V hV

theorem module_source_raw_rows {n : ℕ} (f : Frame n) (w : Fin n → ℚ)
    (g : Data) (hg : g.weighted_edges = f.rows w) (M : List String) (u v : String)
    (chosen : Fin (moduleAssignments M).length)
    (hmin : ∀ V ∈ GraphAcceptance.subsets M,
      GraphAcceptance.moduleCost g M u v ((moduleAssignments M).get chosen) ≤
        GraphAcceptance.moduleCost g M u v V) :
    (moduleFrame f M u v).rows (rationalEval (moduleMap f M v chosen) w) =
      g.weighted_edges.filter (fun r => !M.contains r.left && !M.contains r.right) ++
        [⟨u,v,GraphAcceptance.moduleMinimum g M u v⟩] := by
  rw [moduleFrame, moduleMap, replaceMap_rows]
  have ho : g.weighted_edges.filter (fun r => !M.contains r.left && !M.contains r.right) =
      (f.moduleOutside M).map (fun k => (⟨f.left k,f.right k,w k⟩ : Row)) := by
    rw [hg, Frame.filter_rows]
    rfl
  rw [ho]
  have hU : (moduleAssignments M).get chosen ∈ GraphAcceptance.subsets M :=
    List.get_mem _ _
  rw [moduleMinimum_selected g M u v _ hU hmin, moduleCost_rows f w g hg]
  simp [Frame.rows, moduleRows]

/-- The source minimum is earned from the strict cell; it is not a supplied
output formula. Weak comparison at the chosen assignment is reflexivity. -/
theorem moduleBranch_source_minimum {n : ℕ} (f : Frame n) (w : Fin n → ℚ)
    (g : Data) (hg : g.weighted_edges = f.rows w) (M : List String) (u v : String)
    (chosen : Fin (moduleAssignments M).length)
    (h : Motzkin.RealSolution (moduleBranch f M v chosen) (fun i => (w i : ℝ))) :
    ∀ V ∈ GraphAcceptance.subsets M,
      GraphAcceptance.moduleCost g M u v ((moduleAssignments M).get chosen) ≤
        GraphAcceptance.moduleCost g M u v V := by
  intro V hV
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hV
  have hweak : Motzkin.rowValue (moduleRows f M v chosen) (fun i => (w i : ℝ)) ≤
      Motzkin.rowValue (moduleRows f M v j) (fun i => (w i : ℝ)) := by
    by_cases he : j = chosen
    · subst j
      exact le_rfl
    · exact le_of_lt ((strictMinBranch_iff _ chosen _).mp h j he)
  have hq : Motzkin.rowValueQ (moduleRows f M v chosen) w ≤
      Motzkin.rowValueQ (moduleRows f M v j) w := by
    simpa only [Motzkin.row_cast, Rat.cast_le] using hweak
  rw [moduleCost_rows f w g hg, moduleCost_rows f w g hg]
  change Motzkin.rowValueQ (moduleRow f M v ((GraphAcceptance.subsets M).get chosen)) w ≤
    Motzkin.rowValueQ (moduleRow f M v ((GraphAcceptance.subsets M).get j)) w at hq
  rw [hj] at hq
  exact hq

theorem module_source_raw_rows_of_branch {n : ℕ} (f : Frame n) (w : Fin n → ℚ)
    (g : Data) (hg : g.weighted_edges = f.rows w) (M : List String) (u v : String)
    (chosen : Fin (moduleAssignments M).length)
    (h : Motzkin.RealSolution (moduleBranch f M v chosen) (fun i => (w i : ℝ))) :
    (moduleFrame f M u v).rows (rationalEval (moduleMap f M v chosen) w) =
      g.weighted_edges.filter (fun r => !M.contains r.left && !M.contains r.right) ++
        [⟨u,v,GraphAcceptance.moduleMinimum g M u v⟩] := by
  exact module_source_raw_rows f w g hg M u v chosen
    (moduleBranch_source_minimum f w g hg M u v chosen h)

/-! ZERO-COLUMN AND INSEPARABLE CONTRACTION. Both have the same actual weight
transformation. Endpoint renaming precedes removal of newly formed loops and
parallel grouping. No positivity assumption and no fresh-name assumption are
required for this algebra. Historical literal collisions are therefore retained.
-/
def mergeName (u v z x : String) : String := if x = u ∨ x = v then z else x
def mergeFrame {n : ℕ} (f : Frame n) (u v z : String) : Frame n where
  left := fun i => mergeName u v z (f.left i)
  right := fun i => mergeName u v z (f.right i)
def contractionKeep {n : ℕ} (f : Frame n) (u v z : String) : List (Fin n) :=
  (List.finRange n).filter fun i =>
    (mergeFrame f u v z).left i != (mergeFrame f u v z).right i
def contractionMap {n : ℕ} (f : Frame n) (u v z : String) :
    Affine n (contractionKeep f u v z).length :=
  linear fun j => unitRow ((contractionKeep f u v z).get j)
def contractionFrame {n : ℕ} (f : Frame n) (u v z : String) :
    Frame (contractionKeep f u v z).length :=
  (mergeFrame f u v z).restrict (contractionKeep f u v z)
def zeroColumnMap {n : ℕ} (f : Frame n) (occurrence : Fin n) (z : String) :=
  contractionMap f (f.left occurrence) (f.right occurrence) z
def inseparableMap {n : ℕ} (f : Frame n) (u v z : String) := contractionMap f u v z

@[simp] theorem contractionMap_eval {n : ℕ} (f : Frame n) (u v z : String)
    (x : Fin n → ℝ) (j : Fin (contractionKeep f u v z).length) :
    (contractionMap f u v z).evalReal x j = x ((contractionKeep f u v z).get j) := by
  simp [contractionMap]

theorem contraction_source_raw_rows {n : ℕ} (f : Frame n) (w : Fin n → ℚ)
    (g : Data) (hg : g.weighted_edges = f.rows w) (u v z : String) :
    (contractionFrame f u v z).rows (rationalEval (contractionMap f u v z) w) =
      (g.weighted_edges.map (fun r =>
        (⟨mergeName u v z r.left,mergeName u v z r.right,r.weight⟩ : Row))).filter
          (fun r => r.left != r.right) := by
  have he : rationalEval (contractionMap f u v z) w =
      fun j => w ((contractionKeep f u v z).get j) := by
    funext j
    simp [contractionMap]
  rw [he, contractionFrame, Frame.rows_restrict]
  rw [hg, Frame.rows, List.ofFn_eq_map, List.map_map, List.filter_map]
  rfl

theorem historical_mergeName (u v x : String) :
    mergeName u v (GraphAcceptance.mergedName u v) x = GraphAcceptance.contractName u v x := rfl
def mergeTerminals (mapping : List (String × String)) (u v z : String) :=
  mapping.map fun p => (p.1, mergeName u v z p.2)
theorem historical_mergeTerminals (g : Data) (u v : String) :
    mergeTerminals g.boundary_nodes u v (GraphAcceptance.mergedName u v) =
      g.boundary_nodes.map (fun p => (p.1, GraphAcceptance.contractName u v p.2)) := rfl

/-- Full declared selected-side family. Zero-column permits terminal endpoints;
inseparable additionally needs the source's ordered, nonterminal/node tests.
Those structural tests do not change this coordinate equality condition. -/
def sameSelectedSides {r : ℕ} (side : Fin r → String → Bool) (u v : String) : Prop :=
  ∀ a, side a u = side a v
def zeroColumnCondition {n r : ℕ} (f : Frame n) (side : Fin r → String → Bool)
    (i : Fin n) : Prop := sameSelectedSides side (f.left i) (f.right i)

/-! DELTA -> STAR. Input indices a,b,c correspond in order to pairs (u,v),
(u,w),(v,w). Filtering removes ALL occurrences with those unordered pair keys;
the actual pairRow? chosen occurrences supply the three selected capacities.
-/
def deltaNew {n : ℕ} (a b c : Fin n) : Fin 3 → RowVector n :=
  ![addRow (unitRow a) (unitRow b), addRow (unitRow a) (unitRow c),
    addRow (unitRow b) (unitRow c)]
def deltaMap {n : ℕ} (f : Frame n) (u v w : String) (a b c : Fin n) :
    Affine n ((f.deltaOutside u v w).length + 3) :=
  replaceMap (f.deltaOutside u v w) (deltaNew a b c)
def deltaFrame {n : ℕ} (f : Frame n) (u v w z : String) :
    Frame ((f.deltaOutside u v w).length + 3) :=
  (f.restrict (f.deltaOutside u v w)).append
    ⟨![u,v,w], fun _ : Fin 3 => z⟩

theorem deltaMap_new {n : ℕ} (f : Frame n) (u v w : String) (a b c : Fin n)
    (x : Fin n → ℝ) :
    (fun j : Fin 3 => (deltaMap f u v w a b c).evalReal x (finSumFinEquiv (Sum.inr j))) =
      ![x a + x b, x a + x c, x b + x c] := by
  funext j
  rw [deltaMap, replaceMap_new]
  fin_cases j <;> simp [deltaNew]

theorem delta_source_raw_rows {n : ℕ} (f : Frame n) (weight : Fin n → ℚ)
    (g : Data) (hg : g.weighted_edges = f.rows weight) (u v w z : String) (a b c : Fin n) :
    (deltaFrame f u v w z).rows (rationalEval (deltaMap f u v w a b c) weight) =
      g.weighted_edges.filter (fun e => !(GraphAcceptance.rowKey e == (u,v) ||
        GraphAcceptance.rowKey e == (u,w) || GraphAcceptance.rowKey e == (v,w))) ++
        [⟨u,z,weight a+weight b⟩,⟨v,z,weight a+weight c⟩,⟨w,z,weight b+weight c⟩] := by
  rw [deltaFrame, deltaMap, replaceMap_rows]
  have ho : g.weighted_edges.filter (fun e => !(GraphAcceptance.rowKey e == (u,v) ||
      GraphAcceptance.rowKey e == (u,w) || GraphAcceptance.rowKey e == (v,w))) =
      (f.deltaOutside u v w).map (fun k => (⟨f.left k,f.right k,weight k⟩ : Row)) := by
    rw [hg, Frame.filter_rows]
    rfl
  rw [ho]
  simp [Frame.rows, deltaNew, List.ofFn_succ]

/-! STAR -> DELTA. The legs a,b,c must be associated to the actual sorted
neighbor order u,v,w. Existing ambient port-pair occurrences are RETAINED by
outside(center), so subsequent grouping adds the half-sums to those capacities.
-/
def starNew {n : ℕ} (a b c : Fin n) : Fin 3 → RowVector n :=
  ![halfRow (unitRow a) (unitRow b) (unitRow c),
    halfRow (unitRow a) (unitRow c) (unitRow b),
    halfRow (unitRow b) (unitRow c) (unitRow a)]
def starMap {n : ℕ} (f : Frame n) (center : String) (a b c : Fin n) :
    Affine n ((f.outside center).length + 3) :=
  replaceMap (f.outside center) (starNew a b c)
def starFrame {n : ℕ} (f : Frame n) (center u v w : String) :
    Frame ((f.outside center).length + 3) :=
  (f.restrict (f.outside center)).append ⟨![u,u,v], ![v,w,w]⟩

theorem starMap_new {n : ℕ} (f : Frame n) (center : String) (a b c : Fin n)
    (x : Fin n → ℝ) :
    (fun j : Fin 3 => (starMap f center a b c).evalReal x (finSumFinEquiv (Sum.inr j))) =
      ![(x a+x b-x c)/2, (x a+x c-x b)/2, (x b+x c-x a)/2] := by
  funext j
  rw [starMap, replaceMap_new]
  fin_cases j <;> simp [starNew]

theorem star_source_raw_rows {n : ℕ} (f : Frame n) (weight : Fin n → ℚ)
    (g : Data) (hg : g.weighted_edges = f.rows weight) (center u v w : String) (a b c : Fin n) :
    (starFrame f center u v w).rows (rationalEval (starMap f center a b c) weight) =
      GraphAcceptance.outside g center ++
        [⟨u,v,(weight a+weight b-weight c)/2⟩,
         ⟨u,w,(weight a+weight c-weight b)/2⟩,
         ⟨v,w,(weight b+weight c-weight a)/2⟩] := by
  rw [starFrame, starMap, replaceMap_rows]
  have ho : GraphAcceptance.outside g center =
      (f.outside center).map (fun k => (⟨f.left k,f.right k,weight k⟩ : Row)) := by
    dsimp only [GraphAcceptance.outside]
    rw [hg, Frame.filter_rows]
    rfl
  rw [ho]
  simp [Frame.rows, starNew, List.ofFn_succ]

def starBranch {n : ℕ} (a b c : Fin n) : Motzkin.Cell n 0 3 0 where
  weakCoeffs := fun j => Fin.elim0 j
  weakBounds := fun j => Fin.elim0 j
  strictCoeffs := fun j l => -(starNew a b c j l)
  strictBounds := fun _ => 0
  eqCoeffs := fun j => Fin.elim0 j
  eqBounds := fun j => Fin.elim0 j

theorem neg_rowValue {n : ℕ} (r : RowVector n) (x : Fin n → ℝ) :
    Motzkin.rowValue (fun l => -r l) x = -Motzkin.rowValue r x := by
  simp [Motzkin.rowValue, neg_mul, Finset.sum_neg_distrib]

theorem starBranch_iff {n : ℕ} (a b c : Fin n) (x : Fin n → ℝ) :
    Motzkin.RealSolution (starBranch a b c) x ↔
      0 < (x a+x b-x c)/2 ∧ 0 < (x a+x c-x b)/2 ∧ 0 < (x b+x c-x a)/2 := by
  dsimp only [Motzkin.RealSolution]
  simp [starBranch, neg_rowValue, starNew, Fin.forall_fin_succ, neg_lt_zero]

theorem starBranch_triangle_iff {n : ℕ} (a b c : Fin n) (x : Fin n → ℝ) :
    Motzkin.RealSolution (starBranch a b c) x ↔
      x c < x a+x b ∧ x b < x a+x c ∧ x a < x b+x c := by
  rw [starBranch_iff]
  constructor <;> rintro ⟨h1,h2,h3⟩ <;> constructor
  all_goals first | linarith | constructor <;> linarith

theorem real_half_recombination (a b c : ℝ) :
    (a+b-c)/2 + (a+c-b)/2 = a ∧
    (a+b-c)/2 + (b+c-a)/2 = b ∧
    (a+c-b)/2 + (b+c-a)/2 = c := by
  constructor
  · ring
  constructor <;> ring

theorem real_delta_star_inverse (a b c : ℝ) :
    ((a+b)+(a+c)-(b+c))/2 = a ∧
    ((a+b)+(b+c)-(a+c))/2 = b ∧
    ((a+c)+(b+c)-(a+b))/2 = c := by
  constructor
  · ring
  constructor <;> ring

/-! GROUPED NORMALIZATION. A declared finite grouping carries endpoint keys,
not assumed sums. All sums are derived from the actual raw affine matrix.
The key list may be the exact source dedup/sort list, but the algebra does not
need sorting, injectivity, surjectivity or positivity hypotheses.
-/
def groupSelector {r p : ℕ} (f : Frame r) (keys : Fin p → String × String) : Affine r p :=
  linear fun j i => if f.key i = keys j then 1 else 0
def grouped {n r p : ℕ} (raw : Affine n r) (f : Frame r)
    (keys : Fin p → String × String) : Affine n p :=
  (groupSelector f keys).comp raw

theorem grouped_coeff {n r p : ℕ} (raw : Affine n r) (f : Frame r)
    (keys : Fin p → String × String) (j : Fin p) (l : Fin n) :
    (grouped raw f keys).coeff j l = ∑ i, if f.key i = keys j then raw.coeff i l else 0 := by
  dsimp only [grouped, groupSelector, Affine.comp, linear]
  simp only [ite_mul, one_mul, zero_mul]

theorem grouped_bias {n r p : ℕ} (raw : Affine n r) (f : Frame r)
    (keys : Fin p → String × String) (j : Fin p) :
    (grouped raw f keys).bias j = ∑ i, if f.key i = keys j then raw.bias i else 0 := by
  dsimp only [grouped, groupSelector, Affine.comp, linear, Motzkin.rowValueQ]
  simp only [ite_mul, one_mul, zero_mul, add_zero]

theorem grouped_eval {n r p : ℕ} (raw : Affine n r) (f : Frame r)
    (keys : Fin p → String × String) (x : Fin n → ℝ) (j : Fin p) :
    (grouped raw f keys).evalReal x j =
      ∑ i, if f.key i = keys j then raw.evalReal x i else 0 := by
  unfold grouped
  rw [Affine.evalReal_comp]
  simp only [groupSelector, linear_eval, Motzkin.rowValue]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f.key i = keys j <;> simp [h]

def positiveBranch {p : ℕ} (retained : Fin p → Bool) : Motzkin.Cell p p p 0 where
  weakCoeffs := fun j => if retained j then (fun _ => 0) else unitRow j
  weakBounds := fun _ => 0
  strictCoeffs := fun j => if retained j then (fun l => -unitRow j l) else (fun _ => 0)
  strictBounds := fun j => if retained j then 0 else 1
  eqCoeffs := fun j => Fin.elim0 j
  eqBounds := fun j => Fin.elim0 j

theorem positiveBranch_iff {p : ℕ} (retained : Fin p → Bool) (y : Fin p → ℝ) :
    Motzkin.RealSolution (positiveBranch retained) y ↔
      ∀ j, if retained j then 0 < y j else y j ≤ 0 := by
  constructor
  · rintro ⟨hw,hs,_⟩ j
    cases hj : retained j
    · simpa [positiveBranch,hj] using hw j
    · simpa [positiveBranch,hj,neg_rowValue] using hs j
  · intro h
    refine ⟨?_,?_,fun j => Fin.elim0 j⟩
    · intro j
      have hj := h j
      cases he : retained j
      · have hh : y j ≤ 0 := by simpa [he] using hj
        simpa [positiveBranch, he] using hh
      · simp [positiveBranch, he, Motzkin.rowValue]
    · intro j
      have hj := h j
      cases he : retained j
      · simp [positiveBranch, he, Motzkin.rowValue]
      · have hh : 0 < y j := by simpa [he] using hj
        simpa [positiveBranch, he, neg_rowValue] using hh

theorem grouped_sign_cell_iff {n r p : ℕ} (raw : Affine n r) (f : Frame r)
    (keys : Fin p → String × String) (retained : Fin p → Bool) (x : Fin n → ℝ) :
    Motzkin.RealSolution (pullback (grouped raw f keys) (positiveBranch retained)) x ↔
      ∀ j, if retained j then
        0 < ∑ i, if f.key i = keys j then raw.evalReal x i else 0
      else (∑ i, if f.key i = keys j then raw.evalReal x i else 0) ≤ 0 := by
  rw [pullback_realSolution_iff, positiveBranch_iff]
  simp only [grouped_eval]

/-- Arbitrary REAL sign coverage, including exact zero and negative sums. -/
theorem grouped_sign_coverage {n r p : ℕ} (raw : Affine n r) (f : Frame r)
    (keys : Fin p → String × String) (x : Fin n → ℝ) :
    ∃ retained : Fin p → Bool,
      Motzkin.RealSolution (pullback (grouped raw f keys) (positiveBranch retained)) x := by
  refine ⟨fun j => decide (0 < (grouped raw f keys).evalReal x j), ?_⟩
  rw [pullback_realSolution_iff, positiveBranch_iff]
  intro j
  by_cases h : 0 < (grouped raw f keys).evalReal x j
  · simp [h]
  · simpa [h] using (le_of_not_gt h)

/-- Compact the retained keys in a declared order. Applied to grouped rows,
this is the actual normalized output capacity map for that sign branch. -/
def retainMap {p : ℕ} (retained : Fin p → Bool) :
    Affine p (((List.finRange p).filter retained).length) :=
  linear fun j => unitRow (((List.finRange p).filter retained).get j)
def normalizedMap {n r p : ℕ} (raw : Affine n r) (f : Frame r)
    (keys : Fin p → String × String) (retained : Fin p → Bool) :=
  (retainMap retained).comp (grouped raw f keys)

theorem normalizedMap_eval {n r p : ℕ} (raw : Affine n r) (f : Frame r)
    (keys : Fin p → String × String) (retained : Fin p → Bool) (x : Fin n → ℝ)
    (j : Fin (((List.finRange p).filter retained).length)) :
    (normalizedMap raw f keys retained).evalReal x j =
      ∑ i, if f.key i = keys (((List.finRange p).filter retained).get j)
        then raw.evalReal x i else 0 := by
  simp [normalizedMap, Affine.evalReal_comp, retainMap, grouped_eval]

/-- Exact rational source grouping at ONE unordered key, before sign filtering.
No rational surrogate is used for any real feasibility assertion above. -/
theorem sumFor_rows {r : ℕ} (f : Frame r) (w : Fin r → ℚ) (p : String × String) :
    GraphAcceptance.sumFor (f.rows w) p = ∑ i, if f.key i = p then w i else 0 := by
  dsimp only [GraphAcceptance.sumFor]
  rw [Frame.rows, List.map_ofFn, List.sum_ofFn]
  rfl

def sourceKeys {r : ℕ} (f : Frame r) : List (String × String) :=
  ((List.ofFn f.key).dedup.mergeSort GraphAcceptance.pairLe)

theorem normalizeRows_explicit {r : ℕ} (f : Frame r) (w : Fin r → ℚ) :
    GraphAcceptance.normalizeRows (f.rows w) = (sourceKeys f).filterMap (fun p =>
      let q := ∑ i, if f.key i = p then w i else 0
      if 0 < q then some (⟨p.1,p.2,q⟩ : Row) else none) := by
  have hk : (f.rows w).map GraphAcceptance.rowKey = List.ofFn f.key := by
    rw [Frame.rows, List.map_ofFn]
    rfl
  unfold GraphAcceptance.normalizeRows
  rw [hk]
  change (sourceKeys f).filterMap _ = _
  apply congrArg (fun F : (String × String) → Option Row => (sourceKeys f).filterMap F)
  funext p
  rw [sumFor_rows]

/-! GLOBAL EQUATIONS. Every concrete map above is an Affine value and so plugs
directly into glue/graphCell/pathCell of P4183. This standalone equation cell
exposes the same actual coefficient and bias equations at ONE shared real x.
The branch cells can be pulled to the input-stage affine coordinates and stacked
by the existing interface. No output equation is a record field.
-/
def moveEquations {N n p : ℕ} (A : Affine n p) (input : Affine N n)
    (output : Affine N p) :=
  equationCell (fun _ : Unit => output) (fun _ : Unit => A.comp input)

theorem moveEquations_iff {N n p : ℕ} (A : Affine n p) (input : Affine N n)
    (output : Affine N p) (x : Fin N → ℝ) :
    Motzkin.RealSolution (moveEquations A input output) x ↔
      output.evalReal x = A.evalReal (input.evalReal x) := by
  simp [moveEquations, equationCell_realSolution_iff, Affine.evalReal_comp]

def branchAndMove {N n p m k e : ℕ} (A : Affine n p) (B : Motzkin.Cell n m k e)
    (input : Affine N n) (output : Affine N p) :=
  appendEqualities (pullback input B) (moveEquations A input output)

theorem branchAndMove_iff {N n p m k e : ℕ} (A : Affine n p)
    (B : Motzkin.Cell n m k e) (input : Affine N n) (output : Affine N p)
    (x : Fin N → ℝ) :
    Motzkin.RealSolution (branchAndMove A B input output) x ↔
      Motzkin.RealSolution B (input.evalReal x) ∧
      output.evalReal x = A.evalReal (input.evalReal x) := by
  simp only [branchAndMove, appendEqualities_realSolution_iff,
    pullback_realSolution_iff, moveEquations_iff]

theorem series_global_return {N n : ℕ} (f : Frame n) (center : String)
    (i j : Fin n) (second : Bool) (input : Affine N n)
    (output : Affine N ((f.outside center).length + 1)) (x : Fin N → ℝ)
    (h : Motzkin.RealSolution
      (branchAndMove (seriesMap f center i j second) (seriesBranch i j second) input output) x) :
    output.evalReal x (finSumFinEquiv (Sum.inr 0)) =
      min (input.evalReal x i) (input.evalReal x j) := by
  obtain ⟨hb,he⟩ := (branchAndMove_iff _ _ input output x).mp h
  rw [he]
  exact seriesMap_new_min f center i j second (input.evalReal x) hb

theorem module_global_return {N n : ℕ} (f : Frame n) (M : List String) (v : String)
    (chosen : Fin (moduleAssignments M).length) (input : Affine N n)
    (output : Affine N ((f.moduleOutside M).length + 1)) (x : Fin N → ℝ)
    (h : Motzkin.RealSolution
      (branchAndMove (moduleMap f M v chosen) (moduleBranch f M v chosen) input output) x) :
    output.evalReal x (finSumFinEquiv (Sum.inr 0)) =
      realMinimum (moduleRows f M v) chosen (input.evalReal x) := by
  obtain ⟨hb,he⟩ := (branchAndMove_iff _ _ input output x).mp h
  rw [he]
  exact moduleMap_new_min f M v chosen (input.evalReal x) hb

end SixBirdsQGGR.Moves.ConcreteAffineMoves
