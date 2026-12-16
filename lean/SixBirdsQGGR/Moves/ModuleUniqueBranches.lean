import SixBirdsQGGR.Moves.ConcreteAffineMoves
import Mathlib.Data.List.Perm.Basic

/-!
P4211 SOURCE-ONLY construction. No compiler/axiom receipt is supplied.

The actual source moduleUniqueB examines the first two SORTED costs. This owner
proves that its acceptance is exactly coverage by P4204's strict all-assignment
minimum branches at the SAME real capacity vector obtained by casting the
actual rational source capacities. A separate generic theorem works directly
on arbitrary real capacity vectors; no rational feasibility surrogate is used.

Every list position is retained. Sorting transports POSITIONS by the actual
List.Perm.idxBij, including repeated values. Ties at the minimum reject; equal
nonminimal values are harmless. The empty and singleton cost lists get exactly
the source Boolean's false/true behavior. No nonempty-M hypothesis is added.

This is only the module-uniqueness bridge. It supplies no full template, source
executor admission, word/inverse, terminal-isomorphism, size-cap or T7 closure.
-/
noncomputable section
open scoped BigOperators

namespace SixBirdsQGGR.Moves.ModuleUniqueBranches
open SixBirdsQGGR.Moves.AffineWordCells
open SixBirdsQGGR.Moves.ConcreteAffineMoves
open SixBirdsQGGR.Moves SourceGraphDecoding

section Lists
variable {α : Type*} [LinearOrder α]

/-- One actual list POSITION, compared strictly to every other position. -/
def StrictAt (xs : List α) (i : Fin xs.length) : Prop :=
  ∀ j : Fin xs.length, j ≠ i → xs.get i < xs.get j

/-- The literal first-two branch used by moduleUniqueB after sorting. -/
def firstGapB : List α → Bool
  | [] => false
  | [_] => true
  | a :: b :: _ => decide (a < b)

def sortedGapB (xs : List α) : Bool := firstGapB (xs.mergeSort (· ≤ ·))

theorem sortedGapB_nil : sortedGapB ([] : List α) = false := by
  simp [sortedGapB, firstGapB]

theorem sortedGapB_singleton (a : α) : sortedGapB [a] = true := by
  simp [sortedGapB, firstGapB]

theorem strictAt_unique {xs : List α} {i j : Fin xs.length}
    (hi : StrictAt xs i) (hj : StrictAt xs j) : i = j := by
  by_contra hne
  exact lt_asymm (hi j (Ne.symm hne)) (hj i hne)

theorem strictAt_rejects_selected_tie {xs : List α} {i j : Fin xs.length}
    (hne : j ≠ i) (he : xs.get i = xs.get j) : ¬ StrictAt xs i := by
  intro h
  have ht := h j hne
  rw [he] at ht
  exact lt_irrefl _ ht

theorem sorted_head_le_get {a : α} {xs : List α}
    (hs : (a :: xs).Pairwise (· ≤ ·)) (i : Fin (a :: xs).length) :
    a ≤ (a :: xs).get i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact le_rfl
  · exact (List.pairwise_cons.mp hs).1 _ (List.get_mem xs j)

/-- For a sorted list, strict minimum exists exactly when first < second,
with no artificial comparison in the singleton case. -/
theorem firstGapB_sorted_iff (xs : List α) (hs : xs.Pairwise (· ≤ ·)) :
    firstGapB xs = true ↔ ∃ i : Fin xs.length, StrictAt xs i := by
  cases xs with
  | nil =>
    constructor
    · intro h
      cases h
    · rintro ⟨i,_⟩
      exact Fin.elim0 i
  | cons a xs =>
    cases xs with
    | nil =>
      constructor
      · intro _
        refine ⟨0, ?_⟩
        intro j hj
        have hzero : j = 0 := by
          apply Fin.ext
          have hj : j.val < 1 := by simpa using j.isLt
          have hz : j.val = 0 := by omega
          simpa using hz
        exact (hj hzero).elim
      · intro _
        rfl
    | cons b tail =>
      constructor
      · intro h
        have hab : a < b := by simpa [firstGapB] using h
        refine ⟨0, ?_⟩
        intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · intro hne
          exact (hne rfl).elim
        · intro _
          have ht : (b :: tail).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hs).2
          have hb := sorted_head_le_get ht k
          exact lt_of_lt_of_le hab hb
      · rintro ⟨i,hi⟩
        have hi0 : i = 0 := by
          by_contra hne
          have hailt : (a :: b :: tail).get i < a := hi 0 (Ne.symm hne)
          have hale := sorted_head_le_get hs i
          exact (not_lt_of_ge hale) hailt
        subst i
        have hab : a < b := by
          simpa using hi ((0 : Fin (b :: tail).length).succ) (Fin.succ_ne_zero _)
        simpa [firstGapB] using hab

end Lists

section PositionPermutation
variable {α : Type*} [LinearOrder α] [BEq α] [LawfulBEq α]

/-- This is the actual occurrence-preserving library bijection. In particular,
equal list entries are never identified by transporting through a set. -/
theorem perm_get {xs ys : List α} (hp : xs.Perm ys) (i : Fin xs.length) :
    ys.get (hp.idxBij i) = xs.get i := by
  simpa only [List.get_eq_getElem] using hp.getElem_idxBij_eq_getElem i

theorem strictAt_perm {xs ys : List α} (hp : xs.Perm ys)
    (i : Fin xs.length) (hi : StrictAt xs i) : StrictAt ys (hp.idxBij i) := by
  intro j hj
  obtain ⟨k,rfl⟩ := hp.idxBij_surjective j
  have hki : k ≠ i := by
    intro h
    exact hj (congrArg hp.idxBij h)
  rw [perm_get hp i, perm_get hp k]
  exact hi k hki

theorem exists_strictAt_perm {xs ys : List α} (hp : xs.Perm ys) :
    (∃ i : Fin xs.length, StrictAt xs i) ↔ ∃ j : Fin ys.length, StrictAt ys j := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨hp.idxBij i,strictAt_perm hp i hi⟩
  · rintro ⟨j,hj⟩
    exact ⟨hp.symm.idxBij j,strictAt_perm hp.symm j hj⟩

/-- Sorting has exactly the source strict-position semantics, for ALL finite
lists, including nil, singleton, repeated costs and repeated minimizers. -/
theorem sortedGapB_iff (xs : List α) :
    sortedGapB xs = true ↔ ∃ i : Fin xs.length, StrictAt xs i := by
  unfold sortedGapB
  rw [firstGapB_sorted_iff _ (List.pairwise_mergeSort' (fun a b : α => a ≤ b) xs)]
  exact exists_strictAt_perm (List.mergeSort_perm xs (· ≤ ·))

theorem sortedGapB_iff_existsUnique (xs : List α) :
    sortedGapB xs = true ↔ ∃! i : Fin xs.length, StrictAt xs i := by
  rw [sortedGapB_iff]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,hi,fun j hj => strictAt_unique hj hi⟩
  · rintro ⟨i,hi,_⟩
    exact ⟨i,hi⟩

end PositionPermutation

/-! Unrestricted REAL-vector bridge. realRowUniqueB is a mathematical Boolean
over real row values, not a claim that the rational Python/source checker
accepts irrational capacities or computes Classical real comparisons. -/
def realRowUniqueB {n k : ℕ} (rows : Fin k → RowVector n) (x : Fin n → ℝ) : Bool :=
  sortedGapB (rowValues rows x)

theorem strictAt_ofFn_iff {α : Type*} [LinearOrder α] {k : ℕ} (value : Fin k → α) :
    (∃ i : Fin (List.ofFn value).length, StrictAt (List.ofFn value) i) ↔
      ∃ i : Fin k, ∀ j : Fin k, j ≠ i → value i < value j := by
  let e : Fin (List.ofFn value).length ≃ Fin k := finCongr (List.length_ofFn)
  have getValue (i : Fin (List.ofFn value).length) :
      (List.ofFn value).get i = value (e i) := by
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    apply congrArg value
    apply Fin.ext
    rfl
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨e i, ?_⟩
    intro j hj
    have hne : e.symm j ≠ i := by
      intro hh
      apply hj
      rw [← hh]
      exact (e.apply_symm_apply j).symm
    have hh := hi (e.symm j) hne
    change (List.ofFn value).get i < (List.ofFn value).get (e.symm j) at hh
    simpa only [getValue, Equiv.apply_symm_apply] using hh
  · rintro ⟨i, hi⟩
    refine ⟨e.symm i, ?_⟩
    intro j hj
    have hne : e j ≠ i := by
      intro hh
      apply hj
      exact e.injective (by rw [hh, Equiv.apply_symm_apply])
    change (List.ofFn value).get (e.symm i) < (List.ofFn value).get j
    simpa only [getValue, Equiv.apply_symm_apply] using hi (e j) hne

theorem realRowUniqueB_iff_branch {n k : ℕ} (rows : Fin k → RowVector n)
    (x : Fin n → ℝ) :
    realRowUniqueB rows x = true ↔
      ∃ chosen : Fin k, Motzkin.RealSolution (strictMinBranch rows chosen) x := by
  dsimp only [realRowUniqueB, rowValues]
  rw [sortedGapB_iff, strictAt_ofFn_iff]
  simp only [strictMinBranch_iff]

theorem branch_unique_same_real {n k : ℕ} (rows : Fin k → RowVector n)
    (x : Fin n → ℝ) {i j : Fin k}
    (hi : Motzkin.RealSolution (strictMinBranch rows i) x)
    (hj : Motzkin.RealSolution (strictMinBranch rows j) x) : i = j := by
  by_contra hne
  have hij := (strictMinBranch_iff rows i x).mp hi j (Ne.symm hne)
  have hji := (strictMinBranch_iff rows j x).mp hj i hne
  exact lt_asymm hij hji

theorem realRowUniqueB_iff_unique_branch {n k : ℕ} (rows : Fin k → RowVector n)
    (x : Fin n → ℝ) :
    realRowUniqueB rows x = true ↔
      ∃! chosen : Fin k, Motzkin.RealSolution (strictMinBranch rows chosen) x := by
  rw [realRowUniqueB_iff_branch]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,hi,fun j hj => branch_unique_same_real rows x hj hi⟩
  · rintro ⟨i,hi,_⟩
    exact ⟨i,hi⟩

/-! Actual source return. The only presentation hypothesis is exact equality of
the source occurrence list with Frame.rows at its rational source weights.
It is not an assumed minimum, uniqueness, admission or iff conclusion. -/
def sourceCostAt (g : Data) (M : List String) (u v : String)
    (j : Fin (moduleAssignments M).length) : ℚ :=
  GraphAcceptance.moduleCost g M u v ((moduleAssignments M).get j)

theorem moduleUniqueB_eq_sortedGapB (g : Data) (M : List String) (u v : String) :
    GraphAcceptance.moduleUniqueB g M u v = sortedGapB (GraphAcceptance.moduleCosts g M u v) := by
  dsimp only [GraphAcceptance.moduleUniqueB, sortedGapB]
  generalize (GraphAcceptance.moduleCosts g M u v).mergeSort (· ≤ ·) = xs
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons b xs => simp [firstGapB]

theorem moduleUniqueB_iff_source_positions (g : Data) (M : List String) (u v : String) :
    GraphAcceptance.moduleUniqueB g M u v = true ↔
      ∃ chosen : Fin (moduleAssignments M).length,
        ∀ j, j ≠ chosen → sourceCostAt g M u v chosen < sourceCostAt g M u v j := by
  have hcosts : GraphAcceptance.moduleCosts g M u v =
      List.ofFn (sourceCostAt g M u v) := by
    dsimp only [GraphAcceptance.moduleCosts, sourceCostAt, moduleAssignments]
    change (GraphAcceptance.subsets M).map (GraphAcceptance.moduleCost g M u v) =
      List.ofFn ((GraphAcceptance.moduleCost g M u v) ∘ (GraphAcceptance.subsets M).get)
    rw [← List.map_ofFn, List.ofFn_get]
  rw [moduleUniqueB_eq_sortedGapB, sortedGapB_iff, hcosts, strictAt_ofFn_iff]

theorem moduleRow_cast_sourceCost {n : ℕ} (f : Frame n) (w : Fin n → ℚ)
    (g : Data) (hg : g.weighted_edges = f.rows w) (M : List String) (u v : String)
    (j : Fin (moduleAssignments M).length) :
    Motzkin.rowValue (moduleRows f M v j) (fun i => (w i : ℝ)) =
      (sourceCostAt g M u v j : ℝ) := by
  change Motzkin.rowValue (moduleRow f M v ((moduleAssignments M).get j))
    (fun i => (w i : ℝ)) = _
  rw [Motzkin.row_cast]
  unfold sourceCostAt
  rw [moduleCost_rows f w g hg]

theorem moduleBranch_iff_source_strict {n : ℕ} (f : Frame n) (w : Fin n → ℚ)
    (g : Data) (hg : g.weighted_edges = f.rows w) (M : List String) (u v : String)
    (chosen : Fin (moduleAssignments M).length) :
    Motzkin.RealSolution (moduleBranch f M v chosen) (fun i => (w i : ℝ)) ↔
      ∀ j, j ≠ chosen → sourceCostAt g M u v chosen < sourceCostAt g M u v j := by
  dsimp only [moduleBranch]
  rw [strictMinBranch_iff]
  simp only [moduleRow_cast_sourceCost f w g hg M u v, Rat.cast_lt]

/-- Exact original moduleUniqueB acceptance iff branch COVERAGE, at the SAME
cast original source point. No search over rational/real witness substitutes. -/
theorem moduleUniqueB_iff_branch {n : ℕ} (f : Frame n) (w : Fin n → ℚ)
    (g : Data) (hg : g.weighted_edges = f.rows w) (M : List String) (u v : String) :
    GraphAcceptance.moduleUniqueB g M u v = true ↔
      ∃ chosen : Fin (moduleAssignments M).length,
        Motzkin.RealSolution (moduleBranch f M v chosen) (fun i => (w i : ℝ)) := by
  rw [moduleUniqueB_iff_source_positions]
  constructor
  · rintro ⟨chosen,hchosen⟩
    exact ⟨chosen,(moduleBranch_iff_source_strict f w g hg M u v chosen).mpr hchosen⟩
  · rintro ⟨chosen,hchosen⟩
    exact ⟨chosen,(moduleBranch_iff_source_strict f w g hg M u v chosen).mp hchosen⟩

theorem moduleUniqueB_iff_unique_branch {n : ℕ} (f : Frame n) (w : Fin n → ℚ)
    (g : Data) (hg : g.weighted_edges = f.rows w) (M : List String) (u v : String) :
    GraphAcceptance.moduleUniqueB g M u v = true ↔
      ∃! chosen : Fin (moduleAssignments M).length,
        Motzkin.RealSolution (moduleBranch f M v chosen) (fun i => (w i : ℝ)) := by
  rw [moduleUniqueB_iff_branch f w g hg M u v]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,hi,fun j hj => branch_unique_same_real (moduleRows f M v) _ hj hi⟩
  · rintro ⟨i,hi,_⟩
    exact ⟨i,hi⟩

/-- Distinct full assignments with the same selected cost are still distinct
competitors, even when their entire row vectors coincide. -/
theorem moduleBranch_rejects_selected_source_tie {n : ℕ} (f : Frame n) (w : Fin n → ℚ)
    (g : Data) (hg : g.weighted_edges = f.rows w) (M : List String) (u v : String)
    (chosen j : Fin (moduleAssignments M).length) (hne : j ≠ chosen)
    (he : sourceCostAt g M u v chosen = sourceCostAt g M u v j) :
    ¬ Motzkin.RealSolution (moduleBranch f M v chosen) (fun i => (w i : ℝ)) := by
  intro h
  have ht := (moduleBranch_iff_source_strict f w g hg M u v chosen).mp h j hne
  rw [he] at ht
  exact lt_irrefl _ ht

theorem moduleBranch_source_value {n : ℕ} (f : Frame n) (w : Fin n → ℚ)
    (g : Data) (hg : g.weighted_edges = f.rows w) (M : List String) (u v : String)
    (chosen : Fin (moduleAssignments M).length)
    (h : Motzkin.RealSolution (moduleBranch f M v chosen) (fun i => (w i : ℝ))) :
    GraphAcceptance.moduleMinimum g M u v = sourceCostAt g M u v chosen := by
  exact moduleMinimum_selected g M u v ((moduleAssignments M).get chosen)
    (List.get_mem _ _) (moduleBranch_source_minimum f w g hg M u v chosen h)

theorem moduleBranch_source_real_value {n : ℕ} (f : Frame n) (w : Fin n → ℚ)
    (g : Data) (hg : g.weighted_edges = f.rows w) (M : List String) (u v : String)
    (chosen : Fin (moduleAssignments M).length)
    (h : Motzkin.RealSolution (moduleBranch f M v chosen) (fun i => (w i : ℝ))) :
    Motzkin.rowValue (moduleRows f M v chosen) (fun i => (w i : ℝ)) =
      (GraphAcceptance.moduleMinimum g M u v : ℝ) := by
  rw [moduleRow_cast_sourceCost f w g hg M u v chosen,
    moduleBranch_source_value f w g hg M u v chosen h]

theorem moduleBranch_source_new_capacity {n : ℕ} (f : Frame n) (w : Fin n → ℚ)
    (g : Data) (hg : g.weighted_edges = f.rows w) (M : List String) (u v : String)
    (chosen : Fin (moduleAssignments M).length)
    (h : Motzkin.RealSolution (moduleBranch f M v chosen) (fun i => (w i : ℝ))) :
    (moduleMap f M v chosen).evalReal (fun i => (w i : ℝ))
      (finSumFinEquiv (Sum.inr 0)) = (GraphAcceptance.moduleMinimum g M u v : ℝ) := by
  dsimp only [moduleMap]
  rw [replaceMap_new]
  exact moduleBranch_source_real_value f w g hg M u v chosen h

/-- Source acceptance supplies a strict branch and the actual source output
capacity, rather than only a uniqueness label. -/
theorem moduleUniqueB_coverage_return {n : ℕ} (f : Frame n) (w : Fin n → ℚ)
    (g : Data) (hg : g.weighted_edges = f.rows w) (M : List String) (u v : String)
    (hu : GraphAcceptance.moduleUniqueB g M u v = true) :
    ∃ chosen : Fin (moduleAssignments M).length,
      Motzkin.RealSolution (moduleBranch f M v chosen) (fun i => (w i : ℝ)) ∧
      GraphAcceptance.moduleMinimum g M u v = sourceCostAt g M u v chosen ∧
      (moduleMap f M v chosen).evalReal (fun i => (w i : ℝ))
        (finSumFinEquiv (Sum.inr 0)) = (GraphAcceptance.moduleMinimum g M u v : ℝ) := by
  obtain ⟨chosen,hchosen⟩ := (moduleUniqueB_iff_branch f w g hg M u v).mp hu
  exact ⟨chosen,hchosen,moduleBranch_source_value f w g hg M u v chosen hchosen,
    moduleBranch_source_new_capacity f w g hg M u v chosen hchosen⟩

/-! Every actual source graph supplies its own occurrence frame and point.
Thus the public actual-source coverage theorem needs no presentation premise. -/
def actualFrame (g : Data) : Frame g.weighted_edges.length where
  left := fun i => (g.weighted_edges.get i).left
  right := fun i => (g.weighted_edges.get i).right
def actualWeights (g : Data) : Fin g.weighted_edges.length → ℚ :=
  fun i => (g.weighted_edges.get i).weight
def actualRealPoint (g : Data) : Fin g.weighted_edges.length → ℝ :=
  fun i => (actualWeights g i : ℝ)

theorem actualFrame_rows (g : Data) : (actualFrame g).rows (actualWeights g) = g.weighted_edges := by
  change List.ofFn (fun i => g.weighted_edges.get i) = g.weighted_edges
  exact List.ofFn_get g.weighted_edges

theorem actual_moduleUniqueB_iff_branch (g : Data) (M : List String) (u v : String) :
    GraphAcceptance.moduleUniqueB g M u v = true ↔
      ∃ chosen : Fin (moduleAssignments M).length,
        Motzkin.RealSolution (moduleBranch (actualFrame g) M v chosen) (actualRealPoint g) := by
  exact moduleUniqueB_iff_branch (actualFrame g) (actualWeights g) g
    (actualFrame_rows g).symm M u v

theorem actual_moduleUniqueB_iff_unique_branch (g : Data) (M : List String) (u v : String) :
    GraphAcceptance.moduleUniqueB g M u v = true ↔
      ∃! chosen : Fin (moduleAssignments M).length,
        Motzkin.RealSolution (moduleBranch (actualFrame g) M v chosen) (actualRealPoint g) := by
  exact moduleUniqueB_iff_unique_branch (actualFrame g) (actualWeights g) g
    (actualFrame_rows g).symm M u v

theorem actual_moduleUniqueB_coverage_return (g : Data) (M : List String) (u v : String)
    (hu : GraphAcceptance.moduleUniqueB g M u v = true) :
    ∃ chosen : Fin (moduleAssignments M).length,
      Motzkin.RealSolution (moduleBranch (actualFrame g) M v chosen) (actualRealPoint g) ∧
      GraphAcceptance.moduleMinimum g M u v = sourceCostAt g M u v chosen ∧
      (moduleMap (actualFrame g) M v chosen).evalReal (actualRealPoint g)
        (finSumFinEquiv (Sum.inr 0)) = (GraphAcceptance.moduleMinimum g M u v : ℝ) := by
  exact moduleUniqueB_coverage_return (actualFrame g) (actualWeights g) g
    (actualFrame_rows g).symm M u v hu

/-! Empty M has one assignment, not an empty cost list. The actual module
dispatcher rejects M=[] by its SEPARATE original structural guard; this Boolean
alone returns true. Our equivalence keeps that exact distinction. -/
theorem moduleUniqueB_empty_interior (g : Data) (u v : String) :
    GraphAcceptance.moduleUniqueB g [] u v = true := by
  dsimp only [GraphAcceptance.moduleUniqueB, GraphAcceptance.moduleCosts, GraphAcceptance.subsets]
  simp

theorem moduleBranch_empty_interior_coverage {n : ℕ} (f : Frame n) (w : Fin n → ℚ)
    (g : Data) (hg : g.weighted_edges = f.rows w) (u v : String) :
    ∃! chosen : Fin (moduleAssignments []).length,
      Motzkin.RealSolution (moduleBranch f [] v chosen) (fun i => (w i : ℝ)) := by
  exact (moduleUniqueB_iff_unique_branch f w g hg [] u v).mp
    (moduleUniqueB_empty_interior g u v)

/-- A tie away from the minimum must remain admissible. -/
theorem higher_tie_control : sortedGapB ([1,2,2] : List ℚ) = true := by
  apply (sortedGapB_iff _).mpr
  refine ⟨0, ?_⟩
  intro j hj
  fin_cases j
  · exact (hj rfl).elim
  · norm_num
  · norm_num

/-- A repeated minimizing occurrence must reject even if its vector is equal. -/
theorem minimum_tie_control : sortedGapB ([1,1,2] : List ℚ) = false := by
  cases h : sortedGapB ([1,1,2] : List ℚ) with
  | false => rfl
  | true =>
    obtain ⟨i, hi⟩ := (sortedGapB_iff _).mp h
    fin_cases i
    · have hh := hi 1 (by decide)
      norm_num at hh
    · have hh := hi 0 (by decide)
      norm_num at hh
    · have hh := hi 0 (by decide)
      norm_num at hh

end SixBirdsQGGR.Moves.ModuleUniqueBranches
