import SixBirdsQGGR.Moves.AffineWordCells
import SixBirdsQGGR.Moves.FreshEquivariantGenerators

/-!
P4232 SOURCE ONLY. Native preservation rows, separate from move equations.
All equations/chambers use the SAME arbitrary real global vector. No minCut,
uniqueness, acceptance or feasibility law is supplied as a data-record field.
Generic region comparisons are explicit finite index pairs. Completeness for
every proper query with common ordered labels is earned in the source owner.
-/
noncomputable section
open scoped BigOperators Classical

namespace SixBirdsQGGR.Moves.NativeFingerprintCells
open SixBirdsQGGR
open SixBirdsQGGR.Moves.AffineWordCells

universe u v w

def cutCostMap {V : Type u} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : CutGraph.Graph V (Fin n)) {T A : Finset V} (s : CutGraph.Cut T A) : Affine n 1 where
  coeff := fun _ => ActiveCutCells.incidenceQ G s
  bias := fun _ => 0

theorem cutCostMap_eval {V : Type u} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : CutGraph.Graph V (Fin n)) {T A : Finset V} (s : CutGraph.Cut T A)
    (c : Fin n → ℝ) :
    (cutCostMap G s).evalReal c 0 = FiniteCuts.cost (CutGraph.incidence G T A s) c := by
  simp only [cutCostMap,Affine.evalReal,Motzkin.rowValue,Rat.cast_zero,add_zero,
    ActiveCutCells.incidenceQ_cast,FiniteCuts.cost_apply]

theorem finiteCost_eq_native_cost {V : Type u} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : CutGraph.Graph V (Fin n)) {T A : Finset V} (s : CutGraph.Cut T A)
    (c : Fin n → ℝ) :
    FiniteCuts.cost (CutGraph.incidence G T A s) c = DeltaStar.cost G c s.val := by
  simp only [FiniteCuts.cost_apply,CutGraph.incidence,DeltaStar.cost]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : s.val (G.source e) ≠ s.val (G.target e) <;> simp [h]

theorem chamber_iff_positive_strict_native {V : Type u} [Fintype V] [DecidableEq V] {n r : ℕ}
    (G : CutGraph.Graph V (Fin n)) (T : Finset V) (A : Fin r → Finset V)
    (chosen : ∀ i, CutGraph.Cut T (A i)) (c : Fin n → ℝ) :
    Motzkin.RealSolution (ActiveCutCells.cell G T A chosen) c ↔
      (∀ e, 0 < c e) ∧ ∀ i, DeltaStar.IsStrictMinimum G c (chosen i) := by
  rw [ActiveCutCells.realSolution_iff_original]
  dsimp only [ActiveCutCells.PositiveStrictRealization,DeltaStar.IsStrictMinimum]
  simp only [finiteCost_eq_native_cost]

theorem chamber_unique_native {V : Type u} [Fintype V] [DecidableEq V] {n r : ℕ}
    (G : CutGraph.Graph V (Fin n)) (T : Finset V) (A : Fin r → Finset V)
    (chosen : ∀ i, CutGraph.Cut T (A i)) (c : Fin n → ℝ)
    (h : Motzkin.RealSolution (ActiveCutCells.cell G T A chosen) c) (i : Fin r) :
    ∃! s : CutGraph.Cut T (A i), DeltaStar.IsMinimum G c s := by
  have hs := ((chamber_iff_positive_strict_native G T A chosen c).mp h).2 i
  obtain ⟨hm,hu⟩ := (DeltaStar.strict_iff_unique_minimum G c (chosen i)).mp hs
  exact ⟨chosen i,hm,hu⟩

/-- All three row kinds have literal same-point affine comparison semantics.
Fingerprint preservation uses the equality form; weak/strict rows are not lost
or turned into equalities by adjoining this block. -/
theorem comparison_row_value {N : ℕ} (L R : Affine N 1) (x : Fin N → ℝ) :
    Motzkin.rowValue (fun l => L.coeff 0 l - R.coeff 0 l) x -
      ((R.bias 0 - L.bias 0 : ℚ) : ℝ) = L.evalReal x 0 - R.evalReal x 0 := by
  simp only [Motzkin.rowValue,Affine.evalReal,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]
  ring

theorem comparison_weak_iff {N : ℕ} (L R : Affine N 1) (x : Fin N → ℝ) :
    Motzkin.rowValue (fun l => L.coeff 0 l - R.coeff 0 l) x ≤
      ((R.bias 0 - L.bias 0 : ℚ) : ℝ) ↔ L.evalReal x 0 ≤ R.evalReal x 0 := by
  have h := comparison_row_value L R x
  constructor <;> intro h' <;> linarith
theorem comparison_strict_iff {N : ℕ} (L R : Affine N 1) (x : Fin N → ℝ) :
    Motzkin.rowValue (fun l => L.coeff 0 l - R.coeff 0 l) x <
      ((R.bias 0 - L.bias 0 : ℚ) : ℝ) ↔ L.evalReal x 0 < R.evalReal x 0 := by
  have h := comparison_row_value L R x
  constructor <;> intro h' <;> linarith
theorem comparison_eq_iff {N : ℕ} (L R : Affine N 1) (x : Fin N → ℝ) :
    Motzkin.rowValue (fun l => L.coeff 0 l - R.coeff 0 l) x =
      ((R.bias 0 - L.bias 0 : ℚ) : ℝ) ↔ L.evalReal x 0 = R.evalReal x 0 :=
  affine_equation_row L R 0 x

section Stages
variable {S : Type u} [Fintype S] {B : Type v} [Fintype B]
variable {V : S → Type w} [∀ s, Fintype (V s)] [∀ s, DecidableEq (V s)]
variable {N : ℕ} {n r : S → ℕ}
variable (G : ∀ s, CutGraph.Graph (V s) (Fin (n s))) (T : ∀ s, Finset (V s))
variable (A : ∀ s, Fin (r s) → Finset (V s)) (chosen : ∀ s i, CutGraph.Cut (T s) (A s i))
variable (F : ∀ s, Affine N (n s))

def selectedCost (s : S) (i : Fin (r s)) : Affine N 1 :=
  (cutCostMap (G s) (chosen s i)).comp (F s)

theorem selectedCost_eval (s : S) (i : Fin (r s)) (x : Fin N → ℝ) :
    (selectedCost G T A chosen F s i).evalReal x 0 =
      FiniteCuts.cost (CutGraph.incidence (G s) (T s) (A s i) (chosen s i)) ((F s).evalReal x) := by
  rw [selectedCost,Affine.evalReal_comp,cutCostMap_eval]

variable (left right : B → S)
variable (leftRegion : ∀ b, Fin (r (left b))) (rightRegion : ∀ b, Fin (r (right b)))

def rows := equationCell
  (fun b => selectedCost G T A chosen F (left b) (leftRegion b))
  (fun b => selectedCost G T A chosen F (right b) (rightRegion b))

def rowIndex (b : B) : Fin (Fintype.card (StageRow (fun _ : B => 1))) :=
  (enum (StageRow (fun _ : B => 1))).symm ⟨b,0⟩

theorem rows_coefficient (b : B) (l : Fin N) :
    (rows G T A chosen F left right leftRegion rightRegion).eqCoeffs (rowIndex b) l =
      (∑ e, ActiveCutCells.incidenceQ (G (left b)) (chosen (left b) (leftRegion b)) e *
        (F (left b)).coeff e l) -
      ∑ e, ActiveCutCells.incidenceQ (G (right b)) (chosen (right b) (rightRegion b)) e *
        (F (right b)).coeff e l := by
  dsimp only [rows,rowIndex,equationCell,selectedCost,Affine.comp,cutCostMap]
  exact congrArg (fun a : StageRow (fun _ : B => 1) =>
    (∑ e, ActiveCutCells.incidenceQ (G (left a.1)) (chosen (left a.1) (leftRegion a.1)) e *
      (F (left a.1)).coeff e l) -
    ∑ e, ActiveCutCells.incidenceQ (G (right a.1)) (chosen (right a.1) (rightRegion a.1)) e *
      (F (right a.1)).coeff e l)
    ((enum (StageRow (fun _ : B => 1))).apply_symm_apply ⟨b,0⟩)

theorem rows_bound (b : B) :
    (rows G T A chosen F left right leftRegion rightRegion).eqBounds (rowIndex b) =
      (∑ e, ActiveCutCells.incidenceQ (G (right b)) (chosen (right b) (rightRegion b)) e *
        (F (right b)).bias e) -
      ∑ e, ActiveCutCells.incidenceQ (G (left b)) (chosen (left b) (leftRegion b)) e *
        (F (left b)).bias e := by
  dsimp only [rows,rowIndex,equationCell,selectedCost,Affine.comp,cutCostMap,Motzkin.rowValueQ]
  simp only [add_zero]
  exact congrArg (fun a : StageRow (fun _ : B => 1) =>
    (∑ e, ActiveCutCells.incidenceQ (G (right a.1)) (chosen (right a.1) (rightRegion a.1)) e *
      (F (right a.1)).bias e) -
    ∑ e, ActiveCutCells.incidenceQ (G (left a.1)) (chosen (left a.1) (leftRegion a.1)) e *
      (F (left a.1)).bias e)
    ((enum (StageRow (fun _ : B => 1))).apply_symm_apply ⟨b,0⟩)

theorem rows_iff (x : Fin N → ℝ) :
    Motzkin.RealSolution (rows G T A chosen F left right leftRegion rightRegion) x ↔
      ∀ b,
        FiniteCuts.cost (CutGraph.incidence (G (left b)) (T (left b)) (A (left b) (leftRegion b))
          (chosen (left b) (leftRegion b))) ((F (left b)).evalReal x) =
        FiniteCuts.cost (CutGraph.incidence (G (right b)) (T (right b)) (A (right b) (rightRegion b))
          (chosen (right b) (rightRegion b))) ((F (right b)).evalReal x) := by
  rw [rows,equationCell_realSolution_iff]
  constructor
  · intro h b
    simpa only [selectedCost_eval] using congrFun (h b) 0
  · intro h b
    funext j
    have hj : j = 0 := Fin.ext (by omega)
    subst j
    simpa only [selectedCost_eval] using h b

/-- A cap/isomorphism/other weak-row block can be retained verbatim. This
adjoins only the declared fingerprint equality rows to its equality carrier. -/
theorem append_rows_iff {m k e : ℕ} (C : Motzkin.Cell N m k e) (x : Fin N → ℝ) :
    Motzkin.RealSolution (appendEqualities C
      (rows G T A chosen F left right leftRegion rightRegion)) x ↔
      Motzkin.RealSolution C x ∧ ∀ b,
        FiniteCuts.cost (CutGraph.incidence (G (left b)) (T (left b)) (A (left b) (leftRegion b))
          (chosen (left b) (leftRegion b))) ((F (left b)).evalReal x) =
        FiniteCuts.cost (CutGraph.incidence (G (right b)) (T (right b)) (A (right b) (rightRegion b))
          (chosen (right b) (rightRegion b))) ((F (right b)).evalReal x) := by
  rw [appendEqualities_realSolution_iff,rows_iff]

/-- Every stage chamber is retained, then the new native-preservation equations
are appended. No move/executor condition is inferred from this block alone. -/
def cell := appendEqualities
  (stack (fun s => ActiveCutCells.cell (G s) (T s) (A s) (chosen s)) F)
  (rows G T A chosen F left right leftRegion rightRegion)

theorem cell_iff_selected (x : Fin N → ℝ) :
    Motzkin.RealSolution (cell G T A chosen F left right leftRegion rightRegion) x ↔
      (∀ s, Motzkin.RealSolution (ActiveCutCells.cell (G s) (T s) (A s) (chosen s)) ((F s).evalReal x)) ∧
      Motzkin.RealSolution (rows G T A chosen F left right leftRegion rightRegion) x := by
  rw [cell,appendEqualities_realSolution_iff,stack_realSolution_iff]

/-- Both directions on arbitrary REAL x. Native values are the original
CutGraph.minCut, via the original ActiveCutCells theorem at every stage. -/
theorem cell_iff_native (x : Fin N → ℝ) :
    Motzkin.RealSolution (cell G T A chosen F left right leftRegion rightRegion) x ↔
      (∀ s, ActiveCutCells.PositiveStrictRealization (G s) (T s) (A s) (chosen s) ((F s).evalReal x)) ∧
      ∀ b, CutGraph.minCut (G (left b)) (T (left b)) (A (left b) (leftRegion b)) ((F (left b)).evalReal x) =
        CutGraph.minCut (G (right b)) (T (right b)) (A (right b) (rightRegion b)) ((F (right b)).evalReal x) := by
  rw [cell_iff_selected]
  constructor
  · rintro ⟨hs,he⟩
    refine ⟨fun s => (ActiveCutCells.realSolution_iff_original _ _ _ _ _).mp (hs s),?_⟩
    intro b
    rw [ActiveCutCells.original_minCut_return _ _ _ _ _ (hs (left b)) (leftRegion b),
      ActiveCutCells.original_minCut_return _ _ _ _ _ (hs (right b)) (rightRegion b)]
    exact (rows_iff G T A chosen F left right leftRegion rightRegion x).mp he b
  · rintro ⟨hs,he⟩
    have hc := fun s => (ActiveCutCells.realSolution_iff_original _ _ _ _ _).mpr (hs s)
    refine ⟨hc,(rows_iff G T A chosen F left right leftRegion rightRegion x).mpr ?_⟩
    intro b
    rw [← ActiveCutCells.original_minCut_return _ _ _ _ _ (hc (left b)) (leftRegion b),
      ← ActiveCutCells.original_minCut_return _ _ _ _ _ (hc (right b)) (rightRegion b)]
    exact he b

theorem cell_native_return (x : Fin N → ℝ)
    (h : Motzkin.RealSolution (cell G T A chosen F left right leftRegion rightRegion) x) (b : B) :
    CutGraph.minCut (G (left b)) (T (left b)) (A (left b) (leftRegion b)) ((F (left b)).evalReal x) =
      CutGraph.minCut (G (right b)) (T (right b)) (A (right b) (rightRegion b)) ((F (right b)).evalReal x) :=
  ((cell_iff_native G T A chosen F left right leftRegion rightRegion x).mp h).2 b

theorem cell_rejects_selected_tie (x : Fin N → ℝ) (s : S) (i : Fin (r s))
    (other : CutGraph.Cut (T s) (A s i)) (hne : other ≠ chosen s i)
    (he : FiniteCuts.cost (CutGraph.incidence (G s) (T s) (A s i) (chosen s i)) ((F s).evalReal x) =
      FiniteCuts.cost (CutGraph.incidence (G s) (T s) (A s i) other) ((F s).evalReal x)) :
    ¬ Motzkin.RealSolution (cell G T A chosen F left right leftRegion rightRegion) x := by
  intro h
  have hs := ((cell_iff_native G T A chosen F left right leftRegion rightRegion x).mp h).1 s
  have ht := hs.2 i other hne
  rw [he] at ht
  exact lt_irrefl _ ht

theorem cell_rejects_native_mismatch (x : Fin N → ℝ) (b : B)
    (hne : CutGraph.minCut (G (left b)) (T (left b)) (A (left b) (leftRegion b)) ((F (left b)).evalReal x) ≠
      CutGraph.minCut (G (right b)) (T (right b)) (A (right b) (rightRegion b)) ((F (right b)).evalReal x)) :
    ¬ Motzkin.RealSolution (cell G T A chosen F left right leftRegion rightRegion) x :=
  fun h => hne (cell_native_return G T A chosen F left right leftRegion rightRegion x h b)

section WithMoves
variable {Q : Type*} [Fintype Q] (input output : Q → S)
variable (move : ∀ q, Affine (n (input q)) (n (output q)))

def withMoves := appendEqualities (glue (fun s => ActiveCutCells.cell (G s) (T s) (A s) (chosen s)) F input output move)
  (rows G T A chosen F left right leftRegion rightRegion)

theorem withMoves_iff (x : Fin N → ℝ) :
    Motzkin.RealSolution (withMoves G T A chosen F left right leftRegion rightRegion input output move) x ↔
      Motzkin.RealSolution (cell G T A chosen F left right leftRegion rightRegion) x ∧
      ∀ q, (F (output q)).evalReal x = (move q).evalReal ((F (input q)).evalReal x) := by
  simp only [withMoves,cell,glue,appendEqualities_realSolution_iff,
    stack_realSolution_iff,equationCell_realSolution_iff,Affine.evalReal_comp]
  tauto
end WithMoves
end Stages

end SixBirdsQGGR.Moves.NativeFingerprintCells
