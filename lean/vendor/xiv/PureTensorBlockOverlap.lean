import Lean.Util.CollectAxioms
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.RowCol
import LogarithmicBlockThreshold

/-! SOURCE ONLY: finite coordinate pure tensor kets. The last import requires
Root acceptance of the genuine P741/P745 parent; it is not runtime authority.
No imported or reconstructed P579/Helstrom object, measurement or Born law. -/
noncomputable section
open scoped BigOperators

namespace SixBirdsQGGR.P751PureTensorBlocks

universe u v

/-- Exactly the recovered P579 convention, with no dependency on that module. -/
def normalized {A : Type*} [Fintype A] (a : A → ℂ) : Prop :=
  ∑ x, a x * star (a x) = 1

/-- Conjugate-linear in the first argument, as in recovered P579. -/
def pairing {A : Type*} [Fintype A] (a b : A → ℂ) : ℂ :=
  ∑ x, star (a x) * b x

variable {K : Type u} [Fintype K] [DecidableEq K]
variable {M : K → Type v} [∀ i, Fintype (M i)]

/-- Actual amplitudes on the dependent product basis; empty product is one. -/
def tensorKet (a : ∀ i, M i → ℂ) (x : ∀ i, M i) : ℂ := ∏ i, a i (x i)

theorem tensorKet_apply (a : ∀ i, M i → ℂ) (x : ∀ i, M i) :
    tensorKet a x = ∏ i, a i (x i) := rfl

/-- Exact mass factorization, before any local normalization premise. -/
theorem tensor_mass (a : ∀ i, M i → ℂ) :
    (∑ x : ∀ i, M i, tensorKet a x * star (tensorKet a x)) =
      ∏ i, ∑ y, a i y * star (a i y) := by
  classical
  simp only [tensorKet, star_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i y => a i y * star (a i y))).symm

theorem normalized_tensor (a : ∀ i, M i → ℂ)
    (ha : ∀ i, normalized (a i)) : normalized (tensorKet a) := by
  unfold normalized
  rw [tensor_mass]
  have h : ∀ i, (∑ y, a i y * star (a i y)) = 1 := ha
  simp_rw [h]
  simp

/-- Exact amplitude factorization, with the specified conjugation orientation. -/
theorem pairing_tensor (a b : ∀ i, M i → ℂ) :
    pairing (tensorKet a) (tensorKet b) = ∏ i, pairing (a i) (b i) := by
  classical
  simp only [pairing, tensorKet, star_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i y => star (a i y) * b i y)).symm

theorem pairing_tensor_norm (a b : ∀ i, M i → ℂ) :
    ‖pairing (tensorKet a) (tensorKet b)‖ = ∏ i, ‖pairing (a i) (b i)‖ := by
  rw [pairing_tensor]
  exact Complex.norm_prod _ _

/-- Actual Mathlib rank-one entries, not a newly assumed matrix adapter. -/
theorem outer_tensor_entry (a b : ∀ i, M i → ℂ) (x y : ∀ i, M i) :
    Matrix.vecMulVec (tensorKet a) (star (tensorKet b)) x y =
      ∏ i, Matrix.vecMulVec (a i) (star (b i)) (x i) (y i) := by
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, tensorKet, star_prod,
    Finset.prod_mul_distrib]

theorem pairing_self (a : (∀ i, M i) → ℂ) (ha : normalized a) :
    pairing a a = 1 := by
  simpa only [pairing, normalized, mul_comm] using ha

theorem pairing_swap (a b : (∀ i, M i) → ℂ) :
    pairing b a = star (pairing a b) := by
  simp [pairing, star_sum, StarMul.star_mul, mul_comm]

section Selected
variable {n : ℕ} {F : Fin n → Type v} [∀ i, Fintype (F i)]

/-- Precisely the selected fragments; no padding by unselected coordinates. -/
def selectedKet (S : Finset (Fin n)) (a : ∀ i, F i → ℂ) :
    ((i : S) → F i.val) → ℂ := tensorKet (fun i : S => a i.val)

theorem selectedKet_apply (S : Finset (Fin n)) (a : ∀ i, F i → ℂ)
    (x : (i : S) → F i.val) : selectedKet S a x = ∏ i : S, a i.val (x i) := rfl

theorem normalized_selected (S : Finset (Fin n)) (a : ∀ i, F i → ℂ)
    (ha : ∀ i ∈ S, normalized (a i)) : normalized (selectedKet S a) := by
  exact normalized_tensor _ (fun i : S => ha i.val i.property)

theorem pairing_selected (S : Finset (Fin n)) (a b : ∀ i, F i → ℂ) :
    pairing (selectedKet S a) (selectedKet S b) =
      ∏ i : S, pairing (a i.val) (b i.val) := by
  exact pairing_tensor _ _

theorem pairing_selected_norm (S : Finset (Fin n)) (a b : ∀ i, F i → ℂ)
    (r : ℝ) (hr : ∀ i ∈ S, ‖pairing (a i) (b i)‖ = r) :
    ‖pairing (selectedKet S a) (selectedKet S b)‖ = r ^ S.card := by
  calc
    _ = ∏ i : S, ‖pairing (a i.val) (b i.val)‖ := pairing_tensor_norm _ _
    _ = ∏ _i : S, r := Finset.prod_congr rfl (fun i _ => hr i.val i.property)
    _ = r ^ S.card := by simp

theorem pairing_selected_norm_sq (S : Finset (Fin n)) (a b : ∀ i, F i → ℂ)
    (r : ℝ) (hr : ∀ i ∈ S, ‖pairing (a i) (b i)‖ = r) :
    ‖pairing (selectedKet S a) (selectedKet S b)‖ ^ 2 = r ^ (2 * S.card) := by
  rw [pairing_selected_norm S a b r hr, ← pow_mul, Nat.mul_comm S.card 2]

/-- Direct compatibility with the normSq convention used by recovered P579. -/
theorem pairing_selected_normSq (S : Finset (Fin n)) (a b : ∀ i, F i → ℂ)
    (r : ℝ) (hr : ∀ i ∈ S, ‖pairing (a i) (b i)‖ = r) :
    Complex.normSq (pairing (selectedKet S a) (selectedKet S b)) =
      r ^ (2 * S.card) := by
  rw [Complex.normSq_eq_norm_sq]
  exact pairing_selected_norm_sq S a b r hr

theorem selected_empty_apply (a : ∀ i, F i → ℂ)
    (x : (i : (∅ : Finset (Fin n))) → F i.val) :
    selectedKet ∅ a x = 1 := by
  simp [selectedKet, tensorKet]

theorem pairing_empty (a b : ∀ i, F i → ℂ) :
    pairing (selectedKet ∅ a) (selectedKet ∅ b) = 1 := by
  rw [pairing_selected]
  simp

theorem pairing_empty_norm (a b : ∀ i, F i → ℂ) :
    ‖pairing (selectedKet ∅ a) (selectedKet ∅ b)‖ = 1 := by
  rw [pairing_empty, norm_one]

/-- Scalar comparison of an actual overlap; NOT defined as measured error. -/
def scalarComparison {A : Type*} [Fintype A] (a b : A → ℂ) : ℝ :=
  (1 - Real.sqrt (1 - ‖pairing a b‖ ^ 2)) / 2

theorem selected_comparison_eq_blockError (S : Finset (Fin n))
    (a b : ∀ i, F i → ℂ) (r : ℝ)
    (hr : ∀ i ∈ S, ‖pairing (a i) (b i)‖ = r) :
    scalarComparison (selectedKet S a) (selectedKet S b) =
      P734LogarithmicBlocks.blockError r S.card := by
  unfold scalarComparison P734LogarithmicBlocks.blockError P734LogarithmicBlocks.scalarError
  rw [pairing_selected_norm_sq S a b r hr]

theorem selected_scalar_iff_threshold (S : Finset (Fin n))
    (a b : ∀ i, F i → ℂ) {r δ : ℝ}
    (hr : ∀ i ∈ S, ‖pairing (a i) (b i)‖ = r)
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) :
    (1 - Real.sqrt (1 - ‖pairing (selectedKet S a) (selectedKet S b)‖ ^ 2)) / 2 ≤ δ ↔
      P734LogarithmicBlocks.blockThreshold r δ ≤ S.card := by
  change scalarComparison (selectedKet S a) (selectedKet S b) ≤ δ ↔ _
  rw [selected_comparison_eq_blockError S a b r hr]
  exact P734LogarithmicBlocks.blockError_le_iff_blockThreshold_le hr0 hr1 hδ0 hδhalf _

/-- Derived normalized pair AND scalar iff on the same selected carrier. -/
theorem normalized_pair_and_scalar_threshold (S : Finset (Fin n))
    (a b : ∀ i, F i → ℂ) {r δ : ℝ}
    (ha : ∀ i ∈ S, normalized (a i)) (hb : ∀ i ∈ S, normalized (b i))
    (hr : ∀ i ∈ S, ‖pairing (a i) (b i)‖ = r)
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) :
    normalized (selectedKet S a) ∧ normalized (selectedKet S b) ∧
      (scalarComparison (selectedKet S a) (selectedKet S b) ≤ δ ↔
        P734LogarithmicBlocks.blockThreshold r δ ≤ S.card) := by
  exact ⟨normalized_selected S a ha, normalized_selected S b hb,
    selected_scalar_iff_threshold S a b hr hr0 hr1 hδ0 hδhalf⟩

theorem empty_scalar_comparison (a b : ∀ i, F i → ℂ) :
    scalarComparison (selectedKet ∅ a) (selectedKet ∅ b) = 1 / 2 := by
  norm_num [scalarComparison, pairing_empty]

end Selected
end SixBirdsQGGR.P751PureTensorBlocks

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `PureTensorBlockOverlap do throwError "P754 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.P751PureTensorBlocks.normalized, "DEFINITION"),
    (`SixBirdsQGGR.P751PureTensorBlocks.pairing, "DEFINITION"),
    (`SixBirdsQGGR.P751PureTensorBlocks.tensorKet, "DEFINITION"),
    (`SixBirdsQGGR.P751PureTensorBlocks.tensorKet_apply, "THEOREM"),
    (`SixBirdsQGGR.P751PureTensorBlocks.tensor_mass, "THEOREM"),
    (`SixBirdsQGGR.P751PureTensorBlocks.normalized_tensor, "THEOREM"),
    (`SixBirdsQGGR.P751PureTensorBlocks.pairing_tensor, "THEOREM"),
    (`SixBirdsQGGR.P751PureTensorBlocks.pairing_tensor_norm, "THEOREM"),
    (`SixBirdsQGGR.P751PureTensorBlocks.outer_tensor_entry, "THEOREM"),
    (`SixBirdsQGGR.P751PureTensorBlocks.pairing_self, "THEOREM"),
    (`SixBirdsQGGR.P751PureTensorBlocks.pairing_swap, "THEOREM"),
    (`SixBirdsQGGR.P751PureTensorBlocks.selectedKet, "DEFINITION"),
    (`SixBirdsQGGR.P751PureTensorBlocks.selectedKet_apply, "THEOREM"),
    (`SixBirdsQGGR.P751PureTensorBlocks.normalized_selected, "THEOREM"),
    (`SixBirdsQGGR.P751PureTensorBlocks.pairing_selected, "THEOREM"),
    (`SixBirdsQGGR.P751PureTensorBlocks.pairing_selected_norm, "THEOREM"),
    (`SixBirdsQGGR.P751PureTensorBlocks.pairing_selected_norm_sq, "THEOREM"),
    (`SixBirdsQGGR.P751PureTensorBlocks.pairing_selected_normSq, "THEOREM"),
    (`SixBirdsQGGR.P751PureTensorBlocks.selected_empty_apply, "THEOREM"),
    (`SixBirdsQGGR.P751PureTensorBlocks.pairing_empty, "THEOREM"),
    (`SixBirdsQGGR.P751PureTensorBlocks.pairing_empty_norm, "THEOREM"),
    (`SixBirdsQGGR.P751PureTensorBlocks.scalarComparison, "DEFINITION"),
    (`SixBirdsQGGR.P751PureTensorBlocks.selected_comparison_eq_blockError, "THEOREM"),
    (`SixBirdsQGGR.P751PureTensorBlocks.selected_scalar_iff_threshold, "THEOREM"),
    (`SixBirdsQGGR.P751PureTensorBlocks.normalized_pair_and_scalar_threshold, "THEOREM"),
    (`SixBirdsQGGR.P751PureTensorBlocks.empty_scalar_comparison, "THEOREM")]
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P754 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | .inductInfo _ => "INDUCTIVE"
      | .ctorInfo _ => "CONSTRUCTOR"
      | _ => "OTHER"
    unless actual == wanted do throwError "P754 wrong kind {n}: {actual}, wanted {wanted}"
    if info.isUnsafe || info.isPartial then throwError "P754 unsafe/partial {n}"
    logInfo m!"P754_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P754 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P754 unexpected axiom {n}"
  logInfo m!"P754_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P754_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"


#print axioms SixBirdsQGGR.P751PureTensorBlocks.tensor_mass
#print axioms SixBirdsQGGR.P751PureTensorBlocks.normalized_tensor
#print axioms SixBirdsQGGR.P751PureTensorBlocks.pairing_tensor
#print axioms SixBirdsQGGR.P751PureTensorBlocks.pairing_selected_norm
#print axioms SixBirdsQGGR.P751PureTensorBlocks.pairing_selected_normSq
#print axioms SixBirdsQGGR.P751PureTensorBlocks.normalized_pair_and_scalar_threshold
#print axioms SixBirdsQGGR.P751PureTensorBlocks.pairing_empty
#print axioms SixBirdsQGGR.P751PureTensorBlocks.empty_scalar_comparison
