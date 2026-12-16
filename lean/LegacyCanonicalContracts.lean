import CutPartition
import FormalRatio

/-! SOURCE ONLY. These contracts elaborate the complete OLD public theorem
interfaces against canonical providers. No old definition is redeclared. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.CutPartition
open Replica
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

theorem p296_signature_assignment_count (T A : Finset V) :
    Fintype.card (CutGraph.Cut T A) = 2 ^ Fintype.card (PositiveGluing.Interior T) := by
  apply SixBirdsQGGR.CutPartition.assignment_count
  all_goals assumption

theorem p296_signature_coefficient (G : CutGraph.Graph V E) (T A : Finset V) (n : E → ℕ) (k : ℕ) :
    (polynomial G T A n).coeff k =
      ∑ s : CutGraph.Cut T A, if exponent G T A n s = k then 1 else 0 := by
  apply SixBirdsQGGR.CutPartition.coefficient
  all_goals assumption

theorem p296_signature_coefficient_count (G : CutGraph.Graph V E) (T A : Finset V) (n : E → ℕ) (k : ℕ) :
    (polynomial G T A n).coeff k =
      (Finset.univ.filter (fun s : CutGraph.Cut T A => exponent G T A n s = k)).card := by
  apply SixBirdsQGGR.CutPartition.coefficient_count
  all_goals assumption

theorem p296_signature_evaluation_one (G : CutGraph.Graph V E) (T A : Finset V) (n : E → ℕ) :
    (polynomial G T A n).eval 1 = Fintype.card (CutGraph.Cut T A) := by
  apply SixBirdsQGGR.CutPartition.evaluation_one
  all_goals assumption

theorem p296_signature_nonzero (G : CutGraph.Graph V E) (T A : Finset V) (n : E → ℕ) :
    polynomial G T A n ≠ 0 := by
  apply SixBirdsQGGR.CutPartition.nonzero
  all_goals assumption

theorem p296_signature_map_real (G : CutGraph.Graph V E) (T A : Finset V) (n : E → ℕ) :
    (polynomial G T A n).map (Nat.castRingHom ℝ) =
      PositiveGluing.positivePolynomial (exponent G T A n) := by
  apply SixBirdsQGGR.CutPartition.map_real
  all_goals assumption

theorem p296_signature_energy_scaled (G : CutGraph.Graph V E) (T A : Finset V)
    (c : E → ℝ) (L : ℕ) (n : E → ℕ) (hc : ∀ e, c e = (n e : ℝ) / L)
    (s : CutGraph.Cut T A) :
    PositiveGluing.energy G c s.val = (exponent G T A n s : ℝ) / L := by
  apply SixBirdsQGGR.CutPartition.energy_scaled
  all_goals assumption

theorem p296_signature_cost_scaled (G : CutGraph.Graph V E) (T A : Finset V)
    (c : E → ℝ) (L : ℕ) (n : E → ℕ) (hc : ∀ e, c e = (n e : ℝ) / L)
    (s : CutGraph.Cut T A) :
    GraphSoftMin.cost G T A c s = (exponent G T A n s : ℝ) / L := by
  apply SixBirdsQGGR.CutPartition.cost_scaled
  all_goals assumption

theorem p296_signature_evaluation_native (G : CutGraph.Graph V E) (T A : Finset V)
    (c : E → ℝ) (L : ℕ) (n : E → ℕ) (hc : ∀ e, c e = (n e : ℝ) / L) (ε : ℝ) :
    ((polynomial G T A n).map (Nat.castRingHom ℝ)).eval (Real.exp (-1 / ((L : ℝ) * ε))) =
      GraphSoftMin.partition G T A c ε := by
  apply SixBirdsQGGR.CutPartition.evaluation_native
  all_goals assumption

theorem p296_signature_pair_common_denominator (left right : E → ℚ)
    (hl : ∀ e, 0 ≤ left e) (hr : ∀ e, 0 ≤ right e) :
    ∃ (L : ℕ) (nl nr : E → ℕ), 0 < L ∧
      (∀ e, (left e : ℝ) = (nl e : ℝ) / L) ∧
      (∀ e, (right e : ℝ) = (nr e : ℝ) / L) := by
  apply SixBirdsQGGR.CutPartition.pair_common_denominator
  all_goals assumption

theorem p296_signature_leading_exponent (G : CutGraph.Graph V E) (T A : Finset V) (n : E → ℕ) :
    (polynomial G T A n).natTrailingDegree =
      Finset.univ.inf' Finset.univ_nonempty (exponent G T A n) := by
  apply SixBirdsQGGR.CutPartition.leading_exponent
  all_goals assumption

theorem p296_signature_leading_cut_value (G : CutGraph.Graph V E) (T A : Finset V)
    (c : E → ℝ) (L : ℕ) (n : E → ℕ) (hL : 0 < L)
    (hc : ∀ e, c e = (n e : ℝ) / L) :
    CutGraph.minCut G T A c = ((polynomial G T A n).natTrailingDegree : ℝ) / L := by
  apply SixBirdsQGGR.CutPartition.leading_cut_value
  all_goals assumption

theorem p296_signature_unique_leading_coefficient (G : CutGraph.Graph V E) (T A : Finset V)
    (n : E → ℕ) (s : CutGraph.Cut T A)
    (hu : ∀ t, t ≠ s → exponent G T A n s < exponent G T A n t) :
    (polynomial G T A n).coeff (exponent G T A n s) = 1 := by
  apply SixBirdsQGGR.CutPartition.unique_leading_coefficient
  all_goals assumption

theorem p296_body_exponent (G : CutGraph.Graph V E) (T A : Finset V)
    (n : E → ℕ) (s : CutGraph.Cut T A) :
    exponent G T A n s =
      ∑ e, if s.val (G.source e) = s.val (G.target e) then 0 else n e := rfl

theorem p296_body_polynomial (G : CutGraph.Graph V E) (T A : Finset V) (n : E → ℕ) :
    polynomial G T A n =
      ∑ s : CutGraph.Cut T A, Polynomial.monomial (exponent G T A n s) 1 := rfl

theorem p296_body_vertexSetsEquiv (T A : Finset V) (hA : A ⊆ T) :
    vertexSetsEquiv T A hA =
      { toFun := fun s => ⟨CutGraph.vertexSet T A s, CutGraph.vertexSet_boundary T A hA s⟩
        invFun := fun S => CutGraph.ofVertexSet T A S.val S.property
        left_inv := fun s => CutGraph.ofVertexSet_vertexSet T A hA s
        right_inv := fun S => Subtype.ext (CutGraph.vertexSet_ofVertexSet T A S.val S.property) } := rfl
end SixBirdsQGGR.CutPartition

namespace SixBirdsQGGR.CutPartition.Ratio
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

theorem p296_signature_rationalize_injective : Function.Injective rationalize := by
  apply SixBirdsQGGR.CutPartition.Ratio.rationalize_injective
  all_goals assumption

theorem p296_signature_embedding_injective : Function.Injective embedding := by
  apply SixBirdsQGGR.CutPartition.Ratio.embedding_injective
  all_goals assumption

theorem p296_signature_rationalize_coefficient (P : Polynomial ℕ) (k : ℕ) :
    (rationalize P).coeff k = (P.coeff k : ℚ) := by
  apply SixBirdsQGGR.CutPartition.Ratio.rationalize_coefficient
  all_goals assumption

theorem p296_signature_rationalize_ne_zero {P : Polynomial ℕ} (hP : P ≠ 0) : rationalize P ≠ 0 := by
  apply SixBirdsQGGR.CutPartition.Ratio.rationalize_ne_zero
  all_goals assumption

theorem p296_signature_embedding_ne_zero {P : Polynomial ℕ} (hP : P ≠ 0) : embedding P ≠ 0 := by
  apply SixBirdsQGGR.CutPartition.Ratio.embedding_ne_zero
  all_goals assumption

theorem p296_signature_rational_empty_denominator_ne_zero
    (G : CutGraph.Graph V E) (T : Finset V) (n : E → ℕ) :
    rationalize (polynomial G T ∅ n) ≠ 0 := by
  apply SixBirdsQGGR.CutPartition.Ratio.rational_empty_denominator_ne_zero
  all_goals assumption

theorem p296_signature_empty_denominator_ne_zero
    (G : CutGraph.Graph V E) (T : Finset V) (n : E → ℕ) :
    embedding (polynomial G T ∅ n) ≠ 0 := by
  apply SixBirdsQGGR.CutPartition.Ratio.empty_denominator_ne_zero
  all_goals assumption

theorem p296_signature_normalized_eq_iff_cross_product
    (G : CutGraph.Graph V E) (T A : Finset V) (left right : E → ℕ) :
    normalized G T A left = normalized G T A right ↔
      polynomial G T A left * polynomial G T ∅ right =
        polynomial G T A right * polynomial G T ∅ left := by
  apply SixBirdsQGGR.CutPartition.Ratio.normalized_eq_iff_cross_product
  all_goals assumption

theorem p296_signature_normalized_ne_of_cross_coefficient
    (G : CutGraph.Graph V E) (T A : Finset V) (left right : E → ℕ) (k : ℕ)
    (hk : (polynomial G T A left * polynomial G T ∅ right).coeff k ≠
      (polynomial G T A right * polynomial G T ∅ left).coeff k) :
    normalized G T A left ≠ normalized G T A right := by
  apply SixBirdsQGGR.CutPartition.Ratio.normalized_ne_of_cross_coefficient
  all_goals assumption

theorem p296_signature_normalized_eq_iff_crossDifference_zero
    (G : CutGraph.Graph V E) (T A : Finset V) (left right : E → ℕ) :
    normalized G T A left = normalized G T A right ↔
      crossDifference G T A left right = 0 := by
  apply SixBirdsQGGR.CutPartition.Ratio.normalized_eq_iff_crossDifference_zero
  all_goals assumption

theorem p296_signature_normalized_ne_of_signed_coefficient
    (G : CutGraph.Graph V E) (T A : Finset V) (left right : E → ℕ) (k : ℕ)
    (hk : (crossDifference G T A left right).coeff k ≠ 0) :
    normalized G T A left ≠ normalized G T A right := by
  apply SixBirdsQGGR.CutPartition.Ratio.normalized_ne_of_signed_coefficient
  all_goals assumption

theorem p296_body_QPoly : QPoly = Polynomial ℚ := rfl
theorem p296_body_CutField : CutField = FractionRing QPoly := rfl
theorem p296_body_rationalize :
    rationalize = Polynomial.mapRingHom (Nat.castRingHom ℚ) := rfl
theorem p296_body_embedding :
    embedding = (algebraMap QPoly CutField).comp rationalize := rfl
theorem p296_body_normalized (G : CutGraph.Graph V E) (T A : Finset V) (n : E → ℕ) :
    normalized G T A n =
      embedding (polynomial G T A n) / embedding (polynomial G T ∅ n) := rfl
theorem p296_body_crossDifference (G : CutGraph.Graph V E) (T A : Finset V)
    (left right : E → ℕ) :
    crossDifference G T A left right =
      rationalize (polynomial G T A left * polynomial G T ∅ right) -
        rationalize (polynomial G T A right * polynomial G T ∅ left) := rfl
end SixBirdsQGGR.CutPartition.Ratio
