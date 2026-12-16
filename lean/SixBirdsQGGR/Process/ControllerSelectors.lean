import SixBirdsQGGR.Process.ControllerCoverage

/-! Arbitrary setting-independent probability selectors over the actual
controller-program networks, with branch-dependent memory carriers. Only the
matrix map is required measurable; program syntax need not have a sigma algebra.
This does not assert measurability for an untyped original strategy. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.Elementwise
open scoped SixBirdsQGGR.MatrixIntegral
open MeasureTheory
namespace SixBirdsQGGR.Process.ControllerNetwork
open Comb
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {E D : X → Type} [∀ x,Fintype (E x)] [∀ x,Fintype (D x)]
  [∀ x,DecidableEq (E x)] [∀ x,DecidableEq (D x)]
  (N : ∀ x,Data (E x) (D x)) (reverse : X → Bool)
  (hm : Measurable (fun x => orderedMatrix (N x) (reverse x)))

include hm

theorem branches_measurable : Measurable (fun x => (branch (N x) (reverse x)).matrix) := by
  simpa only [branch_return] using hm

theorem selector_cone : CausalCone (Selector.barycenter μ (fun x => orderedMatrix (N x) (reverse x))) := by
  have h := Selector.network_cone (fun x => branch (N x) (reverse x)) (branches_measurable N reverse hm) (μ:=μ)
  simpa only [branch_return] using h

theorem selector_trace : Matrix.trace (Selector.barycenter μ (fun x => orderedMatrix (N x) (reverse x)))=4 := by
  have h := Selector.network_trace (fun x => branch (N x) (reverse x)) (branches_measurable N reverse hm) (μ:=μ)
  simpa only [branch_return] using h

theorem selector_probability_valid :
    ProbabilityValid (Selector.barycenter μ (fun x => orderedMatrix (N x) (reverse x))) := by
  have h := Selector.network_probability_valid (fun x => branch (N x) (reverse x)) (branches_measurable N reverse hm) (μ:=μ)
  simpa only [branch_return] using h

theorem selector_measured_bound :
    0≤MeasurementReturn.measured WitnessModel.witness
      (Selector.barycenter μ (fun x => orderedMatrix (N x) (reverse x))) :=
  MeasurementReturn.measured_cone_bound _ (selector_cone N reverse hm)

variable {α β γ A B : Type} [Fintype α] [Fintype β] [Fintype γ]
  [Fintype A] [Fintype B] [DecidableEq γ]
  (K : A → CMatrix Qubit (α×Qubit)) (L : B → CMatrix Qubit (β×Qubit))
  (σ : CMatrix ((α×β)×γ) ((α×β)×γ))

theorem selector_output_return :
    (∫ x,branchOutput (branch (N x) (reverse x)) K L σ ∂μ)=
      testerOutput (Selector.barycenter μ (fun x => orderedMatrix (N x) (reverse x)))
        (sourceChoi K) (sourceChoi L) σ := by
  have h := Selector.network_output_return (fun x => branch (N x) (reverse x))
    (branches_measurable N reverse hm) K L σ (μ:=μ)
  simpa only [branch_return] using h

end SixBirdsQGGR.Process.ControllerNetwork
