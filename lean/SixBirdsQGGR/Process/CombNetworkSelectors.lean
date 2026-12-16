import SixBirdsQGGR.Process.CombIntegralOutput

/-! General probability laws over actual finite-memory networks, allowing
branch-dependent dimensions and arbitrary selector support. The matrix map is
measurable; no measurable spectral factor or common memory carrier is required. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.Elementwise
open scoped SixBirdsQGGR.MatrixIntegral
open MeasureTheory
namespace SixBirdsQGGR.Process.Comb.Selector
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (bs : X → Branch) (hm : Measurable (fun x => (bs x).matrix))

theorem branch_order (b : Branch) : OrderedAB b.matrix ∨ OrderedBA b.matrix := by
  cases b with
  | ab _ _ _ _ _ c => exact Or.inl (process_ordered c)
  | ba _ _ _ _ _ c => exact Or.inr (processBA_ordered c)

include hm

theorem network_integrable : Integrable (fun x => (bs x).matrix) μ :=
  integrable hm (Filter.Eventually.of_forall fun x => branch_positive (bs x))
    (Filter.Eventually.of_forall fun x => branch_trace (bs x))

theorem network_cone : CausalCone (barycenter μ (fun x => (bs x).matrix)) :=
  probability_selector_cone hm (Filter.Eventually.of_forall fun x => branch_positive (bs x))
    (Filter.Eventually.of_forall fun x => branch_order (bs x))
    (Filter.Eventually.of_forall fun x => branch_trace (bs x))

theorem network_trace : Matrix.trace (barycenter μ (fun x => (bs x).matrix))=4 :=
  barycenter_trace (network_integrable bs hm) (Filter.Eventually.of_forall fun x => branch_trace (bs x))

theorem network_probability_valid : ProbabilityValid (barycenter μ (fun x => (bs x).matrix)) :=
  probability_valid hm (Filter.Eventually.of_forall fun x => branch_positive (bs x))
    (Filter.Eventually.of_forall fun x => branch_order (bs x))
    (Filter.Eventually.of_forall fun x => branch_trace (bs x))

theorem network_measured_return :
    MeasurementReturn.measured WitnessModel.witness (barycenter μ (fun x => (bs x).matrix))=
      ∫ x,MeasurementReturn.measured WitnessModel.witness (bs x).matrix ∂μ :=
  measured_return (network_integrable bs hm)

theorem network_measured_bound :
    0≤MeasurementReturn.measured WitnessModel.witness (barycenter μ (fun x => (bs x).matrix)) :=
  MeasurementReturn.measured_cone_bound _ (network_cone bs hm)

variable {α β γ A B : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [Fintype A] [Fintype B] [DecidableEq γ]
  (K : A → CMatrix Qubit (α×Qubit)) (L : B → CMatrix Qubit (β×Qubit))
  (σ : CMatrix ((α×β)×γ) ((α×β)×γ))

theorem network_output_integrable : Integrable (fun x => branchOutput (bs x) K L σ) μ :=
  branch_output_integrable (network_integrable bs hm) bs (Filter.Eventually.of_forall fun _ => rfl) K L σ

theorem network_output_return :
    (∫ x,branchOutput (bs x) K L σ ∂μ)=
      testerOutput (barycenter μ (fun x => (bs x).matrix)) (sourceChoi K) (sourceChoi L) σ :=
  branch_output_return (network_integrable bs hm) bs (Filter.Eventually.of_forall fun _ => rfl) K L σ

theorem network_born_return (F : CMatrix (γ×Final) (γ×Final)) :
    (∫ x,Matrix.trace (F*branchOutput (bs x) K L σ) ∂μ)=
      outcomeProbability (sourceChoi K) (sourceChoi L) F σ (barycenter μ (fun x => (bs x).matrix)) := by
  rw [← tester_output_pairing,← network_output_return bs hm K L σ]
  exact (MatrixIntegral.linear_return (traceProduct F) (network_output_integrable bs hm K L σ)).symm

omit hm

variable (W : X → CMatrix Wire Wire) (hW : Measurable W)
  (hp : ∀ x,(W x).PosSemidef) (ho : ∀ x,OrderedAB (W x) ∨ OrderedBA (W x))
  (ht : ∀ x,Matrix.trace (W x)=4)

def abstractBranches (x : X) : Branch := Abstract.realizeBranch (W x) (hp x) (ho x) (ht x)

theorem abstract_branches_return (x : X) : (abstractBranches W hp ho ht x).matrix=W x :=
  Abstract.realize_branch_return _ _ _ _

include hW

theorem abstract_branches_measurable : Measurable (fun x => (abstractBranches W hp ho ht x).matrix) := by
  simpa only [abstract_branches_return] using hW

theorem abstract_network_output_return :
    (∫ x,branchOutput (abstractBranches W hp ho ht x) K L σ ∂μ)=
      testerOutput (barycenter μ W) (sourceChoi K) (sourceChoi L) σ := by
  exact branch_output_return (integrable hW (Filter.Eventually.of_forall hp) (Filter.Eventually.of_forall ht))
    _ (Filter.Eventually.of_forall (abstract_branches_return W hp ho ht)) K L σ

end SixBirdsQGGR.Process.Comb.Selector
