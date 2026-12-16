import SixBirdsQGGR.Process.OriginalCombSelectors
import SixBirdsQGGR.Process.OriginalCombDevices
import SixBirdsQGGR.Process.OriginalCombRunReports
import SixBirdsQGGR.Process.OriginalCombCoverage
import SixBirdsQGGR.Process.PhysicalAncillas

/-! Original finite FO+LL comb landing. The same probability law and primitive
worlds are fixed before any tested operation, shared input, or readout. One
constructed matrix returns every native selected experiment. Accessible report
families are returned instrument-wise, not reconstructed from an erased matrix.
Preparation replaces the source and invokes this theorem again; raw inter-run
U* transcript semantics is not a premise or conclusion of this cone result. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.Elementwise
open scoped SixBirdsQGGR.MatrixIntegral
open MeasureTheory
namespace SixBirdsQGGR.Process.OriginalClosedComb
open LocalOperation Operational

section Ancillary
variable {P₀ P₁ P₂ P₃ F E D : Type}
  [Fintype P₀] [Fintype P₁] [Fintype P₂] [Fintype P₃] [Fintype F]
  [Fintype E] [Fintype D]
  [DecidableEq P₀] [DecidableEq P₁] [DecidableEq P₂] [DecidableEq P₃]
  [DecidableEq F] [DecidableEq E] [DecidableEq D]
  (C:Data P₀ P₁ P₂ P₃ F E D) (reverse:Bool)
  {α β γ A B:Type} [Fintype α] [Fintype β] [Fintype γ]
  [Fintype A] [Fintype B] [DecidableEq γ]
  (K:A → CMatrix Qubit (α×Qubit)) (L:B → CMatrix Qubit (β×Qubit))
  (σ:CMatrix ((α×β)×γ) ((α×β)×γ))

def ancillaryOutput : CMatrix (γ×Final) (γ×Final) := by
  classical
  exact (UnitaryPorts.Frame.tensorLeft γ C.finalCoordinates).action
    (if reverse then UnitaryPorts.PhysicalAncillas.physicalOutput (context C) L K (Comb.swapAncillas σ)
      else UnitaryPorts.PhysicalAncillas.physicalOutput (context C) K L σ)

theorem ancillary_output_return : ancillaryOutput C reverse K L σ=
    Comb.testerOutput (matrix C reverse) (sourceChoi K) (sourceChoi L) σ := by
  classical
  cases reverse
  · exact UnitaryPorts.PhysicalAncillas.physical_tester_return (context C) K L σ
  · exact UnitaryPorts.PhysicalAncillas.physical_tester_BA_return (context C) K L σ
end Ancillary

namespace Selector
variable {X:Type} [MeasurableSpace X]
  {P₀ P₁ P₂ P₃ F E D : X → Type}
  [∀ x,Fintype (P₀ x)] [∀ x,Fintype (P₁ x)] [∀ x,Fintype (P₂ x)] [∀ x,Fintype (P₃ x)]
  [∀ x,Fintype (F x)] [∀ x,Fintype (E x)] [∀ x,Fintype (D x)]
  [∀ x,DecidableEq (P₀ x)] [∀ x,DecidableEq (P₁ x)]
  [∀ x,DecidableEq (P₂ x)] [∀ x,DecidableEq (P₃ x)]
  [∀ x,DecidableEq (F x)] [∀ x,DecidableEq (E x)] [∀ x,DecidableEq (D x)]
  (C:∀ x,Data (P₀ x) (P₁ x) (P₂ x) (P₃ x) (F x) (E x) (D x)) (reverse:X → Bool)
  {μ:Measure X} [IsProbabilityMeasure μ] (hk:ObservableKernel C reverse)
include hk

section Ancillary
variable {α β γ A B:Type} [Fintype α] [Fintype β] [Fintype γ]
  [Fintype A] [Fintype B] [DecidableEq γ]
  (K:A → CMatrix Qubit (α×Qubit)) (L:B → CMatrix Qubit (β×Qubit))
  (σ:CMatrix ((α×β)×γ) ((α×β)×γ))

theorem ancillary_integrable : Integrable (fun x => ancillaryOutput (C x) (reverse x) K L σ) μ := by
  simpa only [ancillary_output_return,family] using Comb.Selector.output_integrable
    (family_integrable (μ:=μ) C reverse hk) (sourceChoi K) (sourceChoi L) σ

theorem ancillary_average_return : (∫ x,ancillaryOutput (C x) (reverse x) K L σ ∂μ)=
    Comb.testerOutput (process C reverse μ) (sourceChoi K) (sourceChoi L) σ := by
  simp only [ancillary_output_return]
  exact (Comb.Selector.output_return (family_integrable (μ:=μ) C reverse hk)
    (sourceChoi K) (sourceChoi L) σ).symm

theorem ancillary_future_return {O:Type} [Fintype O] [DecidableEq O]
    (g:History (γ×Final) O) :
    g.output (∫ x,ancillaryOutput (C x) (reverse x) K L σ ∂μ)=
      g.output (Comb.testerOutput (process C reverse μ) (sourceChoi K) (sourceChoi L) σ) := by
  rw [ancillary_average_return C reverse hk]
end Ancillary

/-- All finite ancillary testers, under one process quantifier. No positivity or
TP is required for the algebraic output identity; complete physical instruments
and positive normalized inputs give the separate probability law. -/
def ReturnsAncillary (W:CMatrix Wire Wire) : Prop :=
  ∀ (α β γ A B:Type) [Fintype α] [Fintype β] [Fintype γ]
    [Fintype A] [Fintype B] [DecidableEq γ]
    (K:A → CMatrix Qubit (α×Qubit)) (L:B → CMatrix Qubit (β×Qubit))
    (σ:CMatrix ((α×β)×γ) ((α×β)×γ)),
    (∫ x,ancillaryOutput (C x) (reverse x) K L σ ∂μ)=
      Comb.testerOutput W (sourceChoi K) (sourceChoi L) σ

theorem original_fo_ll_cone : ∃ W:CMatrix Wire Wire,
    W.PosSemidef ∧ Matrix.trace W=4 ∧ CausalCone W ∧ ProbabilityValid W ∧
    (∀ a b:History Qubit Qubit,averageOutput C reverse μ a b=
      Operational.History.Output.processOutput a.signature.val b.signature.val W) ∧
    ReturnsAncillary (μ:=μ) C reverse W := by
  refine ⟨process C reverse μ,process_positive C reverse hk,process_trace C reverse hk,
    process_cone C reverse hk,process_probability_valid C reverse hk,?_,?_⟩
  · exact full_output_return C reverse hk
  · intro α β γ A B _ _ _ _ _ _ K L σ
    exact ancillary_average_return C reverse hk K L σ

theorem measured_witness_nonnegative :
    0≤MeasurementReturn.measured WitnessModel.witness (process C reverse μ) :=
  MeasurementReturn.measured_cone_bound _ (process_cone C reverse hk)

/-- Every original declared local/final reported path retains its original mass.
The selected pieces use the branch instrument, rather than an erased W alone. -/
theorem report_average_return (A B:Controller.Program Qubit Qubit)
    (T:Controller.Reports A → Controller.Reports B → Controller.Program Final Final) :
    (∫ x,recordedNative (C x) (reverse x) A B T ∂μ)=
      ∫ x,recordedProcess A B T (family C reverse x) ∂μ := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => recorded_return (C x) (reverse x) A B T

end Selector
end SixBirdsQGGR.Process.OriginalClosedComb
