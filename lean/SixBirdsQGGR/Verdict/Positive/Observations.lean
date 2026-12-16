import SixBirdsQGGR.Verdict.Positive.Model

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.Positive
open ConcreteSemantics Mediation Process

theorem measured_density :
    (temporalDensity candidate candidate.point).matrix = jointClock := by
  change act timing.operation (reduce mediator.matrix ⊗ₖ matter.matrix) = _
  rw [reduce_input,matter_eq]; rfl

theorem measured_selected (o : Bit) :
    temporalSelected candidate candidate.point o = selected o := by
  unfold temporalSelected
  rw [measured_density]; rfl

theorem temporal_positive : temporalCompatible .pos candidate := by
  refine ⟨0,?_,?_⟩
  · rw [bellMass,measured_selected,selected_mass]
    norm_num [TemporalTest.branchSensitivity]
  · rw [bellScore,measured_selected,selected_score]
    norm_num [TemporalTest.scoreError, sign, abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]

theorem emission :
    (FrozenCarrier.nativeOutput candidate.core candidate.point).marginalRight.matrix = result := by
  change partialTraceRight (FrozenCarrier.nativeOutput core (prepare mediator)).matrix = _
  rw [native_output,output_result]

theorem observations (κ : Comparator) :
    ObsCompatible candidate (OriginalDisjointControl.row κ) := by
  refine ⟨?_,?_,temporal_positive,trivial⟩
  · change (1/40:ℝ) + 1/1000 < forceSignal candidate
    rw [show forceSignal candidate = 1 from PositivePackage.Physics.actual_force_signal]
    norm_num
  · change (1/100:ℝ) + 1/1000 < entanglementSignal candidate
    rw [entanglementSignal,emission]
    exact lt_of_lt_of_le (by norm_num) result_negativity

theorem in_B (κ : Comparator) : candidate ∈ B (OriginalDisjointControl.row κ) :=
  ⟨admission (OriginalDisjointControl.row κ),sources κ,observations κ⟩

