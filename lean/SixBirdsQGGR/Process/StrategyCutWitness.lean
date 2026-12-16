import SixBirdsQGGR.Process.StrategyCutReports

/-! The actual compiled finite strategy experiment, with all internal reports
retained upstream, returns the already checked physical witness interface.
This consumes the cut theorem, not a supplied cone or statistic equality. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.StrategyCut
open LocalOperation
variable {I E D : Type} [Fintype I] [Fintype E] [Fintype D]
  [DecidableEq I] [DecidableEq E] [DecidableEq D] (N : Data I E D)

def probability (r : ProductFrame.Settings) (a b f : Qubit) : ℂ :=
  Matrix.trace (LocalFrame.finalEffect r.2.2 f*rawOutput N a b
    (frameReports r.1 a) (frameReports r.2.1 b) N.initial.matrix)

theorem probability_feedback (r : ProductFrame.Settings) (a b f : Qubit) :
    probability N r a b f=Feedback.probability (context N) (slotA N) (slotB N) r a b f := by
  rw [Feedback.probability,context_output_return]
  change _ = Matrix.trace ((UnitaryPorts.Frame.refl Final).symm.action (LocalFrame.finalEffect r.2.2 f)*_)
  simp only [UnitaryPorts.Frame.symm,UnitaryPorts.Frame.refl,UnitaryPorts.Frame.action,
    Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  rfl

theorem probability_return (r : ProductFrame.Settings) (a b f : Qubit) :
    probability N r a b f=MeasurementReturn.probability r a b f
      (UnitaryPorts.matrix (Feedback.frozen (context N) a b)) := by
  rw [probability_feedback]
  exact Feedback.probability_return (context N) (slotA N) (slotB N)
    (slot_a_trusted N) (slot_b_trusted N) r a b f

theorem normalized (r : ProductFrame.Settings) :
    (∑ a:Qubit,∑ b:Qubit,∑ f:Qubit,probability N r a b f)=1 := by
  simp only [probability_feedback]
  exact Feedback.probability_normalized (context N) (slotA N) (slotB N)
    (slot_a_trusted N) (slot_b_trusted N) r

theorem probability_law (r : ProductFrame.Settings) (a b f : Qubit) :
    0≤probability N r a b f ∧ probability N r a b f≤1 := by
  rw [probability_feedback]
  exact Feedback.probability_law (context N) (slotA N) (slotB N)
    (slot_a_trusted N) (slot_b_trusted N) r a b f

def orderedProbability (reverse : Bool) (r : ProductFrame.Settings) (a b f : Qubit) : ℂ :=
  if reverse then probability N (Feedback.swapSettings r) b a f else probability N r a b f

theorem ordered_probability_feedback (reverse : Bool) (r : ProductFrame.Settings) (a b f : Qubit) :
    orderedProbability N reverse r a b f=
      Feedback.orderedProbability (context N) (slotA N) (slotB N) reverse r a b f := by
  cases reverse <;> simp only [orderedProbability,Feedback.orderedProbability,
    Bool.false_eq_true,ite_false,ite_true,probability_feedback]

def statistic (reverse : Bool) (H : CMatrix Wire Wire) : ℂ := ∑ r : ProductFrame.Settings,
  ((8*(ProductFrame.coefficient H r).re:ℝ):ℂ)*orderedProbability N reverse r 0 0 0

theorem statistic_return (reverse : Bool) (H : CMatrix Wire Wire) :
    statistic N reverse H=MeasurementReturn.measured H (Feedback.orderedMatrix (context N) reverse 0 0) := by
  simp only [statistic,ordered_probability_feedback]
  exact Feedback.ordered_statistic_return (context N) (slotA N) (slotB N)
    (slot_a_trusted N) (slot_b_trusted N) reverse H

theorem witness_nonnegative (reverse : Bool) : 0≤statistic N reverse WitnessModel.witness := by
  rw [statistic_return]
  exact MeasurementReturn.measured_cone_bound _ (Feedback.ordered_cone (context N) reverse 0 0)

theorem no_reference_witness (reverse : Bool) : statistic N reverse WitnessModel.witness≠-(1/16:ℂ) := by
  intro he
  have h := witness_nonnegative N reverse
  rw [he] at h
  have hr := (Complex.nonneg_iff.mp h).1
  norm_num [Complex.div_re] at hr

theorem retained_trace (a b : Qubit) (h k : History Qubit Qubit) (X : CMatrix I I) :
    Matrix.trace (rawRecordedOutput N a b h k X)=Matrix.trace (rawOutput N a b h k X) := by
  rw [← recorded_output_erasure]
  exact (trace_krausMap _ PublicRecord.erase_complete _).symm

end SixBirdsQGGR.Process.StrategyCut
