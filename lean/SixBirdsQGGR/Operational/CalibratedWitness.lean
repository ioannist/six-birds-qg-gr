import SixBirdsQGGR.Operational.NominalSources
import SixBirdsQGGR.Process.MeasurementProbability

/-! The existing finite calibrated witness is returned to actual canonical
word probabilities on the physical operational quotient. A signed statistic
of separate legal events is not itself a single probability. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.Experiments.Physical.CalibratedWitness
open Process ProductFrame

def calibration (s : State) (r : Settings) (a b c : Qubit) : ℝ :=
  event s [.tomography r.1] [.tomography r.2.1] (a,()) (b,()) r.2.2 c

theorem calibration_return (s : State) (r : Settings) (a b c : Qubit) :
    calibration s r a b c=(MeasurementReturn.probability r a b c (matrix s)).re := by
  rw [calibration,event_return]
  simp only [TrustedLab.singleton_choi,TrustedLab.tomography_choi]
  rfl

theorem calibration_bounds (s : State) (r : Settings) (a b c : Qubit) :
    0 ≤ calibration s r a b c ∧ calibration s r a b c ≤ 1 :=
  event_bounds s [.tomography r.1] [.tomography r.2.1] (a,()) (b,()) r.2.2 c

theorem calibration_normalized (n : Nominal.Carrier) (r : Settings) :
    (∑ a : Qubit, ∑ b : Qubit, ∑ c : Qubit, calibration n.val r a b c)=1 := by
  simp_rw [calibration_return,← Nominal.source_matrix n]
  have he := congrArg Complex.re (MeasurementReturn.probability_normalized r
    (Nominal.source n).target (Nominal.source n).normalized (Nominal.source n).control)
  simpa only [Complex.re_sum,Complex.one_re] using he

def weight (r : Settings) : ℝ := 8*(coefficient WitnessModel.witness r).re
def statistic (s : State) : ℝ := ∑ r : Settings, weight r * calibration s r 0 0 0

theorem statistic_return (s : State) : statistic s=(WitnessModel.readout (matrix s)).re := by
  unfold statistic weight
  simp_rw [calibration_return]
  have he := congrArg Complex.re (MeasurementReturn.witness_return (matrix s))
  simpa only [MeasurementReturn.measured,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using he

theorem statistic_nominal (n : Nominal.PositiveCarrier) :
    statistic n.val.val=(WitnessModel.readout (Nominal.positiveRepresent n).val).re :=
  statistic_return n.val.val

theorem statistic_tree_return (s : State) (T : InstrumentTrees.Protocol)
    (l : InstrumentTrees.Leaves T) :
    statistic (advance s T l)=
      (WitnessModel.readout (InstrumentTrees.branch T l (matrix s))).re := by
  rw [statistic_return,advance_return]

theorem statistic_cone_bound (s : State) (h : CausalCone (matrix s)) : 0 ≤ statistic s := by
  rw [statistic_return]
  have hp := MeasurementReturn.measured_cone_bound (matrix s) h
  rw [MeasurementReturn.witness_return] at hp
  exact (Complex.nonneg_iff.mp hp).1

end SixBirdsQGGR.Operational.Experiments.Physical.CalibratedWitness
