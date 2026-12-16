import SixBirdsQGGR.Process.SwitchCausalCompletion

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.CausalCompletion
open MeasurementReturn LocalFrame

/-- Canonical negative-witness experiment; one sampler covers all 16 cubed
setting triples and all eight events, keeping their original labels. -/
def frameSampler : Sampler Setting Setting Setting Qubit Qubit Qubit :=
  switchSampler WitnessModel.target WitnessModel.target_normalized instrument instrument
    instrument_positive instrument_positive instrument_total_tp instrument_total_tp
    WitnessModel.control finalEffect final_positive

theorem frameSampler_return (x y z a b f) :
    frameSampler.joint x y z a b f =
      (MeasurementReturn.probability (x,y,z) a b f WitnessModel.coherent).re := by
  exact switchSampler_return WitnessModel.target WitnessModel.target_normalized instrument instrument
    instrument_positive instrument_positive instrument_total_tp instrument_total_tp
    WitnessModel.control finalEffect final_positive final_complete x y z a b f

theorem frameSampler_half_selector : frameSampler.weight = 1/2 := by
  change (WitnessModel.control.matrix 0 0).re = 1/2
  rw [WitnessModel.control_entry]
  norm_num

/-- Dropping trust allows a causal sampler to reproduce the actual signed witness.
Thus its labels cannot retain their calibrated local quantum meanings. -/
theorem frameSampler_negative_statistic :
    (∑ r : ProductFrame.Settings, (8*(ProductFrame.coefficient WitnessModel.witness r).re) *
      frameSampler.joint r.1 r.2.1 r.2.2 0 0 0) = -(1/16 : ℝ) := by
  have h := congrArg Complex.re MeasurementReturn.measured_coherent
  simp only [MeasurementReturn.measured,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
  simpa [frameSampler_return] using h

/-- The classical label model cannot also be a trusted causally separable
quantum process with those same declared calibrated meanings. -/
theorem frameSampler_no_trusted_cone :
    ¬ ∃ W : CMatrix Wire Wire, CausalCone W ∧
      ∀ r : ProductFrame.Settings, ∀ a b f : Qubit,
        MeasurementReturn.probability r a b f W =
          (frameSampler.joint r.1 r.2.1 r.2.2 a b f : ℂ) := by
  rintro ⟨W,hW,h⟩
  have hp := (Complex.nonneg_iff.mp (MeasurementReturn.measured_cone_bound W hW)).1
  have he : (MeasurementReturn.measured WitnessModel.witness W).re = -(1/16 : ℝ) := by
    simp only [MeasurementReturn.measured,h,Complex.re_sum,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero]
    exact frameSampler_negative_statistic
  rw [he] at hp
  norm_num at hp

theorem frameSampler_complete_total (x y z) :
    (∑ a, ∑ b, ∑ f, frameSampler.joint x y z a b f) = 1 :=
  frameSampler.joint_normalized x y z

end SixBirdsQGGR.Process.CausalCompletion
