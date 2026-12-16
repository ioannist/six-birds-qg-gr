import SixBirdsQGGR.Process.FeedbackKernelSelectors

/-! Discriminating reconstruction controls. Complement scaling and complex
orientation are substantive; algebraic reconstruction is not physical-image
membership or a complete-table feedback process. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.CalibratedObservation.Controls

theorem constant_zero_zero (c : ℂ) (r : ProductFrame.Settings) :
    decode 0 0 (fun _ => c) r=c := by
  simp [decode,decodeFirst,decodeSecond]

theorem constant_one_zero (c : ℂ) (r : ProductFrame.Settings) :
    decode 1 0 (fun _ => c) r=c/3 := by
  simp [decode,decodeFirst,decodeSecond,nsmul_eq_mul]
  ring

theorem constant_zero_one (c : ℂ) (r : ProductFrame.Settings) :
    decode 0 1 (fun _ => c) r=c/3 := by
  simp [decode,decodeFirst,decodeSecond,nsmul_eq_mul]
  ring

theorem constant_one_one (c : ℂ) (r : ProductFrame.Settings) :
    decode 1 1 (fun _ => c) r=c/9 := by
  simp [decode,decodeFirst,decodeSecond,nsmul_eq_mul]
  ring

def low : Wire := (0,0,0,0,0,0)
def high : Wire := (0,0,0,0,0,1)
def raw : CMatrix Wire Wire := Matrix.single low high Complex.I

theorem raw_imaginary_return (a b : Qubit) :
    reconstruct a b (fun r => MeasurementReturn.probability r a b 0 raw) low high=Complex.I := by
  rw [reconstruct_return]
  simp [raw]

theorem raw_not_transposed (a b : Qubit) :
    reconstruct a b (fun r => MeasurementReturn.probability r a b 0 raw)≠raw.transpose := by
  intro h
  have he := congrArg (fun W : CMatrix Wire Wire => W low high) h
  dsimp only at he
  rw [raw_imaginary_return] at he
  have hz : raw.transpose low high=0 := by simp [raw,low,high,Matrix.transpose_apply,Matrix.single_apply]
  rw [hz] at he
  exact Complex.I_ne_zero he

theorem complement_factor_required : decode 1 1 (fun _ => (1:ℂ)) (0,0,0)≠1 := by
  rw [constant_one_one]
  norm_num

end SixBirdsQGGR.Process.CalibratedObservation.Controls
