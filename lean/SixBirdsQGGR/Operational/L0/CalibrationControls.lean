import SixBirdsQGGR.Operational.L0.FailedCarriers

/-! Actual original calibration: chronological B*A versus A*B at |0>,
noncommutation, the supplied native context letters, and unnormalized inverse.
These are exact scalar probability statements on the original Data domain. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.History.OriginalCalibrationControls
open Process Wiring

theorem calibrated_overlap :
    kernel WitnessModel.target (singleChoi unitaryA) (singleChoi unitaryB) 1 0 1 =
      (1+Complex.I)/2 := by simpa using canonical_kernel 0 1

theorem calibration_noncommuting : unitaryA*unitaryB ≠ unitaryB*unitaryA := by
  intro h
  have he := commuting_kernel WitnessModel.target WitnessModel.target_normalized
    unitaryA unitaryB unitary_a_complete unitary_b_complete h 0 1
  rw [calibrated_overlap] at he
  have hr := congrArg Complex.re he
  norm_num at hr

theorem calibration_native_context (s : Data) :
    Protocols.probability s WitnessModel.target [.canonicalA] [.canonicalB] (0,()) (0,())
      .discard 0 .interference 0 = contextReadout s := Protocols.context_protocol s

def zOne (s : Data) : ℝ :=
  Wiring.probability s WitnessModel.target (singleChoi 1) (singleChoi 1) 1 .sector 1

theorem z_one_readout (s : Data) : zOne s=s.1 1 := by
  simp [zOne,Wiring.probability,response_sector,identity_kernel,weight]

def measuredMass (s : Data) : ℝ := zReadout s+zOne s

theorem measured_mass_return (s : Data) : measuredMass s=mass s := by
  rw [measuredMass,z_readout,z_one_readout]
  rfl

theorem unnormalized_inverse (s : Data) :
    s.1 0=zReadout s ∧ s.1 1=measuredMass s-zReadout s ∧
    s.2.re=xReadout s-measuredMass s/2 ∧
    s.2.im=measuredMass s/2+xReadout s-2*contextReadout s := by
  rw [measured_mass_return,z_readout,x_readout,context_readout]
  dsimp [mass]
  constructor
  · rfl
  constructor
  · ring
  constructor <;> ring

theorem normalized_inverse (s : Data) (hs : History.Normalized s) :
    s.1 0=zReadout s ∧ s.1 1=1-zReadout s ∧
    s.2.re=xReadout s-1/2 ∧ s.2.im=1/2+xReadout s-2*contextReadout s := by
  have h := unnormalized_inverse s
  simpa only [measured_mass_return,show mass s=1 from hs] using h

end SixBirdsQGGR.Operational.History.OriginalCalibrationControls
