import SixBirdsQGGR.Operational.TrustedFilterAlphabet
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! Checked analytic subgroup applications for the fixed six-symbol alphabet.
These do not yet prove finite-word ratio density or independent operational
event/preparation availability; those returns remain explicit obligations. -/
noncomputable section
namespace SixBirdsQGGR.Operational.TrustedFilter

theorem modulus_generators_dense :
    Dense (AddSubgroup.closure ({(1 : ℝ), Real.sqrt 2} : Set ℝ) : Set ℝ) := by
  rw [dense_addSubgroupClosure_pair_iff]
  simpa using irrational_sqrt_two

theorem phase_generators_dense :
    DenseRange (fun k : ℤ => (k • angle : AddCircle (2 * Real.pi))) := by
  rw [AddCircle.denseRange_zsmul_coe_iff]
  convert irrational_sqrt_two using 1
  dsimp [angle]
  field_simp

end SixBirdsQGGR.Operational.TrustedFilter
