import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Real.Basic

namespace SixBirdsQGGR.Mediation.MixedPreparationOrbit

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

private theorem zero_addends (a b : W) (h_add : a + b = 0) (h_sub : a - b = 0) :
    a = 0 ∧ b = 0 := by
  have hab : a = b := sub_eq_zero.mp h_sub
  have htwo : (2 : ℝ) • b = 0 := by
    rw [two_smul]
    simpa only [hab] using h_add
  have hb : b = 0 := by
    calc
      b = (1 : ℝ) • b := (one_smul ℝ b).symm
      _ = ((2 : ℝ)⁻¹ * 2) • b := by rw [inv_mul_cancel₀ two_ne_zero]
      _ = 0 := by rw [mul_smul, htwo, smul_zero]
  exact ⟨hab.trans hb, hb⟩

/-- An annihilating readout on both actual sign choices annihilates
the even and odd preparation components separately. -/
theorem map_zero_of_opposite_signs (F : V →ₗ[ℝ] W) (even odd : V)
    (h_add : F (even + odd) = 0) (h_sub : F (even - odd) = 0) :
    F even = 0 ∧ F odd = 0 :=
  zero_addends (F even) (F odd) (by simpa only [map_add] using h_add)
    (by simpa only [map_sub] using h_sub)

/-- The four signed preparations from two commuting local involutions
determine all parity components for every linear readout. -/
theorem map_zero_of_four_signs (F : V →ₗ[ℝ] W) (v₀ vA vB vAB : V)
    (h_pp : F ((v₀ + vA) + (vB + vAB)) = 0)
    (h_pm : F ((v₀ + vA) - (vB + vAB)) = 0)
    (h_mp : F ((v₀ - vA) + (vB - vAB)) = 0)
    (h_mm : F ((v₀ - vA) - (vB - vAB)) = 0) :
    F v₀ = 0 ∧ F vA = 0 ∧ F vB = 0 ∧ F vAB = 0 := by
  obtain ⟨ha, hb⟩ := map_zero_of_opposite_signs F _ _ h_pp h_pm
  obtain ⟨hc, hd⟩ := map_zero_of_opposite_signs F _ _ h_mp h_mm
  obtain ⟨h₀, hA⟩ := map_zero_of_opposite_signs F _ _ ha hc
  obtain ⟨hB, hAB⟩ := map_zero_of_opposite_signs F _ _ hb hd
  exact ⟨h₀, hA, hB, hAB⟩

end SixBirdsQGGR.Mediation.MixedPreparationOrbit

#print axioms SixBirdsQGGR.Mediation.MixedPreparationOrbit.map_zero_of_opposite_signs
#print axioms SixBirdsQGGR.Mediation.MixedPreparationOrbit.map_zero_of_four_signs
