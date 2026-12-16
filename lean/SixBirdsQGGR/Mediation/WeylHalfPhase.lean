import SixBirdsQGGR.Mediation.WeylMediatorPhase

/-! Authored, unexecuted Source. An actual power of the exponential Weyl
phase has unit modulus and nonpositive real part on every Fin d with d>=2.
This pays the analytic phase hypothesis for PhaseToCnot; it assumes neither
the sign of the real part nor a native CNOT. The scalar d=1 case is excluded
explicitly. Genuine parent qualification and strict checking remain due. -/
noncomputable section

namespace SixBirdsQGGR.Mediation.WeylHalfPhase
open WeylMediatorPhase

def halfPhase (d : ℕ) : ℂ := omega d ^ (d / 2)

theorem halving_bounds (d : ℕ) (hd : 2 ≤ d) :
    2 * (d / 2) ≤ d ∧ d ≤ 4 * (d / 2) := by
  omega

theorem angle_bounds (d : ℕ) (hd : 2 ≤ d) :
    Real.pi / 2 ≤ 2 * Real.pi * ((d / 2 : ℕ) : ℝ) / (d : ℝ) ∧
      2 * Real.pi * ((d / 2 : ℕ) : ℝ) / (d : ℝ) ≤ Real.pi := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  obtain ⟨h₂, h₄⟩ := halving_bounds d hd
  have h₂R : (2 : ℝ) * ((d / 2 : ℕ) : ℝ) ≤ d := by exact_mod_cast h₂
  have h₄R : (d : ℝ) ≤ 4 * ((d / 2 : ℕ) : ℝ) := by exact_mod_cast h₄
  constructor
  · apply (le_div_iff₀ hdR).2
    nlinarith [mul_le_mul_of_nonneg_left h₄R (le_of_lt Real.pi_pos)]
  · apply (div_le_iff₀ hdR).2
    nlinarith [mul_le_mul_of_nonneg_left h₂R (le_of_lt Real.pi_pos)]

theorem halfPhase_normSq (d : ℕ) : Complex.normSq (halfPhase d) = 1 := by
  have hu := unit_pow (omega d) (omega_unit d) (d / 2)
  have hcast : (Complex.normSq (halfPhase d) : ℂ) = 1 := by
    rw [Complex.normSq_eq_conj_mul_self]
    simpa only [halfPhase, Complex.star_def] using hu
  exact_mod_cast hcast

theorem halfPhase_re_nonpos (d : ℕ) (hd : 2 ≤ d) : (halfPhase d).re ≤ 0 := by
  rw [halfPhase, omega_pow, Complex.exp_ofReal_mul_I_re]
  obtain ⟨hl, hu⟩ := angle_bounds d hd
  apply Real.cos_nonpos_of_pi_div_two_le_of_le hl
  linarith [Real.pi_pos]

theorem actual_phase_inputs (d : ℕ) (hd : 2 ≤ d) :
    Complex.normSq (halfPhase d) = 1 ∧ (halfPhase d).re ≤ 0 :=
  ⟨halfPhase_normSq d, halfPhase_re_nonpos d hd⟩

end SixBirdsQGGR.Mediation.WeylHalfPhase

#print axioms SixBirdsQGGR.Mediation.WeylHalfPhase.halving_bounds
#print axioms SixBirdsQGGR.Mediation.WeylHalfPhase.angle_bounds
#print axioms SixBirdsQGGR.Mediation.WeylHalfPhase.halfPhase_normSq
#print axioms SixBirdsQGGR.Mediation.WeylHalfPhase.halfPhase_re_nonpos
#print axioms SixBirdsQGGR.Mediation.WeylHalfPhase.actual_phase_inputs
