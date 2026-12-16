import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two Gram inequalities for writing orthogonal latch labels and for
resetting them into an orbit with a prescribed overlap. -/

namespace SixBirdsQGGR.Verdict.TemporalOrbitalProgram

noncomputable section

def pairNorm (c x y : ℂ) : ℝ :=
  ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * (star x * c * y).re

theorem pair_norm_bounds (c x y : ℂ) :
    (1 - ‖c‖) * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ pairNorm c x y ∧
      pairNorm c x y ≤ (1 + ‖c‖) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hreal := Complex.abs_re_le_norm (star x * c * y)
  rw [Complex.norm_mul, Complex.norm_mul, Complex.star_def, Complex.norm_conj] at hreal
  have hcross : 2 * (‖x‖ * ‖c‖ * ‖y‖) ≤ ‖c‖ * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    nlinarith [mul_nonneg (norm_nonneg c) (sq_nonneg (‖x‖ - ‖y‖))]
  have hinterval := abs_le.mp hreal
  unfold pairNorm
  simp only [← Complex.star_def] at hinterval
  constructor <;> nlinarith [hinterval.1, hinterval.2]

theorem load_contraction (c x y : ℂ) (p : ℝ) (hp : p ≤ 1 - ‖c‖) :
    p * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ pairNorm c x y := by
  exact (mul_le_mul_of_nonneg_right hp (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans
    (pair_norm_bounds c x y).1

theorem reset_contraction (c x y : ℂ) (p : ℝ)
    (hp : 0 ≤ p) (hbudget : p * (1 + ‖c‖) ≤ 1) :
    p * pairNorm c x y ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  calc
    _ ≤ p * ((1 + ‖c‖) * (‖x‖ ^ 2 + ‖y‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (pair_norm_bounds c x y).2 hp
    _ = (p * (1 + ‖c‖)) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := (mul_assoc _ _ _).symm
    _ ≤ _ := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hbudget (add_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖y‖))

end

end SixBirdsQGGR.Verdict.TemporalOrbitalProgram

#print axioms SixBirdsQGGR.Verdict.TemporalOrbitalProgram.pair_norm_bounds
#print axioms SixBirdsQGGR.Verdict.TemporalOrbitalProgram.load_contraction
#print axioms SixBirdsQGGR.Verdict.TemporalOrbitalProgram.reset_contraction
