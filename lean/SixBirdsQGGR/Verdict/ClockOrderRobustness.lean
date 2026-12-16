import SixBirdsQGGR.Verdict.OriginalTOPlusCore
import SixBirdsQGGR.Verdict.TemporalTest

/-! The two original chronological products send the same equal-amplitude
input to different basis lines. The original tested settings recover the
signed \(Z\)-correlator contrast without an extra setting. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker
namespace SixBirdsQGGR.Verdict.ClockOrderRobustness
open Process OriginalTOPlusCore

theorem first_order_equal_amplitudes :
    (localBranch (0 : Qubit)).mulVec (fun _ => (1 : ℂ)) =
      fun j => if j = 0 then 1 + Complex.I else 0 := by
  funext j
  fin_cases j <;>
    norm_num [localBranch, a, b, Mediation.Classification.pauliX, Matrix.mulVec,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

theorem reversed_order_equal_amplitudes :
    (localBranch (1 : Qubit)).mulVec (fun _ => (1 : ℂ)) =
      fun j => if j = 1 then 1 + Complex.I else 0 := by
  funext j
  fin_cases j <;>
    norm_num [localBranch, a, b, Mediation.Classification.pauliX, Matrix.mulVec,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

theorem original_setting_difference :
    ((Real.sqrt 2 : ℂ)) • (TemporalTest.c11 - TemporalTest.c10) =
      (2 : ℂ) • TemporalTest.z := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  unfold TemporalTest.c11 TemporalTest.c10
  rw [← smul_sub, smul_smul, mul_inv_cancel₀ hs, one_smul, two_smul]
  abel

end SixBirdsQGGR.Verdict.ClockOrderRobustness
