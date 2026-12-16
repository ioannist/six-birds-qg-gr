import Mathlib

noncomputable section
open Set MeasureTheory
open scoped Interval
namespace SixBirdsQGGR.Routes.TaylorRemainder

/-- One FTC application integrates a radial power estimate, in either endpoint
orientation, retaining its exact denominator. No derivative beyond g is used. -/
theorem primitive_radial_bound (F g : ℝ → ℝ) (μ x C : ℝ) (n : ℕ) (hC : 0≤C)
 (hd : ∀ t ∈ uIcc μ x, HasDerivAt F (g t) t)
 (hi : IntervalIntegrable g volume μ x)
 (hb : ∀ t ∈ uIcc μ x, |g t|≤C*|t-μ|^n) :
 |F x-F μ|≤C*|x-μ|^(n+1)/(n+1) := by
 have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
 have hBi : IntervalIntegrable (fun t:ℝ=>C*|t-μ|^n) volume μ x :=
  (continuous_const.mul ((continuous_id.sub continuous_const).abs.pow n)).intervalIntegrable μ x
 have hba : ∀ᵐ t ∂volume.restrict (uIoc μ x), ‖g t‖≤C*|t-μ|^n := by
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  simpa only [Real.norm_eq_abs] using hb t (uIoc_subset_uIcc ht)
 calc
  |F x-F μ| = ‖∫ t in μ..x, g t‖ := by rw [hf]; rfl
  _ ≤ |∫ t in μ..x, C*|t-μ|^n| :=
    intervalIntegral.norm_integral_le_abs_of_norm_le hba hBi
  _ = C*|x-μ|^(n+1)/(n+1) := by
   rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc,integral_const_mul,
     integral_pow_abs_sub_uIoc]
   rw [abs_of_nonneg (mul_nonneg hC (div_nonneg (pow_nonneg (abs_nonneg _) _) (by positivity)))]
   ring

end SixBirdsQGGR.Routes.TaylorRemainder
