import SixBirdsQGGR.Routes.TaylorPrimitive

noncomputable section
open Set MeasureTheory
open scoped Interval
namespace SixBirdsQGGR.Routes.TaylorRemainder

def residual (f : ℝ → ℝ) (μ κ : ℝ) (t : ℝ) : ℝ :=
 f t-f μ-deriv f μ*(t-μ)-(κ/2)*(t-μ)^2

def residualDeriv (f : ℝ → ℝ) (μ κ : ℝ) (t : ℝ) : ℝ :=
 deriv f t-deriv f μ-κ*(t-μ)

/-- Actual first- and second-derivative data on a closed interval, with the
second derivative continuous there, is sufficient local C² regularity. -/
theorem radial_taylor_bound (f : ℝ → ℝ) (μ x κ M : ℝ) (hM : 0≤M)
 (hD : ∀ t ∈ uIcc μ x, HasDerivAt f (deriv f t) t)
 (hDD : ∀ t ∈ uIcc μ x, HasDerivAt (deriv f) (deriv (deriv f) t) t)
 (hC : ContinuousOn (deriv (deriv f)) (uIcc μ x))
 (hcurv : ∀ t ∈ uIcc μ x, |deriv (deriv f) t-κ|≤M*|t-μ|) :
 |residual f μ κ x|≤(M/6)*|x-μ|^3 := by
 have hG (t : ℝ) (ht : t ∈ uIcc μ x) :
  HasDerivAt (residualDeriv f μ κ) (deriv (deriv f) t-κ) t := by
  have h := ((hDD t ht).sub_const (deriv f μ)).sub
    (((hasDerivAt_id t).sub_const μ).const_mul κ)
  convert h using 1 <;> simp [residualDeriv] <;> ring
 have hF (t : ℝ) (ht : t ∈ uIcc μ x) :
  HasDerivAt (residual f μ κ) (residualDeriv f μ κ t) t := by
  have h := (((hD t ht).sub_const (f μ)).sub
    (((hasDerivAt_id t).sub_const μ).const_mul (deriv f μ))).sub
    ((((hasDerivAt_id t).sub_const μ).pow 2).const_mul (κ/2))
  convert h using 1 <;> simp [residual,residualDeriv] <;> ring
 have hG_bound (y : ℝ) (hy : y ∈ uIcc μ x) :
  |residualDeriv f μ κ y|≤(M/2)*|y-μ|^2 := by
  have hsub := uIcc_subset_uIcc_left hy
  have hi : IntervalIntegrable (fun t=>deriv (deriv f) t-κ) volume μ y :=
    ((hC.mono hsub).sub continuousOn_const).intervalIntegrable
  have h := primitive_radial_bound (residualDeriv f μ κ) (fun t=>deriv (deriv f) t-κ)
    μ y M 1 hM (fun t ht=>hG t (hsub ht)) hi
    (fun t ht=>by simpa only [pow_one] using hcurv t (hsub ht))
  have hz : residualDeriv f μ κ μ=0 := by simp [residualDeriv]
  rw [hz,sub_zero] at h
  convert h using 1 <;> ring
 have hi : IntervalIntegrable (residualDeriv f μ κ) volume μ x :=
  (HasDerivAt.continuousOn hG).intervalIntegrable
 have h := primitive_radial_bound (residual f μ κ) (residualDeriv f μ κ)
   μ x (M/2) 2 (by positivity) hF hi hG_bound
 have hz : residual f μ κ μ=0 := by simp [residual]
 rw [hz,sub_zero] at h
 convert h using 1 <;> ring

end SixBirdsQGGR.Routes.TaylorRemainder
