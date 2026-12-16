import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum

/-! The chronological force return and scalar feedback estimate used by the
held guide comparison. The model supplies the transported derivative and the
bound on the integral of the envelope. -/

open MeasureTheory Set

set_option autoImplicit false

namespace SixBirdsQGGR.Integration.JointHeldFeedback

/-- Integrating the derivative of the transported partial force accounts for
both endpoints and subtracts its residual on the same trajectory. -/
theorem chronological_force_return
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (transported source residual : ℝ → E) (a b : ℝ)
    (hderiv : ∀ t ∈ uIcc a b, HasDerivAt transported (source t + residual t) t)
    (hsource : IntervalIntegrable source volume a b)
    (hresidual : IntervalIntegrable residual volume a b) :
    (∫ t in a..b, source t) = transported b - transported a - ∫ t in a..b, residual t := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hsource.add hresidual)
  rw [intervalIntegral.integral_add hsource hresidual] at h
  exact eq_sub_of_add_eq h

/-- A continuous nonnegative envelope can pay both feedback terms. Its time
integral appears in the gain, including when the nonlinear estimate is first
reduced to a scalar bound on the norm of a carried vector. -/
theorem continuous_feedback_bound (envelope error : ℝ → ℝ) (budget finish : ℝ)
    (henvelope : Continuous envelope) (herror : Continuous error)
    (hnonneg : ∀ t ∈ Icc 0 finish, 0 ≤ envelope t)
    (hineq : ∀ t ∈ Icc 0 finish,
      error t ≤ budget + ∫ s in (0 : ℝ)..t, envelope s * error s) :
    ∀ t ∈ Icc 0 finish, error t ≤ budget * Real.exp (∫ s in (0 : ℝ)..t, envelope s) := by
  let integral (f : ℝ → ℝ) (t : ℝ) := ∫ s in (0 : ℝ)..t, f s
  have integral_deriv (f : ℝ → ℝ) (hf : Continuous f) (t : ℝ) :
      HasDerivAt (integral f) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  let a := integral envelope
  let b := integral (fun s => envelope s * error s)
  let product (s : ℝ) := Real.exp (-a s) * (budget + b s)
  have ha (s : ℝ) : HasDerivAt a (envelope s) s := integral_deriv _ henvelope s
  have hb (s : ℝ) : HasDerivAt b (envelope s * error s) s :=
    integral_deriv _ (henvelope.mul herror) s
  have hproduct (s : ℝ) : HasDerivAt product
      (Real.exp (-a s) * (envelope s * (error s - (budget + b s)))) s := by
    convert ((ha s).neg.exp.mul ((hb s).const_add budget)) using 1
    simp only [Pi.neg_apply]
    ring
  have hanti : AntitoneOn product (Icc 0 finish) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 finish)
    · exact fun s _ => (hproduct s).continuousAt.continuousWithinAt
    · exact fun s _ => (hproduct s).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hproduct s).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
        (mul_nonpos_of_nonneg_of_nonpos (hnonneg _ hs') (sub_nonpos.mpr (hineq _ hs')))
  intro t ht
  have hp : product t ≤ budget := by
    have h := hanti (show (0 : ℝ) ∈ Icc 0 finish from ⟨le_rfl, ht.1.trans ht.2⟩) ht ht.1
    simpa [product, a, b, integral] using h
  have h := mul_le_mul_of_nonneg_left hp (Real.exp_nonneg (a t))
  change Real.exp (a t) * (Real.exp (-a t) * (budget + b t)) ≤ _ at h
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h
  exact (hineq _ ht).trans (by simpa [mul_comm] using h)

/-- The original held aperture follows from the certified joint feedback
gain, the verified entrance, and the stated aggregate residual allowance. -/
theorem original_held_aperture (error tail : ℝ)
    (herror : error ≤ (777 / 100 : ℝ) *
      (468 / 10000000 + 23 / 10000000000 + (1051 / 1000) * (4 / 100000000000) +
        84 / 10000000))
    (htail : tail ≤ 24 / 1000000000000) :
    error + tail < 43 / 100000 := by
  refine (add_le_add herror htail).trans_lt ?_
  norm_num

end SixBirdsQGGR.Integration.JointHeldFeedback

#print axioms SixBirdsQGGR.Integration.JointHeldFeedback.chronological_force_return
#print axioms SixBirdsQGGR.Integration.JointHeldFeedback.continuous_feedback_bound
#print axioms SixBirdsQGGR.Integration.JointHeldFeedback.original_held_aperture
