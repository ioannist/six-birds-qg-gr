import SixBirdsQGGR.Continuum.KerrSeparatedPotentials
import Mathlib.Tactic.Positivity

/-!
P5372 SOURCE ONLY. Original milestone V2.C2.FAMILY.
Finite-affine radial boundedness on retained actual full real4 Kerr EF
coordinate curves. Both s^2=1 signs, every real regular nonpolar radius,
no Delta inverse, radial sign restriction, or mass normalization.
The final constant uses actual BASE-TIME mass/E/Phi/Q, whose conservation
is earned from the accepted closed-interval potential theorem.
No global radius/potential bridge across polar/corner/chart exits is assumed
or claimed. This is not Carter endpoint classification or maximality.
Root owns the sole compiler and axiom checks; none were run here.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set
open scoped Classical

namespace SixBirdsQGGR.Continuum.C2KerrFiniteAffineRadialBounds
open C2AmbientLorentzChartConnection (E4 Gamma)
open C2KerrCyclicFirstIntegrals (kerrMetric regularDomain energy angularMomentum)
open C2KerrCarterQuadraticIntegral (massSquared carterQ)
open C2KerrSeparatedPotentials (radialPotential)
open C2KerrEquatorialDerivativeBridges (Sigma)

def radialB (a E Φ Q : ℝ) : ℝ := (Φ-a*E)^2+Q
def radialC4 (μ E : ℝ) : ℝ := E^2-μ
def radialC3 (M μ : ℝ) : ℝ := 2*M*μ
def radialC2 (a μ E Φ Q : ℝ) : ℝ :=
  2*E*(E*a^2-a*Φ)-a^2*μ-radialB a E Φ Q
def radialC1 (M a E Φ Q : ℝ) : ℝ := 2*M*radialB a E Φ Q
def radialC0 (a E Φ Q : ℝ) : ℝ :=
  (E*a^2-a*Φ)^2-a^2*radialB a E Φ Q

/-- One plus the literal quartic's absolute coefficient sum. -/
def radialCoefficientBound (M a μ E Φ Q : ℝ) : ℝ :=
  1+|radialC4 μ E|+|radialC3 M μ|+|radialC2 a μ E Φ Q|+
    |radialC1 M a E Φ Q|+|radialC0 a E Φ Q|

/-- Coarse explicit speed bound, avoiding a square-root branch. -/
def radialSpeedBound (M a μ E Φ Q : ℝ) : ℝ :=
  radialCoefficientBound M a μ E Φ Q+1

/-- Only actual base-time readouts enter this constant. -/
def baseRadialSpeedBound (s M a : ℝ) (q v : ℝ → E4) (base : ℝ) : ℝ :=
  radialSpeedBound M a (massSquared s M a (q base) (v base))
    (energy s M a (q base) (v base))
    (angularMomentum s M a (q base) (v base))
    (carterQ s M a (q base) (v base))

private theorem coefficientBound_ge_one (M a μ E Φ Q : ℝ) :
    1 ≤ radialCoefficientBound M a μ E Φ Q := by
  unfold radialCoefficientBound
  linarith [abs_nonneg (radialC4 μ E), abs_nonneg (radialC3 M μ),
    abs_nonneg (radialC2 a μ E Φ Q), abs_nonneg (radialC1 M a E Φ Q),
    abs_nonneg (radialC0 a E Φ Q)]

private theorem literal_quartic (M a μ E Φ Q r : ℝ) :
    radialPotential M a μ E Φ Q r =
      radialC4 μ E*r^4+radialC3 M μ*r^3+radialC2 a μ E Φ Q*r^2+
        radialC1 M a E Φ Q*r+radialC0 a E Φ Q := by
  unfold radialPotential C2KerrHorizonTransition.Delta radialC4 radialC3
    radialC2 radialC1 radialC0 radialB
  ring

/-- Literal polynomial estimate for arbitrary real parameters and BOTH
radial signs. No causal or Delta-sign premise is needed. -/
theorem radialPotential_quartic_bound (M a μ E Φ Q r : ℝ) (hr : 1 ≤ |r|) :
    radialPotential M a μ E Φ Q r ≤ radialCoefficientBound M a μ E Φ Q*r^4 := by
  have term (c : ℝ) (n : ℕ) (hn : n ≤ 4) : c*r^n ≤ |c| *r^4 := by
    calc
      c*r^n ≤ |c*r^n| := le_abs_self _
      _ = |c| *|r|^n := by rw [abs_mul, abs_pow]
      _ ≤ |c| *|r|^4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hn) (abs_nonneg _)
      _ = |c| *r^4 := by rw [←abs_pow, abs_of_nonneg (by positivity : 0 ≤ r^4)]
  have h4 := term (radialC4 μ E) 4 (by norm_num)
  have h3 := term (radialC3 M μ) 3 (by norm_num)
  have h2 := term (radialC2 a μ E Φ Q) 2 (by norm_num)
  have h1 := term (radialC1 M a E Φ Q) 1 (by norm_num)
  have h0 := term (radialC0 a E Φ Q) 0 (by norm_num)
  rw [literal_quartic]
  unfold radialCoefficientBound
  norm_num only [pow_zero, pow_one, mul_one] at h1 h0
  nlinarith [show 0 ≤ r^4 by positivity]

private theorem speed_of_radial_square (M a μ E Φ Q : ℝ) (x v : E4)
    (hr : 1 ≤ |x 1|)
    (hR : (Sigma a x)^2*(v 1)^2 = radialPotential M a μ E Φ Q (x 1)) :
    |v 1| ≤ radialSpeedBound M a μ E Φ Q := by
  have hr2 : 1 ≤ (x 1)^2 := by
    simpa (config := {congrConsts := false}) only [one_pow, sq_abs] using (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hr 2)
  have hS : (x 1)^2 ≤ Sigma a x := by
    dsimp only [C2KerrEquatorialDerivativeBridges.Sigma]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg a) (sq_nonneg (Real.cos (x 2))))
  have hS2 : (x 1)^4 ≤ (Sigma a x)^2 := by
    have hm := mul_nonneg (sub_nonneg.mpr hS)
      (show 0 ≤ Sigma a x+(x 1)^2 by linarith [sq_nonneg (x 1)])
    nlinarith
  have hr4 : 0 < (x 1)^4 := by
    nlinarith [sq_nonneg ((x 1)^2-1)]
  have hprod : (x 1)^4*(v 1)^2 ≤
      (x 1)^4*radialCoefficientBound M a μ E Φ Q := by
    have hm := mul_le_mul_of_nonneg_right hS2 (sq_nonneg (v 1))
    have hbound := radialPotential_quartic_bound M a μ E Φ Q (x 1) hr
    nlinarith [hR]
  have hv2 : (v 1)^2 ≤ radialCoefficientBound M a μ E Φ Q :=
    le_of_mul_le_mul_left hprod hr4
  have hC := coefficientBound_ge_one M a μ E Φ Q
  unfold radialSpeedBound
  by_contra h
  have hv : radialCoefficientBound M a μ E Φ Q+1 < |v 1| := lt_of_not_ge h
  nlinarith [sq_abs (v 1), sq_nonneg (|v 1|-1)]

/-- Uniform actual radial speed outside the compact radial band. The square
equation is earned from the SAME literal metric, not supplied as a premise. -/
theorem radial_speed_bound_actual (s M a : ℝ) (hs : s^2=1) (x v : E4)
    (hx : x ∈ regularDomain a) (hr : 1 ≤ |x 1|) :
    |v 1| ≤ radialSpeedBound M a (massSquared s M a x v)
      (energy s M a x v) (angularMomentum s M a x v) (carterQ s M a x v) := by
  exact speed_of_radial_square M a _ _ _ _ x v hr
    (C2KerrSeparatedPotentials.radial_squared_actual s M a hs x v hx)

/-- Genuine finite-time barrier. Derivatives may be arbitrarily large where
|f|<1. For EACH t<tau the proof earns a closed-interval fence on [base,t],
then gives ONE bound independent of t. No endpoint differentiability or
global derivative bound is supplied. -/
theorem finite_interval_radius_barrier (f d : ℝ → ℝ) (base tau K : ℝ)
    (hK : 0 ≤ K)
    (hf : ∀ t ∈ Ico base tau, HasDerivAt f (d t) t)
    (hd : ∀ t ∈ Ico base tau, 1 ≤ |f t| → |d t| ≤ K) :
    ∀ t ∈ Ico base tau,
      |f t| ≤ max 1 |f base|+(K+1)*(tau-base) := by
  intro t ht
  have hsub : Icc base t ⊆ Ico base tau :=
    fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩
  let B : ℝ → ℝ := fun u => max 1 |f base|+(K+1)*(u-base)
  have hB (u : ℝ) : HasDerivAt B (K+1) u := by
    simpa (config := {congrConsts := false}) only [mul_one] using
      (((hasDerivAt_id u).sub_const base).const_mul (K+1)).const_add (max 1 |f base|)
  have hstart : ‖f base‖ ≤ B base := by
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs, B, sub_self, mul_zero, add_zero] using
      (le_max_right (1:ℝ) |f base|)
  have hcont : ContinuousOn f (Icc base t) :=
    fun u hu => (hf u (hsub hu)).continuousAt.continuousWithinAt
  have hder : ∀ u ∈ Ico base t, HasDerivWithinAt f (d u) (Ici u) u :=
    fun u hu => (hf u (hsub (mem_Icc_of_Ico hu))).hasDerivWithinAt
  have hbound : ∀ u ∈ Ico base t, ‖f u‖ = B u → ‖d u‖ < K+1 := by
    intro u hu heq
    have hb : 1 ≤ B u := by
      have hm := mul_nonneg (by linarith : 0 ≤ K+1) (sub_nonneg.mpr hu.1)
      dsimp only [B]
      linarith [le_max_left (1:ℝ) |f base|]
    have hout : 1 ≤ |f u| := by
      rw [←heq] at hb
      simpa (config := {congrConsts := false}) only [Real.norm_eq_abs] using hb
    have hdu := hd u (hsub (mem_Icc_of_Ico hu)) hout
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs] using (lt_of_le_of_lt hdu (by linarith : K < K+1))
  have fence := image_norm_le_of_norm_deriv_right_lt_deriv_boundary
    hcont hder hstart hB hbound (right_mem_Icc.mpr ht.1)
  have htime : (K+1)*(t-base) ≤ (K+1)*(tau-base) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (le_of_lt ht.2) base) (by linarith)
  change ‖f t‖ ≤ B t at fence
  rw [Real.norm_eq_abs] at fence
  dsimp only [B] at fence
  linarith

/-- Actual affine radial nonescape on a retained regular nonpolar EF interval.
The constants are the actual base-time mass/E/Phi/Q. For every pre-exit t,
the accepted closed-interval theorem earns their conservation on [base,t].
Both EF signs/all real radii/horizons/turning points are retained. This gives
a uniform radial bound as t approaches finite tau, not global chart coverage. -/
theorem actual_radius_bounded_before_finite_time (s M a : ℝ) (hs : s^2=1)
    (q v : ℝ → E4) (base tau : ℝ)
    (hQ : ∀ t ∈ Ico base tau, q t ∈ regularDomain a)
    (hq : ∀ t ∈ Ico base tau, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ Ico base tau,
      HasDerivAt v (-Gamma (kerrMetric s M a) (q t) (v t) (v t)) t) :
    ∀ t ∈ Ico base tau,
      |q t 1| ≤ max 1 |q base 1|+(baseRadialSpeedBound s M a q v base+1)*(tau-base) := by
  have hK : 0 ≤ baseRadialSpeedBound s M a q v base := by
    unfold baseRadialSpeedBound radialSpeedBound
    have h := coefficientBound_ge_one M a
      (massSquared s M a (q base) (v base)) (energy s M a (q base) (v base))
      (angularMomentum s M a (q base) (v base)) (carterQ s M a (q base) (v base))
    linarith
  have hrad : ∀ t ∈ Ico base tau, HasDerivAt (fun u => q u 1) (v t 1) t := by
    intro t ht
    simpa (config := {congrConsts := false}) only [Function.comp_apply, ContinuousLinearMap.proj_apply] using
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4) : E4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hq t ht))
  apply finite_interval_radius_barrier (fun t => q t 1) (fun t => v t 1)
    base tau (baseRadialSpeedBound s M a q v base) hK hrad
  intro t ht hr
  have hsub : Icc base t ⊆ Ico base tau :=
    fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩
  have hp := C2KerrSeparatedPotentials.squared_potentials_on_closed_interval
    s M a hs q v base t base (left_mem_Icc.mpr ht.1)
    (fun u hu => hQ u (hsub hu)) (fun u hu => hq u (hsub hu))
    (fun u hu => hv u (hsub hu)) t (right_mem_Icc.mpr ht.1)
  exact speed_of_radial_square M a _ _ _ _ (q t) (v t) hr hp.2

end SixBirdsQGGR.Continuum.C2KerrFiniteAffineRadialBounds
end
