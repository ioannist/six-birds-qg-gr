import Lean.Util.CollectAxioms
import SixBirdsQGGR.Literature.FiniteTimeScalarAdapter

/-! First unqualified source assembly. Uniform source-order, actual Fourier-representative and complete canonical
momentum/source-family returns are integrated here. All are unqualified.
No accepted source/object is reconstructed or renamed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped InnerProductSpace ENNReal NNReal Nat ContDiff SchwartzMap


/-! Proposed first-owner source fragment. UNCOMPILED. Accepted scalar source
definitions and proofs are imported unchanged; none are copied or renamed. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

open MeasureTheory Set Filter
open scoped Topology ComplexInnerProductSpace

namespace SixBirdsQGGR.Literature.CompleteStationaryExchange.Uniform

open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter

/-- The new budget is independent of the actual spatial frequency. -/
def budget (eps : ℝ) : ℝ := 2 * Real.pi * (1 + 1 / eps)

lemma budget_nonneg {eps : ℝ} (heps : 0 < eps) : 0 ≤ budget eps := by
  unfold budget
  positivity

private lemma denominator_im_bound {E eps : ℝ} (heps : 0 < eps) (q : ℝ) :
    eps ≤ ‖(E : ℂ)^2 - (q : ℂ)^2 + Complex.I * eps‖ := by
  have hi := Complex.abs_im_le_norm ((E : ℂ)^2 - (q : ℂ)^2 + Complex.I * eps)
  have hc : ((E : ℂ)^2 - (q : ℂ)^2 + Complex.I * eps).im = eps := by
    simp [pow_two, Complex.mul_re, Complex.mul_im]
  rw [hc, abs_of_pos heps] at hi
  exact hi

/-- Independent real-part estimate. It retains E and both frequency tails. -/
private lemma denominator_distance_sq_bound {E eps : ℝ} (hE : 0 ≤ E) (q : ℝ) :
    (|q| - E)^2 ≤ ‖(E : ℂ)^2 - (q : ℂ)^2 + Complex.I * eps‖ := by
  have habs : (|q| - E)^2 ≤ |E^2 - q^2| := by
    have hq := sq_abs q
    by_cases h : E ≤ |q|
    · have hs : E^2 - q^2 ≤ 0 := by nlinarith [abs_nonneg q]
      rw [abs_of_nonpos hs]
      nlinarith [mul_nonneg hE (sub_nonneg.mpr h)]
    · have h' : |q| ≤ E := le_of_not_ge h
      have hs : 0 ≤ E^2 - q^2 := by nlinarith [abs_nonneg q]
      rw [abs_of_nonneg hs]
      nlinarith [mul_nonneg (abs_nonneg q) (sub_nonneg.mpr h')]
  refine habs.trans ?_
  have hr := Complex.abs_re_le_norm ((E : ℂ)^2 - (q : ℂ)^2 + Complex.I * eps)
  have hc : ((E : ℂ)^2 - (q : ℂ)^2 + Complex.I * eps).re = E^2-q^2 := by
    simp [pow_two, Complex.mul_re, Complex.mul_im]
  rw [hc] at hr
  exact hr

theorem resolvent_norm_le_inv_eps {E eps : ℝ} (heps : 0 < eps) (q : ℝ) :
    ‖Regulated.resolvent E eps q‖ ≤ 1 / eps := by
  have h := one_div_le_one_div_of_le heps (denominator_im_bound (E := E) heps q)
  simpa [Regulated.resolvent, norm_div] using h

/-- Pointwise bound whose translated majorants have constant total mass. -/
theorem resolvent_norm_le_cauchy_sum {E eps : ℝ} (hE : 0 ≤ E)
    (heps : 0 < eps) (q : ℝ) :
    ‖Regulated.resolvent E eps q‖ ≤ (1 + 1 / eps) *
      ((1 + (q-E)^2)⁻¹ + (1 + (q+E)^2)⁻¹) := by
  let d : ℂ := (E : ℂ)^2 - (q : ℂ)^2 + Complex.I * eps
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr
    (Regulated.resolvent_denominator_ne_zero heps q)
  have hei : eps ≤ ‖d‖ := denominator_im_bound heps q
  have hdist : (|q| - E)^2 ≤ ‖d‖ := denominator_distance_sq_bound hE q
  have hone : 1 ≤ (1 / eps) * ‖d‖ := by
    calc
      1 = (1 / eps) * eps := by field_simp [heps.ne']
      _ ≤ (1 / eps) * ‖d‖ := mul_le_mul_of_nonneg_left hei (by positivity)
  have hb : 1 + (|q|-E)^2 ≤ (1 + 1 / eps) * ‖d‖ := by nlinarith
  have hbase : ‖Regulated.resolvent E eps q‖ ≤
      (1 + 1 / eps) * (1 + (|q|-E)^2)⁻¹ := by
    have hp : 0 < 1 + (|q|-E)^2 := by positivity
    have hi : 1 / ‖d‖ ≤ (1 + 1 / eps) / (1 + (|q|-E)^2) := by
      apply (div_le_div_iff₀ hd hp).2
      simpa using hb
    simpa [Regulated.resolvent, d, norm_div, div_eq_mul_inv] using hi
  refine hbase.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  by_cases hq : 0 ≤ q
  · rw [abs_of_nonneg hq]
    exact le_add_of_nonneg_right (by positivity)
  · have hq' : q ≤ 0 := le_of_not_ge hq
    rw [abs_of_nonpos hq']
    have hs : (-q-E)^2 = (q+E)^2 := by ring
    rw [hs]
    exact le_add_of_nonneg_left (by positivity)

private lemma cauchy_sub_integrable (E : ℝ) :
    Integrable (fun q : ℝ => (1 + (q-E)^2)⁻¹) := by
  simpa [sub_eq_add_neg] using integrable_inv_one_add_sq.comp_add_right (-E)

private lemma cauchy_add_integrable (E : ℝ) :
    Integrable (fun q : ℝ => (1 + (q+E)^2)⁻¹) :=
  integrable_inv_one_add_sq.comp_add_right E

private lemma cauchy_sub_integral (E : ℝ) :
    (∫ q : ℝ, (1 + (q-E)^2)⁻¹) = Real.pi := by
  rw [integral_sub_right_eq_self (fun q : ℝ => (1+q^2)⁻¹) E]
  exact integral_univ_inv_one_add_sq

private lemma cauchy_add_integral (E : ℝ) :
    (∫ q : ℝ, (1 + (q+E)^2)⁻¹) = Real.pi := by
  rw [integral_add_right_eq_self (fun q : ℝ => (1+q^2)⁻¹) E]
  exact integral_univ_inv_one_add_sq

/-- Uniform q0 L1 estimate. Fixed-E integrability is reused from the accepted
owner, while the quantitative estimate above is genuinely independent of E. -/
theorem integral_norm_resolvent_le {E eps : ℝ} (hE : 0 ≤ E) (heps : 0 < eps) :
    (∫ q : ℝ, ‖Regulated.resolvent E eps q‖) ≤ budget eps := by
  have hc := ((cauchy_sub_integrable E).add (cauchy_add_integrable E)).const_mul
    (1 + 1 / eps)
  calc
    (∫ q : ℝ, ‖Regulated.resolvent E eps q‖) ≤
        ∫ q : ℝ, (1 + 1 / eps) *
          ((1 + (q-E)^2)⁻¹ + (1 + (q+E)^2)⁻¹) :=
      integral_mono (Regulated.resolvent_integrable heps).norm hc
        (fun q => resolvent_norm_le_cauchy_sum hE heps q)
    _ = budget eps := by
      rw [integral_const_mul, integral_add (cauchy_sub_integrable E)
        (cauchy_add_integrable E), cauchy_sub_integral, cauchy_add_integral]
      unfold budget
      ring

/-- Actual bra/ket Fourier density; no bounded representative is assumed. -/
def density (u v : Kernel.H) (xi : Kernel.E) : ℂ :=
  ⟪Kernel.fourier v xi, Kernel.fourier u xi⟫_ℂ

theorem density_integrable (u v : Kernel.H) : Integrable (density u v) volume :=
  L2.integrable_inner (Kernel.fourier v) (Kernel.fourier u)

def joint (gamma eps : ℝ) (u v : Kernel.H) (p : Kernel.E × ℝ) : ℂ :=
  Regulated.resolvent (Kernel.massiveFrequency gamma p.1) eps p.2 * density u v p.1

def response (gamma eps : ℝ) (u v : Kernel.H) (q : ℝ) : ℂ :=
  ∫ xi : Kernel.E, joint gamma eps u v (xi,q)

private lemma continuous_resolvent_joint {eps : ℝ} (heps : 0 < eps) (gamma : ℝ) :
    Continuous (fun p : Kernel.E × ℝ =>
      Regulated.resolvent (Kernel.massiveFrequency gamma p.1) eps p.2) := by
  have hf := (Kernel.continuous_massiveFrequency gamma).comp
    (continuous_fst : Continuous (Prod.fst : Kernel.E × ℝ → Kernel.E))
  unfold Regulated.resolvent
  have hd : Continuous (fun p : Kernel.E × ℝ =>
      (Kernel.massiveFrequency gamma p.1 : ℂ)^2 - (p.2 : ℂ)^2 + Complex.I * eps) := by
    fun_prop
  exact continuous_const.div hd (fun p => Regulated.resolvent_denominator_ne_zero heps p.2)

theorem joint_aestronglyMeasurable {eps : ℝ} (heps : 0 < eps) (gamma : ℝ)
    (u v : Kernel.H) : AEStronglyMeasurable (joint gamma eps u v)
      ((volume : Measure Kernel.E).prod (volume : Measure ℝ)) :=
  (continuous_resolvent_joint heps gamma).aestronglyMeasurable.mul
    (density_integrable u v).aestronglyMeasurable.comp_fst

theorem spatial_slice_integrable {eps : ℝ} (heps : 0 < eps) (gamma q : ℝ)
    (u v : Kernel.H) :
    Integrable (fun xi : Kernel.E => joint gamma eps u v (xi,q)) volume := by
  have hc := (continuous_resolvent_joint heps gamma).comp
    (continuous_id.prodMk continuous_const :
      Continuous (fun xi : Kernel.E => (xi,q)))
  refine ((density_integrable u v).norm.const_mul (1 / eps)).mono'
    (hc.aestronglyMeasurable.mul (density_integrable u v).aestronglyMeasurable) ?_
  apply ae_of_all
  intro xi
  dsimp [joint]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (resolvent_norm_le_inv_eps heps q) (norm_nonneg _)

theorem frequency_slice_norm_integral_le {gamma eps : ℝ} (hg : 0 < gamma)
    (heps : 0 < eps) (u v : Kernel.H) (xi : Kernel.E) :
    (∫ q : ℝ, ‖joint gamma eps u v (xi,q)‖) ≤ budget eps * ‖density u v xi‖ := by
  simp_rw [joint, norm_mul]
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right
    (integral_norm_resolvent_le (SourcePairing.massiveFrequency_pos hg xi).le heps)
    (norm_nonneg _)

/-- The actual q0/spatial integrand is L1 on product volume. This is not an
assumed response field or a target-valued integrability certificate. -/
theorem joint_integrable {gamma eps : ℝ} (hg : 0 < gamma) (heps : 0 < eps)
    (u v : Kernel.H) : Integrable (joint gamma eps u v)
      ((volume : Measure Kernel.E).prod (volume : Measure ℝ)) := by
  have hm := joint_aestronglyMeasurable heps gamma u v
  refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
  · apply ae_of_all
    intro xi
    change Integrable (fun q : ℝ =>
      Regulated.resolvent (Kernel.massiveFrequency gamma xi) eps q * density u v xi) volume
    exact (Regulated.resolvent_integrable (E := Kernel.massiveFrequency gamma xi) heps).mul_const
      (density u v xi)
  · refine ((density_integrable u v).norm.const_mul (budget eps)).mono'
      hm.norm.integral_prod_right' ?_
    apply ae_of_all
    intro xi
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact frequency_slice_norm_integral_le hg heps u v xi

/-- The printed frequency response itself is L1, not only its window-weighted
version. Thus its inverse q0 integral is meaningful at each time difference. -/
theorem response_integrable {gamma eps : ℝ} (hg : 0 < gamma) (heps : 0 < eps)
    (u v : Kernel.H) : Integrable (response gamma eps u v) :=
  (joint_integrable hg heps u v).integral_prod_right

theorem integral_norm_joint_le {gamma eps : ℝ} (hg : 0 < gamma) (heps : 0 < eps)
    (u v : Kernel.H) :
    (∫ p : Kernel.E × ℝ, ‖joint gamma eps u v p‖) ≤
      budget eps * ∫ xi : Kernel.E, ‖density u v xi‖ := by
  have hj := joint_integrable hg heps u v
  calc
    (∫ p : Kernel.E × ℝ, ‖joint gamma eps u v p‖) =
        ∫ xi : Kernel.E, ∫ q : ℝ, ‖joint gamma eps u v (xi,q)‖ :=
      integral_prod _ hj.norm
    _ ≤ ∫ xi : Kernel.E, budget eps * ‖density u v xi‖ :=
      integral_mono hj.integral_norm_prod_left
        ((density_integrable u v).norm.const_mul (budget eps))
        (frequency_slice_norm_integral_le hg heps u v)
    _ = _ := integral_const_mul _ _

theorem integral_norm_response_le {gamma eps : ℝ} (hg : 0 < gamma) (heps : 0 < eps)
    (u v : Kernel.H) :
    (∫ q : ℝ, ‖response gamma eps u v q‖) ≤
      budget eps * ∫ xi : Kernel.E, ‖density u v xi‖ := by
  have hj := joint_integrable hg heps u v
  calc
    (∫ q : ℝ, ‖response gamma eps u v q‖) ≤
        ∫ q : ℝ, ∫ xi : Kernel.E, ‖joint gamma eps u v (xi,q)‖ :=
      integral_mono (response_integrable hg heps u v).norm
        hj.integral_norm_prod_right (fun q => norm_integral_le_integral_norm _)
    _ = ∫ xi : Kernel.E, ∫ q : ℝ, ‖joint gamma eps u v (xi,q)‖ :=
      (integral_integral_swap hj.norm).symm
    _ ≤ ∫ xi : Kernel.E, budget eps * ‖density u v xi‖ :=
      integral_mono hj.integral_norm_prod_left
        ((density_integrable u v).norm.const_mul (budget eps))
        (frequency_slice_norm_integral_le hg heps u v)
    _ = _ := integral_const_mul _ _

def inversePhase (q tau : ℝ) : ℂ := Complex.exp (Complex.I * (q : ℂ) * tau)

lemma inversePhase_norm (q tau : ℝ) : ‖inversePhase q tau‖ = 1 := by
  simp [inversePhase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

def inverseAt (gamma eps : ℝ) (xi : Kernel.E) (tau : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ q : ℝ,
    inversePhase q tau * Regulated.resolvent (Kernel.massiveFrequency gamma xi) eps q

theorem response_inverse_integrable {gamma eps : ℝ} (hg : 0 < gamma)
    (heps : 0 < eps) (u v : Kernel.H) (tau : ℝ) :
    Integrable (fun q : ℝ => inversePhase q tau * response gamma eps u v q) := by
  refine (response_integrable hg heps u v).norm.mono' ?_ ?_
  · exact (show Continuous (fun q : ℝ => inversePhase q tau) by
      unfold inversePhase; fun_prop).aestronglyMeasurable.mul
      (response_integrable hg heps u v).aestronglyMeasurable
  · exact ae_of_all _ (fun q => by simp [norm_mul, inversePhase_norm])

private theorem phased_joint_integrable {gamma eps : ℝ} (hg : 0 < gamma)
    (heps : 0 < eps) (u v : Kernel.H) (tau : ℝ) :
    Integrable (fun p : Kernel.E × ℝ =>
      inversePhase p.2 tau * joint gamma eps u v p)
      ((volume : Measure Kernel.E).prod (volume : Measure ℝ)) := by
  have hj := joint_integrable hg heps u v
  refine hj.norm.mono' ?_ ?_
  · exact (show Continuous (fun p : Kernel.E × ℝ => inversePhase p.2 tau) by
      unfold inversePhase; fun_prop).aestronglyMeasurable.mul hj.aestronglyMeasurable
  · exact ae_of_all _ (fun p => by simp [norm_mul, inversePhase_norm])

/-- The new actual pointwise frequency/spatial return, for every tau. -/
theorem inverse_response_eq_spatial_inverse {gamma eps : ℝ} (hg : 0 < gamma)
    (heps : 0 < eps) (u v : Kernel.H) (tau : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ q : ℝ, inversePhase q tau * response gamma eps u v q) =
      ∫ xi : Kernel.E, inverseAt gamma eps xi tau * density u v xi := by
  have hs := integral_integral_swap
    (f := fun (xi : Kernel.E) (q : ℝ) => inversePhase q tau * joint gamma eps u v (xi,q))
    (phased_joint_integrable hg heps u v tau)
  have hleft : (∫ xi : Kernel.E, ∫ q : ℝ,
      inversePhase q tau * joint gamma eps u v (xi,q)) =
      ∫ xi : Kernel.E, (∫ q : ℝ, inversePhase q tau *
        Regulated.resolvent (Kernel.massiveFrequency gamma xi) eps q) *
          density u v xi := by
    apply integral_congr_ae
    apply ae_of_all
    intro xi
    simp_rw [joint, ← mul_assoc]
    rw [integral_mul_const]
  have hright : (∫ q : ℝ, ∫ xi : Kernel.E,
      inversePhase q tau * joint gamma eps u v (xi,q)) =
      ∫ q : ℝ, inversePhase q tau * response gamma eps u v q := by
    apply integral_congr_ae
    apply ae_of_all
    intro q
    dsimp only
    rw [integral_const_mul]
    rfl
  rw [hleft, hright] at hs
  rw [← hs, ← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro xi
  simp [inverseAt, mul_assoc]

/-- Absolute integrability of the phase-weighted complete finite-square source
product, grouped as (spatial frequency,q0) times the actual time square. -/
theorem full_product_integrable {gamma eps : ℝ} (hg : 0 < gamma)
    (heps : 0 < eps) (L : ℝ) (u v : Kernel.H) :
    Integrable (fun p : (Kernel.E × ℝ) × (ℝ × ℝ) =>
      Regulated.physicalPhase gamma (p.2.1-p.2.2) *
      (inversePhase p.1.2 (p.2.1-p.2.2) * joint gamma eps u v p.1))
      (((volume : Measure Kernel.E).prod (volume : Measure ℝ)).prod
        (Regulated.squareMeasure L)) := by
  have hj := (joint_integrable hg heps u v).comp_fst (Regulated.squareMeasure L)
  refine hj.norm.mono' ?_ ?_
  · have hc : Continuous (fun p : (Kernel.E × ℝ) × (ℝ × ℝ) =>
        Regulated.physicalPhase gamma (p.2.1-p.2.2) *
          inversePhase p.1.2 (p.2.1-p.2.2)) := by
      unfold Regulated.physicalPhase inversePhase
      fun_prop
    have hm := hc.aestronglyMeasurable.mul hj.aestronglyMeasurable
    convert hm using 1
    ext p
    exact (mul_assoc _ _ _).symm
  · apply ae_of_all
    intro p
    simp [norm_mul, Regulated.physicalPhase_norm, inversePhase_norm]

theorem full_product_norm_integral_le {gamma eps L : ℝ} (hg : 0 < gamma)
    (heps : 0 < eps) (hL : 0 ≤ L) (u v : Kernel.H) :
    (∫ p : (Kernel.E × ℝ) × (ℝ × ℝ),
      ‖Regulated.physicalPhase gamma (p.2.1-p.2.2) *
        (inversePhase p.1.2 (p.2.1-p.2.2) * joint gamma eps u v p.1)‖
      ∂(((volume : Measure Kernel.E).prod (volume : Measure ℝ)).prod
        (Regulated.squareMeasure L))) ≤
      L^2 * budget eps * ∫ xi : Kernel.E, ‖density u v xi‖ := by
  simp_rw [norm_mul, Regulated.physicalPhase_norm, inversePhase_norm, one_mul]
  rw [integral_fun_fst (μ := (volume : Measure Kernel.E).prod (volume : Measure ℝ))
    (ν := Regulated.squareMeasure L) (fun p => ‖joint gamma eps u v p‖),
    Regulated.squareMeasure_mass hL]
  change L^2 * (∫ p : Kernel.E × ℝ, ‖joint gamma eps u v p‖) ≤ _
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (integral_norm_joint_le hg heps u v) (sq_nonneg L)

private def squareSpatial (gamma eps : ℝ) (u v : Kernel.H)
    (p : Kernel.E × (ℝ × ℝ)) : ℂ :=
  Regulated.squareIntegrand gamma
      (Regulated.regulatorRoot (Kernel.massiveFrequency gamma p.1) eps) p.2 *
    density u v p.1

private theorem squareSpatial_integrable {gamma eps : ℝ} (hg : 0 < gamma)
    (heps : 0 < eps) (L : ℝ) (u v : Kernel.H) :
    Integrable (squareSpatial gamma eps u v)
      ((volume : Measure Kernel.E).prod (Regulated.squareMeasure L)) := by
  have hi := ((density_integrable u v).norm.const_mul (1 / (2 * gamma))).comp_fst
    (Regulated.squareMeasure L)
  refine hi.mono' ?_ ?_
  · exact (SourcePairing.continuous_spatialSquareIntegrand hg eps).aestronglyMeasurable.mul
      (density_integrable u v).aestronglyMeasurable.comp_fst
  · apply ae_of_all
    intro p
    simp only [squareSpatial, norm_mul]
    have h := Regulated.squareIntegrand_norm_le
      (SourcePairing.massiveFrequency_pos hg p.1) heps.le gamma p.2
    have hden : 1 / (2 * Kernel.massiveFrequency gamma p.1) ≤ 1 / (2 * gamma) :=
      one_div_le_one_div_of_le (by positivity)
        (by linarith [Kernel.gamma_le_massiveFrequency hg p.1])
    exact mul_le_mul_of_nonneg_right (h.trans hden) (norm_nonneg _)

/-- Literal printed order, with the actually constructed spatial response. -/
def literalFrequencySquare (gamma L eps : ℝ) (u v : Kernel.H) : ℂ :=
  ∫ p : ℝ × ℝ, Regulated.physicalPhase gamma (p.1-p.2) *
    (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ q : ℝ, inversePhase q (p.1-p.2) * response gamma eps u v q)
    ∂(Regulated.squareMeasure L)

private theorem square_response_eq {gamma eps : ℝ} (hg : 0 < gamma)
    (heps : 0 < eps) (u v : Kernel.H) (p : ℝ × ℝ) :
    (∫ xi : Kernel.E, squareSpatial gamma eps u v (xi,p)) =
      Regulated.physicalPhase gamma (p.1-p.2) *
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ q : ℝ, inversePhase q (p.1-p.2) * response gamma eps u v q) := by
  rw [inverse_response_eq_spatial_inverse hg heps u v (p.1-p.2), ← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro xi
  have hinv := Regulated.inverse_regulated
    (SourcePairing.massiveFrequency_pos hg xi) heps (p.1-p.2)
  change _ = Regulated.physicalPhase gamma (p.1-p.2) *
    (inverseAt gamma eps xi (p.1-p.2) * density u v xi)
  dsimp [squareSpatial, Regulated.squareIntegrand, inverseAt, inversePhase]
  rw [hinv]
  ring

/-- Exact positive-epsilon source-order return. Every Fubini hypothesis is
derived above; the accepted sourceAmplitude is used with its original name. -/
theorem literalFrequencySquare_eq_sourceAmplitude {gamma eps : ℝ} (hg : 0 < gamma)
    (heps : 0 < eps) (L : ℝ) (u v : Kernel.H) :
    literalFrequencySquare gamma L eps u v =
      SourcePairing.sourceAmplitude gamma L eps u v := by
  have hi := squareSpatial_integrable hg heps L u v
  calc
    literalFrequencySquare gamma L eps u v =
        ∫ p : ℝ × ℝ, (∫ xi : Kernel.E, squareSpatial gamma eps u v (xi,p))
          ∂(Regulated.squareMeasure L) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun p => (square_response_eq hg heps u v p).symm)
    _ = ∫ xi : Kernel.E, ∫ p : ℝ × ℝ, squareSpatial gamma eps u v (xi,p)
          ∂(Regulated.squareMeasure L) :=
        (integral_integral_swap (f := fun (xi : Kernel.E) (p : ℝ × ℝ) =>
          squareSpatial gamma eps u v (xi,p)) hi).symm
    _ = SourcePairing.sourceAmplitude gamma L eps u v := by
      apply integral_congr_ae
      apply ae_of_all
      intro xi
      dsimp only
      change (∫ p : ℝ × ℝ,
        Regulated.squareIntegrand gamma
          (Regulated.regulatorRoot (Kernel.massiveFrequency gamma xi) eps) p *
          density u v xi ∂(Regulated.squareMeasure L)) = _
      rw [integral_mul_const, SourcePairing.sourceTimeSymbol_eq_regulated hg heps]
      rfl

theorem literalSquare_integrand_integrable {gamma eps : ℝ} (hg : 0 < gamma)
    (heps : 0 < eps) (L : ℝ) (u v : Kernel.H) :
    Integrable (fun p : ℝ × ℝ => Regulated.physicalPhase gamma (p.1-p.2) *
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ q : ℝ, inversePhase q (p.1-p.2) * response gamma eps u v q))
      (Regulated.squareMeasure L) := by
  refine (squareSpatial_integrable hg heps L u v).integral_prod_right.congr ?_
  exact ae_of_all _ (square_response_eq hg heps u v)

/-- Product-square and printed iterated finite-time versions agree exactly. -/
theorem literalFrequencySquare_eq_iterated {gamma eps : ℝ} (hg : 0 < gamma)
    (heps : 0 < eps) (L : ℝ) (u v : Kernel.H) :
    literalFrequencySquare gamma L eps u v =
      ∫ t : ℝ in Icc 0 L, ∫ s : ℝ in Icc 0 L,
        Regulated.physicalPhase gamma (t-s) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ q : ℝ, inversePhase q (t-s) * response gamma eps u v q) := by
  exact integral_prod _ (literalSquare_integrand_integrable hg heps L u v)

/-- The literal frequency-outer source has the SAME checked massive-line
boundary value. Epsilon is positive throughout every integration-order return. -/
theorem literalFrequencySquare_tendsto_massiveLine {gamma L : ℝ} (hg : 0 < gamma)
    (hL : 0 ≤ L) (u v : Kernel.H) :
    Tendsto (fun eps : ℝ => literalFrequencySquare gamma L eps u v) (𝓝[>] 0)
      (𝓝 (Kernel.massiveLine gamma L hg hL u v)) := by
  apply (SourcePairing.sourceAmplitude_tendsto_massiveLine hg hL u v).congr'
  filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
  exact (literalFrequencySquare_eq_sourceAmplitude hg heps L u v).symm

end SixBirdsQGGR.Literature.CompleteStationaryExchange.Uniform



/-! Proposed source, not compiled. An actual L1/L2 Fourier-representative return
for the same sphere vertices. No accepted declaration is copied or renamed. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

open MeasureTheory Set FourierTransform SchwartzMap
open scoped Topology

namespace SixBirdsQGGR.Literature.CompleteStationaryExchange.FourierReturn

open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter

/-- Use the actual distributional Fourier compatibility and test separation,
rather than assuming that an arbitrary L2 representative is the integral. -/
theorem integralFourier_ae (f : Kernel.H)
    (hf : Integrable (f : Kernel.E → ℂ) volume) :
    (Kernel.fourier f : Kernel.E → ℂ) =ᵐ[volume]
      𝓕 (f : Kernel.E → ℂ) := by
  have hc : Continuous (𝓕 (f : Kernel.E → ℂ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hf
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (Kernel.fourier f)).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro g hg hs
  have hs' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let s : 𝓢(Kernel.E, ℂ) := hs'.toSchwartzMap hg'
  have hspec :
      (∫ x : Kernel.E, s x * Kernel.fourier f x) =
        ∫ x : Kernel.E, (𝓕 s) x * f x := by
    have h := congrArg (fun T : 𝓢'(Kernel.E, ℂ) => T s)
      (Lp.fourier_toTemperedDistribution_eq f)
    simpa only [TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply, smul_eq_mul] using h.symm
  have hswap :
      (∫ x : Kernel.E, 𝓕 (f : Kernel.E → ℂ) x * s x) =
        ∫ x : Kernel.E, f x * (𝓕 s) x := by
    have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ Kernel.E)
      (μ := (volume : Measure Kernel.E)) (ν := (volume : Measure Kernel.E))
      Real.continuous_fourierChar continuous_inner hf s.integrable
    simpa [Real.fourier_eq, SchwartzMap.fourier_coe, VectorFourier.fourierIntegral, real_inner_comm] using h
  calc
    (∫ x : Kernel.E, g x • Kernel.fourier f x) =
        ∫ x : Kernel.E, s x * Kernel.fourier f x := by
      change (∫ x : Kernel.E, g x • Kernel.fourier f x) =
        ∫ x : Kernel.E, (g x : ℂ) * Kernel.fourier f x
      simp only [Complex.real_smul]
    _ = ∫ x : Kernel.E, (𝓕 s) x * f x := hspec
    _ = ∫ x : Kernel.E, 𝓕 (f : Kernel.E → ℂ) x * s x := by
      simpa only [mul_comm] using hswap.symm
    _ = ∫ x : Kernel.E, g x • 𝓕 (f : Kernel.E → ℂ) x := by
      change (∫ x : Kernel.E, 𝓕 (f : Kernel.E → ℂ) x * (g x : ℂ)) =
        ∫ x : Kernel.E, g x • 𝓕 (f : Kernel.E → ℂ) x
      simp only [Complex.real_smul, mul_comm]

/-- The literal vertex vanishes outside the same closed ball. -/
theorem vertexRaw_support_subset (G M R : ℝ) (centers : Fin 4 → Source.Space)
    (j : Fin 4) :
    Function.support (Source.vertexRaw G M R centers j) ⊆
      Metric.closedBall (centers j) R := by
  intro x hx
  by_contra hnot
  have hb : x ∉ Metric.ball (centers j) R :=
    fun h => hnot (Metric.ball_subset_closedBall h)
  have hz : Source.vertexRaw G M R centers j x = 0 := by
    simp [Source.vertexRaw, Source.packetRaw, hb]
  exact hx hz

/-- L1 is earned from actual L2 and actual compact support, with no new
regularity or energy hypothesis on the sharp ball. -/
theorem vertexRaw_integrable {G M R : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (j : Fin 4) :
    Integrable (Source.vertexRaw G M R centers j) volume := by
  have hi := ((Source.vertex_memLp centers hG hM hR j).locallyIntegrable
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrableOn_isCompact
      (isCompact_closedBall (centers j) R)
  exact (integrableOn_iff_integrable_of_support_subset
    (vertexRaw_support_subset G M R centers j)).mp hi

theorem vertex_integrable {G M R : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (j : Fin 4) :
    Integrable (Source.vertex centers hG hM hR j : Source.Space → ℂ) volume :=
  (vertexRaw_integrable centers hG hM hR j).congr
    (Source.vertex_coe centers hG hM hR j).symm

/-- Actual applicability: the already constructed sphere vertex, its L2
Fourier value, and its ordinary integral Fourier transform agree a.e. -/
theorem vertex_fourier_ae {G M R : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (j : Fin 4) :
    (Kernel.fourier (Source.vertex centers hG hM hR j) : Kernel.E → ℂ)
      =ᵐ[volume] 𝓕 (Source.vertex centers hG hM hR j : Kernel.E → ℂ) :=
  integralFourier_ae _ (vertex_integrable centers hG hM hR j)

end SixBirdsQGGR.Literature.CompleteStationaryExchange.FourierReturn



/-! P6231 SOURCE ONLY. ROOT owns all compilation and axiom qualification.
The independent canonical two-time-order symbol is reduced to the ACTUAL
accepted scalar square by a proved square/triangle bridge and ordinary FTC.
No target-valued representation record is used. Default async is unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

open MeasureTheory Set Filter
open scoped Topology ComplexInnerProductSpace

namespace SixBirdsQGGR.Literature.CompleteStationaryExchange.Momentum

open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter

abbrev Space := Kernel.E
abbrev Hilbert := Kernel.H
abbrev fourier := Kernel.fourier

def phase (b t : ℝ) : ℂ := Complex.exp ((b : ℂ) * (t : ℂ) * Complex.I)
def A (L b : ℝ) : ℂ := ∫ s in (0 : ℝ)..L, phase b s
def H (L b : ℝ) : ℂ := ∫ s in (0 : ℝ)..L, ((L : ℂ) - (s : ℂ)) * phase b s

lemma continuous_phase (b : ℝ) : Continuous (phase b) := by
  unfold phase
  fun_prop

lemma norm_phase (b t : ℝ) : ‖phase b t‖ = 1 := by
  simpa only [phase, ← Complex.ofReal_mul] using
    Complex.norm_exp_ofReal_mul_I (b * t)

lemma phase_add (a b t : ℝ) : phase (a+b) t = phase a t * phase b t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma green_eq_phase {t : ℝ} (ht : 0 ≤ t) (e : ℝ) :
    Regulated.green (e:ℂ) t = (-Complex.I/(2*(e:ℂ)))*phase e t := by
  unfold Regulated.green phase
  rw [abs_of_nonneg ht]
  congr 1
  congr 1
  ring

lemma green_neg_eq_phase {t : ℝ} (ht : 0 ≤ t) (e : ℝ) :
    Regulated.green (e:ℂ) (-t) = (-Complex.I/(2*(e:ℂ)))*phase e t := by
  unfold Regulated.green phase
  rw [abs_neg, abs_of_nonneg ht]
  congr 1
  congr 1
  ring

lemma hasDerivAt_cast (t : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using
    (Complex.ofRealCLM.hasDerivAt (x := t))

lemma hasDerivAt_phase (b t : ℝ) :
    HasDerivAt (phase b) (((b : ℂ) * Complex.I) * phase b t) t := by
  have hd := ((hasDerivAt_cast t).const_mul (b : ℂ)).mul_const Complex.I
  convert (Complex.hasDerivAt_exp _).comp t hd using 1 <;> simp only [phase] <;> ring

lemma continuous_A {L : ℝ} (hL : 0 ≤ L) : Continuous (A L) := by
  have hc : Continuous (fun p : ℝ × ℝ => phase p.1 p.2) := by
    unfold phase
    fun_prop
  have hi := continuous_parametric_integral_of_continuous
    (f := fun (b t : ℝ) => phase b t) (μ := (volume : Measure ℝ)) hc
    (s := Icc (0 : ℝ) L) isCompact_Icc
  change Continuous (fun b : ℝ => ∫ t in (0 : ℝ)..L, phase b t)
  simp_rw [intervalIntegral.integral_of_le hL]
  simpa only [integral_Icc_eq_integral_Ioc] using hi

lemma norm_A_le {L : ℝ} (hL : 0 ≤ L) (b : ℝ) : ‖A L b‖ ≤ L := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := L) (C := (1 : ℝ))
    (fun t _ => (norm_phase b t).le)
  simpa only [A, one_mul, sub_zero, abs_of_nonneg hL] using hi

/- No division by b: these identities include the threshold b=0. -/
theorem frequency_mul_A (L b : ℝ) :
    ((b : ℂ) * Complex.I) * A L b = phase b L - 1 := by
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := L)
    (fun t _ => hasDerivAt_phase b t)
    (((continuous_const.mul (continuous_phase b))).intervalIntegrable 0 L)
  simpa only [A, intervalIntegral.integral_const_mul, phase, Complex.ofReal_zero,
    mul_zero, zero_mul, Complex.exp_zero] using hf

theorem frequency_mul_H (L b : ℝ) :
    ((b : ℂ) * Complex.I) * H L b = A L b - (L : ℂ) := by
  have hu (t : ℝ) : HasDerivAt
      (fun s : ℝ => (L : ℂ) - (s : ℂ)) (-1) t := by
    simpa using (hasDerivAt_const t (L : ℂ)).sub (hasDerivAt_cast t)
  have hip := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := L) (fun t _ => hu t)
    (fun t _ => hasDerivAt_phase b t)
    (continuous_const.intervalIntegrable 0 L)
    ((continuous_const.mul (continuous_phase b)).intervalIntegrable 0 L)
  calc
    ((b : ℂ) * Complex.I) * H L b =
        ∫ t in (0 : ℝ)..L,
          ((L : ℂ) - (t : ℂ)) * (((b : ℂ) * Complex.I) * phase b t) := by
      rw [H, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      ring
    _ = A L b - (L : ℂ) := by
      simp only [Complex.ofReal_zero, sub_self, zero_mul, sub_zero, phase,
        mul_zero, zero_mul, Complex.exp_zero, mul_one, neg_one_mul,
        intervalIntegral.integral_neg] at hip
      calc
        _ = _ := hip
        _ = A L b - (L : ℂ) := by unfold A phase; ring

/- The triangle law is earned by ordinary integration by parts of an actual
primitive. It is not an assumed pushforward measure or supplied square law. -/
lemma primitive_triangle (f : ℝ → ℂ) (hf : Continuous f) (L : ℝ) :
    (∫ t in (0 : ℝ)..L, ∫ s in (0 : ℝ)..t, f s) =
      ∫ s in (0 : ℝ)..L, ((L : ℂ) - (s : ℂ)) * f s := by
  let F : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, f s
  have hd (t : ℝ) : HasDerivAt F (f t) t :=
    (hf.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hF : Continuous F := (intervalIntegral.differentiable_integral_of_continuous hf).continuous
  have hu (t : ℝ) : HasDerivAt
      (fun s : ℝ => (L : ℂ) - (s : ℂ)) (-1) t := by
    simpa using (hasDerivAt_const t (L : ℂ)).sub (hasDerivAt_cast t)
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := L) (fun t _ => hu t) (fun t _ => hd t)
    (continuous_const.intervalIntegrable 0 L) (hf.intervalIntegrable 0 L)
  simpa only [F, Complex.ofReal_zero, sub_zero, sub_self, zero_mul,
    intervalIntegral.integral_same, mul_zero, zero_sub, neg_one_mul,
    intervalIntegral.integral_neg, neg_neg] using hi.symm

lemma phase_lower (gamma e s t : ℝ) (hst : s ≤ t) :
    Kernel.timePhase gamma e s t = phase (e - gamma) (t - s) := by
  unfold Kernel.timePhase phase
  rw [← Complex.exp_add, abs_of_nonpos (sub_nonpos.mpr hst)]
  congr 1
  push_cast
  ring

lemma phase_upper (gamma e s t : ℝ) (hts : t ≤ s) :
    Kernel.timePhase gamma e s t = phase (e + gamma) (s - t) := by
  unfold Kernel.timePhase phase
  rw [← Complex.exp_add, abs_of_nonneg (sub_nonneg.mpr hts)]
  congr 1
  push_cast
  ring

lemma inner_square_split {L : ℝ} (hL : 0 ≤ L) (gamma e t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) L) :
    (∫ s in (0 : ℝ)..L, Kernel.timePhase gamma e s t) =
      A t (e - gamma) + A (L - t) (e + gamma) := by
  have hc : Continuous (fun s => Kernel.timePhase gamma e s t) := by
    unfold Kernel.timePhase
    fun_prop
  calc
    _ = (∫ s in (0 : ℝ)..t, Kernel.timePhase gamma e s t) +
        ∫ s in t..L, Kernel.timePhase gamma e s t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t L)).symm
    _ = (∫ s in (0 : ℝ)..t, phase (e - gamma) (t-s)) +
        ∫ s in t..L, phase (e + gamma) (s-t) := by
      congr 1
      · apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht.1] at hs
        exact phase_lower gamma e s t hs.2
      · apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht.2] at hs
        exact phase_upper gamma e s t hs.1
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_left,
        intervalIntegral.integral_comp_sub_right]
      simp only [sub_self, sub_zero, A]

theorem scalar_square_triangle {L : ℝ} (hL : 0 ≤ L) (gamma : ℝ) (xi : Space) :
    Kernel.timeSquare gamma L xi =
      H L (Kernel.massiveFrequency gamma xi - gamma) +
        H L (Kernel.massiveFrequency gamma xi + gamma) := by
  let e := Kernel.massiveFrequency gamma xi
  have hAminus : Continuous (fun t : ℝ => A t (e-gamma)) :=
    (intervalIntegral.differentiable_integral_of_continuous (continuous_phase (e-gamma))).continuous
  have hAplus : Continuous (fun t : ℝ => A t (e+gamma)) :=
    (intervalIntegral.differentiable_integral_of_continuous (continuous_phase (e+gamma))).continuous
  have hinner : (∫ t in (0 : ℝ)..L, ∫ s in (0 : ℝ)..L,
      Kernel.timePhase gamma e s t) =
      ∫ t in (0 : ℝ)..L, A t (e-gamma) + A (L-t) (e+gamma) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hL] at ht
    exact inner_square_split hL gamma e t ht
  have hreflect : (∫ t in (0 : ℝ)..L, A (L-t) (e+gamma)) =
      ∫ t in (0 : ℝ)..L, A t (e+gamma) := by
    simpa only [sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left (fun t => A t (e+gamma)) L
        (a := (0 : ℝ)) (b := L))
  unfold Kernel.timeSquare
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL]
  rw [hinner]
  calc
    _ = (∫ t in (0 : ℝ)..L, A t (e-gamma)) +
        (∫ t in (0 : ℝ)..L, A (L-t) (e+gamma)) :=
      intervalIntegral.integral_add (hAminus.intervalIntegrable 0 L)
        ((hAplus.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 L)
    _ = _ := by
      rw [hreflect]
      exact congrArg₂ (fun x y : ℂ => x+y)
        (primitive_triangle (phase (e-gamma)) (continuous_phase _) L)
        (primitive_triangle (phase (e+gamma)) (continuous_phase _) L)

def momentumSymbol (gamma L : ℝ) (xi : Space) : ℂ :=
  let e := Kernel.massiveFrequency gamma xi
  (-Complex.I / ((2*e : ℝ) : ℂ)) *
    ((((2*e/gamma-1 : ℝ) : ℂ)^2) * H L (e-gamma) +
      (((2*e/gamma+1 : ℝ) : ℂ)^2) * H L (e+gamma))

def contact (gamma L : ℝ) : ℂ := ((4*L/gamma^2 : ℝ) : ℂ)

def slopeSymbol (gamma L : ℝ) (xi : Space) : ℂ :=
  let e := Kernel.massiveFrequency gamma xi
  (-Complex.I / ((2*e : ℝ) : ℂ)) * (A L (e+gamma)-A L (e-gamma))

/-- Literal finite-window endpoints and the nonlocal triangular cusp, using
the accepted Green kernel itself rather than a postulated endpoint value. -/
def cuspSymbol (gamma L : ℝ) (xi : Space) : ℂ :=
  let e := Kernel.massiveFrequency gamma xi
  phase gamma L * Regulated.green (e : ℂ) (-L) -
    2*Regulated.green (e : ℂ) 0 +
      phase (-gamma) L * Regulated.green (e : ℂ) L

lemma frequency_H_without_I (L b : ℝ) :
    (b : ℂ) * H L b = -Complex.I * (A L b-(L : ℂ)) := by
  calc
    (b : ℂ) * H L b =
        -Complex.I * (((b : ℂ)*Complex.I)*H L b) := by
      ring_nf
      simp only [Complex.I_sq, neg_mul, neg_neg, one_mul, mul_neg_one]
    _ = _ := by rw [frequency_mul_H]

theorem momentumSymbol_simple {gamma L : ℝ} (hg : 0 < gamma) (hL : 0 ≤ L)
    (xi : Space) :
    momentumSymbol gamma L xi = Kernel.massiveSymbol gamma L xi + contact gamma L -
      (2/(gamma : ℂ)^2) *
        (A L (Kernel.massiveFrequency gamma xi-gamma) +
          A L (Kernel.massiveFrequency gamma xi+gamma)) := by
  let e := Kernel.massiveFrequency gamma xi
  have he : 0 < e := lt_of_lt_of_le hg (Kernel.gamma_le_massiveFrequency hg xi)
  have hgC : (gamma : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have heC : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have hm := frequency_H_without_I L (e-gamma)
  have hp := frequency_H_without_I L (e+gamma)
  push_cast at hm hp
  have halg :
      (((2*(e:ℂ)/(gamma:ℂ)-1)^2)*H L (e-gamma) +
        ((2*(e:ℂ)/(gamma:ℂ)+1)^2)*H L (e+gamma)) =
      H L (e-gamma)+H L (e+gamma) +
        (4*(e:ℂ)/(gamma:ℂ)^2)*
          (((e:ℂ)-(gamma:ℂ))*H L (e-gamma)+
            ((e:ℂ)+(gamma:ℂ))*H L (e+gamma)) := by
    field_simp [hgC]
    <;> ring
  unfold momentumSymbol Kernel.massiveSymbol
  rw [scalar_square_triangle hL]
  push_cast
  change (-Complex.I/(2*(e:ℂ))) * _ =
    (-Complex.I/(2*(e:ℂ))) * _ + contact gamma L - _
  rw [halg, hm, hp]
  unfold contact
  push_cast
  dsimp only [e] at *
  simp only [sub_eq_add_neg, add_comm] at *
  field_simp [hgC, heC]
  <;> ring_nf
  <;> simp [Complex.I_sq]
  all_goals ring

lemma cuspSymbol_eq {L : ℝ} (hL : 0 ≤ L) (gamma : ℝ) (xi : Space) :
    cuspSymbol gamma L xi =
      (-Complex.I/((2*Kernel.massiveFrequency gamma xi : ℝ):ℂ)) *
        (phase (Kernel.massiveFrequency gamma xi+gamma) L +
          phase (Kernel.massiveFrequency gamma xi-gamma) L - 2) := by
  let e := Kernel.massiveFrequency gamma xi
  have hz : Regulated.green (e:ℂ) 0 = -Complex.I/(2*(e:ℂ)) := by
    simp [Regulated.green]
  have hminus : phase (e-gamma) L = phase (-gamma) L * phase e L := by
    convert phase_add (-gamma) e L using 1 <;> congr 1 <;> ring
  have hplus : phase (e+gamma) L = phase gamma L * phase e L := by
    convert phase_add gamma e L using 1 <;> congr 1 <;> ring
  unfold cuspSymbol
  dsimp only
  change phase gamma L * Regulated.green (e:ℂ) (-L) -
    2*Regulated.green (e:ℂ) 0 + phase (-gamma) L * Regulated.green (e:ℂ) L =
      (-Complex.I/((2*e : ℝ):ℂ)) * (phase (e+gamma) L+phase (e-gamma) L-2)
  rw [green_neg_eq_phase hL, green_eq_phase hL, hz]
  push_cast
  change _ = (-Complex.I/(2*(e:ℂ))) * (phase (e+gamma) L+phase (e-gamma) L-2)
  rw [hminus, hplus]
  ring

/-- Exact canonical symbol = ACTUAL scalar square + explicit slope, endpoints,
cusp and instantaneous local contact. The square bridge is a proved dependency. -/
theorem momentumSymbol_decomposition {gamma L : ℝ} (hg : 0 < gamma) (hL : 0 ≤ L)
    (xi : Space) :
    momentumSymbol gamma L xi = Kernel.massiveSymbol gamma L xi +
      (4*Complex.I/(gamma:ℂ))*slopeSymbol gamma L xi -
        (4/(gamma:ℂ)^2)*cuspSymbol gamma L xi + contact gamma L := by
  let e := Kernel.massiveFrequency gamma xi
  have he : 0 < e := lt_of_lt_of_le hg (Kernel.gamma_le_massiveFrequency hg xi)
  have hgC : (gamma:ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have heC : (e:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have hm := frequency_mul_A L (e-gamma)
  have hp := frequency_mul_A L (e+gamma)
  have hends : phase (e+gamma) L + phase (e-gamma) L - 2 =
      (((e:ℂ)+(gamma:ℂ))*Complex.I)*A L (e+gamma) +
        (((e:ℂ)-(gamma:ℂ))*Complex.I)*A L (e-gamma) := by
    push_cast at hm hp
    linear_combination -hp - hm
  rw [momentumSymbol_simple hg hL xi, cuspSymbol_eq hL]
  unfold slopeSymbol
  push_cast
  change _ = Kernel.massiveSymbol gamma L xi +
    (4*Complex.I/(gamma:ℂ))*((-Complex.I/(2*(e:ℂ)))*_) -
      (4/(gamma:ℂ)^2)*((-Complex.I/(2*(e:ℂ)))*_) + contact gamma L
  rw [hends]
  dsimp only [e] at *
  simp only [sub_eq_add_neg, add_comm] at *
  field_simp [hgC, heC]
  <;> ring_nf
  <;> simp [Complex.I_sq]
  all_goals ring

/-- The actual two half-interval pieces of h'_L exp(-i gamma tau)D(tau).
No frequency has been replaced by gamma. -/
theorem slopeSymbol_eq_half_integrals {L : ℝ} (hL : 0 ≤ L)
    (gamma : ℝ) (xi : Space) :
    slopeSymbol gamma L xi = ∫ s in (0 : ℝ)..L,
      phase gamma s * Regulated.green (Kernel.massiveFrequency gamma xi : ℂ) (-s) -
        phase (-gamma) s * Regulated.green (Kernel.massiveFrequency gamma xi : ℂ) s := by
  let e := Kernel.massiveFrequency gamma xi
  have hc1 : Continuous (phase (e+gamma)) := continuous_phase _
  have hc2 : Continuous (phase (e-gamma)) := continuous_phase _
  unfold slopeSymbol A
  dsimp only
  change (-Complex.I/((2*e : ℝ):ℂ)) *
    ((∫ s in (0 : ℝ)..L, phase (e+gamma) s) -
      (∫ s in (0 : ℝ)..L, phase (e-gamma) s)) = _
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 L)
    (hc2.intervalIntegrable 0 L), ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hL] at hs
  dsimp only
  rw [green_neg_eq_phase hs.1, green_eq_phase hs.1]
  have hminus : phase (e-gamma) s = phase (-gamma) s * phase e s := by
    convert phase_add (-gamma) e s using 1 <;> congr 1 <;> ring
  have hplus : phase (e+gamma) s = phase gamma s * phase e s := by
    convert phase_add gamma e s using 1 <;> congr 1 <;> ring
  rw [hminus, hplus]
  push_cast
  ring

def offSymbol (gamma L : ℝ) (xi : Space) : ℂ :=
  momentumSymbol gamma L xi - contact gamma L

def offBound (gamma L : ℝ) : ℝ := L^2/(2*gamma)+4*L/gamma^2
def Xi (gamma L : ℝ) : ℝ := 1+8/(gamma*L)

theorem offSymbol_eq {gamma L : ℝ} (hg : 0 < gamma) (hL : 0 ≤ L) (xi : Space) :
    offSymbol gamma L xi = Kernel.massiveSymbol gamma L xi -
      (2/(gamma:ℂ)^2) * (A L (Kernel.massiveFrequency gamma xi-gamma) +
        A L (Kernel.massiveFrequency gamma xi+gamma)) := by
  rw [offSymbol, momentumSymbol_simple hg hL xi]
  ring

theorem continuous_offSymbol {gamma L : ℝ} (hg : 0 < gamma) (hL : 0 ≤ L) :
    Continuous (offSymbol gamma L) := by
  change Continuous (fun xi : Space => offSymbol gamma L xi)
  simp_rw [offSymbol_eq hg hL]
  exact (Kernel.continuous_massiveSymbol hg L).sub
    (continuous_const.mul
      (((continuous_A hL).comp ((Kernel.continuous_massiveFrequency gamma).sub continuous_const)).add
        ((continuous_A hL).comp ((Kernel.continuous_massiveFrequency gamma).add continuous_const))))

theorem norm_offSymbol_le {gamma L : ℝ} (hg : 0 < gamma) (hL : 0 ≤ L) (xi : Space) :
    ‖offSymbol gamma L xi‖ ≤ offBound gamma L := by
  have hsum : ‖A L (Kernel.massiveFrequency gamma xi-gamma) +
      A L (Kernel.massiveFrequency gamma xi+gamma)‖ ≤ 2*L := by
    calc
      _ ≤ ‖A L (Kernel.massiveFrequency gamma xi-gamma)‖ +
          ‖A L (Kernel.massiveFrequency gamma xi+gamma)‖ := norm_add_le _ _
      _ ≤ L+L := add_le_add (norm_A_le hL _) (norm_A_le hL _)
      _ = 2*L := by ring
  have hc : ‖(2/(gamma:ℂ)^2)‖ = 2/gamma^2 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg]
    norm_num
  rw [offSymbol_eq hg hL]
  calc
    _ ≤ ‖Kernel.massiveSymbol gamma L xi‖ +
        ‖(2/(gamma:ℂ)^2) * (A L (Kernel.massiveFrequency gamma xi-gamma) +
          A L (Kernel.massiveFrequency gamma xi+gamma))‖ := norm_sub_le _ _
    _ ≤ L^2/(2*gamma) + (2/gamma^2)*(2*L) := by
      rw [norm_mul, hc]
      exact add_le_add (Kernel.norm_massiveSymbol_le hg hL xi)
        (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = offBound gamma L := by unfold offBound; ring

theorem offBound_eq {gamma L : ℝ} (hg : 0 < gamma) (hL : 0 < L) :
    offBound gamma L = (L^2/(2*gamma))*Xi gamma L := by
  unfold offBound Xi
  field_simp [hg.ne', hL.ne']
  <;> ring

/- The L2 multiplier is constructed from the independent canonical symbol.
The instantaneous identity is restored explicitly; it is removed from a pairing
only after proving orthogonality of the actual source supports. -/
private lemma offProduct_memLp {gamma L : ℝ} (hg : 0 < gamma) (hL : 0 ≤ L)
    (u : Hilbert) :
    MemLp (fun xi => offSymbol gamma L xi * fourier u xi) 2 volume := by
  refine (Lp.memLp (fourier u)).of_le_mul
    (c := offBound gamma L)
    ((continuous_offSymbol hg hL).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (fourier u))) ?_
  exact ae_of_all _ fun xi => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_offSymbol_le hg hL xi) (norm_nonneg _)

def offOperator (gamma L : ℝ) (hg : 0 < gamma) (hL : 0 ≤ L) (u : Hilbert) : Hilbert :=
  fourier.symm ((offProduct_memLp hg hL u).toLp
    (fun xi => offSymbol gamma L xi * fourier u xi))

theorem fourier_offOperator {gamma L : ℝ} (hg : 0 < gamma) (hL : 0 ≤ L)
    (u : Hilbert) : fourier (offOperator gamma L hg hL u) =ᵐ[volume]
      fun xi => offSymbol gamma L xi * fourier u xi := by
  unfold offOperator
  rw [fourier.apply_symm_apply]
  exact (offProduct_memLp hg hL u).coeFn_toLp

theorem norm_offOperator_le {gamma L : ℝ} (hg : 0 < gamma) (hL : 0 ≤ L)
    (u : Hilbert) : ‖offOperator gamma L hg hL u‖ ≤ offBound gamma L * ‖u‖ := by
  rw [← fourier.norm_map (offOperator gamma L hg hL u), ← fourier.norm_map u]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [fourier_offOperator hg hL u] with xi hxi
  rw [hxi, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_offSymbol_le hg hL xi) (norm_nonneg _)

def momentumOperator (gamma L : ℝ) (hg : 0 < gamma) (hL : 0 ≤ L)
    (u : Hilbert) : Hilbert :=
  offOperator gamma L hg hL u + contact gamma L • u

def momentumLine (gamma L : ℝ) (hg : 0 < gamma) (hL : 0 ≤ L)
    (u v : Hilbert) : ℂ := ⟪v, momentumOperator gamma L hg hL u⟫_ℂ

theorem momentumLine_contact_split {gamma L : ℝ} (hg : 0 < gamma) (hL : 0 ≤ L)
    (u v : Hilbert) : momentumLine gamma L hg hL u v =
      ⟪v, offOperator gamma L hg hL u⟫_ℂ + contact gamma L * ⟪v,u⟫_ℂ := by
  simp only [momentumLine, momentumOperator, inner_add_right, inner_smul_right]

theorem offLine_eq_integral {gamma L : ℝ} (hg : 0 < gamma) (hL : 0 ≤ L)
    (u v : Hilbert) :
    ⟪v, offOperator gamma L hg hL u⟫_ℂ =
      ∫ xi, offSymbol gamma L xi * ⟪fourier v xi, fourier u xi⟫_ℂ := by
  rw [← fourier.inner_map_map v (offOperator gamma L hg hL u), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fourier_offOperator hg hL u] with xi hxi
  rw [hxi]
  simp only [RCLike.inner_apply]
  ring

/-- The constructed L2 operator really pairs against the independent canonical
two-time-order symbol; the contact has not been removed by definition. -/
theorem momentumLine_eq_integral {gamma L : ℝ} (hg : 0 < gamma) (hL : 0 ≤ L)
    (u v : Hilbert) :
    momentumLine gamma L hg hL u v =
      ∫ xi, momentumSymbol gamma L xi * ⟪fourier v xi, fourier u xi⟫_ℂ := by
  let g : Space → ℂ := fun xi => ⟪fourier v xi, fourier u xi⟫_ℂ
  have hgint : Integrable g volume := L2.integrable_inner (fourier v) (fourier u)
  have hoff : Integrable (fun xi => offSymbol gamma L xi * g xi) volume := by
    apply (hgint.norm.const_mul (offBound gamma L)).mono'
      ((continuous_offSymbol hg hL).aestronglyMeasurable.mul hgint.aestronglyMeasurable)
    exact ae_of_all _ fun xi => by
      change ‖offSymbol gamma L xi * g xi‖ ≤ offBound gamma L * ‖g xi‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_offSymbol_le hg hL xi) (norm_nonneg _)
  have hid : ⟪v,u⟫_ℂ = ∫ xi, g xi := by
    rw [← fourier.inner_map_map v u, L2.inner_def]
  rw [momentumLine_contact_split, offLine_eq_integral, hid,
    ← integral_const_mul, ← integral_add hoff (hgint.const_mul (contact gamma L))]
  apply integral_congr_ae
  exact ae_of_all _ fun xi => by
    dsimp only [g]
    unfold offSymbol
    ring

theorem norm_momentumLine_le_of_orthogonal {gamma L : ℝ} (hg : 0 < gamma)
    (hL : 0 ≤ L) (u v : Hilbert) (huv : ⟪v,u⟫_ℂ = 0) :
    ‖momentumLine gamma L hg hL u v‖ ≤ offBound gamma L * ‖u‖ * ‖v‖ := by
  rw [momentumLine_contact_split, huv, mul_zero, add_zero]
  calc
    _ ≤ ‖v‖ * ‖offOperator gamma L hg hL u‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (offBound gamma L * ‖u‖) :=
      mul_le_mul_of_nonneg_left (norm_offOperator_le hg hL u) (norm_nonneg _)
    _ = _ := by ring

theorem actual_vertices_orthogonal {G M R : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j)) :
    ⟪Source.vertex centers hG hM hR j, Source.vertex centers hG hM hR i⟫_ℂ = 0 := by
  have hd : Disjoint (Metric.ball (centers i) R) (Metric.ball (centers j) R) := by
    apply Metric.ball_disjoint_ball
    linarith
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [Source.vertex_coe centers hG hM hR i,
    Source.vertex_coe centers hG hM hR j] with x hi hj
  rw [hi, hj]
  by_cases hx : x ∈ Metric.ball (centers i) R
  · have hy : x ∉ Metric.ball (centers j) R := fun hy => Set.disjoint_left.mp hd hx hy
    simp [Source.vertexRaw, Source.packetRaw, hx, hy]
  · simp [Source.vertexRaw, Source.packetRaw, hx]

def sourceMomentumLine {G M R gamma L : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hg : 0 < gamma) (hL : 0 ≤ L)
    (i j : Fin 4) : ℂ :=
  momentumLine gamma L hg hL
    (Source.vertex centers hG hM hR i) (Source.vertex centers hG hM hR j)

theorem norm_sourceMomentumLine_le {G M R gamma L : ℝ}
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (hg : 0 < gamma) (hL : 0 ≤ L) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j)) :
    ‖sourceMomentumLine centers hG hM hR hg hL i j‖ ≤
      offBound gamma L * (3*G*M/R)^2 := by
  have hu := Source.vertex_norm_bound centers hG hM hR i
  have hv := Source.vertex_norm_bound centers hG hM hR j
  have hp : ‖Source.vertex centers hG hM hR i‖ *
      ‖Source.vertex centers hG hM hR j‖ ≤ (3*G*M/R)^2 := by
    simpa only [pow_two] using mul_le_mul hu hv (norm_nonneg _) (by positivity)
  have hb := norm_momentumLine_le_of_orthogonal hg hL
    (Source.vertex centers hG hM hR i) (Source.vertex centers hG hM hR j)
    (actual_vertices_orthogonal centers hG hM hR i j hsep)
  exact hb.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hp
      (show 0 ≤ offBound gamma L by unfold offBound; positivity))

theorem actual_source_suppression {G M R gamma L : ℝ}
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (hg : 0 < gamma) (hL : 0 < L) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j)) :
    ‖sourceMomentumLine centers hG hM hR hg hL.le i j‖ /
      (L*Coulomb.J G M R centers i j) ≤
        Counterexample.eta gamma L R (dist (centers i) (centers j))*Xi gamma L := by
  have hJ := Coulomb.J_positive centers hG hM hR i j hsep
  have hlow := (Coulomb.J_bounds centers hG hM hR i j hsep).1
  have hplus : 0 < dist (centers i) (centers j)+2*R := by positivity
  have hxi : 0 ≤ Xi gamma L := by unfold Xi; positivity
  have heta : 0 ≤ Counterexample.eta gamma L R (dist (centers i) (centers j)) := by
    unfold Counterexample.eta
    positivity
  apply (div_le_iff₀ (mul_pos hL hJ)).mpr
  calc
    _ ≤ offBound gamma L*(3*G*M/R)^2 :=
      norm_sourceMomentumLine_le centers hG hM hR hg hL.le i j hsep
    _ = (Counterexample.eta gamma L R (dist (centers i) (centers j))*Xi gamma L)*
        (L*(Source.ballVolume R*(G*M)^2/
          (16*Real.pi*R^2*(dist (centers i) (centers j)+2*R)))) := by
      rw [offBound_eq hg hL]
      unfold Counterexample.eta Source.ballVolume
      field_simp [hg.ne', hR.ne', hplus.ne', Real.pi_pos.ne']
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow hL.le)
      (mul_nonneg heta hxi)

theorem actual_source_relative_discrepancy {G M R gamma L : ℝ}
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (hg : 0 < gamma) (hL : 0 < L) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j)) (zeta : ℂ) (hzeta : ‖zeta‖=1) :
    1-Counterexample.eta gamma L R (dist (centers i) (centers j))*Xi gamma L ≤
      ‖sourceMomentumLine centers hG hM hR hg hL.le i j -
        zeta*((L*Coulomb.J G M R centers i j : ℝ):ℂ)‖ /
          (L*Coulomb.J G M R centers i j) := by
  have hJ := Coulomb.J_positive centers hG hM hR i j hsep
  have hA : 0 < L*Coulomb.J G M R centers i j := mul_pos hL hJ
  have hb := (div_le_iff₀ hA).mp
    (actual_source_suppression centers hG hM hR hg hL i j hsep)
  have hn : ‖zeta*((L*Coulomb.J G M R centers i j : ℝ):ℂ)‖ =
      L*Coulomb.J G M R centers i j := by
    rw [norm_mul, hzeta, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
  have hr := norm_sub_norm_le (zeta*((L*Coulomb.J G M R centers i j : ℝ):ℂ))
    (sourceMomentumLine centers hG hM hR hg hL.le i j)
  rw [hn, norm_sub_rev] at hr
  apply (le_div_iff₀ hA).mpr
  nlinarith

theorem actual_family_momentum_discrepancy (N : ℕ) {K : ℝ} (hK : 1000 ≤ K)
    (i j : Fin 4) (hij : i ≠ j) (zeta : ℂ) (hzeta : ‖zeta‖=1) :
    let hp := Counterexample.family_positive N hK
    let centers := Counterexample.familyCenters N K
    let J := Coulomb.J 1 (Counterexample.familyMass N K)
      (Counterexample.familyRadius N K) centers i j
    0 < J ∧ 1-(162/K^3)*(1+8/K^11) ≤
      ‖sourceMomentumLine (G := 1) centers (by norm_num) hp.2.1 hp.2.2.1
        hp.1 hp.2.2.2.le i j -
          zeta*((Counterexample.familyDuration N K*J : ℝ):ℂ)‖ /
            (Counterexample.familyDuration N K*J) := by
  dsimp only
  have hp := Counterexample.family_positive N hK
  have hsep := Counterexample.family_separated N hK i j hij
  refine ⟨Coulomb.J_positive (G := 1) _ (by norm_num) hp.2.1 hp.2.2.1 i j hsep, ?_⟩
  have hs := actual_source_relative_discrepancy (Counterexample.familyCenters N K)
    (by norm_num : (0:ℝ)<1) hp.2.1 hp.2.2.1 hp.1 hp.2.2.2 i j hsep zeta hzeta
  have hxi : Xi (Counterexample.familyGamma N K) (Counterexample.familyDuration N K) =
      1+8/K^11 := by
    unfold Xi
    rw [(Counterexample.family_scales N hK).2.1]
  have hxi0 : 0 ≤ Xi (Counterexample.familyGamma N K)
      (Counterexample.familyDuration N K) := by
    unfold Xi
    exact add_nonneg (by norm_num) (div_nonneg (by norm_num)
      (mul_nonneg hp.1.le hp.2.2.2.le))
  have he := mul_le_mul_of_nonneg_right (Counterexample.family_eta_bound N hK i j) hxi0
  rw [hxi] at he hs
  linarith

end SixBirdsQGGR.Literature.CompleteStationaryExchange.Momentum

end
