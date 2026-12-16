import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.ActualMasslessPairGeometry
import SixBirdsQGGR.Literature.ActualPhysicalSourceKernel
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic

/-! P6642 complete source proposal; ROOT owns compilation and qualification.
Actual full massless/ordinary physical one-particle Hilbert equivalence.
No isometry, inverse, absolute-continuity or readout premise is supplied.
This changes the Hilbert measure only, never the massive dispersion. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace

namespace SixBirdsQGGR.Continuum.P6642

open SixBirdsQGGR.Literature.ActualPhysicalSourceKernel

abbrev MasslessL2 := Lp ℂ 2 P6624.massShellMeasure

def energyWeight (k : Space) : ℝ≥0 := 2 * ‖k‖₊

private theorem energyWeight_coe (k : Space) : (energyWeight k : ℝ) = 2 * ‖k‖ := by
  simp only [energyWeight, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnnorm]

private theorem energyWeight_measurable : Measurable energyWeight := by
  exact measurable_const.mul measurable_nnnorm

private theorem energyWeight_ennreal_measurable :
    Measurable (fun k : Space => (energyWeight k : ℝ≥0∞)) :=
  energyWeight_measurable.coe_nnreal_ennreal

private theorem energyWeight_ennreal (k : Space) :
    (energyWeight k : ℝ≥0∞) = ENNReal.ofReal (2 * ‖k‖) := by
  rw [← energyWeight_coe, ENNReal.ofReal_coe_nnreal]

private theorem energyWeight_real_pos {k : Space} (hk : k ≠ 0) :
    0 < (energyWeight k : ℝ) := by
  rw [energyWeight_coe]
  exact mul_pos (by norm_num) (norm_pos_iff.mpr hk)

private theorem massless_ac_volume : P6624.massShellMeasure ≪ (volume : Measure Space) :=
  withDensity_absolutelyContinuous volume P6624.oneParticleDensity

private theorem massless_ae_ne_zero : ∀ᵐ k ∂P6624.massShellMeasure, k ≠ (0 : Space) :=
  massless_ac_volume.ae_le ((volume : Measure Space).ae_ne 0)

private theorem energyWeight_ae_ne_zero :
    ∀ᵐ k ∂P6624.massShellMeasure, (energyWeight k : ℝ≥0∞) ≠ 0 := by
  filter_upwards [massless_ae_ne_zero] with k hk
  apply ENNReal.coe_ne_zero.mpr
  have h := (energyWeight_real_pos hk).ne'
  exact_mod_cast h

private theorem density_measurable : Measurable P6624.oneParticleDensity := by
  unfold P6624.oneParticleDensity
  fun_prop

private theorem density_times_energy :
    (P6624.oneParticleDensity * fun k : Space => (energyWeight k : ℝ≥0∞))
      =ᵐ[(volume : Measure Space)]
        (fun _ => (ENNReal.ofReal ((2 * Real.pi) ^ 3))⁻¹) := by
  filter_upwards [(volume : Measure Space).ae_ne 0] with k hk
  have hc : 0 < (2 * Real.pi) ^ 3 := by positivity
  have hn : ‖k‖ ≠ 0 := (norm_pos_iff.mpr hk).ne'
  have hreal : (1 / ((2 * Real.pi) ^ 3 * 2 * ‖k‖)) * (2 * ‖k‖) =
      1 / ((2 * Real.pi) ^ 3) := by
    field_simp [hc.ne', hn] <;> ring
  change P6624.oneParticleDensity k * (energyWeight k : ℝ≥0∞) = _
  rw [energyWeight_ennreal]
  unfold P6624.oneParticleDensity
  rw [← ENNReal.ofReal_mul (by positivity :
    0 ≤ 1 / ((2 * Real.pi) ^ 3 * 2 * ‖k‖)), hreal]
  simpa only [one_div] using ENNReal.ofReal_inv_of_pos hc

/-- Actual equality of the two explicitly defined physical measures. -/
theorem massless_withDensity_energyWeight :
    P6624.massShellMeasure.withDensity (fun k => (energyWeight k : ℝ≥0∞)) =
      momentumMeasure := by
  unfold P6624.massShellMeasure momentumMeasure
  rw [← withDensity_mul volume density_measurable energyWeight_ennreal_measurable,
    withDensity_congr_ae density_times_energy, withDensity_const]

/-- The ordinary momentum measure is absolutely continuous with respect
to the actual massless shell measure; no source support is imposed. -/
theorem momentum_ac_massless : momentumMeasure ≪ P6624.massShellMeasure := by
  rw [← massless_withDensity_energyWeight]
  exact withDensity_absolutelyContinuous _ _

/-- Reverse absolute continuity follows from the positive finite energy
weight away from the already proved null origin. -/
theorem massless_ac_momentum : P6624.massShellMeasure ≪ momentumMeasure := by
  rw [← massless_withDensity_energyWeight]
  exact withDensity_absolutelyContinuous'
    energyWeight_ennreal_measurable.aemeasurable energyWeight_ae_ne_zero

private theorem momentum_ae_ne_zero : ∀ᵐ k ∂momentumMeasure, k ≠ (0 : Space) :=
  momentum_ac_massless.ae_le massless_ae_ne_zero

private def rootWeight (k : Space) : ℝ := Real.sqrt (2 * ‖k‖)

private theorem rootWeight_nonneg (k : Space) : 0 ≤ rootWeight k := Real.sqrt_nonneg _

private theorem rootWeight_sq (k : Space) : rootWeight k ^ 2 = (energyWeight k : ℝ) := by
  rw [energyWeight_coe]
  exact Real.sq_sqrt (by positivity)

private theorem rootWeight_pos {k : Space} (hk : k ≠ 0) : 0 < rootWeight k := by
  exact Real.sqrt_pos.mpr (mul_pos (by norm_num) (norm_pos_iff.mpr hk))

private theorem rootWeight_complex_ne_zero {k : Space} (hk : k ≠ 0) :
    (rootWeight k : ℂ) ≠ 0 := by
  exact_mod_cast (rootWeight_pos hk).ne'

private theorem rootWeight_complex_norm (k : Space) : ‖(rootWeight k : ℂ)‖ = rootWeight k := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rootWeight_nonneg k)]

private theorem rootWeight_complex_measurable :
    Measurable (fun k : Space => (rootWeight k : ℂ)) := by
  unfold rootWeight
  fun_prop

private theorem root_mul_sq (k : Space) (z : ℂ) :
    ‖(rootWeight k : ℂ) * z‖ ^ 2 = energyWeight k • ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, rootWeight_complex_norm, rootWeight_sq]
  simp only [NNReal.smul_def, smul_eq_mul]

private theorem weighted_div_sq {k : Space} (hk : k ≠ 0) (z : ℂ) :
    energyWeight k • ‖z / (rootWeight k : ℂ)‖ ^ 2 = ‖z‖ ^ 2 := by
  simp only [NNReal.smul_def, smul_eq_mul, norm_div, div_pow,
    rootWeight_complex_norm, rootWeight_sq]
  field_simp [(energyWeight_real_pos hk).ne'] <;> ring

private def multiplyValue (g : OneParticle) (k : Space) : ℂ :=
  (rootWeight k : ℂ) * g k
private def divideValue (f : MasslessL2) (k : Space) : ℂ :=
  f k / (rootWeight k : ℂ)

private theorem multiplyValue_stronglyMeasurable (g : OneParticle) :
    StronglyMeasurable (multiplyValue g) :=
  rootWeight_complex_measurable.stronglyMeasurable.mul (Lp.stronglyMeasurable g)

private theorem divideValue_stronglyMeasurable (f : MasslessL2) :
    StronglyMeasurable (divideValue f) :=
  ((Lp.stronglyMeasurable f).measurable.div rootWeight_complex_measurable).stronglyMeasurable

private theorem multiplyValue_memLp (g : OneParticle) :
    MemLp (multiplyValue g) 2 P6624.massShellMeasure := by
  have hg : Integrable (fun k => ‖g k‖ ^ 2) momentumMeasure :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hgw : Integrable (fun k => ‖g k‖ ^ 2)
      (P6624.massShellMeasure.withDensity fun k => (energyWeight k : ℝ≥0∞)) := by
    rw [massless_withDensity_energyWeight]
    exact hg
  have hw : Integrable (fun k => energyWeight k • ‖g k‖ ^ 2)
      P6624.massShellMeasure :=
    (integrable_withDensity_iff_integrable_smul energyWeight_measurable).mp hgw
  apply (memLp_two_iff_integrable_sq_norm
    (multiplyValue_stronglyMeasurable g).aestronglyMeasurable).mpr
  exact hw.congr (Filter.Eventually.of_forall (fun k => (root_mul_sq k (g k)).symm))

private theorem divideValue_memLp (f : MasslessL2) : MemLp (divideValue f) 2 momentumMeasure := by
  have hf : Integrable (fun k => ‖f k‖ ^ 2) P6624.massShellMeasure :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have he : (fun k => energyWeight k • ‖divideValue f k‖ ^ 2)
      =ᵐ[P6624.massShellMeasure] (fun k => ‖f k‖ ^ 2) := by
    filter_upwards [massless_ae_ne_zero] with k hk
    exact weighted_div_sq hk (f k)
  have hw : Integrable (fun k => energyWeight k • ‖divideValue f k‖ ^ 2)
      P6624.massShellMeasure := hf.congr he.symm
  have hfw : Integrable (fun k => ‖divideValue f k‖ ^ 2)
      (P6624.massShellMeasure.withDensity fun k => (energyWeight k : ℝ≥0∞)) :=
    (integrable_withDensity_iff_integrable_smul energyWeight_measurable).mpr hw
  apply (memLp_two_iff_integrable_sq_norm
    (divideValue_stronglyMeasurable f).aestronglyMeasurable).mpr
  rw [← massless_withDensity_energyWeight]
  exact hfw

private def multiplyLp (g : OneParticle) : MasslessL2 :=
  (multiplyValue_memLp g).toLp (multiplyValue g)
private def divideLp (f : MasslessL2) : OneParticle :=
  (divideValue_memLp f).toLp (divideValue f)

private theorem multiplyLp_ae (g : OneParticle) :
    (multiplyLp g : Space → ℂ) =ᵐ[P6624.massShellMeasure] multiplyValue g :=
  MemLp.coeFn_toLp (multiplyValue_memLp g)
private theorem divideLp_ae (f : MasslessL2) :
    (divideLp f : Space → ℂ) =ᵐ[momentumMeasure] divideValue f :=
  MemLp.coeFn_toLp (divideValue_memLp f)

private theorem l2_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := congrArg (RCLike.re : ℂ → ℝ) (L2.inner_def f f)
  rw [← integral_re (𝕜 := ℂ) (L2.integrable_inner f f)] at h
  simpa (config := {congrConsts := false}) only
    [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow] using h

private theorem multiplyLp_norm_sq (g : OneParticle) : ‖multiplyLp g‖ ^ 2 = ‖g‖ ^ 2 := by
  calc
    ‖multiplyLp g‖ ^ 2 = ∫ k, ‖multiplyLp g k‖ ^ 2 ∂P6624.massShellMeasure :=
      l2_norm_sq _
    _ = ∫ k, ‖multiplyValue g k‖ ^ 2 ∂P6624.massShellMeasure := by
      apply integral_congr_ae
      filter_upwards [multiplyLp_ae g] with k hk
      rw [hk]
    _ = ∫ k, energyWeight k • ‖g k‖ ^ 2 ∂P6624.massShellMeasure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun k => root_mul_sq k (g k))
    _ = ∫ k, ‖g k‖ ^ 2 ∂momentumMeasure := by
      simpa only [massless_withDensity_energyWeight] using
        (integral_withDensity_eq_integral_smul (μ := P6624.massShellMeasure)
          energyWeight_measurable (fun k => ‖g k‖ ^ 2)).symm
    _ = ‖g‖ ^ 2 := (l2_norm_sq g).symm

private theorem multiplyLp_norm (g : OneParticle) : ‖multiplyLp g‖ = ‖g‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (multiplyLp_norm_sq g)

private theorem multiply_divide (f : MasslessL2) : multiplyLp (divideLp f) = f := by
  apply Lp.ext
  filter_upwards [multiplyLp_ae (divideLp f),
    massless_ac_momentum.ae_eq (divideLp_ae f), massless_ae_ne_zero] with k hm hd hk
  rw [hm]
  change (rootWeight k : ℂ) * divideLp f k = f k
  rw [hd]
  change (rootWeight k : ℂ) * (f k / (rootWeight k : ℂ)) = f k
  field_simp [rootWeight_complex_ne_zero hk] <;> ring

private theorem divide_multiply (g : OneParticle) : divideLp (multiplyLp g) = g := by
  apply Lp.ext
  filter_upwards [divideLp_ae (multiplyLp g),
    momentum_ac_massless.ae_eq (multiplyLp_ae g), momentum_ae_ne_zero] with k hd hm hk
  rw [hd]
  change multiplyLp g k / (rootWeight k : ℂ) = g k
  rw [hm]
  change ((rootWeight k : ℂ) * g k) / (rootWeight k : ℂ) = g k
  field_simp [rootWeight_complex_ne_zero hk] <;> ring

private def divideLinear : MasslessL2 →ₗ[ℂ] OneParticle where
  toFun := divideLp
  map_add' f g := by
    apply Lp.ext
    filter_upwards [divideLp_ae (f + g), divideLp_ae f, divideLp_ae g,
      Lp.coeFn_add (divideLp f) (divideLp g),
      momentum_ac_massless.ae_eq (Lp.coeFn_add f g)] with k hfg hf hg ha hs
    rw [hfg, ha, Pi.add_apply, hf, hg]
    unfold divideValue
    rw [hs, Pi.add_apply, add_div]
  map_smul' a f := by
    change divideLp (a • f) = a • divideLp f
    apply Lp.ext
    filter_upwards [divideLp_ae (a • f), divideLp_ae f,
      Lp.coeFn_smul a (divideLp f),
      momentum_ac_massless.ae_eq (Lp.coeFn_smul a f)] with k haf hf ha hs
    rw [haf, ha, Pi.smul_apply, hf]
    unfold divideValue
    rw [hs, Pi.smul_apply]
    simp only [smul_eq_mul]
    ring

/-- The actual whole-L2 physical Hilbert transport. Its inverse is literal
multiplication by sqrt(2|k|), constructed before the norm-isometry return. -/
def masslessHilbertTransport : MasslessL2 ≃ₗᵢ[ℂ] OneParticle where
  toLinearEquiv :=
    { toFun := divideLp
      invFun := multiplyLp
      left_inv := multiply_divide
      right_inv := divide_multiply
      map_add' := divideLinear.map_add
      map_smul' := divideLinear.map_smul }
  norm_map' f := by
    have h := multiplyLp_norm (divideLp f)
    rw [multiply_divide] at h
    exact h.symm

/-- Literal forward representative, with the original massless energy. -/
theorem masslessHilbertTransport_ae (f : MasslessL2) :
    (masslessHilbertTransport f : Space → ℂ) =ᵐ[momentumMeasure]
      (fun k => f k / (Real.sqrt (2 * ‖k‖) : ℂ)) :=
  divideLp_ae f

/-- Literal inverse representative; no selected source or support restriction. -/
theorem masslessHilbertTransport_symm_ae (g : OneParticle) :
    (masslessHilbertTransport.symm g : Space → ℂ) =ᵐ[P6624.massShellMeasure]
      (fun k => (Real.sqrt (2 * ‖k‖) : ℂ) * g k) :=
  multiplyLp_ae g

theorem masslessHilbertTransport_norm (f : MasslessL2) :
    ‖masslessHilbertTransport f‖ = ‖f‖ :=
  masslessHilbertTransport.norm_map f

theorem masslessHilbertTransport_inner (f g : MasslessL2) :
    inner ℂ (masslessHilbertTransport f) (masslessHilbertTransport g) = inner ℂ f g :=
  masslessHilbertTransport.inner_map_map f g

theorem masslessHilbertTransport_surjective : Function.Surjective masslessHilbertTransport :=
  masslessHilbertTransport.surjective

theorem masslessHilbertTransport_inverse (f : MasslessL2) (g : OneParticle) :
    masslessHilbertTransport.symm (masslessHilbertTransport f) = f ∧
      masslessHilbertTransport (masslessHilbertTransport.symm g) = g :=
  ⟨masslessHilbertTransport.symm_apply_apply f, masslessHilbertTransport.apply_symm_apply g⟩

end SixBirdsQGGR.Continuum.P6642

end
