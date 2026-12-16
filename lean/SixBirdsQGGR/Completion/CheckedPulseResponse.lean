import SixBirdsQGGR.Completion.CheckedPotentialContrast

/-! Recover a spectral coordinate from single-time displacements. The
seed amplitude is unknown. The calibration uses a fixed response shape
and the independently maintained geodesic law. -/
noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
open MeasureTheory

namespace SixBirdsQGGR.Completion.Assay
open Verdict Verdict.ConcreteSemantics Integration.Stage4Argument

namespace Pulse
open OriginalNoiseAlternative.Noise

/-- An instrument class specified without any spectral value. -/
def Shape (s : SpectralSource) : Prop :=
  ∃ A : ℝ → ℝ → ℝ, Measurable (Function.uncurry A) ∧
    (∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1, |A u v| ≤ 1) ∧
    ∀ u v t, s.deviation u v t = s.length * amplitude * A u v * secondPrimitive t

def reading (s : SpectralSource) (u v : ℝ) : ℝ :=
  s.deviation u v 1 / (s.length * amplitude * secondPrimitive 1)

def click (s : SpectralSource) : ℝ :=
  ∫ u, ∫ v, threshold (reading s u v ^ 2) ∂seeds ∂seeds

theorem response_pos : 0 < secondPrimitive 1 := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (primitive_continuous.intervalIntegrable _ _) ?_ zero_lt_one
  exact fun x hx => intervalIntegral.intervalIntegral_pos_of_pos
    (gaussian_continuous.intervalIntegrable _ _) gaussian_pos hx.1

theorem seed_mem : ∀ᵐ u ∂seeds, u ∈ Set.Icc (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

theorem mean_bound (f : ℝ → ℝ) (hf : Measurable f)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable f seeds ∧ 0 ≤ (∫ x, f x ∂seeds) ∧ (∫ x, f x ∂seeds) ≤ 1 := by
  letI : IsProbabilityMeasure seeds := seed_probability
  have hi : Integrable f seeds := by
    refine (integrable_const (μ := seeds) (1:ℝ)).mono' hf.aestronglyMeasurable ?_
    filter_upwards [seed_mem] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (h x hx).1] using (h x hx).2
  refine ⟨hi,integral_nonneg_of_ae (seed_mem.mono fun x hx => (h x hx).1),?_⟩
  have hl := integral_mono_ae hi (integrable_const (μ := seeds) (1:ℝ))
    (seed_mem.mono fun x hx => (h x hx).2)
  simpa using hl

theorem measurement (s : SpectralSource) (hl : 0 < s.length) (A : ℝ → ℝ → ℝ)
    (hm : Measurable (Function.uncurry A))
    (hb : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1, |A u v| ≤ 1)
    (hd : ∀ u v t, s.deviation u v t = s.length * amplitude * A u v * secondPrimitive t) :
    click s = (∫ u, ∫ v, A u v ^ 2 ∂seeds ∂seeds) ∧
    (0 ≤ click s ∧ click s ≤ 1) ∧
    Integrable (fun u => ∫ v, A u v ^ 2 ∂seeds) seeds ∧
    (∀ᵐ u ∂seeds, Integrable (fun v => A u v ^ 2) seeds) := by
  letI : IsProbabilityMeasure seeds := seed_probability
  have hr (u v : ℝ) : reading s u v = A u v := by
    rw [reading,hd,div_eq_iff (mul_pos (mul_pos hl amplitude_pos) response_pos).ne']
    ring
  have hsq (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) :
      0 ≤ A u v ^ 2 ∧ A u v ^ 2 ≤ 1 := by
    obtain ⟨hn,hp⟩ := abs_le.mp (hb u hu v hv)
    exact ⟨sq_nonneg _,by nlinarith⟩
  have he : click s = (∫ u, ∫ v, A u v ^ 2 ∂seeds ∂seeds) := by
    apply integral_congr_ae
    filter_upwards [seed_mem] with u hu
    apply integral_congr_ae
    filter_upwards [seed_mem] with v hv
    rw [hr,threshold_eq (hsq u hu v hv)]
  have hs : Measurable (Function.uncurry (fun u v => A u v ^ 2)) := hm.pow_const (2:ℕ)
  have inner (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :=
    mean_bound (fun v => A u v ^ 2)
      (hs.comp (measurable_const.prodMk measurable_id)) (hsq u hu)
  have outer := mean_bound (fun u => ∫ v, A u v ^ 2 ∂seeds)
    hs.stronglyMeasurable.integral_prod_right.measurable (fun u hu => (inner u hu).2)
  exact ⟨he, he.symm ▸ outer.2, outer.1, seed_mem.mono fun u hu => (inner u hu).1⟩

/-- No Fourier identity is imposed on the detector. Derive the
covariance from the two time derivatives of the measured displacement. -/
theorem covariance_eq (s : SpectralSource) (hl : SpectralLaw s) (h : Shape s) :
    (0 ≤ click s ∧ click s ≤ 1) ∧
    covariance s = fun t => (3 * (s.mass * s.length)^2 * click s) * kernel t := by
  obtain ⟨A,hm,hb,hd⟩ := h
  obtain ⟨hc,hu,_,_⟩ := measurement s hl.2.1 A hm hb hd
  refine ⟨hu, ?_⟩
  have hf (u v t : ℝ) : s.decoherenceForce u t + s.classicalForce v t =
      s.mass * (s.length * amplitude * A u v * gaussian t) := by
    rw [← hl.2.2.2.2.1 u v t]
    have ge : s.deviation u v = fun t => s.length * amplitude * A u v * secondPrimitive t :=
      funext (hd u v)
    have de : deriv (s.deviation u v) =
        fun t => s.length * amplitude * A u v * primitive t := by
      rw [ge]
      exact funext fun t => ((secondPrimitive_deriv t).const_mul
        (s.length * amplitude * A u v)).deriv
    rw [de, ((primitive_deriv t).const_mul (s.length * amplitude * A u v)).deriv]
  funext t
  let c := 3 * (s.mass * s.length)^2 * kernel t
  have mul (u v : ℝ) :
      (s.decoherenceForce u t + s.classicalForce v t) *
        (s.decoherenceForce u 0 + s.classicalForce v 0) = c * A u v ^ 2 := by
    rw [hf,hf]
    dsimp only [c, kernel]
    rw [← amplitude_square,show gaussian 0 = 1 by norm_num [gaussian]]
    ring
  have inner (u : ℝ) :
      (∫ v, (s.decoherenceForce u t + s.classicalForce v t) *
        (s.decoherenceForce u 0 + s.classicalForce v 0) ∂seeds) =
        c * (∫ v, A u v ^ 2 ∂seeds) := by
    simp_rw [mul]
    rw [integral_const_mul]
  unfold covariance
  simp_rw [inner]
  rw [integral_const_mul,← hc]
  dsimp only [c]
  ring

theorem fourier_scale (c : ℝ) :
    (fourier (fun t => c * kernel t) 100).re = c * 3 := by
  have h := (abel_of_continuous_integrable (fun t => c * kernel t)
    (continuous_const.mul kernel_continuous) (kernel_integrable.const_mul c) 100).2
  have e : (fun t : ℝ => Complex.exp (Complex.I*(100*t)) * ((c * kernel t : ℝ) : ℂ)) =
      (fun t : ℝ => (c:ℂ) * (Complex.exp (Complex.I*(100*t)) * (kernel t : ℂ))) := by
    funext t
    rw [Complex.ofReal_mul]
    ring
  have hc : fourier (fun t => c * kernel t) 100 = (c:ℂ) * fourier kernel 100 := by
    rw [h, (abel_of_continuous_integrable kernel kernel_continuous kernel_integrable 100).2]
    push_cast
    simp only [Complex.ofReal_mul] at e
    rw [e, integral_const_mul]
  rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, tested_fourier]
  ring

theorem calibrated (s : SpectralSource) (hl : SpectralLaw s) (h : Shape s) :
    (0 ≤ click s ∧ click s ≤ 1) ∧
      predictedPSD s HybridSpectralTest.testedFrequency = (9 / 10^8) * click s := by
  obtain ⟨hu,hc⟩ := covariance_eq s hl h
  refine ⟨hu, ?_⟩
  change predictedPSD s 100 = _
  rw [predictedPSD, hc, fourier_scale]
  have hm := hl.1
  have hk := hl.2.1
  field_simp
  ring

end Pulse

end SixBirdsQGGR.Completion.Assay
