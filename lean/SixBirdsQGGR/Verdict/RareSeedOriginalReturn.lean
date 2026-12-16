import SixBirdsQGGR.Verdict.OriginalNoiseAlternative
import SixBirdsQGGR.Verdict.Records

/-! Exact rare-source scaling on the original uniform seed measure,
with its original spectral law, parent maps and compatible noise row. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter

namespace SixBirdsQGGR.Verdict.RareSeedOriginalReturn
open ConcreteSemantics
open OriginalNoiseAlternative

/-- Zero-fill a compressed function. Negative seed values are immaterial to
the restricted original seed law; using Iic makes the interval return literal. -/
def gate (e : ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  (Iic e).indicator (fun x => f (x/e)) v

theorem seed_integral_interval (f : ℝ → ℝ) :
    (∫ v, f v ∂seeds) = ∫ v in (0:ℝ)..1, f v := by
  change (∫ v, f v ∂(volume.restrict (Icc (0:ℝ) 1))) = _
  rw [integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]

/-- Valid for EVERY real function, with mathlib's total Bochner integral.
No continuity, moment assumption or desired source spectrum is a premise. -/
theorem integral_gate (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) (f : ℝ → ℝ) :
    (∫ v, gate e f v ∂seeds) = e * (∫ v, f v ∂seeds) := by
  rw [seed_integral_interval, seed_integral_interval]
  change (∫ v in (0 : ℝ)..1, {x : ℝ | x ≤ e}.indicator (fun x => f (x/e)) v) = _
  rw [intervalIntegral.integral_indicator (μ := volume) (f := fun x : ℝ => f (x/e))
    (a₁ := 0) (a₂ := e) (a₃ := 1) ⟨he.le, he1⟩,
    intervalIntegral.integral_comp_div f (ne_of_gt he)]
  simp only [zero_div, div_self (ne_of_gt he), smul_eq_mul]

def rareSeed (e v : ℝ) : ℝ := (Real.sqrt e)⁻¹ * gate e Noise.seed v

theorem rare_seed_center (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) :
    (∫ v, rareSeed e v ∂seeds) = 0 := by
  unfold rareSeed
  rw [integral_const_mul, integral_gate e he he1, Noise.seed_center]
  ring

theorem rare_seed_variance (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) :
    (∫ v, rareSeed e v * rareSeed e v ∂seeds) = (1/3:ℝ) := by
  have hpoint : ∀ v, rareSeed e v * rareSeed e v =
      ((Real.sqrt e)⁻¹)^2 * gate e (fun w => Noise.seed w*Noise.seed w) v := by
    intro v
    by_cases hv : v ≤ e
    · simp [rareSeed, gate, Set.indicator, hv]
      ring
    · simp [rareSeed, gate, Set.indicator, hv]
  simp_rw [hpoint]
  rw [integral_const_mul, integral_gate e he he1, Noise.seed_variance]
  have hs : (Real.sqrt e)^2 = e := Real.sq_sqrt he.le
  have hn : Real.sqrt e ≠ 0 := ne_of_gt (Real.sqrt_pos.2 he)
  field_simp [hn]
  nlinarith [hs]

def spectral (e : ℝ) : SpectralSource where
  source := .otherNoise
  mass := 1
  length := 1
  noiseMultiplier := 1
  decoherenceForce _ _ := 0
  classicalForce v t := Noise.amplitude*rareSeed e v*Noise.gaussian t
  deviation _ v t := Noise.amplitude*rareSeed e v*Noise.secondPrimitive t

theorem actual_centering (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) (t : ℝ) :
    (∫ u, (spectral e).decoherenceForce u t ∂seeds)=0 ∧
    (∫ v, (spectral e).classicalForce v t ∂seeds)=0 := by
  constructor
  · simp [spectral]
  · change (∫ v, Noise.amplitude*rareSeed e v*Noise.gaussian t ∂seeds)=0
    simp_rw [show ∀ v, Noise.amplitude*rareSeed e v*Noise.gaussian t =
      (Noise.amplitude*Noise.gaussian t)*rareSeed e v by intro v; ring]
    rw [integral_const_mul, rare_seed_center e he he1, mul_zero]

theorem actual_geodesic (e u v t : ℝ) :
    (spectral e).mass * deriv (deriv ((spectral e).deviation u v)) t =
      (spectral e).decoherenceForce u t+(spectral e).classicalForce v t := by
  have hd : deriv ((spectral e).deviation u v) =
      (fun x => Noise.amplitude*rareSeed e v*Noise.primitive x) := by
    funext x
    exact ((Noise.secondPrimitive_deriv x).const_mul (Noise.amplitude*rareSeed e v)).deriv
  change 1*deriv (deriv ((spectral e).deviation u v)) t =
    0+Noise.amplitude*rareSeed e v*Noise.gaussian t
  rw [hd, ((Noise.primitive_deriv t).const_mul (Noise.amplitude*rareSeed e v)).deriv]
  ring

theorem actual_deltaD (e : ℝ) : deltaD (spectral e) = (fun _ => 0) := by
  funext t
  simp [deltaD, spectral]

theorem actual_deltaN (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) :
    deltaN (spectral e) = Noise.kernel := by
  funext t
  change (∫ v, (Noise.amplitude*rareSeed e v*Noise.gaussian t)*
    (Noise.amplitude*rareSeed e v*Noise.gaussian 0) ∂seeds)/(1:ℝ)^2=Noise.kernel t
  have hpoint : ∀ v, (Noise.amplitude*rareSeed e v*Noise.gaussian t)*
      (Noise.amplitude*rareSeed e v*Noise.gaussian 0) =
      (Noise.amplitude^2*Noise.gaussian t)*(rareSeed e v*rareSeed e v) := by
    intro v
    simp only [Noise.gaussian, zero_pow (by decide : 2≠0), mul_zero,
      Real.exp_zero, mul_one]
    ring
  simp_rw [hpoint]
  rw [integral_const_mul, rare_seed_variance e he he1]
  change Noise.amplitude^2*Noise.gaussian t*(1/3)/1^2=Noise.gain*Noise.gaussian t
  calc
    Noise.amplitude^2*Noise.gaussian t*(1/3)/1^2 = (Noise.amplitude^2/3)*Noise.gaussian t := by ring
    _ = Noise.gain*Noise.gaussian t := by rw [Noise.amplitude_square]

theorem actual_covariance (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) :
    covariance (spectral e) = Noise.kernel := by
  funext t
  change (∫ u, ∫ v, (0+Noise.amplitude*rareSeed e v*Noise.gaussian t)*
    (0+Noise.amplitude*rareSeed e v*Noise.gaussian 0) ∂seeds ∂seeds)=Noise.kernel t
  simp only [zero_add]
  have hv : (∫ v, (Noise.amplitude*rareSeed e v*Noise.gaussian t)*
      (Noise.amplitude*rareSeed e v*Noise.gaussian 0) ∂seeds)=Noise.kernel t := by
    have h := congrFun (actual_deltaN e he he1) t
    simpa only [deltaN, spectral, one_pow, div_one] using h
  rw [hv, integral_const]
  change (seeds Set.univ).toReal*Noise.kernel t=Noise.kernel t
  have hm : (seeds Set.univ).toReal=1 := by
    change ((volume.restrict (Icc (0:ℝ) 1)) Set.univ).toReal=1
    norm_num
  rw [hm, one_mul]

theorem actual_predictedPSD (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) (w : ℝ) :
    predictedPSD (spectral e) w = predictedPSD Noise.spectral w := by
  unfold predictedPSD
  rw [actual_covariance e he he1, Noise.actual_covariance]
  rfl

theorem actual_spectral_law (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) :
    SpectralLaw (spectral e) := by
  refine ⟨by norm_num [spectral], by norm_num [spectral], trivial,
    actual_centering e he he1, actual_geodesic e, ?_, ?_⟩
  · intro t
    rw [actual_covariance e he he1, actual_deltaD, actual_deltaN e he he1]
    norm_num [spectral]
  · intro omega _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [actual_covariance e he he1]
      exact Noise.kernel_admissible omega
    · rw [actual_deltaD]
      exact OriginalNullWitness.zero_fourier_admissible omega
    · rw [actual_deltaN e he he1]
      exact Noise.kernel_admissible omega
    · rw [actual_predictedPSD e he he1, Noise.actual_predictedPSD,
        actual_deltaD, actual_deltaN e he he1, OriginalNullWitness.fourier_zero]
      norm_num [spectral]
    · rfl
    · rfl
    · change predictedPSD (spectral e) omega =
        (fourier (deltaD (spectral e)) omega).re / ((1 : ℝ)^2*omega^4) +
        (fourier (deltaN (spectral e)) omega).re / ((1 : ℝ)^2*omega^4)
      rw [actual_predictedPSD e he he1, Noise.actual_predictedPSD,
        actual_deltaD, actual_deltaN e he he1, OriginalNullWitness.fourier_zero]
      norm_num
    · change 0 ≤ (fourier (deltaD (spectral e)) omega).re / ((1 : ℝ)^2*omega^4)
      rw [actual_deltaD, OriginalNullWitness.fourier_zero]
      norm_num
    · change 0 ≤ (fourier (deltaN (spectral e)) omega).re / ((1 : ℝ)^2*omega^4)
      rw [actual_deltaN e he he1]
      exact div_nonneg (Noise.kernel_fourier_re_pos omega).le (by positivity)
    · rw [actual_predictedPSD e he he1, Noise.actual_predictedPSD]
      exact div_nonneg (Noise.kernel_fourier_re_pos omega).le (by positivity)

def model (e : ℝ) : Model := {OriginalNoiseAlternative.model with spectral := spectral e}

theorem quantum_parent_return (e : ℝ) (j : State (model e)) :
    quantum (model e) j = quantum OriginalNoiseAlternative.model j := by
  change (partialTraceRight j.val.1, Process.conditionalComb j.val.2, deltaD (spectral e)) =
    (partialTraceRight j.val.1, Process.conditionalComb j.val.2, deltaD Noise.spectral)
  rw [actual_deltaD, Noise.actual_deltaD]

theorem geometry_parent_return (e : ℝ) (he : 0 < e) (he1 : e ≤ 1)
    (j : State (model e)) :
    geometry (model e) j = geometry OriginalNoiseAlternative.model j := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  · exact (actual_deltaN e he he1).trans Noise.actual_deltaN.symm

theorem actual_hybrid_coupling (e : ℝ) : HybridCouplingLaw (model e) := ⟨rfl,rfl,trivial⟩

theorem actual_source_hypotheses (e : ℝ) (he : 0 < e) (he1 : e ≤ 1)
    (k : Comparator) : SourceHypotheses (OriginalNoiseAlternative.row k) (model e) := by
  have h := OriginalNoiseAlternative.actual_source_hypotheses k
  refine ⟨h.1, h.2.1, OriginalNoiseAlternative.actual_generator_law, h.2.2.2.1, ?_⟩
  intro _
  exact ⟨actual_spectral_law e he he1, actual_hybrid_coupling e⟩

theorem actual_admitted (e : ℝ) (k : Comparator) :
    admitted (OriginalNoiseAlternative.row k) (model e) := by
  have hold := OriginalNoiseAlternative.actual_admitted k
  refine ⟨hold.1, hold.2.1, hold.2.2.1, ?_⟩
  intro query hquery
  have checked := hold.2.2.2 query hquery
  cases query <;> exact checked

theorem actual_observations (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) (k : Comparator) :
    ObsCompatible (model e) (OriginalNoiseAlternative.row k) := by
  have h := OriginalNoiseAlternative.actual_observations k
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  change thresholdCompatible .pos (predictedPSD (spectral e) 100)
    HybridSpectralTest.psdThreshold
    (HybridSpectralTest.relativeMargin*HybridSpectralTest.psdThreshold)
  rw [actual_predictedPSD e he he1]
  exact h.2.2.2

/-- Same frozen original row and original admitted family, not an abstract
Bernoulli surrogate or an assumption that the row is compatible. -/
theorem actual_compatible (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) (k : Comparator) :
    model e ∈ B (OriginalNoiseAlternative.row k) :=
  ⟨actual_admitted e k, actual_source_hypotheses e he he1 k,
    actual_observations e he he1 k⟩

theorem tested_signal (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) :
    predictedPSD (model e).spectral HybridSpectralTest.testedFrequency = (3/100000000:ℝ) := by
  rw [show (model e).spectral=spectral e from rfl,
    actual_predictedPSD e he he1, Noise.tested_signal]

/-- Deterministic original-record implication. Confidence metadata is not a
coverage theorem; the empirical failure probability remains a separate task. -/
theorem ready_negative_record_not_encloses (e : ℝ) (he : 0 < e) (he1 : e ≤ 1)
    (d : Records.RawRecord) (hready : Records.ready d=true)
    (hnegative : (Records.rowOf d).hybrid=.neg) :
    ¬ Records.Encloses d (model e) := by
  intro hcover
  have hscalar : Records.scalar d.spectrum (1/(10:ℚ)^46) (1/(10:ℚ)^48)=.neg := by
    simpa [Records.rowOf, hready] using hnegative
  have hs := Records.scalar_sound d.spectrum
    (predictedPSD (model e).spectral HybridSpectralTest.testedFrequency)
    (1/(10:ℚ)^46) (1/(10:ℚ)^48) hcover.2.2.2
  rw [hscalar, tested_signal e he he1] at hs
  norm_num [thresholdCompatible] at hs

theorem silent_path (e v : ℝ) (hv : e < v) :
    (∀ t, (spectral e).classicalForce v t=0) ∧
    (∀ u t, (spectral e).deviation u v t=0) := by
  have hs : rareSeed e v=0 := by
    simp [rareSeed, gate, Set.indicator, not_le.mpr hv]
  simp [spectral, hs]

theorem silent_seed_mass (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) :
    (seeds (Ioc e 1)).toReal = 1-e := by
  have hsub : Ioc e 1 ⊆ Icc (0:ℝ) 1 := by
    intro v hv
    exact ⟨le_of_lt (he.trans hv.1), hv.2⟩
  change ((volume.restrict (Icc (0:ℝ) 1)) (Ioc e 1)).toReal=1-e
  rw [Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.mpr hsub, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr he1)]

end SixBirdsQGGR.Verdict.RareSeedOriginalReturn
end
