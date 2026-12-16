import Mathlib
import SixBirdsQGGR.Continuum.C2ContinuousTestReturn
import SixBirdsQGGR.Continuum.KruskalMassRecovery
import SixBirdsQGGR.Continuum.CommonHilbert

/-!
ORIGINAL V2.C2.JOINT: constructive localized scalar one-particle component.
SOURCE ONLY: the parent owns the sole compiler lane. No qualification inferred.
The carrier, native measure, finite stages, actual sites and weights are exactly
those of the accepted C2GlobalNativeSampling family for every real M > 0.
Complex profiles retain phase. No global-volume normalization is performed.
No D3 payload, instrument/protocol dynamics, causal/metric joint convergence,
Kerr or evaporation return is asserted. This does not close C2.JOINT/FAMILY.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Metric MeasureTheory Filter
open scoped Topology BigOperators ENNReal NNReal CompactlySupported
open scoped BoundedContinuousFunction InnerProductSpace ComplexConjugate

namespace SixBirdsQGGR.Continuum.C2NativeLocalizedQuantum
open C2GlobalSphere C2GlobalSphereVolume C2KruskalExhaustion C2GlobalNativeSampling
open C2ContinuousTestReturn
attribute [local instance] Classical.propDecidable

abbrev Bulk (M : ℝ) (hM : 0 < M) := Lp ℂ 2 (nativeMeasure M hM)

def normProfile (f : C_c(FullTarget, ℂ)) : C_c(FullTarget, ℝ) where
  toFun x := ‖f x‖
  continuous_toFun := f.continuous.norm
  hasCompactSupport' := f.hasCompactSupport.comp_left (by simp (config := {congrConsts := false}) : ‖(0 : ℂ)‖ = 0)

def energyProfile (f : C_c(FullTarget, ℂ)) : C_c(FullTarget, ℝ) :=
  normProfile f * normProfile f

@[simp] theorem energyProfile_apply (f : C_c(FullTarget, ℂ)) (x : FullTarget) :
    energyProfile f x = ‖f x‖ ^ 2 := by simp (config := {congrConsts := false}) [energyProfile, normProfile, pow_two]

def pullback (M : ℝ) (hM : 0 < M) (n : ℕ) (f : C_c(FullTarget, ℂ)) :
    FullTarget → ℂ :=
  (targetStage n).indicator (fun x => f (extendedQuantizer M hM n x))

theorem pullback_measurable (M : ℝ) (hM : 0 < M) (n : ℕ)
    (f : C_c(FullTarget, ℂ)) : Measurable (pullback M hM n f) :=
  (f.continuous.measurable.comp (extendedQuantizer_measurable M hM n)).indicator
    (targetStage_measurable n)

theorem pullback_norm (M : ℝ) (hM : 0 < M) (n : ℕ)
    (f : C_c(FullTarget, ℂ)) (x : FullTarget) :
    ‖pullback M hM n f x‖ = stagePullback M hM n (normProfile f) x := by
  classical
  by_cases hx : x ∈ targetStage n <;>
    simp (config := {congrConsts := false}) [pullback, stagePullback, normProfile, hx]

theorem pullback_energy (M : ℝ) (hM : 0 < M) (n : ℕ)
    (f : C_c(FullTarget, ℂ)) (x : FullTarget) :
    ‖pullback M hM n f x‖ ^ 2 = stagePullback M hM n (energyProfile f) x := by
  classical
  by_cases hx : x ∈ targetStage n <;>
    simp (config := {congrConsts := false}) [pullback, stagePullback, hx]

theorem pullback_tendsto (M : ℝ) (hM : 0 < M) (f : C_c(FullTarget, ℂ))
    (x : FullTarget) : Tendsto (fun n => pullback M hM n f x) atTop (𝓝 (f x)) := by
  apply Tendsto.congr' (f₁ := fun n => f (extendedQuantizer M hM n x))
  · filter_upwards [eventually_mem_targetStage x] with n hn
    exact (indicator_of_mem hn (fun y => f (extendedQuantizer M hM n y))).symm
  · exact (f.continuous.tendsto x).comp (extendedQuantizer_tendsto M hM x)

theorem profile_memLp (M : ℝ) (hM : 0 < M) (f : C_c(FullTarget, ℂ)) :
    MemLp (fun x => f x) 2 (nativeMeasure M hM) := by
  apply (memLp_two_iff_integrable_sq_norm f.continuous.measurable.aestronglyMeasurable).2
  have he : (energyProfile f : FullTarget → ℝ) = fun x => ‖f x‖ ^ 2 :=
    funext (energyProfile_apply f)
  change Integrable (fun x : FullTarget => ‖f x‖ ^ 2) (nativeMeasure M hM)
  rw [← he]
  exact compact_test_integrable M hM (energyProfile f)

theorem pullback_memLp (M : ℝ) (hM : 0 < M) (n : ℕ) (f : C_c(FullTarget, ℂ)) :
    MemLp (pullback M hM n f) 2 (nativeMeasure M hM) := by
  have hmass : nativeMeasure M hM (targetStage n) ≠ ∞ :=
    ((nativeMeasure_stage M hM n).trans_lt (stage_mass_lt_top M hM n)).ne
  have hdom := memLp_indicator_const (μ := nativeMeasure M hM) 2
    (targetStage_measurable n) ‖f.toBoundedContinuousFunction‖ (Or.inr hmass)
  apply hdom.mono' (pullback_measurable M hM n f).aestronglyMeasurable
  apply ae_of_all
  intro x
  classical
  by_cases hx : x ∈ targetStage n
  · simp (config := {congrConsts := false}) only [pullback, indicator_of_mem hx]
    exact f.toBoundedContinuousFunction.norm_coe_le_norm _
  · simp (config := {congrConsts := false}) [pullback, hx]

def targetVector (M : ℝ) (hM : 0 < M) (f : C_c(FullTarget, ℂ)) : Bulk M hM :=
  (profile_memLp M hM f).toLp f

def sampleVector (M : ℝ) (hM : 0 < M) (n : ℕ) (f : C_c(FullTarget, ℂ)) : Bulk M hM :=
  (pullback_memLp M hM n f).toLp (pullback M hM n f)

theorem targetVector_ae (M : ℝ) (hM : 0 < M) (f : C_c(FullTarget, ℂ)) :
    targetVector M hM f =ᵐ[nativeMeasure M hM] f := (profile_memLp M hM f).coeFn_toLp

theorem sampleVector_ae (M : ℝ) (hM : 0 < M) (n : ℕ) (f : C_c(FullTarget, ℂ)) :
    sampleVector M hM n f =ᵐ[nativeMeasure M hM] pullback M hM n f :=
  (pullback_memLp M hM n f).coeFn_toLp

/-- General actual L2 identity, proved from its integral inner product. -/
theorem norm_sq_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have he : inner ℂ u u = ((∫ x, ‖u x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def]
    simp_rw (config := {congrConsts := false}) [inner_self_eq_norm_sq_to_K]
    calc
      _ = ∫ x, ((‖u x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => (Complex.ofReal_pow ‖u x‖ 2).symm)
      _ = _ := integral_complex_ofReal (μ := μ) (f := fun x : X => ‖u x‖ ^ 2)
  calc
    ‖u‖ ^ 2 = (inner ℂ u u).re := norm_sq_eq_re_inner (𝕜 := ℂ) u
    _ = _ := by rw [he]; rfl

def energy (M : ℝ) (hM : 0 < M) (f : C_c(FullTarget, ℂ)) : ℝ :=
  ∫ x, ‖f x‖ ^ 2 ∂nativeMeasure M hM

def sampleEnergy (M : ℝ) (hM : 0 < M) (n : ℕ) (f : C_c(FullTarget, ℂ)) : ℝ :=
  ∑ i : Sample M hM n, (weight M hM n i).toReal * ‖f (site M hM n i)‖ ^ 2

theorem targetVector_norm_sq (M : ℝ) (hM : 0 < M) (f : C_c(FullTarget, ℂ)) :
    ‖targetVector M hM f‖ ^ 2 = energy M hM f := by
  rw [norm_sq_integral]
  apply integral_congr_ae
  exact (targetVector_ae M hM f).mono (fun x h => by dsimp only; rw [h])

/-- Exact actual weighted event norm, including zero weights. -/
theorem sampleVector_norm_sq (M : ℝ) (hM : 0 < M) (n : ℕ) (f : C_c(FullTarget, ℂ)) :
    ‖sampleVector M hM n f‖ ^ 2 = sampleEnergy M hM n f := by
  rw [norm_sq_integral]
  calc
    (∫ x, ‖sampleVector M hM n f x‖ ^ 2 ∂nativeMeasure M hM) =
        ∫ x, stagePullback M hM n (energyProfile f) x ∂nativeMeasure M hM := by
      apply integral_congr_ae
      exact (sampleVector_ae M hM n f).mono (fun x hx => by dsimp only; rw [hx, pullback_energy])
    _ = ∫ x, energyProfile f x ∂nativeSamples M hM n := stagePullback_integral M hM n _
    _ = sampleEnergy M hM n f := by
      change (∫ x, (energyProfile f).toBoundedContinuousFunction x ∂nativeSamples M hM n) = _
      rw [nativeSamples_quadrature M hM n (energyProfile f).toBoundedContinuousFunction]
      simp (config := {congrConsts := false}) [sampleEnergy]

theorem sampleEnergy_tendsto (M : ℝ) (hM : 0 < M) (f : C_c(FullTarget, ℂ)) :
    Tendsto (fun n => sampleEnergy M hM n f) atTop (𝓝 (energy M hM f)) := by
  simpa (config := {congrConsts := false}) [sampleEnergy, energy] using
    weighted_events_compact_continuous_tendsto M hM (energyProfile f)

theorem sampleEnergy_eventually_pos (M : ℝ) (hM : 0 < M) (f : C_c(FullTarget, ℂ))
    (hf : 0 < energy M hM f) : ∀ᶠ n in atTop, 0 < sampleEnergy M hM n f :=
  (sampleEnergy_tendsto M hM f).eventually (Ioi_mem_nhds hf)

/-- Fixed genuine compact buffer inherited from the accepted real norm test.
The target bound is earned by taking its pointwise limit. -/
theorem common_buffer (M : ℝ) (hM : 0 < M) (f : C_c(FullTarget, ℂ)) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      (∀ x, ‖f x‖ ≤ (targetStage N).indicator (fun _ => C) x) ∧
      ∀ᶠ n in atTop, ∀ x,
        ‖pullback M hM n f x‖ ≤ (targetStage N).indicator (fun _ => C) x := by
  obtain ⟨N, hN⟩ := stagePullback_eventually_dominated M hM (normProfile f)
  let C := ‖(normProfile f).toBoundedContinuousFunction‖
  have hb : ∀ᶠ n in atTop, ∀ x,
      ‖pullback M hM n f x‖ ≤ (targetStage N).indicator (fun _ => C) x := by
    filter_upwards [hN] with n hn x
    have h := hn x
    rw [← pullback_norm M hM n f x, norm_norm] at h
    exact h
  refine ⟨N, C, norm_nonneg _, ?_, hb⟩
  intro x
  exact le_of_tendsto ((pullback_tendsto M hM f x).norm) (hb.mono (fun _ hn => hn x))

/-- Actual squared L2 error tends to zero. Domination has fixed compact mass,
never the diverging mass of K_n. -/
theorem pullback_square_error_tendsto (M : ℝ) (hM : 0 < M)
    (f : C_c(FullTarget, ℂ)) :
    Tendsto (fun n => ∫ x, ‖pullback M hM n f x - f x‖ ^ 2 ∂nativeMeasure M hM)
      atTop (𝓝 0) := by
  obtain ⟨N, C, hC, htarget, hsample⟩ := common_buffer M hM f
  let D : FullTarget → ℝ := (targetStage N).indicator (fun _ => (2 * C) ^ 2)
  have hmass : nativeMeasure M hM (targetStage N) < ∞ :=
    (nativeMeasure_stage M hM N).trans_lt (stage_mass_lt_top M hM N)
  have hdom : Integrable D (nativeMeasure M hM) :=
    (integrable_indicator_iff (targetStage_measurable N)).mpr
      (integrableOn_const hmass.ne enorm_ne_top)
  have hb : ∀ᶠ n in atTop, ∀ᵐ x ∂nativeMeasure M hM,
      ‖‖pullback M hM n f x - f x‖ ^ 2‖ ≤ D x := by
    filter_upwards [hsample] with n hn
    apply ae_of_all
    intro x
    have ht := htarget x
    have hs := hn x
    have he := norm_sub_le (pullback M hM n f x) (f x)
    classical
    by_cases hx : x ∈ targetStage N
    · simp (config := {congrConsts := false}) only [indicator_of_mem hx] at ht hs
      simp (config := {congrConsts := false}) only [D, indicator_of_mem hx, Real.norm_eq_abs]
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    · simp (config := {congrConsts := false}) only [indicator_of_notMem hx] at ht hs
      have h0 : pullback M hM n f x - f x = 0 := by
        rw [norm_eq_zero.mp (le_antisymm hs (norm_nonneg _)),
          norm_eq_zero.mp (le_antisymm ht (norm_nonneg _)), sub_self]
      simp (config := {congrConsts := false}) [D, hx, h0]
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := nativeMeasure M hM)
    (F := fun n x => ‖pullback M hM n f x - f x‖ ^ 2)
    (f := fun _ => (0 : ℝ)) D
    (Eventually.of_forall (fun n =>
      (((pullback_measurable M hM n f).sub f.continuous.measurable).norm.pow_const 2).aestronglyMeasurable))
    hb hdom (ae_of_all _ (fun x => by
      simpa (config := {congrConsts := false}) using (((pullback_tendsto M hM f x).sub_const (f x)).norm.pow 2)))
  simpa (config := {congrConsts := false}) using hlim

/-- Phase-preserving convergence in the actual fixed native Hilbert space. -/
theorem sampleVector_tendsto (M : ℝ) (hM : 0 < M) (f : C_c(FullTarget, ℂ)) :
    Tendsto (fun n => sampleVector M hM n f) atTop (𝓝 (targetVector M hM f)) := by
  have he (n : ℕ) : ‖sampleVector M hM n f - targetVector M hM f‖ ^ 2 =
      ∫ x, ‖pullback M hM n f x - f x‖ ^ 2 ∂nativeMeasure M hM := by
    rw [norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (sampleVector M hM n f) (targetVector M hM f),
      sampleVector_ae M hM n f, targetVector_ae M hM f] with x hx hs ht
    dsimp only [Pi.sub_apply] at hx ⊢
    rw [hx, hs, ht]
  have hsq : Tendsto (fun n => ‖sampleVector M hM n f - targetVector M hM f‖ ^ 2)
      atTop (𝓝 0) := by
    simpa (config := {congrConsts := false}) only [he] using pullback_square_error_tendsto M hM f
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  change Tendsto (fun n => Real.sqrt (‖sampleVector M hM n f - targetVector M hM f‖ ^ 2))
    atTop (𝓝 (Real.sqrt 0)) at hsqrt
  have hn : Tendsto (fun n => ‖sampleVector M hM n f - targetVector M hM f‖)
      atTop (𝓝 0) := by simpa (config := {congrConsts := false}) [Real.sqrt_sq_eq_abs] using hsqrt
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa (config := {congrConsts := false}) only [dist_eq_norm] using hn)

/-- Totalized only at zero: all unit-norm assertions below require earned positivity.
Early zero stages stay zero and do not affect the cofinal-tail convergence. -/
def normalize {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] (u : K) : K :=
  ((‖u‖ : ℂ)⁻¹) • u

theorem normalize_norm {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (u : K) (hu : u ≠ 0) : ‖normalize u‖ = 1 := by
  rw [normalize, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

def normalizedTarget (M : ℝ) (hM : 0 < M) (f : C_c(FullTarget, ℂ)) : Bulk M hM :=
  normalize (targetVector M hM f)

def normalizedSample (M : ℝ) (hM : 0 < M) (n : ℕ) (f : C_c(FullTarget, ℂ)) : Bulk M hM :=
  normalize (sampleVector M hM n f)

theorem targetVector_ne_zero (M : ℝ) (hM : 0 < M) (f : C_c(FullTarget, ℂ))
    (hf : 0 < energy M hM f) : targetVector M hM f ≠ 0 := by
  intro hz
  have he := targetVector_norm_sq M hM f
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at he
  linarith

theorem normalizedTarget_norm (M : ℝ) (hM : 0 < M) (f : C_c(FullTarget, ℂ))
    (hf : 0 < energy M hM f) : ‖normalizedTarget M hM f‖ = 1 :=
  normalize_norm _ (targetVector_ne_zero M hM f hf)

theorem normalizedSample_eventually_norm (M : ℝ) (hM : 0 < M)
    (f : C_c(FullTarget, ℂ)) (hf : 0 < energy M hM f) :
    ∀ᶠ n in atTop, ‖normalizedSample M hM n f‖ = 1 := by
  filter_upwards [sampleEnergy_eventually_pos M hM f hf] with n hn
  apply normalize_norm
  intro hz
  have he := sampleVector_norm_sq M hM n f
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at he
  linarith

theorem normalizedSample_tendsto (M : ℝ) (hM : 0 < M)
    (f : C_c(FullTarget, ℂ)) (hf : 0 < energy M hM f) :
    Tendsto (fun n => normalizedSample M hM n f) atTop (𝓝 (normalizedTarget M hM f)) := by
  have hv := sampleVector_tendsto M hM f
  have hn : (‖targetVector M hM f‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr (targetVector_ne_zero M hM f hf)
  exact (((Complex.continuous_ofReal.tendsto _).comp hv.norm).inv₀ hn).smul hv

/-- Every fixed bounded operator, including non-selfadjoint ones. -/
theorem every_bounded_operator_tendsto (M : ℝ) (hM : 0 < M)
    (f : C_c(FullTarget, ℂ)) (hf : 0 < energy M hM f)
    (T : Bulk M hM →L[ℂ] Bulk M hM) :
    Tendsto (fun n => inner ℂ (normalizedSample M hM n f) (T (normalizedSample M hM n f)))
      atTop (𝓝 (inner ℂ (normalizedTarget M hM f) (T (normalizedTarget M hM f)))) := by
  have h := normalizedSample_tendsto M hM f hf
  exact h.inner (T.continuous.tendsto _ |>.comp h)

/-- Earned quantitative expectation control on the actual normalized tail. -/
theorem every_bounded_operator_eventual_bound (M : ℝ) (hM : 0 < M)
    (f : C_c(FullTarget, ℂ)) (hf : 0 < energy M hM f)
    (T : Bulk M hM →L[ℂ] Bulk M hM) :
    ∀ᶠ n in atTop,
      ‖inner ℂ (normalizedSample M hM n f) (T (normalizedSample M hM n f)) -
        inner ℂ (normalizedTarget M hM f) (T (normalizedTarget M hM f))‖ ≤
        2 * ‖T‖ * ‖normalizedSample M hM n f - normalizedTarget M hM f‖ := by
  filter_upwards [normalizedSample_eventually_norm M hM f hf] with n hn
  exact C2CommonHilbert.operator_expectation_difference T _ _ hn
    (normalizedTarget_norm M hM f hf)

/-- A genuine complex event ket with ACTUAL square-root native weights. -/
def eventAmplitude (M : ℝ) (hM : 0 < M) (n : ℕ) (f : C_c(FullTarget, ℂ))
    (i : Sample M hM n) : ℂ :=
  (Real.sqrt (weight M hM n i).toReal : ℂ) * f (site M hM n i)

theorem eventAmplitude_norm_sq (M : ℝ) (hM : 0 < M) (n : ℕ)
    (f : C_c(FullTarget, ℂ)) (i : Sample M hM n) :
    ‖eventAmplitude M hM n f i‖ ^ 2 =
      (weight M hM n i).toReal * ‖f (site M hM n i)‖ ^ 2 := by
  simp (config := {congrConsts := false}) [eventAmplitude, norm_mul, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]

def eventKet (M : ℝ) (hM : 0 < M) (n : ℕ) (f : C_c(FullTarget, ℂ)) :
    EuclideanSpace ℂ (Sample M hM n) := WithLp.toLp 2 (eventAmplitude M hM n f)

theorem eventKet_norm_sq (M : ℝ) (hM : 0 < M) (n : ℕ) (f : C_c(FullTarget, ℂ)) :
    ‖eventKet M hM n f‖ ^ 2 = sampleEnergy M hM n f := by
  change ‖WithLp.toLp 2 (eventAmplitude M hM n f)‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl (fun i hi => eventAmplitude_norm_sq M hM n f i)

/-- Every bounded continuous real event readout, with its physical native weights.
The accepted C_c theorem applies to g*||f||², not to g on infinite total mass. -/
def readoutProfile (f : C_c(FullTarget, ℂ)) (g : FullTarget →ᵇ ℝ) : C_c(FullTarget, ℝ) where
  toFun x := g x * ‖f x‖ ^ 2
  continuous_toFun := g.continuous.mul (f.continuous.norm.pow 2)
  hasCompactSupport' := by
    have h : HasCompactSupport ((fun z : ℂ => ‖z‖ ^ 2) ∘ f) :=
      f.hasCompactSupport.comp_left (by simp)
    exact HasCompactSupport.mul_left (f := (g : FullTarget → ℝ)) h

/-- Weighted Born expectations of all bounded continuous position readouts. -/
theorem born_readout_tendsto (M : ℝ) (hM : 0 < M) (f : C_c(FullTarget, ℂ))
    (hf : 0 < energy M hM f) (g : FullTarget →ᵇ ℝ) :
    Tendsto (fun n => (∑ i : Sample M hM n,
      ‖eventAmplitude M hM n f i‖ ^ 2 * g (site M hM n i)) / sampleEnergy M hM n f)
      atTop (𝓝 ((∫ x, ‖f x‖ ^ 2 * g x ∂nativeMeasure M hM) / energy M hM f)) := by
  have hnum := weighted_events_compact_continuous_tendsto M hM (readoutProfile f g)
  have he (n : ℕ) : (∑ i : Sample M hM n,
      (weight M hM n i).toReal * readoutProfile f g (site M hM n i)) =
      ∑ i : Sample M hM n, ‖eventAmplitude M hM n f i‖ ^ 2 * g (site M hM n i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [eventAmplitude_norm_sq]
    change (weight M hM n i).toReal * (g (site M hM n i) * ‖f (site M hM n i)‖ ^ 2) = _
    ring
  have ht : (∫ x, readoutProfile f g x ∂nativeMeasure M hM) =
      ∫ x, ‖f x‖ ^ 2 * g x ∂nativeMeasure M hM := by
    apply integral_congr_ae
    exact ae_of_all _ (fun x => mul_comm _ _)
  simp_rw (config := {congrConsts := false}) [he, ht] at hnum
  exact hnum.div (sampleEnergy_tendsto M hM f) hf.ne'

/-- Exact normalization of the finite Born law when its earned energy is positive. -/
theorem born_probabilities_sum (M : ℝ) (hM : 0 < M) (n : ℕ)
    (f : C_c(FullTarget, ℂ)) (hn : 0 < sampleEnergy M hM n f) :
    (∑ i : Sample M hM n, ‖eventAmplitude M hM n f i‖ ^ 2 / sampleEnergy M hM n f) = 1 := by
  simp_rw (config := {congrConsts := false}) [eventAmplitude_norm_sq]
  rw [← Finset.sum_div]
  exact div_self hn.ne'


/-! Actual finite-label embedding. Zero-measure labels receive distinct countable
auxiliary coordinates; their event coefficients are exactly zero. -/
def nativeCell (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Sample M hM n) : Set FullTarget :=
  Subtype.val '' cell M hM n i

theorem nativeCell_measurable (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Sample M hM n) :
    MeasurableSet (nativeCell M hM n i) :=
  (MeasurableEmbedding.subtype_coe (targetStage_measurable n)).measurableSet_image'
    (cell_measurable M hM n i)

theorem nativeCell_mass (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Sample M hM n) :
    nativeMeasure M hM (nativeCell M hM n i) = weight M hM n i := by
  change nativeMeasure M hM (Subtype.val '' cell M hM n i) =
    (nativeMeasure M hM).comap Subtype.val (cell M hM n i)
  exact (comap_subtype_coe_apply (targetStage_measurable n) _ _).symm

theorem nativeCell_lt_top (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Sample M hM n) :
    nativeMeasure M hM (nativeCell M hM n i) < ∞ := by
  rw [nativeCell_mass]
  exact weight_lt_top M hM n i

theorem nativeCell_disjoint (M : ℝ) (hM : 0 < M) (n : ℕ) :
    Pairwise (fun i j : Sample M hM n => Disjoint (nativeCell M hM n i) (nativeCell M hM n j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro x ⟨y, hy, hxy⟩ ⟨z, hz, hxz⟩
  have hyz : y = z := Subtype.ext (hxy.trans hxz.symm)
  subst z
  exact Set.disjoint_left.mp (cells_disjoint M hM n hij) hy hz

def cellVector (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Sample M hM n) : Bulk M hM :=
  indicatorConstLp 2 (nativeCell_measurable M hM n i) (nativeCell_lt_top M hM n i).ne (1 : ℂ)

theorem cellVector_ae (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Sample M hM n) :
    cellVector M hM n i =ᵐ[nativeMeasure M hM]
      (nativeCell M hM n i).indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn

theorem indicator_inner {X : Type*} [MeasurableSpace X] (s t : Set X) (x : X) :
    inner ℂ (s.indicator (fun _ => (1 : ℂ)) x) (t.indicator (fun _ => (1 : ℂ)) x) =
      (s ∩ t).indicator (fun _ => (1 : ℂ)) x := by
  classical
  by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp (config := {congrConsts := false}) [hs, ht]

theorem cellVector_inner (M : ℝ) (hM : 0 < M) (n : ℕ)
    (i j : Sample M hM n) :
    inner ℂ (cellVector M hM n i) (cellVector M hM n j) =
      ((nativeMeasure M hM).real (nativeCell M hM n i ∩ nativeCell M hM n j) : ℂ) := by
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ x, (nativeCell M hM n i ∩ nativeCell M hM n j).indicator
        (fun _ => (1 : ℂ)) x ∂nativeMeasure M hM := by
      apply integral_congr_ae
      filter_upwards [cellVector_ae M hM n i, cellVector_ae M hM n j] with x hi hj
      rw [hi, hj, indicator_inner]
    _ = _ := by
      rw [integral_indicator ((nativeCell_measurable M hM n i).inter
        (nativeCell_measurable M hM n j)), integral_const]
      simp (config := {congrConsts := false}) [measureReal_def]

theorem cellVector_norm_sq (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Sample M hM n) :
    ‖cellVector M hM n i‖ ^ 2 = (weight M hM n i).toReal := by
  calc
    ‖cellVector M hM n i‖ ^ 2 =
        (inner ℂ (cellVector M hM n i) (cellVector M hM n i)).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = _ := by
      rw [cellVector_inner, inter_self, Complex.ofReal_re]
      simp (config := {congrConsts := false}) only [measureReal_def, nativeCell_mass]

theorem cellVector_zero_of_weight_zero (M : ℝ) (hM : 0 < M) (n : ℕ)
    (i : Sample M hM n) (hi : (weight M hM n i).toReal = 0) : cellVector M hM n i = 0 := by
  apply norm_eq_zero.mp
  have he := cellVector_norm_sq M hM n i
  rw [hi] at he
  nlinarith [norm_nonneg (cellVector M hM n i)]

abbrev Tag (M : ℝ) (hM : 0 < M) := Σ n : ℕ, Sample M hM n
abbrev Aux (M : ℝ) (hM : 0 < M) := lp (fun _ : Tag M hM => ℂ) 2
abbrev H (M : ℝ) (hM : 0 < M) := WithLp 2 (Bulk M hM × Aux M hM)

instance tag_countable (M : ℝ) (hM : 0 < M) : Countable (Tag M hM) := by infer_instance

def bulkEmbedding (M : ℝ) (hM : 0 < M) : Bulk M hM →ₗᵢ[ℂ] H M hM := by
  let L : Bulk M hM →ₗ[ℂ] H M hM :=
    { toFun := fun u => WithLp.toLp 2 (u, 0)
      map_add' := by
        intro u v
        change WithLp.toLp 2 (u + v, (0 : Aux M hM)) =
          WithLp.toLp 2 (u + v, (0 : Aux M hM) + 0)
        rw [zero_add]
      map_smul' := by
        intro c u
        change WithLp.toLp 2 (c • u, (0 : Aux M hM)) =
          WithLp.toLp 2 (c • u, c • (0 : Aux M hM))
        rw [smul_zero] }
  exact L.isometryOfInner (by intro u v; simp (config := {congrConsts := false}) [L, WithLp.prod_inner_apply])

def auxiliary (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Sample M hM n) : H M hM :=
  WithLp.toLp 2 (0, lp.single 2 ⟨n, i⟩ 1)

theorem auxiliary_inner (M : ℝ) (hM : 0 < M) (n : ℕ) (i j : Sample M hM n) :
    inner ℂ (auxiliary M hM n i) (auxiliary M hM n j) = if i = j then 1 else 0 := by
  classical
  by_cases h : i = j <;>
    simp (config := {congrConsts := false}) [auxiliary, WithLp.prod_inner_apply, lp.inner_single_left, lp.single_apply,
      Pi.single_apply, h]

theorem bulk_auxiliary_inner (M : ℝ) (hM : 0 < M) (n : ℕ)
    (i : Sample M hM n) (u : Bulk M hM) :
    inner ℂ (bulkEmbedding M hM u) (auxiliary M hM n i) = 0 := by
  simp (config := {congrConsts := false}) [bulkEmbedding, auxiliary, WithLp.prod_inner_apply]

theorem auxiliary_bulk_inner (M : ℝ) (hM : 0 < M) (n : ℕ)
    (i : Sample M hM n) (u : Bulk M hM) :
    inner ℂ (auxiliary M hM n i) (bulkEmbedding M hM u) = 0 := by
  simp (config := {congrConsts := false}) [bulkEmbedding, auxiliary, WithLp.prod_inner_apply]

def basis (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Sample M hM n) : H M hM :=
  if 0 < (weight M hM n i).toReal then
    bulkEmbedding M hM (((Real.sqrt (weight M hM n i).toReal : ℂ)⁻¹) • cellVector M hM n i)
  else auxiliary M hM n i

theorem basis_orthonormal (M : ℝ) (hM : 0 < M) (n : ℕ) :
    Orthonormal ℂ (basis M hM n) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i = j
  · subst j
    by_cases hi : 0 < (weight M hM n i).toReal
    · have he : inner ℂ (cellVector M hM n i) (cellVector M hM n i) =
          ((weight M hM n i).toReal : ℂ) := by
        rw [cellVector_inner, inter_self, measureReal_def, nativeCell_mass]
      have hs := Real.sq_sqrt hi.le
      have hne : (Real.sqrt (weight M hM n i).toReal : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hi).ne'
      rw [basis, if_pos hi, (bulkEmbedding M hM).inner_map_map,
        inner_smul_left, inner_smul_right, he]
      simp (config := {congrConsts := false}) only [map_inv₀, Complex.conj_ofReal, if_pos rfl]
      rw [show ((weight M hM n i).toReal : ℂ) =
        (Real.sqrt (weight M hM n i).toReal : ℂ) ^ 2 by exact_mod_cast hs.symm]
      field_simp [hne] <;> simp (config := {congrConsts := false}) <;> ring
    · simp (config := {congrConsts := false}) only [basis, if_neg hi, auxiliary_inner, if_pos rfl]
  · have he : inner ℂ (cellVector M hM n i) (cellVector M hM n j) = 0 := by
      rw [cellVector_inner, Set.disjoint_iff_inter_eq_empty.mp
        (nativeCell_disjoint M hM n hij)]
      simp (config := {congrConsts := false})
    by_cases hi : 0 < (weight M hM n i).toReal <;>
      by_cases hj : 0 < (weight M hM n j).toReal
    · simp (config := {congrConsts := false}) [basis, hi, hj, hij, (bulkEmbedding M hM).inner_map_map,
        inner_smul_left, inner_smul_right, he]
    · simp (config := {congrConsts := false}) only [basis, if_pos hi, if_neg hj, if_neg hij, bulk_auxiliary_inner]
    · simp (config := {congrConsts := false}) only [basis, if_neg hi, if_pos hj, if_neg hij, auxiliary_bulk_inner]
    · simp (config := {congrConsts := false}) only [basis, if_neg hi, if_neg hj, auxiliary_inner, if_neg hij]

def stageIsometry (M : ℝ) (hM : 0 < M) (n : ℕ) :
    EuclideanSpace ℂ (Sample M hM n) →ₗᵢ[ℂ] H M hM :=
  C2CommonHilbert.synthesisIsometry (basis M hM n) (basis_orthonormal M hM n)

/-- Zero weights are discharged as zero L2 functions, not assumed positive. -/
theorem basis_weight_coefficient (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Sample M hM n) :
    (Real.sqrt (weight M hM n i).toReal : ℂ) • basis M hM n i =
      bulkEmbedding M hM (cellVector M hM n i) := by
  by_cases hi : 0 < (weight M hM n i).toReal
  · have hne : (Real.sqrt (weight M hM n i).toReal : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hi).ne'
    rw [basis, if_pos hi, ← (bulkEmbedding M hM).map_smul,
      smul_smul, mul_inv_cancel₀ hne, one_smul]
  · have hz : (weight M hM n i).toReal = 0 :=
      le_antisymm (le_of_not_gt hi) ENNReal.toReal_nonneg
    simp (config := {congrConsts := false}) [hz, cellVector_zero_of_weight_zero M hM n i hz]

/-- Pointwise partition identity through the ACTUAL accepted native labels. -/
theorem pullback_partition (M : ℝ) (hM : 0 < M) (n : ℕ)
    (f : C_c(FullTarget, ℂ)) (x : FullTarget) :
    pullback M hM n f x = ∑ i : Sample M hM n,
      f (site M hM n i) • (nativeCell M hM n i).indicator (fun _ => (1 : ℂ)) x := by
  classical
  by_cases hx : x ∈ targetStage n
  · let i : Sample M hM n := label M hM n ⟨x, hx⟩
    have hxi : x ∈ nativeCell M hM n i := ⟨⟨x, hx⟩, rfl, rfl⟩
    have hsite : site M hM n i = extendedQuantizer M hM n x := by
      rw [extendedQuantizer_of_mem M hM n x hx]
      rfl
    rw [Finset.sum_eq_single i]
    · simp (config := {congrConsts := false}) [pullback, hx, hxi, hsite]
    · intro j hj hji
      have hxj : x ∉ nativeCell M hM n j := fun h =>
        Set.disjoint_left.mp (nativeCell_disjoint M hM n hji) h hxi
      simp (config := {congrConsts := false}) [hxj]
    · simp (config := {congrConsts := false})
  · have hall (i : Sample M hM n) : x ∉ nativeCell M hM n i := by
      rintro ⟨y, hy, rfl⟩
      exact hx y.property
    simp (config := {congrConsts := false}) [pullback, hx, hall]

/-- Finite sums and scalar multiplication retain their actual a.e. realization. -/
theorem cellVector_sum_ae (M : ℝ) (hM : 0 < M) (n : ℕ) (f : C_c(FullTarget, ℂ)) :
    (∑ i : Sample M hM n, f (site M hM n i) • cellVector M hM n i : Bulk M hM) =ᵐ[nativeMeasure M hM]
      (fun x => ∑ i : Sample M hM n,
        f (site M hM n i) • (nativeCell M hM n i).indicator (fun _ => (1 : ℂ)) x) := by
  classical
  have h (s : Finset (Sample M hM n)) :
      (∑ i ∈ s, f (site M hM n i) • cellVector M hM n i : Bulk M hM) =ᵐ[nativeMeasure M hM]
        (fun x => ∑ i ∈ s, f (site M hM n i) •
          (nativeCell M hM n i).indicator (fun _ => (1 : ℂ)) x) := by
    induction s using Finset.induction_on with
    | empty => simpa (config := {congrConsts := false}) using (Lp.coeFn_zero ℂ 2 (nativeMeasure M hM))
    | @insert i s hi ih =>
      simp (config := {congrConsts := false}) only [Finset.sum_insert hi]
      exact (Lp.coeFn_add _ _).trans
        (((Lp.coeFn_smul _ _).trans ((cellVector_ae M hM n i).const_smul _)).add ih)
  exact h Finset.univ

theorem sampleVector_partition (M : ℝ) (hM : 0 < M) (n : ℕ) (f : C_c(FullTarget, ℂ)) :
    sampleVector M hM n f = ∑ i : Sample M hM n,
      f (site M hM n i) • cellVector M hM n i := by
  apply Lp.ext
  exact (sampleVector_ae M hM n f).trans
    ((cellVector_sum_ae M hM n f).trans
      (ae_of_all _ (fun x => (pullback_partition M hM n f x).symm))).symm

/-- The actual sqrt(weight)*f(site) finite ket is the SAME piecewise-constant
native L2 pullback under an earned isometry. No independent quantum endpoint
field or test-dependent sampler occurs. -/
theorem finite_event_isometry_return (M : ℝ) (hM : 0 < M) (n : ℕ) (f : C_c(FullTarget, ℂ)) :
    stageIsometry M hM n (eventKet M hM n f) = bulkEmbedding M hM (sampleVector M hM n f) := by
  change (∑ i : Sample M hM n, eventAmplitude M hM n f i • basis M hM n i) = _
  simp_rw (config := {congrConsts := false}) [eventAmplitude, mul_comm _ (f _), mul_smul, basis_weight_coefficient,
    ← (bulkEmbedding M hM).map_smul]
  rw [← map_sum, sampleVector_partition]

/-- Genuine common-H convergence of the finite event kets under their actual
isometries. Unit norm is earned eventually, as proved above in the bulk. -/
theorem normalized_finite_event_commonHilbert_tendsto (M : ℝ) (hM : 0 < M)
    (f : C_c(FullTarget, ℂ)) (hf : 0 < energy M hM f) :
    Tendsto (fun n => stageIsometry M hM n (normalize (eventKet M hM n f))) atTop
      (𝓝 (bulkEmbedding M hM (normalizedTarget M hM f))) := by
  have he (n : ℕ) : stageIsometry M hM n (normalize (eventKet M hM n f)) =
      bulkEmbedding M hM (normalizedSample M hM n f) := by
    have hn : ‖eventKet M hM n f‖ = ‖sampleVector M hM n f‖ := by
      have h1 := eventKet_norm_sq M hM n f
      have h2 := sampleVector_norm_sq M hM n f
      nlinarith [norm_nonneg (eventKet M hM n f), norm_nonneg (sampleVector M hM n f)]
    rw [normalize, (stageIsometry M hM n).map_smul, finite_event_isometry_return,
      hn, ← (bulkEmbedding M hM).map_smul]
    rfl
  simp_rw (config := {congrConsts := false}) [he]
  exact (bulkEmbedding M hM).continuous.tendsto _ |>.comp (normalizedSample_tendsto M hM f hf)

/-- Every bounded operator on the common bulk-plus-countable-auxiliary Hilbert
space; this does not identify such operators with D3 physical protocols. -/
theorem commonHilbert_every_operator_tendsto (M : ℝ) (hM : 0 < M)
    (f : C_c(FullTarget, ℂ)) (hf : 0 < energy M hM f)
    (T : H M hM →L[ℂ] H M hM) :
    Tendsto (fun n => inner ℂ (stageIsometry M hM n (normalize (eventKet M hM n f)))
      (T (stageIsometry M hM n (normalize (eventKet M hM n f))))) atTop
      (𝓝 (inner ℂ (bulkEmbedding M hM (normalizedTarget M hM f))
        (T (bulkEmbedding M hM (normalizedTarget M hM f))))) := by
  have h := normalized_finite_event_commonHilbert_tendsto M hM f hf
  exact h.inner (T.continuous.tendsto _ |>.comp h)


/-! Constructed nonvacuity on the actual positive finite native probe. -/
theorem native_compact_cutoff {K : Set FullTarget} (hK : IsCompact K) :
    ∃ f : C_c(FullTarget, ℝ), EqOn f 1 K ∧ ∀ x, 0 ≤ f x := by
  obtain ⟨N, hN⟩ := targetStage_cofinal hK
  let O : Set FullTarget := Subtype.val ⁻¹' core (N + 1)
  have hopen : IsOpen O := (core_open (N + 1)).preimage continuous_subtype_val
  have hsub : O ⊆ targetStage (N + 1) := fun x hx => core_subset_stage (N + 1) hx
  have hcl : IsCompact (closure O) :=
    (targetStage_compact (N + 1)).of_isClosed_subset isClosed_closure
      (closure_minimal hsub (targetStage_compact (N + 1)).isClosed)
  obtain ⟨f, hsupp, hone, hbound⟩ := exists_tsupport_one_of_isOpen_isClosed
    hopen hcl hK.isClosed (fun x hx => stage_subset_core_succ N (hN hx))
  have hcs : HasCompactSupport (f : FullTarget → ℝ) :=
    hcl.of_isClosed_subset (isClosed_tsupport _) (hsupp.trans subset_closure)
  exact ⟨⟨f, hcs⟩, hone, fun x => (hbound x).1⟩

theorem native_closedProbe_compact :
    IsCompact (Subtype.val ⁻¹' C2KruskalMassRecovery.closedProbe : Set FullTarget) := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have he : Subtype.val ''
      (Subtype.val ⁻¹' C2KruskalMassRecovery.closedProbe : Set FullTarget) =
      C2KruskalMassRecovery.closedProbe := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, C2KruskalMassRecovery.closedProbe_native hx⟩, hx, rfl⟩
  rw [he]
  exact C2KruskalMassRecovery.closedProbe_compact

/-- For EVERY M>0 an actual complex C_c profile has strictly positive native L2
energy. Positivity is inherited from the proved actual Kruskal probe volume;
it is not an assumed field of a quantum-law structure. -/
theorem exists_positive_energy_profile (M : ℝ) (hM : 0 < M) :
    ∃ f : C_c(FullTarget, ℂ), 0 < energy M hM f := by
  obtain ⟨g, hone, hnonneg⟩ := native_compact_cutoff native_closedProbe_compact
  let f : C_c(FullTarget, ℂ) :=
    { toFun := fun x => (g x : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp g.continuous
      hasCompactSupport' := g.hasCompactSupport.comp_left Complex.ofReal_zero }
  refine ⟨f, ?_⟩
  have hprobe : nativeMeasure M hM C2KruskalMassRecovery.nativeProbe =
      C2KruskalMassRecovery.rawMass M hM := C2KruskalMassRecovery.native_probe_mass M hM
  have hs : C2KruskalMassRecovery.nativeProbe ⊆ Function.support (energyProfile f) := by
    intro x hx
    have hxclosed : x ∈ (Subtype.val ⁻¹' C2KruskalMassRecovery.closedProbe : Set FullTarget) :=
      C2KruskalMassRecovery.probe_subset_closed hx
    have hg : g x = 1 := hone hxclosed
    simp (config := {congrConsts := false}) [Function.mem_support, f, hg]
  have hp : 0 < nativeMeasure M hM (Function.support (energyProfile f)) := by
    calc
      0 < C2KruskalMassRecovery.rawMass M hM := C2KruskalMassRecovery.rawMass_pos M hM
      _ = nativeMeasure M hM C2KruskalMassRecovery.nativeProbe := hprobe.symm
      _ ≤ _ := measure_mono hs
  have hi := compact_test_integrable M hM (energyProfile f)
  have hpos := (integral_pos_iff_support_of_nonneg
    (fun x => by simp (config := {congrConsts := false}) only [energyProfile_apply]; positivity) hi).mpr hp
  simpa (config := {congrConsts := false}) [energy] using hpos

/-- The nonzero-profile source is compatible with the actual finite positive
probe, not a counting or rational replacement. -/
theorem positive_finite_probe (M : ℝ) (hM : 0 < M) :
    0 < nativeMeasure M hM C2KruskalMassRecovery.nativeProbe ∧
      nativeMeasure M hM C2KruskalMassRecovery.nativeProbe < ∞ := by
  rw [show nativeMeasure M hM C2KruskalMassRecovery.nativeProbe =
    C2KruskalMassRecovery.rawMass M hM from C2KruskalMassRecovery.native_probe_mass M hM]
  exact ⟨C2KruskalMassRecovery.rawMass_pos M hM, C2KruskalMassRecovery.rawMass_lt_top M hM⟩

/-- The finite ket's true normalization is the same denominator used in the
weighted Born readout; no assumption that all early stages see the support. -/
theorem normalized_event_coordinates (M : ℝ) (hM : 0 < M) (n : ℕ)
    (f : C_c(FullTarget, ℂ)) (i : Sample M hM n) :
    ‖normalize (eventKet M hM n f) i‖ ^ 2 =
      ‖eventAmplitude M hM n f i‖ ^ 2 / sampleEnergy M hM n f := by
  change ‖((‖eventKet M hM n f‖ : ℂ)⁻¹) * eventAmplitude M hM n f i‖ ^ 2 = _
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), mul_pow, inv_pow, eventKet_norm_sq]
  ring

theorem normalized_eventKet_eventually_norm (M : ℝ) (hM : 0 < M)
    (f : C_c(FullTarget, ℂ)) (hf : 0 < energy M hM f) :
    ∀ᶠ n in atTop, ‖normalize (eventKet M hM n f)‖ = 1 := by
  filter_upwards [sampleEnergy_eventually_pos M hM f hf] with n hn
  apply normalize_norm
  intro hzero
  have he := eventKet_norm_sq M hM n f
  rw [hzero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at he
  linarith

/-- The coordinate Born law of the normalized ACTUAL finite ket returns every
bounded continuous real native position readout. -/
theorem normalized_event_born_tendsto (M : ℝ) (hM : 0 < M)
    (f : C_c(FullTarget, ℂ)) (hf : 0 < energy M hM f) (g : FullTarget →ᵇ ℝ) :
    Tendsto (fun n => ∑ i : Sample M hM n,
      ‖normalize (eventKet M hM n f) i‖ ^ 2 * g (site M hM n i)) atTop
      (𝓝 ((∫ x, ‖f x‖ ^ 2 * g x ∂nativeMeasure M hM) / energy M hM f)) := by
  have he (n : ℕ) : (∑ i : Sample M hM n,
      ‖normalize (eventKet M hM n f) i‖ ^ 2 * g (site M hM n i)) =
      (∑ i : Sample M hM n, ‖eventAmplitude M hM n f i‖ ^ 2 * g (site M hM n i)) /
        sampleEnergy M hM n f := by
    simp_rw (config := {congrConsts := false}) [normalized_event_coordinates, div_mul_eq_mul_div]
    exact (Finset.sum_div _ _ _).symm
  simp_rw (config := {congrConsts := false}) [he]
  exact born_readout_tendsto M hM f hf g


/-- Explicit target function: f divided by its actual native L2 norm. -/
theorem normalizedTarget_ae (M : ℝ) (hM : 0 < M) (f : C_c(FullTarget, ℂ)) :
    normalizedTarget M hM f =ᵐ[nativeMeasure M hM]
      (fun x => f x / (‖targetVector M hM f‖ : ℂ)) := by
  apply (Lp.coeFn_smul _ _).trans
  filter_upwards [targetVector_ae M hM f] with x hx
  change (‖targetVector M hM f‖ : ℂ)⁻¹ * (targetVector M hM f) x = _
  rw [hx, div_eq_mul_inv, mul_comm]

/-- Explicit sampled function with the SAME quantizer and cells. -/
theorem normalizedSample_ae (M : ℝ) (hM : 0 < M) (n : ℕ) (f : C_c(FullTarget, ℂ)) :
    normalizedSample M hM n f =ᵐ[nativeMeasure M hM]
      (fun x => pullback M hM n f x / (‖sampleVector M hM n f‖ : ℂ)) := by
  apply (Lp.coeFn_smul _ _).trans
  filter_upwards [sampleVector_ae M hM n f] with x hx
  change (‖sampleVector M hM n f‖ : ℂ)⁻¹ * (sampleVector M hM n f) x = _
  rw [hx, div_eq_mul_inv, mul_comm]

/-- Every normalized embedded finite ket is unit on the earned cofinal tail. -/
theorem normalized_commonHilbert_eventually_norm (M : ℝ) (hM : 0 < M)
    (f : C_c(FullTarget, ℂ)) (hf : 0 < energy M hM f) :
    ∀ᶠ n in atTop, ‖stageIsometry M hM n (normalize (eventKet M hM n f))‖ = 1 := by
  filter_upwards [normalized_eventKet_eventually_norm M hM f hf] with n hn
  rw [(stageIsometry M hM n).norm_map, hn]

/-- Actual operator norm bound after the finite-label common-H embedding. -/
theorem commonHilbert_every_operator_eventual_bound (M : ℝ) (hM : 0 < M)
    (f : C_c(FullTarget, ℂ)) (hf : 0 < energy M hM f)
    (T : H M hM →L[ℂ] H M hM) :
    ∀ᶠ n in atTop,
      ‖inner ℂ (stageIsometry M hM n (normalize (eventKet M hM n f)))
          (T (stageIsometry M hM n (normalize (eventKet M hM n f)))) -
        inner ℂ (bulkEmbedding M hM (normalizedTarget M hM f))
          (T (bulkEmbedding M hM (normalizedTarget M hM f)))‖ ≤
        2 * ‖T‖ * ‖stageIsometry M hM n (normalize (eventKet M hM n f)) -
          bulkEmbedding M hM (normalizedTarget M hM f)‖ := by
  filter_upwards [normalized_commonHilbert_eventually_norm M hM f hf] with n hn
  apply C2CommonHilbert.operator_expectation_difference T _ _ hn
  rw [(bulkEmbedding M hM).norm_map, normalizedTarget_norm M hM f hf]

end SixBirdsQGGR.Continuum.C2NativeLocalizedQuantum
end
