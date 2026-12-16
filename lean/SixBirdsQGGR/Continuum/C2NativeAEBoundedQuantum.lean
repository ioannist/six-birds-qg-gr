import Mathlib
import SixBirdsQGGR.Continuum.C2NativeLocalizedQuantum

/-!
SOURCE ONLY. Same accepted native sampler; compact measurable profiles which are
continuous a.e. are allowed, so null-frontier indicators are not falsely called
C_c. All domination is earned from actual compact native exhaustion. This module
is a source dependency, not a checked analytic return or completed C2 claim.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open scoped Classical
open Set Function Metric MeasureTheory Filter
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate

namespace SixBirdsQGGR.Continuum.C2NativeAEBoundedQuantum
open C2GlobalSphere C2GlobalSphereVolume C2KruskalExhaustion C2GlobalNativeSampling
open C2ContinuousTestReturn

/-- Measurable compact support only; no continuity assertion is hidden here. -/
def pullback (M : ℝ) (hM : 0 < M) (n : ℕ) (f : FullTarget → ℂ) : FullTarget → ℂ :=
  (targetStage n).indicator (fun x => f (extendedQuantizer M hM n x))

theorem pullback_measurable (M : ℝ) (hM : 0 < M) (n : ℕ)
    (f : FullTarget → ℂ) (hf : Measurable f) : Measurable (pullback M hM n f) :=
  (hf.comp (extendedQuantizer_measurable M hM n)).indicator (targetStage_measurable n)

theorem pullback_tendsto (M : ℝ) (hM : 0 < M) (f : FullTarget → ℂ) (x : FullTarget)
    (hf : ContinuousAt f x) : Tendsto (fun n => pullback M hM n f x) atTop (𝓝 (f x)) := by
  apply Tendsto.congr' (f₁ := fun n => f (extendedQuantizer M hM n x))
  · filter_upwards [eventually_mem_targetStage x] with n hn
    exact (indicator_of_mem hn (fun y => f (extendedQuantizer M hM n y))).symm
  · exact hf.tendsto.comp (extendedQuantizer_tendsto M hM x)

theorem compact_set_buffer {K : Set FullTarget} (hK : IsCompact K) :
    ∃ N : ℕ, ∃ delta : ℝ, 0 < delta ∧
      ∀ x y : FullTarget, y ∈ K → dist x y < delta → x ∈ targetStage N := by
  obtain ⟨N, hN⟩ := targetStage_cofinal hK
  have hopen : IsOpen (Subtype.val ⁻¹' core (N+1) : Set FullTarget) :=
    (core_open (N+1)).preimage continuous_subtype_val
  obtain ⟨delta, hdelta, hbuffer⟩ := hK.exists_thickening_subset_open hopen
    (fun x hx => stage_subset_core_succ N (hN hx))
  refine ⟨N+1, delta, hdelta, ?_⟩
  intro x y hy hxy
  exact core_subset_stage (N+1) (hbuffer (Metric.mem_thickening_iff.mpr ⟨y, hy, hxy⟩))

theorem compact_memLp (M : ℝ) (hM : 0 < M) (f : FullTarget → ℂ) (hf : Measurable f)
    {K : Set FullTarget} (hK : IsCompact K) (hzero : ∀ x, x ∉ K → f x = 0)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖f x‖ ≤ C) : MemLp f 2 (nativeMeasure M hM) := by
  have hdom := memLp_indicator_const (μ := nativeMeasure M hM) 2 hK.measurableSet C
    (Or.inr hK.measure_lt_top.ne)
  apply hdom.mono' hf.aestronglyMeasurable
  apply ae_of_all
  intro x
  classical
  by_cases hx : x ∈ K
  · simpa (config := {congrConsts := false}) [hx] using hbound x
  · simp (config := {congrConsts := false}) [hx, hzero x hx]

theorem pullback_memLp (M : ℝ) (hM : 0 < M) (n : ℕ) (f : FullTarget → ℂ)
    (hf : Measurable f) (C : ℝ) (hbound : ∀ x, ‖f x‖ ≤ C) :
    MemLp (pullback M hM n f) 2 (nativeMeasure M hM) := by
  have hm : nativeMeasure M hM (targetStage n) ≠ ∞ :=
    ((nativeMeasure_stage M hM n).trans_lt (stage_mass_lt_top M hM n)).ne
  have hdom := memLp_indicator_const (μ := nativeMeasure M hM) 2 (targetStage_measurable n) C (Or.inr hm)
  apply hdom.mono' (pullback_measurable M hM n f hf).aestronglyMeasurable
  apply ae_of_all
  intro x
  classical
  by_cases hx : x ∈ targetStage n
  · simpa (config := {congrConsts := false}) [pullback, hx] using hbound (extendedQuantizer M hM n x)
  · simp (config := {congrConsts := false}) [pullback, hx]

/-- Fixed compact domination for both actual target and quantizer pullback. -/
theorem common_buffer (M : ℝ) (hM : 0 < M) (f : FullTarget → ℂ)
    {K : Set FullTarget} (hK : IsCompact K) (hzero : ∀ x, x ∉ K → f x = 0)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖f x‖ ≤ C) :
    ∃ N : ℕ, (∀ x, ‖f x‖ ≤ (targetStage N).indicator (fun _ => C) x) ∧
      ∀ᶠ n in atTop, ∀ x, ‖pullback M hM n f x‖ ≤ (targetStage N).indicator (fun _ => C) x := by
  obtain ⟨N, delta, hdelta, hb⟩ := compact_set_buffer hK
  have hn : ∀ x, f x ≠ 0 → x ∈ K := fun x hx => by
    by_contra h
    exact hx (hzero x h)
  refine ⟨N, ?_, ?_⟩
  · intro x
    classical
    by_cases hx : x ∈ targetStage N
    · simpa (config := {congrConsts := false}) [hx] using hbound x
    · have hfx : f x = 0 := by
        by_contra h
        exact hx (hb x x (hn x h) (by simpa (config := {congrConsts := false}) using hdelta))
      simp (config := {congrConsts := false}) [hx, hfx]
  · filter_upwards [(mesh_tendsto_zero M hM).eventually (Iio_mem_nhds hdelta)] with n hmesh x
    classical
    by_cases hx : x ∈ targetStage n
    · rw [pullback, indicator_of_mem hx]
      by_cases hz : f (extendedQuantizer M hM n x) = 0
      · simp (config := {congrConsts := false}) only [hz, norm_zero]
        exact indicator_nonneg (fun _ _ => hC) x
      · have hxN := hb x (extendedQuantizer M hM n x) (hn _ hz)
          (by rw [dist_comm]; exact (extendedQuantizer_dist_le M hM n x).trans_lt hmesh)
        simpa (config := {congrConsts := false}) [hxN] using hbound (extendedQuantizer M hM n x)
    · simp (config := {congrConsts := false}) only [pullback, indicator_of_notMem hx, norm_zero]
      exact indicator_nonneg (fun _ _ => hC) x

/-- Genuine L2 error return for every bounded measurable compactly supported
complex profile continuous almost everywhere, including null-frontier indicators. -/
theorem square_error_tendsto (M : ℝ) (hM : 0 < M) (f : FullTarget → ℂ) (hf : Measurable f)
    {K : Set FullTarget} (hK : IsCompact K) (hzero : ∀ x, x ∉ K → f x = 0)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖f x‖ ≤ C)
    (hcont : ∀ᵐ x ∂nativeMeasure M hM, ContinuousAt f x) :
    Tendsto (fun n => ∫ x, ‖pullback M hM n f x - f x‖ ^ 2 ∂nativeMeasure M hM) atTop (𝓝 0) := by
  obtain ⟨N, htarget, hsample⟩ := common_buffer M hM f hK hzero C hC hbound
  let D : FullTarget → ℝ := (targetStage N).indicator (fun _ => (2*C)^2)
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
      have hz : pullback M hM n f x - f x = 0 := by
        rw [norm_eq_zero.mp (le_antisymm hs (norm_nonneg _)),
          norm_eq_zero.mp (le_antisymm ht (norm_nonneg _)), sub_self]
      simp (config := {congrConsts := false}) [D, hx, hz]
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := nativeMeasure M hM)
    (F := fun n x => ‖pullback M hM n f x - f x‖ ^ 2) (f := fun _ => (0 : ℝ)) D
    (Eventually.of_forall (fun n => (((pullback_measurable M hM n f hf).sub hf).norm.pow_const 2).aestronglyMeasurable))
    hb hdom (hcont.mono (fun x hx => by
      simpa (config := {congrConsts := false}) using (((pullback_tendsto M hM f x hx).sub_const (f x)).norm.pow 2)))
  simpa (config := {congrConsts := false}) using hlim

def targetVector (M : ℝ) (hM : 0 < M) (f : FullTarget → ℂ) (hf : Measurable f)
    {K : Set FullTarget} (hK : IsCompact K) (hzero : ∀ x, x ∉ K → f x = 0)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖f x‖ ≤ C) : Lp ℂ 2 (nativeMeasure M hM) :=
  (compact_memLp M hM f hf hK hzero C hC hbound).toLp f

def sampleVector (M : ℝ) (hM : 0 < M) (n : ℕ) (f : FullTarget → ℂ)
    (hf : Measurable f) (C : ℝ) (hbound : ∀ x, ‖f x‖ ≤ C) : Lp ℂ 2 (nativeMeasure M hM) :=
  (pullback_memLp M hM n f hf C hbound).toLp (pullback M hM n f)

theorem sampleVector_tendsto (M : ℝ) (hM : 0 < M) (f : FullTarget → ℂ) (hf : Measurable f)
    {K : Set FullTarget} (hK : IsCompact K) (hzero : ∀ x, x ∉ K → f x = 0)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖f x‖ ≤ C)
    (hcont : ∀ᵐ x ∂nativeMeasure M hM, ContinuousAt f x) :
    Tendsto (fun n => sampleVector M hM n f hf C hbound) atTop
      (𝓝 (targetVector M hM f hf hK hzero C hC hbound)) := by
  let u := targetVector M hM f hf hK hzero C hC hbound
  let v := fun n => sampleVector M hM n f hf C hbound
  have he (n : ℕ) : ‖v n - u‖ ^ 2 = ∫ x, ‖pullback M hM n f x - f x‖ ^ 2 ∂nativeMeasure M hM := by
    rw [C2NativeLocalizedQuantum.norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (v n) u,
      (pullback_memLp M hM n f hf C hbound).coeFn_toLp,
      (compact_memLp M hM f hf hK hzero C hC hbound).coeFn_toLp] with x hx hv hu
    dsimp only [Pi.sub_apply] at hx ⊢
    change (v n) x = pullback M hM n f x at hv
    change u x = f x at hu
    rw [hx, hv, hu]
  have hsq : Tendsto (fun n => ‖v n - u‖ ^ 2) atTop (𝓝 0) := by
    simpa (config := {congrConsts := false}) only [he] using square_error_tendsto M hM f hf hK hzero C hC hbound hcont
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  change Tendsto (fun n => Real.sqrt (‖v n - u‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) at hsqrt
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa (config := {congrConsts := false}) [dist_eq_norm, Real.sqrt_sq_eq_abs] using hsqrt

/-- Actual compact null-frontier sets supply all a.e.-continuity hypotheses. -/
theorem indicator_ae_continuous (M : ℝ) (hM : 0 < M) (S : Set FullTarget)
    (hfront : nativeMeasure M hM (frontier S) = 0) :
    ∀ᵐ x ∂nativeMeasure M hM, ContinuousAt (S.indicator (fun _ => (1 : ℂ))) x := by
  have hnot : ∀ᵐ x ∂nativeMeasure M hM, x ∉ frontier S := by simpa (config := {congrConsts := false}) only [ae_iff, not_not] using hfront
  exact hnot.mono (fun x hx => continuousOn_const.continuousAt_indicator hx)


/-- Actual finite quadrature also holds for measurable tests. No convergence
is inferred from measurability alone. -/
theorem measurable_quadrature (M : ℝ) (hM : 0 < M) (n : ℕ)
    (g : FullTarget → ℝ) (hg : Measurable g) :
    (∫ x, g x ∂nativeSamples M hM n) =
      ∑ i : Sample M hM n, (weight M hM n i).toReal * g (site M hM n i) := by
  have hi : Integrable (fun i => g (site M hM n i)) (sourceMeasure M hM n) := .of_finite
  rw [nativeSamples_source_pushforward,
    integral_map (site_measurable M hM n).aemeasurable hg.aestronglyMeasurable,
    integral_fintype _ hi]
  simp (config := {congrConsts := false}) only [measureReal_def, sourceMeasure_atom, smul_eq_mul]

theorem measurable_pullback_integral (M : ℝ) (hM : 0 < M) (n : ℕ)
    (g : FullTarget → ℝ) (hg : Measurable g) :
    (∫ x, (targetStage n).indicator (fun x => g (extendedQuantizer M hM n x)) x ∂nativeMeasure M hM) =
      ∫ x, g x ∂nativeSamples M hM n := by
  classical
  rw [integral_indicator (targetStage_measurable n),
    ← integral_subtype_comap (targetStage_measurable n)]
  change (∫ x : Carrier n, g (extendedQuantizer M hM n x.val) ∂localMeasure M hM n) =
    ∫ x : FullTarget, g x ∂(localMeasure M hM n).map (quantizedPoint M hM n)
  rw [integral_map (f := g) (quantizedPoint_measurable M hM n).aemeasurable hg.aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => congrArg g (extendedQuantizer_of_mem M hM n x.val x.property))

theorem sampleVector_norm_sq (M : ℝ) (hM : 0 < M) (n : ℕ) (f : FullTarget → ℂ)
    (hf : Measurable f) (C : ℝ) (hbound : ∀ x, ‖f x‖ ≤ C) :
    ‖sampleVector M hM n f hf C hbound‖ ^ 2 =
      ∑ i : Sample M hM n, (weight M hM n i).toReal * ‖f (site M hM n i)‖ ^ 2 := by
  rw [C2NativeLocalizedQuantum.norm_sq_integral]
  have he : (∫ x, ‖sampleVector M hM n f hf C hbound x‖ ^ 2 ∂nativeMeasure M hM) =
      ∫ x, (targetStage n).indicator
        (fun x => ‖f (extendedQuantizer M hM n x)‖ ^ 2) x ∂nativeMeasure M hM := by
    apply integral_congr_ae
    filter_upwards [(pullback_memLp M hM n f hf C hbound).coeFn_toLp] with x hx
    change sampleVector M hM n f hf C hbound x = pullback M hM n f x at hx
    rw [hx]
    classical
    by_cases hxn : x ∈ targetStage n <;> simp (config := {congrConsts := false}) [pullback, hxn]
  rw [he, measurable_pullback_integral M hM n (fun x => ‖f x‖ ^ 2) (hf.norm.pow_const 2),
    measurable_quadrature M hM n (fun x => ‖f x‖ ^ 2) (hf.norm.pow_const 2)]

/-- ACTUAL finite raw regional mass readout. It evaluates membership only at
actual sites of the SAME accepted finite sampler, with actual cell weights. -/
def sampledRegionMass (M : ℝ) (hM : 0 < M) (n : ℕ) (S : Set FullTarget) : ℝ := by
  classical
  exact ∑ i : Sample M hM n, (weight M hM n i).toReal *
    (if site M hM n i ∈ S then 1 else 0)

theorem indicator_norm_sq (S : Set FullTarget) (x : FullTarget) :
    ‖S.indicator (fun _ => (1 : ℂ)) x‖ ^ 2 = S.indicator (fun _ => (1 : ℝ)) x := by
  classical
  by_cases hx : x ∈ S <;> simp (config := {congrConsts := false}) [hx]

/-- Null-boundary region finite readouts converge to the true region mass.
Continuum CDF volumes and finite quantizer volumes are thus kept DISTINCT. -/
theorem sampledRegionMass_tendsto (M : ℝ) (hM : 0 < M) (S : Set FullTarget)
    (hS : IsCompact S) (hfront : nativeMeasure M hM (frontier S) = 0) :
    Tendsto (fun n => sampledRegionMass M hM n S) atTop (𝓝 ((nativeMeasure M hM).real S)) := by
  let f : FullTarget → ℂ := S.indicator (fun _ => (1 : ℂ))
  have hf : Measurable f := measurable_const.indicator hS.measurableSet
  have hzero : ∀ x, x ∉ S → f x = 0 := fun x hx => indicator_of_notMem hx _
  have hb : ∀ x, ‖f x‖ ≤ 1 := by
    intro x
    classical
    by_cases hx : x ∈ S <;> simp (config := {congrConsts := false}) [f, hx]
  have ht := sampleVector_tendsto M hM f hf hS hzero 1 (by norm_num) hb
    (indicator_ae_continuous M hM S hfront)
  have hnorm := ht.norm.pow 2
  have hs (n : ℕ) : ‖sampleVector M hM n f hf 1 hb‖ ^ 2 = sampledRegionMass M hM n S := by
    rw [sampleVector_norm_sq]
    apply Finset.sum_congr rfl
    intro i hi
    simp (config := {congrConsts := false}) only [f, indicator_norm_sq, sampledRegionMass]
    classical
    by_cases hx : site M hM n i ∈ S <;> simp (config := {congrConsts := false}) [hx]
  have htarget : ‖targetVector M hM f hf hS hzero 1 (by norm_num) hb‖ ^ 2 =
      (nativeMeasure M hM).real S := by
    rw [C2NativeLocalizedQuantum.norm_sq_integral]
    calc
      _ = ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂nativeMeasure M hM := by
        apply integral_congr_ae
        filter_upwards [(compact_memLp M hM f hf hS hzero 1 (by norm_num) hb).coeFn_toLp] with x hx
        change targetVector M hM f hf hS hzero 1 (by norm_num) hb x = f x at hx
        rw [hx]
        exact indicator_norm_sq S x
      _ = _ := by rw [integral_indicator hS.measurableSet, integral_const]; simp (config := {congrConsts := false})
  simpa (config := {congrConsts := false}) only [hs, htarget] using hnorm

end SixBirdsQGGR.Continuum.C2NativeAEBoundedQuantum
end
