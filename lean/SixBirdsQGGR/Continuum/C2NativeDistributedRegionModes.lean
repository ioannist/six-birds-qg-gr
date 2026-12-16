import Mathlib
import SixBirdsQGGR.Continuum.C2NativeAEBoundedQuantum
import SixBirdsQGGR.Continuum.C2D3MovingNativeRegions

/-!
SOURCE ONLY. Distributed spatial region modes on the SAME weighted global native
sampler. No normalized singleton-cell concentration is used. These spatial modes
are not silently equated to either original D3 physical material register or to
its internal qubit computational labels. The two-particle/site/protocol map is
an explicit remaining bridge, documented in HANDOFF.md.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open scoped Classical
open Set Function MeasureTheory Filter
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate

namespace SixBirdsQGGR.Continuum.C2NativeDistributedRegionModes
open C2GlobalSphere C2GlobalSphereVolume C2KruskalExhaustion C2GlobalNativeSampling

private theorem indicator_bound (S : Set FullTarget) :
    ∀ x, ‖S.indicator (fun _ => (1 : ℂ)) x‖ ≤ 1 := by
  intro x
  classical
  by_cases hx : x ∈ S <;> simp (config := {congrConsts := false}) [hx]

def rawMode (M : ℝ) (hM : 0 < M) (S : Set FullTarget) (hS : IsCompact S) :
    Lp ℂ 2 (nativeMeasure M hM) :=
  indicatorConstLp 2 hS.measurableSet hS.measure_lt_top.ne (1 : ℂ)

def finiteRawMode (M : ℝ) (hM : 0 < M) (n : ℕ) (S : Set FullTarget) (hS : IsCompact S) :
    Lp ℂ 2 (nativeMeasure M hM) :=
  C2NativeAEBoundedQuantum.sampleVector M hM n (S.indicator (fun _ => (1 : ℂ)))
    (measurable_const.indicator hS.measurableSet) 1 (indicator_bound S)

theorem rawMode_norm_sq (M : ℝ) (hM : 0 < M) (S : Set FullTarget) (hS : IsCompact S) :
    ‖rawMode M hM S hS‖ ^ 2 = (nativeMeasure M hM).real S := by
  rw [C2NativeLocalizedQuantum.norm_sq_integral]
  calc
    _ = ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂nativeMeasure M hM := by
      apply integral_congr_ae
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hS.measurableSet)
        (hμs := hS.measure_lt_top.ne) (c := (1 : ℂ))] with x hx
      change rawMode M hM S hS x = S.indicator (fun _ => (1 : ℂ)) x at hx
      rw [hx]
      exact C2NativeAEBoundedQuantum.indicator_norm_sq S x
    _ = _ := by rw [integral_indicator hS.measurableSet, integral_const]; simp (config := {congrConsts := false})

theorem finiteRawMode_norm_sq (M : ℝ) (hM : 0 < M) (n : ℕ)
    (S : Set FullTarget) (hS : IsCompact S) :
    ‖finiteRawMode M hM n S hS‖ ^ 2 = C2NativeAEBoundedQuantum.sampledRegionMass M hM n S := by
  rw [finiteRawMode, C2NativeAEBoundedQuantum.sampleVector_norm_sq]
  apply Finset.sum_congr rfl
  intro i hi
  rw [C2NativeAEBoundedQuantum.indicator_norm_sq]
  classical
  by_cases hx : site M hM n i ∈ S <;> simp (config := {congrConsts := false}) [C2NativeAEBoundedQuantum.sampledRegionMass, hx]

theorem finiteRawMode_tendsto (M : ℝ) (hM : 0 < M) (S : Set FullTarget)
    (hS : IsCompact S) (hfront : nativeMeasure M hM (frontier S) = 0) :
    Tendsto (fun n => finiteRawMode M hM n S hS) atTop (𝓝 (rawMode M hM S hS)) := by
  exact C2NativeAEBoundedQuantum.sampleVector_tendsto M hM (S.indicator (fun _ => (1 : ℂ)))
    (measurable_const.indicator hS.measurableSet) hS
    (fun x hx => indicator_of_notMem hx _) 1 (by norm_num) (indicator_bound S)
    (C2NativeAEBoundedQuantum.indicator_ae_continuous M hM S hfront)

def mode (M : ℝ) (hM : 0 < M) (S : Set FullTarget) (hS : IsCompact S) :=
  C2NativeLocalizedQuantum.normalize (rawMode M hM S hS)

def finiteMode (M : ℝ) (hM : 0 < M) (n : ℕ) (S : Set FullTarget) (hS : IsCompact S) :=
  C2NativeLocalizedQuantum.normalize (finiteRawMode M hM n S hS)

theorem rawMode_ne_zero (M : ℝ) (hM : 0 < M) (S : Set FullTarget)
    (hS : IsCompact S) (hpos : 0 < (nativeMeasure M hM).real S) : rawMode M hM S hS ≠ 0 := by
  intro hz
  have he := rawMode_norm_sq M hM S hS
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at he
  linarith

theorem finiteMode_tendsto (M : ℝ) (hM : 0 < M) (S : Set FullTarget)
    (hS : IsCompact S) (hfront : nativeMeasure M hM (frontier S) = 0)
    (hpos : 0 < (nativeMeasure M hM).real S) :
    Tendsto (fun n => finiteMode M hM n S hS) atTop (𝓝 (mode M hM S hS)) := by
  have h := finiteRawMode_tendsto M hM S hS hfront
  have hn : (‖rawMode M hM S hS‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr (rawMode_ne_zero M hM S hS hpos)
  exact (((Complex.continuous_ofReal.tendsto _).comp h.norm).inv₀ hn).smul h

/-- Exact finite region event coefficients, distributed over actual native
weights. Unit norm is earned only after its actual finite energy is positive. -/
def finiteCoefficient (M : ℝ) (hM : 0 < M) (n : ℕ) (S : Set FullTarget)
    (i : Sample M hM n) : ℂ := by
  classical
  exact (Real.sqrt (weight M hM n i).toReal : ℂ) * (if site M hM n i ∈ S then 1 else 0)

theorem finiteCoefficient_norm_sq_sum (M : ℝ) (hM : 0 < M) (n : ℕ) (S : Set FullTarget) :
    (∑ i : Sample M hM n, ‖finiteCoefficient M hM n S i‖ ^ 2) =
      C2NativeAEBoundedQuantum.sampledRegionMass M hM n S := by
  apply Finset.sum_congr rfl
  intro i hi
  classical
  by_cases hx : site M hM n i ∈ S <;>
    simp (config := {congrConsts := false}) [finiteCoefficient, C2NativeAEBoundedQuantum.sampledRegionMass, hx,
      Real.sq_sqrt ENNReal.toReal_nonneg]

/-- Applies the earned null-boundary extension to EVERY moving D3 region on the
full original chart, without a C_c assumption or change of the finite sampler. -/
theorem actual_region_mass_tendsto (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (i : Fin 2) :
    Tendsto (fun n => C2NativeAEBoundedQuantum.sampledRegionMass M hM n
      (C2D3MovingNativeRegions.eventRegion M hM z hz i)) atTop
      (𝓝 (D3CountingMatter.atomMass z i)) := by
  have h := C2NativeAEBoundedQuantum.sampledRegionMass_tendsto M hM _
    (C2D3MovingNativeRegions.eventRegion_compact M hM z hz i)
    (C2D3MovingNativeRegions.eventRegion_frontier_zero M hM z hz i)
  simpa (config := {congrConsts := false}) only [measureReal_def, C2D3MovingNativeRegions.eventRegion_mass,
    ENNReal.toReal_ofReal (D3CountingMatter.atomMass_positive hz i).le] using h

theorem actual_region_mode_tendsto (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (i : Fin 2) :
    Tendsto (fun n => finiteMode M hM n (C2D3MovingNativeRegions.eventRegion M hM z hz i)
      (C2D3MovingNativeRegions.eventRegion_compact M hM z hz i)) atTop
      (𝓝 (mode M hM (C2D3MovingNativeRegions.eventRegion M hM z hz i)
        (C2D3MovingNativeRegions.eventRegion_compact M hM z hz i))) := by
  apply finiteMode_tendsto
  · exact C2D3MovingNativeRegions.eventRegion_frontier_zero M hM z hz i
  · simp (config := {congrConsts := false}) only [measureReal_def, C2D3MovingNativeRegions.eventRegion_mass,
      ENNReal.toReal_ofReal (D3CountingMatter.atomMass_positive hz i).le]
    exact D3CountingMatter.atomMass_positive hz i


/-- Finite cell synthesis is measurable-function algebra, independent of C_c. -/
theorem cell_synthesis_ae (M : ℝ) (hM : 0 < M) (n : ℕ) (a : Sample M hM n → ℂ) :
    (∑ i, a i • C2NativeLocalizedQuantum.cellVector M hM n i : Lp ℂ 2 (nativeMeasure M hM)) =ᵐ[nativeMeasure M hM]
      (fun x => ∑ i, a i • (C2NativeLocalizedQuantum.nativeCell M hM n i).indicator (fun _ => (1 : ℂ)) x) := by
  classical
  have h (s : Finset (Sample M hM n)) :
      (∑ i ∈ s, a i • C2NativeLocalizedQuantum.cellVector M hM n i : Lp ℂ 2 (nativeMeasure M hM)) =ᵐ[nativeMeasure M hM]
        (fun x => ∑ i ∈ s, a i • (C2NativeLocalizedQuantum.nativeCell M hM n i).indicator (fun _ => (1 : ℂ)) x) := by
    induction s using Finset.induction_on with
    | empty => simpa (config := {congrConsts := false}) using (Lp.coeFn_zero ℂ 2 (nativeMeasure M hM))
    | @insert i s hi ih =>
      simp (config := {congrConsts := false}) only [Finset.sum_insert hi]
      exact (Lp.coeFn_add _ _).trans
        (((Lp.coeFn_smul _ _).trans ((C2NativeLocalizedQuantum.cellVector_ae M hM n i).const_smul _)).add ih)
  exact h Finset.univ

theorem finiteRawMode_partition (M : ℝ) (hM : 0 < M) (n : ℕ)
    (S : Set FullTarget) (hS : IsCompact S) :
    finiteRawMode M hM n S hS = ∑ i : Sample M hM n,
      S.indicator (fun _ => (1 : ℂ)) (site M hM n i) • C2NativeLocalizedQuantum.cellVector M hM n i := by
  classical
  apply Lp.ext
  apply ((C2NativeAEBoundedQuantum.pullback_memLp M hM n _
    (measurable_const.indicator hS.measurableSet) 1 (indicator_bound S)).coeFn_toLp).trans
  apply ((cell_synthesis_ae M hM n (fun i => S.indicator (fun _ => (1 : ℂ)) (site M hM n i))).trans ?_).symm
  apply ae_of_all
  intro x
  dsimp only
  by_cases hx : x ∈ targetStage n
  · let i : Sample M hM n := label M hM n ⟨x,hx⟩
    have hxi : x ∈ C2NativeLocalizedQuantum.nativeCell M hM n i := ⟨⟨x,hx⟩,rfl,rfl⟩
    have hsite : site M hM n i = C2ContinuousTestReturn.extendedQuantizer M hM n x := by
      rw [C2ContinuousTestReturn.extendedQuantizer_of_mem M hM n x hx]
      rfl
    rw [Finset.sum_eq_single i]
    · simp (config := {congrConsts := false}) [C2NativeAEBoundedQuantum.pullback, hx, hxi, hsite]
    · intro j hj hji
      have hxj : x ∉ C2NativeLocalizedQuantum.nativeCell M hM n j := fun h =>
        Set.disjoint_left.mp (C2NativeLocalizedQuantum.nativeCell_disjoint M hM n hji) h hxi
      simp (config := {congrConsts := false}) [hxj]
    · simp (config := {congrConsts := false})
  · have hall (i : Sample M hM n) : x ∉ C2NativeLocalizedQuantum.nativeCell M hM n i := by
      rintro ⟨y,hy,rfl⟩
      exact hx y.property
    simp (config := {congrConsts := false}) [C2NativeAEBoundedQuantum.pullback, hx, hall]

def regionKet (M : ℝ) (hM : 0 < M) (n : ℕ) (S : Set FullTarget) :
    EuclideanSpace ℂ (Sample M hM n) := WithLp.toLp 2 (finiteCoefficient M hM n S)

/-- Exact finite same-vector square: distributed sqrt(actual weight) region
coefficients under the accepted finite-label isometry ARE the actual L2
piecewise-constant region pullback. -/
theorem finite_region_isometry_return (M : ℝ) (hM : 0 < M) (n : ℕ)
    (S : Set FullTarget) (hS : IsCompact S) :
    C2NativeLocalizedQuantum.stageIsometry M hM n (regionKet M hM n S) =
      C2NativeLocalizedQuantum.bulkEmbedding M hM (finiteRawMode M hM n S hS) := by
  classical
  change (∑ i : Sample M hM n, finiteCoefficient M hM n S i • C2NativeLocalizedQuantum.basis M hM n i) = _
  have hc (i : Sample M hM n) : finiteCoefficient M hM n S i =
      S.indicator (fun _ => (1 : ℂ)) (site M hM n i) * (Real.sqrt (weight M hM n i).toReal : ℂ) := by
    by_cases hx : site M hM n i ∈ S <;> simp (config := {congrConsts := false}) [finiteCoefficient, hx]
  simp_rw (config := {congrConsts := false}) [hc, mul_smul, C2NativeLocalizedQuantum.basis_weight_coefficient,
    ← (C2NativeLocalizedQuantum.bulkEmbedding M hM).map_smul]
  rw [← map_sum, finiteRawMode_partition]

/-- Strong common-H return of normalized DISTRIBUTED finite region kets.
This is spatial mode convergence, not a claim of full D3 material placement. -/
theorem normalized_region_commonH_tendsto (M : ℝ) (hM : 0 < M)
    (S : Set FullTarget) (hS : IsCompact S)
    (hfront : nativeMeasure M hM (frontier S) = 0) (hpos : 0 < (nativeMeasure M hM).real S) :
    Tendsto (fun n => C2NativeLocalizedQuantum.stageIsometry M hM n
      (C2NativeLocalizedQuantum.normalize (regionKet M hM n S))) atTop
      (𝓝 (C2NativeLocalizedQuantum.bulkEmbedding M hM (mode M hM S hS))) := by
  have he (n : ℕ) : C2NativeLocalizedQuantum.stageIsometry M hM n
      (C2NativeLocalizedQuantum.normalize (regionKet M hM n S)) =
      C2NativeLocalizedQuantum.bulkEmbedding M hM (finiteMode M hM n S hS) := by
    have hn : ‖regionKet M hM n S‖ = ‖finiteRawMode M hM n S hS‖ := by
      have h := congrArg norm (finite_region_isometry_return M hM n S hS)
      simpa (config := {congrConsts := false}) only [LinearIsometry.norm_map] using h
    rw [C2NativeLocalizedQuantum.normalize, (C2NativeLocalizedQuantum.stageIsometry M hM n).map_smul,
      finite_region_isometry_return, hn, ← (C2NativeLocalizedQuantum.bulkEmbedding M hM).map_smul]
    rfl
  simp_rw (config := {congrConsts := false}) [he]
  exact (C2NativeLocalizedQuantum.bulkEmbedding M hM).continuous.tendsto _ |>.comp
    (finiteMode_tendsto M hM S hS hfront hpos)


/-- Exact finite coefficient mass, not continuum CDF volume. -/
theorem regionKet_norm_sq (M : ℝ) (hM : 0 < M) (n : ℕ) (S : Set FullTarget) :
    ‖regionKet M hM n S‖ ^ 2 = C2NativeAEBoundedQuantum.sampledRegionMass M hM n S := by
  change ‖WithLp.toLp 2 (finiteCoefficient M hM n S)‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  exact finiteCoefficient_norm_sq_sum M hM n S

theorem normalized_region_isometry_return (M : ℝ) (hM : 0 < M) (n : ℕ)
    (S : Set FullTarget) (hS : IsCompact S) :
    C2NativeLocalizedQuantum.stageIsometry M hM n
      (C2NativeLocalizedQuantum.normalize (regionKet M hM n S)) =
      C2NativeLocalizedQuantum.bulkEmbedding M hM (finiteMode M hM n S hS) := by
  have hn : ‖regionKet M hM n S‖ = ‖finiteRawMode M hM n S hS‖ := by
    have h := congrArg norm (finite_region_isometry_return M hM n S hS)
    simpa (config := {congrConsts := false}) only [LinearIsometry.norm_map] using h
  rw [C2NativeLocalizedQuantum.normalize, (C2NativeLocalizedQuantum.stageIsometry M hM n).map_smul,
    finite_region_isometry_return, hn, ← (C2NativeLocalizedQuantum.bulkEmbedding M hM).map_smul]
  rfl

theorem regionKet_inner_zero (M : ℝ) (hM : 0 < M) (n : ℕ)
    {S T : Set FullTarget} (hdis : Disjoint S T) :
    inner ℂ (regionKet M hM n S) (regionKet M hM n T) = 0 := by
  classical
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases hx : site M hM n i ∈ S
  · have hy : site M hM n i ∉ T := fun h => Set.disjoint_left.mp hdis hx h
    simp (config := {congrConsts := false}) [regionKet, finiteCoefficient, hy]
  · simp (config := {congrConsts := false}) [regionKet, finiteCoefficient, hx]

theorem normalized_regionKet_inner_zero (M : ℝ) (hM : 0 < M) (n : ℕ)
    {S T : Set FullTarget} (hdis : Disjoint S T) :
    inner ℂ (C2NativeLocalizedQuantum.normalize (regionKet M hM n S))
      (C2NativeLocalizedQuantum.normalize (regionKet M hM n T)) = 0 := by
  simp (config := {congrConsts := false}) only [C2NativeLocalizedQuantum.normalize, inner_smul_left, inner_smul_right,
    regionKet_inner_zero M hM n hdis, mul_zero]

theorem rawMode_inner_zero (M : ℝ) (hM : 0 < M) {S T : Set FullTarget}
    (hS : IsCompact S) (hT : IsCompact T) (hdis : Disjoint S T) :
    inner ℂ (rawMode M hM S hS) (rawMode M hM T hT) = 0 := by
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ _ : FullTarget, (0 : ℂ) ∂nativeMeasure M hM := by
      apply integral_congr_ae
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hS.measurableSet)
          (hμs := hS.measure_lt_top.ne) (c := (1 : ℂ)),
        indicatorConstLp_coeFn (p := 2) (hs := hT.measurableSet)
          (hμs := hT.measure_lt_top.ne) (c := (1 : ℂ))] with x hs ht
      change rawMode M hM S hS x = S.indicator (fun _ => (1 : ℂ)) x at hs
      change rawMode M hM T hT x = T.indicator (fun _ => (1 : ℂ)) x at ht
      rw [hs, ht]
      classical
      by_cases hx : x ∈ S
      · have hy : x ∉ T := fun h => Set.disjoint_left.mp hdis hx h
        simp (config := {congrConsts := false}) [hy]
      · simp (config := {congrConsts := false}) [hx]
    _ = 0 := by simp (config := {congrConsts := false})

theorem mode_inner_zero (M : ℝ) (hM : 0 < M) {S T : Set FullTarget}
    (hS : IsCompact S) (hT : IsCompact T) (hdis : Disjoint S T) :
    inner ℂ (mode M hM S hS) (mode M hM T hT) = 0 := by
  simp (config := {congrConsts := false}) only [mode, C2NativeLocalizedQuantum.normalize, inner_smul_left, inner_smul_right,
    rawMode_inner_zero M hM hS hT hdis, mul_zero]

theorem mode_unit (M : ℝ) (hM : 0 < M) (S : Set FullTarget)
    (hS : IsCompact S) (hpos : 0 < (nativeMeasure M hM).real S) : ‖mode M hM S hS‖ = 1 :=
  C2NativeLocalizedQuantum.normalize_norm _ (rawMode_ne_zero M hM S hS hpos)

theorem finite_region_eventually_positive (M : ℝ) (hM : 0 < M) (S : Set FullTarget)
    (hS : IsCompact S) (hfront : nativeMeasure M hM (frontier S) = 0)
    (hpos : 0 < (nativeMeasure M hM).real S) :
    ∀ᶠ n in atTop, 0 < C2NativeAEBoundedQuantum.sampledRegionMass M hM n S :=
  (C2NativeAEBoundedQuantum.sampledRegionMass_tendsto M hM S hS hfront).eventually (Ioi_mem_nhds hpos)

theorem normalized_regionKet_eventually_unit (M : ℝ) (hM : 0 < M) (S : Set FullTarget)
    (hS : IsCompact S) (hfront : nativeMeasure M hM (frontier S) = 0)
    (hpos : 0 < (nativeMeasure M hM).real S) :
    ∀ᶠ n in atTop, ‖C2NativeLocalizedQuantum.normalize (regionKet M hM n S)‖ = 1 := by
  filter_upwards [finite_region_eventually_positive M hM S hS hfront hpos] with n hn
  apply C2NativeLocalizedQuantum.normalize_norm
  intro hz
  have he := regionKet_norm_sq M hM n S
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at he
  linarith

theorem normalized_regionKet_zero_outside (M : ℝ) (hM : 0 < M) (n : ℕ)
    (S : Set FullTarget) (i : Sample M hM n) (hi : site M hM n i ∉ S) :
    C2NativeLocalizedQuantum.normalize (regionKet M hM n S) i = 0 := by
  change ((‖regionKet M hM n S‖ : ℂ)⁻¹) * finiteCoefficient M hM n S i = 0
  simp (config := {congrConsts := false}) [finiteCoefficient, hi]

/-- Concrete finite coarse occupation/Born weight. Its denominator is actual
finite regional mass, not the continuum oracle mass p or 2q. -/
theorem normalized_regionKet_coordinate_norm_sq (M : ℝ) (hM : 0 < M) (n : ℕ)
    (S : Set FullTarget) (i : Sample M hM n) :
    ‖C2NativeLocalizedQuantum.normalize (regionKet M hM n S) i‖ ^ 2 =
      (weight M hM n i).toReal * (if site M hM n i ∈ S then 1 else 0) /
        C2NativeAEBoundedQuantum.sampledRegionMass M hM n S := by
  classical
  change ‖((‖regionKet M hM n S‖ : ℂ)⁻¹) * finiteCoefficient M hM n S i‖ ^ 2 = _
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    mul_pow, inv_pow, regionKet_norm_sq]
  by_cases hx : site M hM n i ∈ S <;>
    simp (config := {congrConsts := false}) [finiteCoefficient, hx, Real.sq_sqrt ENNReal.toReal_nonneg, div_eq_mul_inv, mul_comm]


theorem normalized_regionKet_unit_of_positive (M : ℝ) (hM : 0 < M) (n : ℕ)
    (S : Set FullTarget) (hn : 0 < C2NativeAEBoundedQuantum.sampledRegionMass M hM n S) :
    ‖C2NativeLocalizedQuantum.normalize (regionKet M hM n S)‖ = 1 := by
  apply C2NativeLocalizedQuantum.normalize_norm
  intro hz
  have he := regionKet_norm_sq M hM n S
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at he
  linarith


/-- Finite both-parent parameter readout uses ONLY actual weighted native
site membership, not exact continuum CDF masses as a finite oracle. -/
def finiteRecoveredParameter (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) : D3CountingMatter.Parameter :=
  (C2NativeAEBoundedQuantum.sampledRegionMass M hM n (C2D3MovingNativeRegions.eventRegion M hM z hz 0),
   C2NativeAEBoundedQuantum.sampledRegionMass M hM n (C2D3MovingNativeRegions.eventRegion M hM z hz 1) / 2)

theorem finiteRecoveredParameter_tendsto (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) :
    Tendsto (finiteRecoveredParameter M hM z hz) atTop (𝓝 z) := by
  have h0 := actual_region_mass_tendsto M hM z hz 0
  have h1 := (actual_region_mass_tendsto M hM z hz 1).div_const 2
  have hp : Tendsto (fun n => (finiteRecoveredParameter M hM z hz n).1) atTop (𝓝 z.1) := by
    simpa (config := {congrConsts := false}) only [finiteRecoveredParameter, D3CountingMatter.atomMass, Matrix.cons_val_zero] using h0
  have hq : Tendsto (fun n => (finiteRecoveredParameter M hM z hz n).2) atTop (𝓝 z.2) := by
    have he : D3CountingMatter.atomMass z 1 / 2 = z.2 := by simp (config := {congrConsts := false}) [D3CountingMatter.atomMass]
    rw [he] at h1
    exact h1
  exact hp.prodMk_nhds hq

theorem finiteRecoveredParameter_eventually_chart (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) :
    ∀ᶠ n in atTop, D3CountingMatter.chart (finiteRecoveredParameter M hM z hz n) := by
  have hopen : IsOpen {u : D3CountingMatter.Parameter | D3CountingMatter.chart u} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)))
  exact (finiteRecoveredParameter_tendsto M hM z hz).eventually (hopen.mem_nhds hz)

/-- Exact finite raw masses on BOTH original event labels; convergence of the
parameter does not replace this finite-source equation. -/
theorem finiteRecoveredParameter_atomMass (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ) (i : Fin 2) :
    D3CountingMatter.atomMass (finiteRecoveredParameter M hM z hz n) i =
      C2NativeAEBoundedQuantum.sampledRegionMass M hM n (C2D3MovingNativeRegions.eventRegion M hM z hz i) := by
  fin_cases i
  · rfl
  · simp (config := {congrConsts := false}) [D3CountingMatter.atomMass, finiteRecoveredParameter]
    ring

end SixBirdsQGGR.Continuum.C2NativeDistributedRegionModes
end
