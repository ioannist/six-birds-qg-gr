import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.NativeD3SpatialAction
import SixBirdsQGGR.Continuum.C2NativeDistributedRegionModes

/-!
P6521: actual original weighted WHOLE-CELL region return.
SOURCE ONLY: ROOT owns compilation, placement and qualification.
The finite sum keeps EVERY old Sample label, including zero weights and early
stages. The weight is integrated over the entire nativeCell, never evaluated
at its site. There is no finite-total-native-volume premise.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function MeasureTheory Filter
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate Classical

namespace SixBirdsQGGR.Continuum.NativeD3WeightedRegionReturn
open C2GlobalSphere C2GlobalSphereVolume C2GlobalNativeSampling
open C2NativeLocalizedQuantum C2NativeDistributedRegionModes

/-- Membership is at the OLD site; integration is over its ENTIRE old cell. -/
def finiteWeightedMass (M : ℝ) (hM : 0 < M) (n : ℕ)
    (S : Set FullTarget) (a : FullTarget → ℂ) : ℂ :=
  ∑ i : Sample M hM n, if site M hM n i ∈ S then
    ∫ x in nativeCell M hM n i, a x ∂nativeMeasure M hM else 0

def weightedMass (M : ℝ) (hM : 0 < M) (S : Set FullTarget)
    (a : FullTarget → ℂ) : ℂ := ∫ x in S, a x ∂nativeMeasure M hM

/-- Zero-weight labels remain in the sum and contribute zero whole-cell mass. -/
theorem cell_integral_zero_of_weight_zero (M : ℝ) (hM : 0 < M) (n : ℕ)
    (i : Sample M hM n) (hi : weight M hM n i = 0) (a : FullTarget → ℂ) :
    (∫ x in nativeCell M hM n i, a x ∂nativeMeasure M hM) = 0 := by
  have hz : nativeMeasure M hM (nativeCell M hM n i) = 0 := by
    rw [nativeCell_mass, hi]
  simp (config := {congrConsts := false}) [Measure.restrict_eq_zero.mpr hz]

section BoundedWeight
variable (M : ℝ) (hM : 0 < M) (a : FullTarget → ℂ) (ha : Measurable a)
  (C : ℝ) (hC : 0 ≤ C) (haC : ∀ x, ‖a x‖ ≤ C)

private abbrev T := C3NativeD3SpatialAction.bulkMultiplier M hM a ha C hC haC

/-- Direct bound on the EXISTING multiplier, independent of any region. -/
theorem multiplier_norm_le (u : Bulk M hM) : ‖T M hM a ha C hC haC u‖ ≤ C * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [C3NativeD3SpatialAction.bulkMultiplier_ae M hM a ha C hC haC u]
    with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (haC x) (norm_nonneg _)

/-- Independent bounded quadratic-form law; vectors need not be normalized. -/
theorem quadratic_difference_bound (u v : Bulk M hM) :
    ‖inner ℂ u (T M hM a ha C hC haC u) -
      inner ℂ v (T M hM a ha C hC haC v)‖ ≤
      C * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have he : inner ℂ u (T M hM a ha C hC haC u) -
      inner ℂ v (T M hM a ha C hC haC v) =
      inner ℂ (u-v) (T M hM a ha C hC haC u) +
        inner ℂ v (T M hM a ha C hC haC (u-v)) := by
    simp (config := {congrConsts := false}) only [inner_sub_left, inner_sub_right, map_sub]
    ring
  rw [he]
  calc
    _ ≤ ‖inner ℂ (u-v) (T M hM a ha C hC haC u)‖ +
        ‖inner ℂ v (T M hM a ha C hC haC (u-v))‖ := norm_add_le _ _
    _ ≤ ‖u-v‖ * ‖T M hM a ha C hC haC u‖ +
        ‖v‖ * ‖T M hM a ha C hC haC (u-v)‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖u-v‖ * (C * ‖u‖) + ‖v‖ * (C * ‖u-v‖) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (multiplier_norm_le M hM a ha C hC haC u)
          (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (multiplier_norm_le M hM a ha C hC haC (u-v))
          (norm_nonneg _))
    _ = _ := by ring

include ha C hC haC in
private theorem cell_integrable (n : ℕ) (i : Sample M hM n) :
    Integrable ((nativeCell M hM n i).indicator a) (nativeMeasure M hM) := by
  have hi := MeasureTheory.L2.integrable_inner (𝕜 := ℂ)
    (cellVector M hM n i) (T M hM a ha C hC haC (cellVector M hM n i))
  apply hi.congr
  filter_upwards [cellVector_ae M hM n i,
    C3NativeD3SpatialAction.bulkMultiplier_ae M hM a ha C hC haC
      (cellVector M hM n i)] with x hv ht
  rw [ht, hv]
  by_cases hx : x ∈ nativeCell M hM n i <;>
    simp (config := {congrConsts := false}) [hx]

/-- Exact original finite whole-cell identity, valid at EVERY stage. -/
theorem finite_quadratic_eq (n : ℕ) (S : Set FullTarget) (hS : IsCompact S) :
    inner ℂ (finiteRawMode M hM n S hS)
      (T M hM a ha C hC haC (finiteRawMode M hM n S hS)) =
      finiteWeightedMass M hM n S a := by
  have hs : (finiteRawMode M hM n S hS : FullTarget → ℂ) =ᵐ[nativeMeasure M hM]
      fun x => ∑ i : Sample M hM n,
        S.indicator (fun _ => (1 : ℂ)) (site M hM n i) •
          (nativeCell M hM n i).indicator (fun _ => (1 : ℂ)) x := by
    rw [finiteRawMode_partition]
    exact cell_synthesis_ae M hM n _
  have he : (fun x => inner ℂ (finiteRawMode M hM n S hS x)
      (T M hM a ha C hC haC (finiteRawMode M hM n S hS) x)) =ᵐ[nativeMeasure M hM]
      fun x => ∑ i : Sample M hM n, if site M hM n i ∈ S then
        (nativeCell M hM n i).indicator a x else 0 := by
    filter_upwards [hs, C3NativeD3SpatialAction.bulkMultiplier_ae M hM a ha C hC haC
      (finiteRawMode M hM n S hS)] with x hsx htx
    rw [htx, hsx]
    by_cases hx : x ∈ C2KruskalExhaustion.targetStage n
    · let i : Sample M hM n := label M hM n ⟨x,hx⟩
      have hxi : x ∈ nativeCell M hM n i := ⟨⟨x,hx⟩,rfl,rfl⟩
      have hothers (j : Sample M hM n) (hji : j ≠ i) : x ∉ nativeCell M hM n j :=
        fun hxj => Set.disjoint_left.mp (nativeCell_disjoint M hM n hji) hxj hxi
      have hsum : (∑ j : Sample M hM n,
          S.indicator (fun _ => (1 : ℂ)) (site M hM n j) •
            (nativeCell M hM n j).indicator (fun _ => (1 : ℂ)) x) =
          S.indicator (fun _ => (1 : ℂ)) (site M hM n i) := by
        rw [Finset.sum_eq_single i]
        · simp (config := {congrConsts := false}) [hxi]
        · intro j hj hji
          simp (config := {congrConsts := false}) [hothers j hji]
        · simp (config := {congrConsts := false})
      rw [hsum, Finset.sum_eq_single i]
      · by_cases hi : site M hM n i ∈ S <;>
          simp (config := {congrConsts := false}) [hi, hxi]
      · intro j hj hji
        simp (config := {congrConsts := false}) [hothers j hji]
      · simp (config := {congrConsts := false})
    · have hall (i : Sample M hM n) : x ∉ nativeCell M hM n i := by
        rintro ⟨y,hy,rfl⟩
        exact hx y.property
      simp (config := {congrConsts := false}) [hall]
  rw [MeasureTheory.L2.inner_def, integral_congr_ae he]
  have hi (i : Sample M hM n) : Integrable
      (fun x => if site M hM n i ∈ S then (nativeCell M hM n i).indicator a x else 0)
      (nativeMeasure M hM) := by
    by_cases hx : site M hM n i ∈ S
    · simpa (config := {congrConsts := false}) only [if_pos hx] using cell_integrable M hM a ha C hC haC n i
    · simpa (config := {congrConsts := false}) only [if_neg hx] using
        (integrable_zero FullTarget ℂ (nativeMeasure M hM))
  unfold finiteWeightedMass
  rw [integral_finset_sum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hx : site M hM n i ∈ S
  · simp (config := {congrConsts := false}) only [if_pos hx]
    exact integral_indicator (nativeCell_measurable M hM n i)
  · simp (config := {congrConsts := false}) [hx]

/-- Exact original continuum event integral on the SAME native measure. -/
theorem continuum_quadratic_eq (S : Set FullTarget) (hS : IsCompact S) :
    inner ℂ (rawMode M hM S hS) (T M hM a ha C hC haC (rawMode M hM S hS)) =
      weightedMass M hM S a := by
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ x, S.indicator a x ∂nativeMeasure M hM := by
      apply integral_congr_ae
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hS.measurableSet)
        (hμs := hS.measure_lt_top.ne) (c := (1 : ℂ)),
        C3NativeD3SpatialAction.bulkMultiplier_ae M hM a ha C hC haC
          (rawMode M hM S hS)] with x hv ht
      change rawMode M hM S hS x = S.indicator (fun _ => (1 : ℂ)) x at hv
      rw [ht, hv]
      by_cases hx : x ∈ S <;> simp (config := {congrConsts := false}) [hx]
    _ = _ := integral_indicator hS.measurableSet

include ha C hC haC in
theorem finite_weighted_error (n : ℕ) (S : Set FullTarget) (hS : IsCompact S) :
    ‖finiteWeightedMass M hM n S a - weightedMass M hM S a‖ ≤
      C * (‖finiteRawMode M hM n S hS‖ + ‖rawMode M hM S hS‖) *
        ‖finiteRawMode M hM n S hS - rawMode M hM S hS‖ := by
  rw [← finite_quadratic_eq M hM a ha C hC haC n S hS,
    ← continuum_quadratic_eq M hM a ha C hC haC S hS]
  exact quadratic_difference_bound M hM a ha C hC haC _ _

end BoundedWeight

/-- ONE zero-limit budget; independent of the weight and parameter space. -/
theorem regional_error_budget_tendsto (M : ℝ) (hM : 0 < M)
    (S : Set FullTarget) (hS : IsCompact S)
    (hfront : nativeMeasure M hM (frontier S) = 0) (C : ℝ) :
    Tendsto (fun n => C * (‖finiteRawMode M hM n S hS‖ + ‖rawMode M hM S hS‖) *
      ‖finiteRawMode M hM n S hS - rawMode M hM S hS‖) atTop (𝓝 0) := by
  have h := finiteRawMode_tendsto M hM S hS hfront
  have hv : Tendsto (fun _ : ℕ => rawMode M hM S hS) atTop
      (𝓝 (rawMode M hM S hS)) := tendsto_const_nhds
  have hc : Tendsto (fun _ : ℕ => C) atTop (𝓝 C) := tendsto_const_nhds
  have hn : Tendsto (fun _ : ℕ => ‖rawMode M hM S hS‖) atTop
      (𝓝 ‖rawMode M hM S hS‖) := tendsto_const_nhds
  simpa (config := {congrConsts := false}) only [sub_self, norm_zero, mul_zero] using
    ((hc.mul (h.norm.add hn)).mul (h.sub hv).norm)

/-- Explicit UNIFORM convergence over an arbitrary parameter type: the tail
stage is chosen BEFORE the parameter. No parameter compactness is required. -/
theorem finite_weighted_uniform_family {P : Type*} (M : ℝ) (hM : 0 < M)
    (S : Set FullTarget) (hS : IsCompact S)
    (hfront : nativeMeasure M hM (frontier S) = 0)
    (a : P → FullTarget → ℂ) (ha : ∀ p, Measurable (a p))
    (C : ℝ) (hC : 0 ≤ C) (haC : ∀ p x, ‖a p x‖ ≤ C) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p : P,
      ‖finiteWeightedMass M hM n S (a p) - weightedMass M hM S (a p)‖ < ε := by
  intro ε hε
  have he := (regional_error_budget_tendsto M hM S hS hfront C).eventually
    (Iio_mem_nhds hε)
  filter_upwards [he] with n hn
  intro p
  exact (finite_weighted_error M hM (a p) (ha p) C hC (haC p) n S hS).trans_lt hn

/-- The actual ORIGINAL eventRegion, for every chart point and both labels. -/
theorem actual_event_weighted_uniform_family {P : Type*} (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (i : Fin 2)
    (a : P → FullTarget → ℂ) (ha : ∀ p, Measurable (a p))
    (C : ℝ) (hC : 0 ≤ C) (haC : ∀ p x, ‖a p x‖ ≤ C) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p : P,
      ‖finiteWeightedMass M hM n (C2D3MovingNativeRegions.eventRegion M hM z hz i) (a p) -
        weightedMass M hM (C2D3MovingNativeRegions.eventRegion M hM z hz i) (a p)‖ < ε :=
  finite_weighted_uniform_family M hM _
    (C2D3MovingNativeRegions.eventRegion_compact M hM z hz i)
    (C2D3MovingNativeRegions.eventRegion_frontier_zero M hM z hz i) a ha C hC haC

/-- At a=1 the finite whole-cell coefficient is literally the old sampled mass. -/
theorem finite_weighted_one (M : ℝ) (hM : 0 < M) (n : ℕ) (S : Set FullTarget) :
    finiteWeightedMass M hM n S (fun _ => (1 : ℂ)) =
      (C2NativeAEBoundedQuantum.sampledRegionMass M hM n S : ℂ) := by
  unfold finiteWeightedMass C2NativeAEBoundedQuantum.sampledRegionMass
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hx : site M hM n i ∈ S <;>
    simp (config := {congrConsts := false}) [hx, integral_const, measureReal_def, nativeCell_mass]

theorem actual_event_weighted_one (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ) (i : Fin 2) :
    finiteWeightedMass M hM n (C2D3MovingNativeRegions.eventRegion M hM z hz i)
      (fun _ => (1 : ℂ)) =
      (D3CountingMatter.atomMass (finiteRecoveredParameter M hM z hz n) i : ℂ) := by
  rw [finite_weighted_one, finiteRecoveredParameter_atomMass]

end SixBirdsQGGR.Continuum.NativeD3WeightedRegionReturn
end
