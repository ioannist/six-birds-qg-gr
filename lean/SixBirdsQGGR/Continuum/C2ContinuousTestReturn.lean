import SixBirdsQGGR.Continuum.C2GlobalNativeSampling
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Thickening

/-!
Original milestone V2.C2.FAMILY, bounded stationary native component.

The SAME accepted nativeSamples M hM n converges against EVERY compactly
supported continuous real test on FullTarget = native UV<1 times the full actual
sphere. There is no new sampling family, weight, measure, or normalized law.

The only new mathematical hinge is localization: a compact test support lies in
one accepted stage, hence inside the open core of the next stage. A sufficiently
small metric thickening of the support therefore lies in that fixed compact
stage. Quantization pulls nonzero test values back into that fixed finite-mass
stage for all sufficiently large n. Dominated convergence then applies on the
original, potentially infinite-mass native target.

SOURCE ONLY until the root-owned compiler and axiom gate accepts this file.
This is not a causal/quantum joint limit or completion of original C2.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Metric MeasureTheory Filter
open scoped Topology BigOperators ENNReal NNReal CompactlySupported BoundedContinuousFunction

namespace SixBirdsQGGR.Continuum.C2ContinuousTestReturn
open C2GlobalSphere C2GlobalSphereVolume C2KruskalExhaustion C2GlobalNativeSampling

/-- A measurable extension used only to compare integrands on a common carrier.
It agrees with the accepted quantizer on its stage, and is the identity outside.
It does not define a new sampler. -/
def extendedQuantizer (M : ℝ) (hM : 0 < M) (n : ℕ) (x : FullTarget) : FullTarget := by
  classical
  exact if hx : x ∈ targetStage n then quantizedPoint M hM n ⟨x, hx⟩ else x

theorem extendedQuantizer_measurable (M : ℝ) (hM : 0 < M) (n : ℕ) :
    Measurable (extendedQuantizer M hM n) := by
  classical
  exact (quantizedPoint_measurable M hM n).dite measurable_subtype_coe
    (targetStage_measurable n)

theorem extendedQuantizer_of_mem (M : ℝ) (hM : 0 < M) (n : ℕ)
    (x : FullTarget) (hx : x ∈ targetStage n) :
    extendedQuantizer M hM n x = quantizedPoint M hM n ⟨x, hx⟩ := by
  classical
  simp (config := {congrConsts := false}) only [extendedQuantizer, dif_pos hx]

/-- The common-carrier extension retains a uniform vanishing displacement. -/
theorem extendedQuantizer_dist_le (M : ℝ) (hM : 0 < M) (n : ℕ) (x : FullTarget) :
    dist (extendedQuantizer M hM n x) x ≤ mesh M hM n := by
  classical
  by_cases hx : x ∈ targetStage n
  · rw [extendedQuantizer_of_mem M hM n x hx, dist_comm]
    exact (quantizedPoint_close M hM n ⟨x, hx⟩).le.trans
      (half_le_self (mesh_pos M hM n).le)
  · simp (config := {congrConsts := false}) only [extendedQuantizer, dif_neg hx, dist_self]
    exact (mesh_pos M hM n).le

theorem extendedQuantizer_tendsto (M : ℝ) (hM : 0 < M) (x : FullTarget) :
    Tendsto (fun n => extendedQuantizer M hM n x) atTop (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => extendedQuantizer_dist_le M hM n x) (mesh_tendsto_zero M hM)

/-- Extension by zero of the accepted local quadrature integrand. -/
def stagePullback (M : ℝ) (hM : 0 < M) (n : ℕ) (f : C_c(FullTarget, ℝ)) :
    FullTarget → ℝ :=
  (targetStage n).indicator (fun x => f (extendedQuantizer M hM n x))

theorem stagePullback_measurable (M : ℝ) (hM : 0 < M) (n : ℕ)
    (f : C_c(FullTarget, ℝ)) : Measurable (stagePullback M hM n f) :=
  (f.continuous.measurable.comp (extendedQuantizer_measurable M hM n)).indicator
    (targetStage_measurable n)

/-- Exact return of the extended integrand to the unchanged native sampler. -/
theorem stagePullback_integral (M : ℝ) (hM : 0 < M) (n : ℕ)
    (f : C_c(FullTarget, ℝ)) :
    (∫ x, stagePullback M hM n f x ∂nativeMeasure M hM) =
      ∫ x, f x ∂nativeSamples M hM n := by
  classical
  rw [stagePullback, integral_indicator (targetStage_measurable n),
    ← integral_subtype_comap (targetStage_measurable n)]
  change (∫ x : Carrier n, f (extendedQuantizer M hM n x.val) ∂localMeasure M hM n) =
    ∫ x : FullTarget, f x ∂(localMeasure M hM n).map (quantizedPoint M hM n)
  rw [integral_map (f := fun x : FullTarget => f x)
    (quantizedPoint_measurable M hM n).aemeasurable
    f.continuous.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => congrArg f (extendedQuantizer_of_mem M hM n x.val x.property))

theorem stagePullback_tendsto (M : ℝ) (hM : 0 < M) (f : C_c(FullTarget, ℝ))
    (x : FullTarget) :
    Tendsto (fun n => stagePullback M hM n f x) atTop (𝓝 (f x)) := by
  apply Tendsto.congr' (f₁ := fun n => f (extendedQuantizer M hM n x))
  · filter_upwards [eventually_mem_targetStage x] with n hn
    exact (indicator_of_mem hn
      (fun y : FullTarget => f (extendedQuantizer M hM n y))).symm
  · exact (f.continuous.tendsto x).comp (extendedQuantizer_tendsto M hM x)

/-- A genuine fixed compact buffer derived from the accepted native exhaustion.
No properness of FullTarget or compactness of arbitrary metric neighborhoods
is assumed. -/
theorem compact_test_buffer (f : C_c(FullTarget, ℝ)) :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : FullTarget, f y ≠ 0 → dist x y < δ → x ∈ targetStage N := by
  obtain ⟨N, hN⟩ := targetStage_cofinal f.hasCompactSupport
  have hopen : IsOpen (Subtype.val ⁻¹' core (N + 1) : Set FullTarget) :=
    (core_open (N + 1)).preimage continuous_subtype_val
  have hsub : tsupport f ⊆ (Subtype.val ⁻¹' core (N + 1) : Set FullTarget) := by
    intro x hx
    exact stage_subset_core_succ N (hN hx)
  obtain ⟨δ, hδ, hbuffer⟩ :=
    f.hasCompactSupport.exists_thickening_subset_open hopen hsub
  refine ⟨N + 1, δ, hδ, ?_⟩
  intro x y hfy hxy
  exact core_subset_stage (N + 1)
    (hbuffer (Metric.mem_thickening_iff.mpr ⟨y, subset_tsupport f hfy, hxy⟩))

/-- Eventual domination on ONE fixed compact native stage; the total masses of
the growing stages are not bounded or normalized. -/
theorem stagePullback_eventually_dominated (M : ℝ) (hM : 0 < M)
    (f : C_c(FullTarget, ℝ)) :
    ∃ N : ℕ, ∀ᶠ n in atTop, ∀ x : FullTarget,
      ‖stagePullback M hM n f x‖ ≤
        (targetStage N).indicator (fun _ => ‖f.toBoundedContinuousFunction‖) x := by
  classical
  obtain ⟨N, δ, hδ, hbuffer⟩ := compact_test_buffer f
  refine ⟨N, ?_⟩
  filter_upwards [(mesh_tendsto_zero M hM).eventually (Iio_mem_nhds hδ)] with n hn
  intro x
  have hnonneg : 0 ≤
      (targetStage N).indicator (fun _ : FullTarget => ‖f.toBoundedContinuousFunction‖) x :=
    Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
  by_cases hx : x ∈ targetStage n
  · rw [stagePullback, indicator_of_mem hx]
    by_cases hzero : f (extendedQuantizer M hM n x) = 0
    · simpa (config := {congrConsts := false}) only [hzero, norm_zero] using hnonneg
    · have hxN : x ∈ targetStage N := hbuffer x (extendedQuantizer M hM n x) hzero
        (by rw [dist_comm]; exact (extendedQuantizer_dist_le M hM n x).trans_lt hn)
      rw [indicator_of_mem hxN]
      exact f.toBoundedContinuousFunction.norm_coe_le_norm _
  · simpa (config := {congrConsts := false}) only [stagePullback, indicator_of_notMem hx, norm_zero] using hnonneg

/-- All compactly supported continuous real tests return on the full native
Kruskal carrier, for every real M>0, using the SAME accepted nativeSamples.
The sampling family is independent of the test. -/
theorem nativeSamples_compact_continuous_tendsto (M : ℝ) (hM : 0 < M)
    (f : C_c(FullTarget, ℝ)) :
    Tendsto (fun n : ℕ => ∫ x, f x ∂nativeSamples M hM n) atTop
      (𝓝 (∫ x, f x ∂nativeMeasure M hM)) := by
  obtain ⟨N, hbound⟩ := stagePullback_eventually_dominated M hM f
  have hmass : nativeMeasure M hM (targetStage N) < ∞ :=
    (nativeMeasure_stage M hM N).trans_lt (stage_mass_lt_top M hM N)
  have hdom : Integrable
      ((targetStage N).indicator (fun _ : FullTarget => ‖f.toBoundedContinuousFunction‖))
      (nativeMeasure M hM) :=
    (integrable_indicator_iff (targetStage_measurable N)).mpr (integrableOn_const hmass.ne enorm_ne_top)
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := nativeMeasure M hM)
    (F := fun n x => stagePullback M hM n f x)
    (f := fun x => f x)
    ((targetStage N).indicator (fun _ : FullTarget => ‖f.toBoundedContinuousFunction‖))
    (Eventually.of_forall (fun n => (stagePullback_measurable M hM n f).aestronglyMeasurable))
    (hbound.mono (fun _ hn => ae_of_all _ hn)) hdom
    (ae_of_all _ (fun x => stagePullback_tendsto M hM f x))
  have heq : (fun n : ℕ => ∫ x, stagePullback M hM n f x ∂nativeMeasure M hM) =
      (fun n : ℕ => ∫ x, f x ∂nativeSamples M hM n) := by
    funext n
    exact stagePullback_integral M hM n f
  rw [heq] at hlim
  exact hlim

theorem weighted_events_compact_continuous_tendsto (M : ℝ) (hM : 0 < M)
    (f : C_c(FullTarget, ℝ)) :
    Tendsto (fun n : ℕ => ∑ i : Sample M hM n,
      (weight M hM n i).toReal * f (site M hM n i)) atTop
      (𝓝 (∫ x, f x ∂nativeMeasure M hM)) := by
  have heq : (fun n : ℕ => ∑ i : Sample M hM n,
      (weight M hM n i).toReal * f (site M hM n i)) =
      (fun n : ℕ => ∫ x, f x ∂nativeSamples M hM n) := by
    funext n
    exact (nativeSamples_quadrature M hM n f.toBoundedContinuousFunction).symm
  rw [heq]
  exact nativeSamples_compact_continuous_tendsto M hM f

/-- Unbundled form: every continuous compactly supported real function is
integrable for the actual native measure and has the weighted-events return. -/
theorem every_compactly_supported_continuous_test (M : ℝ) (hM : 0 < M)
    (f : FullTarget → ℝ) (hf : Continuous f) (hcs : HasCompactSupport f) :
    Integrable f (nativeMeasure M hM) ∧
      Tendsto (fun n : ℕ => ∑ i : Sample M hM n,
        (weight M hM n i).toReal * f (site M hM n i)) atTop
        (𝓝 (∫ x, f x ∂nativeMeasure M hM)) := by
  let F : C_c(FullTarget, ℝ) :=
    { toFun := f, continuous_toFun := hf, hasCompactSupport' := hcs }
  exact ⟨compact_test_integrable M hM F,
    weighted_events_compact_continuous_tendsto M hM F⟩

end SixBirdsQGGR.Continuum.C2ContinuousTestReturn
end
