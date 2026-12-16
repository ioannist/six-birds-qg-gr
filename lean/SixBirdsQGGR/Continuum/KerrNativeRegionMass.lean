import SixBirdsQGGR.Continuum.KerrNativeMeasurementLimit
import SixBirdsQGGR.Continuum.KerrNativeNullFrontierBasis
import SixBirdsQGGR.Continuum.KerrPositiveNativeCapacity
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
P5722. ORIGINAL V2.C2.FAMILY / V2.C2.JOINT / V2.C2.CONSUMPTION.
Source construction only; root owns compiler and axiom qualification.
Selected ORIGINAL cell masses on fixed precompact continuity regions converge
on the SAME native carrier, sites, raw fibers and weights as the accepted
quantum protocols. No positive-label trimming or weight normalization occurs.
This enables the native two-window channel-capacity construction; it does not
assert the capacity limit, joint C2 closure or any new original milestone.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Metric MeasureTheory Filter
open scoped Classical Topology BigOperators ENNReal NNReal

namespace SixBirdsQGGR.Continuum.C2KerrNativeRegionMass
open C2KerrCornerAttachment C2KerrNativeGlobalMeasure C2KerrNativeSampling
open C2KerrNativeCellQuantum C2KerrNativeMeasurementLimit
open C2KerrNativeNullFrontierBasis C2KerrPositiveNativeCapacity

variable (P : Parameters)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩
local instance targetMetric : MetricSpace (Attached P) := auxiliaryMetric P

/-- All ORIGINAL labels, including null-weight labels, remain in the sum. -/
def selectedMass (n : ℕ) (s : Set (Attached P)) : ℝ :=
  ∑ i : Sample P n, if site P n i ∈ s then (weight P n i).toReal else 0

/-- Exact native selected-cell union identity at EVERY original stage.
The selector needs no measurability assumption on s for this finite identity. -/
theorem selectedCells_mass (n : ℕ) (s : Set (Attached P)) :
    nativeVolume P (selectedCells P n s) =
      ∑ i : Sample P n, if site P n i ∈ s then weight P n i else 0 := by
  have hd : Pairwise (Disjoint on (fun i : Sample P n =>
      if site P n i ∈ s then nativeCell P n i else ∅)) := by
    intro i j hij
    change Disjoint (if site P n i ∈ s then nativeCell P n i else ∅)
      (if site P n j ∈ s then nativeCell P n j else ∅)
    by_cases hi : site P n i ∈ s <;> by_cases hj : site P n j ∈ s
    · simpa (config := {congrConsts := false}) only [if_pos hi, if_pos hj] using nativeCell_disjoint P n hij
    · simp (config := {congrConsts := false}) only [if_pos hi, if_neg hj, disjoint_empty]
    · simp (config := {congrConsts := false}) only [if_neg hi, if_pos hj, empty_disjoint]
    · simp (config := {congrConsts := false}) only [if_neg hi, if_neg hj, empty_disjoint]
  have hm (i : Sample P n) :
      MeasurableSet (if site P n i ∈ s then nativeCell P n i else ∅) := by
    split_ifs
    · exact nativeCell_measurable P n i
    · exact MeasurableSet.empty
  rw [selectedCells, measure_iUnion hd hm, tsum_fintype]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hs : site P n i ∈ s <;>
    simp (config := {congrConsts := false}) only [hs, ↓reduceIte, nativeCell_mass, measure_empty]

theorem selectedCells_lt_top (n : ℕ) (s : Set (Attached P)) :
    nativeVolume P (selectedCells P n s) < ∞ :=
  (measure_mono (selectedCells_subset_stage P n s)).trans_lt (stage_mass_lt_top P n)

/-- Real conversion is earned after finite native mass, at EVERY stage. -/
theorem selectedMass_actual (n : ℕ) (s : Set (Attached P)) :
    selectedMass P n s = (nativeVolume P (selectedCells P n s)).toReal := by
  rw [selectedCells_mass, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro i hi
    by_cases hs : site P n i ∈ s <;> simp (config := {congrConsts := false}) [hs]
  · intro i hi
    by_cases hs : site P n i ∈ s
    · simpa (config := {congrConsts := false}) only [if_pos hs] using (weight_lt_top P n i).ne
    · rw [if_neg hs]
      exact ENNReal.zero_ne_top

theorem selectedMass_nonneg (n : ℕ) (s : Set (Attached P)) :
    0 ≤ selectedMass P n s := by
  rw [selectedMass_actual]
  exact ENNReal.toReal_nonneg

/-- Precompactness supplies the actual finite target mass; it is not an input. -/
theorem precompact_mass_lt_top (s : Set (Attached P))
    (hc : IsCompact (closure s)) : nativeVolume P s < ∞ :=
  (measure_mono subset_closure).trans_lt (nativeVolume_compact_finite P hc)

/-- One fixed compact finite-volume stage eventually dominates ALL selected
cells. Compact/open separation is valid for the compatible auxiliary metric;
no properness or compactness of arbitrary auxiliary balls is asserted. -/
theorem selectedCells_eventually_subset_stage (s : Set (Attached P))
    (hc : IsCompact (closure s)) :
    ∃ N : ℕ, s ⊆ targetStage P N ∧
      ∀ᶠ n in atTop, selectedCells P n s ⊆ targetStage P N := by
  obtain ⟨k, hk⟩ := targetStage_cofinal P hc
  have hsub : closure s ⊆ interior (targetStage P (k+1)) :=
    hk.trans (stage_subset_interior_succ P k)
  obtain ⟨δ, hδ, hthick⟩ := hc.exists_thickening_subset_open isOpen_interior hsub
  refine ⟨k+1, subset_closure.trans (hsub.trans interior_subset), ?_⟩
  have hm : ∀ᶠ n in atTop, mesh P n / 2 < δ := by
    have ht := (mesh_tendsto_zero P).div_const (2 : ℝ)
    exact (show Tendsto (fun n => mesh P n / 2) atTop (𝓝 (0 : ℝ)) by
      simpa (config := {congrConsts := false}) only [zero_div] using ht).eventually (gt_mem_nhds hδ)
  filter_upwards [hm] with n hn
  intro x hx
  obtain ⟨i, his, hxi⟩ := (mem_selectedCells P n s x).mp hx
  apply interior_subset (hthick ?_)
  exact mem_thickening_iff.mpr
    ⟨site P n i, subset_closure his, (nativeCell_site_distance P n i hxi).trans hn⟩

/-- Actual native measure convergence, prior to any real conversion. The
fixed compact stage is only an eventual dominator, as the DCT permits. -/
theorem selectedCells_measure_tendsto (s : Set (Attached P))
    (hs : MeasurableSet s) (hc : IsCompact (closure s))
    (hb : nativeVolume P (frontier s) = 0) :
    Tendsto (fun n => nativeVolume P (selectedCells P n s)) atTop
      (𝓝 (nativeVolume P s)) := by
  obtain ⟨N, _, hN⟩ := selectedCells_eventually_subset_stage P s hc
  let F : ℕ → Attached P → ℝ≥0∞ := fun n =>
    (selectedCells P n s).indicator (fun _ => 1)
  let f : Attached P → ℝ≥0∞ := s.indicator (fun _ => 1)
  let bound : Attached P → ℝ≥0∞ := (targetStage P N).indicator (fun _ => 1)
  have hm : ∀ᶠ n in atTop, Measurable (F n) :=
    Eventually.of_forall (fun n => measurable_const.indicator (selectedCells_measurable P n s))
  have hbound : ∀ᶠ n in atTop, ∀ᵐ x ∂nativeVolume P, F n x ≤ bound x := by
    filter_upwards [hN] with n hn
    apply ae_of_all
    intro x
    by_cases hx : x ∈ selectedCells P n s
    · simp (config := {congrConsts := false}) [F, bound, hx, hn hx]
    · simp (config := {congrConsts := false}) [F, hx]
  have hfin : ∫⁻ x, bound x ∂nativeVolume P ≠ ∞ := by
    simpa (config := {congrConsts := false}) only [bound, lintegral_indicator_const (targetStage_measurable P N), one_mul]
      using (stage_mass_lt_top P N).ne
  have hlim : ∀ᵐ x ∂nativeVolume P,
      Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    filter_upwards [selectedCells_eventually_ae P s hb] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with n hn
    by_cases hxs : x ∈ s <;> simp (config := {congrConsts := false}) [F, f, hxs, hn]
  have h := tendsto_lintegral_filter_of_dominated_convergence bound hm hbound hfin hlim
  simpa (config := {congrConsts := false}) only [F, f, lintegral_indicator_const (selectedCells_measurable P _ s),
    lintegral_indicator_const hs, one_mul] using h

/-- Main return: EVERY fixed measurable precompact native continuity region,
EVERY physical P, along the SAME original all-label family. -/
theorem region_mass_tendsto (s : Set (Attached P))
    (hs : MeasurableSet s) (hc : IsCompact (closure s))
    (hb : nativeVolume P (frontier s) = 0) :
    Tendsto (fun n => selectedMass P n s) atTop (𝓝 ((nativeVolume P s).toReal)) := by
  simpa (config := {congrConsts := false}) only [selectedMass_actual] using
    (ENNReal.tendsto_toReal (precompact_mass_lt_top P s hc).ne).comp
      (selectedCells_measure_tendsto P s hs hc hb)

/-- Cofinal cutoffs preserve the SAME original weights without resampling. -/
theorem region_mass_tendsto_cofinal (s : Set (Attached P))
    (hs : MeasurableSet s) (hc : IsCompact (closure s))
    (hb : nativeVolume P (frontier s) = 0)
    (cutoff : ℕ → ℕ) (hcutoff : Tendsto cutoff atTop atTop) :
    Tendsto (fun n => selectedMass P (cutoff n) s) atTop
      (𝓝 ((nativeVolume P s).toReal)) :=
  (region_mass_tendsto P s hs hc hb).comp hcutoff

/-- An ACTUAL member of the accepted countable null-frontier basis refines
every native open neighborhood, with compact closure and positive finite mass.
The arbitrary auxiliary balls are not assumed compact. -/
theorem precompact_basis_refinement (U : Set (Attached P))
    (hU : IsOpen U) (x : Attached P) (hx : x ∈ U) :
    ∃ i : BallIndex, x ∈ basisBall P i ∧ basisBall P i ⊆ U ∧
      IsCompact (closure (basisBall P i)) ∧
      0 < nativeVolume P (basisBall P i) ∧ nativeVolume P (basisBall P i) < ∞ := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp (iUnion_targetStage P ▸ mem_univ x)
  obtain ⟨i, hxi, hi⟩ := basisBall_refines P x (U ∩ interior (targetStage P (k+1)))
    ⟨hx, stage_subset_interior_succ P k hk⟩ (hU.inter isOpen_interior)
  have hclosed : closure (basisBall P i) ⊆ targetStage P (k+1) :=
    closure_minimal (fun y hy => interior_subset (hi hy).2)
      (targetStage_compact P (k+1)).isClosed
  have hc : IsCompact (closure (basisBall P i)) :=
    (targetStage_compact P (k+1)).of_isClosed_subset isClosed_closure hclosed
  refine ⟨i, hxi, (fun y hy => (hi hy).1), hc, ?_, precompact_mass_lt_top P _ hc⟩
  exact nativeVolume_open_pos P _ (basisBall_open P i) ⟨x, hxi⟩

/-- Immediate combined consumer: positive precompact basis windows already
carry the required ORIGINAL selected-weight mass limit. -/
theorem exists_positive_basis_window (U : Set (Attached P))
    (hU : IsOpen U) (x : Attached P) (hx : x ∈ U) :
    ∃ i : BallIndex, x ∈ basisBall P i ∧ basisBall P i ⊆ U ∧
      IsCompact (closure (basisBall P i)) ∧
      0 < nativeVolume P (basisBall P i) ∧ nativeVolume P (basisBall P i) < ∞ ∧
      Tendsto (fun n => selectedMass P n (basisBall P i)) atTop
        (𝓝 ((nativeVolume P (basisBall P i)).toReal)) := by
  obtain ⟨i, hxi, hi, hc, hp, hf⟩ := precompact_basis_refinement P U hU x hx
  exact ⟨i, hxi, hi, hc, hp, hf, region_mass_tendsto P _
    (basisBall_region_hypotheses P i).1 hc (basisBall_region_hypotheses P i).2⟩

end SixBirdsQGGR.Continuum.C2KerrNativeRegionMass
end
