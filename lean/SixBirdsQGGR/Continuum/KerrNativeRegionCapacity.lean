import SixBirdsQGGR.Continuum.KerrNativeRegionMass
import SixBirdsQGGR.Continuum.KerrNativePathCapacity
import SixBirdsQGGR.Continuum.KerrNativeTimelikeSampling
import SixBirdsQGGR.Continuum.KerrPositiveNativeCapacity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
P5724. ORIGINAL V2.C2.FAMILY / V2.C2.CONSUMPTION. SOURCE ONLY.
The new RegionMass parent and this consumer require root qualification.
Construct fixed precompact continuum endpoint windows in an actual temporal
patch. At EVERY original stage use ALL labels in each window as boundary DATA.
Every original full-path-channel cut crosses the complete forced rectangle,
whose exact weight is the product of the two ORIGINAL selected cell masses.
The rectangle mass converges; the FULL original minimum is bounded BELOW by it.
No convergence of that full minimum is asserted. Units remain volume squared.
No horizon/area/entropy/physical units/metric reconstruction/C2 closure follows.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Metric MeasureTheory Filter
open scoped Classical Topology BigOperators ENNReal

namespace SixBirdsQGGR.Continuum.C2KerrNativeRegionCapacity
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrNativeGlobalMeasure C2KerrNativeLocalOrders
open C2KerrNativeSampling C2KerrNativePathCapacity
open C2KerrAllChartLocalConnection
open C2KerrNativeNullFrontierBasis C2KerrNativeRegionMass

variable (P : Parameters)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩
local instance targetMetric : MetricSpace (Attached P) := auxiliaryMetric P

variable (a : Piece) (p : Sphere) (u0 : Coord)

/-- Primitive region/causal DATA only. There is no mass-limit or capacity field.
The endpoint regions are members of the accepted actual null-frontier basis. -/
structure WindowPair where
  sourceIndex : BallIndex
  sinkIndex : BallIndex
  source_subset : basisBall P sourceIndex ⊆ patch P a p u0
  sink_subset : basisBall P sinkIndex ⊆ patch P a p u0
  source_compact : IsCompact (closure (basisBall P sourceIndex))
  sink_compact : IsCompact (closure (basisBall P sinkIndex))
  ordered : ∀ x y : LocalCarrier P a p u0,
    x.val ∈ basisBall P sourceIndex → y.val ∈ basisBall P sinkIndex →
      ArcStep P a p u0 x y ∧ LocalReach P a p u0 x y ∧
        x ≠ y ∧ ¬ LocalReach P a p u0 y x

abbrev sourceRegion (W : WindowPair P a p u0) : Set (Attached P) :=
  basisBall P W.sourceIndex

abbrev sinkRegion (W : WindowPair P a p u0) : Set (Attached P) :=
  basisBall P W.sinkIndex

/-- Refine BOTH earned endpoint opens by actual basis balls with compact
closures. The all-pair native arcs survive restriction to these fixed regions. -/
theorem windowPair_exists (hu0 : u0 ∈ (allChart P a p).target) :
    Nonempty (WindowPair P a p u0) := by
  obtain ⟨A,B,hA,hB,⟨x,hx⟩,⟨y,hy⟩,hAp,hBp,hpair⟩ :=
    C2KerrNativeTimelikeSampling.native_open_endpoint_reach P a p u0 hu0
  obtain ⟨i,hxi,hi,hic,_,_⟩ := precompact_basis_refinement P A hA x hx
  obtain ⟨j,hyj,hj,hjc,_,_⟩ := precompact_basis_refinement P B hB y hy
  refine ⟨⟨i,j,hi.trans hAp,hj.trans hBp,hic,hjc,?_⟩⟩
  intro v w hv hw
  exact hpair v w (hi hv) (hj hw)

/-- Freeze only the geometric windows; no stage or boundary is used to choose
them. In particular paths remain the accepted prior BASE-patch choices. -/
def chosenWindows (hu0 : u0 ∈ (allChart P a p).target) : WindowPair P a p u0 :=
  Classical.choice (windowPair_exists P a p u0 hu0)

variable (W : WindowPair P a p u0)

theorem windows_disjoint : Disjoint (sourceRegion P a p u0 W) (sinkRegion P a p u0 W) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact (W.ordered ⟨x,W.source_subset hx⟩ ⟨x,W.sink_subset hy⟩ hx hy).2.2.1 rfl

theorem source_region_hypotheses :
    MeasurableSet (sourceRegion P a p u0 W) ∧
      IsCompact (closure (sourceRegion P a p u0 W)) ∧
      nativeVolume P (frontier (sourceRegion P a p u0 W)) = 0 :=
  ⟨(basisBall_region_hypotheses P W.sourceIndex).1,W.source_compact,
    (basisBall_region_hypotheses P W.sourceIndex).2⟩

theorem sink_region_hypotheses :
    MeasurableSet (sinkRegion P a p u0 W) ∧
      IsCompact (closure (sinkRegion P a p u0 W)) ∧
      nativeVolume P (frontier (sinkRegion P a p u0 W)) = 0 :=
  ⟨(basisBall_region_hypotheses P W.sinkIndex).1,W.sink_compact,
    (basisBall_region_hypotheses P W.sinkIndex).2⟩

theorem source_volume_pos_finite :
    0 < nativeVolume P (sourceRegion P a p u0 W) ∧
      nativeVolume P (sourceRegion P a p u0 W) < ∞ := by
  refine ⟨C2KerrPositiveNativeCapacity.nativeVolume_open_pos P _
    (basisBall_open P _) (basisBall_nonempty P _),?_⟩
  exact (measure_mono subset_closure).trans_lt
    (nativeVolume_compact_finite P W.source_compact)

theorem sink_volume_pos_finite :
    0 < nativeVolume P (sinkRegion P a p u0 W) ∧
      nativeVolume P (sinkRegion P a p u0 W) < ∞ := by
  refine ⟨C2KerrPositiveNativeCapacity.nativeVolume_open_pos P _
    (basisBall_open P _) (basisBall_nonempty P _),?_⟩
  exact (measure_mono subset_closure).trans_lt
    (nativeVolume_compact_finite P W.sink_compact)

variable (n : ℕ)

/-- All actual patch labels selected by literal site membership, INCLUDING
original zero-weight labels. Nothing is inserted when a window is unsampled. -/
def regionSites (A : Set (Attached P)) : Finset (SiteIndex P a p u0 n) :=
  Finset.univ.filter (fun i => site P n i.val ∈ A)

theorem mem_regionSites (A : Set (Attached P)) (i : SiteIndex P a p u0 n) :
    i ∈ regionSites P a p u0 n A ↔ site P n i.val ∈ A := by
  simp (config := {congrConsts := false}) only [regionSites,Finset.mem_filter,Finset.mem_univ,true_and]

/-- A NEW boundary family, explicitly different from the old singleton family.
It is admissible at EVERY stage, including stages with an empty side. -/
def regionBoundary : Boundary P a p u0 n (patch P a p u0) where
  sources := regionSites P a p u0 n (sourceRegion P a p u0 W)
  sinks := regionSites P a p u0 n (sinkRegion P a p u0 W)
  sources_retained := by
    intro i _
    exact (mem_retained_site P a p u0 n _ i).mpr i.property
  sinks_retained := by
    intro i _
    exact (mem_retained_site P a p u0 n _ i).mpr i.property
  separated := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact Set.disjoint_left.mp (windows_disjoint P a p u0 W)
      ((mem_regionSites P a p u0 n _ i).mp hi)
      ((mem_regionSites P a p u0 n _ i).mp hj)

/-- Full original all-label selected region carrier, before patch subtyping. -/
abbrev SelectedLabel (A : Set (Attached P)) :=
  {i : Sample P n // site P n i ∈ A}

instance selectedLabel_fintype (A : Set (Attached P)) : Fintype (SelectedLabel P n A) :=
  Fintype.ofFinite _

/-- Literal finite-sum conversion. No zero weights or boundary cells discarded. -/
theorem selectedMass_eq_subtype (A : Set (Attached P)) :
    selectedMass P n A = ∑ i : SelectedLabel P n A, (weight P n i.val).toReal := by
  unfold selectedMass
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

/-- The actual typed Channel subset with endpoints in the two fixed windows. -/
def ForcedChannel := {e : Channel P a p u0 n //
  site P n e.val.1.val ∈ sourceRegion P a p u0 W ∧
    site P n e.val.2.val ∈ sinkRegion P a p u0 W}

instance forcedChannel_fintype : Fintype (ForcedChannel P a p u0 W n) := by
  unfold ForcedChannel
  exact Fintype.ofFinite _

/-- Genuine bijection on ACTUAL typed channels, not an endpoint-count proxy.
Its inverse earns each Channel's distinctness and native reach from W. -/
def forcedChannelEquiv : ForcedChannel P a p u0 W n ≃
    SelectedLabel P n (sourceRegion P a p u0 W) ×
      SelectedLabel P n (sinkRegion P a p u0 W) where
  toFun e := (⟨e.val.val.1.val,e.property.1⟩,⟨e.val.val.2.val,e.property.2⟩)
  invFun ij := by
    let i : PatchSample P a p u0 n := ⟨ij.1.val,W.source_subset ij.1.property⟩
    let j : PatchSample P a p u0 n := ⟨ij.2.val,W.sink_subset ij.2.property⟩
    have hp := W.ordered (patchSite P a p u0 n i) (patchSite P a p u0 n j)
      ij.1.property ij.2.property
    have hij : i ≠ j := by
      intro heq
      exact hp.2.2.1 (congrArg (patchSite P a p u0 n) heq)
    exact ⟨⟨(i,j),hij,hp.2.1⟩,ij.1.property,ij.2.property⟩
  left_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;> rfl
  right_inv ij := by
    apply Prod.ext <;> apply Subtype.ext <;> rfl

/-- Exact total weight of the forced rectangle only. This is distinct from
the full cut profile and from its minimum. -/
def forcedMass : ℝ :=
  ∑ e : ForcedChannel P a p u0 W n, channelWeight P a p u0 n e.val

theorem forced_mass_product :
    forcedMass P a p u0 W n =
      selectedMass P n (sourceRegion P a p u0 W) *
        selectedMass P n (sinkRegion P a p u0 W) := by
  unfold forcedMass
  rw [Fintype.sum_equiv (forcedChannelEquiv P a p u0 W n)
    (fun e => channelWeight P a p u0 n e.val)
    (fun ij => (weight P n ij.1.val).toReal * (weight P n ij.2.val).toReal)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type,
    selectedMass_eq_subtype P n (sourceRegion P a p u0 W),
    selectedMass_eq_subtype P n (sinkRegion P a p u0 W),
    Fintype.sum_mul_sum]

/-- Every member of this ACTUAL forced subset crosses EVERY legal cut.
Retention uses the accepted full-trace BASE-patch identity. -/
theorem forced_channel_crosses
    (c : Cut P a p u0 n (regionBoundary P a p u0 W n))
    (e : ForcedChannel P a p u0 W n) :
    e.val ∈ crossingChannels P a p u0 n (patch P a p u0) c.val := by
  have hi : e.val.val.1 ∈ (regionBoundary P a p u0 W n).sources :=
    (mem_regionSites P a p u0 n _ _).mpr e.property.1
  have hj : e.val.val.2 ∈ (regionBoundary P a p u0 W n).sinks :=
    (mem_regionSites P a p u0 n _ _).mpr e.property.2
  apply Finset.mem_filter.mpr
  refine ⟨?_,c.property.2.1 hi,?_⟩
  · rw [retained_base_patch P a p u0 n]
    exact Finset.mem_univ _
  · exact Finset.disjoint_right.mp c.property.2.2 hj

/-- A finite original Channel set version of exactly the same subset. -/
def forcedChannels : Finset (Channel P a p u0 n) :=
  Finset.univ.filter (fun e => site P n e.val.1.val ∈ sourceRegion P a p u0 W ∧
    site P n e.val.2.val ∈ sinkRegion P a p u0 W)

theorem forced_mass_finset :
    forcedMass P a p u0 W n =
      ∑ e ∈ forcedChannels P a p u0 W n, channelWeight P a p u0 n e := by
  symm
  unfold forcedChannels forcedMass ForcedChannel
  exact Finset.sum_subtype _ (by simp) _

/-- The full original path alphabet contains the forced rectangle. Other
crossing channels have nonnegative ORIGINAL weights, so this is a lower bound. -/
theorem forced_mass_le_cut
    (c : Cut P a p u0 n (regionBoundary P a p u0 W n)) :
    forcedMass P a p u0 W n ≤ cutProfile P a p u0 n (regionBoundary P a p u0 W n) c := by
  rw [forced_mass_finset]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    exact forced_channel_crosses P a p u0 W n c
      ⟨e,(Finset.mem_filter.mp he).2⟩
  · intro e _ _
    exact channel_weight_nonneg P a p u0 n e

/-- Return to the attained minimum of the FULL ORIGINAL native path-channel
network, with the declared continuum-window boundary family. -/
theorem original_minimum_ge_mass_product :
    selectedMass P n (sourceRegion P a p u0 W) *
      selectedMass P n (sinkRegion P a p u0 W) ≤
        minimumValue P a p u0 n (regionBoundary P a p u0 W n) := by
  rw [← forced_mass_product P a p u0 W n]
  exact forced_mass_le_cut P a p u0 W n
    (minimumCut P a p u0 n (regionBoundary P a p u0 W n))

/-- The exact asymptotic endpoint is for FORCED MASS, not full capacity. -/
def limitingForcedMass : ℝ :=
  (nativeVolume P (sourceRegion P a p u0 W)).toReal *
    (nativeVolume P (sinkRegion P a p u0 W)).toReal

theorem limiting_forced_mass_pos : 0 < limitingForcedMass P a p u0 W := by
  have hA := source_volume_pos_finite P a p u0 W
  have hB := sink_volume_pos_finite P a p u0 W
  exact mul_pos (ENNReal.toReal_pos hA.1.ne' hA.2.ne)
    (ENNReal.toReal_pos hB.1.ne' hB.2.ne)

theorem forced_mass_tendsto :
    Tendsto (fun n : ℕ => forcedMass P a p u0 W n) atTop
      (𝓝 (limitingForcedMass P a p u0 W)) := by
  have hA := source_region_hypotheses P a p u0 W
  have hB := sink_region_hypotheses P a p u0 W
  have h := (region_mass_tendsto P _ hA.1 hA.2.1 hA.2.2).mul
    (region_mass_tendsto P _ hB.1 hB.2.1 hB.2.2)
  simpa (config := {congrConsts := false}) only [forced_mass_product,limitingForcedMass] using h

/-- A positive STAGE-UNIFORM lower bound for the ORIGINAL full minimum.
Fixed continuum windows replace the old moving singleton boundary family. -/
theorem eventually_original_minimum_ge_quarter :
    ∀ᶠ n in atTop, limitingForcedMass P a p u0 W / 4 ≤
      minimumValue P a p u0 n (regionBoundary P a p u0 W n) := by
  have hpos := limiting_forced_mass_pos P a p u0 W
  have hquarter : limitingForcedMass P a p u0 W / 4 < limitingForcedMass P a p u0 W := by
    linarith
  filter_upwards [(forced_mass_tendsto P a p u0 W).eventually
    (Ioi_mem_nhds hquarter)] with n hn
  exact hn.le.trans (forced_mass_le_cut P a p u0 W n
    (minimumCut P a p u0 n (regionBoundary P a p u0 W n)))

/-- The constructed windows and their literal original-label boundary family
earn noncollapse. Existence, region applicability, all-pair native reach, the
finite typed-channel identity, and the limit are all proved above. -/
theorem native_window_capacity_noncollapse (hu0 : u0 ∈ (allChart P a p).target) :
    ∃ W : WindowPair P a p u0, ∃ c : ℝ, 0 < c ∧
      c = limitingForcedMass P a p u0 W / 4 ∧
      (∀ n : ℕ, Nonempty (Cut P a p u0 n (regionBoundary P a p u0 W n))) ∧
      Tendsto (fun n : ℕ => forcedMass P a p u0 W n) atTop
        (𝓝 (limitingForcedMass P a p u0 W)) ∧
      ∀ᶠ n in atTop, c ≤ minimumValue P a p u0 n (regionBoundary P a p u0 W n) := by
  let W := chosenWindows P a p u0 hu0
  refine ⟨W,limitingForcedMass P a p u0 W / 4,div_pos
    (limiting_forced_mass_pos P a p u0 W) (by norm_num),rfl,?_,
    forced_mass_tendsto P a p u0 W,eventually_original_minimum_ge_quarter P a p u0 W⟩
  intro n
  exact ⟨sourceCut P a p u0 n (regionBoundary P a p u0 W n)⟩

end SixBirdsQGGR.Continuum.C2KerrNativeRegionCapacity
end
