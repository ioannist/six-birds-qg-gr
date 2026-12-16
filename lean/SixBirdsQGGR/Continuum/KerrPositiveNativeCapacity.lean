import SixBirdsQGGR.Continuum.KerrNativePathCapacity
import SixBirdsQGGR.Continuum.KerrNativeTimelikeSampling
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
P5667, original V2.C2.FAMILY. SOURCE ONLY; ZERO CHECKED CREDIT.
Actual positive compact native volume, eventual positive ORIGINAL cell weights,
and an eventual strictly positive constructed fixed-boundary native minimum cut.
The TimelikeSampling import is pending root acceptance; no imported pending
statement receives checked credit here. The PathCapacity parent is accepted.
No global finite mass, proper auxiliary metric, positive-all-cells premise,
uniform density cutoff, reweighting, or smaller-domain positivity is assumed.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Metric MeasureTheory Filter
open scoped Classical Topology BigOperators ENNReal

namespace SixBirdsQGGR.Continuum.C2KerrPositiveNativeCapacity
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAllChartLocalConnection
open C2KerrNativeDensityTransport hiding Coord
open C2KerrNativeGlobalMeasure C2KerrNativeLocalOrders

variable (P : C2KerrCornerAttachment.Parameters)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩
local instance targetMetric : MetricSpace (Attached P) := C2KerrNativeSampling.auxiliaryMetric P

/-- The density is positive at EVERY point of the genuine ball. Its support
therefore contains the ball; coordinate Lebesgue positivity is earned, not
postulated as native full support or a uniform positive density lower bound. -/
private theorem coordinate_closedBall_pos (a : Piece) (p : Sphere)
    (u : Coord) (r : ℝ) (hr : 0< r)
    (hsub : closedBall u r⊆(allChart P a p).target) :
    0< coordinateMeasure P a p (closedBall u r) := by
  have hs : Function.support (densityWeight P a p) ∩ closedBall u r=closedBall u r := by
    apply Set.inter_eq_right.mpr
    intro v hv
    change densityWeight P a p v≠0
    rw [densityWeight_of_mem P a p v (hsub hv)]
    exact (ENNReal.ofReal_pos.mpr (density_pos P a p v (hsub hv))).ne'
  change 0< volume.withDensity (densityWeight P a p) (closedBall u r)
  rw [withDensity_apply _ isClosed_closedBall.measurableSet,
    setLIntegral_pos_iff (densityWeight_measurable P a p),hs]
  exact measure_closedBall_pos volume u hr

/-- Main group 1. EVERY nonempty native open set contains an EXPLICIT compact
positive finite-volume set: the actual inverse image of a genuine closed
coordinate ball. The ball is in E4, never in the arbitrary auxiliary metric.
All chart pieces and sphere centers, including poles, remain available. -/
theorem native_positive_compact_in_open (A : Set (Attached P))
    (hA : IsOpen A) (hne : A.Nonempty) :
    ∃ K : Set (Attached P),IsCompact K ∧ K⊆A ∧
      0< nativeVolume P K ∧ nativeVolume P K<∞ ∧
      ∃ a : Piece,∃ p : Sphere,∃ u : Coord,∃ r : ℝ,
        0< r ∧ closedBall u r⊆(allChart P a p).target ∧
        K=(allChart P a p).symm '' closedBall u r := by
  obtain ⟨z,hzA⟩ := hne
  obtain ⟨a,p,u,hu,hz⟩ := all_point_parameter_cover P z
  have huA : (allChart P a p).symm u∈A := by
    simpa (config := {congrConsts := false}) only [allChart_inverse,hz] using hzA
  have hO : IsOpen ((allChart P a p).target ∩ (allChart P a p).symm ⁻¹' A) :=
    (allChart P a p).isOpen_inter_preimage_symm hA
  obtain ⟨r,hr,hball⟩ := nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds ⟨hu,huA⟩)
  have htarget : closedBall u r⊆(allChart P a p).target := fun v hv => (hball hv).1
  let K : Set (Attached P) := (allChart P a p).symm '' closedBall u r
  have hK : IsCompact K :=
    (isCompact_closedBall u r).image_of_continuousOn
      ((allChart P a p).continuousOn_symm.mono htarget)
  have hKA : K⊆A := by
    rintro z ⟨v,hv,rfl⟩
    exact (hball hv).2
  have hKs : K⊆(allChart P a p).source := by
    rintro z ⟨v,hv,rfl⟩
    exact (allChart P a p).map_target (htarget hv)
  have hcoords : coordinateSet P a p K=closedBall u r := by
    ext v
    constructor
    · intro hv
      obtain ⟨hvt,w,hw,hweq⟩ := (mem_coordinateSet P a p K v).mp hv
      have heq : w=v := by
        calc
          w=allChart P a p ((allChart P a p).symm w) :=
            ((allChart P a p).right_inv (htarget hw)).symm
          _=allChart P a p ((allChart P a p).symm v) := congrArg (allChart P a p) hweq
          _=v := (allChart P a p).right_inv hvt
      exact heq ▸ hw
    · intro hv
      exact (mem_coordinateSet P a p K v).mpr ⟨htarget hv,⟨v,hv,rfl⟩⟩
  have hreturn : nativeVolume P K=coordinateMeasure P a p (closedBall u r) := by
    rw [nativeVolume_apply_within P a p K hK.measurableSet hKs,hcoords]
  refine ⟨K,hK,hKA,?_,C2KerrNativeSampling.nativeVolume_compact_finite P hK,
    a,p,u,r,hr,htarget,rfl⟩
  rw [hreturn]
  exact coordinate_closedBall_pos P a p u r hr htarget

/-- Derived full support, with no new full-support instance or hypothesis. -/
theorem nativeVolume_open_pos (A : Set (Attached P)) (hA : IsOpen A) (hne : A.Nonempty) :
    0< nativeVolume P A := by
  obtain ⟨K,_,hKA,hpos,_,_⟩ := native_positive_compact_in_open P A hA hne
  exact hpos.trans_le (measure_mono hKA)

/-- A compact set is eventually in the SAME exhaustion, and every point of
it is sent by the SAME raw quantizer to a site in A. Compact/open separation
uses the compatible metric only; it makes no properness assertion. -/
theorem compact_raw_eventually_in_open {K A : Set (Attached P)}
    (hK : IsCompact K) (hA : IsOpen A) (hKA : K⊆A) :
    ∀ᶠ n in atTop,K⊆C2KerrNativeSampling.targetStage P n ∧
      ∀ x : C2KerrNativeSampling.Carrier P n,x.val∈K →
        C2KerrNativeSampling.quantizedPoint P n x∈A := by
  obtain ⟨N,hN⟩ := C2KerrNativeSampling.targetStage_cofinal P hK
  obtain ⟨δ,hδ,hthick⟩ := hK.exists_thickening_subset_open hA hKA
  filter_upwards [eventually_ge_atTop N,
    (C2KerrNativeSampling.mesh_tendsto_zero P).eventually (Iio_mem_nhds hδ)]
    with n hn hmesh
  refine ⟨fun x hx => C2KerrNativeSampling.targetStage_monotone P hn (hN hx),?_⟩
  intro x hx
  apply hthick
  apply mem_thickening_iff.mpr
  refine ⟨x.val,hx,?_⟩
  rw [dist_comm]
  exact (C2KerrNativeSampling.quantizedPoint_close P n x).trans
    (by linarith [C2KerrNativeSampling.mesh_pos P n])

/-- Main group 2. EVERY nonempty native open A eventually contains a site with
strictly positive ORIGINAL native cell weight. Cells are not trimmed to A;
their global stage-volume weights, including mass outside A, are unchanged.
The finite cell cover of the positive compact K rules out all eligible atoms
being zero. Finiteness is proved BEFORE conversion to a positive real weight. -/
theorem eventually_positive_weight_site (A : Set (Attached P))
    (hA : IsOpen A) (hne : A.Nonempty) :
    ∀ᶠ n in atTop,∃ i : C2KerrNativeSampling.Sample P n,
      C2KerrNativeSampling.site P n i∈A ∧
      0< C2KerrNativeSampling.weight P n i ∧
      C2KerrNativeSampling.weight P n i<∞ ∧
      0<(C2KerrNativeSampling.weight P n i).toReal ∧
      0< C2KerrNativeSampling.sourceMeasure P n {i} := by
  obtain ⟨K,hK,hKA,hKpos,hKfin,hball⟩ := native_positive_compact_in_open P A hA hne
  filter_upwards [compact_raw_eventually_in_open P hK hA hKA] with n hn
  let I := {i : C2KerrNativeSampling.Sample P n // C2KerrNativeSampling.site P n i∈A}
  let S : I → Set (Attached P) := fun i =>
    Subtype.val '' C2KerrNativeSampling.cell P n i.val
  have hcover : K⊆⋃ i : I,S i := by
    intro x hx
    let x' : C2KerrNativeSampling.Carrier P n := ⟨x,hn.1 hx⟩
    let i := C2KerrNativeSampling.label P n x'
    have hi : C2KerrNativeSampling.site P n i∈A := hn.2 x' hx
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,⟨x',rfl,rfl⟩⟩
  have hUnion : nativeVolume P (⋃ i : I,S i)≠0 := by
    exact ne_of_gt (hKpos.trans_le (measure_mono hcover))
  obtain ⟨i,hi⟩ := exists_measure_pos_of_not_measure_iUnion_null hUnion
  have hw : 0< C2KerrNativeSampling.weight P n i.val := by
    rw [C2KerrNativeSampling.weight_actual P]
    exact hi
  have hfin := C2KerrNativeSampling.weight_lt_top P n i.val
  refine ⟨i.val,i.property,hw,hfin,ENNReal.toReal_pos hw.ne' hfin.ne,?_⟩
  rw [C2KerrNativeSampling.sourceMeasure_atom P]
  exact hw

variable (a : Piece) (p : Sphere) (u0 : Coord) (n : ℕ)

/-- Actual singleton boundary DATA, constructed from the endpoints of an actual
channel. Its domain is the BASE patch; no physical boundary label is supplied. -/
def channelBoundary (e : C2KerrNativePathCapacity.Channel P a p u0 n) :
    C2KerrNativePathCapacity.Boundary P a p u0 n (patch P a p u0) where
  sources := {e.val.1}
  sinks := {e.val.2}
  sources_retained := by
    intro i hi
    have hi' : i=e.val.1 := Finset.mem_singleton.mp hi
    subst i
    exact (C2KerrNativePathCapacity.mem_retained_site P a p u0 n _ _).mpr e.val.1.property
  sinks_retained := by
    intro i hi
    have hi' : i=e.val.2 := Finset.mem_singleton.mp hi
    subst i
    exact (C2KerrNativePathCapacity.mem_retained_site P a p u0 n _ _).mpr e.val.2.property
  separated := Finset.disjoint_singleton.mpr e.property.1

/-- Every legal directed cut of THIS constructed singleton boundary crosses
THIS channel. The arbitrary chosen native path stays in the BASE patch, so
its full-trace filter retains it regardless of which witness path was chosen. -/
theorem channelBoundary_cut_lower_bound
    (e : C2KerrNativePathCapacity.Channel P a p u0 n)
    (c : C2KerrNativePathCapacity.Cut P a p u0 n (channelBoundary P a p u0 n e)) :
    C2KerrNativePathCapacity.channelWeight P a p u0 n e≤
      C2KerrNativePathCapacity.cutProfile P a p u0 n (channelBoundary P a p u0 n e) c := by
  have hfirst : e.val.1∈c.val := c.property.2.1 (Finset.mem_singleton_self _)
  have hlast : e.val.2∉c.val := by
    exact Finset.disjoint_right.mp c.property.2.2 (Finset.mem_singleton_self _)
  have he : e∈C2KerrNativePathCapacity.crossingChannels P a p u0 n
      (patch P a p u0) c.val := by
    apply Finset.mem_filter.mpr
    refine ⟨?_,hfirst,hlast⟩
    rw [C2KerrNativePathCapacity.retained_base_patch P a p u0 n]
    exact Finset.mem_univ _
  exact Finset.single_le_sum
    (fun f _ => C2KerrNativePathCapacity.channel_weight_nonneg P a p u0 n f) he

/-- The finite minimum exists by the accepted API. Applying the channel lower
bound to its attained minimizer makes that minimum STRICTLY positive. -/
theorem channelBoundary_minimum_pos
    (e : C2KerrNativePathCapacity.Channel P a p u0 n)
    (he : 0< C2KerrNativePathCapacity.channelWeight P a p u0 n e) :
    0< C2KerrNativePathCapacity.minimumValue P a p u0 n (channelBoundary P a p u0 n e) :=
  he.trans_le (channelBoundary_cut_lower_bound P a p u0 n e
    (C2KerrNativePathCapacity.minimumCut P a p u0 n (channelBoundary P a p u0 n e)))

/-- Main group 3. EVERY genuine displayed base temporal patch has, on an
eventual tail, an ACTUAL comparable channel with BOTH original cell weights
positive, an actual ArcStep, a positive volume-squared cost, and a constructed
fixed-boundary minimum attained at a STRICTLY positive value. No deletion to
an arbitrary smaller observation domain is included in this assertion. -/
theorem eventually_positive_native_minimum
    (hu0 : u0∈(allChart P a p).target) :
    ∀ᶠ m in atTop,∃ e : C2KerrNativePathCapacity.Channel P a p u0 m,
      0< C2KerrNativeSampling.weight P m e.val.1.val ∧
      0< C2KerrNativeSampling.weight P m e.val.2.val ∧
      ArcStep P a p u0 (C2KerrNativeSampling.patchSite P a p u0 m e.val.1)
        (C2KerrNativeSampling.patchSite P a p u0 m e.val.2) ∧
      0< C2KerrNativePathCapacity.channelWeight P a p u0 m e ∧
      0< C2KerrNativePathCapacity.minimumValue P a p u0 m (channelBoundary P a p u0 m e) ∧
      ∃ c : C2KerrNativePathCapacity.Cut P a p u0 m (channelBoundary P a p u0 m e),
        0< C2KerrNativePathCapacity.cutProfile P a p u0 m (channelBoundary P a p u0 m e) c ∧
        C2KerrNativePathCapacity.cutProfile P a p u0 m (channelBoundary P a p u0 m e) c=
          C2KerrNativePathCapacity.minimumValue P a p u0 m (channelBoundary P a p u0 m e) := by
  obtain ⟨A,B,hA,hB,hAn,hBn,hAp,hBp,hpair⟩ :=
    C2KerrNativeTimelikeSampling.native_open_endpoint_reach P a p u0 hu0
  filter_upwards [eventually_positive_weight_site P A hA hAn,
    eventually_positive_weight_site P B hB hBn] with m hmA hmB
  obtain ⟨i,hiA,hiPos,hiFin,hiReal,hiAtom⟩ := hmA
  obtain ⟨j,hjB,hjPos,hjFin,hjReal,hjAtom⟩ := hmB
  let i' : C2KerrNativeSampling.PatchSample P a p u0 m := ⟨i,hAp hiA⟩
  let j' : C2KerrNativeSampling.PatchSample P a p u0 m := ⟨j,hBp hjB⟩
  obtain ⟨hstep,hreach,hne,hreverse⟩ := hpair
    (C2KerrNativeSampling.patchSite P a p u0 m i')
    (C2KerrNativeSampling.patchSite P a p u0 m j') hiA hjB
  have hij : i'≠j' := by
    intro heq
    exact hne (congrArg (C2KerrNativeSampling.patchSite P a p u0 m) heq)
  let e : C2KerrNativePathCapacity.Channel P a p u0 m := ⟨(i',j'),hij,hreach⟩
  have he : 0< C2KerrNativePathCapacity.channelWeight P a p u0 m e := mul_pos hiReal hjReal
  have hmin := channelBoundary_minimum_pos P a p u0 m e he
  refine ⟨e,hiPos,hjPos,hstep,he,hmin,?_⟩
  exact ⟨C2KerrNativePathCapacity.minimumCut P a p u0 m
    (channelBoundary P a p u0 m e),hmin,rfl⟩

/-- All-point coverage on the SAME full Attached P, not a selected regular
subcarrier. Each point has a genuine base patch with eventual positive cost
and positive actual native minimum. Thresholds may depend on P and the patch. -/
theorem all_point_eventually_positive_native_minimum (z : Attached P) :
    ∃ a : Piece,∃ p : Sphere,∃ u0 : Coord,
      u0∈(allChart P a p).target ∧ z∈patch P a p u0 ∧
      ∀ᶠ m in atTop,∃ e : C2KerrNativePathCapacity.Channel P a p u0 m,
        0< C2KerrNativePathCapacity.channelWeight P a p u0 m e ∧
        0< C2KerrNativePathCapacity.minimumValue P a p u0 m (channelBoundary P a p u0 m e) := by
  obtain ⟨a,p,u0,hu0,hz⟩ := all_point_parameter_cover P z
  refine ⟨a,p,u0,hu0,?_,?_⟩
  · rw [←hz]
    exact base_mem_patch P a p u0 hu0
  · filter_upwards [eventually_positive_native_minimum P a p u0 hu0] with m hm
    obtain ⟨e,_,_,_,he,hmin,_⟩ := hm
    exact ⟨e,he,hmin⟩

end SixBirdsQGGR.Continuum.C2KerrPositiveNativeCapacity
end
