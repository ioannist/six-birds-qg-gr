import SixBirdsQGGR.Continuum.KerrNativeLocalOrders
import SixBirdsQGGR.Continuum.KerrNativeVolumeReturn
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Compactness.SigmaCompact

/-!
P5648, original V2.C2.FAMILY. PROPOSED SOURCE, ZERO CHECKED CREDIT.
Full SAME maximal native Attached P, actual countably glued nativeVolume P.
Local finiteness, compatible auxiliary metric and compact exhaustion are earned
from the accepted actual chart/density/topology, not provided as target fields.
The one test-independent family uses mass-adapted finite measurable quantizers.
Its causal data are the intrinsic orders of EVERY actual local temporal patch;
no unrestricted global Kerr partial order or ambient reflection is asserted.
KerrNativeLocalOrders is a FROZEN PENDING dependency until root acceptance.
Finite quantization/quadrature adapts the inspected accepted native
EvaporatingNativeSampling source; its private helper is copied byte-identically.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Metric MeasureTheory Filter
open scoped Classical Topology BigOperators ENNReal NNReal CompactlySupported BoundedContinuousFunction

namespace SixBirdsQGGR.Continuum.C2KerrNativeSampling
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAllChartLocalConnection C2KerrNativeDensityTransport
open C2KerrNativeGlobalMeasure
local infixr:25 " →ₛ " => MeasureTheory.SimpleFunc

variable (P : C2KerrCornerAttachment.Parameters)
abbrev Target := Attached P
local instance nativeMeasurable : MeasurableSpace (Target P) := borel (Target P)
local instance nativeBorel : BorelSpace (Target P) := ⟨rfl⟩

/-- The unchanged analytic atlas supplies actual local compactness. -/
instance target_locallyCompact : LocallyCompactSpace (Target P) := by
  letI : LocallyCompactSpace H :=
    modelHomeomorph.isClosedEmbedding.locallyCompactSpace
  exact ChartedSpace.locallyCompactSpace H (Attached P)

instance target_secondCountable : SecondCountableTopology (Target P) :=
  attached_secondCountable P

instance target_t2 : T2Space (Target P) := attached_isHausdorff P

/-- An ACTUAL compact coordinate ball strictly inside a true chart has finite
weighted determinant volume. The density is the genuine metric determinant. -/
theorem coordinate_closedBall_finite (a : Piece) (p : Sphere)
    (u : C2KerrNativeDensityTransport.Coord) (r : ℝ)
    (hsub : closedBall u r ⊆ (allChart P a p).target) :
    coordinateMeasure P a p (closedBall u r) < ∞ := by
  have hc : ContinuousOn (fun v => (density P a p v).toNNReal) (closedBall u r) := by
    intro v hv
    exact (continuous_real_toNNReal.continuousAt.comp
      (density_continuousAt P a p v (hsub hv))).continuousWithinAt
  delta coordinateMeasure
  rw [withDensity_apply _ isClosed_closedBall.measurableSet]
  have heq : (∫⁻ v in closedBall u r, densityWeight P a p v ∂volume) =
      ∫⁻ v in closedBall u r, ((density P a p v).toNNReal : ℝ≥0∞) ∂volume := by
    apply setLIntegral_congr_fun isClosed_closedBall.measurableSet
    intro v hv
    rw [densityWeight_of_mem P a p v (hsub hv)]
    rfl
  rw [heq]
  exact setLIntegral_lt_top_of_bddAbove
    (isCompact_closedBall u r).measure_ne_top ((isCompact_closedBall u r).bddAbove_image hc)

/-- No local-finiteness premise: actual chart restrictions earn an open
finite-volume neighborhood of EVERY native point of the full maximal carrier. -/
theorem native_finite_neighborhood (z : Target P) :
    ∃ W : Set (Target P), z∈W ∧ IsOpen W ∧ nativeVolume P W<∞ := by
  obtain ⟨a,p,u,hu,hz⟩ := all_point_parameter_cover P z
  obtain ⟨r,hr,hball⟩ := nhds_basis_closedBall.mem_iff.mp
    ((allChart P a p).open_target.mem_nhds hu)
  let W : Set (Target P) := (allChart P a p).source ∩
    (allChart P a p) ⁻¹' ball u r
  have hWo : IsOpen W := (allChart P a p).isOpen_inter_preimage isOpen_ball
  have hzs : z∈(allChart P a p).source := by
    rw [←hz]
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).map_target hu
  have hzu : allChart P a p z=u := by
    rw [←hz]
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).right_inv hu
  have hzW : z∈W := by
    refine ⟨hzs,?_⟩
    change allChart P a p z∈ball u r
    rw [hzu]
    exact mem_ball_self hr
  refine ⟨W,hzW,hWo,?_⟩
  rw [nativeVolume_apply_within P a p W hWo.measurableSet (fun _ h => h.1)]
  apply lt_of_le_of_lt (measure_mono ?_) (coordinate_closedBall_finite P a p u r hball)
  intro v hv
  obtain ⟨hvtarget,hvW⟩ := (mem_coordinateSet P a p W v).mp hv
  have hvi : allChart P a p ((allChart P a p).symm v)=v :=
    (allChart P a p).right_inv hvtarget
  have hballv : allChart P a p ((allChart P a p).symm v)∈ball u r := hvW.2
  rw [hvi] at hballv
  exact ball_subset_closedBall hballv

instance nativeVolume_locallyFinite : IsLocallyFiniteMeasure (nativeVolume P) where
  finiteAtNhds := by
    intro z
    obtain ⟨W,hz,hWo,hfin⟩ := native_finite_neighborhood P z
    exact ⟨W,hWo.mem_nhds hz,hfin⟩

theorem nativeVolume_compact_finite {K : Set (Target P)} (hK : IsCompact K) :
    nativeVolume P K<∞ := hK.measure_lt_top

/-- Urysohn metrization is applied to the ACTUAL Hausdorff, locally compact,
second-countable native topology; no metric or coverage hypothesis is supplied. -/
instance target_metrizable : TopologicalSpace.MetrizableSpace (Target P) := inferInstance

/-- A fixed classical auxiliary metric. Its topology is definitionally the
original native topology. It is not a Lorentzian proper-time distance. -/
def auxiliaryMetric : MetricSpace (Target P) :=
  TopologicalSpace.metrizableSpaceMetric (Target P)

local instance targetMetric : MetricSpace (Target P) := auxiliaryMetric P

theorem auxiliaryMetric_topology :
    (auxiliaryMetric P).toUniformSpace.toTopologicalSpace =
      C2KerrCornerAttachment.attachedTopology P := rfl

/-- Actual locally compact second-countable space, hence sigma compact. -/
def exhaustion : CompactExhaustion (Target P) := CompactExhaustion.choice (Target P)

def anchor : Target P := Classical.choice (attached_nonempty P)

/-- Shift only ensures every stage is nonempty; it removes no native point. -/
def targetStage (n : ℕ) : Set (Target P) :=
  exhaustion P (n+(exhaustion P).find (anchor P))

theorem targetStage_compact (n : ℕ) : IsCompact (targetStage P n) :=
  (exhaustion P).isCompact _

theorem targetStage_measurable (n : ℕ) : MeasurableSet (targetStage P n) :=
  (targetStage_compact P n).measurableSet

theorem targetStage_monotone : Monotone (targetStage P) := by
  intro m n hmn
  exact (exhaustion P).subset (Nat.add_le_add_right hmn _)

theorem anchor_mem_stage (n : ℕ) : anchor P∈targetStage P n :=
  (exhaustion P).subset (Nat.le_add_left _ _) ((exhaustion P).mem_find (anchor P))

theorem stage_subset_interior_succ (n : ℕ) :
    targetStage P n⊆interior (targetStage P (n+1)) := by
  simpa (config := {congrConsts := false}) only [targetStage,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
    (exhaustion P).subset_interior_succ (n+(exhaustion P).find (anchor P))

theorem iUnion_targetStage : (⋃ n : ℕ,targetStage P n)=univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨n,hn⟩ := (exhaustion P).exists_mem x
  exact mem_iUnion.mpr ⟨n,(exhaustion P).subset (Nat.le_add_right _ _) hn⟩

theorem eventually_mem_targetStage (x : Target P) :
    ∀ᶠ n in atTop,x∈targetStage P n := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp (iUnion_targetStage P ▸ mem_univ x)
  exact eventually_atTop.mpr ⟨n,fun m hnm => targetStage_monotone P hnm hn⟩

/-- Strong compact cofinality is earned on the entire original native target. -/
theorem targetStage_cofinal {K : Set (Target P)} (hK : IsCompact K) :
    ∃ n : ℕ,K⊆targetStage P n := by
  obtain ⟨n,hn⟩ := (exhaustion P).exists_superset_of_isCompact hK
  exact ⟨n,hn.trans ((exhaustion P).subset (Nat.le_add_right _ _))⟩

theorem stage_mass_lt_top (n : ℕ) : nativeVolume P (targetStage P n)<∞ :=
  nativeVolume_compact_finite P (targetStage_compact P n)

theorem compact_test_integrable (f : C_c(Target P, ℝ)) : Integrable f (nativeVolume P) :=
  f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport

abbrev Carrier (n : ℕ) := ↥(targetStage P n)

instance carrier_compactSpace (n : ℕ) : CompactSpace (Carrier P n) :=
  isCompact_iff_compactSpace.mp (targetStage_compact P n)

instance carrier_nonempty (n : ℕ) : Nonempty (Carrier P n) :=
  ⟨⟨anchor P,anchor_mem_stage P n⟩⟩

def localMeasure (n : ℕ) : Measure (Carrier P n) :=
  (nativeVolume P).comap Subtype.val

theorem localMeasure_univ (n : ℕ) :
    localMeasure P n univ = (nativeVolume P) (targetStage P n) := by
  rw [localMeasure, comap_subtype_coe_apply (targetStage_measurable P n)]
  simp (config := {congrConsts := false})

instance localMeasure_finite (n : ℕ) :
    IsFiniteMeasure (localMeasure P n) where
  measure_univ_lt_top := by rw [localMeasure_univ P]; exact stage_mass_lt_top P n

theorem localMeasure_target_return (n : ℕ) :
    (localMeasure P n).map Subtype.val =
      (nativeVolume P).restrict (targetStage P n) :=
  map_comap_subtype_coe (targetStage_measurable P n) _

/-- ACTUAL finite stage mass, converted to real only after localMeasure_finite. -/
def mass (n : ℕ) : ℝ := (localMeasure P n).real univ

theorem mass_nonneg (n : ℕ) : 0 ≤ mass P n :=
  ENNReal.toReal_nonneg

theorem mass_actual (n : ℕ) :
    mass P n = ((nativeVolume P) (targetStage P n)).toReal := by
  rw [mass, measureReal_def, localMeasure_univ P]

def mesh (n : ℕ) : ℝ :=
  1 / (((n : ℝ) + 1) * (1 + mass P n))

theorem mesh_pos (n : ℕ) : 0 < mesh P n := by
  have hT := mass_nonneg P n
  unfold mesh
  positivity

theorem mesh_le (n : ℕ) :
    mesh P n ≤ 1 / ((n : ℝ) + 1) := by
  have hT := mass_nonneg P n
  have hN : 0 < (n : ℝ) + 1 := by positivity
  apply one_div_le_one_div_of_le hN
  have hprod := mul_nonneg hN.le hT
  nlinarith only [hprod]

theorem mesh_tendsto_zero :
    Tendsto (mesh P) atTop (𝓝 0) :=
  squeeze_zero (fun n => (mesh_pos P n).le) (mesh_le P)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- This bound pays for the growing ACTUAL stage mass in the quadrature error. -/
theorem mesh_mass_le (n : ℕ) :
    mesh P n * mass P n ≤ 1 / ((n : ℝ) + 1) := by
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have hT := mass_nonneg P n
  have hm := (mesh_pos P n).le
  have hcancel : mesh P n * (((n : ℝ) + 1) * (1 + mass P n)) = 1 :=
    div_mul_cancel₀ 1 (by positivity : ((n : ℝ) + 1) * (1 + mass P n) ≠ 0)
  apply (le_div_iff₀ hN).mpr
  have hprod := mul_nonneg hm hN.le
  nlinarith only [hcancel, hprod]

theorem mesh_mass_tendsto_zero :
    Tendsto (fun n : ℕ => mesh P n*mass P n) atTop (𝓝 0) :=
  squeeze_zero (fun n => mul_nonneg (mesh_pos P n).le (mass_nonneg P n)) (mesh_mass_le P)
    tendsto_one_div_add_atTop_nhds_zero_nat

/- A finite measurable map is constructed from an actual finite ball cover.
No partition, site coverage, or quadrature endpoint is a supplied record field. -/
private theorem exists_simpleFunc_close
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [Nonempty X] (ε : ℝ) (hε : 0 < ε) :
    ∃ q : X →ₛ X, ∀ x, dist x (q x) < ε := by
  classical
  let x0 : X := Classical.choice inferInstance
  have aux : ∀ s : Finset X, ∃ q : X →ₛ X,
      ∀ x, (∃ c ∈ s, dist x c < ε) → dist x (q x) < ε := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨SimpleFunc.const X x0, ?_⟩
      intro x hx
      exact False.elim (by simpa (config := {congrConsts := false}) using hx)
    | @insert a s ha ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨SimpleFunc.piecewise (ball a ε) isOpen_ball.measurableSet
        (SimpleFunc.const X a) q, ?_⟩
      intro x hx
      by_cases hxa : x ∈ ball a ε
      · have hdist : dist x a < ε := hxa
        simpa (config := {congrConsts := false}) [SimpleFunc.piecewise_apply, hxa] using hdist
      · have hxs : ∃ c ∈ s, dist x c < ε := by
          obtain ⟨c, hc, hdist⟩ := hx
          rcases Finset.mem_insert.mp hc with rfl | hc
          · exact (hxa hdist).elim
          · exact ⟨c, hc, hdist⟩
        simpa (config := {congrConsts := false}) [SimpleFunc.piecewise_apply, hxa] using hq x hxs
  obtain ⟨s, hs, hfinite, hcover⟩ :=
    (isCompact_univ : IsCompact (univ : Set X)).finite_cover_balls hε
  obtain ⟨q, hq⟩ := aux hfinite.toFinset
  refine ⟨q, fun x => hq x ?_⟩
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
  exact ⟨c, hfinite.mem_toFinset.mpr hc, hxc⟩

def raw (n : ℕ) : Carrier P n →ₛ Carrier P n :=
  Classical.choose (exists_simpleFunc_close (mesh P n / 2) (by
    exact div_pos (mesh_pos P n) (by norm_num)))

theorem raw_close (n : ℕ) (x : Carrier P n) :
    dist x (raw P n x) < mesh P n / 2 :=
  Classical.choose_spec (exists_simpleFunc_close (mesh P n / 2) (by
    exact div_pos (mesh_pos P n) (by norm_num))) x

abbrev Sample (n : ℕ) := ↥(raw P n).range

def label (n : ℕ) (x : Carrier P n) : Sample P n :=
  ⟨raw P n x, (raw P n).mem_range_self x⟩

theorem label_measurable (n : ℕ) : Measurable (label P n) :=
  (raw P n).measurable.subtype_mk

instance sample_nonempty (n : ℕ) : Nonempty (Sample P n) :=
  ⟨label P n (Classical.choice inferInstance)⟩

def cell (n : ℕ) (i : Sample P n) : Set (Carrier P n) :=
  (raw P n) ⁻¹' {i.val}

theorem cell_measurable (n : ℕ) (i : Sample P n) :
    MeasurableSet (cell P n i) := (raw P n).measurableSet_fiber i.val

theorem cell_nonempty (n : ℕ) (i : Sample P n) :
    (cell P n i).Nonempty := by
  obtain ⟨x, hx⟩ := SimpleFunc.mem_range.mp i.property
  exact ⟨x, hx⟩

theorem cells_disjoint (n : ℕ) :
    Pairwise (fun i j : Sample P n => Disjoint (cell P n i) (cell P n j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  exact hij (Subtype.ext (hi.symm.trans hj))

theorem cells_cover (n : ℕ) :
    (⋃ i : Sample P n, cell P n i) = univ := by
  apply eq_univ_of_forall
  intro x
  exact mem_iUnion.mpr ⟨label P n x, rfl⟩

theorem cell_diameter_bound (n : ℕ)
    (i : Sample P n) {x y : Carrier P n}
    (hx : x ∈ cell P n i) (hy : y ∈ cell P n i) :
    dist x y < mesh P n := by
  change raw P n x = i.val at hx
  change raw P n y = i.val at hy
  have hxi : dist x i.val < mesh P n / 2 := by simpa (config := {congrConsts := false}) only [hx] using raw_close P n x
  have hyi : dist y i.val < mesh P n / 2 := by simpa (config := {congrConsts := false}) only [hy] using raw_close P n y
  calc
    dist x y ≤ dist x i.val + dist i.val y := dist_triangle _ _ _
    _ < mesh P n := by rw [dist_comm i.val y]; linarith

/-- A distinct actual site for every member of the finite simple-function range.
Sites need not be the chosen centers of their OWN fibers; the proved raw-close
bound compares each cell point to its assigned actual site directly. -/
def site (n : ℕ) (i : Sample P n) : (Target P) := i.val.val

theorem site_injective (n : ℕ) : Injective (site P n) := by
  intro i j hij
  exact Subtype.ext (Subtype.ext hij)

theorem site_in_stage (n : ℕ) (i : Sample P n) :
    site P n i ∈ targetStage P n := i.val.property

theorem site_measurable (n : ℕ) : Measurable (site P n) :=
  measurable_of_countable _

def quantizedPoint (n : ℕ) (x : Carrier P n) : (Target P) :=
  (raw P n x).val

theorem quantizedPoint_measurable (n : ℕ) :
    Measurable (quantizedPoint P n) := (raw P n).measurable.subtype_val

theorem quantizedPoint_close (n : ℕ) (x : Carrier P n) :
    dist x.val (quantizedPoint P n x) < mesh P n / 2 := raw_close P n x

theorem samples_cover_stage (n : ℕ) (x : Carrier P n) :
    ∃ i : Sample P n, dist x.val (site P n i) < mesh P n / 2 :=
  ⟨label P n x, quantizedPoint_close P n x⟩

theorem every_target_eventually_sampled (x : (Target P)) :
    ∀ᶠ n in atTop, ∃ i : Sample P n, dist x (site P n i) < mesh P n / 2 := by
  filter_upwards [eventually_mem_targetStage P x] with n hn
  exact samples_cover_stage P n ⟨x, hn⟩

/-- Every actual compact subset is uniformly covered by this SAME growing
family, at its own mass-adapted mesh, once its stage has been reached. -/
theorem compact_eventually_sample_covered {K : Set (Target P)} (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ x∈K, ∃ i : Sample P n, dist x (site P n i)< mesh P n/2 := by
  obtain ⟨N,hN⟩ := targetStage_cofinal P hK
  refine eventually_atTop.mpr ⟨N,fun n hn x hx => ?_⟩
  exact samples_cover_stage P n ⟨x,targetStage_monotone P hn (hN hx)⟩

/-- Point coverage also returns on the whole native domain, at every sphere
angle. This is metric density of sites, not a claimed causal-order limit. -/
theorem every_target_sample_distance_tendsto_zero
    (x : (Target P)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ i : Sample P n, dist x (site P n i) < ε := by
  filter_upwards [every_target_eventually_sampled P x,
    (mesh_tendsto_zero P).eventually (Iio_mem_nhds hε)] with n hn hmesh
  obtain ⟨i, hi⟩ := hn
  exact ⟨i, hi.trans (by linarith [mesh_pos P n])⟩

/-- Restriction of THIS finite geometric site set to a true clock patch.
The subtype may be empty; no point is added or projected into the patch. -/
abbrev PatchSample (a : Piece) (p : Sphere)
    (u0 : C2KerrNativeLocalOrders.Coord) (n : ℕ) :=
  {i : Sample P n // site P n i∈C2KerrNativeLocalOrders.patch P a p u0}

instance patchSample_fintype (a : Piece) (p : Sphere)
    (u0 : C2KerrNativeLocalOrders.Coord) (n : ℕ) :
    Fintype (PatchSample P a p u0 n) := Fintype.ofFinite _

def patchSite (a : Piece) (p : Sphere)
    (u0 : C2KerrNativeLocalOrders.Coord) (n : ℕ)
    (i : PatchSample P a p u0 n) : C2KerrNativeLocalOrders.LocalCarrier P a p u0 :=
  ⟨site P n i.val,i.property⟩

theorem patchSite_injective (a : Piece) (p : Sphere)
    (u0 : C2KerrNativeLocalOrders.Coord) (n : ℕ) :
    Injective (patchSite P a p u0 n) := by
  intro i j hij
  apply Subtype.ext
  have hs : site P n i.val=site P n j.val :=
    congrArg (fun z : C2KerrNativeLocalOrders.LocalCarrier P a p u0 => z.val) hij
  exact site_injective P n hs

def patchSampleOrder (a : Piece) (p : Sphere)
    (u0 : C2KerrNativeLocalOrders.Coord) (n : ℕ) :
    PartialOrder (PatchSample P a p u0 n) :=
  C2KerrNativeLocalOrders.sampleOrder P a p u0
    (patchSite P a p u0 n) (patchSite_injective P a p u0 n)

/-- Exact order embedding of the constructed geometric sites IN this patch,
including reflection for the intrinsic finite closed-native-C1/Future protocol. -/
def patchSampleEmbedding (a : Piece) (p : Sphere)
    (u0 : C2KerrNativeLocalOrders.Coord) (n : ℕ) :
    @OrderEmbedding (PatchSample P a p u0 n) (C2KerrNativeLocalOrders.LocalCarrier P a p u0)
      (patchSampleOrder P a p u0 n).toPreorder.toLE
      (C2KerrNativeLocalOrders.localOrder P a p u0).toPreorder.toLE :=
  C2KerrNativeLocalOrders.sampleEmbedding P a p u0
    (patchSite P a p u0 n) (patchSite_injective P a p u0 n)

theorem patch_embedding_native_site (a : Piece) (p : Sphere)
    (u0 : C2KerrNativeLocalOrders.Coord) (n : ℕ) (i : PatchSample P a p u0 n) :
    (patchSampleEmbedding P a p u0 n i).val=site P n i.val := rfl

theorem patch_order_return (a : Piece) (p : Sphere)
    (u0 : C2KerrNativeLocalOrders.Coord) (n : ℕ) (i j : PatchSample P a p u0 n) :
    @LE.le _ (patchSampleOrder P a p u0 n).toPreorder.toLE i j ↔
      C2KerrNativeLocalOrders.LocalReach P a p u0
        (patchSite P a p u0 n i) (patchSite P a p u0 n j) := Iff.rfl

def finitePatchSite (a : Piece) (p : Sphere)
    (u0 : C2KerrNativeLocalOrders.Coord) (n : ℕ) :
    Fin (Fintype.card (PatchSample P a p u0 n)) →
      C2KerrNativeLocalOrders.LocalCarrier P a p u0 :=
  patchSite P a p u0 n ∘ (Fintype.equivFin (PatchSample P a p u0 n)).symm

theorem finitePatchSite_injective (a : Piece) (p : Sphere)
    (u0 : C2KerrNativeLocalOrders.Coord) (n : ℕ) :
    Injective (finitePatchSite P a p u0 n) :=
  (patchSite_injective P a p u0 n).comp
    (Fintype.equivFin (PatchSample P a p u0 n)).symm.injective

/-- P5639's exact finite-induced theorem is applied to the ACTUAL restricted
site set, for EVERY patch and EVERY stage, including empty restrictions. -/
theorem finite_patch_induced_embedding (a : Piece) (p : Sphere)
    (u0 : C2KerrNativeLocalOrders.Coord) (n : ℕ) :
    ∃ Q : PartialOrder (Fin (Fintype.card (PatchSample P a p u0 n))),
      ∃ e : @OrderEmbedding (Fin (Fintype.card (PatchSample P a p u0 n)))
        (C2KerrNativeLocalOrders.LocalCarrier P a p u0) Q.toPreorder.toLE
        (C2KerrNativeLocalOrders.localOrder P a p u0).toPreorder.toLE,
        (∀ i,e i=finitePatchSite P a p u0 n i) ∧
          ∀ i j,@LE.le _ Q.toPreorder.toLE i j ↔
            C2KerrNativeLocalOrders.LocalReach P a p u0
              (finitePatchSite P a p u0 n i) (finitePatchSite P a p u0 n j) :=
  C2KerrNativeLocalOrders.finite_induced_embedding P a p u0 _
    (finitePatchSite P a p u0 n) (finitePatchSite_injective P a p u0 n)

/-- Global geometric density yields eventual density of the SAME sites
restricted to EVERY open local clock patch; no ambient reach is identified. -/
theorem every_patch_point_eventually_sampled (a : Piece) (p : Sphere)
    (u0 : C2KerrNativeLocalOrders.Coord)
    (x : C2KerrNativeLocalOrders.LocalCarrier P a p u0) (ε : ℝ) (hε : 0< ε) :
    ∀ᶠ n in atTop,∃ i : PatchSample P a p u0 n,
      dist x.val (site P n i.val)< ε := by
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp
    (C2KerrNativeLocalOrders.patch_open P a p u0) x.val x.property
  filter_upwards [every_target_sample_distance_tendsto_zero P x.val (min ε δ)
    (lt_min hε hδ)] with n hn
  obtain ⟨i,hi⟩ := hn
  have himem : site P n i∈C2KerrNativeLocalOrders.patch P a p u0 :=
    hball (by simpa (config := {congrConsts := false}) only [mem_ball,dist_comm] using hi.trans_le (min_le_right ε δ))
  exact ⟨⟨i,himem⟩,hi.trans_le (min_le_left ε δ)⟩

/-- Nonnegative actual cell volume, not counting or rational surrogate weights. -/
def weight (n : ℕ) (i : Sample P n) : ℝ≥0∞ :=
  localMeasure P n (cell P n i)

theorem weight_actual (n : ℕ) (i : Sample P n) :
    weight P n i = (nativeVolume P) (Subtype.val '' cell P n i : Set (Target P)) := by
  rw [weight, localMeasure, comap_subtype_coe_apply (targetStage_measurable P n)]

theorem native_cell_measurable (n : ℕ) (i : Sample P n) :
    MeasurableSet (Subtype.val '' cell P n i : Set (Target P)) :=
  (MeasurableEmbedding.subtype_coe (targetStage_measurable P n)).measurableSet_image.mpr
    (cell_measurable P n i)

/-- Exact genuine chart-density readout of any constructed cell retained in
that chart. Arbitrary genuine chart, including every corner and sphere center. -/
theorem weight_chart_return (n : ℕ) (i : Sample P n) (a : Piece) (p : Sphere)
    (hsub : (Subtype.val '' cell P n i : Set (Target P)) ⊆ (allChart P a p).source) :
    weight P n i = coordinateMeasure P a p
      (coordinateSet P a p (Subtype.val '' cell P n i : Set (Target P))) := by
  rw [weight_actual P]
  exact nativeVolume_apply_within P a p _ (native_cell_measurable P n i) hsub

/-- Whole-sphere signed-EF normalization of the ACTUAL cell weight.
The native cell may contain either pole; no stereo-source exclusion is imposed. -/
theorem weight_ef_normalized_return (n : ℕ) (i : Sample P n)
    (c : C2CarterRegularEF.Patches.Chart)
    (hsub : (Subtype.val '' cell P n i : Set (Target P)) ⊆
      (parameter P (.ef c)).target) :
    weight P n i = C2KerrNativeVolumeReturn.efNativeMeasure P c
      (Subtype.val '' cell P n i : Set (Target P)) := by
  rw [weight_actual P]
  calc
    nativeVolume P (Subtype.val '' cell P n i : Set (Target P)) =
        ((nativeVolume P).restrict (parameter P (.ef c)).target)
          (Subtype.val '' cell P n i : Set (Target P)) :=
      (Measure.restrict_eq_self (nativeVolume P) hsub).symm
    _ = C2KerrNativeVolumeReturn.efNativeMeasure P c
        (Subtype.val '' cell P n i : Set (Target P)) := by
      rw [C2KerrNativeVolumeReturn.ef_nativeVolume_return P c]

theorem weight_lt_top (n : ℕ) (i : Sample P n) :
    weight P n i < ∞ := measure_lt_top _ _

theorem weight_real_nonneg (n : ℕ) (i : Sample P n) :
    0 ≤ (weight P n i).toReal := ENNReal.toReal_nonneg

def sourceMeasure (n : ℕ) : Measure (Sample P n) :=
  (localMeasure P n).map (label P n)

instance sourceMeasure_finite (n : ℕ) :
    IsFiniteMeasure (sourceMeasure P n) := Measure.isFiniteMeasure_map _ _

theorem sourceMeasure_atom (n : ℕ) (i : Sample P n) :
    sourceMeasure P n {i} = weight P n i := by
  rw [sourceMeasure, Measure.map_apply (label_measurable P n) (measurableSet_singleton i)]
  congr 1
  ext x
  exact Subtype.ext_iff

theorem sourceMeasure_atomic (n : ℕ) :
    sourceMeasure P n =
      Measure.sum (fun i => weight P n i • Measure.dirac i) := by
  rw [← Measure.sum_smul_dirac (sourceMeasure P n)]
  congr 1
  funext i
  rw [sourceMeasure_atom P]

theorem sourceMeasure_mass (n : ℕ) :
    sourceMeasure P n univ = (nativeVolume P) (targetStage P n) := by
  rw [sourceMeasure, Measure.map_apply (label_measurable P n) MeasurableSet.univ]
  simpa (config := {congrConsts := false}) using localMeasure_univ P n

theorem weights_total (n : ℕ) :
    (∑ i : Sample P n, weight P n i) = (nativeVolume P) (targetStage P n) := by
  have h := congrArg (fun ν : Measure (Sample P n) => ν univ)
    (sourceMeasure_atomic P n)
  simpa (config := {congrConsts := false}) [Measure.sum_apply, Measure.smul_apply, sourceMeasure_mass P] using h.symm

theorem weights_total_real (n : ℕ) :
    (∑ i : Sample P n, (weight P n i).toReal) = mass P n := by
  rw [mass_actual P]
  have h := congrArg ENNReal.toReal (weights_total P n)
  rw [ENNReal.toReal_sum (fun i _ => (weight_lt_top P n i).ne)] at h
  exact h

def nativeSamples (n : ℕ) : Measure (Target P) :=
  (localMeasure P n).map (quantizedPoint P n)

instance nativeSamples_finite (n : ℕ) :
    IsFiniteMeasure (nativeSamples P n) := Measure.isFiniteMeasure_map _ _

theorem nativeSamples_source_pushforward (n : ℕ) :
    nativeSamples P n = (sourceMeasure P n).map (site P n) := by
  rw [sourceMeasure, Measure.map_map (site_measurable P n) (label_measurable P n)]
  rfl

theorem nativeSamples_atomic (n : ℕ) :
    nativeSamples P n = Measure.sum (fun i : Sample P n =>
      weight P n i • Measure.dirac (site P n i)) := by
  rw [nativeSamples_source_pushforward P, sourceMeasure_atomic P,
    Measure.map_sum (site_measurable P n).aemeasurable]
  congr 1
  funext i
  rw [Measure.map_smul, Measure.map_dirac (site_measurable P n)]

theorem nativeSamples_mass (n : ℕ) :
    nativeSamples P n univ = (nativeVolume P) (targetStage P n) := by
  rw [nativeSamples, Measure.map_apply (quantizedPoint_measurable P n) MeasurableSet.univ]
  simpa (config := {congrConsts := false}) using localMeasure_univ P n

theorem source_integral_formula (n : ℕ) (f : (Target P) →ᵇ ℝ) :
    (∫ i, f (site P n i) ∂sourceMeasure P n) =
      ∑ i : Sample P n, (weight P n i).toReal * f (site P n i) := by
  have hi : Integrable (fun i => f (site P n i)) (sourceMeasure P n) :=
    (integrable_const ‖f‖).mono'
      (f.continuous.measurable.comp (site_measurable P n)).aestronglyMeasurable
      (ae_of_all _ (fun i => f.norm_coe_le_norm (site P n i)))
  rw [integral_fintype _ hi]
  simp (config := {congrConsts := false}) only [measureReal_def, sourceMeasure_atom P, smul_eq_mul]

theorem nativeSamples_quadrature (n : ℕ) (f : (Target P) →ᵇ ℝ) :
    (∫ x, f x ∂nativeSamples P n) =
      ∑ i : Sample P n, (weight P n i).toReal * f (site P n i) := by
  rw [nativeSamples_source_pushforward P,
    integral_map (site_measurable P n).aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
  exact source_integral_formula P n f

theorem local_integral_return (n : ℕ) (f : (Target P) →ᵇ ℝ) :
    (∫ x : Carrier P n, f x.val ∂localMeasure P n) =
      ∫ x in targetStage P n, f x ∂(nativeVolume P) := by
  rw [← localMeasure_target_return P]
  exact (integral_map continuous_subtype_val.measurable.aemeasurable
    f.continuous.measurable.aestronglyMeasurable).symm

/-- Uniform quantitative return for every bounded Lipschitz test. No compact
support or bound on global target mass is used in the local error estimate. -/
theorem nativeSamples_error (n : ℕ)
    (f : (Target P) →ᵇ ℝ) (L : ℝ≥0) (hf : LipschitzWith L f) :
    ‖(∫ x, f x ∂nativeSamples P n) -
        ∫ x in targetStage P n, f x ∂(nativeVolume P)‖ ≤
      (L : ℝ) * (1 / ((n : ℝ) + 1)) := by
  have hi : Integrable (fun x => f (quantizedPoint P n x)) (localMeasure P n) :=
    (integrable_const ‖f‖).mono'
      (f.continuous.measurable.comp (quantizedPoint_measurable P n)).aestronglyMeasurable
      (ae_of_all _ (fun x => f.norm_coe_le_norm (quantizedPoint P n x)))
  have hj : Integrable (fun x : Carrier P n => f x.val) (localMeasure P n) :=
    (f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩).integrable _
  have htest : ∀ x : Carrier P n,
      ‖f (quantizedPoint P n x) - f x.val‖ ≤ (L : ℝ) * mesh P n := by
    intro x
    have hd : dist (quantizedPoint P n x) x.val ≤ mesh P n := by
      rw [dist_comm]
      exact (quantizedPoint_close P n x).le.trans (by linarith [mesh_pos P n])
    simpa (config := {congrConsts := false}) only [dist_eq_norm] using hf.dist_le_mul_of_le hd
  rw [nativeSamples, integral_map (quantizedPoint_measurable P n).aemeasurable
    f.continuous.measurable.aestronglyMeasurable, ← local_integral_return P,
    ← integral_sub hi hj]
  calc
    ‖∫ x : Carrier P n, f (quantizedPoint P n x) - f x.val ∂localMeasure P n‖ ≤
        ((L : ℝ) * mesh P n) * mass P n :=
      norm_integral_le_of_norm_le_const (ae_of_all _ htest)
    _ = (L : ℝ) * (mesh P n * mass P n) := by ring
    _ ≤ (L : ℝ) * (1 / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (mesh_mass_le P n) L.coe_nonneg

/-- Compact cofinality earns eventual exact equality of the restricted and
full native integrals. All compact-support integrability was proved above. -/
theorem eventually_restricted_integral_eq
    (f : C_c((Target P), ℝ)) :
    ∀ᶠ n in atTop, (∫ x in targetStage P n, f x ∂(nativeVolume P)) =
      ∫ x, f x ∂(nativeVolume P) := by
  obtain ⟨N, hN⟩ := targetStage_cofinal P f.hasCompactSupport
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  by_contra hfx
  exact hx (targetStage_monotone P hn (hN (subset_tsupport f hfx)))

/-- One growing actual native finite-event family returns the full target
integral for EVERY compactly supported Lipschitz real test. The SAME native sites
are restricted to every actual local temporal patch for intrinsic induced orders.
The same family/mesh works for all tests and all Lipschitz constants at once. -/
theorem nativeSamples_compact_lipschitz_tendsto
    (f : C_c((Target P), ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) :
    Tendsto (fun n : ℕ => ∫ x, f x ∂nativeSamples P n) atTop
      (𝓝 (∫ x, f x ∂(nativeVolume P))) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => (L : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa (config := {congrConsts := false}) using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (L : ℝ)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hε))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (eventually_restricted_integral_eq P f)
  refine ⟨max N₀ N₁, fun n hn => ?_⟩
  have hbound := nativeSamples_error P n f.toBoundedContinuousFunction L hf
  change ‖(∫ x, f x ∂nativeSamples P n) -
    ∫ x in targetStage P n, f x ∂(nativeVolume P)‖ ≤
      (L : ℝ) * (1 / ((n : ℝ) + 1)) at hbound
  rw [hN₁ n ((le_max_right _ _).trans hn)] at hbound
  rw [dist_eq_norm]
  exact hbound.trans_lt (hN₀ n ((le_max_left _ _).trans hn))

theorem weighted_events_compact_lipschitz_tendsto
    (f : C_c((Target P), ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) :
    Tendsto (fun n : ℕ => ∑ i : Sample P n,
      (weight P n i).toReal * f (site P n i)) atTop
      (𝓝 (∫ x, f x ∂(nativeVolume P))) := by
  have heq : (fun n : ℕ => ∑ i : Sample P n,
      (weight P n i).toReal * f (site P n i)) =
      (fun n : ℕ => ∫ x, f x ∂nativeSamples P n) := by
    funext n
    exact (nativeSamples_quadrature P n f.toBoundedContinuousFunction).symm
  rw [heq]
  exact nativeSamples_compact_lipschitz_tendsto P f L hf

/-- Unbundled ALL-test form: continuity/integrability are earned from the
Lipschitz and actual compact-support hypotheses, not endpoint record fields. -/
theorem every_compactly_supported_lipschitz_test
    (f : (Target P) → ℝ) (L : ℝ≥0) (hf : LipschitzWith L f) (hcs : HasCompactSupport f) :
    Integrable f (nativeVolume P) ∧
      Tendsto (fun n : ℕ => ∑ i : Sample P n,
        (weight P n i).toReal * f (site P n i)) atTop
        (𝓝 (∫ x, f x ∂(nativeVolume P))) := by
  let F : C_c((Target P), ℝ) :=
    { toFun := f, continuous_toFun := hf.continuous, hasCompactSupport' := hcs }
  exact ⟨compact_test_integrable P F,
    weighted_events_compact_lipschitz_tendsto P F L hf⟩

end SixBirdsQGGR.Continuum.C2KerrNativeSampling
end
