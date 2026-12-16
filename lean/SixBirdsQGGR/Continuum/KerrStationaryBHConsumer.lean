import SixBirdsQGGR.Continuum.NativeContinuumMinimum
import SixBirdsQGGR.Continuum.KerrAttachedTimeFlow
import Mathlib.Topology.Constructions

/-!
P5962. Proposed source, UNCOMPILED and uncredited. Original V2.C2.CONSUMPTION.
The consumer target is the EXISTING rotating Attached P with its actual metric,
global orientation and nativeVolume. Global radius contexts, the exact extent
of their cover, both root families, one specified receiver branch, and a
cofinal local full-minimum profile are constructed below. Event/Cauchy horizon
recognition, physical maximality, Schwarzschild matching and radiation access
are not consequences of these statements. See DERIVATION.md.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical Topology Manifold BigOperators

namespace SixBirdsQGGR.Continuum.C2KerrStationaryBHConsumer
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2CarterRegularEF C2CarterRegularEF.Patches
open C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas C2KerrAttachedHausdorff
open C2KerrAttachedMetric C2KerrAttachedRadius C2KerrAttachedTimeFlow C2KerrAllChartLocalConnection
open C2KerrNativeLocalOrders C2KerrNativeGlobalMeasure C2KerrNativeSampling
open C2KerrNativeMeasurementLimit C2KerrNativePathCapacity
open C2KerrNativeWindowedKernel C2NativeContinuumMinimum

variable (P : C2KerrCornerAttachment.Parameters)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩

/-! The observer data are physical coordinate/radius thresholds, not a desired
capacity or matching law. All are fixed before the original sample stages. -/
structure Observer where
  receiverRadius : ℝ
  infallRadius : ℝ
  earlyTime : ℝ
  receiver_far : 2*P.M < receiverRadius
  radial_overlap : receiverRadius < infallRadius

/-- Outgoing EF, integer branch zero, sheet false. Coordinate zero is the
retarded-time cutoff; it is not a Hawking-radiation observable. -/
def receiverChart : Chart := (false,(0,false))
def positiveSector : Set (Attached P) := {z | 0 < attachedRadius P z}
def U_ext : Set (Attached P) := {z | rp P.M P.a < attachedRadius P z}
def U_infall (o : Observer P) : Set (Attached P) :=
  {z | 0 < attachedRadius P z ∧ attachedRadius P z < o.infallRadius}
def receiverCoordinates (o : Observer P) : Set Space :=
  {x | o.receiverRadius < x.1 1 ∧ x.1 0 < o.earlyTime}
def U_rad (o : Observer P) : Set (Attached P) :=
  parameter P (.ef receiverChart) '' receiverCoordinates P o

theorem root_bounds : 0 < rm P.M P.a ∧ rm P.M P.a < rp P.M P.a ∧
    rp P.M P.a < 2*P.M := by
  have hp := C2KerrOuterBifurcation.radii_positive P
  have ho := C2KerrOuterBifurcation.radii_order P
  have hs := root_sum P.M P.a
  change 0 < rm P.M P.a ∧ 0 < rp P.M P.a at hp
  change rm P.M P.a < rp P.M P.a at ho
  exact ⟨hp.1,ho,by linarith⟩

theorem receiver_radius_positive (o : Observer P) : 0 < o.receiverRadius := by
  have hm := P.hM
  linarith [o.receiver_far]

theorem infall_radius_above_outer (o : Observer P) :
    rp P.M P.a < o.infallRadius :=
  lt_trans (root_bounds P).2.2 (lt_trans o.receiver_far o.radial_overlap)

theorem ef_source_of_radius_ne_zero (c : Chart) (x : Space) (hx : x.1 1 ≠ 0) :
    x ∈ (parameter P (.ef c)).source := by
  rw [parameter_source]
  exact regular_of_radius_ne_zero (C2KerrPuncturedCollarEmbeddings.regularParameters P) x hx

theorem ef_radius_return (c : Chart) (x : Space)
    (hx : x ∈ (parameter P (.ef c)).source) :
    attachedRadius P (parameter P (.ef c) x) = x.1 1 := by
  have h := radius_parameter_return P (.ef c) x hx
  change attachedRadius P (parameter P (.ef c) x) = x.1 1 at h
  exact h

/-- Literal target-context transport in every actual inverse parameter,
including full corner charts; there is no replacement radius or target map. -/
theorem parameter_context_transport (o : Observer P) (a : Piece) (x : Space)
    (hx : x ∈ (parameter P a).source) :
    (parameter P a x ∈ U_ext P ↔ rp P.M P.a < representative P a x) ∧
    (parameter P a x ∈ U_infall P o ↔
      0 < representative P a x ∧ representative P a x < o.infallRadius) := by
  constructor
  · change rp P.M P.a < attachedRadius P (parameter P a x) ↔ _
    rw [radius_parameter_return P a x hx]
  · change (0 < attachedRadius P (parameter P a x) ∧
      attachedRadius P (parameter P a x) < o.infallRadius) ↔ _
    rw [radius_parameter_return P a x hx]

theorem receiver_in_source (o : Observer P) :
    receiverCoordinates P o ⊆ (parameter P (.ef receiverChart)).source := by
  intro x hx
  exact ef_source_of_radius_ne_zero P receiverChart x
    (ne_of_gt (lt_trans (receiver_radius_positive P o) hx.1))

theorem positiveSector_open : IsOpen (positiveSector P) :=
  isOpen_lt continuous_const (attachedRadius_continuous P)

theorem ext_open : IsOpen (U_ext P) :=
  isOpen_lt continuous_const (attachedRadius_continuous P)

theorem infall_open (o : Observer P) : IsOpen (U_infall P o) :=
  (positiveSector_open P).inter (isOpen_lt (attachedRadius_continuous P) continuous_const)

theorem receiver_coordinates_open (o : Observer P) : IsOpen (receiverCoordinates P o) := by
  have hv : Continuous (fun x : Space => x.1 0) :=
    (angleProj 0).continuous.comp continuous_fst
  have hr : Continuous (fun x : Space => x.1 1) :=
    (angleProj 1).continuous.comp continuous_fst
  exact (isOpen_lt continuous_const hr).inter (isOpen_lt hv continuous_const)

theorem rad_open (o : Observer P) : IsOpen (U_rad P o) :=
  (parameter P (.ef receiverChart)).isOpen_image_of_subset_source
    (receiver_coordinates_open P o) (receiver_in_source P o)

theorem rad_subset_ext (o : Observer P) : U_rad P o ⊆ U_ext P := by
  rintro z ⟨x,hx,rfl⟩
  change rp P.M P.a < attachedRadius P (parameter P (.ef receiverChart) x)
  rw [ef_radius_return P receiverChart x (receiver_in_source P o hx)]
  exact lt_trans (root_bounds P).2.2 (lt_trans o.receiver_far hx.1)

/-- The cover reaches ALL positive-radius native branches, not just the
receiver EF image. Negative and off-ring zero radius are explicitly outside. -/
theorem exact_positive_cover (o : Observer P) :
    (U_ext P ∪ U_infall P o) ∪ U_rad P o = positiveSector P := by
  ext z
  constructor
  · rintro ((he | hi) | hr)
    · exact lt_trans (lt_trans (root_bounds P).1 (root_bounds P).2.1) he
    · exact hi.1
    · exact lt_trans (lt_trans (root_bounds P).1 (root_bounds P).2.1)
        (rad_subset_ext P o hr)
  · intro hz
    by_cases he : rp P.M P.a < attachedRadius P z
    · exact Or.inl (Or.inl he)
    · exact Or.inl (Or.inr ⟨hz,
        lt_of_le_of_lt (le_of_not_gt he) (infall_radius_above_outer P o)⟩)

/-- Exact discrete-cover return on EVERY original base carrier and stage.
No positive-weight filter is inserted, so zero-weight labels remain lawful. -/
theorem original_site_cover (o : Observer P) (a : Piece) (p : Sphere)
    (u0 : Coord) (n : ℕ) :
    (retainedSites P a p u0 n (U_ext P) ∪ retainedSites P a p u0 n (U_infall P o)) ∪
      retainedSites P a p u0 n (U_rad P o) = retainedSites P a p u0 n (positiveSector P) := by
  ext i
  simp (config := {congrConsts := false}) only [Finset.mem_union,mem_retained_site]
  exact Set.ext_iff.mp (exact_positive_cover P o) (site P n i.val)

theorem exact_ext_infall_overlap (o : Observer P) :
    U_ext P ∩ U_infall P o =
      {z | rp P.M P.a < attachedRadius P z ∧ attachedRadius P z < o.infallRadius} := by
  ext z
  constructor
  · intro hz; exact ⟨hz.1,hz.2.2⟩
  · intro hz
    exact ⟨hz.1,lt_trans (lt_trans (root_bounds P).1 (root_bounds P).2.1) hz.1,hz.2⟩

theorem exact_triple_overlap (o : Observer P) :
    (U_ext P ∩ U_infall P o) ∩ U_rad P o = U_infall P o ∩ U_rad P o := by
  ext z
  constructor
  · intro hz; exact ⟨hz.1.2,hz.2⟩
  · intro hz; exact ⟨⟨rad_subset_ext P o hz.2,hz.1⟩,hz.2⟩

/-- Every angle, including the poles, has an explicit common observer point.
No abstract operational nerve is imported as a geometric condition. -/
theorem triple_overlap_all_angles (o : Observer P) (q : Sphere) :
    parameter P (.ef receiverChart)
      (angles (o.earlyTime-1) ((o.receiverRadius+o.infallRadius)/2),q) ∈
        (U_ext P ∩ U_infall P o) ∩ U_rad P o := by
  let x : Space := (angles (o.earlyTime-1) ((o.receiverRadius+o.infallRadius)/2),q)
  have hx : x ∈ receiverCoordinates P o := by
    change o.receiverRadius < (o.receiverRadius+o.infallRadius)/2 ∧
      o.earlyTime-1 < o.earlyTime
    constructor <;> linarith [o.radial_overlap]
  have hs := receiver_in_source P o hx
  have hr : parameter P (.ef receiverChart) x ∈ U_rad P o := ⟨x,hx,rfl⟩
  refine ⟨⟨rad_subset_ext P o hr,?_⟩,hr⟩
  change 0 < attachedRadius P (parameter P (.ef receiverChart) x) ∧
    attachedRadius P (parameter P (.ef receiverChart) x) < o.infallRadius
  rw [ef_radius_return P receiverChart x hs]
  change 0 < (o.receiverRadius+o.infallRadius)/2 ∧
    (o.receiverRadius+o.infallRadius)/2 < o.infallRadius
  constructor <;> linarith [receiver_radius_positive P o,o.radial_overlap]

theorem uncovered_sector (o : Observer P) :
    ((U_ext P ∪ U_infall P o) ∪ U_rad P o)ᶜ =
      {z | attachedRadius P z ≤ 0} := by
  rw [exact_positive_cover P o]
  ext z
  simp (config := {congrConsts := false}) only [positiveSector,mem_compl_iff,mem_setOf_eq,not_lt]

theorem negative_radius_really_uncovered (o : Observer P) (q : Sphere) :
    parameter P (.ef receiverChart) (angles 0 (-1),q) ∉
      (U_ext P ∪ U_infall P o) ∪ U_rad P o := by
  have hs := ef_source_of_radius_ne_zero P receiverChart
    (angles 0 (-1),q) (by norm_num [angles])
  intro h
  have hp : parameter P (.ef receiverChart) (angles 0 (-1),q) ∈ positiveSector P :=
    (exact_positive_cover P o) ▸ h
  change 0 < attachedRadius P (parameter P (.ef receiverChart) (angles 0 (-1),q)) at hp
  rw [ef_radius_return P receiverChart _ hs] at hp
  norm_num [angles] at hp

/-! Both exact global root levels, including ALL integer corner families.
The level label is not upgraded to a global event/Cauchy characterization. -/
def rootLevel (inner : Bool) : Set (Attached P) :=
  {z | attachedRadius P z = rootRadius P inner}

theorem rootRadius_injective : Function.Injective (rootRadius P) := by
  intro b d h
  cases b <;> cases d
  · rfl
  · have hd := (root_bounds P).2.1
    change rp P.M P.a = rm P.M P.a at h
    exact False.elim (ne_of_lt hd h.symm)
  · have hd := (root_bounds P).2.1
    change rm P.M P.a = rp P.M P.a at h
    exact False.elim (ne_of_lt hd h)
  · rfl

theorem root_level_in_infall (o : Observer P) (inner : Bool) :
    rootLevel P inner ⊆ U_infall P o := by
  intro z hz
  change 0 < attachedRadius P z ∧ attachedRadius P z < o.infallRadius
  rw [show attachedRadius P z = rootRadius P inner from hz]
  cases inner
  · exact ⟨lt_trans (root_bounds P).1 (root_bounds P).2.1,infall_radius_above_outer P o⟩
  · exact ⟨(root_bounds P).1,lt_trans (root_bounds P).2.1 (infall_radius_above_outer P o)⟩

/-- Genuine global branch/root transport: no native root point is lost in
passing from old EF representatives to full corner charts. -/
theorem root_level_full_chart_transport (inner : Bool) (z : Attached P)
    (hz : z ∈ rootLevel P inner) :
    ∃ k : ℤ, ∃ x : Collar P inner, fullChart P (inner,k) x = z := by
  cases z with
  | inl q =>
    obtain ⟨k,x,hx⟩ := old_root_level_fullChart P inner q hz
    exact ⟨k,x,hx⟩
  | inr tq =>
    rcases tq with ⟨⟨b,k⟩,q⟩
    have hb : b = inner := rootRadius_injective P hz
    subst b
    exact ⟨k,cornerPoint P (inner,k) q,fullChart_corner P (inner,k) q⟩

theorem all_bifurcation_spheres_in_infall (o : Observer P) (inner : Bool)
    (k : ℤ) (q : Sphere) : (Sum.inr ((inner,k),q) : Attached P) ∈ U_infall P o :=
  root_level_in_infall P o inner rfl

/-- Original radius, both exact root values, every EF branch and whole S². -/
theorem root_EF_transport (o : Observer P) (inner : Bool) (c : Chart)
    (t : ℝ) (q : Sphere) :
    attachedRadius P (parameter P (.ef c) (angles t (rootRadius P inner),q)) =
      rootRadius P inner ∧
    parameter P (.ef c) (angles t (rootRadius P inner),q) ∈ U_infall P o := by
  have hr : 0 < rootRadius P inner := by
    cases inner
    · exact lt_trans (root_bounds P).1 (root_bounds P).2.1
    · exact (root_bounds P).1
  have hs := ef_source_of_radius_ne_zero P c (angles t (rootRadius P inner),q)
    (by simpa (config := {congrConsts := false}) only [angles] using ne_of_gt hr)
  have he : attachedRadius P (parameter P (.ef c) (angles t (rootRadius P inner),q)) =
      rootRadius P inner := ef_radius_return P c _ hs
  exact ⟨he,root_level_in_infall P o inner he⟩

theorem ext_stationary (τ : ℝ) (z : Attached P) :
    flow P τ z ∈ U_ext P ↔ z ∈ U_ext P := by
  change rp P.M P.a < attachedRadius P (flow P τ z) ↔ _
  rw [flow_radius]
  rfl

theorem infall_stationary (o : Observer P) (τ : ℝ) (z : Attached P) :
    flow P τ z ∈ U_infall P o ↔ z ∈ U_infall P o := by
  change (0 < attachedRadius P (flow P τ z) ∧
    attachedRadius P (flow P τ z) < o.infallRadius) ↔ _
  rw [flow_radius]
  rfl

theorem root_stationary (inner : Bool) (τ : ℝ) (z : Attached P) :
    flow P τ z ∈ rootLevel P inner ↔ z ∈ rootLevel P inner := by
  change attachedRadius P (flow P τ z) = rootRadius P inner ↔ _
  rw [flow_radius]
  rfl

def shiftedObserver (o : Observer P) (τ : ℝ) : Observer P :=
  { o with earlyTime := o.earlyTime+τ }

/-- The receiver's early-time threshold is transported, rather than asserted
stationary. This uses the ACTUAL real-time action and fixed outgoing EF branch. -/
theorem receiver_time_transport (o : Observer P) (τ : ℝ) :
    flow P τ '' U_rad P o = U_rad P (shiftedObserver P o τ) := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rw [flow_parameter P (.ef receiverChart) τ x (receiver_in_source P o hx)]
    refine ⟨efFlow τ x,?_,rfl⟩
    change o.receiverRadius < x.1 1 ∧ x.1 0+τ < o.earlyTime+τ
    refine ⟨hx.1,?_⟩
    linarith [hx.2]
  · rintro ⟨x,hx,rfl⟩
    have hy : efFlow (-τ) x ∈ receiverCoordinates P o := by
      change o.receiverRadius < x.1 1 ∧ x.1 0+(-τ) < o.earlyTime
      constructor
      · exact hx.1
      · have ht : x.1 0 < o.earlyTime+τ := hx.2
        linarith
    refine ⟨parameter P (.ef receiverChart) (efFlow (-τ) x),⟨_,hy,rfl⟩,?_⟩
    rw [flow_parameter P (.ef receiverChart) τ _ (receiver_in_source P o hy)]
    change parameter P (.ef receiverChart) (efFlow τ (efFlow (-τ) x)) = _
    rw [efFlow_add,add_neg_cancel,efFlow_zero]

/-- The stationary observer field is earned in the safe r>2M region. The
larger U_ext is not declared static/timelike throughout its ergoregion. -/
theorem receiver_generator_timelike (o : Observer P) (x : Space)
    (hx : x ∈ receiverCoordinates P o) :
    metric P (parameter P (.ef receiverChart) x)
      (generator P (parameter P (.ef receiverChart) x))
      (generator P (parameter P (.ef receiverChart) x)) < 0 :=
  generator_timelike_exterior P receiverChart x (lt_trans o.receiver_far hx.1)

/-! Matched consumer profile. A coordinate is an actual physical-context
point, an arbitrarily small requested neighborhood, and a boundary query in
its DERIVED causal window. All choices precede n. No limit or optimum is an
input field. This is a cofinal local profile, not a macroscopic unbounded
context minimum, a common-refinement network, or a uniform convergence claim. -/
inductive ContextName | ext | infall | rad deriving DecidableEq
def context (o : Observer P) : ContextName → Set (Attached P)
  | .ext => U_ext P
  | .infall => U_infall P o
  | .rad => U_rad P o

theorem context_open (o : Observer P) (i : ContextName) : IsOpen (context P o i) := by
  cases i
  · exact ext_open P
  · exact infall_open P o
  · exact rad_open P o

structure Request (o : Observer P) where
  name : ContextName
  center : Attached P
  neighborhood : Set (Attached P)
  neighborhood_open : IsOpen neighborhood
  center_mem : center ∈ neighborhood
  in_context : neighborhood ⊆ context P o name

/-- Genuine cofinality: EVERY native open neighborhood of EVERY context
point supplies a request; the context itself need not be precompact. -/
def refineRequest (o : Observer P) (i : ContextName) (z : Attached P)
    (hz : z ∈ context P o i) (O : Set (Attached P)) (hO : IsOpen O) (hzO : z ∈ O) :
    Request P o where
  name := i
  center := z
  neighborhood := O ∩ context P o i
  neighborhood_open := hO.inter (context_open P o i)
  center_mem := ⟨hzO,hz⟩
  in_context := inter_subset_right

structure BaseProtocol (z : Attached P) where
  piece : Piece
  angle : Sphere
  origin : Coord
  origin_mem : origin ∈ (allChart P piece angle).target
  center_mem : z ∈ patch P piece angle origin

theorem baseProtocol_exists (z : Attached P) : Nonempty (BaseProtocol P z) := by
  obtain ⟨a,p,u0,hu0,hz,_⟩ := all_point_local_temporal_cover P z
  exact ⟨⟨a,p,u0,hu0,hz⟩⟩

def baseProtocol (z : Attached P) : BaseProtocol P z :=
  Classical.choice (baseProtocol_exists P z)

def requestBase (o : Observer P) (r : Request P o) := baseProtocol P r.center

theorem request_window_exists (o : Observer P) (r : Request P o) :
    ∃ U : Region P, IsOpen U.val ∧ r.center ∈ U.val ∧ IsCompact (closure U.val) ∧
      closure U.val ⊆ patch P (requestBase P o r).piece (requestBase P o r).angle
        (requestBase P o r).origin ∩ r.neighborhood ∧
      ∀ S T : Region P, ∀ hSU : S.val ⊆ U.val, ∀ hTU : T.val ⊆ U.val,
        ∀ hST : Disjoint S.val T.val,
        Tendsto (fun n => minimumValue P (requestBase P o r).piece (requestBase P o r).angle
          (requestBase P o r).origin n
          (windowBoundary P (requestBase P o r).piece (requestBase P o r).angle
            (requestBase P o r).origin n U.val S T hSU hTU hST)) atTop
          (𝓝 (continuumMinimum (nativeVolume P)
            (targetKernel P (requestBase P o r).piece (requestBase P o r).angle
              (requestBase P o r).origin U.val U.val) (nativeBoundaryData P S T hST))) :=
  original_full_continuum_minimum_basis P (requestBase P o r).piece
    (requestBase P o r).angle (requestBase P o r).origin
    ⟨r.center,(requestBase P o r).center_mem⟩ r.neighborhood r.neighborhood_open r.center_mem

def requestWindow (o : Observer P) (r : Request P o) : Region P :=
  Classical.choose (request_window_exists P o r)

theorem request_window_geometry (o : Observer P) (r : Request P o) :
    IsOpen (requestWindow P o r).val ∧ r.center ∈ (requestWindow P o r).val ∧
      IsCompact (closure (requestWindow P o r).val) ∧
      closure (requestWindow P o r).val ⊆ r.neighborhood ∩ context P o r.name := by
  have h := Classical.choose_spec (request_window_exists P o r)
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro z hz
  exact ⟨(h.2.2.2.1 hz).2,r.in_context ((h.2.2.2.1 hz).2)⟩

theorem profile_windows_refine (o : Observer P) (i : ContextName) (z : Attached P)
    (hz : z ∈ context P o i) (O : Set (Attached P)) (hO : IsOpen O) (hzO : z ∈ O) :
    ∃ r : Request P o, r.name = i ∧ r.center = z ∧
      IsOpen (requestWindow P o r).val ∧ z ∈ (requestWindow P o r).val ∧
      IsCompact (closure (requestWindow P o r).val) ∧
      closure (requestWindow P o r).val ⊆ O ∩ context P o i := by
  let r := refineRequest P o i z hz O hO hzO
  have h := request_window_geometry P o r
  refine ⟨r,rfl,rfl,h.1,h.2.1,h.2.2.1,?_⟩
  intro w hw
  have hh := h.2.2.2 hw
  exact ⟨hh.1.1,hh.2⟩

structure Query (o : Observer P) (r : Request P o) where
  source : Region P
  sink : Region P
  source_in : source.val ⊆ (requestWindow P o r).val
  sink_in : sink.val ⊆ (requestWindow P o r).val
  separated : Disjoint source.val sink.val

abbrev ProfileIndex (o : Observer P) := Σ r : Request P o, Query P o r

def finiteProfile (o : Observer P) (n : ℕ) (j : ProfileIndex P o) : ℝ :=
  minimumValue P (requestBase P o j.1).piece (requestBase P o j.1).angle
    (requestBase P o j.1).origin n
    (windowBoundary P (requestBase P o j.1).piece (requestBase P o j.1).angle
      (requestBase P o j.1).origin n (requestWindow P o j.1).val
      j.2.source j.2.sink j.2.source_in j.2.sink_in j.2.separated)

def continuumProfile (o : Observer P) (j : ProfileIndex P o) : ℝ :=
  continuumMinimum (nativeVolume P)
    (targetKernel P (requestBase P o j.1).piece (requestBase P o j.1).angle
      (requestBase P o j.1).origin (requestWindow P o j.1).val (requestWindow P o j.1).val)
    (nativeBoundaryData P j.2.source j.2.sink j.2.separated)

/-- Main bounded native consumer return: the entire declared, cofinal
three-context profile converges in the ordinary product topology of R^I.
Each coordinate uses the FULL original minimum on its frozen original
base protocol, including zero labels, full cell weights and chosenPath.
The comparison target uses the SAME P.M,P.a, orientation and nativeVolume;
there is no fitted multiplier or area/entropy normalization. -/
theorem full_native_context_profile_tendsto (o : Observer P) :
    Tendsto (finiteProfile P o) atTop (𝓝 (continuumProfile P o)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  exact (Classical.choose_spec (request_window_exists P o j.1)).2.2.2.2
    j.2.source j.2.sink j.2.source_in j.2.sink_in j.2.separated

end SixBirdsQGGR.Continuum.C2KerrStationaryBHConsumer
end
