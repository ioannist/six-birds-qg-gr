import SixBirdsQGGR.Continuum.KerrAllChartLocalConnection
import SixBirdsQGGR.Continuum.KerrAttachedFutureCone
import Mathlib.Order.Hom.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
P5639, original V2.C2.FAMILY. PROPOSED PROOF SOURCE, UNCOMPILED, ZERO CHECKED CREDIT.
Stable owner KerrNativeLocalOrders; namespace C2KerrNativeLocalOrders.
The actual maximal Attached P is unchanged. Every point receives an open local
clock patch. Its order uses ONLY finite joins of closed native-C1 strict-Future
arcs retained in that same displayed patch. There is no ambient reflection,
causal convexity, global partial order, ACCESS-nerve identification, or family
acceptance claim. The fixed covector is raised by the ACTUAL nearby metric.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold
open scoped BigOperators Topology Manifold ContDiff Classical

namespace SixBirdsQGGR.Continuum.C2KerrNativeLocalOrders
open C2GlobalSphere C2GlobalSphereVolume C2KerrCornerAttachment
open C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric
open C2KerrNativeEulerCoordinates (CoordinateModel)
open C2KerrAllChartLocalConnection
open C2KerrAttachedGlobalOrientation (globalField globalField_continuous globalField_timelike)
open C2KerrAttachedFutureCone (native_causal_cone_transitive)

abbrev Coord := C2KerrNativeMusicalChristoffel.E4
variable (P : C2KerrCornerAttachment.Parameters)

/-- Full nonzero causal cone with the accepted actual global time orientation. -/
def Future (q : Attached P) (X : GlobalNative P q) : Prop :=
  X≠0 ∧ metric P q X X≤0 ∧ metric P q X (globalField P q)<0

/-- The actual native global field in an actual inverse-parameter chart. -/
def timeCoordinates (a : Piece) (p : Sphere) : Coord → Coord :=
  pulled P a p (globalField P)

/-- Regularity ZERO suffices here; no differentiability of the accepted global
orientation field and no continuous global Lorentz frame is being assumed. -/
theorem timeCoordinates_continuousAt (a : Piece) (p : Sphere) (u : Coord)
    (hu : u∈(allChart P a p).target) : ContinuousAt (timeCoordinates P a p) u := by
  have hT : ContMDiffAt ProductModel ProductModel.tangent 0
      (fun q : Attached P => (⟨q,globalField P q⟩ : TangentBundle ProductModel (Attached P)))
      (allParameter P a p u) :=
    (contMDiff_zero_iff.mpr (globalField_continuous P)).contMDiffAt
  have hi : (mfderiv CoordinateModel ProductModel (allParameter P a p) u).IsInvertible :=
    ⟨allDerivativeEquiv P a p u hu,rfl⟩
  have h := hT.mpullback_vectorField_preimage (allParameter_analyticAt P a p u hu) hi (by simp)
  exact (contMDiffAt_vectorSpace_iff_contDiffAt.mp h).continuousAt

/-- Raising is the actual inverse of the accepted metric lowering map. -/
def raised (a : Piece) (p : Sphere) (c u : Coord) : Coord :=
  (lowering P a p u).inverse c

theorem lowering_raised (a : Piece) (p : Sphere) (c u : Coord)
    (hu : u∈(allChart P a p).target) :
    lowering P a p u (raised P a p c u)=c := by
  obtain ⟨e,he⟩ := lowering_isInvertible P a p u hu
  unfold raised
  rw [←he,ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply c

theorem raised_lowering (a : Piece) (p : Sphere) (u : Coord)
    (hu : u∈(allChart P a p).target) (v : Coord) :
    raised P a p (lowering P a p u v) u=v := by
  obtain ⟨e,he⟩ := lowering_isInvertible P a p u hu
  unfold raised
  rw [←he,ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply v

theorem raised_continuousAt (a : Piece) (p : Sphere) (c u : Coord)
    (hu : u∈(allChart P a p).target) : ContinuousAt (raised P a p c) u := by
  exact ((inverse_lowering_contDiffAt P a p u hu).continuousAt.clm_apply continuousAt_const)

/-- A scalar linear clock form with coefficients frozen at one base point. -/
def clockForm (c : Coord) : Coord →L[ℝ] ℝ :=
  -∑ i : Fin 4,c i • ContinuousLinearMap.proj (R:=ℝ) i

theorem clockForm_apply (c v : Coord) : clockForm c v= -(∑ i,v i*c i) := by
  simp (config := {congrConsts := false}) only [clockForm,ContinuousLinearMap.neg_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl (fun i hi => mul_comm _ _)

/-- The actual covector g_base(T_base, .), with no nearby endpoint assumptions. -/
def frozenCovector (a : Piece) (p : Sphere) (u0 : Coord) : Coord :=
  lowering P a p u0 (timeCoordinates P a p u0)

def normReadout (a : Piece) (p : Sphere) (c u : Coord) : ℝ :=
  ∑ i : Fin 4,raised P a p c u i*c i

def orientationReadout (a : Piece) (p : Sphere) (c u : Coord) : ℝ :=
  ∑ i : Fin 4,timeCoordinates P a p u i*c i

/-- The two good-set inequalities are actual metric contractions. -/
theorem raised_norm_return (a : Piece) (p : Sphere) (c u : Coord)
    (hu : u∈(allChart P a p).target) :
    metric P (allParameter P a p u)
      (allDerivativeEquiv P a p u hu (raised P a p c u))
      (allDerivativeEquiv P a p u hu (raised P a p c u))=normReadout P a p c u := by
  rw [lowering_pairing P a p u hu,lowering_raised P a p c u hu]
  rfl

theorem raised_orientation_return (a : Piece) (p : Sphere) (c u : Coord)
    (hu : u∈(allChart P a p).target) :
    metric P (allParameter P a p u) (globalField P (allParameter P a p u))
      (allDerivativeEquiv P a p u hu (raised P a p c u))=orientationReadout P a p c u := by
  rw [←pushed_pulled P a p u hu (globalField P),lowering_pairing P a p u hu,
    lowering_raised P a p c u hu]
  rfl

theorem base_readouts_negative (a : Piece) (p : Sphere) (u0 : Coord)
    (hu0 : u0∈(allChart P a p).target) :
    normReadout P a p (frozenCovector P a p u0) u0<0 ∧
    orientationReadout P a p (frozenCovector P a p u0) u0<0 := by
  have hr : raised P a p (frozenCovector P a p u0) u0=timeCoordinates P a p u0 :=
    raised_lowering P a p u0 hu0 _
  have hp : allDerivativeEquiv P a p u0 hu0 (timeCoordinates P a p u0)=
      globalField P (allParameter P a p u0) := pushed_pulled P a p u0 hu0 _
  constructor
  · rw [←raised_norm_return P a p _ u0 hu0,hr,hp]
    exact globalField_timelike P _
  · rw [←raised_orientation_return P a p _ u0 hu0,hr,hp]
    exact globalField_timelike P _

/-- Interior is taken only to make the displayed neighborhood definition
unconditionally open. Its base-point membership is earned below. -/
def coordinatePatch (a : Piece) (p : Sphere) (u0 : Coord) : Set Coord :=
  interior {u | u∈(allChart P a p).target ∧
    normReadout P a p (frozenCovector P a p u0) u<0 ∧
    orientationReadout P a p (frozenCovector P a p u0) u<0}

theorem base_mem_coordinatePatch (a : Piece) (p : Sphere) (u0 : Coord)
    (hu0 : u0∈(allChart P a p).target) : u0∈coordinatePatch P a p u0 := by
  have hn : ContinuousAt (normReadout P a p (frozenCovector P a p u0)) u0 := by
    apply tendsto_finset_sum
    intro i hi
    exact ((continuous_apply i).continuousAt.comp
      (raised_continuousAt P a p _ u0 hu0)).mul continuousAt_const
  have ho : ContinuousAt (orientationReadout P a p (frozenCovector P a p u0)) u0 := by
    apply tendsto_finset_sum
    intro i hi
    exact ((continuous_apply i).continuousAt.comp
      (timeCoordinates_continuousAt P a p u0 hu0)).mul continuousAt_const
  have hb := base_readouts_negative P a p u0 hu0
  apply mem_interior_iff_mem_nhds.mpr
  exact Filter.inter_mem ((allChart P a p).open_target.mem_nhds hu0)
    (Filter.inter_mem (hn.preimage_mem_nhds (isOpen_Iio.mem_nhds hb.1))
      (ho.preimage_mem_nhds (isOpen_Iio.mem_nhds hb.2)))

def patch (a : Piece) (p : Sphere) (u0 : Coord) : Set (Attached P) :=
  (allChart P a p).source ∩ (allChart P a p) ⁻¹' coordinatePatch P a p u0

theorem patch_open (a : Piece) (p : Sphere) (u0 : Coord) : IsOpen (patch P a p u0) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  exact Filter.inter_mem ((allChart P a p).open_source.mem_nhds hq.1)
    (((allChart P a p).continuousAt hq.1).preimage_mem_nhds (isOpen_interior.mem_nhds hq.2))

theorem base_mem_patch (a : Piece) (p : Sphere) (u0 : Coord)
    (hu0 : u0∈(allChart P a p).target) : allParameter P a p u0∈patch P a p u0 := by
  have hs : allParameter P a p u0∈(allChart P a p).source := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).map_target hu0
  refine ⟨hs,?_⟩
  have hi : allChart P a p (allParameter P a p u0)=u0 := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).right_inv hu0
  change allChart P a p (allParameter P a p u0)∈coordinatePatch P a p u0
  rw [hi]
  exact base_mem_coordinatePatch P a p u0 hu0

/-- An actual analytic scalar on the displayed open native patch. -/
def clock (a : Piece) (p : Sphere) (u0 : Coord) : Attached P → ℝ :=
  clockForm (frozenCovector P a p u0) ∘ allChart P a p

theorem clock_analyticAt (a : Piece) (p : Sphere) (u0 : Coord) (q : Attached P)
    (hq : q∈patch P a p u0) :
    ContMDiffAt ProductModel 𝓘(ℝ,ℝ) ω (clock P a p u0) q :=
  (clockForm (frozenCovector P a p u0)).contDiff.contMDiff.contMDiffAt.comp q
    (allChart_analyticAt P a p q hq.1)

theorem clock_hasMFDerivAt (a : Piece) (p : Sphere) (u0 : Coord) (q : Attached P)
    (hq : q∈patch P a p u0) :
    HasMFDerivAt ProductModel 𝓘(ℝ,ℝ) (clock P a p u0) q
      ((clockForm (frozenCovector P a p u0)).comp
        (mfderiv ProductModel CoordinateModel (allChart P a p) q)) :=
  (clockForm (frozenCovector P a p u0)).hasFDerivAt.hasMFDerivAt.comp q
    ((allChart_analyticAt P a p q hq.1).mdifferentiableAt (by simp)).hasMFDerivAt

/-- The original target-domain temporal inequality for EVERY actual native
nonzero causal future vector, with no angular/radial/region restriction. -/
theorem clock_future_positive (a : Piece) (p : Sphere) (u0 : Coord) (q : Attached P)
    (hq : q∈patch P a p u0) (X : GlobalNative P q) (hX : Future P q X) :
    (0 : ℝ)< mfderiv ProductModel 𝓘(ℝ,ℝ) (clock P a p u0) q X := by
  let u := allChart P a p q
  have hu : u∈(allChart P a p).target := (allChart P a p).map_source hq.1
  have hp : allParameter P a p u=q := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).left_inv hq.1
  let c := frozenCovector P a p u0
  let A := allDerivativeEquiv P a p u hu (raised P a p c u)
  have hg := interior_subset hq.2
  have hA : metric P (allParameter P a p u) A A<0 := by
    rw [raised_norm_return P a p c u hu]
    exact hg.2.1
  have hTA : metric P (allParameter P a p u)
      (globalField P (allParameter P a p u)) A<0 := by
    rw [raised_orientation_return P a p c u hu]
    exact hg.2.2
  have hx : Future P (allParameter P a p u) X := by rwa [hp]
  have hXA := native_causal_cone_transitive P (allParameter P a p u) X
    (globalField P (allParameter P a p u)) A hx.2.1 hx.1
    (globalField_timelike P _) hA hx.2.2 hTA
  have he : metric P (allParameter P a p u) X A=
      ∑ i : Fin 4,(allDerivativeEquiv P a p u hu).symm X i*c i := by
    conv_lhs => rw [←(allDerivativeEquiv P a p u hu).apply_symm_apply X]
    rw [lowering_pairing P a p u hu,lowering_raised P a p c u hu]
  rw [(clock_hasMFDerivAt P a p u0 q hq).mfderiv]
  change 0< clockForm c (mfderiv ProductModel CoordinateModel (allChart P a p) q X)
  rw [←hp,allChart_derivative_return P a p u hu,clockForm_apply]
  exact neg_pos.mpr (he ▸ hXA)

/-- Actual entire-carrier coverage, including every signed regular radius,
off-ring zero, both roots/corner families, all integer labels, and poles. -/
theorem all_point_local_temporal_cover (z : Attached P) :
    ∃ a : Piece,∃ p : Sphere,∃ u0 : Coord,
      u0∈(allChart P a p).target ∧ z∈patch P a p u0 ∧
      IsOpen (patch P a p u0) ∧
      ContMDiffOn ProductModel 𝓘(ℝ,ℝ) ω (clock P a p u0) (patch P a p u0) ∧
      ∀ q∈patch P a p u0,∀ X : GlobalNative P q,Future P q X →
        (0 : ℝ)< mfderiv ProductModel 𝓘(ℝ,ℝ) (clock P a p u0) q X := by
  obtain ⟨a,p,u0,hu0,hz⟩ := all_point_parameter_cover P z
  refine ⟨a,p,u0,hu0,?_,patch_open P a p u0,?_,?_⟩
  · rw [←hz]
    exact base_mem_patch P a p u0 hu0
  · exact fun q hq => (clock_analyticAt P a p u0 q hq).contMDiffWithinAt
  · exact fun q hq X hX => clock_future_positive P a p u0 q hq X hX

/-! Intrinsic local finite-path protocol. The primitives supply ONLY native
C1, actual strict Future, and retention in the SAME displayed open patch. -/
variable (a : Piece) (p : Sphere) (u0 : Coord)

structure NativeArc (l r : ℝ) where
  curve : ℝ → Attached P
  regular : ∀ t∈Icc l r,ContMDiffAt 𝓘(ℝ,ℝ) ProductModel 1 curve t
  retained : ∀ t∈Icc l r,curve t∈patch P a p u0
  future : ∀ t∈Icc l r,Future P (curve t)
    (mfderiv 𝓘(ℝ,ℝ) ProductModel curve t 1)

namespace NativeArc
variable {P a p u0} {l r : ℝ}

theorem clock_derivative (arc : NativeArc P a p u0 l r) (t : ℝ) (ht : t∈Icc l r) :
    HasDerivAt (fun s => clock P a p u0 (arc.curve s))
      (mfderiv ProductModel 𝓘(ℝ,ℝ) (clock P a p u0) (arc.curve t)
        (mfderiv 𝓘(ℝ,ℝ) ProductModel arc.curve t 1)) t := by
  have hd := (clock_hasMFDerivAt P a p u0 (arc.curve t) (arc.retained t ht))
  have hc := (arc.regular t ht).mdifferentiableAt (by norm_num)
  have hs := (hd.comp t hc.hasMFDerivAt).hasFDerivAt.hasDerivAt
  simpa (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply,hd.mfderiv] using hs

theorem clock_strictMonoOn (arc : NativeArc P a p u0 l r) :
    StrictMonoOn (fun t => clock P a p u0 (arc.curve t)) (Icc l r) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc l r)
  · exact fun t ht => (arc.clock_derivative t ht).continuousAt.continuousWithinAt
  · intro t ht
    have ht' := interior_subset ht
    rw [(arc.clock_derivative t ht').deriv]
    exact clock_future_positive P a p u0 (arc.curve t) (arc.retained t ht') _ (arc.future t ht')

theorem clock_endpoints_lt (arc : NativeArc P a p u0 l r) (hlr : l< r) :
    clock P a p u0 (arc.curve l)< clock P a p u0 (arc.curve r) :=
  arc.clock_strictMonoOn (left_mem_Icc.mpr hlr.le) (right_mem_Icc.mpr hlr.le) hlr

theorem clock_endpoints (arc : NativeArc P a p u0 l r) (hlr : l≤ r) :
    clock P a p u0 (arc.curve l)≤ clock P a p u0 (arc.curve r) ∧
    (clock P a p u0 (arc.curve l)=clock P a p u0 (arc.curve r) → arc.curve l=arc.curve r) := by
  rcases eq_or_lt_of_le hlr with heq | hlt
  · subst r
    exact ⟨le_rfl,fun _ => rfl⟩
  · have hh := arc.clock_strictMonoOn (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr) hlt
    exact ⟨hh.le,fun heq => False.elim (hh.ne heq)⟩

end NativeArc

abbrev LocalCarrier := ↥(patch P a p u0)

def ArcStep (x y : LocalCarrier P a p u0) : Prop :=
  ∃ l r : ℝ,∃ hlr : l≤ r,∃ arc : NativeArc P a p u0 l r,
    arc.curve l=x.val ∧ arc.curve r=y.val

/-- Literal finite closure on this patch; no ambient reach is substituted. -/
def LocalReach : LocalCarrier P a p u0 → LocalCarrier P a p u0 → Prop :=
  Relation.ReflTransGen (ArcStep P a p u0)

theorem local_reach_clock {x y : LocalCarrier P a p u0} (h : LocalReach P a p u0 x y) :
    clock P a p u0 x.val≤ clock P a p u0 y.val ∧
      (clock P a p u0 x.val=clock P a p u0 y.val → x=y) := by
  induction h using Relation.ReflTransGen.trans_induction_on with
  | refl x => exact ⟨le_rfl,fun _ => rfl⟩
  | single h =>
    rcases h with ⟨l,r,hlr,arc,hx,hy⟩
    have hh := arc.clock_endpoints hlr
    rw [hx,hy] at hh
    exact ⟨hh.1,fun heq => Subtype.ext (hh.2 heq)⟩
  | @trans x z y hxz hzy ihxz ihzy =>
    refine ⟨ihxz.1.trans ihzy.1,?_⟩
    intro heq
    have hxz : clock P a p u0 x.val=clock P a p u0 z.val :=
      le_antisymm ihxz.1 (by rw [heq]; exact ihzy.1)
    have hzy : clock P a p u0 z.val=clock P a p u0 y.val :=
      le_antisymm ihzy.1 (by rw [←heq]; exact ihxz.1)
    exact (ihxz.2 hxz).trans (ihzy.2 hzy)

theorem local_reach_clock_strict {x y : LocalCarrier P a p u0}
    (h : LocalReach P a p u0 x y) (hne : x≠y) :
    clock P a p u0 x.val< clock P a p u0 y.val := by
  have hh := local_reach_clock P a p u0 h
  exact lt_of_le_of_ne hh.1 (fun heq => hne (hh.2 heq))

theorem local_reach_antisymm (x y : LocalCarrier P a p u0)
    (hxy : LocalReach P a p u0 x y) (hyx : LocalReach P a p u0 y x) : x=y :=
  (local_reach_clock P a p u0 hxy).2
    (le_antisymm (local_reach_clock P a p u0 hxy).1 (local_reach_clock P a p u0 hyx).1)

/-- Actual partial order on the actual open native patch. -/
def localOrder : PartialOrder (LocalCarrier P a p u0) where
  le := LocalReach P a p u0
  lt := fun x y => LocalReach P a p u0 x y ∧ ¬LocalReach P a p u0 y x
  le_refl := fun _ => Relation.ReflTransGen.refl
  le_trans := fun _ _ _ hxy hyz => hxy.trans hyz
  le_antisymm := local_reach_antisymm P a p u0
  lt_iff_le_not_ge := fun _ _ => Iff.rfl

theorem local_order_return (x y : LocalCarrier P a p u0) :
    @LE.le _ (localOrder P a p u0).toPreorder.toLE x y ↔ LocalReach P a p u0 x y := Iff.rfl

variable {ι : Type*}

def sampleOrder (sample : ι → LocalCarrier P a p u0) (hinj : Injective sample) : PartialOrder ι where
  le := fun i j => LocalReach P a p u0 (sample i) (sample j)
  lt := fun i j => LocalReach P a p u0 (sample i) (sample j) ∧
    ¬LocalReach P a p u0 (sample j) (sample i)
  le_refl := fun _ => Relation.ReflTransGen.refl
  le_trans := fun _ _ _ hij hjk => hij.trans hjk
  le_antisymm := fun i j hij hji => hinj (local_reach_antisymm P a p u0 _ _ hij hji)
  lt_iff_le_not_ge := fun _ _ => Iff.rfl

def sampleEmbedding (sample : ι → LocalCarrier P a p u0) (hinj : Injective sample) :
    @OrderEmbedding ι (LocalCarrier P a p u0) (sampleOrder P a p u0 sample hinj).toPreorder.toLE
      (localOrder P a p u0).toPreorder.toLE where
  toFun := sample
  inj' := hinj
  map_rel_iff' := fun {i j} => Iff.rfl

/-- Every injective finite sample, including n=0, has exactly this induced
local order, with exact preservation AND reflection inside the patch. -/
theorem finite_induced_embedding (n : ℕ) (sample : Fin n → LocalCarrier P a p u0)
    (hinj : Injective sample) :
    ∃ Q : PartialOrder (Fin n),
      ∃ e : @OrderEmbedding (Fin n) (LocalCarrier P a p u0) Q.toPreorder.toLE
        (localOrder P a p u0).toPreorder.toLE,
        (∀ i,e i=sample i) ∧ ∀ i j,@LE.le _ Q.toPreorder.toLE i j ↔
          LocalReach P a p u0 (sample i) (sample j) :=
  ⟨sampleOrder P a p u0 sample hinj,sampleEmbedding P a p u0 sample hinj,
    (fun _ => rfl),fun _ _ => Iff.rfl⟩

end SixBirdsQGGR.Continuum.C2KerrNativeLocalOrders
end
