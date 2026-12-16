import SixBirdsQGGR.Continuum.KerrNativeSampling
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
P5662: original V2.C2.FAMILY, SOURCE ONLY, ZERO CHECKED CREDIT.
Two proposed groups: actual all-point robust timelike endpoint neighborhoods;
eventual distinct comparable sites of the SAME accepted native finite sampler.
No new cone/path/coverage hypothesis or target-existence typeclass is supplied.
The full Attached P, all chart pieces, both corner families and the entire
sphere are retained. Root alone owns compilation and axiom qualification.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function Metric IsManifold
open scoped Classical Topology Manifold ContDiff BigOperators

namespace SixBirdsQGGR.Continuum.C2KerrNativeTimelikeSampling
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAttachedMetric C2KerrAllChartLocalConnection
open C2KerrNativeEulerCoordinates (CoordinateModel)
open C2KerrAttachedGlobalOrientation (globalField globalField_timelike)
open C2KerrNativeLocalOrders

variable (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)

/-- Actual metric norm in the accepted inverse chart, defined even outside its
target so the good region can be an ordinary open subset of a vector space. -/
def coordinateNorm (u v : Coord) : ℝ := ∑ i : Fin 4,v i * lowering P a p u v i

/-- The actual future-orientation pairing, with the actual nearby global T. -/
def coordinateOrientation (u v : Coord) : ℝ :=
  ∑ i : Fin 4,v i * lowering P a p u (timeCoordinates P a p u) i

theorem coordinateNorm_continuousAt (u v : Coord)
    (hu : u∈(allChart P a p).target) :
    ContinuousAt (fun z : Coord × Coord => coordinateNorm P a p z.1 z.2) (u,v) := by
  have hL : ContinuousAt (fun z : Coord × Coord => lowering P a p z.1) (u,v) :=
    ContinuousAt.comp (f := (Prod.fst : Coord × Coord → Coord))
      (g := lowering P a p) (lowering_contDiffAt P a p u hu).continuousAt
      (continuousAt_fst : ContinuousAt (Prod.fst : Coord × Coord → Coord) (u,v))
  have hl : ContinuousAt (fun z : Coord × Coord => lowering P a p z.1 z.2) (u,v) :=
    hL.clm_apply (continuousAt_snd : ContinuousAt (Prod.snd : Coord × Coord → Coord) (u,v))
  apply tendsto_finset_sum
  intro i hi
  exact ((continuous_apply i).continuousAt.comp continuousAt_snd).mul
    ((continuous_apply i).continuousAt.comp hl)

theorem coordinateOrientation_continuousAt (u v : Coord)
    (hu : u∈(allChart P a p).target) :
    ContinuousAt (fun z : Coord × Coord => coordinateOrientation P a p z.1 z.2) (u,v) := by
  have hT : ContinuousAt (fun z : Coord × Coord => timeCoordinates P a p z.1) (u,v) :=
    (timeCoordinates_continuousAt P a p u hu).comp continuousAt_fst
  have hL : ContinuousAt (fun z : Coord × Coord => lowering P a p z.1) (u,v) :=
    ContinuousAt.comp (f := (Prod.fst : Coord × Coord → Coord))
      (g := lowering P a p) (lowering_contDiffAt P a p u hu).continuousAt
      (continuousAt_fst : ContinuousAt (Prod.fst : Coord × Coord → Coord) (u,v))
  have hl : ContinuousAt
      (fun z : Coord × Coord => lowering P a p z.1 (timeCoordinates P a p z.1)) (u,v) :=
    hL.clm_apply hT
  apply tendsto_finset_sum
  intro i hi
  exact ((continuous_apply i).continuousAt.comp continuousAt_snd).mul
    ((continuous_apply i).continuousAt.comp hl)

theorem coordinateNorm_return (u v : Coord) (hu : u∈(allChart P a p).target) :
    metric P (allParameter P a p u) (allDerivativeEquiv P a p u hu v)
      (allDerivativeEquiv P a p u hu v)=coordinateNorm P a p u v :=
  lowering_pairing P a p u hu v v

theorem coordinateOrientation_return (u v : Coord) (hu : u∈(allChart P a p).target) :
    metric P (allParameter P a p u) (allDerivativeEquiv P a p u hu v)
      (globalField P (allParameter P a p u))=coordinateOrientation P a p u v := by
  rw [←pushed_pulled P a p u hu (globalField P),lowering_pairing P a p u hu]
  rfl

/-- Interior is harmless: continuity below EARNS base membership. -/
def coneTube (u0 : Coord) : Set (Coord × Coord) :=
  interior {z | z.1∈coordinatePatch P a p u0 ∧
    coordinateNorm P a p z.1 z.2<0 ∧ coordinateOrientation P a p z.1 z.2<0}

theorem base_mem_coneTube (u0 : Coord) (hu0 : u0∈(allChart P a p).target) :
    (u0,timeCoordinates P a p u0)∈coneTube P a p u0 := by
  have hp := pushed_pulled P a p u0 hu0 (globalField P)
  change allDerivativeEquiv P a p u0 hu0 (timeCoordinates P a p u0)=
    globalField P (allParameter P a p u0) at hp
  have hn : coordinateNorm P a p u0 (timeCoordinates P a p u0)<0 := by
    rw [←coordinateNorm_return P a p u0 _ hu0,hp]
    exact globalField_timelike P _
  have ho : coordinateOrientation P a p u0 (timeCoordinates P a p u0)<0 := by
    rw [←coordinateOrientation_return P a p u0 _ hu0,hp]
    exact globalField_timelike P _
  apply mem_interior_iff_mem_nhds.mpr
  exact Filter.inter_mem
    (continuousAt_fst.preimage_mem_nhds
      ((show IsOpen (coordinatePatch P a p u0) from isOpen_interior).mem_nhds
        (base_mem_coordinatePatch P a p u0 hu0)))
    (Filter.inter_mem
      ((coordinateNorm_continuousAt P a p u0 _ hu0).preimage_mem_nhds
        (isOpen_Iio.mem_nhds hn))
      ((coordinateOrientation_continuousAt P a p u0 _ hu0).preimage_mem_nhds
        (isOpen_Iio.mem_nhds ho)))

/-- A good coordinate pair gives a true STRICT timelike, future native vector;
not merely a coordinate surrogate or a supplied cone witness. -/
theorem coneTube_native_return (u0 u v : Coord) (h : (u,v)∈coneTube P a p u0) :
    ∃ hu : u∈(allChart P a p).target,
      allParameter P a p u∈patch P a p u0 ∧
      Future P (allParameter P a p u) (allDerivativeEquiv P a p u hu v) ∧
      metric P (allParameter P a p u) (allDerivativeEquiv P a p u hu v)
        (allDerivativeEquiv P a p u hu v)<0 := by
  have hg := interior_subset h
  have hu : u∈(allChart P a p).target := (interior_subset hg.1).1
  have hn : metric P (allParameter P a p u) (allDerivativeEquiv P a p u hu v)
      (allDerivativeEquiv P a p u hu v)<0 := by
    rw [coordinateNorm_return P a p u v hu]
    exact hg.2.1
  have hne : allDerivativeEquiv P a p u hu v≠0 := by
    intro hz
    have hh : metricBilin P (allParameter P a p u)
        (allDerivativeEquiv P a p u hu v) (allDerivativeEquiv P a p u hu v)<0 := hn
    rw [hz] at hh
    have hh' : (0 : ℝ)<0 := by
      simpa (config := {congrConsts := false}) only [map_zero,LinearMap.zero_apply] using hh
    exact (lt_irrefl (0 : ℝ)) hh'
  refine ⟨hu,?_,⟨hne,hn.le,?_⟩,hn⟩
  · refine ⟨?_,?_⟩
    · simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).map_target hu
    · change allChart P a p (allParameter P a p u)∈coordinatePatch P a p u0
      have hi : allChart P a p (allParameter P a p u)=u := by
        simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).right_inv hu
      rw [hi]
      exact hg.1
  · rw [coordinateOrientation_return P a p u v hu]
    exact hg.2.2

/-- A line with endpoints x,y at -d,d and velocity (y-x)/(2d). -/
def lineVelocity (d : ℝ) (x y : Coord) : Coord := (2*d)⁻¹ • (y-x)
def line (d : ℝ) (x y : Coord) (t : ℝ) : Coord :=
  (1/2 : ℝ) • (x+y) + t • lineVelocity d x y

theorem line_endpoints (d : ℝ) (hd : d≠0) (x y : Coord) :
    line d x y (-d)=x ∧ line d x y d=y := by
  constructor <;> ext i <;>
    simp (config := {congrConsts := false}) only [line,lineVelocity,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;>
    field_simp [hd] <;> ring

theorem line_centered (d : ℝ) (hd : d≠0) (u v : Coord) (t : ℝ) :
    line d (u-d • v) (u+d • v) t=u+t • v ∧
      lineVelocity d (u-d • v) (u+d • v)=v := by
  constructor <;> ext i <;>
    simp (config := {congrConsts := false}) only [line,lineVelocity,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;>
    field_simp [hd] <;> ring

theorem line_hasDerivAt (d : ℝ) (x y : Coord) (t : ℝ) :
    HasDerivAt (line d x y) (lineVelocity d x y) t := by
  simpa (config := {congrConsts := false}) only [line,one_smul] using
    ((hasDerivAt_id t).smul_const (lineVelocity d x y)).const_add ((1/2 : ℝ) • (x+y))

/-- The compact time interval is essential: the resulting neighborhoods allow
EVERY endpoint pair and EVERY closed-interval time, including both ends. -/
theorem coordinate_endpoint_tube (u0 : Coord) (hu0 : u0∈(allChart P a p).target) :
    ∃ d : ℝ,0< d ∧ ∃ A B : Set Coord,
      IsOpen A ∧ IsOpen B ∧ A.Nonempty ∧ B.Nonempty ∧
      ∀ x∈A,∀ y∈B,∀ t∈Icc (-d) d,
        (line d x y t,lineVelocity d x y)∈coneTube P a p u0 := by
  let v := timeCoordinates P a p u0
  have hc : Continuous (fun t : ℝ => (u0+t • v,v)) := by fun_prop
  have hmem : (0 : ℝ)∈(fun t : ℝ => (u0+t • v,v)) ⁻¹' coneTube P a p u0 := by
    change (u0+(0 : ℝ) • v,v)∈coneTube P a p u0
    simpa (config := {congrConsts := false}) only [zero_smul,add_zero] using base_mem_coneTube P a p u0 hu0
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hc) 0 hmem
  let d := e/2
  have hd : 0< d := by dsimp [d]; positivity
  let x0 := u0-d • v
  let y0 := u0+d • v
  let W : Set ((Coord × Coord) × ℝ) :=
    {z | (line d z.1.1 z.1.2 z.2,lineVelocity d z.1.1 z.1.2)∈coneTube P a p u0}
  have hW : IsOpen W := by
    apply isOpen_interior.preimage
    dsimp only [line,lineVelocity]
    fun_prop
  have hbase : ({(x0,y0)} : Set (Coord × Coord)) ×ˢ Icc (-d) d ⊆ W := by
    rintro ⟨⟨x,y⟩,t⟩ ⟨hxy,ht⟩
    have hxy' : (x,y)=(x0,y0) := mem_singleton_iff.mp hxy
    have hx : x=x0 := congrArg Prod.fst hxy'
    have hy : y=y0 := congrArg Prod.snd hxy'
    subst x
    subst y
    change (line d (u0-d • v) (u0+d • v) t,
      lineVelocity d (u0-d • v) (u0+d • v))∈coneTube P a p u0
    rw [(line_centered d hd.ne' u0 v t).1,(line_centered d hd.ne' u0 v t).2]
    apply hball
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_lt]
    dsimp only [d] at ht ⊢
    constructor <;> linarith [ht.1,ht.2]
  obtain ⟨U,J,hU,hJ,hUbase,hJtime,hUJ⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hW hbase
  have hxy0 : (x0,y0)∈U := hUbase (mem_singleton _)
  obtain ⟨A,B,hA,hx0,hB,hy0,hAB⟩ := mem_nhds_prod_iff'.mp (hU.mem_nhds hxy0)
  refine ⟨d,hd,A,B,hA,hB,⟨x0,hx0⟩,⟨y0,hy0⟩,?_⟩
  intro x hx y hy t ht
  have huxy : (x,y)∈U := hAB ⟨hx,hy⟩
  have hjt : t∈J := hJtime ht
  exact hUJ (show ((x,y),t)∈U ×ˢ J from ⟨huxy,hjt⟩)

def nativeLine (d : ℝ) (x y : Coord) : ℝ → Attached P :=
  allParameter P a p ∘ line d x y

theorem nativeLine_actual_velocity (d : ℝ) (x y : Coord) (t : ℝ)
    (hu : line d x y t∈(allChart P a p).target) :
    mfderiv 𝓘(ℝ,ℝ) ProductModel (nativeLine P a p d x y) t 1=
      allDerivativeEquiv P a p (line d x y t) hu (lineVelocity d x y) := by
  have hp := (allParameter_analyticAt P a p (line d x y t) hu).mdifferentiableAt (by simp)
  have hl := (line_hasDerivAt d x y t).hasFDerivAt.hasMFDerivAt
  delta nativeLine
  rw [mfderiv_comp_apply t hp hl.mdifferentiableAt 1,hl.mfderiv]
  change mfderiv CoordinateModel ProductModel (allParameter P a p) (line d x y t)
    ((1 : ℝ) • lineVelocity d x y)=_
  rw [one_smul]
  rfl

/-- Genuine closed native-C1 strict-Future arc from the earned coordinate tube. -/
def tubeArc (u0 : Coord) (d : ℝ) (x y : Coord)
    (h : ∀ t∈Icc (-d) d,(line d x y t,lineVelocity d x y)∈coneTube P a p u0) :
    NativeArc P a p u0 (-d) d where
  curve := nativeLine P a p d x y
  regular := by
    intro t ht
    obtain ⟨hu,_,_,_⟩ := coneTube_native_return P a p u0 _ _ (h t ht)
    have hl : ContDiff ℝ 1 (line d x y) := by
      change ContDiff ℝ 1 (fun t : ℝ => (1/2 : ℝ) • (x+y) + t • lineVelocity d x y)
      fun_prop
    exact ((allParameter_analyticAt P a p _ hu).of_le (by simp)).comp t
      hl.contMDiff.contMDiffAt
  retained := by
    intro t ht
    exact (coneTube_native_return P a p u0 _ _ (h t ht)).choose_spec.1
  future := by
    intro t ht
    obtain ⟨hu,hpatch,hfuture,hstrict⟩ := coneTube_native_return P a p u0 _ _ (h t ht)
    change Future P (allParameter P a p (line d x y t))
      (mfderiv 𝓘(ℝ,ℝ) ProductModel (nativeLine P a p d x y) t 1)
    rw [nativeLine_actual_velocity P a p d x y t hu]
    exact hfuture

theorem tubeArc_strict_timelike (u0 : Coord) (d : ℝ) (x y : Coord)
    (h : ∀ t∈Icc (-d) d,(line d x y t,lineVelocity d x y)∈coneTube P a p u0)
    (t : ℝ) (ht : t∈Icc (-d) d) :
    metric P ((tubeArc P a p u0 d x y h).curve t)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel (tubeArc P a p u0 d x y h).curve t 1)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel (tubeArc P a p u0 d x y h).curve t 1)<0 := by
  obtain ⟨hu,hpatch,hfuture,hstrict⟩ := coneTube_native_return P a p u0 _ _ (h t ht)
  change metric P (nativeLine P a p d x y t)
    (mfderiv 𝓘(ℝ,ℝ) ProductModel (nativeLine P a p d x y) t 1)
    (mfderiv 𝓘(ℝ,ℝ) ProductModel (nativeLine P a p d x y) t 1)<0
  rw [nativeLine_actual_velocity P a p d x y t hu]
  exact hstrict

/-- Main group 1: actual nonempty open native endpoint sets inside EVERY
displayed base temporal patch; ALL endpoint pairs have a retained true arc. -/
theorem native_open_endpoint_arcs (u0 : Coord) (hu0 : u0∈(allChart P a p).target) :
    ∃ d : ℝ,0< d ∧ ∃ A B : Set (Attached P),
      IsOpen A ∧ IsOpen B ∧ A.Nonempty ∧ B.Nonempty ∧
      A⊆patch P a p u0 ∧ B⊆patch P a p u0 ∧
      ∀ x∈A,∀ y∈B,∃ arc : NativeArc P a p u0 (-d) d,
        arc.curve (-d)=x ∧ arc.curve d=y ∧
        (∀ t∈Icc (-d) d,metric P (arc.curve t)
          (mfderiv 𝓘(ℝ,ℝ) ProductModel arc.curve t 1)
          (mfderiv 𝓘(ℝ,ℝ) ProductModel arc.curve t 1)<0) ∧
        clock P a p u0 x< clock P a p u0 y := by
  obtain ⟨d,hd,A,B,hA,hB,⟨x0,hx0⟩,⟨y0,hy0⟩,hAB⟩ := coordinate_endpoint_tube P a p u0 hu0
  have htL : -d∈Icc (-d) d := ⟨le_rfl,by linarith⟩
  have htR : d∈Icc (-d) d := ⟨by linarith,le_rfl⟩
  have hAtarget : ∀ x∈A,x∈(allChart P a p).target := by
    intro x hx
    have h := (coneTube_native_return P a p u0 _ _ (hAB x hx y0 hy0 (-d) htL)).choose
    rwa [(line_endpoints d hd.ne' x y0).1] at h
  have hBtarget : ∀ y∈B,y∈(allChart P a p).target := by
    intro y hy
    have h := (coneTube_native_return P a p u0 _ _ (hAB x0 hx0 y hy d htR)).choose
    rwa [(line_endpoints d hd.ne' x0 y).2] at h
  let NA : Set (Attached P) := (allChart P a p).source ∩ (allChart P a p) ⁻¹' A
  let NB : Set (Attached P) := (allChart P a p).source ∩ (allChart P a p) ⁻¹' B
  have hAinv (x : Coord) (hx : x∈A) : allParameter P a p x∈NA := by
    have hu := hAtarget x hx
    refine ⟨?_,?_⟩
    · simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).map_target hu
    · change allChart P a p (allParameter P a p x)∈A
      have hi : allChart P a p (allParameter P a p x)=x := by
        simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).right_inv hu
      rwa [hi]
  have hBinv (y : Coord) (hy : y∈B) : allParameter P a p y∈NB := by
    have hu := hBtarget y hy
    refine ⟨?_,?_⟩
    · simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).map_target hu
    · change allChart P a p (allParameter P a p y)∈B
      have hi : allChart P a p (allParameter P a p y)=y := by
        simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).right_inv hu
      rwa [hi]
  have hleft (x : Attached P) (hx : x∈NA) :
      allParameter P a p (allChart P a p x)=x := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).left_inv hx.1
  have hright (y : Attached P) (hy : y∈NB) :
      allParameter P a p (allChart P a p y)=y := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).left_inv hy.1
  have hNA : NA⊆patch P a p u0 := by
    intro x hx
    have h := (coneTube_native_return P a p u0 _ _
      (hAB _ hx.2 y0 hy0 (-d) htL)).choose_spec.1
    rwa [(line_endpoints d hd.ne' _ y0).1,hleft x hx] at h
  have hNB : NB⊆patch P a p u0 := by
    intro y hy
    have h := (coneTube_native_return P a p u0 _ _
      (hAB x0 hx0 _ hy.2 d htR)).choose_spec.1
    rwa [(line_endpoints d hd.ne' x0 _).2,hright y hy] at h
  refine ⟨d,hd,NA,NB,(allChart P a p).isOpen_inter_preimage hA,
    (allChart P a p).isOpen_inter_preimage hB,⟨_,hAinv x0 hx0⟩,⟨_,hBinv y0 hy0⟩,
    hNA,hNB,?_⟩
  intro x hx y hy
  let arc := tubeArc P a p u0 d (allChart P a p x) (allChart P a p y)
    (hAB _ hx.2 _ hy.2)
  have hL : arc.curve (-d)=x := by
    change allParameter P a p (line d _ _ (-d))=x
    rw [(line_endpoints d hd.ne' _ _).1,hleft x hx]
  have hR : arc.curve d=y := by
    change allParameter P a p (line d _ _ d)=y
    rw [(line_endpoints d hd.ne' _ _).2,hright y hy]
  refine ⟨arc,hL,hR,tubeArc_strict_timelike P a p u0 d _ _ (hAB _ hx.2 _ hy.2),?_⟩
  simpa (config := {congrConsts := false}) only [hL,hR] using arc.clock_endpoints_lt (by linarith : -d< d)

/-- Exact ArcStep and intrinsic strict order return for every pair in earned
open endpoint neighborhoods, with distinctness earned from the actual clock. -/
theorem native_open_endpoint_reach (u0 : Coord) (hu0 : u0∈(allChart P a p).target) :
    ∃ A B : Set (Attached P),IsOpen A ∧ IsOpen B ∧ A.Nonempty ∧ B.Nonempty ∧
      A⊆patch P a p u0 ∧ B⊆patch P a p u0 ∧
      ∀ (x y : LocalCarrier P a p u0),x.val∈A → y.val∈B →
        ArcStep P a p u0 x y ∧ LocalReach P a p u0 x y ∧
        x≠y ∧ ¬LocalReach P a p u0 y x := by
  obtain ⟨d,hd,A,B,hA,hB,hAn,hBn,hAp,hBp,hpair⟩ := native_open_endpoint_arcs P a p u0 hu0
  refine ⟨A,B,hA,hB,hAn,hBn,hAp,hBp,?_⟩
  intro x y hx hy
  obtain ⟨arc,hL,hR,hstrict,hclock⟩ := hpair x.val hx y.val hy
  have hs : ArcStep P a p u0 x y := ⟨-d,d,by linarith,arc,hL,hR⟩
  refine ⟨hs,Relation.ReflTransGen.single hs,?_,?_⟩
  · intro heq
    exact hclock.ne (congrArg (fun z : LocalCarrier P a p u0 => clock P a p u0 z.val) heq)
  · intro hreverse
    exact (not_le_of_gt hclock) (local_reach_clock P a p u0 hreverse).1

/-- Main group 2: every sufficiently late stage of the SAME accepted finite
family has two distinct native indices, one genuine ArcStep and strict order.
No cell-volume positivity or all-stage assertion is made. -/
theorem eventually_distinct_comparable_patch_sites (u0 : Coord)
    (hu0 : u0∈(allChart P a p).target) :
    ∀ᶠ n in atTop,∃ i j : C2KerrNativeSampling.PatchSample P a p u0 n,
      i≠j ∧ ArcStep P a p u0 (C2KerrNativeSampling.patchSite P a p u0 n i)
        (C2KerrNativeSampling.patchSite P a p u0 n j) ∧
      LocalReach P a p u0 (C2KerrNativeSampling.patchSite P a p u0 n i)
        (C2KerrNativeSampling.patchSite P a p u0 n j) ∧
      @LT.lt _ (C2KerrNativeSampling.patchSampleOrder P a p u0 n).toPreorder.toLT i j := by
  letI : MetricSpace (Attached P) := C2KerrNativeSampling.auxiliaryMetric P
  obtain ⟨A,B,hA,hB,⟨x,hx⟩,⟨y,hy⟩,hAp,hBp,hpair⟩ :=
    native_open_endpoint_reach P a p u0 hu0
  obtain ⟨e,he,hAe⟩ := Metric.isOpen_iff.mp hA x hx
  obtain ⟨f,hf,hBf⟩ := Metric.isOpen_iff.mp hB y hy
  filter_upwards
    [C2KerrNativeSampling.every_patch_point_eventually_sampled P a p u0 ⟨x,hAp hx⟩ e he,
     C2KerrNativeSampling.every_patch_point_eventually_sampled P a p u0 ⟨y,hBp hy⟩ f hf]
    with n hn hm
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj⟩ := hm
  have hiA : (C2KerrNativeSampling.patchSite P a p u0 n i).val∈A := by
    apply hAe
    change dist (C2KerrNativeSampling.site P n i.val) x< e
    simpa (config := {congrConsts := false}) only [dist_comm] using hi
  have hjB : (C2KerrNativeSampling.patchSite P a p u0 n j).val∈B := by
    apply hBf
    change dist (C2KerrNativeSampling.site P n j.val) y< f
    simpa (config := {congrConsts := false}) only [dist_comm] using hj
  obtain ⟨hs,hr,hne,hnr⟩ := hpair _ _ hiA hjB
  refine ⟨i,j,?_,hs,hr,?_⟩
  · intro hij
    exact hne (congrArg (C2KerrNativeSampling.patchSite P a p u0 n) hij)
  · exact ⟨hr,hnr⟩

/-- No actual native point is discarded to obtain causal nonvacuity. -/
theorem all_point_eventually_distinct_comparable_sites (z : Attached P) :
    ∃ a : Piece,∃ p : Sphere,∃ u0 : Coord,
      u0∈(allChart P a p).target ∧ z∈patch P a p u0 ∧
      ∀ᶠ n in atTop,∃ i j : C2KerrNativeSampling.PatchSample P a p u0 n,
        i≠j ∧ LocalReach P a p u0 (C2KerrNativeSampling.patchSite P a p u0 n i)
          (C2KerrNativeSampling.patchSite P a p u0 n j) ∧
        @LT.lt _ (C2KerrNativeSampling.patchSampleOrder P a p u0 n).toPreorder.toLT i j := by
  obtain ⟨a,p,u0,hu0,hz⟩ := all_point_parameter_cover P z
  refine ⟨a,p,u0,hu0,?_,?_⟩
  · rw [←hz]
    exact base_mem_patch P a p u0 hu0
  · filter_upwards [eventually_distinct_comparable_patch_sites P a p u0 hu0] with n hn
    obtain ⟨i,j,hij,hs,hr,hlt⟩ := hn
    exact ⟨i,j,hij,hr,hlt⟩

end SixBirdsQGGR.Continuum.C2KerrNativeTimelikeSampling
end
