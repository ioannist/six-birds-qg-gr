import SixBirdsQGGR.Continuum.KerrNativeTimelikeSampling
import SixBirdsQGGR.Continuum.KerrNativeRegionMass
import SixBirdsQGGR.Continuum.AffineLineNull
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Measure

/-!
P5925 / original V2.C2.CONSUMPTION. SOURCE ONLY; ROOT owns all compiler,
integration, provider and axiom checks. Imported canonical native modules are
accepted by their exact receipts; their old SOURCE ONLY headers are historical.

Actual return in this file: strict two-ended thickening of the JOINT closure
of the original finite NativeArc/LocalReach endpoint relation, and local
one-point-per-joint-timelike-line frontier exclusion. No theorem here claims
the original causal relation is open. No nullity, kernel/capacity limit,
push-up law, or geodesic regularity is supplied as a premise or a structure.
The pure affine-line nullity law is the distinct P5929 source dependency.
This source composes it with actual chart densities and native product volume.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function Metric IsManifold MeasureTheory
open scoped Classical Topology Manifold ContDiff BigOperators ENNReal symmDiff

namespace SixBirdsQGGR.Continuum.C2KerrNativeCausalBoundary
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAttachedMetric C2KerrAllChartLocalConnection
open C2KerrAttachedGlobalOrientation (globalField globalField_timelike)
open C2KerrNativeLocalOrders C2KerrNativeTimelikeSampling

variable (P : Parameters) (a : Piece) (p : Sphere) (u0 : Coord)

/-- The original local carrier, through the literal inverse true chart. -/
def coordinateCarrier (u : Coord) (hu : u ∈ coordinatePatch P a p u0) :
    LocalCarrier P a p u0 := by
  have ht : u ∈ (allChart P a p).target := (interior_subset hu).1
  refine ⟨allParameter P a p u, ?_, ?_⟩
  · simpa (config := {congrConsts := false}) only [allChart_inverse] using
      (allChart P a p).map_target ht
  · change allChart P a p (allParameter P a p u) ∈ coordinatePatch P a p u0
    have hi : allChart P a p (allParameter P a p u) = u := by
      simpa (config := {congrConsts := false}) only [allChart_inverse] using
        (allChart P a p).right_inv ht
    rwa [hi]

/-- JOINT endpoint relation in the base chart's open coordinate patch.
The only alphabet is finite reflexive/transitive composition of the original
closed native-C1 nonzero future-causal arcs retained in this SAME base patch. -/
def joint : Set (Coord × Coord) :=
  {z | ∃ hx : z.1 ∈ coordinatePatch P a p u0,
    ∃ hy : z.2 ∈ coordinatePatch P a p u0,
    LocalReach P a p u0 (coordinateCarrier P a p u0 z.1 hx)
      (coordinateCarrier P a p u0 z.2 hy)}

theorem joint_refl (x : Coord) (hx : x ∈ coordinatePatch P a p u0) :
    (x,x) ∈ joint P a p u0 :=
  ⟨hx,hx,Relation.ReflTransGen.refl⟩

theorem joint_trans {x y z : Coord} (hxy : (x,y) ∈ joint P a p u0)
    (hyz : (y,z) ∈ joint P a p u0) : (x,z) ∈ joint P a p u0 := by
  obtain ⟨hx,hy,hxy⟩ := hxy
  obtain ⟨hy',hz,hyz⟩ := hyz
  exact ⟨hx,hz,hxy.trans hyz⟩

/-- The actual globally oriented timelike direction is good at EVERY point
of the fixed base patch, rather than only at the displayed base center. -/
theorem point_mem_coneTube (x : Coord)
    (hx : x ∈ coordinatePatch P a p u0) :
    (x,timeCoordinates P a p x) ∈ coneTube P a p u0 := by
  have ht : x ∈ (allChart P a p).target := (interior_subset hx).1
  have hp := pushed_pulled P a p x ht (globalField P)
  change allDerivativeEquiv P a p x ht (timeCoordinates P a p x) =
    globalField P (allParameter P a p x) at hp
  have hn : coordinateNorm P a p x (timeCoordinates P a p x) < 0 := by
    rw [← coordinateNorm_return P a p x _ ht,hp]
    exact globalField_timelike P _
  have ho : coordinateOrientation P a p x (timeCoordinates P a p x) < 0 := by
    rw [← coordinateOrientation_return P a p x _ ht,hp]
    exact globalField_timelike P _
  apply mem_interior_iff_mem_nhds.mpr
  have hfst : ContinuousAt (fun z : Coord × Coord => z.1)
      (x,timeCoordinates P a p x) := continuous_fst.continuousAt
  exact Filter.inter_mem
    (hfst.preimage_mem_nhds ((isOpen_interior : IsOpen (coordinatePatch P a p u0)).mem_nhds hx))
    (Filter.inter_mem
      ((coordinateNorm_continuousAt P a p x _ ht).preimage_mem_nhds
        (isOpen_Iio.mem_nhds hn))
      ((coordinateOrientation_continuousAt P a p x _ ht).preimage_mem_nhds
        (isOpen_Iio.mem_nhds ho)))

/-- EARN a constant native-future direction on a convex coordinate ball.
It is frozen at x and need not equal the field at neighboring points. -/
theorem exists_constant_cone_ball (x : Coord)
    (hx : x ∈ coordinatePatch P a p u0) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ ball x r,
      (w,timeCoordinates P a p x) ∈ coneTube P a p u0 := by
  have hc : Continuous (fun w : Coord => (w,timeCoordinates P a p x)) := by fun_prop
  have ho : IsOpen ((fun w : Coord => (w,timeCoordinates P a p x)) ⁻¹'
      coneTube P a p u0) := isOpen_interior.preimage hc
  exact Metric.isOpen_iff.mp ho x (point_mem_coneTube P a p u0 x hx)

theorem timeCoordinates_ne_zero (x : Coord)
    (hx : x ∈ coordinatePatch P a p u0) : timeCoordinates P a p x ≠ 0 := by
  have hn := (interior_subset (point_mem_coneTube P a p u0 x hx)).2.1
  intro hz
  have hzero : coordinateNorm P a p x (0 : Coord) = 0 := by
    change (∑ i : Fin 4, (0 : Coord) i * lowering P a p x (0 : Coord) i) = 0
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  rw [hz,hzero] at hn
  exact (lt_irrefl (0 : ℝ)) hn

/-- A genuine tube line gives one literal ArcStep in the original base patch. -/
theorem tube_line_joint (d : ℝ) (hd : 0 < d) (x y : Coord)
    (h : ∀ t ∈ Icc (-d) d,
      (line d x y t,lineVelocity d x y) ∈ coneTube P a p u0) :
    (x,y) ∈ joint P a p u0 := by
  have htL : -d ∈ Icc (-d) d := ⟨le_rfl,by linarith⟩
  have htR : d ∈ Icc (-d) d := ⟨by linarith,le_rfl⟩
  have hx : x ∈ coordinatePatch P a p u0 := by
    have hh := (interior_subset (h (-d) htL)).1
    rwa [(line_endpoints d hd.ne' x y).1] at hh
  have hy : y ∈ coordinatePatch P a p u0 := by
    have hh := (interior_subset (h d htR)).1
    rwa [(line_endpoints d hd.ne' x y).2] at hh
  refine ⟨hx,hy,Relation.ReflTransGen.single ?_⟩
  refine ⟨-d,d,by linarith,tubeArc P a p u0 d x y h,?_,?_⟩
  · change allParameter P a p (line d x y (-d)) = allParameter P a p x
    rw [(line_endpoints d hd.ne' x y).1]
  · change allParameter P a p (line d x y d) = allParameter P a p y
    rw [(line_endpoints d hd.ne' x y).2]

/-- Robustness at the SPECIFIED endpoint pair, including both endpoints of
the closed interval; no unspecified nonempty neighborhoods are substituted. -/
theorem robust_tube_line_joint (d : ℝ) (hd : 0 < d) (x y : Coord)
    (h : ∀ t ∈ Icc (-d) d,
      (line d x y t,lineVelocity d x y) ∈ coneTube P a p u0) :
    ∃ A B : Set Coord, IsOpen A ∧ IsOpen B ∧ x ∈ A ∧ y ∈ B ∧
      ∀ x' ∈ A, ∀ y' ∈ B, (x',y') ∈ joint P a p u0 := by
  let W : Set ((Coord × Coord) × ℝ) :=
    {z | (line d z.1.1 z.1.2 z.2,lineVelocity d z.1.1 z.1.2) ∈
      coneTube P a p u0}
  have hW : IsOpen W := by
    apply isOpen_interior.preimage
    dsimp only [line,lineVelocity]
    fun_prop
  have hbase : ({(x,y)} : Set (Coord × Coord)) ×ˢ Icc (-d) d ⊆ W := by
    rintro ⟨q,t⟩ ⟨hq,ht⟩
    have he : q = (x,y) := mem_singleton_iff.mp hq
    subst q
    exact h t ht
  obtain ⟨U,J,hU,hJ,hUbase,hJtime,hUJ⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hW hbase
  obtain ⟨A,B,hA,hx,hB,hy,hAB⟩ :=
    mem_nhds_prod_iff'.mp (hU.mem_nhds (hUbase (mem_singleton _)))
  refine ⟨A,B,hA,hB,hx,hy,?_⟩
  intro x' hx' y' hy'
  apply tube_line_joint P a p u0 d hd x' y'
  intro t ht
  have hJt : t ∈ J := hJtime ht
  exact hUJ (show ((x',y'),t) ∈ U ×ˢ J from ⟨hAB ⟨hx',hy'⟩,hJt⟩)

/-- Closure is thickened at BOTH ends. The approximating reachable pair is
chosen in a product of open middle neighborhoods. Literal LocalReach paths
are concatenated, and an open OUTER product proves interior membership. -/
theorem closure_sandwich (x y x' y' : Coord)
    (hxy : (x,y) ∈ closure (joint P a p u0))
    (d e : ℝ) (hd : 0 < d) (he : 0 < e)
    (hleft : ∀ t ∈ Icc (-d) d,
      (line d x' x t,lineVelocity d x' x) ∈ coneTube P a p u0)
    (hright : ∀ t ∈ Icc (-e) e,
      (line e y y' t,lineVelocity e y y') ∈ coneTube P a p u0) :
    (x',y') ∈ interior (joint P a p u0) := by
  obtain ⟨A,B,hA,hB,hx',hx,hAB⟩ :=
    robust_tube_line_joint P a p u0 d hd x' x hleft
  obtain ⟨C,D,hC,hD,hy,hy',hCD⟩ :=
    robust_tube_line_joint P a p u0 e he y y' hright
  obtain ⟨⟨v,w⟩,hvw,hreach⟩ :=
    mem_closure_iff.mp hxy (B ×ˢ C) (hB.prod hC) ⟨hx,hy⟩
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset ((hA.prod hD).mem_nhds ⟨hx',hy'⟩)
  rintro ⟨v',w'⟩ ⟨hv',hw'⟩
  exact joint_trans P a p u0
    (joint_trans P a p u0 (hAB v' hv' v hvw.1) hreach)
    (hCD w hvw.2 w' hw')

theorem line_eq_lineMap (d : ℝ) (hd : d ≠ 0) (x y : Coord) (t : ℝ) :
    line d x y t = AffineMap.lineMap x y ((t+d)/(2*d)) := by
  ext i
  simp (config := {congrConsts := false}) only [line,lineVelocity,AffineMap.lineMap_apply_module,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [hd]
  ring

/-- Convexity and the earned constant cone produce the retained ACTUAL
straight arc tube; there is no assumed timelike-translation/push-up law. -/
theorem convex_fixed_direction_tube (V : Set Coord) (hV : Convex ℝ V)
    (v : Coord) (hcone : ∀ w ∈ V, (w,v) ∈ coneTube P a p u0)
    (d : ℝ) (hd : 0 < d) (x y : Coord) (hx : x ∈ V) (hy : y ∈ V)
    (hvel : lineVelocity d x y = v) :
    ∀ t ∈ Icc (-d) d,
      (line d x y t,lineVelocity d x y) ∈ coneTube P a p u0 := by
  intro t ht
  rw [hvel]
  apply hcone
  rw [line_eq_lineMap d hd.ne' x y t]
  apply hV.lineMap_mem hx hy
  constructor
  · exact div_nonneg (by linarith [ht.1]) (by positivity)
  · apply (div_le_one (by positivity : 0 < 2*d)).mpr
    linarith [ht.2]

theorem backward_velocity (t : ℝ) (ht : t ≠ 0) (x v : Coord) :
    lineVelocity (t/2) (x-t • v) x = v := by
  ext i
  simp (config := {congrConsts := false}) only [lineVelocity,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [ht]
  ring

theorem forward_velocity (t : ℝ) (ht : t ≠ 0) (x v : Coord) :
    lineVelocity (t/2) x (x+t • v) = v := by
  ext i
  simp (config := {congrConsts := false}) only [lineVelocity,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [ht]
  ring

/-- Explicit joint 8D shift, past at the source and future at the target. -/
def shift (vx vy : Coord) (z : Coord × Coord) (t : ℝ) : Coord × Coord :=
  (z.1-t • vx,z.2+t • vy)

theorem shift_add (vx vy : Coord) (z : Coord × Coord) (s t : ℝ) :
    shift vx vy (shift vx vy z s) t = shift vx vy z (s+t) := by
  apply Prod.ext <;> ext i <;>
    simp (config := {congrConsts := false}) only [shift,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring

/-- Actual closure gain for ANY earned constant-cone convex neighborhoods.
The only extra inputs describe primitive coordinate containment. -/
theorem closure_strict_thickening (V W : Set Coord)
    (hV : Convex ℝ V) (hW : Convex ℝ W) (vx vy : Coord)
    (hVcone : ∀ w ∈ V, (w,vx) ∈ coneTube P a p u0)
    (hWcone : ∀ w ∈ W, (w,vy) ∈ coneTube P a p u0)
    (z : Coord × Coord) (hz : z ∈ closure (joint P a p u0))
    (t : ℝ) (ht : 0 < t) (hzin : z ∈ V ×ˢ W)
    (hshift : shift vx vy z t ∈ V ×ˢ W) :
    shift vx vy z t ∈ interior (joint P a p u0) := by
  apply closure_sandwich P a p u0 z.1 z.2 (z.1-t • vx) (z.2+t • vy)
    hz (t/2) (t/2) (by positivity) (by positivity)
  · exact convex_fixed_direction_tube P a p u0 V hV vx hVcone
      (t/2) (by positivity) _ _ hshift.1 hzin.1
      (backward_velocity t ht.ne' z.1 vx)
  · exact convex_fixed_direction_tube P a p u0 W hW vy hWcone
      (t/2) (by positivity) _ _ hzin.2 hshift.2
      (forward_velocity t ht.ne' z.2 vy)

/-- UNCONDITIONAL native applicability: every pair of actual endpoints in
the base patch earns positive convex neighborhoods and two frozen directions,
and every positive joint shift staying in those neighborhoods strictly
thickens closure to interior. This is not an assumed endpoint law. -/
theorem native_joint_closure_strict_thickening (x y : Coord)
    (hx : x ∈ coordinatePatch P a p u0) (hy : y ∈ coordinatePatch P a p u0) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧
      ∀ z ∈ closure (joint P a p u0), ∀ t : ℝ, 0 < t →
        z ∈ ball x r ×ˢ ball y s →
        shift (timeCoordinates P a p x) (timeCoordinates P a p y) z t ∈
          ball x r ×ˢ ball y s →
        shift (timeCoordinates P a p x) (timeCoordinates P a p y) z t ∈
          interior (joint P a p u0) := by
  obtain ⟨r,hr,hconeX⟩ := exists_constant_cone_ball P a p u0 x hx
  obtain ⟨s,hs,hconeY⟩ := exists_constant_cone_ball P a p u0 y hy
  refine ⟨r,s,hr,hs,?_⟩
  intro z hz t ht hzin hshift
  exact closure_strict_thickening P a p u0 _ _ (convex_ball x r)
    (convex_ball y s) _ _ hconeX hconeY z hz t ht hzin hshift

/-- At most one JOINT frontier point on every line in the joint direction.
The line base q is arbitrary; the neighborhoods/directions are fixed first. -/
theorem native_joint_frontier_local_line_unique (x y : Coord)
    (hx : x ∈ coordinatePatch P a p u0) (hy : y ∈ coordinatePatch P a p u0) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ ∀ q : Coord × Coord,
      {t : ℝ | shift (timeCoordinates P a p x) (timeCoordinates P a p y) q t ∈
        (frontier (joint P a p u0) ∩ (ball x r ×ˢ ball y s))}.Subsingleton := by
  obtain ⟨r,s,hr,hs,hthick⟩ := native_joint_closure_strict_thickening P a p u0 x y hx hy
  refine ⟨r,s,hr,hs,?_⟩
  intro q t ht u hu
  have no_lt : ∀ t u : ℝ,
      shift (timeCoordinates P a p x) (timeCoordinates P a p y) q t ∈
        frontier (joint P a p u0) ∩ (ball x r ×ˢ ball y s) →
      shift (timeCoordinates P a p x) (timeCoordinates P a p y) q u ∈
        frontier (joint P a p u0) ∩ (ball x r ×ˢ ball y s) → ¬ t < u := by
    intro t u ht hu htu
    have hshift :
        shift (timeCoordinates P a p x) (timeCoordinates P a p y)
          (shift (timeCoordinates P a p x) (timeCoordinates P a p y) q t) (u-t) =
          shift (timeCoordinates P a p x) (timeCoordinates P a p y) q u := by
      rw [shift_add]
      congr 1
      ring
    have hi := hthick _ (frontier_subset_closure ht.1) (u-t) (sub_pos.mpr htu)
      ht.2 (hshift.symm ▸ hu.2)
    rw [hshift] at hi
    exact (show shift (timeCoordinates P a p x) (timeCoordinates P a p y) q u ∉
      interior (joint P a p u0) from hu.1.2) hi
  exact le_antisymm (le_of_not_gt (no_lt u t hu ht)) (le_of_not_gt (no_lt t u ht hu))

/-- Coordinate boundary only INSIDE the actual base patch. Patch-boundary
points outside this open domain are deliberately not silently discarded. -/
def coordinateBoundary : Set (Coord × Coord) :=
  frontier (joint P a p u0) ∩
    (coordinatePatch P a p u0 ×ˢ coordinatePatch P a p u0)

/-- Genuine product-Lebesgue nullity; second countability assembles the
earned local neighborhoods. P5929 supplies pure Mathlib shear/Fubini only. -/
theorem coordinate_joint_frontier_null :
    ((volume : Measure Coord).prod volume) (coordinateBoundary P a p u0) = 0 := by
  apply measure_null_of_locally_null
  rintro ⟨x,y⟩ hz
  obtain ⟨r,s,hr,hs,hline⟩ :=
    native_joint_frontier_local_line_unique P a p u0 x y hz.2.1 hz.2.2
  let U : Set (Coord × Coord) := ball x r ×ˢ ball y s
  have hnull : ((volume : Measure Coord).prod volume)
      (frontier (joint P a p u0) ∩ U) = 0 := by
    apply C2AffineLineNull.measure_zero_of_line_subsingleton
      ((volume : Measure Coord).prod volume)
      (isClosed_frontier.measurableSet.inter (isOpen_ball.prod isOpen_ball).measurableSet)
      (-timeCoordinates P a p x,timeCoordinates P a p y)
    intro q
    have heq : {t : ℝ | q+t • (-timeCoordinates P a p x,timeCoordinates P a p y) ∈
        frontier (joint P a p u0) ∩ U} =
        {t : ℝ | shift (timeCoordinates P a p x) (timeCoordinates P a p y) q t ∈
          frontier (joint P a p u0) ∩ U} := by
      ext t
      change (q.1+t • (-timeCoordinates P a p x),q.2+t • timeCoordinates P a p y) ∈
        (frontier (joint P a p u0) ∩ U) ↔
        shift (timeCoordinates P a p x) (timeCoordinates P a p y) q t ∈
          (frontier (joint P a p u0) ∩ U)
      simp (config := {congrConsts := false}) only [smul_neg,← sub_eq_add_neg,shift]
    rw [heq]
    exact hline q
  refine ⟨coordinateBoundary P a p u0 ∩ U,
    inter_mem_nhdsWithin _ ((isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_self hr,mem_ball_self hs⟩),?_⟩
  apply measure_mono_null _ hnull
  exact fun z hz => ⟨hz.1.1,hz.2⟩

open C2KerrNativeGlobalMeasure

local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩

/-- The ORIGINAL joint native endpoint relation, as an ambient set.
Only endpoint membership in the fixed base patch is required; every arc of
the finite joining protocol is still retained in that patch by LocalReach. -/
def nativeJoint : Set (Attached P × Attached P) :=
  {z | ∃ hx : z.1 ∈ patch P a p u0, ∃ hy : z.2 ∈ patch P a p u0,
    LocalReach P a p u0 ⟨z.1,hx⟩ ⟨z.2,hy⟩}

theorem parameter_mem_patch_iff (u : Coord) (hu : u ∈ (allChart P a p).target) :
    allParameter P a p u ∈ patch P a p u0 ↔ u ∈ coordinatePatch P a p u0 := by
  have hi : allChart P a p (allParameter P a p u) = u := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using
      (allChart P a p).right_inv hu
  constructor
  · intro h
    have hh : allChart P a p (allParameter P a p u) ∈ coordinatePatch P a p u0 := h.2
    rwa [hi] at hh
  · intro h
    exact (coordinateCarrier P a p u0 u h).property

theorem joint_iff_nativeJoint (x y : Coord)
    (hx : x ∈ (allChart P a p).target) (hy : y ∈ (allChart P a p).target) :
    (x,y) ∈ joint P a p u0 ↔
      (allParameter P a p x,allParameter P a p y) ∈ nativeJoint P a p u0 := by
  constructor
  · rintro ⟨hpx,hpy,hreach⟩
    exact ⟨(coordinateCarrier P a p u0 x hpx).property,
      (coordinateCarrier P a p u0 y hpy).property,hreach⟩
  · rintro ⟨hpx,hpy,hreach⟩
    exact ⟨(parameter_mem_patch_iff P a p u0 x hx).mp hpx,
      (parameter_mem_patch_iff P a p u0 y hy).mp hpy,hreach⟩

def parameterPair : ChartTarget P a p × ChartTarget P a p → Attached P × Attached P :=
  Prod.map (parameterMap P a p) (parameterMap P a p)

def coordinatePair : ChartTarget P a p × ChartTarget P a p → Coord × Coord :=
  Prod.map Subtype.val Subtype.val

theorem parameterPair_preimage_joint :
    parameterPair P a p ⁻¹' nativeJoint P a p u0 =
      coordinatePair P a p ⁻¹' joint P a p u0 := by
  ext z
  simpa (config := {congrConsts := false}) only [parameterPair,coordinatePair,Prod.map_apply,mem_preimage,
    parameterMap_native] using
    (joint_iff_nativeJoint P a p u0 z.1.val z.2.val z.1.property z.2.property).symm

/-- Frontier means the JOINT ambient frontier. The two actual open embeddings
transport it through true target subtypes, avoiding a total partial-chart map. -/
theorem parameterPair_preimage_frontier :
    parameterPair P a p ⁻¹' frontier (nativeJoint P a p u0) =
      coordinatePair P a p ⁻¹' frontier (joint P a p u0) := by
  have hF := (parameterMap_openEmbedding P a p).prodMap
    (parameterMap_openEmbedding P a p)
  have hG := (allChart P a p).open_target.isOpenEmbedding_subtypeVal.prodMap
    (allChart P a p).open_target.isOpenEmbedding_subtypeVal
  calc
    parameterPair P a p ⁻¹' frontier (nativeJoint P a p u0) =
        frontier (parameterPair P a p ⁻¹' nativeJoint P a p u0) :=
      hF.isOpenMap.preimage_frontier_eq_frontier_preimage hF.continuous _
    _ = frontier (coordinatePair P a p ⁻¹' joint P a p u0) := by
      rw [parameterPair_preimage_joint]
    _ = coordinatePair P a p ⁻¹' frontier (joint P a p u0) :=
      (hG.isOpenMap.preimage_frontier_eq_frontier_preimage hG.continuous _).symm

/-- Original chart-source measure restricted by a native endpoint set. -/
def endpointMeasure (K : Set (Attached P)) : Measure (ChartTarget P a p) :=
  (sourceMeasure P a p).restrict (parameterMap P a p ⁻¹' K)

theorem endpointMeasure_native_map (K : Set (Attached P)) (hK : MeasurableSet K)
    (hsub : K ⊆ (allChart P a p).source) :
    (endpointMeasure P a p K).map (parameterMap P a p) =
      (nativeVolume P).restrict K := by
  rw [endpointMeasure,← Measure.restrict_map
    (parameterMap_measurableEmbedding P a p).measurable hK]
  change (localMeasure P a p).restrict K = _
  rw [← nativeVolume_restrict,Measure.restrict_restrict_of_subset hsub]

/-- Absolute continuity is earned from the literal determinant density.
No uniform density bound, target nullity or metric properness is an input. -/
theorem endpointMeasure_coordinate_ac (K : Set (Attached P)) :
    (endpointMeasure P a p K).map (Subtype.val : ChartTarget P a p → Coord) ≪
      (volume : Measure Coord) := by
  have hle : (endpointMeasure P a p K).map (Subtype.val : ChartTarget P a p → Coord) ≤
      C2KerrNativeDensityTransport.coordinateMeasure P a p := by
    calc
      _ ≤ (sourceMeasure P a p).map (Subtype.val : ChartTarget P a p → Coord) :=
        Measure.map_mono Measure.restrict_le_self measurable_subtype_coe
      _ = (C2KerrNativeDensityTransport.coordinateMeasure P a p).restrict
          (allChart P a p).target :=
        map_comap_subtype_coe (allChart P a p).open_target.measurableSet _
      _ ≤ _ := Measure.restrict_le_self
  exact hle.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

theorem endpointMeasure_finite (K : Set (Attached P)) (hK : IsCompact K)
    (hsub : K ⊆ (allChart P a p).source) : IsFiniteMeasure (endpointMeasure P a p K) := by
  letI : IsFiniteMeasure ((nativeVolume P).restrict K) :=
    ⟨by simpa (config := {congrConsts := false}) only [Measure.restrict_apply_univ] using
      C2KerrNativeSampling.nativeVolume_compact_finite P hK⟩
  haveI : IsFiniteMeasure ((endpointMeasure P a p K).map (parameterMap P a p)) := by
    rw [endpointMeasure_native_map P a p K hK.measurableSet hsub]
    infer_instance
  exact Measure.isFiniteMeasure_of_map
    (parameterMap_measurableEmbedding P a p).measurable.aemeasurable

/-- TARGET: the original ambient JOINT LocalReach frontier has zero actual
native product volume on EVERY compact pair of endpoint sets inside the
fixed base patch. K,L may differ and may be empty. All physical P, chart
pieces/sphere centers/base patches are quantified; no desired nullity field.
This remains SOURCE ONLY until ROOT compiles it AND its P5929 dependency. -/
theorem native_joint_frontier_compact_null (K L : Set (Attached P))
    (hK : IsCompact K) (hL : IsCompact L)
    (hKp : K ⊆ patch P a p u0) (hLp : L ⊆ patch P a p u0) :
    ((nativeVolume P).prod (nativeVolume P))
      (frontier (nativeJoint P a p u0) ∩ (K ×ˢ L)) = 0 := by
  have hKs : K ⊆ (allChart P a p).source := fun x hx => (hKp hx).1
  have hLs : L ⊆ (allChart P a p).source := fun x hx => (hLp hx).1
  let μ := endpointMeasure P a p K
  let ν := endpointMeasure P a p L
  letI : IsFiniteMeasure μ := endpointMeasure_finite P a p K hK hKs
  letI : IsFiniteMeasure ν := endpointMeasure_finite P a p L hL hLs
  have hGmeas : Measurable (coordinatePair P a p) :=
    measurable_subtype_coe.prodMap measurable_subtype_coe
  have hFmeas : Measurable (parameterPair P a p) :=
    (parameterMap_measurableEmbedding P a p).measurable.prodMap
      (parameterMap_measurableEmbedding P a p).measurable
  have hcoordMeas : MeasurableSet (coordinateBoundary P a p u0) :=
    isClosed_frontier.measurableSet.inter (isOpen_interior.prod isOpen_interior).measurableSet
  have hac : ((μ.prod ν).map (coordinatePair P a p)) ≪
      ((volume : Measure Coord).prod volume) := by
    change Measure.map (Prod.map
      (Subtype.val : ChartTarget P a p → Coord) (Subtype.val : ChartTarget P a p → Coord))
      (μ.prod ν) ≪ (volume : Measure Coord).prod volume
    rw [← Measure.map_prod_map μ ν measurable_subtype_coe measurable_subtype_coe]
    exact (endpointMeasure_coordinate_ac P a p K).prod
      (endpointMeasure_coordinate_ac P a p L)
  have hpreNull : (μ.prod ν)
      (coordinatePair P a p ⁻¹' coordinateBoundary P a p u0) = 0 := by
    rw [← Measure.map_apply hGmeas hcoordMeas]
    exact hac (coordinate_joint_frontier_null P a p u0)
  have hsub : parameterPair P a p ⁻¹'
      (frontier (nativeJoint P a p u0) ∩ (K ×ˢ L)) ⊆
        coordinatePair P a p ⁻¹' coordinateBoundary P a p u0 := by
    intro z hz
    refine ⟨?_,?_,?_⟩
    · exact (Set.ext_iff.mp (parameterPair_preimage_frontier P a p u0) z).mp hz.1
    · apply (parameter_mem_patch_iff P a p u0 z.1.val z.1.property).mp
      simpa (config := {congrConsts := false}) only [parameterMap_native] using hKp hz.2.1
    · apply (parameter_mem_patch_iff P a p u0 z.2.val z.2.property).mp
      simpa (config := {congrConsts := false}) only [parameterMap_native] using hLp hz.2.2
  have hnull := measure_mono_null hsub hpreNull
  have hmap : (μ.prod ν).map (parameterPair P a p) =
      ((nativeVolume P).prod (nativeVolume P)).restrict (K ×ˢ L) := by
    change Measure.map (Prod.map (parameterMap P a p) (parameterMap P a p))
      (μ.prod ν) = ((nativeVolume P).prod (nativeVolume P)).restrict (K ×ˢ L)
    rw [← Measure.map_prod_map μ ν
      (parameterMap_measurableEmbedding P a p).measurable
      (parameterMap_measurableEmbedding P a p).measurable,
      endpointMeasure_native_map P a p K hK.measurableSet hKs,
      endpointMeasure_native_map P a p L hL.measurableSet hLs,
      Measure.prod_restrict]
  have hmeas : MeasurableSet
      (frontier (nativeJoint P a p u0) ∩ (K ×ˢ L)) :=
    isClosed_frontier.measurableSet.inter (hK.measurableSet.prod hL.measurableSet)
  rw [← Measure.map_apply hFmeas hmeas,hmap] at hnull
  simpa (config := {congrConsts := false}) only [Measure.restrict_apply hmeas,inter_assoc,inter_self] using hnull

open C2KerrNativeSampling C2KerrNativeCellQuantum
local instance targetMetric : MetricSpace (Attached P) := auxiliaryMetric P

/-- Actual original raw-fiber incidence. All original labels, including null
labels, are retained. The site relation is exactly nativeJoint/LocalReach,
not a tangent-cone replacement or a chosen-path trace selector. -/
def sampledJoint (n : ℕ) : Set (Attached P × Attached P) :=
  ⋃ i : Sample P n, ⋃ j : Sample P n,
    if (site P n i,site P n j) ∈ nativeJoint P a p u0 then
      nativeCell P n i ×ˢ nativeCell P n j else ∅

theorem sampledJoint_measurable (n : ℕ) : MeasurableSet (sampledJoint P a p u0 n) := by
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro j
  split_ifs
  · exact (nativeCell_measurable P n i).prod (nativeCell_measurable P n j)
  · exact MeasurableSet.empty

theorem mem_sampledJoint (n : ℕ) (z : Attached P × Attached P) :
    z ∈ sampledJoint P a p u0 n ↔ ∃ i j : Sample P n,
      (site P n i,site P n j) ∈ nativeJoint P a p u0 ∧
      z.1 ∈ nativeCell P n i ∧ z.2 ∈ nativeCell P n j := by
  simp (config := {congrConsts := false}) only [sampledJoint,mem_iUnion]
  constructor
  · rintro ⟨i,j,hij⟩
    by_cases h : (site P n i,site P n j) ∈ nativeJoint P a p u0
    · exact ⟨i,j,h,by simpa (config := {congrConsts := false}) only [if_pos h] using hij⟩
    · simp (config := {congrConsts := false}) only [if_neg h,notMem_empty] at hij
  · rintro ⟨i,j,h,hzi,hzj⟩
    exact ⟨i,j,by simpa (config := {congrConsts := false}) only [if_pos h] using (show z ∈
      nativeCell P n i ×ˢ nativeCell P n j from ⟨hzi,hzj⟩)⟩

theorem sampledJoint_on_cells (n : ℕ) (i j : Sample P n)
    (z : Attached P × Attached P)
    (hi : z.1 ∈ nativeCell P n i) (hj : z.2 ∈ nativeCell P n j) :
    z ∈ sampledJoint P a p u0 n ↔
      (site P n i,site P n j) ∈ nativeJoint P a p u0 := by
  constructor
  · intro hz
    obtain ⟨i',j',h,hzi,hzj⟩ := (mem_sampledJoint P a p u0 n z).mp hz
    have hii : i' = i := by
      by_contra hn
      exact Set.disjoint_left.mp (nativeCell_disjoint P n hn) hzi hi
    have hjj : j' = j := by
      by_contra hn
      exact Set.disjoint_left.mp (nativeCell_disjoint P n hn) hzj hj
    simpa (config := {congrConsts := false}) only [hii,hjj] using h
  · intro h
    exact (mem_sampledJoint P a p u0 n z).mpr ⟨i,j,h,hi,hj⟩

/-- Topological stability for the JOINT native relation; this does not assert
that any causal/null/reflexive pair has an open reachability neighborhood. -/
theorem native_pair_off_frontier_ball (z : Attached P × Attached P)
    (hz : z ∉ frontier (nativeJoint P a p u0)) :
    ∃ r : ℝ, 0 < r ∧ ∀ w, dist w z < r →
      (w ∈ nativeJoint P a p u0 ↔ z ∈ nativeJoint P a p u0) := by
  have hi : z ∈ interior (nativeJoint P a p u0) ∪ interior (nativeJoint P a p u0)ᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact hz
  rcases hi with hi | hi
  · obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hi
    exact ⟨r,hr,fun w hw => ⟨fun _ => interior_subset hi,
      fun _ => interior_subset (hball hw)⟩⟩
  · obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hi
    have hzn : z ∉ nativeJoint P a p u0 := interior_subset hi
    exact ⟨r,hr,fun w hw => ⟨fun h => (interior_subset (hball hw) h).elim,
      fun h => (hzn h).elim⟩⟩

/-- SAME actual stages/raw/site mesh: every off-JOINT-frontier pair has
eventually exact incidence, with both true native endpoints retained. -/
theorem sampledJoint_eventually (z : Attached P × Attached P)
    (hz : z ∉ frontier (nativeJoint P a p u0)) :
    ∀ᶠ n in atTop, (z ∈ sampledJoint P a p u0 n ↔ z ∈ nativeJoint P a p u0) := by
  obtain ⟨r,hr,hball⟩ := native_pair_off_frontier_ball P a p u0 z hz
  have hm : ∀ᶠ n in atTop, mesh P n / 2 < r := by
    have ht := (mesh_tendsto_zero P).div_const (2 : ℝ)
    exact (show Tendsto (fun n => mesh P n / 2) atTop (𝓝 (0 : ℝ)) by
      simpa (config := {congrConsts := false}) only [zero_div] using ht).eventually (gt_mem_nhds hr)
  filter_upwards [eventually_mem_targetStage P z.1,eventually_mem_targetStage P z.2,hm]
    with n hx hy hn
  let i := label P n ⟨z.1,hx⟩
  let j := label P n ⟨z.2,hy⟩
  have hi : z.1 ∈ nativeCell P n i := ⟨⟨z.1,hx⟩,rfl,rfl⟩
  have hj : z.2 ∈ nativeCell P n j := ⟨⟨z.2,hy⟩,rfl,rfl⟩
  rw [sampledJoint_on_cells P a p u0 n i j z hi hj]
  apply hball
  rw [Prod.dist_eq,max_lt_iff]
  constructor
  · rw [dist_comm]
    exact (nativeCell_site_distance P n i hi).trans hn
  · rw [dist_comm]
    exact (nativeCell_site_distance P n j hj).trans hn

/-- Actual product-native a.e. incidence return on every compact endpoint
product within the base patch, with no supplied causal exceptional set. -/
theorem sampledJoint_eventually_ae_compact (K L : Set (Attached P))
    (hK : IsCompact K) (hL : IsCompact L)
    (hKp : K ⊆ patch P a p u0) (hLp : L ⊆ patch P a p u0) :
    ∀ᵐ z ∂((nativeVolume P).prod (nativeVolume P)).restrict (K ×ˢ L),
      ∀ᶠ n in atTop, (z ∈ sampledJoint P a p u0 n ↔ z ∈ nativeJoint P a p u0) := by
  have hb : (((nativeVolume P).prod (nativeVolume P)).restrict (K ×ˢ L))
      (frontier (nativeJoint P a p u0)) = 0 := by
    rw [Measure.restrict_apply isClosed_frontier.measurableSet]
    exact native_joint_frontier_compact_null P a p u0 K L hK hL hKp hLp
  have hae : ∀ᵐ z ∂((nativeVolume P).prod (nativeVolume P)).restrict (K ×ˢ L),
      z ∉ frontier (nativeJoint P a p u0) := by
    rw [ae_iff]
    simpa (config := {congrConsts := false}) only [not_not] using hb
  exact hae.mono (fun z hz => sampledJoint_eventually P a p u0 z hz)

/-- A measurable representative of the causal indicator is its interior:
the difference lies on the EARNED null joint frontier. This theorem gives
the exact ENNReal L1 discrepancy (symmetric-difference mass) on the fixed
compact endpoint product. It does not select windows by their sites. -/
theorem sampledJoint_L1_compact (K L : Set (Attached P))
    (hK : IsCompact K) (hL : IsCompact L)
    (hKp : K ⊆ patch P a p u0) (hLp : L ⊆ patch P a p u0) :
    Tendsto (fun n => (((nativeVolume P).prod (nativeVolume P)).restrict (K ×ˢ L))
      (sampledJoint P a p u0 n ∆ interior (nativeJoint P a p u0))) atTop (𝓝 0) := by
  let μ := ((nativeVolume P).prod (nativeVolume P)).restrict (K ×ˢ L)
  let F : ℕ → Attached P × Attached P → ℝ≥0∞ := fun n =>
    (sampledJoint P a p u0 n ∆ interior (nativeJoint P a p u0)).indicator (fun _ => 1)
  have hmeas (n : ℕ) : MeasurableSet
      (sampledJoint P a p u0 n ∆ interior (nativeJoint P a p u0)) :=
    (sampledJoint_measurable P a p u0 n).symmDiff isOpen_interior.measurableSet
  have hmass : μ univ < (∞ : ℝ≥0∞) := by
    rw [Measure.restrict_apply_univ,Measure.prod_prod]
    exact ENNReal.mul_lt_top (nativeVolume_compact_finite P hK)
      (nativeVolume_compact_finite P hL)
  have hboundary : μ (frontier (nativeJoint P a p u0)) = 0 := by
    rw [Measure.restrict_apply isClosed_frontier.measurableSet]
    exact native_joint_frontier_compact_null P a p u0 K L hK hL hKp hLp
  have hae : ∀ᵐ z ∂μ, z ∉ frontier (nativeJoint P a p u0) := by
    rw [ae_iff]
    simpa (config := {congrConsts := false}) only [not_not] using hboundary
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun n => F n z) atTop (𝓝 0) := by
    filter_upwards [hae] with z hz
    have hi : z ∈ nativeJoint P a p u0 ↔ z ∈ interior (nativeJoint P a p u0) := by
      constructor
      · intro h
        rw [← self_diff_frontier]
        exact ⟨h,hz⟩
      · intro h
        exact interior_subset h
    apply tendsto_const_nhds.congr'
    filter_upwards [sampledJoint_eventually P a p u0 z hz] with n hn
    have hnot : z ∉ sampledJoint P a p u0 n ∆ interior (nativeJoint P a p u0) := by
      rw [mem_symmDiff]
      tauto
    simp (config := {congrConsts := false}) only [F,indicator_of_notMem hnot]
  have hbound : ∀ᶠ n in atTop, ∀ᵐ z ∂μ, F n z ≤ 1 := by
    apply Filter.Eventually.of_forall
    intro n
    apply ae_of_all
    intro z
    by_cases hz : z ∈ sampledJoint P a p u0 n ∆ interior (nativeJoint P a p u0) <;>
      simp (config := {congrConsts := false}) [F,hz]
  have hfin : (∫⁻ _ : Attached P × Attached P, (1 : ℝ≥0∞) ∂μ) ≠ (∞ : ℝ≥0∞) := by
    simpa (config := {congrConsts := false}) only [lintegral_one] using hmass.ne
  have ht := tendsto_lintegral_filter_of_dominated_convergence
    (μ := μ) (fun _ => 1)
    (Filter.Eventually.of_forall (fun n => measurable_const.indicator (hmeas n)))
    hbound hfin hlim
  simpa (config := {congrConsts := false}) only [F,lintegral_indicator_const (hmeas _),one_mul,lintegral_zero] using ht

/-- Source/sink SITE-window incidence on the original cells. Observation U's
whole-chosenPath retention is a different selector and is not changed here. -/
def windowedJoint (n : ℕ) (S T : Set (Attached P)) : Set (Attached P × Attached P) :=
  sampledJoint P a p u0 n ∩
    (C2KerrNativeMeasurementLimit.selectedCells P n S ×ˢ
      C2KerrNativeMeasurementLimit.selectedCells P n T)

/-- EARNED fixed-stage domination for the actual SITE-selected cell kernel.
It uses the accepted compact/open thickening argument, not properness of
auxiliary balls. A global selected-site-window L1 composition is not claimed. -/
theorem windowedJoint_eventually_subset_stage (S T : Set (Attached P))
    (hS : IsCompact (closure S)) (hT : IsCompact (closure T)) :
    ∃ N M : ℕ, ∀ᶠ n in atTop,
      windowedJoint P a p u0 n S T ⊆ targetStage P N ×ˢ targetStage P M := by
  obtain ⟨N,_,hN⟩ := C2KerrNativeRegionMass.selectedCells_eventually_subset_stage P S hS
  obtain ⟨M,_,hM⟩ := C2KerrNativeRegionMass.selectedCells_eventually_subset_stage P T hT
  refine ⟨N,M,?_⟩
  filter_upwards [hN,hM] with n hn hm
  intro z hz
  exact ⟨hn hz.2.1,hm hz.2.2⟩

end SixBirdsQGGR.Continuum.C2KerrNativeCausalBoundary
end
