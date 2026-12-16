import SixBirdsQGGR.Continuum.KerrNativeFirstExit
import SixBirdsQGGR.Continuum.KerrNativeRegionMass
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Order.OrderClosed

/-!
P5936 / original V2.C2.FAMILY / V2.C2.CONSUMPTION. SOURCE ONLY.
Construct precompact causally convex native windows INSIDE the original base
clock patch. The frozen u0 clock, original finite paths and chosenPath are
unchanged. Compact coordinate cone-speed and first-exit control are earned at
ANY center in that fixed patch. Good small diamond levels earn native-null
frontiers. Exact original full-trace retention then equals endpoint retention
for these constructed windows only. No arbitrary-U or full capacity limit.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function Metric MeasureTheory IsManifold
open scoped Classical Topology Manifold ContDiff BigOperators ENNReal

namespace SixBirdsQGGR.Continuum.C2KerrNativeCausalWindows
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAttachedMetric C2KerrAllChartLocalConnection
open C2KerrNativeEulerCoordinates (CoordinateModel)
open C2KerrNativeLocalOrders C2KerrNativeTimelikeSampling
open C2KerrNativePathCapacity C2KerrNativeCausalSpeed C2KerrNativeFirstExit
open C2KerrNativeGlobalMeasure C2KerrNativeSampling C2KerrNativeMeasurementLimit

variable (P : Parameters) (a : Piece) (p : Sphere) (u0 : Coord)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩
local instance targetMetric : MetricSpace (Attached P) := auxiliaryMetric P

abbrev ell : Coord →L[ℝ] ℝ := clockForm (frozenCovector P a p u0)

/-! Actual compact cone-speed with arbitrary center and SAME frozen clock. -/

theorem compact_unit_clock_lower (Q : Set Coord) (hQ : IsCompact Q)
    (hp : Q ⊆ coordinatePatch P a p u0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Q, ∀ v : Coord, ‖v‖ = 1 →
      coordinateNorm P a p u v ≤ 0 → coordinateOrientation P a p u v ≤ 0 →
      δ ≤ ell P a p u0 v := by
  let K : Set (Coord × Coord) := Q ×ˢ sphere (0 : Coord) 1
  have hK : IsCompact K := hQ.prod (isCompact_sphere (0 : Coord) 1)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hN : Continuous (fun z : K => coordinateNorm P a p z.val.1 z.val.2) := by
    have h : ContinuousOn (fun z : Coord × Coord => coordinateNorm P a p z.1 z.2) K := by
      intro z hz
      exact (coordinateNorm_continuousAt P a p z.1 z.2
        (interior_subset (hp hz.1)).1).continuousWithinAt
    exact h.restrict
  have hO : Continuous (fun z : K => coordinateOrientation P a p z.val.1 z.val.2) := by
    have h : ContinuousOn (fun z : Coord × Coord => coordinateOrientation P a p z.1 z.2) K := by
      intro z hz
      exact (coordinateOrientation_continuousAt P a p z.1 z.2
        (interior_subset (hp hz.1)).1).continuousWithinAt
    exact h.restrict
  let S : Set K := {z | coordinateNorm P a p z.val.1 z.val.2 ≤ 0 ∧
    coordinateOrientation P a p z.val.1 z.val.2 ≤ 0}
  have hS : IsClosed S := (isClosed_le hN continuous_const).inter
    (isClosed_le hO continuous_const)
  let f : K → ℝ := fun z => ell P a p u0 z.val.2
  have hf : Continuous f := (ell P a p u0).continuous.comp
    (continuous_snd.comp continuous_subtype_val)
  have hpos : ∀ z ∈ S, 0 < f z := by
    intro z hz
    have hu : ‖z.val.2‖ = 1 := by
      simpa (config := {congrConsts := false}) only [mem_sphere, dist_zero_right] using z.property.2
    have hn : z.val.2 ≠ 0 := by intro he; simpa (config := {congrConsts := false}) [he] using hu
    exact coordinate_clock_positive P a p u0 z.val.1 z.val.2 (hp z.property.1)
      (coordinate_weak_future_strict P a p z.val.1 z.val.2
        (interior_subset (hp z.property.1)).1 hn hz.1 hz.2)
  obtain ⟨δ,hδ,hl⟩ := hS.isCompact.exists_forall_le' hf.continuousOn hpos
  refine ⟨δ,hδ,?_⟩
  intro u hu v hv hn ho
  let z : K := ⟨(u,v),hu,by simpa (config := {congrConsts := false}) only [mem_sphere,dist_zero_right] using hv⟩
  exact hl z ⟨hn,ho⟩

theorem compact_native_causal_speed (Q : Set Coord) (hQ : IsCompact Q)
    (hp : Q ⊆ coordinatePatch P a p u0) :
    ∃ C : ℝ, 0 < C ∧ ∀ u (hu : u ∈ Q) (v : Coord),
      Future P (allParameter P a p u)
        (allDerivativeEquiv P a p u (interior_subset (hp hu)).1 v) →
      ‖v‖ ≤ C * ell P a p u0 v := by
  obtain ⟨δ,hδ,hl⟩ := compact_unit_clock_lower P a p u0 Q hQ hp
  refine ⟨δ⁻¹,inv_pos.mpr hδ,?_⟩
  intro u hu v hf
  have hn : coordinateNorm P a p u v ≤ 0 := by
    rw [← coordinateNorm_return P a p u v (interior_subset (hp hu)).1]
    exact hf.2.1
  have ho : coordinateOrientation P a p u v ≤ 0 := by
    rw [← coordinateOrientation_return P a p u v (interior_subset (hp hu)).1]
    exact hf.2.2.le
  by_cases hv : v = 0
  · simp (config := {congrConsts := false}) [hv]
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w : Coord := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hnv.le),inv_mul_cancel₀ hnv.ne']
  have hwn : coordinateNorm P a p u w ≤ 0 := by
    rw [coordinateNorm_smul]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn
  have hwo : coordinateOrientation P a p u w ≤ 0 := by
    rw [coordinateOrientation_smul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hnv.le) ho
  have hh := hl u hu w hw hwn hwo
  have hc : ell P a p u0 w = ell P a p u0 v / ‖v‖ := by
    simp (config := {congrConsts := false}) only [w,map_smul,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rw [hc] at hh
  have hm : δ * ‖v‖ ≤ ell P a p u0 v := (le_div_iff₀ hnv).mp hh
  calc
    ‖v‖ = δ⁻¹ * (δ * ‖v‖) := by rw [←mul_assoc,inv_mul_cancel₀ hδ.ne',one_mul]
    _ ≤ δ⁻¹ * ell P a p u0 v := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hδ.le)

/-- All actual retained subarcs obey the SAME fixed-clock estimate. -/
theorem compact_arc_return (Q : Set Coord) (hp : Q ⊆ coordinatePatch P a p u0)
    (C : ℝ)
    (hspeed : ∀ u (hu : u ∈ Q) (v : Coord),
      Future P (allParameter P a p u)
        (allDerivativeEquiv P a p u (interior_subset (hp hu)).1 v) →
      ‖v‖ ≤ C * ell P a p u0 v)
    (l r : ℝ) (hlr : l ≤ r) (arc : NativeArc P a p u0 l r)
    (hret : ∀ t ∈ Icc l r, allChart P a p (arc.curve t) ∈ Q) :
    ‖allChart P a p (arc.curve r) - allChart P a p (arc.curve l)‖ ≤
      C * (clock P a p u0 (arc.curve r) - clock P a p u0 (arc.curve l)) := by
  let vf : ℝ → Coord := fun t =>
    mfderiv ProductModel CoordinateModel (allChart P a p) (arc.curve t)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel arc.curve t 1)
  let vg : ℝ → ℝ := fun t =>
    mfderiv ProductModel 𝓘(ℝ,ℝ) (clock P a p u0) (arc.curve t)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel arc.curve t 1)
  apply endpoint_bound_of_derivative_bound l r C hlr
    (fun t => allChart P a p (arc.curve t)) vf
    (fun t => clock P a p u0 (arc.curve t)) vg
    (fun t ht => C2KerrNativeCausalSpeed.NativeArc.coordinate_derivative arc t ht)
    (fun t ht => arc.clock_derivative t ht)
  intro t ht
  let u := allChart P a p (arc.curve t)
  have hu := (interior_subset (hp (hret t ht))).1
  have hinv : allParameter P a p u = arc.curve t := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).left_inv (arc.retained t ht).1
  have hpush : allDerivativeEquiv P a p u hu (vf t) =
      mfderiv 𝓘(ℝ,ℝ) ProductModel arc.curve t 1 := by
    dsimp [vf]
    rw [←hinv,allChart_derivative_return P a p u hu]
    exact (allDerivativeEquiv P a p u hu).apply_symm_apply _
  have hf : Future P (allParameter P a p u)
      (allDerivativeEquiv P a p u hu (vf t)) := by
    rw [hpush,hinv]
    exact arc.future t ht
  have hb := hspeed u (hret t ht) (vf t) hf
  have hvg : vg t = ell P a p u0 (vf t) := by
    dsimp [vg,vf]
    rw [(clock_hasMFDerivAt P a p u0 (arc.curve t) (arc.retained t ht)).mfderiv]
    rfl
  simpa (config := {congrConsts := false}) only [hvg] using hb

/-! First-exit and finite-join extension centered at c, WITHOUT changing u0. -/
theorem arc_retention_at_center (c : Coord) (ε C : ℝ) (hC : 0 ≤ C)
    (hreturn : ∀ l r : ℝ, l ≤ r → ∀ arc : NativeArc P a p u0 l r,
      (∀ t ∈ Icc l r, allChart P a p (arc.curve t) ∈ closedBall c ε) →
      ‖allChart P a p (arc.curve r) - allChart P a p (arc.curve l)‖ ≤
        C * (clock P a p u0 (arc.curve r) - clock P a p u0 (arc.curve l)))
    (l r : ℝ) (hlr : l ≤ r) (arc : NativeArc P a p u0 l r)
    (hbudget : ‖allChart P a p (arc.curve l) - c‖ +
      C * (clock P a p u0 (arc.curve r) - clock P a p u0 (arc.curve l)) < ε) :
    ∀ t ∈ Icc l r, ‖allChart P a p (arc.curve t) - c‖ < ε ∧
      ‖allChart P a p (arc.curve t) - allChart P a p (arc.curve l)‖ ≤
        C * (clock P a p u0 (arc.curve t) - clock P a p u0 (arc.curve l)) := by
  have hmono := arc.clock_strictMonoOn.monotoneOn
  have hcost := mul_nonneg hC (sub_nonneg.mpr (arc.clock_endpoints hlr).1)
  have hstart : ‖allChart P a p (arc.curve l) - c‖ < ε := by linarith
  have hcontinuous : ContinuousOn (fun t => ‖allChart P a p (arc.curve t) - c‖) (Icc l r) := by
    intro t ht
    exact ((C2KerrNativeCausalSpeed.NativeArc.coordinate_derivative arc t ht).continuousAt.sub
      continuousAt_const).norm.continuousWithinAt
  have hret : ∀ t ∈ Icc l r, ‖allChart P a p (arc.curve t) - c‖ < ε := by
    by_contra h
    push_neg at h
    obtain ⟨t,ht,hhit,hprefix⟩ := first_contact l r ε hlr
      (fun t => ‖allChart P a p (arc.curve t) - c‖) hcontinuous hstart h
    have hsub : Icc l t ⊆ Icc l r := fun s hs => ⟨hs.1,hs.2.trans ht.2⟩
    let pre := restrictArc P a p u0 arc hsub
    have hp : ∀ s ∈ Icc l t, allChart P a p (pre.curve s) ∈ closedBall c ε :=
      fun s hs => mem_closedBall_iff_norm.mpr (hprefix s hs)
    have hb := hreturn l t ht.1 pre hp
    have hclk := hmono ht (right_mem_Icc.mpr hlr) ht.2
    have hscaled := mul_le_mul_of_nonneg_left
      (sub_le_sub_right hclk (clock P a p u0 (arc.curve l))) hC
    have htriangle := norm_sub_le_norm_sub_add_norm_sub
      (allChart P a p (arc.curve t)) (allChart P a p (arc.curve l)) c
    change ‖allChart P a p (arc.curve t) - allChart P a p (arc.curve l)‖ ≤
      C * (clock P a p u0 (arc.curve t) - clock P a p u0 (arc.curve l)) at hb
    linarith
  intro t ht
  refine ⟨hret t ht,?_⟩
  have hsub : Icc l t ⊆ Icc l r := fun s hs => ⟨hs.1,hs.2.trans ht.2⟩
  apply hreturn l t ht.1 (restrictArc P a p u0 arc hsub)
  exact fun s hs => mem_closedBall_iff_norm.mpr (hret s (hsub hs)).le

theorem path_retention_at_center (c : Coord) (ε C : ℝ) (hC : 0 ≤ C)
    (hreturn : ∀ l r : ℝ, l ≤ r → ∀ arc : NativeArc P a p u0 l r,
      (∀ t ∈ Icc l r, allChart P a p (arc.curve t) ∈ closedBall c ε) →
      ‖allChart P a p (arc.curve r) - allChart P a p (arc.curve l)‖ ≤
        C * (clock P a p u0 (arc.curve r) - clock P a p u0 (arc.curve l)))
    {x y : LocalCarrier P a p u0} (path : NativePath P a p u0 x y) :
    ‖allChart P a p x.val - c‖ +
      C * (clock P a p u0 y.val - clock P a p u0 x.val) < ε →
    ∀ q ∈ path.trace, ‖allChart P a p q - c‖ < ε ∧
      ‖allChart P a p q - allChart P a p x.val‖ ≤
        C * (clock P a p u0 q - clock P a p u0 x.val) := by
  induction path with
  | nil =>
    intro hbudget
    intro q hq
    have hqx : q = x.val := mem_singleton_iff.mp hq
    subst q
    simpa (config := {congrConsts := false}) only [sub_self,mul_zero,add_zero,norm_zero,le_refl,and_true] using hbudget
  | @snoc y z head last ih =>
    intro hbudget
    have hyz : clock P a p u0 y.val ≤ clock P a p u0 z.val := by
      have hh := (last.arc.clock_endpoints last.ordered).1
      rwa [last.first,last.last] at hh
    have hscaled := mul_le_mul_of_nonneg_left
      (sub_le_sub_right hyz (clock P a p u0 x.val)) hC
    have hheadbudget : ‖allChart P a p x.val - c‖ +
        C * (clock P a p u0 y.val - clock P a p u0 x.val) < ε := by linarith
    have hh := ih hheadbudget
    have hy := (hh y.val head.last_mem).2
    have htriangle := norm_sub_le_norm_sub_add_norm_sub
      (allChart P a p y.val) (allChart P a p x.val) c
    have hlastbudget : ‖allChart P a p (last.arc.curve last.l) - c‖ +
        C * (clock P a p u0 (last.arc.curve last.r) - clock P a p u0 (last.arc.curve last.l)) < ε := by
      rw [last.first,last.last]
      nlinarith
    have hlast := arc_retention_at_center P a p u0 c ε C hC hreturn
      last.l last.r last.ordered last.arc hlastbudget
    intro q hq
    rcases hq with hq | ⟨t,ht,rfl⟩
    · exact hh q hq
    · refine ⟨(hlast t ht).1,?_⟩
      have hseg := (hlast t ht).2
      rw [last.first] at hseg
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (allChart P a p (last.arc.curve t)) (allChart P a p y.val) (allChart P a p x.val)
      nlinarith

/-- A retained path has the corresponding BACKWARD endpoint estimate too.
This is proved on the actual finite snoc list, without time reversal of Future. -/
theorem retained_path_suffix_bound (c : Coord) (ε C : ℝ)
    (hreturn : ∀ l r : ℝ, l ≤ r → ∀ arc : NativeArc P a p u0 l r,
      (∀ t ∈ Icc l r, allChart P a p (arc.curve t) ∈ closedBall c ε) →
      ‖allChart P a p (arc.curve r) - allChart P a p (arc.curve l)‖ ≤
        C * (clock P a p u0 (arc.curve r) - clock P a p u0 (arc.curve l)))
    {x y : LocalCarrier P a p u0} (path : NativePath P a p u0 x y) :
    (∀ q ∈ path.trace, allChart P a p q ∈ closedBall c ε) →
    ∀ q ∈ path.trace, ‖allChart P a p y.val - allChart P a p q‖ ≤
      C * (clock P a p u0 y.val - clock P a p u0 q) := by
  induction path with
  | nil =>
    intro hret
    intro q hq
    have hqx : q = x.val := mem_singleton_iff.mp hq
    subst q
    simp (config := {congrConsts := false})
  | @snoc y z head last ih =>
    intro hret
    have hhret : ∀ q ∈ head.trace, allChart P a p q ∈ closedBall c ε :=
      fun q hq => hret q (Or.inl hq)
    have hlastret : ∀ t ∈ Icc last.l last.r,
        allChart P a p (last.arc.curve t) ∈ closedBall c ε :=
      fun t ht => hret _ (Or.inr ⟨t,ht,rfl⟩)
    have he := hreturn last.l last.r last.ordered last.arc hlastret
    rw [last.first,last.last] at he
    intro q hq
    rcases hq with hq | ⟨t,ht,rfl⟩
    · have hhead := ih hhret q hq
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (allChart P a p z.val) (allChart P a p y.val) (allChart P a p q)
      nlinarith
    · have hsub : Icc t last.r ⊆ Icc last.l last.r :=
        fun s hs => ⟨ht.1.trans hs.1,hs.2⟩
      have hsuf := hreturn t last.r ht.2 (restrictArc P a p u0 last.arc hsub)
        (fun s hs => hlastret s (hsub hs))
      change ‖allChart P a p (last.arc.curve last.r) - allChart P a p (last.arc.curve t)‖ ≤
        C * (clock P a p u0 (last.arc.curve last.r) - clock P a p u0 (last.arc.curve t)) at hsuf
      simpa (config := {congrConsts := false}) only [last.last] using hsuf

/-! Symmetric norm/clock diamonds: bounded independently of the base patch. -/
def gauge (L : Coord →L[ℝ] ℝ) (c : Coord) (K : ℝ) (u : Coord) : ℝ :=
  ‖u-c‖ + K * |L u-L c|

def diamond (L : Coord →L[ℝ] ℝ) (c : Coord) (K r : ℝ) : Set Coord :=
  {u | gauge L c K u < r}

theorem gauge_continuous (L : Coord →L[ℝ] ℝ) (c : Coord) (K : ℝ) :
    Continuous (gauge L c K) :=
  (continuous_id.sub continuous_const).norm.add
    (continuous_const.mul (L.continuous.sub continuous_const).abs)

theorem diamond_open (L : Coord →L[ℝ] ℝ) (c : Coord) (K r : ℝ) :
    IsOpen (diamond L c K r) :=
  isOpen_lt (gauge_continuous L c K) continuous_const

theorem center_mem_diamond (L : Coord →L[ℝ] ℝ) (c : Coord) (K r : ℝ) (hr : 0 < r) :
    c ∈ diamond L c K r := by
  simpa (config := {congrConsts := false}) only [diamond,gauge,mem_setOf_eq,sub_self,norm_zero,abs_zero,mul_zero,add_zero] using hr

theorem diamond_sides (L : Coord →L[ℝ] ℝ) (c : Coord) (K r : ℝ) (hK : 0 ≤ K)
    (u : Coord) : u ∈ diamond L c K r ↔
      ‖u-c‖ < r + K*(L u-L c) ∧ ‖u-c‖ < r - K*(L u-L c) := by
  change ‖u-c‖ + K*|L u-L c| < r ↔ _
  by_cases h : 0 ≤ L u-L c
  · rw [abs_of_nonneg h]
    have hn := mul_nonneg hK h
    constructor
    · intro hh; constructor <;> linarith
    · intro hh; linarith [hh.2]
  · rw [abs_of_nonpos (le_of_not_ge h)]
    have hn := mul_nonpos_of_nonneg_of_nonpos hK (le_of_not_ge h)
    constructor
    · intro hh; constructor <;> linarith
    · intro hh; linarith [hh.1]

theorem diamond_norm_lt (L : Coord →L[ℝ] ℝ) (c : Coord) (K r : ℝ) (hK : 0 ≤ K)
    {u : Coord} (hu : u ∈ diamond L c K r) : ‖u-c‖ < r := by
  have hh := (diamond_sides L c K r hK u).mp hu
  linarith [hh.1,hh.2]

theorem diamond_closure_subset_ball (L : Coord →L[ℝ] ℝ) (c : Coord) (K r : ℝ)
    (hK : 0 ≤ K) : closure (diamond L c K r) ⊆ closedBall c r := by
  apply closure_minimal
  · intro u hu
    exact mem_closedBall_iff_norm.mpr (diamond_norm_lt L c K r hK hu).le
  · exact isClosed_closedBall

/-- The native gauge is only a Borel zero extension; no continuity across the
outside of the actual chart source is claimed or needed. -/
def nativeGauge (c : Coord) (K : ℝ) : Attached P → ℝ :=
  (allChart P a p).source.piecewise
    (fun q => gauge (ell P a p u0) c K (allChart P a p q)) 0

theorem nativeGauge_of_source (c : Coord) (K : ℝ) {q : Attached P}
    (hq : q ∈ (allChart P a p).source) :
    nativeGauge P a p u0 c K q = gauge (ell P a p u0) c K (allChart P a p q) := by
  simp (config := {congrConsts := false}) [nativeGauge,hq]

theorem nativeGauge_measurable (c : Coord) (K : ℝ) :
    Measurable (nativeGauge P a p u0 c K) := by
  have hc : ContinuousOn
      (fun q => gauge (ell P a p u0) c K (allChart P a p q)) (allChart P a p).source :=
    (gauge_continuous (ell P a p u0) c K).continuousOn.comp
      (allChart P a p).continuousOn (fun _ _ => mem_univ _)
  exact hc.measurable_piecewise continuous_zero.continuousOn
    (allChart P a p).open_source.measurableSet

def nativeWindow (c : Coord) (K r : ℝ) : Set (Attached P) :=
  (allChart P a p).source ∩
    (allChart P a p) ⁻¹' diamond (ell P a p u0) c K r

theorem nativeWindow_open (c : Coord) (K r : ℝ) :
    IsOpen (nativeWindow P a p u0 c K r) :=
  (allChart P a p).isOpen_inter_preimage (diamond_open (ell P a p u0) c K r)

theorem nativeWindow_compact_control (c : Coord) (K r ε : ℝ)
    (hK : 0 ≤ K) (hrε : r ≤ ε)
    (hpatch : closedBall c ε ⊆ coordinatePatch P a p u0)
    (O : Set (Attached P))
    (hO : ∀ u ∈ closedBall c ε, (allChart P a p).symm u ∈ O) :
    IsCompact (closure (nativeWindow P a p u0 c K r)) ∧
      closure (nativeWindow P a p u0 c K r) ⊆ patch P a p u0 ∩ O := by
  let A := allChart P a p
  have htarget : closedBall c r ⊆ A.target := by
    intro u hu
    exact (interior_subset (hpatch (closedBall_subset_closedBall hrε hu))).1
  have hc : IsCompact (A.symm '' closedBall c r) :=
    (isCompact_closedBall c r).image_of_continuousOn (A.symm.continuousOn.mono htarget)
  have hsub : nativeWindow P a p u0 c K r ⊆ A.symm '' closedBall c r := by
    intro q hq
    refine ⟨A q,mem_closedBall_iff_norm.mpr
      (diamond_norm_lt (ell P a p u0) c K r hK hq.2).le,?_⟩
    exact A.left_inv hq.1
  have hcl : closure (nativeWindow P a p u0 c K r) ⊆ A.symm '' closedBall c r :=
    closure_minimal hsub hc.isClosed
  refine ⟨hc.of_isClosed_subset isClosed_closure hcl,?_⟩
  intro q hq
  obtain ⟨u,hu,rfl⟩ := hcl hq
  have hue := closedBall_subset_closedBall hrε hu
  have hup := hpatch hue
  have hut := (interior_subset hup).1
  refine ⟨⟨A.map_target hut,?_⟩,hO u hue⟩
  change A (A.symm u) ∈ coordinatePatch P a p u0
  rw [A.right_inv hut]
  exact hup

/-- The small radius is chosen from actual positive-measure level exceptions.
No frontier-nullity premise is supplied, and radius is fixed before stages. -/
theorem exists_small_null_gauge_level (c : Coord) (K ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ 3*r < ε ∧
      nativeVolume P {q | nativeGauge P a p u0 c K q = r} = 0 := by
  let B : Set ℝ := {r | 0 < nativeVolume P {q | nativeGauge P a p u0 c K q = r}}
  have hB : B.Countable := Measure.countable_meas_level_set_pos
    (μ := nativeVolume P) (g := nativeGauge P a p u0 c K)
    (nativeGauge_measurable P a p u0 c K)
  obtain ⟨r,hrB,hr⟩ := (hB.dense_compl ℝ).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr (show (0 : ℝ) < ε/4 by linarith))
  refine ⟨r,hr.1,by linarith [hr.2],?_⟩
  exact le_antisymm (le_of_not_gt hrB) (zero_le _)

theorem nativeWindow_frontier_subset_level (c : Coord) (K r : ℝ)
    (hsource : closure (nativeWindow P a p u0 c K r) ⊆ (allChart P a p).source) :
    frontier (nativeWindow P a p u0 c K r) ⊆
      {q | nativeGauge P a p u0 c K q = r} := by
  let A := allChart P a p
  let D := diamond (ell P a p u0) c K r
  have hopen := nativeWindow_open P a p u0 c K r
  have hlevel : closure D ⊆ {u | gauge (ell P a p u0) c K u ≤ r} := by
    apply closure_minimal
    · intro u hu
      exact le_of_lt (show gauge (ell P a p u0) c K u < r from hu)
    · exact isClosed_le (gauge_continuous (ell P a p u0) c K) continuous_const
  intro q hq
  have hqd : q ∈ closure (nativeWindow P a p u0 c K r) \ nativeWindow P a p u0 c K r := by
    simpa (config := {congrConsts := false}) only [hopen.frontier_eq] using hq
  have hqs := hsource hqd.1
  have hcoord : A q ∈ closure D :=
    (A.continuousAt hqs).continuousWithinAt.mem_closure hqd.1 (fun _ h => h.2)
  have hle := hlevel hcoord
  have hn : ¬ gauge (ell P a p u0) c K (A q) < r :=
    fun h => hqd.2 ⟨hqs,h⟩
  change nativeGauge P a p u0 c K q = r
  rw [nativeGauge_of_source P a p u0 c K hqs]
  exact le_antisymm hle (le_of_not_gt hn)

/-! Actual all-path causal convexity: first-exit precedes barrier propagation. -/
theorem nativeWindow_all_paths (c : Coord) (ε C K r : ℝ)
    (hC : 0 ≤ C) (hCK : C ≤ K) (hK : 0 ≤ K) (hr : 3*r < ε)
    (hreturn : ∀ l r : ℝ, l ≤ r → ∀ arc : NativeArc P a p u0 l r,
      (∀ t ∈ Icc l r, allChart P a p (arc.curve t) ∈ closedBall c ε) →
      ‖allChart P a p (arc.curve r) - allChart P a p (arc.curve l)‖ ≤
        C * (clock P a p u0 (arc.curve r) - clock P a p u0 (arc.curve l)))
    {x y : LocalCarrier P a p u0} (path : NativePath P a p u0 x y)
    (hx : x.val ∈ nativeWindow P a p u0 c K r)
    (hy : y.val ∈ nativeWindow P a p u0 c K r) :
    path.trace ⊆ nativeWindow P a p u0 c K r := by
  have hsx := (diamond_sides (ell P a p u0) c K r hK (allChart P a p x.val)).mp hx.2
  have hsy := (diamond_sides (ell P a p u0) c K r hK (allChart P a p y.val)).mp hy.2
  have hnx := diamond_norm_lt (ell P a p u0) c K r hK hx.2
  have hclk := (local_reach_clock P a p u0 path.reaches).1
  have hscale := mul_le_mul_of_nonneg_right hCK (sub_nonneg.mpr hclk)
  have hbudget : ‖allChart P a p x.val-c‖ +
      C*(clock P a p u0 y.val-clock P a p u0 x.val) < ε := by
    change C*((ell P a p u0) (allChart P a p y.val)-
      (ell P a p u0) (allChart P a p x.val)) ≤
        K*((ell P a p u0) (allChart P a p y.val)-
          (ell P a p u0) (allChart P a p x.val)) at hscale
    change ‖allChart P a p x.val-c‖ + C*((ell P a p u0) (allChart P a p y.val)-
      (ell P a p u0) (allChart P a p x.val)) < ε
    nlinarith [hsx.1,hsy.2,norm_nonneg (allChart P a p x.val-c),
      norm_nonneg (allChart P a p y.val-c)]
  have hpre := path_retention_at_center P a p u0 c ε C hC hreturn path hbudget
  have hret : ∀ q ∈ path.trace, allChart P a p q ∈ closedBall c ε :=
    fun q hq => mem_closedBall_iff_norm.mpr (hpre q hq).1.le
  have hsuf := retained_path_suffix_bound P a p u0 c ε C hreturn path hret
  intro q hq
  refine ⟨(path.trace_in_patch hq).1,?_⟩
  apply (diamond_sides (ell P a p u0) c K r hK (allChart P a p q)).mpr
  have hb := trace_clock_bounds P a p u0 path q hq
  have hp := (hpre q hq).2
  have ht := hsuf q hq
  have hps := mul_le_mul_of_nonneg_right hCK (sub_nonneg.mpr hb.1)
  have hts := mul_le_mul_of_nonneg_right hCK (sub_nonneg.mpr hb.2)
  have htri1 := norm_sub_le_norm_sub_add_norm_sub
    (allChart P a p q) (allChart P a p x.val) c
  have htri2 := norm_sub_le_norm_sub_add_norm_sub
    (allChart P a p q) (allChart P a p y.val) c
  rw [norm_sub_rev (allChart P a p q) (allChart P a p y.val)] at htri2
  change ‖allChart P a p q-allChart P a p x.val‖ ≤ C*((ell P a p u0) (allChart P a p q)-
    (ell P a p u0) (allChart P a p x.val)) at hp
  change ‖allChart P a p y.val-allChart P a p q‖ ≤ C*((ell P a p u0) (allChart P a p y.val)-
    (ell P a p u0) (allChart P a p q)) at ht
  change C*((ell P a p u0) (allChart P a p q)-(ell P a p u0) (allChart P a p x.val)) ≤
    K*((ell P a p u0) (allChart P a p q)-(ell P a p u0) (allChart P a p x.val)) at hps
  change C*((ell P a p u0) (allChart P a p y.val)-(ell P a p u0) (allChart P a p q)) ≤
    K*((ell P a p u0) (allChart P a p y.val)-(ell P a p u0) (allChart P a p q)) at hts
  constructor <;> nlinarith [hsx.1,hsy.2]

/-- Main actual-domain construction. At EVERY point of the ORIGINAL fixed
base patch and inside EVERY prescribed native open neighborhood, earn a new
bounded window. All constants/regions precede all source stages. -/
theorem native_causal_window_basis (x : LocalCarrier P a p u0)
    (O : Set (Attached P)) (hO : IsOpen O) (hxO : x.val ∈ O) :
    ∃ U : Set (Attached P), IsOpen U ∧ x.val ∈ U ∧ IsCompact (closure U) ∧
      closure U ⊆ patch P a p u0 ∩ O ∧ nativeVolume P (frontier U) = 0 ∧
      (∀ {y z : LocalCarrier P a p u0} (path : NativePath P a p u0 y z),
        y.val ∈ U → z.val ∈ U → path.trace ⊆ U) ∧
      (∀ n : ℕ, ∀ e : Channel P a p u0 n,
        e ∈ retainedChannels P a p u0 n U ↔
          site P n e.val.1.val ∈ U ∧ site P n e.val.2.val ∈ U) := by
  let A := allChart P a p
  let c : Coord := A x.val
  let W : Set Coord := coordinatePatch P a p u0 ∩ (A.target ∩ A.symm ⁻¹' O)
  have hW : IsOpen W := isOpen_interior.inter (A.symm.isOpen_inter_preimage hO)
  have hcW : c ∈ W := by
    refine ⟨x.property.2,A.map_source x.property.1,?_⟩
    change A.symm (A x.val) ∈ O
    rw [A.left_inv x.property.1]
    exact hxO
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hcW)
  let ε : ℝ := ρ/2
  have hε : 0 < ε := half_pos hρ
  have hsmall : closedBall c ε ⊆ W :=
    (closedBall_subset_ball (half_lt_self hρ)).trans hball
  have hpatch : closedBall c ε ⊆ coordinatePatch P a p u0 := fun u hu => (hsmall hu).1
  have hobs : ∀ u ∈ closedBall c ε, A.symm u ∈ O := fun u hu => (hsmall hu).2.2
  obtain ⟨C,hC,hspeed⟩ := compact_native_causal_speed P a p u0
    (closedBall c ε) (isCompact_closedBall c ε) hpatch
  let K : ℝ := C+1
  have hK : 0 ≤ K := by dsimp [K]; linarith
  have hCK : C ≤ K := by dsimp [K]; linarith
  obtain ⟨r,hr,h3r,hnlevel⟩ := exists_small_null_gauge_level P a p u0 c K ε hε
  have hrε : r ≤ ε := by linarith
  let U := nativeWindow P a p u0 c K r
  have hUo : IsOpen U := nativeWindow_open P a p u0 c K r
  have hxU : x.val ∈ U :=
    ⟨x.property.1,center_mem_diamond (ell P a p u0) c K r hr⟩
  have hcontrol := nativeWindow_compact_control P a p u0 c K r ε hK hrε hpatch O hobs
  have hsource : closure U ⊆ A.source := fun q hq => (hcontrol.2 hq).1.1
  have hfront : nativeVolume P (frontier U) = 0 :=
    measure_mono_null (nativeWindow_frontier_subset_level P a p u0 c K r hsource) hnlevel
  have hreturn : ∀ l r : ℝ, l ≤ r → ∀ arc : NativeArc P a p u0 l r,
      (∀ t ∈ Icc l r, A (arc.curve t) ∈ closedBall c ε) →
      ‖A (arc.curve r)-A (arc.curve l)‖ ≤
        C*(clock P a p u0 (arc.curve r)-clock P a p u0 (arc.curve l)) :=
    fun l r hlr arc hret => compact_arc_return P a p u0
      (closedBall c ε) hpatch C hspeed l r hlr arc hret
  have hpaths : ∀ {y z : LocalCarrier P a p u0} (path : NativePath P a p u0 y z),
      y.val ∈ U → z.val ∈ U → path.trace ⊆ U := by
    intro y z path hy hz
    exact nativeWindow_all_paths P a p u0 c ε C K r hC.le hCK hK h3r hreturn path hy hz
  refine ⟨U,hUo,hxU,hcontrol.1,hcontrol.2,hfront,hpaths,?_⟩
  intro n e
  rw [mem_retained]
  constructor
  · intro hret
    exact ⟨hret (channel_first_mem P a p u0 n e),hret (channel_last_mem P a p u0 n e)⟩
  · rintro ⟨hfirst,hlast⟩
    exact hpaths (chosenPath P a p u0 n e) hfirst hlast

/-- The existing genuine Region carrier is inhabited by the constructed
window; its measurability/null frontier are EARNED, not supplied as inputs. -/
theorem native_causal_region_basis (x : LocalCarrier P a p u0)
    (O : Set (Attached P)) (hO : IsOpen O) (hxO : x.val ∈ O) :
    ∃ R : Region P, IsOpen R.val ∧ x.val ∈ R.val ∧ IsCompact (closure R.val) ∧
      closure R.val ⊆ patch P a p u0 ∩ O ∧
      (∀ {y z : LocalCarrier P a p u0} (path : NativePath P a p u0 y z),
        y.val ∈ R.val → z.val ∈ R.val → path.trace ⊆ R.val) ∧
      (∀ n : ℕ, ∀ e : Channel P a p u0 n,
        e ∈ retainedChannels P a p u0 n R.val ↔
          site P n e.val.1.val ∈ R.val ∧ site P n e.val.2.val ∈ R.val) := by
  obtain ⟨U,hU,hx,hc,hsub,hn,hpaths,hedges⟩ := native_causal_window_basis P a p u0 x O hO hxO
  exact ⟨⟨U,hU.measurableSet,hn⟩,hU,hx,hc,hsub,hpaths,hedges⟩

end SixBirdsQGGR.Continuum.C2KerrNativeCausalWindows
end


