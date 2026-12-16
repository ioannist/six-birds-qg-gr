import SixBirdsQGGR.Continuum.KerrNativeCausalSpeed
import SixBirdsQGGR.Continuum.KerrNativePathCapacity
import Mathlib.Topology.Order.IntermediateValue

/-!
P5736, original V2.C2.JOINT / V2.C2.FAMILY. SOURCE ONLY, UNCOMPILED.
Earn small-ball retention for the ACTUAL native finite-path alphabet from a
small budget in the SAME frozen clock. No ambient properness or global causal
convexity is used. Root owns every compiler, owner and exported-axiom gate.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function Metric IsManifold
open scoped Classical Topology Manifold ContDiff BigOperators

namespace SixBirdsQGGR.Continuum.C2KerrNativeFirstExit
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAllChartLocalConnection
open C2KerrNativeLocalOrders C2KerrNativePathCapacity C2KerrNativeCausalSpeed

/-- Elementary first contact, using compactness ONLY of a real interval.
Continuity is needed only on the displayed closed interval. -/
theorem first_contact (l r ε : ℝ) (hlr : l ≤ r) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc l r)) (hstart : f l < ε)
    (hex : ∃ t ∈ Icc l r, ε ≤ f t) :
    ∃ t ∈ Icc l r, f t = ε ∧ ∀ s ∈ Icc l t, f s ≤ ε := by
  obtain ⟨b, hb, hfb⟩ := hex
  have hsub : Icc l b ⊆ Icc l r := fun s hs => ⟨hs.1, hs.2.trans hb.2⟩
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hb.1 (hf.mono hsub)
    (show ε ∈ Icc (f l) (f b) from ⟨hstart.le, hfb⟩)
  let T := Icc l r
  letI : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  let S : Set T := {t | f t = ε}
  have hfT : Continuous (fun t : T => f t) := hf.restrict
  have hS : IsClosed S := isClosed_eq hfT continuous_const
  have hK : IsCompact ((Subtype.val : T → ℝ) '' S) :=
    hS.isCompact.image continuous_subtype_val
  have hne : ((Subtype.val : T → ℝ) '' S).Nonempty :=
    ⟨c, ⟨⟨c, hsub hc⟩, hfc, rfl⟩⟩
  obtain ⟨t, ht, hmin⟩ := hK.exists_isLeast hne
  rcases ht with ⟨t, ht, rfl⟩
  refine ⟨t, t.property, ht, ?_⟩
  intro s hs
  by_contra hle
  have hfs : ε < f s := lt_of_not_ge hle
  have hsT : s ∈ Icc l r := ⟨hs.1, hs.2.trans t.property.2⟩
  have hsub' : Icc l s ⊆ Icc l r := fun q hq => ⟨hq.1, hq.2.trans hsT.2⟩
  obtain ⟨q, hq, hfq⟩ := intermediate_value_Icc hs.1 (hf.mono hsub')
    (show ε ∈ Icc (f l) (f s) from ⟨hstart.le, hfs.le⟩)
  have htq : (t : ℝ) ≤ q := hmin ⟨⟨q, hsub' hq⟩, hfq, rfl⟩
  have hst : s = (t : ℝ) := le_antisymm hs.2 (htq.trans hq.2)
  have hfteq : f (t : ℝ) = ε := ht
  rw [hst, hfteq] at hfs
  exact (lt_irrefl ε) hfs

variable (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)
variable (u0 : Coord)

/-- Restrict the actual native arc, inheriting ALL its native hypotheses.
There is no new curve, order relation, tangent alphabet, or reparametrization. -/
def restrictArc {l r s t : ℝ} (arc : NativeArc P a p u0 l r)
    (hsub : Icc s t ⊆ Icc l r) : NativeArc P a p u0 s t where
  curve := arc.curve
  regular q hq := arc.regular q (hsub hq)
  retained q hq := arc.retained q (hsub hq)
  future q hq := arc.future q (hsub hq)

/-- Conditional helper: an independently supplied retained-arc endpoint law
earns retention and EVERY prefix bound from the honest full clock budget.
The final theorems below instantiate this law from actual causal speed. -/
theorem arc_retention_of_retained_return (ε C : ℝ) (hC : 0 ≤ C)
    (hreturn : ∀ l r : ℝ, l ≤ r → ∀ arc : NativeArc P a p u0 l r,
      (∀ t ∈ Icc l r, allChart P a p (arc.curve t) ∈ closedBall u0 ε) →
      ‖allChart P a p (arc.curve r) - allChart P a p (arc.curve l)‖ ≤
        C * (clock P a p u0 (arc.curve r) - clock P a p u0 (arc.curve l)))
    (l r : ℝ) (hlr : l ≤ r) (arc : NativeArc P a p u0 l r)
    (hbudget : ‖allChart P a p (arc.curve l) - u0‖ +
      C * (clock P a p u0 (arc.curve r) - clock P a p u0 (arc.curve l)) < ε) :
    ∀ t ∈ Icc l r,
      ‖allChart P a p (arc.curve t) - u0‖ < ε ∧
      ‖allChart P a p (arc.curve t) - allChart P a p (arc.curve l)‖ ≤
        C * (clock P a p u0 (arc.curve t) - clock P a p u0 (arc.curve l)) := by
  have hmono := arc.clock_strictMonoOn.monotoneOn
  have hcost : 0 ≤ C * (clock P a p u0 (arc.curve r) -
      clock P a p u0 (arc.curve l)) :=
    mul_nonneg hC (sub_nonneg.mpr (arc.clock_endpoints hlr).1)
  have hstart : ‖allChart P a p (arc.curve l) - u0‖ < ε := by linarith
  have hcontinuous : ContinuousOn (fun t => ‖allChart P a p (arc.curve t) - u0‖)
      (Icc l r) := by
    intro t ht
    have hcoord : ContinuousAt (fun s => allChart P a p (arc.curve s)) t :=
      (C2KerrNativeCausalSpeed.NativeArc.coordinate_derivative arc t ht).continuousAt
    exact (hcoord.sub continuousAt_const).norm.continuousWithinAt
  have hret : ∀ t ∈ Icc l r, ‖allChart P a p (arc.curve t) - u0‖ < ε := by
    by_contra h
    push_neg at h
    obtain ⟨t, ht, hhit, hprefix⟩ := first_contact l r ε hlr
      (fun t => ‖allChart P a p (arc.curve t) - u0‖) hcontinuous hstart h
    have hsub : Icc l t ⊆ Icc l r := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
    let pre := restrictArc P a p u0 arc hsub
    have hp : ∀ s ∈ Icc l t, allChart P a p (pre.curve s) ∈ closedBall u0 ε := by
      intro s hs
      exact mem_closedBall_iff_norm.mpr (hprefix s hs)
    have hb := hreturn l t ht.1 pre hp
    have hclock := hmono ht (right_mem_Icc.mpr hlr) ht.2
    have hscaled := mul_le_mul_of_nonneg_left
      (sub_le_sub_right hclock (clock P a p u0 (arc.curve l))) hC
    have htriangle := norm_sub_le_norm_sub_add_norm_sub
      (allChart P a p (arc.curve t)) (allChart P a p (arc.curve l)) u0
    change ‖allChart P a p (arc.curve t) - allChart P a p (arc.curve l)‖ ≤
      C * (clock P a p u0 (arc.curve t) - clock P a p u0 (arc.curve l)) at hb
    linarith
  intro t ht
  refine ⟨hret t ht, ?_⟩
  have hsub : Icc l t ⊆ Icc l r := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  apply hreturn l t ht.1 (restrictArc P a p u0 arc hsub)
  intro s hs
  exact mem_closedBall_iff_norm.mpr (hret s (hsub hs)).le

/-- Every point of the ACTUAL finite trace lies between the endpoint clocks,
including the empty path and every closed segment endpoint. -/
theorem trace_clock_bounds {x y : LocalCarrier P a p u0}
    (path : NativePath P a p u0 x y) :
    ∀ q ∈ path.trace, clock P a p u0 x.val ≤ clock P a p u0 q ∧
      clock P a p u0 q ≤ clock P a p u0 y.val := by
  induction path with
  | nil =>
    intro q hq
    have hqx : q = x.val := mem_singleton_iff.mp hq
    subst q
    exact ⟨le_rfl, le_rfl⟩
  | @snoc y z head last ih =>
    have hyz : clock P a p u0 y.val ≤ clock P a p u0 z.val := by
      have hh := (last.arc.clock_endpoints last.ordered).1
      rwa [last.first, last.last] at hh
    intro q hq
    rcases hq with hq | ⟨t, ht, rfl⟩
    · exact ⟨(ih q hq).1, (ih q hq).2.trans hyz⟩
    · have hmono := last.arc.clock_strictMonoOn.monotoneOn
      have hlo := hmono (left_mem_Icc.mpr last.ordered) ht ht.1
      have hhi := hmono ht (right_mem_Icc.mpr last.ordered) ht.2
      dsimp only at hlo hhi
      rw [last.first] at hlo
      rw [last.last] at hhi
      exact ⟨(local_reach_clock P a p u0 head.reaches).1.trans hlo, hhi⟩

/-- Conditional finite-join helper. The budget is the SAME frozen clock's
endpoint difference, and its additivity pays for every genuine snoc segment.
There is no bound on the finite number of joins. -/
theorem path_retention_of_retained_return (ε C : ℝ) (hC : 0 ≤ C)
    (hreturn : ∀ l r : ℝ, l ≤ r → ∀ arc : NativeArc P a p u0 l r,
      (∀ t ∈ Icc l r, allChart P a p (arc.curve t) ∈ closedBall u0 ε) →
      ‖allChart P a p (arc.curve r) - allChart P a p (arc.curve l)‖ ≤
        C * (clock P a p u0 (arc.curve r) - clock P a p u0 (arc.curve l)))
    {x y : LocalCarrier P a p u0} (path : NativePath P a p u0 x y) :
    ‖allChart P a p x.val - u0‖ +
      C * (clock P a p u0 y.val - clock P a p u0 x.val) < ε →
    ∀ q ∈ path.trace, ‖allChart P a p q - u0‖ < ε ∧
      ‖allChart P a p q - allChart P a p x.val‖ ≤
        C * (clock P a p u0 q - clock P a p u0 x.val) := by
  induction path with
  | nil =>
    intro hbudget q hq
    have hqx : q = x.val := mem_singleton_iff.mp hq
    subst q
    simpa (config := {congrConsts := false}) only [sub_self, mul_zero, add_zero, norm_zero, le_refl, and_true] using hbudget
  | @snoc y z head last ih =>
    intro hbudget
    have hyz : clock P a p u0 y.val ≤ clock P a p u0 z.val := by
      have hh := (last.arc.clock_endpoints last.ordered).1
      rwa [last.first, last.last] at hh
    have hscaled := mul_le_mul_of_nonneg_left
      (sub_le_sub_right hyz (clock P a p u0 x.val)) hC
    have hheadbudget : ‖allChart P a p x.val - u0‖ +
        C * (clock P a p u0 y.val - clock P a p u0 x.val) < ε := by linarith
    have hh := ih hheadbudget
    have hy := (hh y.val head.last_mem).2
    have htriangle := norm_sub_le_norm_sub_add_norm_sub
      (allChart P a p y.val) (allChart P a p x.val) u0
    have hlastbudget : ‖allChart P a p (last.arc.curve last.l) - u0‖ +
        C * (clock P a p u0 (last.arc.curve last.r) -
          clock P a p u0 (last.arc.curve last.l)) < ε := by
      rw [last.first, last.last]
      nlinarith
    have hlast := arc_retention_of_retained_return P a p u0 ε C hC hreturn
      last.l last.r last.ordered last.arc hlastbudget
    intro q hq
    rcases hq with hq | ⟨t, ht, rfl⟩
    · exact hh q hq
    · refine ⟨(hlast t ht).1, ?_⟩
      have hseg := (hlast t ht).2
      rw [last.first] at hseg
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (allChart P a p (last.arc.curve t)) (allChart P a p y.val)
        (allChart P a p x.val)
      nlinarith

/-- The earned instance on EVERY actual physical parameter/chart/base:
actual coordinate patch, true-Future tangent speed, actual finite path trace,
and actual LocalReach endpoint return share ONE earned ε,C. No retention or
endpoint estimate is assumed by this theorem. -/
theorem local_native_path_retention (hu0 : u0 ∈ (allChart P a p).target) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧
      (∃ hpatch : closedBall u0 ε ⊆ coordinatePatch P a p u0,
        ∀ u (hu : u ∈ closedBall u0 ε) (v : Coord),
          Future P (allParameter P a p u)
            (allDerivativeEquiv P a p u (interior_subset (hpatch hu)).1 v) →
          ‖v‖ ≤ C * clockForm (frozenCovector P a p u0) v) ∧
      (∀ {x y : LocalCarrier P a p u0} (path : NativePath P a p u0 x y),
        ‖allChart P a p x.val - u0‖ +
          C * (clock P a p u0 y.val - clock P a p u0 x.val) < ε →
        ∀ q ∈ path.trace, ‖allChart P a p q - u0‖ < ε ∧
          ‖allChart P a p q - allChart P a p x.val‖ ≤
            C * (clock P a p u0 q - clock P a p u0 x.val)) ∧
      (∀ {x y : LocalCarrier P a p u0}, LocalReach P a p u0 x y →
        ‖allChart P a p x.val - u0‖ +
          C * (clock P a p u0 y.val - clock P a p u0 x.val) < ε →
        ‖allChart P a p y.val - u0‖ < ε ∧
          ‖allChart P a p y.val - allChart P a p x.val‖ ≤
            C * (clock P a p u0 y.val - clock P a p u0 x.val)) := by
  obtain ⟨ε, hε, C, hC, hspeed, hreturn⟩ :=
    local_native_causal_speed_and_arc_return P a p u0 hu0
  refine ⟨ε, hε, C, hC, hspeed, ?_, ?_⟩
  · intro x y path hbudget
    exact path_retention_of_retained_return P a p u0 ε C hC.le hreturn path hbudget
  · intro x y hreach hbudget
    obtain ⟨path⟩ := native_path_exists P a p u0 hreach
    exact path_retention_of_retained_return P a p u0 ε C hC.le hreturn
      path hbudget y.val path.last_mem

/-- A convenient honest neighborhood/budget split. The actual trace lies
strictly in the earned ε-ball; every trace point is within the same clock
budget of the original start. The witness constants come from actual speed. -/
theorem local_native_path_half_budget (hu0 : u0 ∈ (allChart P a p).target) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧
      closedBall u0 ε ⊆ coordinatePatch P a p u0 ∧
      ∀ {x y : LocalCarrier P a p u0} (path : NativePath P a p u0 x y),
        ‖allChart P a p x.val - u0‖ < ε / 2 →
        C * (clock P a p u0 y.val - clock P a p u0 x.val) < ε / 2 →
        ∀ q ∈ path.trace, allChart P a p q ∈ ball u0 ε ∧
          ‖allChart P a p q - allChart P a p x.val‖ ≤
            C * (clock P a p u0 y.val - clock P a p u0 x.val) := by
  obtain ⟨ε, hε, C, hC, hspeed, hpath, _⟩ := local_native_path_retention P a p u0 hu0
  refine ⟨ε, hε, C, hC, hspeed.choose, ?_⟩
  intro x y path hstart hcost q hq
  have hb : ‖allChart P a p x.val - u0‖ +
      C * (clock P a p u0 y.val - clock P a p u0 x.val) < ε := by linarith
  have hh := hpath path hb q hq
  refine ⟨mem_ball_iff_norm.mpr hh.1, hh.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (trace_clock_bounds P a p u0 path q hq).2
      (clock P a p u0 x.val)) hC.le

end SixBirdsQGGR.Continuum.C2KerrNativeFirstExit
end
