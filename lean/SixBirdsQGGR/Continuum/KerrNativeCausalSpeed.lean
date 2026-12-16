import SixBirdsQGGR.Continuum.KerrNativeTimelikeSampling
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
P5726, original V2.C2.FAMILY / V2.C2.JOINT. SOURCE ONLY, UNCOMPILED.
Actual local quantitative causal speed for the accepted native Kerr clock.
The compact space used below is a finite-dimensional coordinate ball times
the coordinate unit sphere, never a properness assertion about Attached P.
The actual metric, orientation, chart and clock are unchanged.
Root owns compilation, complete-owner checks, and exported-axiom qualification.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function Metric IsManifold
open scoped Classical Topology Manifold ContDiff BigOperators

namespace SixBirdsQGGR.Continuum.C2KerrNativeCausalSpeed
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAttachedMetric C2KerrAllChartLocalConnection
open C2KerrNativeEulerCoordinates (CoordinateModel)
open C2KerrAttachedGlobalOrientation (globalField globalField_timelike)
open C2KerrAttachedFutureCone (native_causal_timelike_pairing_ne_zero
  native_causal_cone_transitive)
open C2KerrNativeLocalOrders C2KerrNativeTimelikeSampling

variable (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)

/-- Weak orientation is closed; on nonzero causal vectors it is genuinely
strict, by the ACTUAL Lorentz-signature causal/timelike pairing theorem. -/
theorem coordinate_weak_future_strict (u v : Coord)
    (hu : u∈(allChart P a p).target) (hv : v≠0)
    (hn : coordinateNorm P a p u v≤0)
    (ho : coordinateOrientation P a p u v≤0) :
    Future P (allParameter P a p u) (allDerivativeEquiv P a p u hu v) := by
  have hvn : allDerivativeEquiv P a p u hu v≠0 := by
    intro he
    apply hv
    apply (allDerivativeEquiv P a p u hu).injective
    simpa (config := {congrConsts := false}) only [map_zero] using he
  have hnn : metric P (allParameter P a p u)
      (allDerivativeEquiv P a p u hu v) (allDerivativeEquiv P a p u hu v)≤0 := by
    rwa [coordinateNorm_return P a p u v hu]
  have hon : metric P (allParameter P a p u)
      (allDerivativeEquiv P a p u hu v) (globalField P (allParameter P a p u))≤0 := by
    rwa [coordinateOrientation_return P a p u v hu]
  exact ⟨hvn,hnn,lt_of_le_of_ne hon
    (native_causal_timelike_pairing_ne_zero P _ _ _ hnn hvn
      (globalField_timelike P _))⟩

/-- Direct actual metric return to the frozen scalar form. No nearby
metric or endpoint readout is added to the observation interface. -/
theorem coordinate_clock_positive (u0 u v : Coord)
    (hu : u∈coordinatePatch P a p u0)
    (hf : Future P (allParameter P a p u)
      (allDerivativeEquiv P a p u (interior_subset hu).1 v)) :
    0<clockForm (frozenCovector P a p u0) v := by
  let c := frozenCovector P a p u0
  have hg := interior_subset hu
  let e := allDerivativeEquiv P a p u hg.1
  let A := e (raised P a p c u)
  have hA : metric P (allParameter P a p u) A A<0 := by
    rw [raised_norm_return P a p c u hg.1]
    exact hg.2.1
  have hTA : metric P (allParameter P a p u)
      (globalField P (allParameter P a p u)) A<0 := by
    rw [raised_orientation_return P a p c u hg.1]
    exact hg.2.2
  have hXA := native_causal_cone_transitive P (allParameter P a p u) (e v)
    (globalField P (allParameter P a p u)) A hf.2.1 hf.1
    (globalField_timelike P _) hA hf.2.2 hTA
  have he : metric P (allParameter P a p u) (e v) A=∑ i : Fin 4,v i*c i := by
    change metric P (allParameter P a p u)
      (allDerivativeEquiv P a p u hg.1 v)
      (allDerivativeEquiv P a p u hg.1 (raised P a p c u))=_
    rw [lowering_pairing P a p u hg.1,lowering_raised P a p c u hg.1]
  rw [clockForm_apply]
  exact neg_pos.mpr (he ▸ hXA)

theorem coordinateNorm_smul (u v : Coord) (s : ℝ) :
    coordinateNorm P a p u (s • v)=s^2*coordinateNorm P a p u v := by
  unfold coordinateNorm
  rw [map_smul]
  simp (config := {congrConsts := false}) only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem coordinateOrientation_smul (u v : Coord) (s : ℝ) :
    coordinateOrientation P a p u (s • v)=s*coordinateOrientation P a p u v := by
  unfold C2KerrNativeTimelikeSampling.coordinateOrientation
  simp (config := {congrConsts := false}) only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Uniform positive clock on the compact NORMALIZED actual closed future
cone. Its closedness uses weak orientation; strictness is earned above.
Only coordinate finite-dimensional compactness enters. -/
theorem unit_clock_lower_bound (u0 : Coord) (ε : ℝ)
    (hpatch : closedBall u0 ε⊆coordinatePatch P a p u0) :
    ∃ δ : ℝ,0<δ ∧ ∀ u∈closedBall u0 ε,∀ v : Coord,‖v‖=1 →
      coordinateNorm P a p u v≤0 → coordinateOrientation P a p u v≤0 →
      δ≤clockForm (frozenCovector P a p u0) v := by
  let K : Set (Coord × Coord) := closedBall u0 ε ×ˢ sphere (0 : Coord) 1
  have hK : IsCompact K := (isCompact_closedBall u0 ε).prod (isCompact_sphere (0 : Coord) 1)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hN : Continuous (fun z : K => coordinateNorm P a p z.val.1 z.val.2) := by
    have h : ContinuousOn (fun z : Coord × Coord => coordinateNorm P a p z.1 z.2) K := by
      intro z hz
      exact (coordinateNorm_continuousAt P a p z.1 z.2
        (interior_subset (hpatch hz.1)).1).continuousWithinAt
    exact h.restrict
  have hO : Continuous (fun z : K => coordinateOrientation P a p z.val.1 z.val.2) := by
    have h : ContinuousOn (fun z : Coord × Coord => coordinateOrientation P a p z.1 z.2) K := by
      intro z hz
      exact (coordinateOrientation_continuousAt P a p z.1 z.2
        (interior_subset (hpatch hz.1)).1).continuousWithinAt
    exact h.restrict
  let S : Set K := {z | coordinateNorm P a p z.val.1 z.val.2≤0 ∧
    coordinateOrientation P a p z.val.1 z.val.2≤0}
  have hS : IsClosed S :=
    (isClosed_le hN continuous_const).inter (isClosed_le hO continuous_const)
  have hcompact : IsCompact S := hS.isCompact
  let f : K → ℝ := fun z => clockForm (frozenCovector P a p u0) z.val.2
  have hf : Continuous f := (clockForm _).continuous.comp (continuous_snd.comp continuous_subtype_val)
  have hpos : ∀ z∈S,0<f z := by
    intro z hz
    have hunit : ‖z.val.2‖=1 := by
      simpa (config := {congrConsts := false}) only [mem_sphere,dist_zero_right] using z.property.2
    have hne : z.val.2≠0 := by intro he; simpa (config := {congrConsts := false}) [he] using hunit
    exact coordinate_clock_positive P a p u0 z.val.1 z.val.2 (hpatch z.property.1)
      (coordinate_weak_future_strict P a p z.val.1 z.val.2
        (interior_subset (hpatch z.property.1)).1 hne hz.1 hz.2)
  obtain ⟨δ,hδ,hlower⟩ := hcompact.exists_forall_le' hf.continuousOn hpos
  refine ⟨δ,hδ,?_⟩
  intro u hu v hv hn ho
  let z : K := ⟨(u,v),hu,by simpa (config := {congrConsts := false}) only [mem_sphere,dist_zero_right] using hv⟩
  exact hlower z ⟨hn,ho⟩

/-- The central quantitative modulus, on the actual metric cone and frozen
native clock, for every accepted chart (including pole/corner charts).
This also covers v=0 and uses weak orientation for a closed conclusion. -/
theorem local_coordinate_causal_speed (u0 : Coord)
    (hu0 : u0∈(allChart P a p).target) :
    ∃ ε : ℝ,0<ε ∧ ∃ C : ℝ,0<C ∧
      closedBall u0 ε⊆coordinatePatch P a p u0 ∧
      ∀ u∈closedBall u0 ε,∀ v : Coord,
        coordinateNorm P a p u v≤0 → coordinateOrientation P a p u v≤0 →
        ‖v‖≤C*clockForm (frozenCovector P a p u0) v := by
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp
    (isOpen_interior.mem_nhds (base_mem_coordinatePatch P a p u0 hu0))
  let ε := ρ/2
  have hε : 0<ε := half_pos hρ
  have hpatch : closedBall u0 ε⊆coordinatePatch P a p u0 :=
    (closedBall_subset_ball (half_lt_self hρ)).trans hball
  obtain ⟨δ,hδ,hlower⟩ := unit_clock_lower_bound P a p u0 ε hpatch
  refine ⟨ε,hε,δ⁻¹,inv_pos.mpr hδ,hpatch,?_⟩
  intro u hu v hn ho
  by_cases hv : v=0
  · simp (config := {congrConsts := false}) [hv]
  have hnv : 0<‖v‖ := norm_pos_iff.mpr hv
  let w : Coord := ‖v‖⁻¹ • v
  have hw : ‖w‖=1 := by
    dsimp [w]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hnv.le),inv_mul_cancel₀ hnv.ne']
  have hwn : coordinateNorm P a p u w≤0 := by
    rw [coordinateNorm_smul]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn
  have hwo : coordinateOrientation P a p u w≤0 := by
    rw [coordinateOrientation_smul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hnv.le) ho
  have hh := hlower u hu w hw hwn hwo
  have hclock : clockForm (frozenCovector P a p u0) w=
      clockForm (frozenCovector P a p u0) v/‖v‖ := by
    simp (config := {congrConsts := false}) only [w,map_smul,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rw [hclock] at hh
  have hmul : δ*‖v‖≤clockForm (frozenCovector P a p u0) v :=
    (le_div_iff₀ hnv).mp hh
  calc
    ‖v‖=δ⁻¹*(δ*‖v‖) := by rw [←mul_assoc,inv_mul_cancel₀ hδ.ne',one_mul]
    _≤δ⁻¹*clockForm (frozenCovector P a p u0) v :=
      mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hδ.le)

/-- Target 1 in literal genuine-native-Future form. The target-membership
proof is constructed from small-ball retention, never supplied as a bridge. -/
theorem local_native_causal_speed (u0 : Coord)
    (hu0 : u0∈(allChart P a p).target) :
    ∃ ε : ℝ,0<ε ∧ ∃ C : ℝ,0<C ∧
      ∃ hpatch : closedBall u0 ε⊆coordinatePatch P a p u0,
      ∀ u (hu : u∈closedBall u0 ε) (v : Coord),
        Future P (allParameter P a p u)
          (allDerivativeEquiv P a p u (interior_subset (hpatch hu)).1 v) →
        ‖v‖≤C*clockForm (frozenCovector P a p u0) v := by
  obtain ⟨ε,hε,C,hC,hpatch,hspeed⟩ := local_coordinate_causal_speed P a p u0 hu0
  refine ⟨ε,hε,C,hC,hpatch,?_⟩
  intro u hu v hf
  apply hspeed u hu v
  · rw [←coordinateNorm_return P a p u v (interior_subset (hpatch hu)).1]
    exact hf.2.1
  · rw [←coordinateOrientation_return P a p u v (interior_subset (hpatch hu)).1]
    exact hf.2.2.le

/-- Independent elementary endpoint law for the sup norm. The two scalar
barriers C*g ± coordinate_i(f) are monotone. No native integration theorem
or rectifiability/length premise is used. -/
theorem endpoint_bound_of_derivative_bound
    (l r C : ℝ) (hlr : l≤r) (f vf : ℝ → Coord) (g vg : ℝ → ℝ)
    (hf : ∀ t∈Icc l r,HasDerivAt f (vf t) t)
    (hg : ∀ t∈Icc l r,HasDerivAt g (vg t) t)
    (hbound : ∀ t∈Icc l r,‖vf t‖≤C*vg t) :
    ‖f r-f l‖≤C*(g r-g l) := by
  apply (pi_norm_le_iff_of_nonempty (f r-f l)).mpr
  intro i
  have hcoord (t : ℝ) (ht : t∈Icc l r) :
      HasDerivAt (fun s => f s i) (vf t i) t := by
    exact (ContinuousLinearMap.proj (R:=ℝ) i).hasFDerivAt.comp_hasDerivAt t (hf t ht)
  have hminus (t : ℝ) (ht : t∈Icc l r) :
      HasDerivAt (fun s => C*g s-f s i) (C*vg t-vf t i) t :=
    ((hg t ht).const_mul C).sub (hcoord t ht)
  have hplus (t : ℝ) (ht : t∈Icc l r) :
      HasDerivAt (fun s => C*g s+f s i) (C*vg t+vf t i) t :=
    ((hg t ht).const_mul C).add (hcoord t ht)
  have hb (t : ℝ) (ht : t∈Icc l r) : |vf t i|≤C*vg t := by
    exact (show |vf t i|≤‖vf t‖ from norm_le_pi_norm (vf t) i).trans (hbound t ht)
  have hm : MonotoneOn (fun s => C*g s-f s i) (Icc l r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc l r)
    · exact fun t ht => (hminus t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hminus t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hminus t (interior_subset ht)).deriv]
      have hh := (abs_le.mp (hb t (interior_subset ht))).2
      linarith
  have hp : MonotoneOn (fun s => C*g s+f s i) (Icc l r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc l r)
    · exact fun t ht => (hplus t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hplus t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hplus t (interior_subset ht)).deriv]
      have hh := (abs_le.mp (hb t (interior_subset ht))).1
      linarith
  have hmend := hm (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr) hlr
  have hpend := hp (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr) hlr
  change |f r i-f l i|≤C*(g r-g l)
  rw [abs_le]
  constructor <;> linarith

namespace NativeArc
variable {P a p} {u0 : Coord} {l r : ℝ}

theorem coordinate_derivative (arc : NativeArc P a p u0 l r) (t : ℝ)
    (ht : t∈Icc l r) :
    HasDerivAt (fun s => allChart P a p (arc.curve s))
      (mfderiv ProductModel CoordinateModel (allChart P a p) (arc.curve t)
        (mfderiv 𝓘(ℝ,ℝ) ProductModel arc.curve t 1)) t := by
  have hd := ((allChart_analyticAt P a p (arc.curve t) (arc.retained t ht).1).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have hc := (arc.regular t ht).mdifferentiableAt (by norm_num)
  have hs := (hd.comp t hc.hasMFDerivAt).hasFDerivAt.hasDerivAt
  simpa (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply,hd.mfderiv] using hs

end NativeArc

/-- Targets 1 and 2 together, with a single EARNED ε,C and an honest retained
small-ball hypothesis on the genuine CLOSED native-C1/Future arc. Arbitrary
LocalReach paths retained only in the larger open patch are not asserted. -/
theorem local_native_causal_speed_and_arc_return (u0 : Coord)
    (hu0 : u0∈(allChart P a p).target) :
    ∃ ε : ℝ,0<ε ∧ ∃ C : ℝ,0<C ∧
      (∃ hpatch : closedBall u0 ε⊆coordinatePatch P a p u0,
        ∀ u (hu : u∈closedBall u0 ε) (v : Coord),
          Future P (allParameter P a p u)
            (allDerivativeEquiv P a p u (interior_subset (hpatch hu)).1 v) →
          ‖v‖≤C*clockForm (frozenCovector P a p u0) v) ∧
      ∀ l r : ℝ,l≤r → ∀ arc : NativeArc P a p u0 l r,
        (∀ t∈Icc l r,allChart P a p (arc.curve t)∈closedBall u0 ε) →
        ‖allChart P a p (arc.curve r)-allChart P a p (arc.curve l)‖≤
          C*(clock P a p u0 (arc.curve r)-clock P a p u0 (arc.curve l)) := by
  obtain ⟨ε,hε,C,hC,hpatch,hspeed⟩ := local_native_causal_speed P a p u0 hu0
  refine ⟨ε,hε,C,hC,⟨hpatch,hspeed⟩,?_⟩
  intro l r hlr arc hret
  let vf : ℝ → Coord := fun t =>
    mfderiv ProductModel CoordinateModel (allChart P a p) (arc.curve t)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel arc.curve t 1)
  let vg : ℝ → ℝ := fun t =>
    mfderiv ProductModel 𝓘(ℝ,ℝ) (clock P a p u0) (arc.curve t)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel arc.curve t 1)
  apply endpoint_bound_of_derivative_bound l r C hlr
    (fun t => allChart P a p (arc.curve t)) vf
    (fun t => clock P a p u0 (arc.curve t)) vg
    (fun t ht => NativeArc.coordinate_derivative arc t ht)
    (fun t ht => arc.clock_derivative t ht)
  intro t ht
  let u := allChart P a p (arc.curve t)
  have hu := (interior_subset (hpatch (hret t ht))).1
  have hinv : allParameter P a p u=arc.curve t := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).left_inv (arc.retained t ht).1
  have hpush : allDerivativeEquiv P a p u hu (vf t)=
      mfderiv 𝓘(ℝ,ℝ) ProductModel arc.curve t 1 := by
    dsimp [vf]
    rw [←hinv,allChart_derivative_return P a p u hu]
    exact (allDerivativeEquiv P a p u hu).apply_symm_apply _
  have hfuture : Future P (allParameter P a p u)
      (allDerivativeEquiv P a p u hu (vf t)) := by
    rw [hpush,hinv]
    exact arc.future t ht
  have hb := hspeed u (hret t ht) (vf t) hfuture
  have hvg : vg t=clockForm (frozenCovector P a p u0) (vf t) := by
    dsimp [vg,vf]
    rw [(clock_hasMFDerivAt P a p u0 (arc.curve t) (arc.retained t ht)).mfderiv]
    rfl
  simpa (config := {congrConsts := false}) only [hvg] using hb

end SixBirdsQGGR.Continuum.C2KerrNativeCausalSpeed
end
