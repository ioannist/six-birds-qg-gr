import SixBirdsQGGR.Continuum.KruskalTwoEndCausalBarriers

/-! P5550 SOURCE ONLY, original V2.C2.FAMILY. SAME full actual two-end quotient,
accepted atlas/scalar and existing proposed metric/barriers. The protocol is
finite joins of the exact genuine globally C1 ActualFutureArc primitives,
with nonzero TRUE Future velocities including endpoints and Omega>=0 on [0,1].
No derivative matching at joins or broader curve-class equivalence is assumed.
Both pasts are defined by reachability of their ACTUAL zero-section images.
Black membership is absence of BOTH pasts WITH explicit admissible Omega>=0;
negative-R extension points are not physical black points by inadmissibility.
No reachability, classifier, horizon sign or frontier endpoint is a field.
No standard-I+, boundary-model, other-family or original C2 completion claim.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology
open scoped Classical Topology Manifold ContDiff RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2KruskalTwoEndCausalGeometry
open C2GlobalSphere C2KruskalConformalEnd C2KruskalTwoEndOverlap
open C2KruskalGluedConformalEnd (nativeOmega)
open C2KruskalTwoEndQuotient
open C2KruskalTwoEndDefiningFunction (conformalFactor factor_native factor_right factor_left
  zeroSection BoundaryParam rightBoundary leftBoundary)
open C2KruskalTwoEndAnalyticDescent
open C2KruskalTwoEndCausalBarriers

variable (M : ℝ) (hM : 0 < M)

/-- Endpoint relation of the actual globally C1 primitives, not an assumed
causal classifier or an imported equality with any older relation. -/
def ActualArcStep (x y : Glued M hM) : Prop :=
  ∃ c : ActualFutureArc M hM, c.curve 0 = x ∧ c.curve 1 = y

/-- Finite joins need no derivative match. The two endpoint conditions ensure
that even empty paths are allowed only in the declared Omega>=0 domain. -/
def ActualCausal (x y : Glued M hM) : Prop :=
  (0 : ℝ) ≤ conformalFactor M hM x ∧ (0 : ℝ) ≤ conformalFactor M hM y ∧
    Relation.ReflTransGen (ActualArcStep M hM) x y

private theorem actual_causal_refl (q : Glued M hM) (hq : (0 : ℝ) ≤ conformalFactor M hM q) :
    ActualCausal M hM q q := ⟨hq, hq, Relation.ReflTransGen.refl⟩

private theorem actual_causal_arc (c : ActualFutureArc M hM) :
    ActualCausal M hM (c.curve 0) (c.curve 1) :=
  ⟨c.completionRange 0 (by norm_num), c.completionRange 1 (by norm_num),
    Relation.ReflTransGen.single ⟨c, rfl, rfl⟩⟩

/-- Both independently earned barriers survive EVERY declared finite join. -/
theorem actual_causal_barrier_preserved (i : Fin 2) {x y : Glued M hM}
    (hxy : ActualCausal M hM x y) (hx : x ∈ Barrier M hM i) : y ∈ Barrier M hM i := by
  have hp := hxy.2.2
  clear hxy
  revert hx
  induction hp using Relation.ReflTransGen.trans_induction_on with
  | refl q => intro hx; exact hx
  | single h =>
    intro hx
    rcases h with ⟨c, h0, h1⟩
    have hi := actual_arc_barrier_forward_invariant M hM c i 0 1
      (by norm_num) (by norm_num) zero_le_one
    rw [h0, h1] at hi
    exact hi hx
  | trans hab hbc ihab ihbc => intro hx; exact ihbc (ihab hx)

/-- `false` selects the literal right injection, `true` the literal left.
This active operation selector adds no point to the existing carrier. -/
def endMap (b : Bool) : EndSpace → Glued M hM :=
  if b then intoLeft M hM else intoRight M hM

def endZero (b : Bool) (a : BoundaryParam) : Glued M hM :=
  endMap M hM b (zeroSection a)

def EndBoundary (b : Bool) : Set (Glued M hM) := Set.range (endZero M hM b)

theorem actual_boundary_ranges :
    EndBoundary M hM false = rightBoundary M hM ∧
    EndBoundary M hM true = leftBoundary M hM := ⟨rfl, rfl⟩

/-- Independently defined past of ONE specified actual zero component. -/
def ActualPast (b : Bool) (q : Glued M hM) : Prop :=
  ∃ y : Glued M hM, y ∈ EndBoundary M hM b ∧ ActualCausal M hM q y

def ActualRightPast (q : Glued M hM) : Prop := ActualPast M hM false q
def ActualLeftPast (q : Glued M hM) : Prop := ActualPast M hM true q

def barrierIndex (b : Bool) : Fin 2 := if b then 1 else 0

private theorem endMap_factor (b : Bool) (z : EndSpace) :
    conformalFactor M hM (endMap M hM b z) = omega z := by
  cases b
  · exact factor_right M hM z
  · exact factor_left M hM z

private theorem zero_boundary_factor (b : Bool) {q : Glued M hM}
    (hq : q ∈ EndBoundary M hM b) : conformalFactor M hM q = (0 : ℝ) := by
  rcases hq with ⟨a, rfl⟩
  exact endMap_factor M hM b (zeroSection a)

private theorem boundary_not_in_barrier (b : Bool) {q : Glued M hM}
    (hq : q ∈ EndBoundary M hM b) : q ∉ Barrier M hM (barrierIndex b) := by
  rcases hq with ⟨a, rfl⟩
  cases b
  · intro h
    have hh := ((barrier_right_iff M hM 0 (zeroSection a)).mp h).1
    norm_num at hh
  · intro h
    have hh := ((barrier_left_iff M hM 1 (zeroSection a)).mp h).1
    norm_num at hh

private theorem native_factor_positive (x : FullTarget) :
    (0 : ℝ) < conformalFactor M hM (intoNative M hM x) := by
  rw [factor_native]
  exact inv_pos.mpr (productRadius_positive M hM x.property)

private theorem past_native_necessary (b : Bool) (x : FullTarget)
    (hx : ActualPast M hM b (intoNative M hM x)) : x.val.1 (barrierIndex b) < (0 : ℝ) := by
  rcases hx with ⟨y, hy, hxy⟩
  by_contra hn
  have hi : intoNative M hM x ∈ Barrier M hM (barrierIndex b) :=
    (barrier_native_iff M hM _ x).mpr (le_of_not_gt hn)
  exact boundary_not_in_barrier M hM b hy (actual_causal_barrier_preserved M hM _ hxy hi)

/-- Same actual sphere point, fixed u and exactly R(t)=Rinitial*(1-t). -/
def endSegment (z : EndSpace) (t : ℝ) : EndSpace :=
  (z.1 + t • angles 0 (-omega z), z.2)

def segmentVelocity (z : EndSpace) (t : ℝ) : Native (endSegment z t) :=
  (angles 0 (-omega z), 0)

private theorem segment_R (z : EndSpace) (t : ℝ) :
    omega (endSegment z t) = omega z * (1 - t) := by
  simp (config := {congrConsts := false}) [endSegment, omega, angles]
  ring

private theorem segment_zero (z : EndSpace) : endSegment z 0 = z := by
  simp (config := {congrConsts := false}) [endSegment]

private theorem zero_section_return (z : EndSpace) (hz : omega z = (0 : ℝ)) :
    zeroSection (z.1 0, z.2) = z := by
  apply Prod.ext
  · ext i
    fin_cases i
    · rfl
    · exact hz.symm
  · rfl

private theorem segment_terminal_mem (b : Bool) (z : EndSpace) :
    endMap M hM b (endSegment z 1) ∈ EndBoundary M hM b := by
  have hz : omega (endSegment z 1) = (0 : ℝ) := by rw [segment_R]; ring
  refine ⟨((endSegment z 1).1 0, (endSegment z 1).2), ?_⟩
  exact congrArg (endMap M hM b) (zero_section_return _ hz)

private theorem endMap_analytic (b : Bool) : ContMDiff I I ω (endMap M hM b) := by
  cases b
  · exact intoRight_analytic M hM
  · exact intoLeft_analytic M hM

private theorem segment_analytic (z : EndSpace) : ContMDiff 𝓘(ℝ,ℝ) I ω (endSegment z) := by
  have hr : ContDiff ℝ ω (fun t : ℝ => z.1 + t • angles 0 (-omega z)) := by fun_prop
  exact hr.contMDiff.prodMk contMDiff_const

private theorem segment_mfderiv (z : EndSpace) (t : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) I (endSegment z) t 1 = segmentVelocity z t := by
  have hr : HasDerivAt (fun s : ℝ => z.1 + s • angles 0 (-omega z)) (angles 0 (-omega z)) t := by
    simpa (config := {congrConsts := false}) only [one_smul, zero_add] using
      (hasDerivAt_const t z.1).add ((hasDerivAt_id t).smul_const (angles 0 (-omega z)))
  have hp := mfderiv_prodMk hr.differentiableAt.mdifferentiableAt
    (mdifferentiableAt_const : MDifferentiableAt 𝓘(ℝ,ℝ) (𝓡 2) (fun _ : ℝ => z.2) t)
  change mfderiv 𝓘(ℝ,ℝ) I (endSegment z) t =
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) (fun s : ℝ => z.1 + s • angles 0 (-omega z)) t).prod
      (mfderiv 𝓘(ℝ,ℝ) (𝓡 2) (fun _ : ℝ => z.2) t) at hp
  rw [hp, mfderiv_eq_fderiv, hr.hasFDerivAt.fderiv, mfderiv_const]
  change ((1 : ℝ) • angles 0 (-omega z), 0) = (angles 0 (-omega z), 0)
  simp (config := {congrConsts := false}) only [one_smul]

private theorem global_segment_velocity (b : Bool) (z : EndSpace) (t : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) I (fun s => endMap M hM b (endSegment z s)) t 1 =
      mfderiv I I (endMap M hM b) (endSegment z t) (segmentVelocity z t) := by
  change mfderiv 𝓘(ℝ,ℝ) I (endMap M hM b ∘ endSegment z) t 1 = _
  rw [mfderiv_comp_apply t
    ((endMap_analytic M hM b).contMDiffAt.mdifferentiableAt (by simp))
    ((segment_analytic z).contMDiffAt.mdifferentiableAt (by simp)) 1, segment_mfderiv]

private theorem segment_fiber_velocity (z : EndSpace) (t : ℝ) :
    actualProductTangentEquiv (endSegment z t) (segmentVelocity z t) =
      (angles 0 (-omega z), 0) := by
  change (angles 0 (-omega z), (manifoldTangentEquiv z.2) 0) = (angles 0 (-omega z), 0)
  exact Prod.ext rfl (map_zero _)

private theorem segment_future (z : EndSpace) (hz : (0 : ℝ) < omega z) (t : ℝ) :
    C2KruskalConformalEnd.Future M (endSegment z t)
      (actualProductTangentEquiv (endSegment z t) (segmentVelocity z t)) := by
  rw [segment_fiber_velocity]
  constructor
  · simp (config := {congrConsts := false}) [C2KruskalConformalEnd.metric, angles, C2GlobalSphere.round]
  · simpa (config := {congrConsts := false}) [C2KruskalConformalEnd.metric,
      C2KruskalConformalEnd.orientation, angles, C2GlobalSphere.round] using neg_nonpos.mpr hz.le

private theorem end_global_return (b : Bool) (z : EndSpace) (X Y : Native z) :
    C2KruskalTwoEndMetricDescent.metric M hM (endMap M hM b z)
      (mfderiv I I (endMap M hM b) z X) (mfderiv I I (endMap M hM b) z Y) =
      C2KruskalConformalEnd.metric M z (actualProductTangentEquiv z X) (actualProductTangentEquiv z Y) ∧
    (C2KruskalTwoEndMetricDescent.Future M hM (endMap M hM b z)
      (mfderiv I I (endMap M hM b) z X) ↔
      C2KruskalConformalEnd.Future M z (actualProductTangentEquiv z X)) := by
  cases b
  · exact C2KruskalTwoEndMetricDescent.actual_right_global_return M hM z X Y
  · exact C2KruskalTwoEndMetricDescent.actual_left_global_return M hM z X Y

private theorem global_segment_nonzero (b : Bool) (z : EndSpace) (hz : (0 : ℝ) < omega z) (t : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) I (fun s => endMap M hM b (endSegment z s)) t 1 ≠ 0 := by
  rw [global_segment_velocity]
  let L : Native (endSegment z t) := (angles 1 0, 0)
  have hL : actualProductTangentEquiv (endSegment z t) L = (angles 1 0, 0) := by
    change (angles 1 0, (manifoldTangentEquiv z.2) 0) = (angles 1 0, 0)
    exact Prod.ext rfl (map_zero _)
  have hg := (end_global_return M hM b (endSegment z t) (segmentVelocity z t) L).1
  rw [segment_fiber_velocity, hL] at hg
  have hv : C2KruskalTwoEndMetricDescent.metric M hM (endMap M hM b (endSegment z t))
      (mfderiv I I (endMap M hM b) (endSegment z t) (segmentVelocity z t))
      (mfderiv I I (endMap M hM b) (endSegment z t) L) = -omega z := by
    simpa (config := {congrConsts := false}) [C2KruskalConformalEnd.metric, angles, C2GlobalSphere.round] using hg
  intro hzero
  rw [hzero] at hv
  change C2KruskalTwoEndMetricDescent.metricBilin M hM (endMap M hM b (endSegment z t)) 0 _ = -omega z at hv
  have hh : (0 : ℝ) = -omega z := by simpa (config := {congrConsts := false}) using hv
  linarith

/-- Constructed actual arc on EITHER literal end for EVERY initial R>0,
including R at or beyond (2M)^-1. True velocity is nonzero at BOTH endpoints. -/
def radialActualArc (b : Bool) (z : EndSpace) (hz : (0 : ℝ) < omega z) : ActualFutureArc M hM where
  curve := fun t => endMap M hM b (endSegment z t)
  regular := ((endMap_analytic M hM b).of_le (by simp (config := {congrConsts := false}) : (1 : WithTop ℕ∞) ≤ ω)).comp
    ((segment_analytic z).of_le (by simp (config := {congrConsts := false}) : (1 : WithTop ℕ∞) ≤ ω))
  future := by
    intro t ht
    rw [global_segment_velocity]
    exact (end_global_return M hM b (endSegment z t) (segmentVelocity z t) (segmentVelocity z t)).2.mpr
      (segment_future M z hz t)
  nonzero := fun t _ => global_segment_nonzero M hM b z hz t
  completionRange := by
    intro t ht
    rw [endMap_factor, segment_R]
    exact mul_nonneg hz.le (sub_nonneg.mpr ht.2)

/-- Literal whole-end radial return, actual corresponding zero-component
endpoint, and strict physical range until the terminal point. -/
theorem actual_radial_end_arc (b : Bool) (z : EndSpace) (hz : (0 : ℝ) < omega z) :
    (radialActualArc M hM b z hz).curve 0 = endMap M hM b z ∧
    (radialActualArc M hM b z hz).curve 1 ∈ EndBoundary M hM b ∧
    (∀ t ∈ Ico (0 : ℝ) 1,
      (0 : ℝ) < conformalFactor M hM ((radialActualArc M hM b z hz).curve t)) := by
  refine ⟨congrArg (endMap M hM b) (segment_zero z), segment_terminal_mem M hM b z, ?_⟩
  intro t ht
  change (0 : ℝ) < conformalFactor M hM (endMap M hM b (endSegment z t))
  rw [endMap_factor, segment_R]
  exact mul_pos hz (sub_pos.mpr ht.2)

private theorem native_end_inverse (b : Bool) (x : FullTarget)
    (hx : x.val.1 (barrierIndex b) < (0 : ℝ)) :
    ∃ z : EndSpace, (0 : ℝ) < omega z ∧ endMap M hM b z = intoNative M hM x := by
  cases b
  · let z := fromNative M hM x
    have hi := (native_inverse_return M hM).2 x hx
    have he : intoNative M hM x = intoRight M hM z :=
      (native_right_eq_iff M hM x z).mpr ⟨hi.1, hi.2⟩
    exact ⟨z, hi.1, he.symm⟩
  · let z := fromNative M hM (nativeSwap x)
    have hu : fullTargetU (nativeSwap x) < (0 : ℝ) := hx
    have hi := (native_inverse_return M hM).2 (nativeSwap x) hu
    have he : intoNative M hM x = intoLeft M hM z :=
      (native_left_eq_iff M hM x z).mpr ⟨hi.1, hi.2⟩
    exact ⟨z, hi.1, he.symm⟩

/-- A genuine actual-manifold boundary arc DIRECTLY from EVERY native U<0
or V<0 point, with no exterior assumption and no native prefix. -/
theorem actual_native_direct_boundary_arc (b : Bool) (x : FullTarget)
    (hx : x.val.1 (barrierIndex b) < (0 : ℝ)) :
    ∃ c : ActualFutureArc M hM,
      c.curve 0 = intoNative M hM x ∧ c.curve 1 ∈ EndBoundary M hM b ∧
      (∀ t ∈ Ico (0 : ℝ) 1, (0 : ℝ) < conformalFactor M hM (c.curve t)) := by
  rcases native_end_inverse M hM b x hx with ⟨z, hz, he⟩
  have hr := actual_radial_end_arc M hM b z hz
  exact ⟨radialActualArc M hM b z hz, hr.1.trans he, hr.2.1, hr.2.2⟩

private theorem past_native_sufficient (b : Bool) (x : FullTarget)
    (hx : x.val.1 (barrierIndex b) < (0 : ℝ)) : ActualPast M hM b (intoNative M hM x) := by
  rcases actual_native_direct_boundary_arc M hM b x hx with ⟨c, h0, h1, hphysical⟩
  exact ⟨c.curve 1, h1, h0 ▸ actual_causal_arc M hM c⟩

/-- Both pasts classified independently from actual barriers and explicit true
boundary arcs, on ALL original native UV<1 and the entire actual sphere. -/
theorem actual_native_causal_past_iff (b : Bool) (x : FullTarget) :
    ActualPast M hM b (intoNative M hM x) ↔ x.val.1 (barrierIndex b) < (0 : ℝ) :=
  ⟨past_native_necessary M hM b x, past_native_sufficient M hM b x⟩

theorem actual_right_causal_past_iff (x : FullTarget) :
    ActualRightPast M hM (intoNative M hM x) ↔ fullTargetU x < (0 : ℝ) :=
  actual_native_causal_past_iff M hM false x

theorem actual_left_causal_past_iff (x : FullTarget) :
    ActualLeftPast M hM (intoNative M hM x) ↔ fullTargetV x < (0 : ℝ) :=
  actual_native_causal_past_iff M hM true x

private theorem end_nonnegative_reaches (b : Bool) (z : EndSpace) (hz : (0 : ℝ) ≤ omega z) :
    ActualPast M hM b (endMap M hM b z) := by
  rcases eq_or_lt_of_le hz with he | hp
  · have hzero : omega z = (0 : ℝ) := he.symm
    have hm : endMap M hM b z ∈ EndBoundary M hM b :=
      ⟨(z.1 0, z.2), congrArg (endMap M hM b) (zero_section_return z hzero)⟩
    refine ⟨endMap M hM b z, hm, actual_causal_refl M hM _ ?_⟩
    simpa (config := {congrConsts := false}) only [endMap_factor, hzero] using (le_rfl : (0 : ℝ) ≤ 0)
  · have hr := actual_radial_end_arc M hM b z hp
    refine ⟨(radialActualArc M hM b z hp).curve 1, hr.2.1, ?_⟩
    exact hr.1 ▸ actual_causal_arc M hM (radialActualArc M hM b z hp)

/-- Physical-domain no-escape predicate. The range condition is essential:
negative-R ambient extension points are retained, but are not admitted states
of this causal protocol and must not become black solely by inadmissibility. -/
def GlobalBlackRegion : Set (Glued M hM) :=
  {q | (0 : ℝ) ≤ conformalFactor M hM q ∧
    ¬ (ActualRightPast M hM q ∨ ActualLeftPast M hM q)}

def NativeBlackRegion : Set FullTarget := intoNative M hM ⁻¹' GlobalBlackRegion M hM

/-- Event horizon means the ACTUAL frontier of the independently defined
no-escape black set in the SAME ambient two-end quotient topology. -/
def EventHorizon : Set (Glued M hM) := frontier (GlobalBlackRegion M hM)

theorem actual_native_black_iff (x : FullTarget) :
    x ∈ NativeBlackRegion M hM ↔ (0 : ℝ) ≤ fullTargetU x ∧ (0 : ℝ) ≤ fullTargetV x := by
  change ((0 : ℝ) ≤ conformalFactor M hM (intoNative M hM x) ∧
    ¬ (ActualRightPast M hM (intoNative M hM x) ∨ ActualLeftPast M hM (intoNative M hM x))) ↔ _
  rw [actual_right_causal_past_iff, actual_left_causal_past_iff]
  constructor
  · rintro ⟨hphysical, h⟩
    exact ⟨le_of_not_gt (fun hU => h (Or.inl hU)), le_of_not_gt (fun hV => h (Or.inr hV))⟩
  · rintro ⟨hU, hV⟩
    exact ⟨(native_factor_positive M hM x).le, fun h => h.elim (not_lt_of_ge hU) (not_lt_of_ge hV)⟩

/-- Global identification is EARNED after the independent reachability
classifiers; it is not the black-set definition. Both whole end charts miss it. -/
theorem global_black_eq_barriers :
    GlobalBlackRegion M hM = barrierU M hM ∩ barrierV M hM := by
  ext q
  constructor
  · intro hq
    rcases cover M hM q with ⟨x, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩
    · have hs := (actual_native_black_iff M hM x).mp hq
      exact ⟨(barrier_native_iff M hM 0 x).mpr hs.1, (barrier_native_iff M hM 1 x).mpr hs.2⟩
    · have hp : ActualRightPast M hM (intoRight M hM z) := end_nonnegative_reaches M hM false z hq.1
      exact False.elim (hq.2 (Or.inl hp))
    · have hp : ActualLeftPast M hM (intoLeft M hM z) := end_nonnegative_reaches M hM true z hq.1
      exact False.elim (hq.2 (Or.inr hp))
  · intro hq
    rcases cover M hM q with ⟨x, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact (actual_native_black_iff M hM x).mpr
        ⟨(barrier_native_iff M hM 0 x).mp hq.1, (barrier_native_iff M hM 1 x).mp hq.2⟩
    · have hh := ((barrier_right_iff M hM 0 z).mp hq.1).1
      norm_num at hh
    · have hh := ((barrier_left_iff M hM 1 z).mp hq.2).1
      norm_num at hh

theorem global_black_closed : IsClosed (GlobalBlackRegion M hM) := by
  rw [global_black_eq_barriers]
  exact (barrier_closed M hM 0).inter (barrier_closed M hM 1)

/-- The explicit admissible no-escape condition forces every resulting black
point into the ACTUAL original native positive image, not just Omega>=0. -/
theorem global_black_physical_image :
    GlobalBlackRegion M hM ⊆ Set.range (intoNative M hM) ∧
    ∀ q ∈ GlobalBlackRegion M hM, (0 : ℝ) < conformalFactor M hM q := by
  have hr : GlobalBlackRegion M hM ⊆ Set.range (intoNative M hM) := by
    intro q hq
    have hb : q ∈ barrierU M hM ∩ barrierV M hM := (global_black_eq_barriers M hM) ▸ hq
    rcases cover M hM q with ⟨x, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact ⟨x, rfl⟩
    · have hh := ((barrier_right_iff M hM 0 z).mp hb.1).1
      norm_num at hh
    · have hh := ((barrier_left_iff M hM 1 z).mp hb.2).1
      norm_num at hh
  refine ⟨hr, ?_⟩
  intro q hq
  rcases hr hq with ⟨x, rfl⟩
  exact native_factor_positive M hM x

theorem global_black_native_return :
    GlobalBlackRegion M hM = intoNative M hM '' NativeBlackRegion M hM := by
  ext q
  constructor
  · intro hq
    rcases (global_black_physical_image M hM).1 hq with ⟨x, rfl⟩
    exact ⟨x, hq, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx

private theorem native_black_closed : IsClosed (NativeBlackRegion M hM) :=
  (global_black_closed M hM).preimage (actual_open_embeddings M hM).1.continuous

private theorem positive_native_interior (x : FullTarget)
    (hU : (0 : ℝ) < fullTargetU x) (hV : (0 : ℝ) < fullTargetV x) :
    x ∈ interior (NativeBlackRegion M hM) := by
  let W : Set FullTarget := {y | (0 : ℝ) < fullTargetU y ∧ (0 : ℝ) < fullTargetV y}
  have hW : IsOpen W :=
    (isOpen_lt continuous_const continuous_fullTargetU).inter (isOpen_lt continuous_const continuous_fullTargetV)
  apply mem_interior.mpr
  refine ⟨W, ?_, hW, ⟨hU, hV⟩⟩
  intro y hy
  exact (actual_native_black_iff M hM y).mpr ⟨hy.1.le, hy.2.le⟩

private theorem U_axis_closure_complement (x : FullTarget)
    (hU : fullTargetU x = (0 : ℝ)) (hV : (0 : ℝ) ≤ fullTargetV x) :
    x ∈ closure (NativeBlackRegion M hM)ᶜ := by
  apply mem_closure_of_tendsto (coordinateEscapeUApproach_tendsto x hU hV)
  apply Filter.Eventually.of_forall
  intro n hn
  have hs := ((actual_native_black_iff M hM _).mp hn).1
  change (0 : ℝ) ≤ negativeCoordinateStep n at hs
  exact (not_lt_of_ge hs) (negativeCoordinateStep_neg n)

private theorem V_axis_closure_complement (x : FullTarget)
    (hV : fullTargetV x = (0 : ℝ)) (hU : (0 : ℝ) ≤ fullTargetU x) :
    x ∈ closure (NativeBlackRegion M hM)ᶜ := by
  apply mem_closure_of_tendsto (coordinateEscapeVApproach_tendsto x hV hU)
  apply Filter.Eventually.of_forall
  intro n hn
  have hs := ((actual_native_black_iff M hM _).mp hn).2
  change (0 : ℝ) ≤ negativeCoordinateStep n at hs
  exact (not_lt_of_ge hs) (negativeCoordinateStep_neg n)

/-- Exact ACTUAL native frontier, earned from reachability-defined black
membership, strict-positive interiors and genuine negative-coordinate limits. -/
theorem actual_native_black_frontier :
    frontier (NativeBlackRegion M hM) =
      {x : FullTarget | (fullTargetU x = (0 : ℝ) ∧ (0 : ℝ) ≤ fullTargetV x) ∨
        (fullTargetV x = (0 : ℝ) ∧ (0 : ℝ) ≤ fullTargetU x)} := by
  ext x
  constructor
  · intro hx
    have hs := (actual_native_black_iff M hM x).mp ((native_black_closed M hM).frontier_subset hx)
    by_cases hU : fullTargetU x = (0 : ℝ)
    · exact Or.inl ⟨hU, hs.2⟩
    · by_cases hV : fullTargetV x = (0 : ℝ)
      · exact Or.inr ⟨hV, hs.1⟩
      · have hpU : (0 : ℝ) < fullTargetU x := lt_of_le_of_ne hs.1 (Ne.symm hU)
        have hpV : (0 : ℝ) < fullTargetV x := lt_of_le_of_ne hs.2 (Ne.symm hV)
        exact False.elim (hx.2 (positive_native_interior M hM x hpU hpV))
  · intro hx
    rw [frontier_eq_closure_inter_closure]
    rcases hx with ⟨hU, hV⟩ | ⟨hV, hU⟩
    · have hm := (actual_native_black_iff M hM x).mpr
        ⟨by simpa (config := {congrConsts := false}) only [hU] using (le_rfl : (0 : ℝ) ≤ 0), hV⟩
      exact ⟨subset_closure hm, U_axis_closure_complement M hM x hU hV⟩
    · have hm := (actual_native_black_iff M hM x).mpr
        ⟨hU, by simpa (config := {congrConsts := false}) only [hV] using (le_rfl : (0 : ℝ) ≤ 0)⟩
      exact ⟨subset_closure hm, V_axis_closure_complement M hM x hV hU⟩

/-- Whole-source openness transports the ACTUAL global frontier exactly to
the native frontier, not merely an ambient-product sign boundary. -/
theorem global_frontier_native_preimage :
    intoNative M hM ⁻¹' EventHorizon M hM = frontier (NativeBlackRegion M hM) :=
  (actual_open_embeddings M hM).1.isOpenMap.preimage_frontier_eq_frontier_preimage
    (actual_open_embeddings M hM).1.continuous (GlobalBlackRegion M hM)

/-- The ACTUAL quotient event frontier has no end-chart points. It is exactly
the two native future half-axes, with all sphere points retained. -/
theorem actual_global_event_horizon :
    EventHorizon M hM = intoNative M hM ''
      {x : FullTarget | (fullTargetU x = (0 : ℝ) ∧ (0 : ℝ) ≤ fullTargetV x) ∨
        (fullTargetV x = (0 : ℝ) ∧ (0 : ℝ) ≤ fullTargetU x)} := by
  ext q
  constructor
  · intro hq
    have hb := (global_black_closed M hM).frontier_subset hq
    rcases (global_black_physical_image M hM).1 hb with ⟨x, rfl⟩
    have hn : x ∈ frontier (NativeBlackRegion M hM) :=
      (Set.ext_iff.mp (global_frontier_native_preimage M hM) x).mp hq
    rw [actual_native_black_frontier] at hn
    exact ⟨x, hn, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hn : x ∈ frontier (NativeBlackRegion M hM) := by
      rw [actual_native_black_frontier]
      exact hx
    exact (Set.ext_iff.mp (global_frontier_native_preimage M hM) x).mpr hn

/-- Exact native intersection of the two resulting horizon halves is the
WHOLE actual bifurcation sphere, including both poles. -/
theorem actual_native_horizon_intersection :
    ({x : FullTarget | fullTargetU x = (0 : ℝ) ∧ (0 : ℝ) ≤ fullTargetV x} ∩
      {x : FullTarget | fullTargetV x = (0 : ℝ) ∧ (0 : ℝ) ≤ fullTargetU x}) =
        Set.range fullTargetBifurcation := by
  ext x
  constructor
  · rintro ⟨hU, hV⟩
    refine ⟨x.val.2, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · ext i
      fin_cases i
      · exact hU.1.symm
      · exact hV.1.symm
    · rfl
  · rintro ⟨p, rfl⟩
    constructor <;> constructor <;> norm_num [fullTargetBifurcation, fullTargetU, fullTargetV, bifurcationSphere, angles]

/-- Actual quotient intersection, using the earned native injection equality
return; the common sphere is never collapsed or angular-chart restricted. -/
theorem actual_global_horizon_intersection :
    (intoNative M hM '' {x : FullTarget | fullTargetU x = (0 : ℝ) ∧ (0 : ℝ) ≤ fullTargetV x}) ∩
      (intoNative M hM '' {x : FullTarget | fullTargetV x = (0 : ℝ) ∧ (0 : ℝ) ≤ fullTargetU x}) =
        Set.range (fun p : Sphere => intoNative M hM (fullTargetBifurcation p)) := by
  ext q
  constructor
  · rintro ⟨⟨x, hx, he⟩, ⟨y, hy, hf⟩⟩
    have hxy : x = y := (native_eq_iff M hM x y).mp (he.trans hf.symm)
    have hm : x ∈ Set.range fullTargetBifurcation := by
      rw [← actual_native_horizon_intersection]
      exact ⟨hx, hxy.symm ▸ hy⟩
    rcases hm with ⟨p, hp⟩
    exact ⟨p, (congrArg (intoNative M hM) hp).trans he⟩
  · rintro ⟨p, rfl⟩
    have hm : fullTargetBifurcation p ∈
        {x : FullTarget | fullTargetU x = (0 : ℝ) ∧ (0 : ℝ) ≤ fullTargetV x} ∩
        {x : FullTarget | fullTargetV x = (0 : ℝ) ∧ (0 : ℝ) ≤ fullTargetU x} := by
      rw [actual_native_horizon_intersection]
      exact ⟨p, rfl⟩
    exact ⟨⟨_, hm.1, rfl⟩, ⟨_, hm.2, rfl⟩⟩

end SixBirdsQGGR.Continuum.C2KruskalTwoEndCausalGeometry

end
