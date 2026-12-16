import SixBirdsQGGR.Continuum.KruskalGluedConformalEnd
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Lemmas

/-!
P5520 SOURCE ONLY, original milestone V2.C2.FAMILY, P5515 T01--T08.
No compilation, axiom check or target acceptance is claimed. The ONLY owning
scientific import is the accepted actual one-end gluing source. Both end copies
use the WHOLE existing all-real-R EndSpace with the whole actual sphere. The
second native map is the genuine coordinate swap after the actual right map.
CrossRL is defined by POSITIVE actual FullTarget point equality. Its strict
threshold, actual transition and whole-product closed graph are proved below.
No three-piece quotient, atlas, metric, boundary model or causal past is built.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2KruskalTwoEndOverlap
open C2GlobalSphere C2KruskalConformalEnd C2KruskalGluedConformalEnd

private theorem angles_continuous :
    Continuous (fun z : ℝ × ℝ => angles z.1 z.2) := by
  unfold angles
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

private theorem omega_continuous : Continuous omega :=
  (angleProj 1).continuous.comp continuous_fst

private theorem endTime_continuous :
    Continuous (fun z : EndSpace => z.1 0) :=
  (angleProj 0).continuous.comp continuous_fst

/-- Actual coordinate swap on the existing ambient full-sphere product. -/
def swapProduct (x : ProductSpace) : ProductSpace :=
  (angles (x.1 1) (x.1 0), x.2)

private theorem swapProduct_involutive (x : ProductSpace) :
    swapProduct (swapProduct x) = x := by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp (config := {congrConsts := false}) [swapProduct, angles]
  · rfl

private theorem swapProduct_continuous : Continuous swapProduct := by
  have h1 : Continuous (fun x : ProductSpace => x.1 1) :=
    (angleProj 1).continuous.comp continuous_fst
  have h0 : Continuous (fun x : ProductSpace => x.1 0) :=
    (angleProj 0).continuous.comp continuous_fst
  exact (angles_continuous.comp (h1.prodMk h0)).prodMk continuous_snd

private def swapNativePoint (x : FullTarget) : FullTarget :=
  ⟨swapProduct x.val, by
    change x.val.1 1 * x.val.1 0 < (1 : ℝ)
    simpa (config := {congrConsts := false}) only [mul_comm] using x.property⟩

private theorem swapNativePoint_continuous : Continuous swapNativePoint := by
  apply Continuous.subtype_mk
  exact swapProduct_continuous.comp continuous_subtype_val

/-- The actual whole-native homeomorphism; sphere points are unchanged. -/
def nativeSwap : FullTarget ≃ₜ FullTarget where
  toFun := swapNativePoint
  invFun := swapNativePoint
  left_inv := by
    intro x
    apply Subtype.ext
    exact swapProduct_involutive x.val
  right_inv := by
    intro x
    apply Subtype.ext
    exact swapProduct_involutive x.val
  continuous_toFun := swapNativePoint_continuous
  continuous_invFun := swapNativePoint_continuous

theorem nativeSwap_involutive (x : FullTarget) :
    nativeSwap (nativeSwap x) = x := by
  apply Subtype.ext
  exact swapProduct_involutive x.val

theorem nativeSwap_U (x : FullTarget) :
    fullTargetU (nativeSwap x) = fullTargetV x := rfl

theorem nativeSwap_V (x : FullTarget) :
    fullTargetV (nativeSwap x) = fullTargetU x := rfl

theorem nativeSwap_angle (x : FullTarget) : (nativeSwap x).val.2 = x.val.2 := rfl

variable (M : ℝ) (hM : 0 < M)

/-- Exact return of the EXISTING native radius under the actual swap. -/
theorem nativeSwap_radius (x : FullTarget) :
    productRadius M hM (nativeSwap x).val = productRadius M hM x.val := by
  change C2Kruskal.radius M hM (x.val.1 1 * x.val.1 0) =
    C2Kruskal.radius M hM (x.val.1 0 * x.val.1 1)
  rw [mul_comm]

/-- Exact reciprocal-radius return, with no replacement scalar. -/
theorem nativeSwap_omega (x : FullTarget) :
    nativeOmega M hM (nativeSwap x) = nativeOmega M hM x := by
  unfold nativeOmega
  rw [nativeSwap_radius M hM x]

abbrev LeftNative := {x : FullTarget // fullTargetV x < (0 : ℝ)}

/-- Actual restricted native symmetry from the whole U<0 side to V<0. -/
def rightLeftNativeHomeomorph : RightNative ≃ₜ LeftNative where
  toFun := fun x => ⟨nativeSwap x.val, by
    change fullTargetU x.val < (0 : ℝ)
    exact x.property⟩
  invFun := fun x => ⟨nativeSwap x.val, by
    change fullTargetV x.val < (0 : ℝ)
    exact x.property⟩
  left_inv := by
    intro x
    apply Subtype.ext
    exact nativeSwap_involutive x.val
  right_inv := by
    intro x
    apply Subtype.ext
    exact nativeSwap_involutive x.val
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact nativeSwap.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact nativeSwap.continuous.comp continuous_subtype_val

/-- Constructed positive-R/whole-V<0 overlap, using the accepted right overlap. -/
def leftOverlapHomeomorph : PositiveEnd ≃ₜ LeftNative :=
  (overlapHomeomorph M hM).trans rightLeftNativeHomeomorph

def leftOverlap (z : PositiveEnd) : FullTarget :=
  (leftOverlapHomeomorph M hM z).val

def leftNativeOverlap (x : LeftNative) : EndSpace :=
  ((leftOverlapHomeomorph M hM).symm x).val

/-- The left inclusion is literally swap after the existing actual native point. -/
theorem left_overlap_point_return (z : PositiveEnd) :
    leftOverlap M hM z = nativeSwap (nativePoint M hM z.val z.property) := rfl

/-- Its inverse is literally the existing inverse evaluated at the native swap. -/
theorem left_overlap_inverse_return (x : LeftNative) :
    leftNativeOverlap M hM x = fromNative M hM (nativeSwap x.val) := rfl

private theorem left_open : IsOpen {x : FullTarget | fullTargetV x < (0 : ℝ)} :=
  isOpen_lt continuous_fullTargetV continuous_const

private theorem positive_open : IsOpen positiveDomain :=
  isOpen_lt continuous_const omega_continuous

/-- Both actual inverse returns and both ambient OPEN embeddings are earned. -/
theorem actual_left_overlap_homeomorphism :
    (∀ z : PositiveEnd, (leftOverlapHomeomorph M hM).symm
      (leftOverlapHomeomorph M hM z) = z) ∧
    (∀ x : LeftNative, leftOverlapHomeomorph M hM
      ((leftOverlapHomeomorph M hM).symm x) = x) ∧
    IsOpenEmbedding (leftOverlap M hM) ∧
    IsOpenEmbedding (leftNativeOverlap M hM) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    exact (leftOverlapHomeomorph M hM).symm_apply_apply z
  · intro x
    exact (leftOverlapHomeomorph M hM).apply_symm_apply x
  · exact left_open.isOpenEmbedding_subtypeVal.comp
      (leftOverlapHomeomorph M hM).isOpenEmbedding
  · exact positive_open.isOpenEmbedding_subtypeVal.comp
      (leftOverlapHomeomorph M hM).symm.isOpenEmbedding

/-- The actual left native/end graph, expressed through the actual symmetry. -/
def CrossLeft (x : FullTarget) (z : EndSpace) : Prop :=
  Cross M (nativeSwap x) z

theorem crossLeft_iff_native_point (x : FullTarget) (z : EndSpace) :
    CrossLeft M x z ↔ ∃ hz : z ∈ positiveDomain,
      nativeSwap (nativePoint M hM z hz) = x := by
  constructor
  · intro h
    have hp : nativePoint M hM z h.1 = nativeSwap x := Subtype.ext h.2
    exact ⟨h.1, (congrArg nativeSwap hp).trans (nativeSwap_involutive x)⟩
  · rintro ⟨hz, hp⟩
    have he : nativePoint M hM z hz = nativeSwap x :=
      (nativeSwap_involutive (nativePoint M hM z hz)).symm.trans
        (congrArg nativeSwap hp)
    exact ⟨hz, congrArg Subtype.val he⟩

include hM in
/-- The ACTUAL native/left graph is closed on whole FullTarget x EndSpace. -/
theorem left_cross_graph_closed :
    IsClosed {p : FullTarget × EndSpace | CrossLeft M p.1 p.2} := by
  have hf : Continuous (fun p : FullTarget × EndSpace => (nativeSwap p.1, p.2)) :=
    (nativeSwap.continuous.comp continuous_fst).prodMk continuous_snd
  exact (cross_graph_closed M hM).preimage hf

/-- POSITIVE actual FullTarget equality defines the right/left relation.
No equation-based negative-R identifications are inserted by definition. -/
def CrossRL (z w : EndSpace) : Prop :=
  ∃ (hz : z ∈ positiveDomain) (hw : w ∈ positiveDomain),
    nativePoint M hM z hz = nativeSwap (nativePoint M hM w hw)

/-- Coordinate return of that same positive actual-native relation. -/
theorem crossRL_iff_native_coordinates (z w : EndSpace) :
    CrossRL M hM z w ↔ z ∈ positiveDomain ∧ w ∈ positiveDomain ∧
      toNative M z = swapProduct (toNative M w) := by
  constructor
  · rintro ⟨hz, hw, hp⟩
    exact ⟨hz, hw, congrArg Subtype.val hp⟩
  · rintro ⟨hz, hw, hp⟩
    exact ⟨hz, hw, Subtype.ext hp⟩

/-- Exact common-native-point return, useful for the later nine-cell quotient. -/
theorem crossRL_iff_common_native (z w : EndSpace) :
    CrossRL M hM z w ↔ ∃ x : FullTarget, Cross M x z ∧ CrossLeft M x w := by
  constructor
  · rintro ⟨hz, hw, hp⟩
    have he : nativeSwap (nativePoint M hM z hz) = nativePoint M hM w hw :=
      (congrArg nativeSwap hp).trans (nativeSwap_involutive (nativePoint M hM w hw))
    exact ⟨nativePoint M hM z hz, ⟨hz, rfl⟩, ⟨hw, congrArg Subtype.val he.symm⟩⟩
  · rintro ⟨x, hr, hl⟩
    have heR : nativePoint M hM z hr.1 = x := Subtype.ext hr.2
    have heL : nativePoint M hM w hl.1 = nativeSwap x := Subtype.ext hl.2
    have hs : nativeSwap (nativePoint M hM w hl.1) = x :=
      (congrArg nativeSwap heL).trans (nativeSwap_involutive x)
    exact ⟨hr.1, hl.1, heR.trans hs.symm⟩

/-- Positive threshold separating the two attached zero ends from the cross graph. -/
def threshold : ℝ := (2 * M)⁻¹

include hM in
private theorem threshold_pos : (0 : ℝ) < threshold M := by
  unfold threshold
  positivity

/-- Independently read out from coordinates; continuity is only used away from R=0. -/
def crossEquation (z w : EndSpace) : ℝ :=
  C2Kruskal.radialF M (omega z)⁻¹ * Real.exp ((z.1 0 + w.1 0) / (4 * M))

include hM in
private theorem radialF_pos_iff (r : ℝ) :
    (0 : ℝ) < C2Kruskal.radialF M r ↔ r < 2 * M := by
  unfold C2Kruskal.radialF
  rw [mul_pos_iff_of_pos_right (Real.exp_pos _), sub_pos,
    div_lt_one (show (0 : ℝ) < 2 * M by positivity)]

include hM in
private theorem reciprocal_radialF_pos_iff (R : ℝ) (hR : (0 : ℝ) < R) :
    (0 : ℝ) < C2Kruskal.radialF M R⁻¹ ↔ threshold M < R := by
  rw [radialF_pos_iff M hM]
  simpa (config := {congrConsts := false}) only [one_div, threshold] using
    (one_div_lt hR (show (0 : ℝ) < 2 * M by positivity))

private theorem point_omega (z : EndSpace) (hz : z ∈ positiveDomain) :
    nativeOmega M hM (nativePoint M hM z hz) = omega z :=
  ((cross_iff_invariants M hM (nativePoint M hM z hz) z).1 ⟨hz, rfl⟩).2.1

private theorem exp_factor_from_equation (q A u v : ℝ)
    (h : A * Real.exp ((u + v) / q) = (1 : ℝ)) :
    A * Real.exp (u / q) = Real.exp (-(v / q)) := by
  have he : A * (Real.exp (u / q) * Real.exp (v / q)) = (1 : ℝ) := by
    simpa (config := {congrConsts := false}) only [add_div, Real.exp_add] using h
  have hc : Real.exp (v / q) * Real.exp (-(v / q)) = (1 : ℝ) := by
    rw [← Real.exp_add]
    simp (config := {congrConsts := false})
  calc
    A * Real.exp (u / q) =
        A * Real.exp (u / q) * (Real.exp (v / q) * Real.exp (-(v / q))) := by
      rw [hc]
      ring
    _ = (A * (Real.exp (u / q) * Real.exp (v / q))) * Real.exp (-(v / q)) := by ring
    _ = Real.exp (-(v / q)) := by rw [he, one_mul]

/-- NEW HINGE: actual positive native equality iff equal radius/sphere,
strict positive threshold and the literal exponential cross equation. -/
theorem crossRL_iff_invariants (z w : EndSpace) :
    CrossRL M hM z w ↔
      omega z = omega w ∧ z.2 = w.2 ∧ threshold M < omega z ∧
        crossEquation M z w = (1 : ℝ) := by
  constructor
  · rintro ⟨hz, hw, hp⟩
    have hR : omega z = omega w :=
      (point_omega M hM z hz).symm.trans
        ((congrArg (nativeOmega M hM) hp).trans
          ((nativeSwap_omega M hM (nativePoint M hM w hw)).trans
            (point_omega M hM w hw)))
    have hA : z.2 = w.2 := congrArg (fun x : FullTarget => x.val.2) hp
    have hV : -C2Kruskal.radialF M (omega z)⁻¹ * Real.exp (z.1 0 / (4 * M)) =
        -Real.exp (-(w.1 0 / (4 * M))) := congrArg fullTargetV hp
    have hFE : C2Kruskal.radialF M (omega z)⁻¹ * Real.exp (z.1 0 / (4 * M)) =
        Real.exp (-(w.1 0 / (4 * M))) := by nlinarith only [hV]
    have hF : (0 : ℝ) < C2Kruskal.radialF M (omega z)⁻¹ := by
      apply (mul_pos_iff_of_pos_right (Real.exp_pos (z.1 0 / (4 * M)))).mp
      rw [hFE]
      exact Real.exp_pos _
    have hb : threshold M < omega z :=
      (reciprocal_radialF_pos_iff M hM (omega z) hz).mp hF
    have he : crossEquation M z w = (1 : ℝ) := by
      unfold crossEquation
      rw [add_div, Real.exp_add, ← mul_assoc, hFE, ← Real.exp_add]
      simp (config := {congrConsts := false})
    exact ⟨hR, hA, hb, he⟩
  · rintro ⟨hR, hA, hb, he⟩
    have hz : z ∈ positiveDomain := lt_trans (threshold_pos M hM) hb
    have hw : w ∈ positiveDomain := by
      change (0 : ℝ) < omega w
      exact hR ▸ hz
    have he0 : C2Kruskal.radialF M (omega z)⁻¹ *
        Real.exp ((z.1 0 + w.1 0) / (4 * M)) = (1 : ℝ) := he
    have hv := exp_factor_from_equation (4 * M)
      (C2Kruskal.radialF M (omega z)⁻¹) (z.1 0) (w.1 0) he0
    have he1 : C2Kruskal.radialF M (omega z)⁻¹ *
        Real.exp ((w.1 0 + z.1 0) / (4 * M)) = (1 : ℝ) := by
      simpa (config := {congrConsts := false}) only [add_comm] using he0
    have hu := exp_factor_from_equation (4 * M)
      (C2Kruskal.radialF M (omega z)⁻¹) (w.1 0) (z.1 0) he1
    refine ⟨hz, hw, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · ext i
      fin_cases i
      · change -Real.exp (-(z.1 0 / (4 * M))) =
          -C2Kruskal.radialF M (omega w)⁻¹ * Real.exp (w.1 0 / (4 * M))
        rw [← hR]
        nlinarith only [hu]
      · change -C2Kruskal.radialF M (omega z)⁻¹ * Real.exp (z.1 0 / (4 * M)) =
          -Real.exp (-(w.1 0 / (4 * M)))
        nlinarith only [hv]
    · exact hA

/-- The overlap is an actual open subspace of the WHOLE all-real-R end. -/
def transitionDomain : Set EndSpace := {z | threshold M < omega z}
abbrev TransitionEnd := ↥(transitionDomain M)

private theorem transitionDomain_open : IsOpen (transitionDomain M) :=
  isOpen_lt continuous_const omega_continuous

/-- Totalized as a point function only. All continuity/native claims use R>threshold. -/
def transition (z : EndSpace) : EndSpace :=
  (angles (-z.1 0 - 4 * M * Real.log (C2Kruskal.radialF M (omega z)⁻¹))
    (omega z), z.2)

theorem transition_omega (z : EndSpace) : omega (transition M z) = omega z := rfl

theorem transition_angle (z : EndSpace) : (transition M z).2 = z.2 := rfl

theorem transition_involutive (z : EndSpace) : transition M (transition M z) = z := by
  apply Prod.ext
  · ext i
    fin_cases i
    · simp (config := {congrConsts := false}) [transition, omega, angles] <;> ring
    · rfl
  · rfl

private def transitionOn (z : TransitionEnd M) : TransitionEnd M :=
  ⟨transition M z.val, z.property⟩

include hM in
private theorem transitionOn_continuous : Continuous (transitionOn M) := by
  have hR : Continuous (fun z : TransitionEnd M => omega z.val) :=
    omega_continuous.comp continuous_subtype_val
  have hpos : ∀ z : TransitionEnd M, (0 : ℝ) < omega z.val :=
    fun z => lt_trans (threshold_pos M hM) z.property
  have hI := hR.inv₀ (fun z => ne_of_gt (hpos z))
  have hF : Continuous (fun z : TransitionEnd M =>
      C2Kruskal.radialF M (omega z.val)⁻¹) :=
    (C2Kruskal.radialF_smooth M).continuous.comp hI
  have hlog := hF.log (fun z => ne_of_gt
    ((reciprocal_radialF_pos_iff M hM (omega z.val) (hpos z)).mpr z.property))
  have ht : Continuous (fun z : TransitionEnd M =>
      -z.val.1 0 - 4 * M * Real.log (C2Kruskal.radialF M (omega z.val)⁻¹)) :=
    (endTime_continuous.comp continuous_subtype_val).neg.sub
      (continuous_const.mul hlog)
  apply Continuous.subtype_mk
  exact (angles_continuous.comp (ht.prodMk hR)).prodMk
    (continuous_snd.comp continuous_subtype_val)

/-- Actual continuous involution on its earned OPEN threshold source. -/
def transitionHomeomorph : TransitionEnd M ≃ₜ TransitionEnd M where
  toFun := transitionOn M
  invFun := transitionOn M
  left_inv := by
    intro z
    apply Subtype.ext
    exact transition_involutive M z.val
  right_inv := by
    intro z
    apply Subtype.ext
    exact transition_involutive M z.val
  continuous_toFun := transitionOn_continuous M hM
  continuous_invFun := transitionOn_continuous M hM

/-- Inclusion of the actual right-to-left transition in the whole target end. -/
def transitionOverlap (z : TransitionEnd M) : EndSpace :=
  (transitionHomeomorph M hM z).val

/-- The actual transition and inverse inclusions are ambient OPEN embeddings. -/
theorem actual_transition_open_embeddings :
    IsOpenEmbedding (transitionOverlap M hM) ∧
    IsOpenEmbedding (fun z : TransitionEnd M =>
      ((transitionHomeomorph M hM).symm z).val) := by
  exact ⟨(transitionDomain_open M).isOpenEmbedding_subtypeVal.comp
      (transitionHomeomorph M hM).isOpenEmbedding,
    (transitionDomain_open M).isOpenEmbedding_subtypeVal.comp
      (transitionHomeomorph M hM).symm.isOpenEmbedding⟩

private theorem transition_cross (z : EndSpace) (hz : z ∈ transitionDomain M) :
    CrossRL M hM z (transition M z) := by
  have hp : (0 : ℝ) < omega z := lt_trans (threshold_pos M hM) hz
  have hF := (reciprocal_radialF_pos_iff M hM (omega z) hp).mpr hz
  apply (crossRL_iff_invariants M hM z (transition M z)).mpr
  refine ⟨rfl, rfl, hz, ?_⟩
  have hdiv : (z.1 0 + (-z.1 0 - 4 * M *
      Real.log (C2Kruskal.radialF M (omega z)⁻¹))) / (4 * M) =
      -Real.log (C2Kruskal.radialF M (omega z)⁻¹) := by
    field_simp [ne_of_gt hM] <;> ring
  change C2Kruskal.radialF M (omega z)⁻¹ *
    Real.exp ((z.1 0 + (-z.1 0 - 4 * M *
      Real.log (C2Kruskal.radialF M (omega z)⁻¹))) / (4 * M)) = (1 : ℝ)
  rw [hdiv, Real.exp_neg, Real.exp_log hF]
  exact mul_inv_cancel₀ (ne_of_gt hF)

/-- The actual transition returns through literal positive FullTarget points. -/
theorem actual_transition_native_return (z : TransitionEnd M) :
    nativePoint M hM z.val (lt_trans (threshold_pos M hM) z.property) =
      nativeSwap (nativePoint M hM (transitionHomeomorph M hM z).val
        (lt_trans (threshold_pos M hM) (transitionHomeomorph M hM z).property)) := by
  rcases transition_cross M hM z.val z.property with ⟨hz, hw, hp⟩
  exact hp

/-- Exact transition source and point return, proved from actual native injectivity. -/
theorem crossRL_iff_transition (z w : EndSpace) :
    CrossRL M hM z w ↔ z ∈ transitionDomain M ∧ transition M z = w := by
  constructor
  · intro h
    have hb := ((crossRL_iff_invariants M hM z w).mp h).2.2.1
    rcases h with ⟨hz, hw, hp⟩
    rcases transition_cross M hM z hb with ⟨hz', ht, hpt⟩
    have he : nativePoint M hM (transition M z) ht = nativePoint M hM w hw :=
      nativeSwap.injective (hpt.symm.trans hp)
    have hi := congrArg (fromNative M hM) he
    have htI := (native_inverse_return M hM).1 (transition M z) ht
    have hwI := (native_inverse_return M hM).1 w hw
    exact ⟨hb, htI.symm.trans (hi.trans hwI)⟩
  · rintro ⟨hz, he⟩
    exact he ▸ transition_cross M hM z hz

/-- Weak-bound version used on the genuine CLOSED threshold subspace. -/
theorem crossRL_iff_closed_invariants (z w : EndSpace) :
    CrossRL M hM z w ↔
      threshold M ≤ omega z ∧ omega z = omega w ∧ z.2 = w.2 ∧
        crossEquation M z w = (1 : ℝ) := by
  constructor
  · intro h
    rcases (crossRL_iff_invariants M hM z w).mp h with ⟨hr, ha, hb, he⟩
    exact ⟨hb.le, hr, ha, he⟩
  · rintro ⟨hb, hr, ha, he⟩
    have hs : threshold M < omega z := by
      by_contra hn
      have hz : omega z = threshold M := le_antisymm (le_of_not_gt hn) hb
      have hf : C2Kruskal.radialF M (omega z)⁻¹ = (0 : ℝ) := by
        rw [hz]
        simpa (config := {congrConsts := false}) only [threshold, inv_inv] using C2Kruskal.radialF_horizon M hM
      have hzero : crossEquation M z w = (0 : ℝ) := by
        unfold crossEquation
        rw [hf, zero_mul]
      exact zero_ne_one (hzero.symm.trans he)
    exact (crossRL_iff_invariants M hM z w).mpr ⟨hr, ha, hs, he⟩

private def closedThreshold : Set (EndSpace × EndSpace) :=
  {p | threshold M ≤ omega p.1}

private abbrev ClosedOverlap := ↥(closedThreshold M)

private theorem closedThreshold_closed : IsClosed (closedThreshold M) :=
  isClosed_le continuous_const (omega_continuous.comp continuous_fst)

include hM in
private theorem closedEquation_continuous :
    Continuous (fun p : ClosedOverlap M => crossEquation M p.val.1 p.val.2) := by
  have hR : Continuous (fun p : ClosedOverlap M => omega p.val.1) :=
    (omega_continuous.comp continuous_fst).comp continuous_subtype_val
  have hpos : ∀ p : ClosedOverlap M, (0 : ℝ) < omega p.val.1 :=
    fun p => lt_of_lt_of_le (threshold_pos M hM) p.property
  have hI := hR.inv₀ (fun p => ne_of_gt (hpos p))
  have hF : Continuous (fun p : ClosedOverlap M =>
      C2Kruskal.radialF M (omega p.val.1)⁻¹) :=
    (C2Kruskal.radialF_smooth M).continuous.comp hI
  have hu : Continuous (fun p : ClosedOverlap M => p.val.1.1 0) :=
    (endTime_continuous.comp continuous_fst).comp continuous_subtype_val
  have hv : Continuous (fun p : ClosedOverlap M => p.val.2.1 0) :=
    (endTime_continuous.comp continuous_snd).comp continuous_subtype_val
  exact hF.mul (((hu.add hv).div_const (4 * M)).rexp)

private def closedInvariantSet : Set (ClosedOverlap M) :=
  {p | omega p.val.1 = omega p.val.2 ∧ p.val.1.2 = p.val.2.2 ∧
    crossEquation M p.val.1 p.val.2 = (1 : ℝ)}

include hM in
private theorem closedInvariantSet_closed : IsClosed (closedInvariantSet M) := by
  have hR1 : Continuous (fun p : ClosedOverlap M => omega p.val.1) :=
    (omega_continuous.comp continuous_fst).comp continuous_subtype_val
  have hR2 : Continuous (fun p : ClosedOverlap M => omega p.val.2) :=
    (omega_continuous.comp continuous_snd).comp continuous_subtype_val
  have hA1 : Continuous (fun p : ClosedOverlap M => p.val.1.2) :=
    (continuous_snd.comp continuous_fst).comp continuous_subtype_val
  have hA2 : Continuous (fun p : ClosedOverlap M => p.val.2.2) :=
    (continuous_snd.comp continuous_snd).comp continuous_subtype_val
  exact (isClosed_eq hR1 hR2).inter
    ((isClosed_eq hA1 hA2).inter (isClosed_eq (closedEquation_continuous M hM) continuous_const))

/-- NEW HINGE: ACTUAL right/left graph closed in WHOLE EndSpace x EndSpace.
Continuity of reciprocal radius is used ONLY on the closed R>=threshold>0
subspace. At the threshold, F(2M)=0 excludes the equation's level one. -/
theorem crossRL_graph_closed :
    IsClosed {p : EndSpace × EndSpace | CrossRL M hM p.1 p.2} := by
  have hc : IsClosed ((Subtype.val : ClosedOverlap M → EndSpace × EndSpace) ''
      closedInvariantSet M) :=
    (closedThreshold_closed M).isClosedMap_subtype_val _ (closedInvariantSet_closed M hM)
  have he : (Subtype.val : ClosedOverlap M → EndSpace × EndSpace) '' closedInvariantSet M =
      {p : EndSpace × EndSpace | CrossRL M hM p.1 p.2} := by
    ext p
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact (crossRL_iff_closed_invariants M hM k.val.1 k.val.2).mpr ⟨k.property, hk⟩
    · intro hp
      have hi := (crossRL_iff_closed_invariants M hM p.1 p.2).mp hp
      exact ⟨⟨p, hi.1⟩, hi.2, rfl⟩
  rw [← he]
  exact hc

/-- Excluded support wrapper: every whole-product graph-closure point obeys
the strict positive threshold on BOTH end radii. -/
theorem crossRL_closure_threshold (z w : EndSpace)
    (h : (z, w) ∈ closure {p : EndSpace × EndSpace | CrossRL M hM p.1 p.2}) :
    threshold M < omega z ∧ threshold M < omega w := by
  have hc : CrossRL M hM z w := by
    have he := (crossRL_graph_closed M hM).closure_eq
    change (z, w) ∈ {p : EndSpace × EndSpace | CrossRL M hM p.1 p.2}
    rwa [he] at h
  have hi := (crossRL_iff_invariants M hM z w).mp hc
  exact ⟨hi.2.2.1, hi.1 ▸ hi.2.2.1⟩

/-- Excluded support wrapper: actual cross-related end nets cannot have a
zero limit in E_R or E_L, for ANY nontrivial filter, with all sphere points. -/
theorem no_zero_end_cross_limit {α : Type*} {l : Filter α} [NeBot l]
    (f g : α → EndSpace) (z w : EndSpace)
    (hf : Tendsto f l (𝓝 z)) (hg : Tendsto g l (𝓝 w))
    (hc : ∀ᶠ a in l, CrossRL M hM (f a) (g a))
    (hz : omega z = (0 : ℝ) ∨ omega w = (0 : ℝ)) : False := by
  have hcl : (z, w) ∈ closure {p : EndSpace × EndSpace | CrossRL M hM p.1 p.2} :=
    mem_closure_of_tendsto (hf.prodMk_nhds hg) hc
  have ht := crossRL_closure_threshold M hM z w hcl
  have hp := threshold_pos M hM
  rcases hz with hz | hw
  · have hn := ht.1
    rw [hz] at hn
    exact (not_lt_of_ge hp.le) hn
  · have hn := ht.2
    rw [hw] at hn
    exact (not_lt_of_ge hp.le) hn

end SixBirdsQGGR.Continuum.C2KruskalTwoEndOverlap

end
