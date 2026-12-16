import SixBirdsQGGR.Continuum.KruskalTwoEndMetricDescent
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-! P5544 SOURCE ONLY, original V2.C2.FAMILY. The metric owner remains proposed;
the actual atlas is accepted P5542. The SAME full quotient/scalar is retained.
Closed saturated barriers replace any false globally finite Ubar/Vbar extension.
Their native frontier returns and TRUE inverse-chart derivative/MVT arguments
earn forward invariance for the explicit genuine C1 Future-arc convention.
No barrier, classifier, monotonicity or forward-invariance endpoint is a record
field. This packet stops at arc barrier invariance; no causal-past/horizon claim.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology
open scoped Classical Topology Manifold ContDiff RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2KruskalTwoEndCausalBarriers
open C2GlobalSphere C2KruskalConformalEnd C2KruskalTwoEndOverlap
open C2KruskalGluedConformalEnd (Cross cross_iff_invariants)
open C2KruskalTwoEndQuotient
open C2KruskalTwoEndDefiningFunction (conformalFactor)
open C2KruskalTwoEndAnalyticDescent

variable (M : ℝ) (hM : 0 < M)

private theorem native_coordinate_continuous (i : Fin 2) :
    Continuous (fun x : FullTarget => x.val.1 i) :=
  (angleProj i).continuous.comp (continuous_fst.comp continuous_subtype_val)

private theorem omega_continuous : Continuous omega :=
  (angleProj 1).continuous.comp continuous_fst

include hM in
private theorem threshold_positive : (0 : ℝ) < threshold M := by unfold threshold; positivity

include hM in
private theorem radial_positive_iff (R : ℝ) (hR : (0 : ℝ) < R) :
    (0 : ℝ) < C2Kruskal.radialF M R⁻¹ ↔ threshold M < R := by
  have hf : (0 : ℝ) < C2Kruskal.radialF M R⁻¹ ↔ R⁻¹ < 2 * M := by
    unfold C2Kruskal.radialF
    rw [mul_pos_iff_of_pos_right (Real.exp_pos _), sub_pos,
      div_lt_one (show (0 : ℝ) < 2 * M by positivity)]
  exact hf.trans (by
    simpa (config := {congrConsts := false}) only [one_div, threshold] using
      one_div_lt hR (show (0 : ℝ) < 2 * M by positivity))

include hM in
private theorem right_U_negative {x : FullTarget} {z : EndSpace} (h : Cross M x z) :
    x.val.1 0 < (0 : ℝ) := by
  change fullTargetU x < (0 : ℝ)
  rw [((cross_iff_invariants M hM x z).mp h).1]
  exact neg_neg_of_pos (Real.exp_pos _)

include hM in
private theorem right_V_nonnegative_iff {x : FullTarget} {z : EndSpace} (h : Cross M x z) :
    (0 : ℝ) ≤ x.val.1 1 ↔ omega z ≤ threshold M := by
  have hv : x.val.1 1 = -C2Kruskal.radialF M (omega z)⁻¹ * Real.exp (z.1 0 / (4 * M)) := by
    rw [← h.2]
    rfl
  rw [hv]
  have hs : (0 : ℝ) ≤ -C2Kruskal.radialF M (omega z)⁻¹ * Real.exp (z.1 0 / (4 * M)) ↔
      C2Kruskal.radialF M (omega z)⁻¹ ≤ (0 : ℝ) := by
    constructor
    · intro hh
      by_contra hn
      have hp := mul_neg_of_neg_of_pos (neg_neg_of_pos (lt_of_not_ge hn)) (Real.exp_pos (z.1 0 / (4 * M)))
      exact (not_lt_of_ge hh) hp
    · intro hh
      exact mul_nonneg (neg_nonneg.mpr hh) (Real.exp_pos _).le
  exact hs.trans (by
    simpa (config := {congrConsts := false}) only [not_lt] using
      (not_congr (radial_positive_iff M hM (omega z) h.1)))

include hM in
private theorem right_membership (i : Fin 2) {x : FullTarget} {z : EndSpace} (h : Cross M x z) :
    ((0 : ℝ) ≤ x.val.1 i) ↔ i = 1 ∧ omega z ≤ threshold M := by
  fin_cases i
  · change ((0 : ℝ) ≤ x.val.1 0) ↔ (0 : Fin 2) = 1 ∧ omega z ≤ threshold M
    simp only [show (0 : Fin 2) ≠ 1 by decide, false_and, iff_false]
    exact not_le.mpr (right_U_negative M hM h)
  · simpa (config := {congrConsts := false}) using right_V_nonnegative_iff M hM h

include hM in
private theorem left_membership (i : Fin 2) {x : FullTarget} {z : EndSpace} (h : CrossLeft M x z) :
    ((0 : ℝ) ≤ x.val.1 i) ↔ i = 0 ∧ omega z ≤ threshold M := by
  fin_cases i
  · simpa (config := {congrConsts := false}) using right_V_nonnegative_iff M hM h
  · have hn : x.val.1 1 < (0 : ℝ) := right_U_negative M hM h
    change ((0 : ℝ) ≤ x.val.1 1) ↔ (1 : Fin 2) = 0 ∧ omega z ≤ threshold M
    simp only [show (1 : Fin 2) ≠ 0 by decide, false_and, iff_false]
    exact not_le.mpr hn

/-- Raw A_U=(U>=0, empty, R<=threshold) and A_V=(V>=0,R<=threshold,empty).
The WHOLE nonpositive-R opposite end is retained in the closed side. -/
def rawBarrier (i : Fin 2) : Set Raw
  | .inl x => (0 : ℝ) ≤ x.val.1 i
  | .inr (.inl z) => i = 1 ∧ omega z ≤ threshold M
  | .inr (.inr z) => i = 0 ∧ omega z ≤ threshold M

private theorem rawBarrier_closed (i : Fin 2) : IsClosed (rawBarrier M i) := by
  apply isClosed_sum_iff.mpr
  constructor
  · exact isClosed_le continuous_const (native_coordinate_continuous i)
  · apply isClosed_sum_iff.mpr
    constructor
    · change IsClosed {z : EndSpace | i = 1 ∧ omega z ≤ threshold M}
      by_cases hi : i = 1
      · have he : {z : EndSpace | i = 1 ∧ omega z ≤ threshold M} =
            {z : EndSpace | omega z ≤ threshold M} := by
          ext z
          exact and_iff_right hi
        rw [he]
        exact isClosed_le omega_continuous continuous_const
      · have he : {z : EndSpace | i = 1 ∧ omega z ≤ threshold M} = ∅ := by
          ext z
          simp only [Set.mem_setOf_eq, hi, false_and, Set.mem_empty_iff_false]
        rw [he]
        exact isClosed_empty
    · change IsClosed {z : EndSpace | i = 0 ∧ omega z ≤ threshold M}
      by_cases hi : i = 0
      · have he : {z : EndSpace | i = 0 ∧ omega z ≤ threshold M} =
            {z : EndSpace | omega z ≤ threshold M} := by
          ext z
          exact and_iff_right hi
        rw [he]
        exact isClosed_le omega_continuous continuous_const
      · have he : {z : EndSpace | i = 0 ∧ omega z ≤ threshold M} = ∅ := by
          ext z
          simp only [Set.mem_setOf_eq, hi, false_and, Set.mem_empty_iff_false]
        rw [he]
        exact isClosed_empty

/-- Actual saturation under ALL NINE existing relation cells. -/
theorem rawBarrier_respects (i : Fin 2) (a b : Raw) (h : Related M hM a b) :
    a ∈ rawBarrier M i ↔ b ∈ rawBarrier M i := by
  cases a with
  | inl x =>
    cases b with
    | inl y => cases h; exact Iff.rfl
    | inr b =>
      cases b with
      | inl z => exact right_membership M hM i h
      | inr z => exact left_membership M hM i h
  | inr a =>
    cases a with
    | inl z =>
      cases b with
      | inl x => exact (right_membership M hM i h).symm
      | inr b =>
        cases b with
        | inl w => cases h; exact Iff.rfl
        | inr w =>
          have hi := (crossRL_iff_invariants M hM z w).mp h
          have hz : ¬ omega z ≤ threshold M := not_le.mpr hi.2.2.1
          have hw : ¬ omega w ≤ threshold M := by
            intro hw
            exact hz (hi.1.symm ▸ hw)
          change (i = 1 ∧ omega z ≤ threshold M) ↔ (i = 0 ∧ omega w ≤ threshold M)
          simp (config := {congrConsts := false}) only [hz, hw, and_false]
    | inr z =>
      cases b with
      | inl x => exact (left_membership M hM i h).symm
      | inr b =>
        cases b with
        | inl w =>
          have hi := (crossRL_iff_invariants M hM w z).mp h
          have hw : ¬ omega w ≤ threshold M := not_le.mpr hi.2.2.1
          have hz : ¬ omega z ≤ threshold M := by
            intro hz
            exact hw (hi.1.symm ▸ hz)
          change (i = 0 ∧ omega z ≤ threshold M) ↔ (i = 1 ∧ omega w ≤ threshold M)
          simp (config := {congrConsts := false}) only [hz, hw, and_false]
        | inr w => cases h; exact Iff.rfl

/-- Actual quotient subset; saturation is PROVED, not a barrier endpoint field. -/
def Barrier (i : Fin 2) : Set (Glued M hM) :=
  Quotient.lift (fun a => a ∈ rawBarrier M i)
    (fun a b h => propext (rawBarrier_respects M hM i a b h))

def barrierU : Set (Glued M hM) := Barrier M hM 0
def barrierV : Set (Glued M hM) := Barrier M hM 1

theorem barrier_native_iff (i : Fin 2) (x : FullTarget) :
    intoNative M hM x ∈ Barrier M hM i ↔ (0 : ℝ) ≤ x.val.1 i := Iff.rfl

theorem barrier_right_iff (i : Fin 2) (z : EndSpace) :
    intoRight M hM z ∈ Barrier M hM i ↔ i = 1 ∧ omega z ≤ threshold M := Iff.rfl

theorem barrier_left_iff (i : Fin 2) (z : EndSpace) :
    intoLeft M hM z ∈ Barrier M hM i ↔ i = 0 ∧ omega z ≤ threshold M := Iff.rfl

/-- Actual closedness in the SAME whole quotient topology. -/
theorem barrier_closed (i : Fin 2) : IsClosed (Barrier M hM i) := by
  apply (projection_openQuotient M hM).isQuotientMap.isClosed_preimage.mp
  exact rawBarrier_closed M i

theorem actual_U_barrier_pullbacks :
    intoNative M hM ⁻¹' barrierU M hM = {x : FullTarget | (0 : ℝ) ≤ fullTargetU x} ∧
    intoRight M hM ⁻¹' barrierU M hM = ∅ ∧
    intoLeft M hM ⁻¹' barrierU M hM = {z : EndSpace | omega z ≤ threshold M} := by
  refine ⟨rfl, ?_, ?_⟩
  · ext z
    simp (config := {congrConsts := false}) [barrierU, barrier_right_iff]
  · ext z
    simp (config := {congrConsts := false}) [barrierU, barrier_left_iff]

theorem actual_V_barrier_pullbacks :
    intoNative M hM ⁻¹' barrierV M hM = {x : FullTarget | (0 : ℝ) ≤ fullTargetV x} ∧
    intoRight M hM ⁻¹' barrierV M hM = {z : EndSpace | omega z ≤ threshold M} ∧
    intoLeft M hM ⁻¹' barrierV M hM = ∅ := by
  refine ⟨rfl, ?_, ?_⟩
  · ext z
    simp (config := {congrConsts := false}) [barrierV, barrier_right_iff]
  · ext z
    simp (config := {congrConsts := false}) [barrierV, barrier_left_iff]

private theorem native_positive_interior (i : Fin 2) (x : FullTarget) (hx : (0 : ℝ) < x.val.1 i) :
    intoNative M hM x ∈ interior (Barrier M hM i) := by
  let W : Set FullTarget := {y | (0 : ℝ) < y.val.1 i}
  have ho : IsOpen W := isOpen_lt continuous_const (native_coordinate_continuous i)
  apply mem_interior.mpr
  refine ⟨intoNative M hM '' W, ?_, (actual_open_embeddings M hM).1.isOpenMap _ ho, ⟨x, hx, rfl⟩⟩
  rintro q ⟨y, hy, rfl⟩
  exact (barrier_native_iff M hM i y).mpr hy.le

private theorem right_strict_interior (z : EndSpace) (hz : omega z < threshold M) :
    intoRight M hM z ∈ interior (Barrier M hM 1) := by
  let W : Set EndSpace := {w | omega w < threshold M}
  have ho : IsOpen W := isOpen_lt omega_continuous continuous_const
  apply mem_interior.mpr
  refine ⟨intoRight M hM '' W, ?_, (actual_open_embeddings M hM).2.1.isOpenMap _ ho, ⟨z, hz, rfl⟩⟩
  rintro q ⟨w, hw, rfl⟩
  exact (barrier_right_iff M hM 1 w).mpr ⟨rfl, hw.le⟩

private theorem left_strict_interior (z : EndSpace) (hz : omega z < threshold M) :
    intoLeft M hM z ∈ interior (Barrier M hM 0) := by
  let W : Set EndSpace := {w | omega w < threshold M}
  have ho : IsOpen W := isOpen_lt omega_continuous continuous_const
  apply mem_interior.mpr
  refine ⟨intoLeft M hM '' W, ?_, (actual_open_embeddings M hM).2.2.isOpenMap _ ho, ⟨z, hz, rfl⟩⟩
  rintro q ⟨w, hw, rfl⟩
  exact (barrier_left_iff M hM 0 w).mpr ⟨rfl, hw.le⟩

include hM in
private theorem threshold_radial_zero (z : EndSpace) (hz : omega z = threshold M) :
    C2Kruskal.radialF M (omega z)⁻¹ = (0 : ℝ) := by
  rw [hz]
  simpa (config := {congrConsts := false}) only [threshold, inv_inv] using C2Kruskal.radialF_horizon M hM

private theorem right_threshold_native (z : EndSpace) (hz : omega z = threshold M) :
    ∃ x : FullTarget, x.val.1 1 = (0 : ℝ) ∧ intoNative M hM x = intoRight M hM z := by
  have hp : z ∈ positiveDomain := by change (0 : ℝ) < omega z; rw [hz]; exact threshold_positive M hM
  refine ⟨nativePoint M hM z hp, ?_, (native_right_eq_iff M hM _ _).mpr ⟨hp, rfl⟩⟩
  change -C2Kruskal.radialF M (omega z)⁻¹ * Real.exp (z.1 0 / (4 * M)) = 0
  rw [threshold_radial_zero M hM z hz]
  ring

private theorem left_threshold_native (z : EndSpace) (hz : omega z = threshold M) :
    ∃ x : FullTarget, x.val.1 0 = (0 : ℝ) ∧ intoNative M hM x = intoLeft M hM z := by
  have hp : z ∈ positiveDomain := by change (0 : ℝ) < omega z; rw [hz]; exact threshold_positive M hM
  refine ⟨nativeSwap (nativePoint M hM z hp), ?_, (native_left_eq_iff M hM _ _).mpr ?_⟩
  · change -C2Kruskal.radialF M (omega z)⁻¹ * Real.exp (z.1 0 / (4 * M)) = 0
    rw [threshold_radial_zero M hM z hz]
    ring
  · exact (crossLeft_iff_native_point M hM _ z).mpr ⟨hp, rfl⟩

/-- Every member is interior unless it is an ACTUAL native coordinate-zero point.
In particular opposite R0 and all negative-R members are genuine interior points. -/
theorem barrier_point_alternative (i : Fin 2) (q : Glued M hM) (hq : q ∈ Barrier M hM i) :
    q ∈ interior (Barrier M hM i) ∨
      ∃ x : FullTarget, x.val.1 i = (0 : ℝ) ∧ intoNative M hM x = q := by
  rcases cover M hM q with ⟨x, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩
  · have hx := (barrier_native_iff M hM i x).mp hq
    rcases eq_or_lt_of_le hx with he | hp
    · exact Or.inr ⟨x, he.symm, rfl⟩
    · exact Or.inl (native_positive_interior M hM i x hp)
  · rcases (barrier_right_iff M hM i z).mp hq with ⟨hi, hz⟩
    subst i
    rcases eq_or_lt_of_le hz with he | hp
    · exact Or.inr (right_threshold_native M hM z he)
    · exact Or.inl (right_strict_interior M hM z hp)
  · rcases (barrier_left_iff M hM i z).mp hq with ⟨hi, hz⟩
    subst i
    rcases eq_or_lt_of_le hz with he | hp
    · exact Or.inr (left_threshold_native M hM z he)
    · exact Or.inl (left_strict_interior M hM z hp)

/-- All frontier points return to actual WHOLE-native U=0 or V=0, without
restricting the other native null coordinate or any actual sphere point. -/
theorem barrier_frontier_native (i : Fin 2) (q : Glued M hM) (hq : q ∈ frontier (Barrier M hM i)) :
    ∃ x : FullTarget, x.val.1 i = (0 : ℝ) ∧ intoNative M hM x = q := by
  have hm := (barrier_closed M hM i).frontier_subset hq
  rcases barrier_point_alternative M hM i q hm with hi | hn
  · exact False.elim (hq.2 hi)
  · exact hn

/-- Generic compact-real-interval forward invariance. The inspected Mathlib
continuous-induction proof uses sSup of reachable times, closedness at the
greatest time, and a strict-right neighborhood to contradict maximality. -/
theorem closed_curve_local_forward_invariant {X : Type*} [TopologicalSpace X]
    (A : Set X) (hA : IsClosed A) (c : ℝ → X) (hc : Continuous c)
    (a b : ℝ) (ha : c a ∈ A)
    (hloc : ∀ t ∈ Ico a b, c t ∈ A → {s : ℝ | c s ∈ A} ∈ 𝓝[>] t) :
    ∀ t ∈ Icc a b, c t ∈ A := by
  have hs : IsClosed ({t : ℝ | c t ∈ A} ∩ Icc a b) :=
    (hA.preimage hc).inter isClosed_Icc
  exact hs.Icc_subset_of_forall_mem_nhdsWithin ha (fun t ht => hloc t ht.2 ht.1)

/-- EXACT admitted primitive: ambient globally C1, true nonzero Future mfderiv
on [0,1], and actual existing Omega>=0 range. No barrier endpoint field. -/
structure ActualFutureArc where
  curve : ℝ → Glued M hM
  regular : ContMDiff 𝓘(ℝ,ℝ) I 1 curve
  future : ∀ t ∈ Icc (0 : ℝ) 1, C2KruskalTwoEndMetricDescent.Future M hM (curve t)
    (mfderiv 𝓘(ℝ,ℝ) I curve t 1)
  nonzero : ∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ,ℝ) I curve t 1 ≠ 0
  completionRange : ∀ t ∈ Icc (0 : ℝ) 1, (0 : ℝ) ≤ conformalFactor M hM (curve t)

private theorem coordinate_hasMFDerivAt (i : Fin 2) (x : Space) :
    HasMFDerivAt I 𝓘(ℝ,ℝ) (fun y : Space => y.1 i) x
      ((angleProj i).comp (ContinuousLinearMap.fst ℝ E2 (TangentSpace (𝓡 2) x.2))) :=
  (angleProj i).hasFDerivAt.hasMFDerivAt.comp x (hasMFDerivAt_fst x)

/-- Actual inverse native-parameter velocity has BOTH nonnegative null
coordinates, earned from global Future via true transport independence. -/
theorem native_inverse_future_coordinates (z : Glued M hM)
    (hz : z ∈ (parameter M hM .native).target) (X : GlobalNative M hM z)
    (hX : C2KruskalTwoEndMetricDescent.Future M hM z X) :
    (0 : ℝ) ≤ (mfderiv I I (parameter M hM .native).symm z X).1 0 ∧
    (0 : ℝ) ≤ (mfderiv I I (parameter M hM .native).symm z X).1 1 := by
  have hc : z ∈ (parameter M hM (chosenPiece M hM z)).target :=
    Classical.choose_spec (parameter_cover M hM z)
  have ht := (C2KruskalTwoEndMetricDescent.actual_transport_independence M hM _ .native z hc hz).2 X
  have hf := ht.mp hX
  have hx : (parameter M hM .native).symm z ∈ productDomain :=
    by simpa only [parameter_source, domainSet] using ((parameter M hM .native).map_target hz)
  exact productFuture_null_coordinates M hM _ hx _ hf

private theorem native_coordinate_hasDerivAt (c : ActualFutureArc M hM) (i : Fin 2) (t : ℝ)
    (ht : c.curve t ∈ (parameter M hM .native).target) :
    HasDerivAt (fun s => ((parameter M hM .native).symm (c.curve s)).1 i)
      ((mfderiv I I (parameter M hM .native).symm (c.curve t)
        (mfderiv 𝓘(ℝ,ℝ) I c.curve t 1)).1 i) t := by
  have hc : MDifferentiableAt 𝓘(ℝ,ℝ) I c.curve t := c.regular.mdifferentiableAt (by norm_num)
  have hi := (parameter_inverse_analyticAt M hM .native (c.curve t) ht).mdifferentiableAt (by simp)
  exact ((coordinate_hasMFDerivAt i _).comp t (hi.hasMFDerivAt.comp t hc.hasMFDerivAt)).hasFDerivAt.hasDerivAt

private theorem native_coordinate_monotone (c : ActualFutureArc M hM) (i : Fin 2) (a b : ℝ)
    (hchart : ∀ t ∈ Icc a b, c.curve t ∈ (parameter M hM .native).target)
    (hunit : Icc a b ⊆ Icc (0 : ℝ) 1) :
    MonotoneOn (fun s => ((parameter M hM .native).symm (c.curve s)).1 i) (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
  · intro t ht
    exact (native_coordinate_hasDerivAt M hM c i t (hchart t ht)).continuousAt.continuousWithinAt
  · intro t ht
    exact (native_coordinate_hasDerivAt M hM c i t (hchart t (interior_subset ht))).differentiableAt.differentiableWithinAt
  · intro t ht
    have hm := interior_subset ht
    rw [(native_coordinate_hasDerivAt M hM c i t (hchart t hm)).deriv]
    have hf := native_inverse_future_coordinates M hM (c.curve t) (hchart t hm) _ (c.future t (hunit hm))
    fin_cases i
    · exact hf.1
    · exact hf.2

private theorem native_zero_locally_forward (c : ActualFutureArc M hM) (i : Fin 2) (t : ℝ)
    (ht : t ∈ Ico (0 : ℝ) 1) (x : FullTarget)
    (hx : x.val.1 i = (0 : ℝ)) (he : intoNative M hM x = c.curve t) :
    {s : ℝ | c.curve s ∈ Barrier M hM i} ∈ 𝓝[>] t := by
  have hz : c.curve t ∈ (parameter M hM .native).target := by
    rw [← he, parameter_target]
    exact ⟨x, rfl⟩
  have hn : {s : ℝ | c.curve s ∈ (parameter M hM .native).target} ∈ 𝓝 t :=
    c.regular.continuous.continuousAt.preimage_mem_nhds ((parameter M hM .native).open_target.mem_nhds hz)
  rcases mem_nhds_iff_exists_Ioo_subset.mp hn with ⟨l, u, ⟨hlt, htu⟩, hsub⟩
  rcases exists_between (lt_min htu ht.2) with ⟨d, htd, hd⟩
  have hchart : ∀ s ∈ Icc t d, c.curve s ∈ (parameter M hM .native).target := by
    intro s hs
    exact hsub ⟨hlt.trans_le hs.1, hs.2.trans_lt (hd.trans_le (min_le_left _ _))⟩
  have hunit : Icc t d ⊆ Icc (0 : ℝ) 1 := by
    intro s hs
    exact ⟨ht.1.trans hs.1, hs.2.trans (le_of_lt (lt_of_lt_of_le hd (min_le_right _ _)))⟩
  have hm := native_coordinate_monotone M hM c i t d hchart hunit
  have hinv : (parameter M hM .native).symm (c.curve t) = x.val :=
    (congrArg (parameter M hM .native).symm he.symm).trans (parameter_inverse M hM .native x)
  have hzero : ((parameter M hM .native).symm (c.curve t)).1 i = (0 : ℝ) :=
    (congrArg (fun y : Space => y.1 i) hinv).trans hx
  apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
  refine ⟨d, htd, ?_⟩
  intro s hs
  have hsJ : s ∈ Icc t d := ⟨hs.1.le, hs.2.le⟩
  have hval : (0 : ℝ) ≤ ((parameter M hM .native).symm (c.curve s)).1 i := by
    have hh := hm ⟨le_rfl, htd.le⟩ hsJ hs.1.le
    change ((parameter M hM .native).symm (c.curve t)).1 i ≤
      ((parameter M hM .native).symm (c.curve s)).1 i at hh
    rw [hzero] at hh
    exact hh
  have hdom : (parameter M hM .native).symm (c.curve s) ∈ productDomain :=
    by simpa only [parameter_source, domainSet] using ((parameter M hM .native).map_target (hchart s hsJ))
  let y : FullTarget := ⟨(parameter M hM .native).symm (c.curve s), hdom⟩
  have hret : intoNative M hM y = c.curve s :=
    (parameter_apply M hM .native y).symm.trans ((parameter M hM .native).right_inv (hchart s hsJ))
  change c.curve s ∈ Barrier M hM i
  rw [← hret]
  exact (barrier_native_iff M hM i y).mpr hval

/-- Actual local advance at every member: interior points by continuity,
native frontier points by TRUE inverse-chart differential and local MVT. -/
theorem actual_arc_barrier_locally_forward (c : ActualFutureArc M hM) (i : Fin 2) (t : ℝ)
    (ht : t ∈ Ico (0 : ℝ) 1) (hq : c.curve t ∈ Barrier M hM i) :
    {s : ℝ | c.curve s ∈ Barrier M hM i} ∈ 𝓝[>] t := by
  rcases barrier_point_alternative M hM i (c.curve t) hq with hi | ⟨x, hx, he⟩
  · have hn : {s : ℝ | c.curve s ∈ interior (Barrier M hM i)} ∈ 𝓝 t :=
      c.regular.continuous.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hi)
    have hA : {s : ℝ | c.curve s ∈ Barrier M hM i} ∈ 𝓝 t :=
      Filter.mem_of_superset hn (fun s hs => show c.curve s ∈ Barrier M hM i from interior_subset hs)
    exact nhdsWithin_le_nhds hA
  · exact native_zero_locally_forward M hM c i t ht x hx he

/-- The ACTUAL closed barriers are forward invariant along EVERY admitted
genuine C1 Future arc, on EVERY subinterval of [0,1]. -/
theorem actual_arc_barrier_forward_invariant (c : ActualFutureArc M hM) (i : Fin 2)
    (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t)
    (hA : c.curve s ∈ Barrier M hM i) : c.curve t ∈ Barrier M hM i := by
  apply closed_curve_local_forward_invariant (Barrier M hM i) (barrier_closed M hM i)
    c.curve c.regular.continuous s t hA _ t ⟨hst, le_rfl⟩
  intro r hr hAr
  exact actual_arc_barrier_locally_forward M hM c i r
    ⟨hs.1.trans hr.1, hr.2.trans_le ht.2⟩ hAr

theorem actual_arc_U_barrier_forward_invariant (c : ActualFutureArc M hM)
    (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t)
    (hA : c.curve s ∈ barrierU M hM) : c.curve t ∈ barrierU M hM :=
  actual_arc_barrier_forward_invariant M hM c 0 s t hs ht hst hA

theorem actual_arc_V_barrier_forward_invariant (c : ActualFutureArc M hM)
    (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t)
    (hA : c.curve s ∈ barrierV M hM) : c.curve t ∈ barrierV M hM :=
  actual_arc_barrier_forward_invariant M hM c 1 s t hs ht hst hA

end SixBirdsQGGR.Continuum.C2KruskalTwoEndCausalBarriers

end
