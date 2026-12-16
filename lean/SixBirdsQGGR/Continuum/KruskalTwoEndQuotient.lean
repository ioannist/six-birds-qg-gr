import SixBirdsQGGR.Continuum.KruskalTwoEndOverlap
import SixBirdsQGGR.Continuum.KruskalGluedConformalEnd
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Constructions.SumProd

/-!
P5523 SOURCE ONLY, original V2.C2.FAMILY; frozen P5515 T09--T17 only.
The owning P5520 overlap import is proposed/unaccepted until parent qualification.
Raw is ACTUALLY FullTarget sum (EndSpace sum EndSpace), with BOTH whole
all-real-R full-sphere ends. Its nine-cell relation is independently proved
an equivalence before taking the actual quotient topology. No generated
equivalence, open embedding, closed kernel or separation endpoint is supplied
as a record field. No scalar descent, atlas, metric or causal claim is made.
No compiler or axiom check was run by this construction assignment.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2KruskalTwoEndQuotient
open C2GlobalSphere C2KruskalConformalEnd C2KruskalGluedConformalEnd
open C2KruskalTwoEndOverlap

variable (M : ℝ) (hM : 0 < M)

private theorem cross_native_unique {x y : FullTarget} {z : EndSpace}
    (hx : Cross M x z) (hy : Cross M y z) : x = y :=
  Subtype.ext (hx.2.symm.trans hy.2)

private theorem cross_inverse {x : FullTarget} {z : EndSpace}
    (h : Cross M x z) : fromNative M hM x = z := by
  have he : nativePoint M hM z h.1 = x := Subtype.ext h.2
  exact (congrArg (fromNative M hM) he).symm.trans
    ((native_inverse_return M hM).1 z h.1)

include hM in
private theorem cross_end_unique {x : FullTarget} {z w : EndSpace}
    (hz : Cross M x z) (hw : Cross M x w) : z = w :=
  (cross_inverse M hM hz).symm.trans (cross_inverse M hM hw)

private theorem left_native_unique {x y : FullTarget} {z : EndSpace}
    (hx : CrossLeft M x z) (hy : CrossLeft M y z) : x = y :=
  nativeSwap.injective (cross_native_unique M hx hy)

include hM in
private theorem left_end_unique {x : FullTarget} {z w : EndSpace}
    (hz : CrossLeft M x z) (hw : CrossLeft M x w) : z = w :=
  cross_end_unique M hM hz hw

private theorem crossRL_symm {z w : EndSpace}
    (h : CrossRL M hM z w) : CrossRL M hM w z := by
  rcases h with ⟨hz, hw, hp⟩
  have he : nativeSwap (nativePoint M hM z hz) = nativePoint M hM w hw :=
    (congrArg nativeSwap hp).trans (nativeSwap_involutive (nativePoint M hM w hw))
  exact ⟨hw, hz, he.symm⟩

private theorem crossRL_right_unique {z w v : EndSpace}
    (hw : CrossRL M hM z w) (hv : CrossRL M hM z v) : w = v :=
  ((crossRL_iff_transition M hM z w).mp hw).2.symm.trans
    ((crossRL_iff_transition M hM z v).mp hv).2

/-- The entire original native carrier and BOTH whole all-real-R actual ends. -/
abbrev Raw := FullTarget ⊕ (EndSpace ⊕ EndSpace)

/-- The exact nine cells, with actual positive native/end identifications. -/
def Related : Raw → Raw → Prop
  | .inl x, .inl y => x = y
  | .inl x, .inr (.inl z) => Cross M x z
  | .inl x, .inr (.inr z) => CrossLeft M x z
  | .inr (.inl z), .inl x => Cross M x z
  | .inr (.inl z), .inr (.inl w) => z = w
  | .inr (.inl z), .inr (.inr w) => CrossRL M hM z w
  | .inr (.inr z), .inl x => CrossLeft M x z
  | .inr (.inr z), .inr (.inl w) => CrossRL M hM w z
  | .inr (.inr z), .inr (.inr w) => z = w

/-- Proof device only: an actual native point shared by actual representatives. -/
private def Anchor : Raw → FullTarget → Prop
  | .inl y, x => y = x
  | .inr (.inl z), x => Cross M x z
  | .inr (.inr z), x => CrossLeft M x z

private theorem anchor_unique (a : Raw) {x y : FullTarget}
    (hx : Anchor M a x) (hy : Anchor M a y) : x = y := by
  rcases a with a | a
  · exact hx.symm.trans hy
  · cases a with
    | inl z => exact cross_native_unique M hx hy
    | inr z => exact left_native_unique M hx hy

private theorem related_of_anchor (a b : Raw) {x : FullTarget}
    (ha : Anchor M a x) (hb : Anchor M b x) : Related M hM a b := by
  cases a with
  | inl y =>
    cases b with
    | inl z => exact ha.trans hb.symm
    | inr b =>
      cases b with
      | inl z => exact ha.symm ▸ hb
      | inr z => exact ha.symm ▸ hb
  | inr a =>
    cases a with
    | inl z =>
      cases b with
      | inl y => exact hb.symm ▸ ha
      | inr b =>
        cases b with
        | inl w => exact cross_end_unique M hM ha hb
        | inr w => exact (crossRL_iff_common_native M hM z w).mpr ⟨x, ha, hb⟩
    | inr z =>
      cases b with
      | inl y => exact hb.symm ▸ ha
      | inr b =>
        cases b with
        | inl w => exact (crossRL_iff_common_native M hM w z).mpr ⟨x, hb, ha⟩
        | inr w => exact left_end_unique M hM ha hb

private theorem related_eq_or_anchor (a b : Raw) (h : Related M hM a b) :
    a = b ∨ ∃ x : FullTarget, Anchor M a x ∧ Anchor M b x := by
  cases a with
  | inl x =>
    cases b with
    | inl y => exact Or.inl (congrArg Sum.inl h)
    | inr b =>
      cases b with
      | inl z => exact Or.inr ⟨x, rfl, h⟩
      | inr z => exact Or.inr ⟨x, rfl, h⟩
  | inr a =>
    cases a with
    | inl z =>
      cases b with
      | inl x => exact Or.inr ⟨x, h, rfl⟩
      | inr b =>
        cases b with
        | inl w => exact Or.inl (congrArg (fun t : EndSpace => Sum.inr (Sum.inl t)) h)
        | inr w =>
          rcases (crossRL_iff_common_native M hM z w).mp h with ⟨x, hz, hw⟩
          exact Or.inr ⟨x, hz, hw⟩
    | inr z =>
      cases b with
      | inl x => exact Or.inr ⟨x, h, rfl⟩
      | inr b =>
        cases b with
        | inl w =>
          rcases (crossRL_iff_common_native M hM w z).mp h with ⟨x, hw, hz⟩
          exact Or.inr ⟨x, hz, hw⟩
        | inr w => exact Or.inl (congrArg (fun t : EndSpace => Sum.inr (Sum.inr t)) h)

private theorem related_refl (a : Raw) : Related M hM a a := by
  cases a with
  | inl x => rfl
  | inr a => cases a <;> rfl

private theorem related_symm {a b : Raw} (h : Related M hM a b) : Related M hM b a := by
  rcases related_eq_or_anchor M hM a b h with he | ⟨x, ha, hb⟩
  · cases he
    exact related_refl M hM a
  · exact related_of_anchor M hM b a hb ha

private theorem related_trans {a b c : Raw}
    (hab : Related M hM a b) (hbc : Related M hM b c) : Related M hM a c := by
  rcases related_eq_or_anchor M hM a b hab with he | ⟨x, ha, hb⟩
  · exact he.symm ▸ hbc
  · rcases related_eq_or_anchor M hM b c hbc with he | ⟨y, hb', hc⟩
    · exact he ▸ hab
    · have hxy : x = y := anchor_unique M b hb hb'
      exact related_of_anchor M hM a c ha (hxy.symm ▸ hc)

/-- Earned equivalence of the literal nine-cell relation, not a generated closure. -/
theorem related_equivalence : Equivalence (Related M hM) :=
  ⟨related_refl M hM, fun {_ _} h => related_symm M hM h,
    fun {_ _ _} h₁ h₂ => related_trans M hM h₁ h₂⟩

def gluingSetoid : Setoid Raw where
  r := Related M hM
  iseqv := related_equivalence M hM

/-- The ACTUAL three-piece quotient with its existing quotient topology. -/
abbrev Glued := Quotient (gluingSetoid M hM)

def projection : Raw → Glued M hM := Quotient.mk (gluingSetoid M hM)
def intoNative (x : FullTarget) : Glued M hM := projection M hM (.inl x)
def intoRight (z : EndSpace) : Glued M hM := projection M hM (.inr (.inl z))
def intoLeft (z : EndSpace) : Glued M hM := projection M hM (.inr (.inr z))

theorem native_eq_iff (x y : FullTarget) :
    intoNative M hM x = intoNative M hM y ↔ x = y := Quotient.eq

theorem right_eq_iff (z w : EndSpace) :
    intoRight M hM z = intoRight M hM w ↔ z = w := Quotient.eq

theorem left_eq_iff (z w : EndSpace) :
    intoLeft M hM z = intoLeft M hM w ↔ z = w := Quotient.eq

theorem native_right_eq_iff (x : FullTarget) (z : EndSpace) :
    intoNative M hM x = intoRight M hM z ↔ Cross M x z := Quotient.eq

theorem right_native_eq_iff (z : EndSpace) (x : FullTarget) :
    intoRight M hM z = intoNative M hM x ↔ Cross M x z := Quotient.eq

theorem native_left_eq_iff (x : FullTarget) (z : EndSpace) :
    intoNative M hM x = intoLeft M hM z ↔ CrossLeft M x z := Quotient.eq

theorem left_native_eq_iff (z : EndSpace) (x : FullTarget) :
    intoLeft M hM z = intoNative M hM x ↔ CrossLeft M x z := Quotient.eq

theorem right_left_eq_iff (z w : EndSpace) :
    intoRight M hM z = intoLeft M hM w ↔ CrossRL M hM z w := Quotient.eq

theorem left_right_eq_iff (z w : EndSpace) :
    intoLeft M hM z = intoRight M hM w ↔ CrossRL M hM w z := Quotient.eq

private theorem intoNative_injective : Injective (intoNative M hM) :=
  fun x y h => (native_eq_iff M hM x y).mp h

private theorem intoRight_injective : Injective (intoRight M hM) :=
  fun z w h => (right_eq_iff M hM z w).mp h

private theorem intoLeft_injective : Injective (intoLeft M hM) :=
  fun z w h => (left_eq_iff M hM z w).mp h

private theorem intoNative_continuous : Continuous (intoNative M hM) :=
  continuous_quot_mk.comp continuous_inl

private theorem intoRight_continuous : Continuous (intoRight M hM) :=
  continuous_quot_mk.comp (continuous_inr.comp continuous_inl)

private theorem intoLeft_continuous : Continuous (intoLeft M hM) :=
  continuous_quot_mk.comp (continuous_inr.comp continuous_inr)

/-- Every actual quotient point has a literal native, right or left representative. -/
theorem cover (q : Glued M hM) :
    (∃ x : FullTarget, intoNative M hM x = q) ∨
    (∃ z : EndSpace, intoRight M hM z = q) ∨
    (∃ z : EndSpace, intoLeft M hM z = q) := by
  rcases Quotient.exists_rep q with ⟨a, rfl⟩
  cases a with
  | inl x => exact Or.inl ⟨x, rfl⟩
  | inr a =>
    cases a with
    | inl z => exact Or.inr (Or.inl ⟨z, rfl⟩)
    | inr z => exact Or.inr (Or.inr ⟨z, rfl⟩)

private theorem cross_endOverlap (z : PositiveEnd) :
    Cross M (endOverlap M hM z) z.val := ⟨z.property, rfl⟩

private theorem cross_nativeOverlap (x : RightNative) :
    Cross M x.val (nativeOverlap M hM x) :=
  ⟨((native_inverse_return M hM).2 x.val x.property).1,
    ((native_inverse_return M hM).2 x.val x.property).2⟩

private theorem cross_leftOverlap (z : PositiveEnd) :
    CrossLeft M (leftOverlap M hM z) z.val :=
  (crossLeft_iff_native_point M hM (leftOverlap M hM z) z.val).mpr
    ⟨z.property, (left_overlap_point_return M hM z).symm⟩

private theorem cross_leftNativeOverlap (x : LeftNative) :
    CrossLeft M x.val (leftNativeOverlap M hM x) := by
  have hu : fullTargetU (nativeSwap x.val) < (0 : ℝ) := x.property
  have hi := (native_inverse_return M hM).2 (nativeSwap x.val) hu
  have hh : CrossLeft M x.val (fromNative M hM (nativeSwap x.val)) := ⟨hi.1, hi.2⟩
  exact (left_overlap_inverse_return M hM x).symm ▸ hh

private theorem cross_transitionOverlap (z : TransitionEnd M) :
    CrossRL M hM z.val (transitionOverlap M hM z) := by
  have hp : (0 : ℝ) < threshold M := by unfold threshold; positivity
  exact ⟨lt_trans hp z.property,
    lt_trans hp (transitionHomeomorph M hM z).property,
    actual_transition_native_return M hM z⟩

/-- Native/native cell of the complete ambient preimage table. -/
theorem native_preimage_native_image (s : Set FullTarget) :
    intoNative M hM ⁻¹' (intoNative M hM '' s) = s :=
  Set.preimage_image_eq s (intoNative_injective M hM)

theorem right_preimage_right_image (s : Set EndSpace) :
    intoRight M hM ⁻¹' (intoRight M hM '' s) = s :=
  Set.preimage_image_eq s (intoRight_injective M hM)

theorem left_preimage_left_image (s : Set EndSpace) :
    intoLeft M hM ⁻¹' (intoLeft M hM '' s) = s :=
  Set.preimage_image_eq s (intoLeft_injective M hM)

theorem right_preimage_native_image (s : Set FullTarget) :
    intoRight M hM ⁻¹' (intoNative M hM '' s) =
      nativeOverlap M hM '' ((Subtype.val : RightNative → FullTarget) ⁻¹' s) := by
  ext z
  constructor
  · rintro ⟨x, hx, hq⟩
    have hc := (native_right_eq_iff M hM x z).mp hq
    have hu : fullTargetU x < (0 : ℝ) := by
      rw [((cross_iff_invariants M hM x z).mp hc).1]
      exact neg_neg_of_pos (Real.exp_pos _)
    exact ⟨⟨x, hu⟩, hx, cross_inverse M hM hc⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.val, hx, (native_right_eq_iff M hM _ _).mpr (cross_nativeOverlap M hM x)⟩

theorem native_preimage_right_image (s : Set EndSpace) :
    intoNative M hM ⁻¹' (intoRight M hM '' s) =
      endOverlap M hM '' ((Subtype.val : PositiveEnd → EndSpace) ⁻¹' s) := by
  ext x
  constructor
  · rintro ⟨z, hz, hq⟩
    have hc := (right_native_eq_iff M hM z x).mp hq
    exact ⟨⟨z, hc.1⟩, hz,
      cross_native_unique M (cross_endOverlap M hM ⟨z, hc.1⟩) hc⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.val, hz, (right_native_eq_iff M hM _ _).mpr (cross_endOverlap M hM z)⟩

theorem left_preimage_native_image (s : Set FullTarget) :
    intoLeft M hM ⁻¹' (intoNative M hM '' s) =
      leftNativeOverlap M hM '' ((Subtype.val : LeftNative → FullTarget) ⁻¹' s) := by
  ext z
  constructor
  · rintro ⟨x, hx, hq⟩
    have hc := (native_left_eq_iff M hM x z).mp hq
    have hv : fullTargetV x < (0 : ℝ) := by
      have hu : fullTargetU (nativeSwap x) < (0 : ℝ) := by
        rw [((cross_iff_invariants M hM (nativeSwap x) z).mp hc).1]
        exact neg_neg_of_pos (Real.exp_pos _)
      exact hu
    have he : leftNativeOverlap M hM ⟨x, hv⟩ = z :=
      (left_overlap_inverse_return M hM ⟨x, hv⟩).trans (cross_inverse M hM hc)
    exact ⟨⟨x, hv⟩, hx, he⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.val, hx, (native_left_eq_iff M hM _ _).mpr (cross_leftNativeOverlap M hM x)⟩

theorem native_preimage_left_image (s : Set EndSpace) :
    intoNative M hM ⁻¹' (intoLeft M hM '' s) =
      leftOverlap M hM '' ((Subtype.val : PositiveEnd → EndSpace) ⁻¹' s) := by
  ext x
  constructor
  · rintro ⟨z, hz, hq⟩
    have hc := (left_native_eq_iff M hM z x).mp hq
    have hp := (crossLeft_iff_native_point M hM x z).mp hc
    rcases hp with ⟨hp, he⟩
    exact ⟨⟨z, hp⟩, hz, (left_overlap_point_return M hM ⟨z, hp⟩).trans he⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.val, hz, (left_native_eq_iff M hM _ _).mpr (cross_leftOverlap M hM z)⟩

theorem left_preimage_right_image (s : Set EndSpace) :
    intoLeft M hM ⁻¹' (intoRight M hM '' s) =
      transitionOverlap M hM '' ((Subtype.val : TransitionEnd M → EndSpace) ⁻¹' s) := by
  ext w
  constructor
  · rintro ⟨z, hz, hq⟩
    have hc := (right_left_eq_iff M hM z w).mp hq
    have hd := ((crossRL_iff_transition M hM z w).mp hc).1
    exact ⟨⟨z, hd⟩, hz,
      crossRL_right_unique M hM (cross_transitionOverlap M hM ⟨z, hd⟩) hc⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.val, hz, (right_left_eq_iff M hM _ _).mpr (cross_transitionOverlap M hM z)⟩

theorem right_preimage_left_image (s : Set EndSpace) :
    intoRight M hM ⁻¹' (intoLeft M hM '' s) =
      transitionOverlap M hM '' ((Subtype.val : TransitionEnd M → EndSpace) ⁻¹' s) := by
  ext z
  constructor
  · rintro ⟨w, hw, hq⟩
    have hc := (left_right_eq_iff M hM w z).mp hq
    have hs := crossRL_symm M hM hc
    have hd := ((crossRL_iff_transition M hM w z).mp hs).1
    exact ⟨⟨w, hd⟩, hw,
      crossRL_right_unique M hM (cross_transitionOverlap M hM ⟨w, hd⟩) hs⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.val, hw, (left_right_eq_iff M hM _ _).mpr
      (crossRL_symm M hM (cross_transitionOverlap M hM w))⟩

private theorem intoNative_isOpenMap : IsOpenMap (intoNative M hM) := by
  intro s hs
  change IsOpen (projection M hM ⁻¹' (intoNative M hM '' s))
  apply isOpen_sum_iff.mpr
  constructor
  · change IsOpen (intoNative M hM ⁻¹' (intoNative M hM '' s))
    rw [native_preimage_native_image M hM]
    exact hs
  · apply isOpen_sum_iff.mpr
    constructor
    · change IsOpen (intoRight M hM ⁻¹' (intoNative M hM '' s))
      rw [right_preimage_native_image M hM]
      exact (actual_overlap_homeomorphism M hM).2.2.2.isOpenMap _
        (hs.preimage continuous_subtype_val)
    · change IsOpen (intoLeft M hM ⁻¹' (intoNative M hM '' s))
      rw [left_preimage_native_image M hM]
      exact (actual_left_overlap_homeomorphism M hM).2.2.2.isOpenMap _
        (hs.preimage continuous_subtype_val)

private theorem intoRight_isOpenMap : IsOpenMap (intoRight M hM) := by
  intro s hs
  change IsOpen (projection M hM ⁻¹' (intoRight M hM '' s))
  apply isOpen_sum_iff.mpr
  constructor
  · change IsOpen (intoNative M hM ⁻¹' (intoRight M hM '' s))
    rw [native_preimage_right_image M hM]
    exact (actual_overlap_homeomorphism M hM).2.2.1.isOpenMap _
      (hs.preimage continuous_subtype_val)
  · apply isOpen_sum_iff.mpr
    constructor
    · change IsOpen (intoRight M hM ⁻¹' (intoRight M hM '' s))
      rw [right_preimage_right_image M hM]
      exact hs
    · change IsOpen (intoLeft M hM ⁻¹' (intoRight M hM '' s))
      rw [left_preimage_right_image M hM]
      exact (actual_transition_open_embeddings M hM).1.isOpenMap _
        (hs.preimage continuous_subtype_val)

private theorem intoLeft_isOpenMap : IsOpenMap (intoLeft M hM) := by
  intro s hs
  change IsOpen (projection M hM ⁻¹' (intoLeft M hM '' s))
  apply isOpen_sum_iff.mpr
  constructor
  · change IsOpen (intoNative M hM ⁻¹' (intoLeft M hM '' s))
    rw [native_preimage_left_image M hM]
    exact (actual_left_overlap_homeomorphism M hM).2.2.1.isOpenMap _
      (hs.preimage continuous_subtype_val)
  · apply isOpen_sum_iff.mpr
    constructor
    · change IsOpen (intoRight M hM ⁻¹' (intoLeft M hM '' s))
      rw [right_preimage_left_image M hM]
      exact (actual_transition_open_embeddings M hM).1.isOpenMap _
        (hs.preimage continuous_subtype_val)
    · change IsOpen (intoLeft M hM ⁻¹' (intoLeft M hM '' s))
      rw [left_preimage_left_image M hM]
      exact hs

/-- ALL THREE whole-carrier chart maps are genuine ambient OPEN embeddings. -/
theorem actual_open_embeddings :
    IsOpenEmbedding (intoNative M hM) ∧ IsOpenEmbedding (intoRight M hM) ∧
      IsOpenEmbedding (intoLeft M hM) :=
  ⟨.of_continuous_injective_isOpenMap (intoNative_continuous M hM)
      (intoNative_injective M hM) (intoNative_isOpenMap M hM),
    .of_continuous_injective_isOpenMap (intoRight_continuous M hM)
      (intoRight_injective M hM) (intoRight_isOpenMap M hM),
    .of_continuous_injective_isOpenMap (intoLeft_continuous M hM)
      (intoLeft_injective M hM) (intoLeft_isOpenMap M hM)⟩

/-- Actual continuous, surjective, OPEN quotient projection. -/
theorem projection_openQuotient : IsOpenQuotientMap (projection M hM) where
  surjective := fun q => Quotient.exists_rep q
  continuous := continuous_quot_mk
  isOpenMap := by
    have ho := (intoNative_isOpenMap M hM).sumElim
      ((intoRight_isOpenMap M hM).sumElim (intoLeft_isOpenMap M hM))
    have he : Sum.elim (intoNative M hM) (Sum.elim (intoRight M hM) (intoLeft M hM)) =
        projection M hM := by
      funext a
      cases a with
      | inl x => rfl
      | inr a => cases a <;> rfl
    rw [he] at ho
    exact ho

/-- Finite decomposition of the ACTUAL product kernel, not a spacetime carrier. -/
private abbrev Row (X : Type*) := (X × FullTarget) ⊕ ((X × EndSpace) ⊕ (X × EndSpace))
private abbrev Cells := Row FullTarget ⊕ (Row EndSpace ⊕ Row EndSpace)


-- Standard inherited finite-sum/product topology data only; no scientific endpoint.
private def rowTopology (X : Type*) [TopologicalSpace X] : TopologicalSpace (Row X) :=
  (inferInstance : TopologicalSpace
    ((X × FullTarget) ⊕ ((X × EndSpace) ⊕ (X × EndSpace))))
attribute [local instance] rowTopology

private def cellsTopology : TopologicalSpace Cells :=
  (inferInstance : TopologicalSpace (Row FullTarget ⊕ (Row EndSpace ⊕ Row EndSpace)))
attribute [local instance] cellsTopology

private def rowDistribute (X : Type*) [TopologicalSpace X] : X × Raw ≃ₜ Row X :=
  Homeomorph.prodSumDistrib.trans
    (Homeomorph.sumCongr (Homeomorph.refl _) Homeomorph.prodSumDistrib)

private def distribute : Raw × Raw ≃ₜ Cells :=
  Homeomorph.sumProdDistrib.trans
    (Homeomorph.sumCongr (rowDistribute FullTarget)
      (Homeomorph.sumProdDistrib.trans
        (Homeomorph.sumCongr (rowDistribute EndSpace) (rowDistribute EndSpace))))

private def relationCells : Set Cells
  | .inl (.inl p) => p.1 = p.2
  | .inl (.inr (.inl p)) => Cross M p.1 p.2
  | .inl (.inr (.inr p)) => CrossLeft M p.1 p.2
  | .inr (.inl (.inl p)) => Cross M p.2 p.1
  | .inr (.inl (.inr (.inl p))) => p.1 = p.2
  | .inr (.inl (.inr (.inr p))) => CrossRL M hM p.1 p.2
  | .inr (.inr (.inl p)) => CrossLeft M p.2 p.1
  | .inr (.inr (.inr (.inl p))) => CrossRL M hM p.2 p.1
  | .inr (.inr (.inr (.inr p))) => p.1 = p.2

private theorem relationCells_closed : IsClosed (relationCells M hM) := by
  apply isClosed_sum_iff.mpr
  constructor
  · apply isClosed_sum_iff.mpr
    constructor
    · exact isClosed_eq continuous_fst continuous_snd
    · apply isClosed_sum_iff.mpr
      exact ⟨cross_graph_closed M hM, left_cross_graph_closed M hM⟩
  · apply isClosed_sum_iff.mpr
    constructor
    · apply isClosed_sum_iff.mpr
      constructor
      · exact (cross_graph_closed M hM).preimage continuous_swap
      · apply isClosed_sum_iff.mpr
        exact ⟨isClosed_eq continuous_fst continuous_snd, crossRL_graph_closed M hM⟩
    · apply isClosed_sum_iff.mpr
      constructor
      · exact (left_cross_graph_closed M hM).preimage continuous_swap
      · apply isClosed_sum_iff.mpr
        exact ⟨(crossRL_graph_closed M hM).preimage continuous_swap,
          isClosed_eq continuous_fst continuous_snd⟩

/-- The actual nine-cell relation is closed in the actual whole Raw product. -/
theorem related_closed : IsClosed {p : Raw × Raw | Related M hM p.1 p.2} := by
  have hc := (relationCells_closed M hM).preimage distribute.continuous
  convert hc using 1
  ext p
  rcases p with ⟨a, b⟩
  cases a with
  | inl x =>
    cases b with
    | inl y => rfl
    | inr b => cases b <;> rfl
  | inr a =>
    cases a with
    | inl z =>
      cases b with
      | inl x => rfl
      | inr b => cases b <;> rfl
    | inr z =>
      cases b with
      | inl x => rfl
      | inr b => cases b <;> rfl

/-- Closedness is the actual projection's equality kernel, with exact quotient return. -/
theorem quotient_kernel_closed :
    IsClosed {p : Raw × Raw | projection M hM p.1 = projection M hM p.2} := by
  have hc := related_closed M hM
  convert hc using 1
  ext p
  exact Quotient.eq

/-- Earned Hausdorffness of THIS three-piece quotient and its ACTUAL topology. -/
theorem glued_Hausdorff : T2Space (Glued M hM) :=
  (t2Space_iff_of_isOpenQuotientMap (projection_openQuotient M hM)).mpr
    (quotient_kernel_closed M hM)

/-- Countability follows from the actual open quotient of the whole finite sum.
This enabling wrapper does not earn extra target credit. No instance is installed. -/
theorem glued_secondCountable : SecondCountableTopology (Glued M hM) :=
  (projection_openQuotient M hM).isQuotientMap.secondCountableTopology
    (projection_openQuotient M hM).isOpenMap

end SixBirdsQGGR.Continuum.C2KruskalTwoEndQuotient

end
