import SixBirdsQGGR.Continuum.KruskalTwoEndQuotient
import SixBirdsQGGR.Continuum.KruskalTwoEndOverlap
import Mathlib.Topology.Clopen
import Mathlib.Topology.Homeomorph.Defs

/-!
P5526 SOURCE ONLY, original V2.C2.FAMILY, frozen P5515 T18--T22 ONLY.
The overlap owner is accepted; the three-piece quotient owner is proposed
until parent qualification. This source uses THAT exact quotient and topology.
It independently descends nativeOmega and BOTH real end coordinates, proves
the exact positive/zero loci, and constructs the actual zero-subspace sum
homeomorphism. No scalar, continuity, zero-locus or homeomorphism endpoint is
an assumed record field. Both WHOLE all-real-R full-sphere ends remain.
No compiler/axiom check or target acceptance is claimed. T23, atlas, metric,
boundary-model and all causal/global-horizon work are outside this packet.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2KruskalTwoEndDefiningFunction
open C2GlobalSphere C2KruskalConformalEnd C2KruskalTwoEndOverlap
open C2KruskalGluedConformalEnd (nativeOmega cross_iff_invariants)
open C2KruskalTwoEndQuotient

variable (M : ℝ) (hM : 0 < M)

abbrev Space := Glued M hM

private theorem nativeOmega_positive (x : FullTarget) :
    (0 : ℝ) < nativeOmega M hM x :=
  inv_pos.mpr (productRadius_positive M hM x.property)

private theorem nativeRadius_continuous :
    Continuous (fun x : FullTarget => productRadius M hM x.val) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (C2Kruskal.radius_analyticAt M hM x.property).continuousAt.comp
    (f := fun y : FullTarget => fullTargetU y * fullTargetV y)
    (continuous_fullTargetU.mul continuous_fullTargetV).continuousAt

private theorem nativeOmega_continuous : Continuous (nativeOmega M hM) :=
  (nativeRadius_continuous M hM).inv₀
    (fun x => ne_of_gt (productRadius_positive M hM x.property))

private theorem omega_continuous : Continuous omega :=
  (angleProj 1).continuous.comp continuous_fst

private theorem left_scalar_return {x : FullTarget} {z : EndSpace}
    (h : CrossLeft M x z) : nativeOmega M hM x = omega z :=
  (nativeSwap_omega M hM x).symm.trans
    (((cross_iff_invariants M hM (nativeSwap x) z).mp h).2.1)

/-- Independently defined scalar on the ACTUAL native/right/left raw sum. -/
def rawOmega : Raw → ℝ :=
  Sum.elim (nativeOmega M hM) (Sum.elim omega omega)

/-- Actual nine-cell compatibility, including BOTH native/end returns and
the independently earned equality of right/left reciprocal radii. -/
theorem rawOmega_respects (a b : Raw) (h : Related M hM a b) :
    rawOmega M hM a = rawOmega M hM b := by
  cases a with
  | inl x =>
    cases b with
    | inl y => exact congrArg (nativeOmega M hM) h
    | inr b =>
      cases b with
      | inl z => exact ((cross_iff_invariants M hM x z).mp h).2.1
      | inr z => exact left_scalar_return M hM h
  | inr a =>
    cases a with
    | inl z =>
      cases b with
      | inl x => exact ((cross_iff_invariants M hM x z).mp h).2.1.symm
      | inr b =>
        cases b with
        | inl w => exact congrArg omega h
        | inr w => exact ((crossRL_iff_invariants M hM z w).mp h).1
    | inr z =>
      cases b with
      | inl x => exact (left_scalar_return M hM h).symm
      | inr b =>
        cases b with
        | inl w => exact ((crossRL_iff_invariants M hM w z).mp h).1.symm
        | inr w => exact congrArg omega h

/-- Actual quotient lift on the EXISTING three-piece topology. -/
def conformalFactor : Space M hM → ℝ :=
  Quotient.lift (rawOmega M hM) (rawOmega_respects M hM)

theorem factor_native (x : FullTarget) :
    conformalFactor M hM (intoNative M hM x) = nativeOmega M hM x := rfl

theorem factor_right (z : EndSpace) :
    conformalFactor M hM (intoRight M hM z) = omega z := rfl

theorem factor_left (z : EndSpace) :
    conformalFactor M hM (intoLeft M hM z) = omega z := rfl

/-- Continuous scalar descent with all THREE exact literal pullback returns. -/
theorem actual_conformal_factor_descent :
    Continuous (conformalFactor M hM) ∧
    (∀ x : FullTarget, conformalFactor M hM (intoNative M hM x) =
      (productRadius M hM x.val)⁻¹) ∧
    (∀ z : EndSpace, conformalFactor M hM (intoRight M hM z) = omega z) ∧
    (∀ z : EndSpace, conformalFactor M hM (intoLeft M hM z) = omega z) := by
  refine ⟨?_, factor_native M hM, factor_right M hM, factor_left M hM⟩
  exact ((nativeOmega_continuous M hM).sumElim
    (omega_continuous.sumElim omega_continuous)).quotient_lift (rawOmega_respects M hM)

/-- The whole original physical image is EXACTLY the positive scalar locus. -/
theorem physical_image_eq_positive :
    Set.range (intoNative M hM) = {q : Space M hM | (0 : ℝ) < conformalFactor M hM q} := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact nativeOmega_positive M hM x
  · intro hq
    rcases cover M hM q with ⟨x, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact ⟨x, rfl⟩
    · have hz : z ∈ positiveDomain := hq
      exact ⟨nativePoint M hM z hz, (native_right_eq_iff M hM _ _).mpr ⟨hz, rfl⟩⟩
    · have hz : z ∈ positiveDomain := hq
      refine ⟨nativeSwap (nativePoint M hM z hz), (native_left_eq_iff M hM _ _).mpr ?_⟩
      exact (crossLeft_iff_native_point M hM _ z).mpr ⟨hz, rfl⟩

abbrev BoundaryParam := ℝ × Sphere

/-- Actual whole-sphere zero section, without any angular chart restriction. -/
def zeroSection (a : BoundaryParam) : EndSpace := (angles a.1 (0 : ℝ), a.2)

def zeroCoordinates (z : EndSpace) : BoundaryParam := (z.1 0, z.2)

private theorem zeroSection_omega (a : BoundaryParam) :
    omega (zeroSection a) = (0 : ℝ) := rfl

private theorem zeroCoordinates_section (a : BoundaryParam) :
    zeroCoordinates (zeroSection a) = a := rfl

private theorem zeroSection_coordinates (z : EndSpace) (hz : omega z = (0 : ℝ)) :
    zeroSection (zeroCoordinates z) = z := by
  apply Prod.ext
  · ext i
    fin_cases i
    · rfl
    · exact hz.symm
  · rfl

private theorem zeroSection_injective : Injective zeroSection := by
  intro a b h
  exact congrArg zeroCoordinates h

private theorem angles_continuous : Continuous (fun a : ℝ × ℝ => angles a.1 a.2) := by
  unfold angles
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

private theorem zeroSection_continuous : Continuous zeroSection :=
  (angles_continuous.comp (continuous_fst.prodMk continuous_const)).prodMk continuous_snd

private theorem zeroCoordinates_continuous : Continuous zeroCoordinates :=
  ((angleProj 0).continuous.comp continuous_fst).prodMk continuous_snd

def rightZero (a : BoundaryParam) : Space M hM := intoRight M hM (zeroSection a)
def leftZero (a : BoundaryParam) : Space M hM := intoLeft M hM (zeroSection a)
def rightBoundary : Set (Space M hM) := Set.range (rightZero M hM)
def leftBoundary : Set (Space M hM) := Set.range (leftZero M hM)
def zeroLocus : Set (Space M hM) := {q | conformalFactor M hM q = (0 : ℝ)}
abbrev ZeroSpace := ↥(zeroLocus M hM)

/-- Every actual scalar zero is exactly a right OR left zero-section image. -/
theorem zero_locus_point_return (q : Space M hM) :
    conformalFactor M hM q = (0 : ℝ) ↔
      (∃ a : BoundaryParam, rightZero M hM a = q) ∨
      (∃ a : BoundaryParam, leftZero M hM a = q) := by
  constructor
  · intro hq
    rcases cover M hM q with ⟨x, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact False.elim ((ne_of_gt (nativeOmega_positive M hM x)) hq)
    · exact Or.inl ⟨zeroCoordinates z,
        congrArg (intoRight M hM) (zeroSection_coordinates z hq)⟩
    · exact Or.inr ⟨zeroCoordinates z,
        congrArg (intoLeft M hM) (zeroSection_coordinates z hq)⟩
  · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩) <;> rfl

theorem zero_locus_eq : zeroLocus M hM = rightBoundary M hM ∪ leftBoundary M hM := by
  ext q
  exact zero_locus_point_return M hM q

/-- The two actual zero-section images survive DISJOINTLY in the actual quotient. -/
theorem zero_boundary_disjoint : Disjoint (rightBoundary M hM) (leftBoundary M hM) := by
  apply Set.disjoint_left.mpr
  intro q hr hl
  rcases hr with ⟨a, ha⟩
  rcases hl with ⟨b, hb⟩
  have hc := (right_left_eq_iff M hM (zeroSection a) (zeroSection b)).mp (ha.trans hb.symm)
  rcases hc with ⟨hz, hw, hp⟩
  exact (lt_irrefl (0 : ℝ)) hz

def rightParameter (a : BoundaryParam) : ZeroSpace M hM := ⟨rightZero M hM a, rfl⟩
def leftParameter (a : BoundaryParam) : ZeroSpace M hM := ⟨leftZero M hM a, rfl⟩

private theorem rightParameter_injective : Injective (rightParameter M hM) := by
  intro a b h
  exact zeroSection_injective ((right_eq_iff M hM _ _).mp (congrArg Subtype.val h))

private theorem leftParameter_injective : Injective (leftParameter M hM) := by
  intro a b h
  exact zeroSection_injective ((left_eq_iff M hM _ _).mp (congrArg Subtype.val h))

private theorem rightParameter_ne_left (a b : BoundaryParam) :
    rightParameter M hM a ≠ leftParameter M hM b := by
  intro h
  have he : rightZero M hM a = leftZero M hM b := congrArg Subtype.val h
  exact (Set.disjoint_left.mp (zero_boundary_disjoint M hM))
    ⟨a, rfl⟩ ⟨b, he.symm⟩

private theorem rightParameter_continuous : Continuous (rightParameter M hM) := by
  apply Continuous.subtype_mk
  exact (actual_open_embeddings M hM).2.1.continuous.comp zeroSection_continuous

private theorem leftParameter_continuous : Continuous (leftParameter M hM) := by
  apply Continuous.subtype_mk
  exact (actual_open_embeddings M hM).2.2.continuous.comp zeroSection_continuous

private theorem rightParameter_image (s : Set BoundaryParam) :
    rightParameter M hM '' s =
      (Subtype.val : ZeroSpace M hM → Space M hM) ⁻¹'
        (intoRight M hM '' (zeroCoordinates ⁻¹' s)) := by
  ext q
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨zeroSection a, ha, rfl⟩
  · rintro ⟨z, hz, hq⟩
    have hzero : omega z = (0 : ℝ) :=
      (factor_right M hM z).symm.trans
        ((congrArg (conformalFactor M hM) hq).trans q.property)
    refine ⟨zeroCoordinates z, hz, ?_⟩
    apply Subtype.ext
    exact (congrArg (intoRight M hM) (zeroSection_coordinates z hzero)).trans hq

private theorem leftParameter_image (s : Set BoundaryParam) :
    leftParameter M hM '' s =
      (Subtype.val : ZeroSpace M hM → Space M hM) ⁻¹'
        (intoLeft M hM '' (zeroCoordinates ⁻¹' s)) := by
  ext q
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨zeroSection a, ha, rfl⟩
  · rintro ⟨z, hz, hq⟩
    have hzero : omega z = (0 : ℝ) :=
      (factor_left M hM z).symm.trans
        ((congrArg (conformalFactor M hM) hq).trans q.property)
    refine ⟨zeroCoordinates z, hz, ?_⟩
    apply Subtype.ext
    exact (congrArg (intoLeft M hM) (zeroSection_coordinates z hzero)).trans hq

private theorem rightParameter_isOpenMap : IsOpenMap (rightParameter M hM) := by
  intro s hs
  rw [rightParameter_image M hM s]
  exact ((actual_open_embeddings M hM).2.1.isOpenMap _
    (hs.preimage zeroCoordinates_continuous)).preimage continuous_subtype_val

private theorem leftParameter_isOpenMap : IsOpenMap (leftParameter M hM) := by
  intro s hs
  rw [leftParameter_image M hM s]
  exact ((actual_open_embeddings M hM).2.2.isOpenMap _
    (hs.preimage zeroCoordinates_continuous)).preimage continuous_subtype_val

/-- Each actual zero section is an OPEN embedding in the actual ZERO SUBSPACE. -/
theorem actual_zero_section_open_embeddings :
    IsOpenEmbedding (rightParameter M hM) ∧ IsOpenEmbedding (leftParameter M hM) :=
  ⟨.of_continuous_injective_isOpenMap (rightParameter_continuous M hM)
      (rightParameter_injective M hM) (rightParameter_isOpenMap M hM),
    .of_continuous_injective_isOpenMap (leftParameter_continuous M hM)
      (leftParameter_injective M hM) (leftParameter_isOpenMap M hM)⟩

def boundaryParameter : BoundaryParam ⊕ BoundaryParam → ZeroSpace M hM :=
  Sum.elim (rightParameter M hM) (leftParameter M hM)

private theorem boundaryParameter_injective : Injective (boundaryParameter M hM) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (rightParameter_injective M hM h)
    | inr b => exact False.elim (rightParameter_ne_left M hM a b h)
  | inr a =>
    cases b with
    | inl b => exact False.elim (rightParameter_ne_left M hM b a h.symm)
    | inr b => exact congrArg Sum.inr (leftParameter_injective M hM h)

private theorem boundaryParameter_surjective : Surjective (boundaryParameter M hM) := by
  intro q
  rcases (zero_locus_point_return M hM q.val).mp q.property with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact ⟨Sum.inl a, Subtype.ext ha⟩
  · exact ⟨Sum.inr a, Subtype.ext ha⟩

private theorem boundaryParameter_continuous : Continuous (boundaryParameter M hM) :=
  (rightParameter_continuous M hM).sumElim (leftParameter_continuous M hM)

private theorem boundaryParameter_isOpenMap : IsOpenMap (boundaryParameter M hM) :=
  (rightParameter_isOpenMap M hM).sumElim (leftParameter_isOpenMap M hM)

/-- Independently earned continuous/open bijection from the TWO actual parameter copies. -/
def parameterHomeomorph : BoundaryParam ⊕ BoundaryParam ≃ₜ ZeroSpace M hM :=
  (Equiv.ofBijective (boundaryParameter M hM)
    ⟨boundaryParameter_injective M hM, boundaryParameter_surjective M hM⟩).toHomeomorphOfContinuousOpen
      (boundaryParameter_continuous M hM) (boundaryParameter_isOpenMap M hM)

/-- The requested ACTUAL zero-subspace homeomorphism, with actual R x S2 summands. -/
def zeroLocusHomeomorph : ZeroSpace M hM ≃ₜ BoundaryParam ⊕ BoundaryParam :=
  (parameterHomeomorph M hM).symm

/-- Literal point returns through the actual zero-subspace homeomorphism. -/
theorem zero_locus_homeomorphism_return :
    (∀ a : BoundaryParam, zeroLocusHomeomorph M hM (rightParameter M hM a) = Sum.inl a) ∧
    (∀ a : BoundaryParam, zeroLocusHomeomorph M hM (leftParameter M hM a) = Sum.inr a) := by
  constructor
  · intro a
    exact (parameterHomeomorph M hM).symm_apply_apply (Sum.inl a)
  · intro a
    exact (parameterHomeomorph M hM).symm_apply_apply (Sum.inr a)

private theorem rightParameter_range_open : IsOpen (Set.range (rightParameter M hM)) := by
  have h := rightParameter_isOpenMap M hM Set.univ isOpen_univ
  simpa (config := {congrConsts := false}) only [Set.image_univ] using h

private theorem leftParameter_range_open : IsOpen (Set.range (leftParameter M hM)) := by
  have h := leftParameter_isOpenMap M hM Set.univ isOpen_univ
  simpa (config := {congrConsts := false}) only [Set.image_univ] using h

private theorem relative_right_compl :
    (Set.range (rightParameter M hM))ᶜ = Set.range (leftParameter M hM) := by
  ext q
  constructor
  · intro hn
    rcases boundaryParameter_surjective M hM q with ⟨a, ha⟩
    cases a with
    | inl a => exact False.elim (hn ⟨a, ha⟩)
    | inr a => exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩
    exact rightParameter_ne_left M hM b a (hb.trans ha.symm)

private theorem relative_left_compl :
    (Set.range (leftParameter M hM))ᶜ = Set.range (rightParameter M hM) := by
  rw [← relative_right_compl M hM, compl_compl]

/-- BOTH actual boundary components are clopen RELATIVE to the actual zero subspace. -/
theorem zero_components_clopen :
    IsClopen (Set.range (rightParameter M hM)) ∧
      IsClopen (Set.range (leftParameter M hM)) := by
  refine ⟨⟨?_, rightParameter_range_open M hM⟩, ⟨?_, leftParameter_range_open M hM⟩⟩
  · apply isOpen_compl_iff.mp
    rw [relative_right_compl M hM]
    exact leftParameter_range_open M hM
  · apply isOpen_compl_iff.mp
    rw [relative_left_compl M hM]
    exact rightParameter_range_open M hM

theorem zero_locus_closed : IsClosed (zeroLocus M hM) :=
  isClosed_eq (actual_conformal_factor_descent M hM).1 continuous_const

private theorem rightBoundary_eq_zero_image :
    rightBoundary M hM = (Subtype.val : ZeroSpace M hM → Space M hM) ''
      Set.range (rightParameter M hM) := by
  ext q
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨rightParameter M hM a, ⟨a, rfl⟩, ha⟩
  · rintro ⟨z, ⟨a, ha⟩, hz⟩
    exact ⟨a, (congrArg Subtype.val ha).trans hz⟩

private theorem leftBoundary_eq_zero_image :
    leftBoundary M hM = (Subtype.val : ZeroSpace M hM → Space M hM) ''
      Set.range (leftParameter M hM) := by
  ext q
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨leftParameter M hM a, ⟨a, rfl⟩, ha⟩
  · rintro ⟨z, ⟨a, ha⟩, hz⟩
    exact ⟨a, (congrArg Subtype.val ha).trans hz⟩

/-- BOTH specified zero-section components are globally closed in the SAME whole quotient. -/
theorem zero_components_closed :
    IsClosed (rightBoundary M hM) ∧ IsClosed (leftBoundary M hM) := by
  have hc := (zero_locus_closed M hM).isClosedMap_subtype_val
  constructor
  · rw [rightBoundary_eq_zero_image M hM]
    exact hc _ (zero_components_clopen M hM).1.isClosed
  · rw [leftBoundary_eq_zero_image M hM]
    exact hc _ (zero_components_clopen M hM).2.isClosed

end SixBirdsQGGR.Continuum.C2KruskalTwoEndDefiningFunction

end
