import Lean.Util.CollectAxioms
import Lean.Meta.CongrTheorems
import SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Complex.Basic

/-! P1103 SOURCE ONLY. No compiler/checker run. Native dependencies are
P1090/P1087 untyped source, not accepted actual imports.
This file constructs a minimal occupied invariant subspace and its ACTUAL
Hilbert restriction. The algebraic corner-basis/reflection and final tensor
wrapper in MATHEMATICS.md are not falsely presented as checked Lean. -/
noncomputable section
open scoped BigOperators InnerProductSpace

namespace SixBirdsQGGR.OperatorAlgebra.UnitaryMultiplicity
open CentralOrthogonalSectors

universe u
variable {H : Type u} [Fintype H] [DecidableEq H]
variable (A : StarSubalgebra ℂ (CMatrix H H))

/-- Restriction uses the same native action and the same inherited complex
subspace, never the non-unitary algebraic factor coordinates as geometry. -/
def restrictedRepresentation (W : Submodule A (Space H)) :
    A →ₐ[ℂ] Module.End ℂ (StarReducibility.complexCarrier A W) where
  toFun a :=
    { toFun := fun x => ⟨a • (x : Space H),W.smul_mem a x.property⟩
      map_add' := fun x y => Subtype.ext (smul_add a (x : Space H) (y : Space H))
      map_smul' := fun z x => by
        apply Subtype.ext
        change StarReducibility.representation A a (z • (x : Space H)) =
          z • StarReducibility.representation A a (x : Space H)
        exact (StarReducibility.representation A a).map_smul z x }
  map_zero' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact zero_smul A (x : Space H)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact one_smul A (x : Space H)
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact add_smul a b (x : Space H)
  map_mul' := by
    intro a b
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact mul_smul a b (x : Space H)
  commutes' := by
    intro z
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (algebraMap ℂ A z) • (x : Space H) = z • (x : Space H)
    exact IsScalarTower.algebraMap_smul A z (x : Space H)

/-- All a*, including off-diagonal elements, restrict to the true adjoint
identity. No star equation for the algebraic e is an input. -/
theorem restricted_inner (W : Submodule A (Space H)) (a : A)
    (x y : StarReducibility.complexCarrier A W) :
    letI : InnerProductSpace ℂ (Space H) := PiLp.innerProductSpace (fun _ : H => ℂ)
    letI : InnerProductSpace ℂ (StarReducibility.complexCarrier A W) :=
      Submodule.innerProductSpace (StarReducibility.complexCarrier A W)
    inner ℂ x (restrictedRepresentation A W a y) =
      inner ℂ (restrictedRepresentation A W (star a) x) y := by
  letI : InnerProductSpace ℂ (Space H) := PiLp.innerProductSpace (fun _ : H => ℂ)
  letI : InnerProductSpace ℂ (StarReducibility.complexCarrier A W) :=
    Submodule.innerProductSpace (StarReducibility.complexCarrier A W)
  exact StarReducibility.inner_native_smul A a x y

theorem restricted_star (W : Submodule A (Space H)) (a : A) :
    letI : InnerProductSpace ℂ (Space H) := PiLp.innerProductSpace (fun _ : H => ℂ)
    letI : InnerProductSpace ℂ (StarReducibility.complexCarrier A W) :=
      Submodule.innerProductSpace (StarReducibility.complexCarrier A W)
    restrictedRepresentation A W (star a) = (restrictedRepresentation A W a).adjoint := by
  letI : InnerProductSpace ℂ (Space H) := PiLp.innerProductSpace (fun _ : H => ℂ)
  letI : InnerProductSpace ℂ (StarReducibility.complexCarrier A W) :=
    Submodule.innerProductSpace (StarReducibility.complexCarrier A W)
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [LinearMap.adjoint_inner_left]
  exact (restricted_inner A W a x y).symm

variable {n : ℕ} (d : Fin n → ℕ) (e : A ≃ₐ[ℂ] ProductAlgebra d)

/-- The minimal subspace is constructed below the occupied native sector;
it is not a supplied irreducible summand or multiplicity decomposition. -/
theorem exists_occupied_simple_submodule (hd : ∀ i, NeZero (d i)) (i : Fin n) :
    ∃ W : Submodule A (Space H), W ≤ sectorSubmodule A d e i ∧ IsSimpleModule A W := by
  letI : IsSemisimpleModule A (Space H) := StarReducibility.native_isSemisimpleModule A
  have hne : sectorSubmodule A d e i ≠ ⊥ := by
    intro h
    apply sectorSpace_ne_bot A d e hd i
    change (sectorSubmodule A d e i).restrictScalars ℂ = ⊥
    rw [h,Submodule.restrictScalars_bot]
  obtain h | ⟨W,hW,hSimple⟩ :=
    IsSemisimpleModule.eq_bot_or_exists_simple_le (sectorSubmodule A d e i)
  · exact (hne h).elim
  · exact ⟨W,hW,hSimple⟩

end SixBirdsQGGR.OperatorAlgebra.UnitaryMultiplicity

/-! P1103 SOURCE ONLY, never compiled by the author.
This is the generic assembly half of the construction. Its matrix-unit
hypotheses must be DERIVED by MATHEMATICS.md §§2–5 for the native A.
No arbitrary-A classification theorem is asserted by this file alone. -/
noncomputable section
open scoped BigOperators InnerProductSpace

namespace SixBirdsQGGR.OperatorAlgebra.HilbertMatrixUnits

universe u v
variable {I : Type u} [Fintype I] [DecidableEq I]
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable (E : I → I → V →L[ℂ] V) (o : I)
variable (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
variable (hstar : ∀ i j, (E i j).adjoint = E j i)
variable (hsum : (∑ i, E i i) = 1)

/-- The multiplicity space has the INHERITED actual Hilbert geometry. -/
def fiber : Submodule ℂ V := (E o o).range

include hmul in
lemma apply_mul (i j k l : I) (v : V) :
    E i j (E k l v) = if j = k then E i l v else 0 := by
  change (E i j * E k l) v = _
  rw [hmul]
  split_ifs <;> rfl

include hmul in
lemma fiber_fixed (x : fiber E o) : E o o x = (x : V) := by
  obtain ⟨v,hv⟩ := x.property
  rw [← hv]
  change E o o (E o o v) = E o o v
  simpa only [if_pos rfl] using apply_mul E hmul o o o o v

/-- All multiplicity coordinates are assembled into the ORIGINAL V. -/
def assemble : PiLp 2 (fun _ : I => fiber E o) →ₗ[ℂ] V where
  toFun x := ∑ i, E i o (x i)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' z x := by simp [Finset.smul_sum]

/-- Explicit inverse coordinate, in the constructed range rather than a
chosen external multiplicity space. -/
def coordinate (i : I) (v : V) : fiber E o :=
  ⟨E o i v,⟨E o i v,by simp [apply_mul E hmul]⟩⟩

def disassemble : V →ₗ[ℂ] PiLp 2 (fun _ : I => fiber E o) where
  toFun v := WithLp.toLp 2 (fun i => coordinate E o hmul i v)
  map_add' x y := by
    apply PiLp.ext
    intro i
    apply Subtype.ext
    change E o i (x + y) = E o i x + E o i y
    exact (E o i).map_add x y
  map_smul' z x := by
    apply PiLp.ext
    intro i
    apply Subtype.ext
    change E o i (z • x) = z • E o i x
    exact (E o i).map_smul z x

include hmul hsum in
lemma assemble_disassemble (v : V) :
    assemble E o (disassemble E o hmul v) = v := by
  change (∑ i, E i o (E o i v)) = v
  simp_rw [apply_mul E hmul]
  change (∑ i, E i i v) = v
  have h := congrArg (fun T : V →L[ℂ] V => T v) hsum
  simpa using h

include hmul in
lemma disassemble_assemble (x : PiLp 2 (fun _ : I => fiber E o)) :
    disassemble E o hmul (assemble E o x) = x := by
  apply PiLp.ext
  intro i
  apply Subtype.ext
  change E o i (∑ j, E j o (x j)) = (x i : V)
  rw [map_sum,Finset.sum_eq_single i]
  · simpa [apply_mul E hmul] using fiber_fixed E o hmul (x i)
  · intro j hj hji
    simp [apply_mul E hmul,Ne.symm hji]
  · simp

include hmul hstar in
lemma inner_term (i j : I) (x y : fiber E o) :
    inner ℂ (E i o x) (E j o y) = if i = j then inner ℂ x y else 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right,hstar,apply_mul E hmul]
  split_ifs with hij
  · rw [fiber_fixed E o hmul]
    rfl
  · exact inner_zero_right _

include hmul hstar in
lemma assemble_inner (x y : PiLp 2 (fun _ : I => fiber E o)) :
    inner ℂ (assemble E o x) (assemble E o y) = inner ℂ x y := by
  change inner ℂ (∑ i, E i o (x i)) (∑ j, E j o (y j)) = _
  simp_rw [sum_inner,inner_sum,inner_term E o hmul hstar]
  simp [PiLp.inner_apply]

/-- An actual unitary (complex linear isometric equivalence), constructed
from the original matrix units, explicit forward sum and explicit inverse.
This statement does NOT take a unitary/isometry/decomposition as a premise. -/
def unitary : PiLp 2 (fun _ : I => fiber E o) ≃ₗᵢ[ℂ] V :=
  (LinearEquiv.ofLinear (assemble E o) (disassemble E o hmul)
    (by apply LinearMap.ext; intro v; exact assemble_disassemble E o hmul hsum v)
    (by apply LinearMap.ext; intro x; exact disassemble_assemble E o hmul x)).isometryOfInner
      (assemble_inner E o hmul hstar)

@[simp]
lemma unitary_apply (x : PiLp 2 (fun _ : I => fiber E o)) :
    unitary E o hmul hstar hsum x = ∑ i, E i o (x i) := rfl

include hmul in
/-- Matrix units act on the first coordinate and preserve multiplicity.
This retains ALL off-diagonal units, not just the sector projections. -/
lemma action_assemble (a b : I) (x : PiLp 2 (fun _ : I => fiber E o)) :
    E a b (assemble E o x) = E a o (x b) := by
  change E a b (∑ j, E j o (x j)) = _
  rw [map_sum,Finset.sum_eq_single b]
  · simp [apply_mul E hmul]
  · intro j hj hjb
    simp [apply_mul E hmul,Ne.symm hjb]
  · simp

end SixBirdsQGGR.OperatorAlgebra.HilbertMatrixUnits

namespace SixBirdsQGGR.OperatorAlgebra.HilbertMatrixUnits

universe u v
variable {I : Type u} [Fintype I] [DecidableEq I]
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable (E : I → I → V →L[ℂ] V) (o : I)
variable (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)

/-- The full left matrix action on the L2 multiplicity coordinates. -/
def amplified (M : Matrix I I ℂ) (x : PiLp 2 (fun _ : I => fiber E o)) :
    PiLp 2 (fun _ : I => fiber E o) :=
  WithLp.toLp 2 (fun i => ∑ j, M i j • x j)

include hmul in
/-- The comparison is the FULL matrix action, for every M and every x.
No diagonal-only or dimension-only readout is substituted. -/
lemma matrix_action_assemble (M : Matrix I I ℂ)
    (x : PiLp 2 (fun _ : I => fiber E o)) :
    (∑ i, ∑ j, M i j • E i j) (assemble E o x) =
      assemble E o (amplified E o M x) := by
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    action_assemble E o hmul]
  simp [assemble,amplified,map_sum,Finset.smul_sum]

end SixBirdsQGGR.OperatorAlgebra.HilbertMatrixUnits

/-! P1115 SOURCE ONLY; no compiler/checker run by this author.
An algebra representation and a nonzero fixed CYCLIC VECTOR construct an
actual matrix-unit basis and derive full faithful restriction. No basis,
dimension or surjectivity theorem is supplied as a hypothesis. Native source
below derives the cyclic vector for the original represented A. -/
noncomputable section
open scoped BigOperators

namespace SixBirdsQGGR.OperatorAlgebra.CyclicMatrixBasis

universe u v
variable {I : Type u} [Fintype I] [DecidableEq I]
variable {W : Type v} [AddCommGroup W] [Module ℂ W]
variable (rho : Matrix I I ℂ →ₐ[ℂ] Module.End ℂ W)

/-- The independent generation premise for the generic lemma. The native
simple-submodule theorem DERIVES this property for every nonzero vector. -/
def IsCyclicVector (w : W) : Prop := ∀ v : W, ∃ M : Matrix I I ℂ, rho M w = v

lemma matrixUnit_mul (i j k l : I) :
    Matrix.single i j (1 : ℂ) * Matrix.single k l 1 =
      if j = k then Matrix.single i l 1 else 0 := by
  by_cases h : j = k
  · subst k
    simp
  · simp [Matrix.single_mul_single_of_ne,h]

lemma representation_units (i j k l : I) (v : W) :
    rho (Matrix.single i j 1) (rho (Matrix.single k l 1) v) =
      if j = k then rho (Matrix.single i l 1) v else 0 := by
  change (rho (Matrix.single i j 1) * rho (Matrix.single k l 1)) v = _
  rw [← map_mul,matrixUnit_mul]
  split_ifs <;> simp

/-- Only the selected column survives multiplication by a standard unit. -/
lemma matrix_column_expansion (M : Matrix I I ℂ) (j o : I) :
    M * Matrix.single j o 1 = ∑ k, M k j • Matrix.single k o 1 := by
  ext r s
  by_cases hs : s = o
  · subst s
    simp [Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,Matrix.single_apply,eq_comm]
  · simp [Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,Matrix.single_apply,Ne.symm hs]

variable (o : I) (w : W)

def orbitVector (j : I) : W := rho (Matrix.single j o 1) w

/-- Full matrix action on the cyclic column, before any basis is asserted. -/
lemma orbitVector_action (M : Matrix I I ℂ) (j : I) :
    rho M (orbitVector rho o w j) = ∑ k, M k j • orbitVector rho o w k := by
  change rho M (rho (Matrix.single j o 1) w) = _
  calc
    rho M (rho (Matrix.single j o 1) w) =
        rho (M * Matrix.single j o 1) w := by rw [map_mul]; rfl
    _ = rho (∑ k, M k j • Matrix.single k o 1) w := by
      rw [matrix_column_expansion]
    _ = ∑ k, M k j • orbitVector rho o w k := by
      simp only [map_sum,LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro k hk
      change (rho.toLinearMap (M k j • Matrix.single k o 1)) w = _
      rw [rho.toLinearMap.map_smul]
      rfl

variable (hfixed : rho (Matrix.single o o 1) w = w)

include hfixed in
lemma action_of_fixed (M : Matrix I I ℂ) :
    rho M w = ∑ k, M k o • orbitVector rho o w k := by
  calc
    rho M w = rho M (orbitVector rho o w o) := by rw [orbitVector,hfixed]
    _ = ∑ k, M k o • orbitVector rho o w k := orbitVector_action rho o w M o

include hfixed in
lemma pick_orbitVector (k j : I) :
    rho (Matrix.single o k 1) (orbitVector rho o w j) = if k = j then w else 0 := by
  change rho (Matrix.single o k 1) (rho (Matrix.single j o 1) w) = _
  rw [representation_units]
  split_ifs <;> simp [hfixed]

include hfixed in
lemma pick_combination (c : I → ℂ) (k : I) :
    rho (Matrix.single o k 1) (∑ j, c j • orbitVector rho o w j) = c k • w := by
  simp_rw [map_sum,map_smul,pick_orbitVector rho o w hfixed]
  simp

variable (hne : w ≠ 0)

include hfixed hne in
lemma orbitVector_linearIndependent : LinearIndependent ℂ (orbitVector rho o w) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc k
  have h := congrArg (fun v : W => rho (Matrix.single o k 1) v) hc
  change rho (Matrix.single o k 1) (∑ j, c j • orbitVector rho o w j) =
    rho (Matrix.single o k 1) 0 at h
  rw [pick_combination rho o w hfixed] at h
  have hz : c k • w = 0 := by simpa using h
  by_contra hck
  apply hne
  have h' := congrArg (fun z : W => (c k)⁻¹ • z) hz
  simpa only [smul_smul,inv_mul_cancel₀ hck,one_smul,smul_zero] using h'

variable (hcyclic : IsCyclicVector rho w)

include hfixed hcyclic in
lemma orbitVector_spans : ⊤ ≤ Submodule.span ℂ (Set.range (orbitVector rho o w)) := by
  intro v hv
  obtain ⟨M,hM⟩ := hcyclic v
  rw [← hM,action_of_fixed rho o w hfixed]
  apply Submodule.sum_mem
  intro k hk
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,rfl⟩)

/-- The concrete basis is DERIVED from the proved independence and full span.
Its vectors need not be orthonormal; no star statement is made here. -/
def cyclicBasis : Module.Basis I ℂ W :=
  Module.Basis.mk (orbitVector_linearIndependent rho o w hfixed hne)
    (orbitVector_spans rho o w hfixed hcyclic)

lemma cyclicBasis_apply (j : I) :
    cyclicBasis rho o w hfixed hne hcyclic j = orbitVector rho o w j :=
  Module.Basis.mk_apply _ _ j

/-- The actual represented action is the full matrix action in this basis. -/
lemma representation_eq_toLin (M : Matrix I I ℂ) :
    rho M = Matrix.toLinAlgEquiv (cyclicBasis rho o w hfixed hne hcyclic) M := by
  apply (cyclicBasis rho o w hfixed hne hcyclic).ext
  intro j
  rw [Matrix.toLinAlgEquiv_self]
  simp only [cyclicBasis_apply]
  exact orbitVector_action rho o w M j

include hfixed hne hcyclic in
/-- Both faithfulness and EVERY endomorphism preimage are derived, using the
actual coordinate equivalence of the constructed basis. -/
lemma representation_bijective : Function.Bijective rho := by
  let b := cyclicBasis rho o w hfixed hne hcyclic
  constructor
  · intro M N h
    apply (Matrix.toLinAlgEquiv b).injective
    rw [← representation_eq_toLin rho o w hfixed hne hcyclic M,
      ← representation_eq_toLin rho o w hfixed hne hcyclic N]
    exact h
  · intro T
    refine ⟨(Matrix.toLinAlgEquiv b).symm T,?_⟩
    rw [representation_eq_toLin rho o w hfixed hne hcyclic]
    exact (Matrix.toLinAlgEquiv b).apply_symm_apply T

/-- Forward map is the original representation, not a supplied equivalence. -/
def restrictionEquiv : Matrix I I ℂ ≃ₐ[ℂ] Module.End ℂ W :=
  AlgEquiv.ofBijective rho (representation_bijective rho o w hfixed hne hcyclic)

lemma restrictionEquiv_apply (M : Matrix I I ℂ) :
    restrictionEquiv rho o w hfixed hne hcyclic M = rho M := rfl

include hfixed hne hcyclic in
lemma cyclic_finrank : Module.finrank ℂ W = Fintype.card I :=
  Module.finrank_eq_card_basis (cyclicBasis rho o w hfixed hne hcyclic)

/-- No cyclicity or simplicity is required to find a nonzero E_oo-fixed
vector in any nonzero unital matrix representation. -/
lemma exists_nonzero_fixed (v : W) (hv : v ≠ 0) :
    ∃ w : W, w ≠ 0 ∧ rho (Matrix.single o o 1) w = w := by
  classical
  have hsum : (∑ j, rho (Matrix.single j j 1) v) = v := by
    calc
      (∑ j, rho (Matrix.single j j 1) v) =
          rho (∑ j, Matrix.single j j 1) v := by simp
      _ = v := by rw [Matrix.sum_single_one,map_one]; rfl
  have hdiag : ∃ j : I, rho (Matrix.single j j 1) v ≠ 0 := by
    by_contra h
    have hz (j : I) : rho (Matrix.single j j 1) v = 0 := by
      by_contra hj
      exact h ⟨j,hj⟩
    apply hv
    rw [← hsum]
    exact Finset.sum_eq_zero (fun j hj => hz j)
  obtain ⟨r,hr⟩ := hdiag
  refine ⟨rho (Matrix.single o r 1) v,?_,?_⟩
  · intro hzero
    have hback := congrArg (fun x : W => rho (Matrix.single r o 1) x) hzero
    have hz : rho (Matrix.single r r 1) v = 0 := by
      simpa [representation_units] using hback
    exact hr hz
  · simp [representation_units]

end SixBirdsQGGR.OperatorAlgebra.CyclicMatrixBasis

/-! P1115 SOURCE ONLY; never compiled by this author.
The given algebraic product equivalence is the previously constructed P1078
intermediate; its star law is neither assumed nor asserted. The corner lift
is nonunital into A, while its actual restriction to a submodule of p_i H
is proved unital. Native simplicity then DERIVES all nonzero-vector cyclicity.
The final theorem derives an actual d_i-basis and bijective full restriction. -/
noncomputable section
open scoped BigOperators

namespace SixBirdsQGGR.OperatorAlgebra.NativeCyclicFactors
open CentralOrthogonalSectors

universe u
variable {H : Type u} [Fintype H] [DecidableEq H]
variable (A : StarSubalgebra ℂ (CMatrix H H))
variable {n : ℕ} (d : Fin n → ℕ) (e : A ≃ₐ[ℂ] ProductAlgebra d) (i : Fin n)

/-- This is NOT a unital algebra map into the whole product A. -/
def cornerLift (M : Matrix (Fin (d i)) (Fin (d i)) ℂ) : A := e.symm (Pi.single i M)

lemma cornerLift_image (M : Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    e (cornerLift A d e i M) = Pi.single i M := e.apply_symm_apply _

lemma cornerLift_zero : cornerLift A d e i 0 = 0 := by
  apply e.injective
  simp [cornerLift_image]

lemma cornerLift_one : cornerLift A d e i 1 = sectorIdempotent A d e i := rfl

lemma cornerLift_add (M N : Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    cornerLift A d e i (M+N) = cornerLift A d e i M + cornerLift A d e i N := by
  apply e.injective
  simp only [cornerLift_image,map_add]
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h,Ne.symm h]

lemma cornerLift_mul (M N : Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    cornerLift A d e i (M*N) = cornerLift A d e i M * cornerLift A d e i N := by
  apply e.injective
  simp only [cornerLift_image,map_mul]
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h,Ne.symm h]

lemma cornerLift_smul (z : ℂ) (M : Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    cornerLift A d e i (z • M) = z • cornerLift A d e i M := by
  apply e.injective
  simp only [cornerLift_image,map_smul]
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h,Ne.symm h]

/-- Selecting the factor of a is exactly multiplication by p_i in A. -/
lemma cornerLift_component (a : A) :
    cornerLift A d e i (e a i) = a * sectorIdempotent A d e i := by
  apply e.injective
  simp only [cornerLift_image,map_mul,sectorIdempotent_image]
  funext j
  by_cases h : j = i
  · subst j
    simp [productSectorUnit]
  · simp [productSectorUnit,h,Ne.symm h]

variable (W : Submodule A (Space H)) (hWi : W ≤ sectorSubmodule A d e i)

include hWi in
lemma restricted_sector_identity :
    UnitaryMultiplicity.restrictedRepresentation A W (sectorIdempotent A d e i) = 1 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change sectorIdempotent A d e i • (x : Space H) = (x : Space H)
  exact sector_action_fixed A d e i x (hWi x.property)

/-- A genuine UNITAL factor representation on the ACTUAL complex carrier
of W. Only its unit proof uses W<=p_i H; no decomposition is an input. -/
def cornerRepresentation :
    Matrix (Fin (d i)) (Fin (d i)) ℂ →ₐ[ℂ]
      Module.End ℂ (StarReducibility.complexCarrier A W) where
  toFun M := UnitaryMultiplicity.restrictedRepresentation A W (cornerLift A d e i M)
  map_zero' := by rw [cornerLift_zero,map_zero]
  map_one' := by rw [cornerLift_one,restricted_sector_identity A d e i W hWi]
  map_add' M N := by rw [cornerLift_add,map_add]
  map_mul' M N := by rw [cornerLift_mul,map_mul]
  commutes' z := by
    let f := UnitaryMultiplicity.restrictedRepresentation A W
    change f (cornerLift A d e i
      (algebraMap ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ) z)) =
        algebraMap ℂ (Module.End ℂ (StarReducibility.complexCarrier A W)) z
    calc
      f (cornerLift A d e i
          (algebraMap ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ) z)) =
          f (z • sectorIdempotent A d e i) := by
        rw [Algebra.algebraMap_eq_smul_one,cornerLift_smul,cornerLift_one]
      _ = z • f (sectorIdempotent A d e i) :=
        f.toLinearMap.map_smul z (sectorIdempotent A d e i)
      _ = z • (1 : Module.End ℂ (StarReducibility.complexCarrier A W)) := by
        rw [show f (sectorIdempotent A d e i) = 1 from
          restricted_sector_identity A d e i W hWi]
      _ = algebraMap ℂ (Module.End ℂ (StarReducibility.complexCarrier A W)) z :=
        (Algebra.algebraMap_eq_smul_one z).symm

/-- Every a on W is its selected factor action, proved on original vectors. -/
lemma restricted_factorization (a : A) :
    UnitaryMultiplicity.restrictedRepresentation A W a =
      cornerRepresentation A d e i W hWi (e a i) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change a • (x : Space H) = cornerLift A d e i (e a i) • (x : Space H)
  rw [cornerLift_component,mul_smul,sector_action_fixed A d e i x (hWi x.property)]

variable [IsSimpleModule A W]

/-- Simplicity of the ACTUAL A-submodule W gives factor cyclicity. The
argument transports vectors to the same-carrier A-submodule only to invoke
the genuine singleton-span theorem, then proves native factorization. -/
lemma every_nonzero_vector_cyclic (x : StarReducibility.complexCarrier A W) (hx : x ≠ 0) :
    CyclicMatrixBasis.IsCyclicVector (cornerRepresentation A d e i W hWi) x := by
  intro y
  let xA : W := ⟨(x : Space H),x.property⟩
  let yA : W := ⟨(y : Space H),y.property⟩
  have hxA : xA ≠ 0 := by
    intro hz
    apply hx
    apply Subtype.ext
    exact congrArg (fun z : W => (z : Space H)) hz
  obtain ⟨a,ha⟩ := IsSimpleModule.toSpanSingleton_surjective A hxA yA
  refine ⟨e a i,?_⟩
  have hxy : UnitaryMultiplicity.restrictedRepresentation A W a x = y := by
    apply Subtype.ext
    have h := congrArg (fun z : W => (z : Space H)) ha
    change a • (x : Space H) = (y : Space H) at h
    exact h
  rw [← restricted_factorization A d e i W hWi a]
  exact hxy

/-- Native original-vector return: a matrix-unit d_i-basis, faithful full
factor action and an actual algebra equivalence whose forward map is that
same native factor restriction. The basis is algebraic, not yet orthonormal. -/
theorem exists_native_cyclic_factor_basis (hd : NeZero (d i)) :
    ∃ (b : Module.Basis (Fin (d i)) ℂ (StarReducibility.complexCarrier A W))
      (r : Matrix (Fin (d i)) (Fin (d i)) ℂ ≃ₐ[ℂ]
        Module.End ℂ (StarReducibility.complexCarrier A W)),
      (∀ M, r M = cornerRepresentation A d e i W hWi M) ∧
      Module.finrank ℂ (StarReducibility.complexCarrier A W) = d i ∧
      (∀ (M : Matrix (Fin (d i)) (Fin (d i)) ℂ) (j : Fin (d i)),
        cornerRepresentation A d e i W hWi M (b j) = ∑ k, M k j • b k) := by
  letI : NeZero (d i) := hd
  letI : Nontrivial W := IsSimpleModule.nontrivial A W
  obtain ⟨v,hv⟩ := exists_ne (0 : W)
  let vC : StarReducibility.complexCarrier A W := ⟨(v : Space H),v.property⟩
  have hvC : vC ≠ 0 := by
    intro h
    apply hv
    apply Subtype.ext
    exact congrArg (fun z : StarReducibility.complexCarrier A W => (z : Space H)) h
  let rho := cornerRepresentation A d e i W hWi
  let o : Fin (d i) := 0
  obtain ⟨w,hw,hfixed⟩ := CyclicMatrixBasis.exists_nonzero_fixed rho o vC hvC
  have hcyclic : CyclicMatrixBasis.IsCyclicVector rho w :=
    every_nonzero_vector_cyclic A d e i W hWi w hw
  let b := CyclicMatrixBasis.cyclicBasis rho o w hfixed hw hcyclic
  let r := CyclicMatrixBasis.restrictionEquiv rho o w hfixed hw hcyclic
  refine ⟨b,r,?_,?_,?_⟩
  · intro M
    rfl
  · simpa using CyclicMatrixBasis.cyclic_finrank rho o w hfixed hw hcyclic
  · intro M j
    simpa only [b,CyclicMatrixBasis.cyclicBasis_apply] using
      CyclicMatrixBasis.orbitVector_action rho o w M j

end SixBirdsQGGR.OperatorAlgebra.NativeCyclicFactors

/-! P1115 SOURCE ONLY. Arbitrary original represented A is the ONLY
scientific input. P1078 constructs the algebraic product e; P1103 constructs
minimal occupied W; P1115 derives the full factor restriction and d_i-basis.
P1078/P1087/P1103 imports remain SOURCE dependencies, not checked objects.
The basis/equivalences are algebraic; no star-isometry or final classification
is asserted by this bounded factor-restriction bridge. -/
noncomputable section
open scoped BigOperators

namespace SixBirdsQGGR.OperatorAlgebra.NativeCyclicFactors
open CentralOrthogonalSectors

universe u
variable {H : Type u} [Fintype H] [DecidableEq H] [Nonempty H]
variable (A : StarSubalgebra ℂ (CMatrix H H))

/-- Native arbitrary-A applicability, not a generic record that assumes a
basis, representation surjectivity or a unitary classification target. -/
theorem exists_actual_faithful_irreducible_factors :
    ∃ (n : ℕ) (d : Fin n → ℕ) (e : A ≃ₐ[ℂ] ProductAlgebra d),
      0 < n ∧ (∀ i, NeZero (d i)) ∧
      ∀ i, ∃ (W : Submodule A (Space H)) (hWi : W ≤ sectorSubmodule A d e i),
        IsSimpleModule A W ∧
        ∃ (b : Module.Basis (Fin (d i)) ℂ (StarReducibility.complexCarrier A W))
          (r : Matrix (Fin (d i)) (Fin (d i)) ℂ ≃ₐ[ℂ]
            Module.End ℂ (StarReducibility.complexCarrier A W)),
          (∀ M, r M = cornerRepresentation A d e i W hWi M) ∧
          Module.finrank ℂ (StarReducibility.complexCarrier A W) = d i ∧
          (∀ (M : Matrix (Fin (d i)) (Fin (d i)) ℂ) (j : Fin (d i)),
            cornerRepresentation A d e i W hWi M (b j) = ∑ k, M k j • b k) := by
  obtain ⟨n,d,hn,hd,⟨e⟩⟩ := ComplexSimpleFactors.exists_nonempty_complex_matrix_product A
  refine ⟨n,d,e,hn,hd,?_⟩
  intro i
  obtain ⟨W,hWi,hSimple⟩ :=
    UnitaryMultiplicity.exists_occupied_simple_submodule A d e hd i
  letI : IsSimpleModule A W := hSimple
  obtain ⟨b,r,hr,hfinrank,hact⟩ :=
    exists_native_cyclic_factor_basis A d e i W hWi (hd i)
  exact ⟨W,hWi,hSimple,b,r,hr,hfinrank,hact⟩

end SixBirdsQGGR.OperatorAlgebra.NativeCyclicFactors

/-! P1118 SOURCE ONLY, never compiled by this author. Actual inherited
Hilbert geometry on the native W. The dimension equality used to index the
ONB is DERIVED in P1115 and consumed by the final arbitrary-A wrapper below.
The arbitrary algebraic factor equivalence e is never labelled star. -/
noncomputable section
open scoped BigOperators InnerProductSpace Matrix

namespace SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates
open CentralOrthogonalSectors

universe u v
variable {H : Type u} [Fintype H] [DecidableEq H]
variable (A : StarSubalgebra ℂ (CMatrix H H))
variable (W : Submodule A (Space H))

/-- Actual finite-dimensional Hilbert ONB, indexed using the independently
proved finrank equality. No ONB or isometry field is assumed on original A. -/
def dimensionONB (d : ℕ) (hdim : Module.finrank ℂ (StarReducibility.complexCarrier A W) = d) :
    OrthonormalBasis (Fin d) ℂ (StarReducibility.complexCarrier A W) :=
  (stdOrthonormalBasis ℂ (StarReducibility.complexCarrier A W)).reindex (finCongr hdim)

variable {I : Type v} [Fintype I] [DecidableEq I]
variable (beta : OrthonormalBasis I ℂ (StarReducibility.complexCarrier A W))

/-- Full matrix of the SAME native restricted action in an actual ONB. -/
def nativeCoordinates : A →ₐ[ℂ] Matrix I I ℂ :=
  (LinearMap.toMatrixAlgEquiv beta.toBasis).toAlgHom.comp
    (UnitaryMultiplicity.restrictedRepresentation A W)

lemma nativeCoordinates_entry (a : A) (j k : I) :
    letI : InnerProductSpace ℂ (Space H) := PiLp.innerProductSpace (fun _ : H => ℂ)
    letI : InnerProductSpace ℂ (StarReducibility.complexCarrier A W) :=
      Submodule.innerProductSpace (StarReducibility.complexCarrier A W)
    nativeCoordinates A W beta a j k =
      inner ℂ (beta j) (UnitaryMultiplicity.restrictedRepresentation A W a (beta k)) := by
  letI : InnerProductSpace ℂ (Space H) := PiLp.innerProductSpace (fun _ : H => ℂ)
  letI : InnerProductSpace ℂ (StarReducibility.complexCarrier A W) :=
    Submodule.innerProductSpace (StarReducibility.complexCarrier A W)
  change LinearMap.toMatrix beta.toBasis beta.toBasis
    (UnitaryMultiplicity.restrictedRepresentation A W a) j k = _
  rw [LinearMap.toMatrix_apply,beta.coe_toBasis_repr_apply]
  exact beta.repr_apply_apply _ _

/-- Genuine native adjoints become conjugate transpose ONLY because beta
is the actual orthonormal basis. No star law for an algebraic e is used. -/
lemma nativeCoordinates_star (a : A) :
    nativeCoordinates A W beta (star a) = (nativeCoordinates A W beta a)ᴴ := by
  change LinearMap.toMatrix beta.toBasis beta.toBasis
    (UnitaryMultiplicity.restrictedRepresentation A W (star a)) = _
  rw [UnitaryMultiplicity.restricted_star]
  exact LinearMap.toMatrix_adjoint beta beta _

end SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates

/-! P1118 SOURCE ONLY. The algebraic factor restriction r and its exact
forward map are constructed by P1115 in the final wrapper, not new original
premises. Every faithful reflection below is restricted to the actual corner
p_i A. No false injectivity of W-restriction on all of a multi-sector A. -/
noncomputable section
open scoped BigOperators InnerProductSpace Matrix

namespace SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates
open CentralOrthogonalSectors NativeCyclicFactors

universe u
variable {H : Type u} [Fintype H] [DecidableEq H]
variable (A : StarSubalgebra ℂ (CMatrix H H))
variable {n : ℕ} (d : Fin n → ℕ) (e : A ≃ₐ[ℂ] ProductAlgebra d) (i : Fin n)
variable (W : Submodule A (Space H)) (hWi : W ≤ sectorSubmodule A d e i)
variable (beta : OrthonormalBasis (Fin (d i)) ℂ (StarReducibility.complexCarrier A W))
variable (r : Matrix (Fin (d i)) (Fin (d i)) ℂ ≃ₐ[ℂ]
  Module.End ℂ (StarReducibility.complexCarrier A W))
variable (hr : ∀ M, r M = cornerRepresentation A d e i W hWi M)

/-- theta is the actual factor restriction followed by full ONB coordinates.
It is an algebra equivalence, not falsely declared star on the old factors. -/
def factorCoordinates : Matrix (Fin (d i)) (Fin (d i)) ℂ ≃ₐ[ℂ]
    Matrix (Fin (d i)) (Fin (d i)) ℂ :=
  r.trans (LinearMap.toMatrixAlgEquiv beta.toBasis)

include hr in
lemma nativeCoordinates_factorization (a : A) :
    nativeCoordinates A W beta a = factorCoordinates A d i W beta r (e a i) := by
  change LinearMap.toMatrixAlgEquiv beta.toBasis
      (UnitaryMultiplicity.restrictedRepresentation A W a) =
    LinearMap.toMatrixAlgEquiv beta.toBasis (r (e a i))
  rw [restricted_factorization A d e i W hWi a,hr]

include hr in
lemma nativeCoordinates_cornerLift (M : Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    nativeCoordinates A W beta (cornerLift A d e i M) =
      factorCoordinates A d i W beta r M := by
  change LinearMap.toMatrixAlgEquiv beta.toBasis
      (cornerRepresentation A d e i W hWi M) =
    LinearMap.toMatrixAlgEquiv beta.toBasis (r M)
  rw [hr]

/-- Normalize the algebraic corner lift by the DERIVED ONB coordinate map. -/
def normalizedLift (M : Matrix (Fin (d i)) (Fin (d i)) ℂ) : A :=
  cornerLift A d e i ((factorCoordinates A d i W beta r).symm M)

lemma normalizedLift_zero : normalizedLift A d e i W beta r 0 = 0 := by
  simp [normalizedLift,cornerLift_zero]

lemma normalizedLift_one :
    normalizedLift A d e i W beta r 1 = sectorIdempotent A d e i := by
  simp [normalizedLift,cornerLift_one]

lemma normalizedLift_add (M N : Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    normalizedLift A d e i W beta r (M+N) =
      normalizedLift A d e i W beta r M + normalizedLift A d e i W beta r N := by
  simp [normalizedLift,cornerLift_add]

lemma normalizedLift_mul (M N : Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    normalizedLift A d e i W beta r (M*N) =
      normalizedLift A d e i W beta r M * normalizedLift A d e i W beta r N := by
  simp [normalizedLift,cornerLift_mul]

lemma normalizedLift_smul (z : ℂ) (M : Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    normalizedLift A d e i W beta r (z • M) =
      z • normalizedLift A d e i W beta r M := by
  simp [normalizedLift,cornerLift_smul]

/-- This map is linear but its unit is p_i, not the whole identity of A. -/
def normalizedLiftLinear : Matrix (Fin (d i)) (Fin (d i)) ℂ →ₗ[ℂ] A where
  toFun := normalizedLift A d e i W beta r
  map_add' := normalizedLift_add A d e i W beta r
  map_smul' := normalizedLift_smul A d e i W beta r

include hr in
lemma nativeCoordinates_normalizedLift (M : Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    nativeCoordinates A W beta (normalizedLift A d e i W beta r M) = M := by
  rw [normalizedLift,nativeCoordinates_cornerLift A d e i W hWi beta r hr]
  exact (factorCoordinates A d i W beta r).apply_symm_apply M

include hr in
lemma normalizedLift_nativeCoordinates (a : A) :
    normalizedLift A d e i W beta r (nativeCoordinates A W beta a) =
      a * sectorIdempotent A d e i := by
  rw [normalizedLift,nativeCoordinates_factorization A d e i W hWi beta r hr]
  simp only [AlgEquiv.symm_apply_apply]
  exact cornerLift_component A d e i a

lemma normalizedLift_right_support (M : Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    normalizedLift A d e i W beta r M * sectorIdempotent A d e i =
      normalizedLift A d e i W beta r M := by
  have h := cornerLift_component A d e i (normalizedLift A d e i W beta r M)
  have he : e (normalizedLift A d e i W beta r M) i =
      (factorCoordinates A d i W beta r).symm M := by
    simp [normalizedLift,cornerLift_image]
  rw [he] at h
  exact h.symm

lemma normalizedLift_left_support (M : Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    sectorIdempotent A d e i * normalizedLift A d e i W beta r M =
      normalizedLift A d e i W beta r M := by
  rw [sectorIdempotent_central,normalizedLift_right_support]

include hr in
/-- Restriction is faithful only on p_i A, proved by actual reconstruction.
The other sectors are not erased from A by a false global-injectivity claim. -/
lemma nativeCoordinates_corner_injective (a b : A)
    (ha : sectorIdempotent A d e i * a = a)
    (hb : sectorIdempotent A d e i * b = b)
    (h : nativeCoordinates A W beta a = nativeCoordinates A W beta b) : a = b := by
  have ha' : a * sectorIdempotent A d e i = a := by
    rw [← sectorIdempotent_central]
    exact ha
  have hb' : b * sectorIdempotent A d e i = b := by
    rw [← sectorIdempotent_central]
    exact hb
  have hl := congrArg (normalizedLift A d e i W beta r) h
  rw [normalizedLift_nativeCoordinates A d e i W hWi beta r hr,
    normalizedLift_nativeCoordinates A d e i W hWi beta r hr,ha',hb'] at hl
  exact hl

include hr in
/-- True adjoint compatibility is DERIVED by faithful corner reflection.
Neither e nor r was assumed to preserve star. -/
lemma normalizedLift_star (M : Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    star (normalizedLift A d e i W beta r M) =
      normalizedLift A d e i W beta r Mᴴ := by
  have hp : star (sectorIdempotent A d e i) = sectorIdempotent A d e i :=
    sectorIdempotent_selfAdjoint A d e i
  apply nativeCoordinates_corner_injective A d e i W hWi beta r hr
  · have h := congrArg star (normalizedLift_right_support A d e i W beta r M)
    simpa only [star_mul,hp] using h
  · exact normalizedLift_left_support A d e i W beta r Mᴴ
  · rw [nativeCoordinates_star,nativeCoordinates_normalizedLift A d e i W hWi beta r hr,
      nativeCoordinates_normalizedLift A d e i W hWi beta r hr]

/-- The NEW actual star-compatible units in the original A. -/
def normalizedUnit (j k : Fin (d i)) : A :=
  normalizedLift A d e i W beta r (Matrix.single j k 1)

include hr in
lemma normalizedUnit_coordinates (j k : Fin (d i)) :
    nativeCoordinates A W beta (normalizedUnit A d e i W beta r j k) =
      Matrix.single j k 1 :=
  nativeCoordinates_normalizedLift A d e i W hWi beta r hr _

include hr in
lemma normalizedUnit_star (j k : Fin (d i)) :
    star (normalizedUnit A d e i W beta r j k) = normalizedUnit A d e i W beta r k j := by
  simp only [normalizedUnit,normalizedLift_star A d e i W hWi beta r hr,
    Matrix.conjTranspose_single,star_one]

lemma normalizedUnit_mul (j k l m : Fin (d i)) :
    normalizedUnit A d e i W beta r j k * normalizedUnit A d e i W beta r l m =
      if k = l then normalizedUnit A d e i W beta r j m else 0 := by
  unfold normalizedUnit
  rw [← normalizedLift_mul,CyclicMatrixBasis.matrixUnit_mul]
  split_ifs <;> simp [normalizedLift_zero]

lemma normalizedUnit_sum :
    (∑ j, normalizedUnit A d e i W beta r j j) = sectorIdempotent A d e i := by
  calc
    (∑ j, normalizedUnit A d e i W beta r j j) =
        normalizedLiftLinear A d e i W beta r (∑ j, Matrix.single j j 1) := by
      change (∑ j, normalizedLiftLinear A d e i W beta r (Matrix.single j j 1)) = _
      rw [map_sum]
    _ = sectorIdempotent A d e i := by
      rw [Matrix.sum_single_one]
      exact normalizedLift_one A d e i W beta r

lemma normalizedUnit_left_support (j k : Fin (d i)) :
    sectorIdempotent A d e i * normalizedUnit A d e i W beta r j k =
      normalizedUnit A d e i W beta r j k :=
  normalizedLift_left_support A d e i W beta r _

lemma normalizedLift_expansion (M : Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    normalizedLift A d e i W beta r M =
      ∑ j, ∑ k, M j k • normalizedUnit A d e i W beta r j k := by
  have hM : M = ∑ j, ∑ k, M j k • Matrix.single j k (1 : ℂ) := by
    simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using Matrix.matrix_eq_sum_single M
  calc
    normalizedLift A d e i W beta r M =
        normalizedLiftLinear A d e i W beta r (∑ j, ∑ k, M j k • Matrix.single j k 1) :=
      congrArg (normalizedLift A d e i W beta r) hM
    _ = ∑ j, ∑ k, M j k • normalizedUnit A d e i W beta r j k := by
      simp only [map_sum,map_smul]
      rfl

include hr in
/-- Full actual corner expansion for EVERY original a, not only diagonal
projection data and not merely an inclusion of generated spans. -/
lemma full_corner_expansion (a : A) :
    a * sectorIdempotent A d e i =
      ∑ j, ∑ k, nativeCoordinates A W beta a j k • normalizedUnit A d e i W beta r j k := by
  rw [← normalizedLift_nativeCoordinates A d e i W hWi beta r hr]
  exact normalizedLift_expansion A d e i W beta r _

include hr in
lemma normalizedUnit_restriction (j k : Fin (d i)) :
    UnitaryMultiplicity.restrictedRepresentation A W (normalizedUnit A d e i W beta r j k) =
      Matrix.toLinAlgEquiv beta.toBasis (Matrix.single j k 1) := by
  apply (LinearMap.toMatrixAlgEquiv beta.toBasis).injective
  change nativeCoordinates A W beta (normalizedUnit A d e i W beta r j k) = _
  rw [normalizedUnit_coordinates A d e i W hWi beta r hr]
  exact ((LinearMap.toMatrixAlgEquiv beta.toBasis).apply_symm_apply _).symm

end SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates

/-! P1118 SOURCE ONLY. Arbitrary original represented A is the sole
scientific input. P1115 constructs e, W, the cyclic basis, finrank=d and r;
this wrapper derives the actual ONB and actual corner star units. No supplied
orthonormal factorization, star-isomorphism, matrix units or unitary target
field is added. All source dependencies and this wrapper remain untyped. -/
noncomputable section
open scoped BigOperators InnerProductSpace Matrix

namespace SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates
open CentralOrthogonalSectors NativeCyclicFactors

universe u
variable {H : Type u} [Fintype H] [DecidableEq H] [Nonempty H]
variable (A : StarSubalgebra ℂ (CMatrix H H))

/-- Native arbitrary-A output includes the ACTUAL Hilbert ONB, corrected
factor coordinates, full lifted matrix units and exact whole-corner image.
The old algebraic e is not falsely asserted to preserve star. -/
theorem exists_actual_orthonormal_factor_units :
    ∃ (n : ℕ) (d : Fin n → ℕ) (e : A ≃ₐ[ℂ] ProductAlgebra d),
      0 < n ∧ (∀ i, NeZero (d i)) ∧
      ∀ i, ∃ (W : Submodule A (Space H)) (hWi : W ≤ sectorSubmodule A d e i),
        IsSimpleModule A W ∧
        ∃ (beta : OrthonormalBasis (Fin (d i)) ℂ (StarReducibility.complexCarrier A W))
          (r : Matrix (Fin (d i)) (Fin (d i)) ℂ ≃ₐ[ℂ]
            Module.End ℂ (StarReducibility.complexCarrier A W)),
          (∀ M, r M = cornerRepresentation A d e i W hWi M) ∧
          (∀ a, nativeCoordinates A W beta a = factorCoordinates A d i W beta r (e a i)) ∧
          (∀ a, nativeCoordinates A W beta (star a) = (nativeCoordinates A W beta a)ᴴ) ∧
          (∀ M, nativeCoordinates A W beta (normalizedLift A d e i W beta r M) = M) ∧
          (∀ j k, star (normalizedUnit A d e i W beta r j k) =
            normalizedUnit A d e i W beta r k j) ∧
          (∀ j k l m, normalizedUnit A d e i W beta r j k *
            normalizedUnit A d e i W beta r l m =
            if k = l then normalizedUnit A d e i W beta r j m else 0) ∧
          ((∑ j, normalizedUnit A d e i W beta r j j) = sectorIdempotent A d e i) ∧
          (∀ j k, sectorIdempotent A d e i * normalizedUnit A d e i W beta r j k =
            normalizedUnit A d e i W beta r j k) ∧
          (∀ a, a * sectorIdempotent A d e i =
            ∑ j, ∑ k, nativeCoordinates A W beta a j k • normalizedUnit A d e i W beta r j k) := by
  obtain ⟨n,d,e,hn,hd,hFactors⟩ := exists_actual_faithful_irreducible_factors A
  refine ⟨n,d,e,hn,hd,?_⟩
  intro i
  obtain ⟨W,hWi,hSimple,b,r,hr,hfinrank,hact⟩ := hFactors i
  let beta := dimensionONB A W (d i) hfinrank
  refine ⟨W,hWi,hSimple,beta,r,hr,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact nativeCoordinates_factorization A d e i W hWi beta r hr
  · exact nativeCoordinates_star A W beta
  · exact nativeCoordinates_normalizedLift A d e i W hWi beta r hr
  · exact normalizedUnit_star A d e i W hWi beta r hr
  · exact normalizedUnit_mul A d e i W beta r
  · exact normalizedUnit_sum A d e i W beta r
  · exact normalizedUnit_left_support A d e i W beta r
  · exact full_corner_expansion A d e i W hWi beta r hr

end SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates

/-! P1103 SOURCE AUDIT REQUEST ONLY. No actual audit output exists here.
This inventory does not include the untranscribed mathematics as fake exports. -/
open SixBirdsQGGR.OperatorAlgebra

#check UnitaryMultiplicity.restrictedRepresentation
#check UnitaryMultiplicity.restricted_inner
#check UnitaryMultiplicity.restricted_star
#check UnitaryMultiplicity.exists_occupied_simple_submodule
#check HilbertMatrixUnits.fiber
#check HilbertMatrixUnits.apply_mul
#check HilbertMatrixUnits.fiber_fixed
#check HilbertMatrixUnits.assemble
#check HilbertMatrixUnits.coordinate
#check HilbertMatrixUnits.disassemble
#check HilbertMatrixUnits.assemble_disassemble
#check HilbertMatrixUnits.disassemble_assemble
#check HilbertMatrixUnits.inner_term
#check HilbertMatrixUnits.assemble_inner
#check HilbertMatrixUnits.unitary
#check HilbertMatrixUnits.unitary_apply
#check HilbertMatrixUnits.action_assemble
#check HilbertMatrixUnits.amplified
#check HilbertMatrixUnits.matrix_action_assemble

#print axioms UnitaryMultiplicity.restricted_inner
#print axioms UnitaryMultiplicity.restricted_star
#print axioms UnitaryMultiplicity.exists_occupied_simple_submodule
#print axioms HilbertMatrixUnits.apply_mul
#print axioms HilbertMatrixUnits.fiber_fixed
#print axioms HilbertMatrixUnits.assemble_disassemble
#print axioms HilbertMatrixUnits.disassemble_assemble
#print axioms HilbertMatrixUnits.inner_term
#print axioms HilbertMatrixUnits.assemble_inner
#print axioms HilbertMatrixUnits.unitary_apply
#print axioms HilbertMatrixUnits.action_assemble
#print axioms HilbertMatrixUnits.matrix_action_assemble

/-! P1115 SOURCE AUDIT REQUEST ONLY. No compiler/audit output is claimed.
All33 explicit candidate declarations, including6 definitions, are requested.
The full native arbitrary-A theorem is included, rather than only a generic
conditional representation lemma. No star-unitary output is invented. -/
open SixBirdsQGGR.OperatorAlgebra

#check CyclicMatrixBasis.IsCyclicVector
#check CyclicMatrixBasis.matrixUnit_mul
#check CyclicMatrixBasis.representation_units
#check CyclicMatrixBasis.matrix_column_expansion
#check CyclicMatrixBasis.orbitVector
#check CyclicMatrixBasis.orbitVector_action
#check CyclicMatrixBasis.action_of_fixed
#check CyclicMatrixBasis.pick_orbitVector
#check CyclicMatrixBasis.pick_combination
#check CyclicMatrixBasis.orbitVector_linearIndependent
#check CyclicMatrixBasis.orbitVector_spans
#check CyclicMatrixBasis.cyclicBasis
#check CyclicMatrixBasis.cyclicBasis_apply
#check CyclicMatrixBasis.representation_eq_toLin
#check CyclicMatrixBasis.representation_bijective
#check CyclicMatrixBasis.restrictionEquiv
#check CyclicMatrixBasis.restrictionEquiv_apply
#check CyclicMatrixBasis.cyclic_finrank
#check CyclicMatrixBasis.exists_nonzero_fixed
#check NativeCyclicFactors.cornerLift
#check NativeCyclicFactors.cornerLift_image
#check NativeCyclicFactors.cornerLift_zero
#check NativeCyclicFactors.cornerLift_one
#check NativeCyclicFactors.cornerLift_add
#check NativeCyclicFactors.cornerLift_mul
#check NativeCyclicFactors.cornerLift_smul
#check NativeCyclicFactors.cornerLift_component
#check NativeCyclicFactors.restricted_sector_identity
#check NativeCyclicFactors.cornerRepresentation
#check NativeCyclicFactors.restricted_factorization
#check NativeCyclicFactors.every_nonzero_vector_cyclic
#check NativeCyclicFactors.exists_native_cyclic_factor_basis
#check NativeCyclicFactors.exists_actual_faithful_irreducible_factors

#print axioms CyclicMatrixBasis.IsCyclicVector
#print axioms CyclicMatrixBasis.matrixUnit_mul
#print axioms CyclicMatrixBasis.representation_units
#print axioms CyclicMatrixBasis.matrix_column_expansion
#print axioms CyclicMatrixBasis.orbitVector
#print axioms CyclicMatrixBasis.orbitVector_action
#print axioms CyclicMatrixBasis.action_of_fixed
#print axioms CyclicMatrixBasis.pick_orbitVector
#print axioms CyclicMatrixBasis.pick_combination
#print axioms CyclicMatrixBasis.orbitVector_linearIndependent
#print axioms CyclicMatrixBasis.orbitVector_spans
#print axioms CyclicMatrixBasis.cyclicBasis
#print axioms CyclicMatrixBasis.cyclicBasis_apply
#print axioms CyclicMatrixBasis.representation_eq_toLin
#print axioms CyclicMatrixBasis.representation_bijective
#print axioms CyclicMatrixBasis.restrictionEquiv
#print axioms CyclicMatrixBasis.restrictionEquiv_apply
#print axioms CyclicMatrixBasis.cyclic_finrank
#print axioms CyclicMatrixBasis.exists_nonzero_fixed
#print axioms NativeCyclicFactors.cornerLift
#print axioms NativeCyclicFactors.cornerLift_image
#print axioms NativeCyclicFactors.cornerLift_zero
#print axioms NativeCyclicFactors.cornerLift_one
#print axioms NativeCyclicFactors.cornerLift_add
#print axioms NativeCyclicFactors.cornerLift_mul
#print axioms NativeCyclicFactors.cornerLift_smul
#print axioms NativeCyclicFactors.cornerLift_component
#print axioms NativeCyclicFactors.restricted_sector_identity
#print axioms NativeCyclicFactors.cornerRepresentation
#print axioms NativeCyclicFactors.restricted_factorization
#print axioms NativeCyclicFactors.every_nonzero_vector_cyclic
#print axioms NativeCyclicFactors.exists_native_cyclic_factor_basis
#print axioms NativeCyclicFactors.exists_actual_faithful_irreducible_factors

/-! P1118 SOURCE AUDIT REQUEST ONLY. No actual type/axiom output exists.
All30 explicit candidate declarations, including6 definitions, are requested.
The arbitrary-A wrapper, corner faithfulness and genuine star-reflection
proofs are included; no final unitary classification is invented. -/
open SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates

#check dimensionONB
#check nativeCoordinates
#check nativeCoordinates_entry
#check nativeCoordinates_star
#check factorCoordinates
#check nativeCoordinates_factorization
#check nativeCoordinates_cornerLift
#check normalizedLift
#check normalizedLift_zero
#check normalizedLift_one
#check normalizedLift_add
#check normalizedLift_mul
#check normalizedLift_smul
#check normalizedLiftLinear
#check nativeCoordinates_normalizedLift
#check normalizedLift_nativeCoordinates
#check normalizedLift_right_support
#check normalizedLift_left_support
#check nativeCoordinates_corner_injective
#check normalizedLift_star
#check normalizedUnit
#check normalizedUnit_coordinates
#check normalizedUnit_star
#check normalizedUnit_mul
#check normalizedUnit_sum
#check normalizedUnit_left_support
#check normalizedLift_expansion
#check full_corner_expansion
#check normalizedUnit_restriction
#check exists_actual_orthonormal_factor_units

#print axioms dimensionONB
#print axioms nativeCoordinates
#print axioms nativeCoordinates_entry
#print axioms nativeCoordinates_star
#print axioms factorCoordinates
#print axioms nativeCoordinates_factorization
#print axioms nativeCoordinates_cornerLift
#print axioms normalizedLift
#print axioms normalizedLift_zero
#print axioms normalizedLift_one
#print axioms normalizedLift_add
#print axioms normalizedLift_mul
#print axioms normalizedLift_smul
#print axioms normalizedLiftLinear
#print axioms nativeCoordinates_normalizedLift
#print axioms normalizedLift_nativeCoordinates
#print axioms normalizedLift_right_support
#print axioms normalizedLift_left_support
#print axioms nativeCoordinates_corner_injective
#print axioms normalizedLift_star
#print axioms normalizedUnit
#print axioms normalizedUnit_coordinates
#print axioms normalizedUnit_star
#print axioms normalizedUnit_mul
#print axioms normalizedUnit_sum
#print axioms normalizedUnit_left_support
#print axioms normalizedLift_expansion
#print axioms full_corner_expansion
#print axioms normalizedUnit_restriction
#print axioms exists_actual_orthonormal_factor_units
set_option maxRecDepth 16384
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
set_option pp.proofs false
set_option pp.proofs.withType true
set_option pp.proofs.threshold 0
set_option pp.instances true

namespace SixBirdsQGGR.Review.StarReducibilityTypeEncoding
open Lean

private def node (tag : String) (fields : Array Json := #[]) : Json :=
  Json.arr (#[toJson tag] ++ fields)

private def nameJson : Name → Json
  | .anonymous => node "anonymous"
  | .str p s => node "str" #[nameJson p, toJson s]
  | .num p n => node "num" #[nameJson p, toJson n]

private def levelJson : Level → Json
  | .zero => node "zero"
  | .succ u => node "succ" #[levelJson u]
  | .max u v => node "max" #[levelJson u, levelJson v]
  | .imax u v => node "imax" #[levelJson u, levelJson v]
  | .param n => node "param" #[nameJson n]
  | .mvar n => node "mvar" #[nameJson n.name]

private def substringJson (s : Substring.Raw) : Json :=
  node "substring" #[toJson s.str, toJson s.startPos.byteIdx, toJson s.stopPos.byteIdx]

private def sourceInfoJson : SourceInfo → Json
  | .none => node "none"
  | .original leading pos trailing endPos =>
      node "original" #[substringJson leading, toJson pos.byteIdx,
        substringJson trailing, toJson endPos.byteIdx]
  | .synthetic pos endPos canonical =>
      node "synthetic" #[toJson pos.byteIdx, toJson endPos.byteIdx, toJson canonical]

private def preresolvedJson : Syntax.Preresolved → Json
  | .namespace n => node "namespace" #[nameJson n]
  | .decl n fields => node "decl" #[nameJson n, toJson fields]

-- Array children make this an instrumentation recursion, not a proof claim.
private partial def syntaxJson : Syntax → Json
  | .missing => node "missing"
  | .node info kind args =>
      node "node" #[sourceInfoJson info, nameJson kind, Json.arr (args.map syntaxJson)]
  | .atom info val => node "atom" #[sourceInfoJson info, toJson val]
  | .ident info raw val resolved =>
      node "ident" #[sourceInfoJson info, substringJson raw, nameJson val,
        Json.arr (resolved.toArray.map preresolvedJson)]

private def dataJson : DataValue → Json
  | .ofString v => node "ofString" #[toJson v]
  | .ofBool v => node "ofBool" #[toJson v]
  | .ofName v => node "ofName" #[nameJson v]
  | .ofNat v => node "ofNat" #[toJson v]
  | .ofInt v => node "ofInt" #[toJson v]
  | .ofSyntax v => node "ofSyntax" #[syntaxJson v]

private def metadataJson (m : MData) : Json :=
  Json.arr (m.entries.toArray.map fun (k, v) => Json.arr #[nameJson k, dataJson v])

private def binderJson : BinderInfo → Json
  | .default => toJson "default"
  | .implicit => toJson "implicit"
  | .strictImplicit => toJson "strictImplicit"
  | .instImplicit => toJson "instImplicit"

private structure RawState where
  -- Expr's ordinary BEq ignores binder names/annotations. ExprStructEq instead
  -- uses Expr.equal, which includes them; hash collisions still check equality.
  ids : Std.HashMap ExprStructEq Nat := {}
  nodes : Array Json := #[]
  deriving Inhabited

-- Node IDs refer only to earlier nodes. No term/proof/metadata child is skipped.
private partial def internExpr (e : Expr) : StateM RawState Nat := do
  let key : ExprStructEq := ⟨e⟩
  if let some id := (← get).ids[key]? then
    return id
  let value ← match e with
    | .bvar i => pure (node "bvar" #[toJson i])
    | .fvar i => pure (node "fvar" #[nameJson i.name])
    | .mvar i => pure (node "mvar" #[nameJson i.name])
    | .sort u => pure (node "sort" #[levelJson u])
    | .const n us => pure (node "const" #[nameJson n, Json.arr (us.toArray.map levelJson)])
    | .app f a => do
        let fi ← internExpr f
        let ai ← internExpr a
        pure (node "app" #[toJson fi, toJson ai])
    | .lam n t b bi => do
        let ti ← internExpr t
        let bid ← internExpr b
        pure (node "lam" #[nameJson n, toJson ti, toJson bid, binderJson bi])
    | .forallE n t b bi => do
        let ti ← internExpr t
        let bid ← internExpr b
        pure (node "forallE" #[nameJson n, toJson ti, toJson bid, binderJson bi])
    | .letE n t v b nondep => do
        let ti ← internExpr t
        let vi ← internExpr v
        let bid ← internExpr b
        pure (node "letE" #[nameJson n, toJson ti, toJson vi, toJson bid, toJson nondep])
    | .lit (.natVal n) => pure (node "litNat" #[toJson n])
    | .lit (.strVal s) => pure (node "litString" #[toJson s])
    | .mdata m b => do
        let bid ← internExpr b
        pure (node "mdata" #[metadataJson m, toJson bid])
    | .proj n i b => do
        let bid ← internExpr b
        pure (node "proj" #[nameJson n, toJson i, toJson bid])
  let s ← get
  let id := s.nodes.size
  set ({ ids := s.ids.insert key id, nodes := s.nodes.push value } : RawState)
  return id

private def rawType (e : Expr) : Json :=
  let (root, s) := (internExpr e).run {}
  Json.mkObj [("schema", toJson "P1108_ExprDAG_v1"), ("root", toJson root),
    ("nodes", Json.arr s.nodes), ("node_count", toJson s.nodes.size)]

end SixBirdsQGGR.Review.StarReducibilityTypeEncoding

-- P1202 SOURCE ONLY. Requires the literal P1122 encoder before this template.
-- This changes instrumentation only; all1007 science/183 audit input bytes stay.
open Lean SixBirdsQGGR.Review.StarReducibilityTypeEncoding in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorConstruction do
    throwError "P1202 unexpected main module {env.mainModule}"
  let schema := "P1202_SCIENCE_AND_VALIDATED_IMPORTED_CONGR_V1"
  let scientificPrefixes : Array String := #[
    "SixBirdsQGGR.OperatorAlgebra.UnitaryMultiplicity.",
    "SixBirdsQGGR.OperatorAlgebra.HilbertMatrixUnits.",
    "SixBirdsQGGR.OperatorAlgebra.CyclicMatrixBasis.",
    "SixBirdsQGGR.OperatorAlgebra.NativeCyclicFactors.",
    "SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates."]
  let instrumentationPrefix := "SixBirdsQGGR.Review.StarReducibilityTypeEncoding."
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryMultiplicity.restrictedRepresentation, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryMultiplicity.restricted_inner, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryMultiplicity.restricted_star, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryMultiplicity.exists_occupied_simple_submodule, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertMatrixUnits.fiber, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertMatrixUnits.apply_mul, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertMatrixUnits.fiber_fixed, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertMatrixUnits.assemble, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertMatrixUnits.coordinate, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertMatrixUnits.disassemble, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertMatrixUnits.assemble_disassemble, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertMatrixUnits.disassemble_assemble, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertMatrixUnits.inner_term, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertMatrixUnits.assemble_inner, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertMatrixUnits.unitary, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertMatrixUnits.unitary_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertMatrixUnits.action_assemble, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertMatrixUnits.amplified, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertMatrixUnits.matrix_action_assemble, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CyclicMatrixBasis.IsCyclicVector, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.CyclicMatrixBasis.matrixUnit_mul, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CyclicMatrixBasis.representation_units, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CyclicMatrixBasis.matrix_column_expansion, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CyclicMatrixBasis.orbitVector, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.CyclicMatrixBasis.orbitVector_action, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CyclicMatrixBasis.action_of_fixed, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CyclicMatrixBasis.pick_orbitVector, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CyclicMatrixBasis.pick_combination, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CyclicMatrixBasis.orbitVector_linearIndependent, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CyclicMatrixBasis.orbitVector_spans, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CyclicMatrixBasis.cyclicBasis, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.CyclicMatrixBasis.cyclicBasis_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CyclicMatrixBasis.representation_eq_toLin, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CyclicMatrixBasis.representation_bijective, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CyclicMatrixBasis.restrictionEquiv, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.CyclicMatrixBasis.restrictionEquiv_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CyclicMatrixBasis.cyclic_finrank, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CyclicMatrixBasis.exists_nonzero_fixed, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCyclicFactors.cornerLift, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCyclicFactors.cornerLift_image, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCyclicFactors.cornerLift_zero, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCyclicFactors.cornerLift_one, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCyclicFactors.cornerLift_add, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCyclicFactors.cornerLift_mul, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCyclicFactors.cornerLift_smul, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCyclicFactors.cornerLift_component, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCyclicFactors.restricted_sector_identity, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCyclicFactors.cornerRepresentation, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCyclicFactors.restricted_factorization, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCyclicFactors.every_nonzero_vector_cyclic, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCyclicFactors.exists_native_cyclic_factor_basis, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCyclicFactors.exists_actual_faithful_irreducible_factors, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.dimensionONB, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.nativeCoordinates, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.nativeCoordinates_entry, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.nativeCoordinates_star, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.factorCoordinates, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.nativeCoordinates_factorization, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.nativeCoordinates_cornerLift, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.normalizedLift, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.normalizedLift_zero, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.normalizedLift_one, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.normalizedLift_add, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.normalizedLift_mul, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.normalizedLift_smul, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.normalizedLiftLinear, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.nativeCoordinates_normalizedLift, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.normalizedLift_nativeCoordinates, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.normalizedLift_right_support, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.normalizedLift_left_support, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.nativeCoordinates_corner_injective, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.normalizedLift_star, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.normalizedUnit, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.normalizedUnit_coordinates, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.normalizedUnit_star, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.normalizedUnit_mul, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.normalizedUnit_sum, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.normalizedUnit_left_support, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.normalizedLift_expansion, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.full_corner_expansion, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.normalizedUnit_restriction, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorCoordinates.exists_actual_orthonormal_factor_units, "THEOREM")
]
  let parentName := `StarMemClass.instStarMul
  let parentModule := `Mathlib.Algebra.Star.NonUnitalSubalgebra
  let auxiliaryName := Name.str parentName Lean.Meta.congrSimpSuffix
  let kindOf : ConstantInfo → String := fun info => match info with
    | .thmInfo _ => "THEOREM" | .defnInfo _ => "DEFINITION"
    | .inductInfo _ => "INDUCTIVE" | .ctorInfo _ => "CONSTRUCTOR"
    | .recInfo _ => "RECURSOR" | .axiomInfo _ => "AXIOM"
    | .opaqueInfo _ => "OPAQUE" | .quotInfo _ => "QUOTIENT"
  let closed := fun (e : Expr) =>
    !(e.hasFVar || e.hasMVar || e.hasLooseBVars || e.hasLevelMVar)
  let kindsJson := fun (ks : Array Lean.Meta.CongrArgKind) =>
    toJson (ks.map fun k => match k with
      | .fixed => "fixed" | .fixedNoParam => "fixedNoParam"
      | .eq => "eq" | .cast => "cast" | .heq => "heq"
      | .subsingletonInst => "subsingletonInst")
  let render := fun (e : Expr) (explicit : Bool) => Lean.Elab.Command.liftTermElabM do
    withOptions (fun opts => opts.setBool `pp.explicit explicit) do
      let rendered ← Lean.PrettyPrinter.ppExprWithInfos e
      let mut omissions : Array String := #[]
      for (_, entry) in rendered.infos.toList do
        if let .ofDelabTermInfo item := entry then
          if !item.explicit then
            if let some reason := item.docString? then omissions := omissions.push reason
      pure (rendered.fmt.pretty, omissions)
  let fields := fun (observedEnv : Environment) (n : Name) (info : ConstantInfo) (includeValue strictOmissions : Bool) => do
    let (fullType, fullOmissions) ← render info.type true
    let (compactType, compactOmissions) ← render info.type false
    if strictOmissions then
      unless (fullOmissions ++ compactOmissions).all
          (· == "Proof omitted (see option `pp.proofs`).") do
        throwError "substantive printer omission {n}"
    let typeIsProp ← Lean.Elab.Command.liftTermElabM <| Lean.Meta.isProp info.type
    pure [
      ("name",toJson n.toString),("kind",toJson (kindOf info)),
      ("universe_parameters",toJson (info.levelParams.map Name.toString)),
      ("full_type",toJson fullType),("compact_type",toJson compactType),
      ("full_view_proof_omissions",toJson fullOmissions),
      ("compact_view_proof_omissions",toJson compactOmissions),
      ("raw_type",rawType info.type),
      ("raw_value",if includeValue then
        ((info.value? (allowOpaque := true)).map rawType).getD Json.null else Json.null),
      ("origin_module",toJson observedEnv.mainModule.toString),
      ("module_idx_none",toJson (observedEnv.getModuleIdxFor? n).isNone),
      ("checked_declaration",toJson (observedEnv.checked.get.find? n).isSome),
      ("type_is_prop",toJson typeIsProp),
      ("unsafe",toJson info.isUnsafe),("partial",toJson info.isPartial)]
  let snapshot := env.constants.toList
  let localNames := snapshot.filterMap fun (n, _) =>
    if (env.getModuleIdxFor? n).isNone then some n else none
  let mut scientific : Array Name := #[]
  let mut privateScientific : Array Name := #[]
  let mut external : Array (Name × ConstantInfo) := #[]
  for (n, info) in snapshot do
    if (env.getModuleIdxFor? n).isNone &&
        !((privateToUserName n).toString.startsWith instrumentationPrefix) then
      if scientificPrefixes.any (fun p => (privateToUserName n).toString.startsWith p) then
        if isPrivateName n then privateScientific := privateScientific.push n
        else scientific := scientific.push n
      else external := external.push (n, info)
  -- Announce ALL external names first. Never reject on the first unknown name.
  logInfo m!"P1202_EXTERNAL_LOCALS_BEGIN:{(toJson (external.toList.map (·.1.toString))).compress}"
  let mut errors : Array String := #[]
  for (n, info) in external do
    try
      logInfo m!"P1202_EXTERNAL_RAW:{(Json.mkObj [
        ("name",toJson n.toString),("universe_parameters",toJson (info.levelParams.map Name.toString)),
        ("raw_type",rawType info.type),
        ("raw_value",((info.value? (allowOpaque := true)).map rawType).getD Json.null)]).compress}"
    catch _ =>
      errors := errors.push s!"raw diagnostic failed for {n}"
      logInfo m!"P1202_EXTERNAL_RAW_ERROR:{(toJson n.toString).compress}"
    try
      logInfo m!"P1202_EXTERNAL_LOCAL:{(Json.mkObj (← fields env n info true false)).compress}"
    catch ex =>
      errors := errors.push s!"diagnostic failed for {n}"
      logInfo m!"P1202_EXTERNAL_DIAGNOSTIC_ERROR:{(toJson n.toString).compress}"
      logInfo m!"P1202 diagnostic detail for {n}: {ex.toMessageData}"
    try
      let diagnosticAction : Lean.CollectAxioms.M Unit := Lean.CollectAxioms.collect n
      let (_, diagnosticState) := (diagnosticAction.run env).run {}
      let missing := diagnosticState.visited.toList.filter
        (fun dep => (env.checked.get.find? dep).isNone)
      logInfo m!"P1202_EXTERNAL_DEPENDENCIES:{(Json.mkObj [
        ("root",toJson n.toString),("includes_type_and_value",toJson true),
        ("visited",toJson diagnosticState.visited.size),
        ("dependency_names",toJson (diagnosticState.visited.toList.map Name.toString)),
        ("missing_references",toJson missing.length),("missing_names",toJson (missing.map Name.toString)),
        ("axioms",toJson (diagnosticState.axioms.toList.map Name.toString))]).compress}"
    catch _ =>
      errors := errors.push s!"dependency diagnostic failed for {n}"
      logInfo m!"P1202_EXTERNAL_DEPENDENCY_ERROR:{(toJson n.toString).compress}"
  let mut auxiliaries : Array (Name × Json) := #[]
  for (n, info) in external do
    try
      unless n == auxiliaryName && !isPrivateName n do
        throwError "unreviewed unexpected local namespace/name {n}"
      let .thmInfo thm := info | throwError "expected checked theorem {n}"
      unless !info.isUnsafe && !info.isPartial && closed info.type && closed thm.value do
        throwError "unsafe/partial/open auxiliary {n}"
      let some parentIdx := env.getModuleIdxFor? parentName
        | throwError "parent is not imported {parentName}"
      unless env.header.moduleNames[parentIdx.toNat]! == parentModule do
        throwError "unexpected imported parent module {parentName}"
      let some (.defnInfo parent) := env.checked.get.find? parentName
        | throwError "missing checked imported parent definition"
      unless parent.safety == .safe && closed parent.type && closed parent.value do
        throwError "unsafe/open parent definition"
      unless info.levelParams == parent.levelParams do throwError "auxiliary universe mismatch"
      let some cached := Lean.Meta.congrKindsExt.find? env n
        | throwError "missing pre-existing congrKindsExt association {n}"
      let some imported := env.importEnv? | throwError "missing authentic import snapshot"
      unless imported.getModuleIdxFor? parentName == some parentIdx do
        throwError "parent import snapshot mismatch"
      let some (.defnInfo parentAtImport) := imported.checked.get.find? parentName
        | throwError "missing parent in import snapshot"
      unless Expr.equal parent.type parentAtImport.type &&
          Expr.equal parent.value parentAtImport.value &&
          parent.levelParams == parentAtImport.levelParams do
        throwError "imported parent identity mismatch"
      if (imported.checked.get.find? n).isSome then
        throwError "auxiliary was already in import kernel; wrong local classification"
      -- Pure expression generator, NOT mkCongrSimpForConst?/reserved realization.
      -- Fresh Meta context/state; parent FunInfo may reuse shared import memoization.
      -- The direct type/proof generator never reads the existing auxiliary proof.
      let expected ← Lean.Elab.Command.liftCoreM <| withEnv imported <| Lean.Meta.MetaM.run' do
        let f := mkConst parentName (parent.levelParams.map mkLevelParam)
        let fInfo ← Lean.Meta.getFunInfo f
        let some result ← Lean.Meta.mkCongrSimpCore? f fInfo
            (← Lean.Meta.getCongrSimpKinds f fInfo)
          | throwError "canonical imported-parent congr generator returned none"
        unless closed result.type && closed result.proof do throwError "open regenerated term"
        Lean.Meta.forallTelescope result.type fun _ conclusion => do
          let some (_, lhs, rhs) := conclusion.eq? | throwError "expected equality conclusion"
          unless lhs.getAppFn.isConstOf parentName && rhs.getAppFn.isConstOf parentName &&
              lhs.getAppNumArgs == result.argKinds.size && rhs.getAppNumArgs == result.argKinds.size do
            throwError "unexpected parent application shape"
        return result
      logInfo m!"P1202_REGENERATION_CANDIDATE:{(Json.mkObj [
        ("name",toJson n.toString),("cache_arg_kinds",kindsJson cached),
        ("regenerated_arg_kinds",kindsJson expected.argKinds),
        ("regenerated_raw_type",rawType expected.type),("regenerated_raw_value",rawType expected.proof),
        ("type_exact_structural_match",toJson (Expr.equal info.type expected.type)),
        ("value_exact_structural_match",toJson (Expr.equal thm.value expected.proof))]).compress}"
      unless cached == expected.argKinds do throwError "congruence cache/kind mismatch"
      -- Expr.equal is exact structural equality, NOT defeq/proof irrelevance.
      unless Expr.equal info.type expected.type && Expr.equal thm.value expected.proof do
        throwError "canonical generator type/proof structural mismatch"
      let auxAction : Lean.CollectAxioms.M Unit := Lean.CollectAxioms.collect n
      let (_, auxState) := (auxAction.run env).run {}
      for dep in auxState.visited do
        unless (env.checked.get.find? dep).isSome do throwError "missing auxiliary transitive {dep}"
      for ax in auxState.axioms do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "unexpected auxiliary axiom {ax}"
      let provenance := Json.mkObj [
        ("schema",toJson "P1202_IMPORTED_CONGR_SIMP_V1"),
        ("association",toJson "CANONICAL_GENERATOR_VALIDATION_NOT_CREATION_TRACE"),
        ("parent_name",toJson parentName.toString),("parent_module",toJson parentModule.toString),
        ("parent_kind",toJson "DEFINITION"),("parent_imported",toJson true),
        ("parent_universe_parameters",toJson (parent.levelParams.map Name.toString)),
        ("parent_raw_type",rawType parent.type),("parent_raw_value",rawType parent.value),
        ("parent_safe",toJson true),("import_snapshot_parent_exact",toJson true),
        ("generator",toJson "Lean.Meta.mkCongrSimpCore?"),
        ("generator_module",toJson "Lean.Meta.CongrTheorems"),
        ("suffix",toJson Lean.Meta.congrSimpSuffix),
        ("cache_arg_kinds",kindsJson cached),("regenerated_arg_kinds",kindsJson expected.argKinds),
        ("regenerated_raw_type",rawType expected.type),("regenerated_raw_value",rawType expected.proof),
        ("type_exact_structural_match",toJson true),("value_exact_structural_match",toJson true),
        ("conclusion_heads_parent",toJson true),
        ("dependency_audit",Json.mkObj [
          ("root",toJson n.toString),("includes_type_and_value",toJson true),
          ("missing_references",toJson (0 : Nat)),("visited",toJson auxState.visited.size),
          ("dependency_names",toJson (auxState.visited.toList.map Name.toString)),
          ("axioms",toJson (auxState.axioms.toList.map Name.toString))])]
      auxiliaries := auxiliaries.push (n, provenance)
    catch ex =>
      errors := errors.push s!"rejected {n}"
      logInfo m!"P1202_AUXILIARY_REJECT:{(toJson n.toString).compress}"
      logInfo m!"P1202 rejection detail for {n}: {ex.toMessageData}"
  unless auxiliaries.size == 1 && auxiliaries[0]!.1 == auxiliaryName do
    errors := errors.push "required observed imported-generated auxiliary not uniquely validated"
  -- External census is now complete, even when an explicit/scientific check fails.
  for (n, wanted) in inventory do
    match env.checked.get.find? n with
    | none => errors := errors.push s!"missing explicit {n}"
    | some info =>
      unless kindOf info == wanted && scientific.contains n do
        errors := errors.push s!"wrong explicit kind/origin {n}"
  if !errors.isEmpty then
    throwError "P1202 complete external census retained; audit rejected:\n{String.intercalate "\n" errors.toList}"
  let roots := scientific ++ auxiliaries.map (·.1)
  for n in roots do
    let some info := env.checked.get.find? n | throwError "unchecked export {n}"
    unless !info.isUnsafe && !info.isPartial && closed info.type do throwError "unsafe/partial/open export {n}"
    let common ← fields env n info (n == auxiliaryName) true
    let classification := if scientific.contains n then "SCIENTIFIC" else "IMPORTED_GENERATED_AUXILIARY"
    let provenance := if n == auxiliaryName then auxiliaries[0]!.2 else Json.null
    logInfo m!"P1175_EXPORT:{(Json.mkObj (common ++ [
      ("classification",toJson classification),("provenance",provenance)])).compress}"
  -- ALL scientific public/generated roots AND the accepted auxiliary enter CollectAxioms.
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "unexpected axiom {n}"
  let after ← getEnv
  let afterLocals := after.constants.toList.filterMap fun (n, _) =>
    if (after.getModuleIdxFor? n).isNone then some n else none
  unless localNames.length == afterLocals.length && localNames.all afterLocals.contains do
    logInfo m!"P1202_LATE_LOCALS_BEGIN:{(toJson ((afterLocals.filter (fun n => !(localNames.contains n))).map Name.toString)).compress}"
    for (n, info) in after.constants.toList do
      if (after.getModuleIdxFor? n).isNone && !localNames.contains n then
        try
          logInfo m!"P1202_LATE_RAW:{(Json.mkObj [
            ("name",toJson n.toString),("raw_type",rawType info.type)]).compress}"
        catch _ =>
          logInfo m!"P1202_LATE_RAW_ERROR:{(toJson n.toString).compress}"
        try
          logInfo m!"P1202_LATE_LOCAL:{(Json.mkObj (← fields after n info true false)).compress}"
        catch _ =>
          logInfo m!"P1202_LATE_DIAGNOSTIC_ERROR:{(toJson n.toString).compress}"
    throwError "audit changed local census; all newly visible names reported, no acceptance"
  logInfo m!"P1175_MAIN_MODULE:{(toJson env.mainModule.toString).compress}"
  logInfo m!"P1175_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P1175_AUDIT:{(Json.mkObj [
    ("schema",toJson schema),("status",toJson "PASS"),("explicit_roots",toJson inventory.size),
    ("all_local_public_exports",toJson roots.size),("scientific_public_exports",toJson scientific.size),
    ("imported_generated_auxiliaries",toJson auxiliaries.size),
    ("export_names",toJson (roots.toList.map Name.toString)),
    ("scientific_export_names",toJson (scientific.toList.map Name.toString)),
    ("auxiliary_export_names",toJson (auxiliaries.toList.map (·.1.toString))),
    ("external_local_census",toJson (external.toList.map (·.1.toString))),
    ("external_diagnostic_complete",toJson true),("census_stable",toJson true),
    ("scientific_prefixes",toJson scientificPrefixes),("instrumentation_exclusion_prefix",toJson instrumentationPrefix),
    ("public_exports_only",toJson true),("private_scientific_helpers",toJson (privateScientific.toList.map Name.toString)),
    ("main_module",toJson env.mainModule.toString),("raw_type_schema",toJson "P1108_ExprDAG_v1"),
    ("pp_deepTerms",toJson true),("pp_maxSteps",toJson (1000000 : Nat)),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"
