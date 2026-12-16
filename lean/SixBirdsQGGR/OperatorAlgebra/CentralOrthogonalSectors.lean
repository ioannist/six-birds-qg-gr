import Lean.Util.CollectAxioms
import SixBirdsQGGR.Foundation.Quantum
import SixBirdsQGGR.OperatorAlgebra.StarReducibility
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors

/-! P1087 SOURCE ONLY. Pull back actual algebraic product-sector units.
The intermediate e is an ALGEBRA equivalence; no star-preservation premise.
This algebraic pullback module needs no untyped producer import. -/
noncomputable section
open scoped BigOperators

namespace SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors

universe u
variable {H : Type u} [Fintype H] [DecidableEq H]
variable (A : StarSubalgebra ℂ (CMatrix H H))
variable {n : ℕ} (d : Fin n → ℕ)

abbrev ProductAlgebra := Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ

def productSectorUnit (i : Fin n) : ProductAlgebra d := Pi.single i 1

theorem productSectorUnit_mul_self (i : Fin n) :
    productSectorUnit d i * productSectorUnit d i = productSectorUnit d i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [productSectorUnit]
  · simp [productSectorUnit,h,Ne.symm h]

theorem productSectorUnit_mul_zero (i j : Fin n) (hij : i ≠ j) :
    productSectorUnit d i * productSectorUnit d j = 0 := by
  funext k
  by_cases h : k = i
  · subst k
    simp [productSectorUnit,hij,Ne.symm hij]
  · simp [productSectorUnit,h,Ne.symm h]

theorem productSectorUnit_central (i : Fin n) (M : ProductAlgebra d) :
    productSectorUnit d i * M = M * productSectorUnit d i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [productSectorUnit]
  · simp [productSectorUnit,h,Ne.symm h]

theorem productSectorUnit_sum : (∑ i, productSectorUnit d i) = 1 := by
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp [productSectorUnit]
  · intro k hk hkj
    simp [productSectorUnit,hkj,Ne.symm hkj]
  · simp

variable (e : A ≃ₐ[ℂ] ProductAlgebra d)

def sectorIdempotent (i : Fin n) : A := e.symm (productSectorUnit d i)

theorem sectorIdempotent_image (i : Fin n) :
    e (sectorIdempotent A d e i) = productSectorUnit d i := e.apply_symm_apply _

theorem sectorIdempotent_mul_self (i : Fin n) :
    sectorIdempotent A d e i * sectorIdempotent A d e i = sectorIdempotent A d e i := by
  apply e.injective
  simp only [map_mul,sectorIdempotent_image]
  exact productSectorUnit_mul_self d i

theorem sectorIdempotent_mul_zero (i j : Fin n) (hij : i ≠ j) :
    sectorIdempotent A d e i * sectorIdempotent A d e j = 0 := by
  apply e.injective
  simp only [map_mul,map_zero,sectorIdempotent_image]
  exact productSectorUnit_mul_zero d i j hij

theorem sectorIdempotent_central (i : Fin n) (a : A) :
    sectorIdempotent A d e i * a = a * sectorIdempotent A d e i := by
  apply e.injective
  simp only [map_mul,sectorIdempotent_image]
  exact productSectorUnit_central d i (e a)

theorem sectorIdempotent_sum : (∑ i, sectorIdempotent A d e i) = 1 := by
  apply e.injective
  rw [map_sum,map_one]
  simp only [sectorIdempotent_image]
  exact productSectorUnit_sum d

theorem sectorIdempotent_ne_zero (hd : ∀ i, NeZero (d i)) (i : Fin n) :
    sectorIdempotent A d e i ≠ 0 := by
  letI : NeZero (d i) := hd i
  intro h
  have hp : productSectorUnit d i = 0 := by
    simpa only [sectorIdempotent_image,map_zero] using congrArg e h
  have hi := congrFun hp i
  have hm : (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) = 0 := by
    simpa [productSectorUnit] using hi
  exact one_ne_zero hm

end SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors

/-! P1087 SOURCE ONLY. Centrality and star closure prove actual Hilbert
orthogonal projections and a full invariant orthogonal sector decomposition.
No assertion that the supplied ALGEBRA equivalence e preserves star is used. -/
/-! P1069 has a known failed first whole check (P1079), with no object and
no accepted partial exports. Its repair/typing is a separate Root-owned gate. -/
noncomputable section
open scoped BigOperators InnerProductSpace ComplexOrder Matrix

namespace SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors

universe u
variable {H : Type u} [Fintype H] [DecidableEq H]
variable (A : StarSubalgebra ℂ (CMatrix H H))

abbrev Space (H : Type u) := EuclideanSpace ℂ H

/-- The genuine continuous operator for the same native Euclidean action.
All algebra laws follow from P1069's constructed native module. -/
def continuousRepresentation : A →ₐ[ℂ] (Space H →L[ℂ] Space H) :=
  (Module.End.toContinuousLinearMap (𝕜 := ℂ) (Space H)).toAlgHom.comp
    (StarReducibility.representation A)

theorem continuousRepresentation_apply (a : A) (x : Space H) :
    continuousRepresentation A a x = a • x := rfl

/-- Actual native adjoint, proved from the Hilbert inner identity. This uses
star closure of A, never a star-preservation field for e. -/
theorem continuousRepresentation_star (a : A) :
    continuousRepresentation A (star a) = star (continuousRepresentation A a) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  change inner ℂ ((star a) • x) y =
    inner ℂ ((continuousRepresentation A a).adjoint x) y
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (StarReducibility.inner_native_smul A a x y).symm

theorem continuousRepresentation_injective : Function.Injective (continuousRepresentation A) := by
  intro a b h
  apply StarReducibility.eq_of_native_basis_action_eq A a b
  intro j
  exact congrArg (fun T : Space H →L[ℂ] Space H => T (StarReducibility.basisVector j)) h

variable {n : ℕ} (d : Fin n → ℕ) (e : A ≃ₐ[ℂ] ProductAlgebra d)

def sectorOperator (i : Fin n) : Space H →L[ℂ] Space H :=
  continuousRepresentation A (sectorIdempotent A d e i)

theorem sectorOperator_apply (i : Fin n) (x : Space H) :
    sectorOperator A d e i x = sectorIdempotent A d e i • x := rfl

theorem sectorOperator_idempotent (i : Fin n) :
    IsIdempotentElem (sectorOperator A d e i) := by
  change continuousRepresentation A (sectorIdempotent A d e i) *
      continuousRepresentation A (sectorIdempotent A d e i) =
    continuousRepresentation A (sectorIdempotent A d e i)
  rw [← map_mul,sectorIdempotent_mul_self]

theorem sectorOperator_normal (i : Fin n) : IsStarNormal (sectorOperator A d e i) := by
  constructor
  change star (continuousRepresentation A (sectorIdempotent A d e i)) *
      continuousRepresentation A (sectorIdempotent A d e i) =
    continuousRepresentation A (sectorIdempotent A d e i) *
      star (continuousRepresentation A (sectorIdempotent A d e i))
  simp only [← continuousRepresentation_star,← map_mul]
  exact congrArg (continuousRepresentation A)
    (sectorIdempotent_central A d e i (star (sectorIdempotent A d e i))).symm

/-- The operator-specific Hilbert theorem is applied on the actual continuous
endomorphism space. No C-star norm on the raw matrix subtype is presumed. -/
theorem sectorOperator_selfAdjoint (i : Fin n) :
    IsSelfAdjoint (sectorOperator A d e i) :=
  (ContinuousLinearMap.IsIdempotentElem.isSelfAdjoint_iff_isStarNormal
    (sectorOperator_idempotent A d e i)).mpr (sectorOperator_normal A d e i)

theorem sectorIdempotent_selfAdjoint (i : Fin n) :
    IsSelfAdjoint (sectorIdempotent A d e i) := by
  change star (sectorIdempotent A d e i) = sectorIdempotent A d e i
  apply continuousRepresentation_injective A
  rw [continuousRepresentation_star]
  exact sectorOperator_selfAdjoint A d e i

theorem sectorMatrix_hermitian (i : Fin n) :
    ((sectorIdempotent A d e i : A) : CMatrix H H).IsHermitian := by
  change ((sectorIdempotent A d e i : A) : CMatrix H H)ᴴ =
    ((sectorIdempotent A d e i : A) : CMatrix H H)
  exact congrArg (fun a : A => (a : CMatrix H H)) (sectorIdempotent_selfAdjoint A d e i)

theorem sectorMatrix_positive (i : Fin n) :
    ((sectorIdempotent A d e i : A) : CMatrix H H).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self
    ((sectorIdempotent A d e i : A) : CMatrix H H)
  have hstar : ((sectorIdempotent A d e i : A) : CMatrix H H)ᴴ =
      ((sectorIdempotent A d e i : A) : CMatrix H H) := sectorMatrix_hermitian A d e i
  have hsquare : ((sectorIdempotent A d e i : A) : CMatrix H H) *
      ((sectorIdempotent A d e i : A) : CMatrix H H) =
        ((sectorIdempotent A d e i : A) : CMatrix H H) :=
    congrArg (fun a : A => (a : CMatrix H H)) (sectorIdempotent_mul_self A d e i)
  rwa [hstar,hsquare] at h

theorem sectorOperator_mul_zero (i j : Fin n) (hij : i ≠ j) :
    sectorOperator A d e i * sectorOperator A d e j = 0 := by
  change continuousRepresentation A (sectorIdempotent A d e i) *
    continuousRepresentation A (sectorIdempotent A d e j) = 0
  rw [← map_mul,sectorIdempotent_mul_zero A d e i j hij,map_zero]

theorem sectorOperator_sum : (∑ i, sectorOperator A d e i) = 1 := by
  change (∑ i, continuousRepresentation A (sectorIdempotent A d e i)) = 1
  rw [← map_sum,sectorIdempotent_sum,map_one]

/-- Centrality proves A-linearity of multiplication by p_i. -/
def sectorAction (i : Fin n) : Space H →ₗ[A] Space H where
  toFun x := sectorIdempotent A d e i • x
  map_add' := smul_add (sectorIdempotent A d e i)
  map_smul' a x := by
    simpa only [mul_smul] using
      congrArg (fun b : A => b • x) (sectorIdempotent_central A d e i a)

def sectorSubmodule (i : Fin n) : Submodule A (Space H) :=
  LinearMap.range (sectorAction A d e i)

/-- Same underlying invariant range, with its inherited actual L2 geometry. -/
def sectorSpace (i : Fin n) : Submodule ℂ (Space H) :=
  (sectorSubmodule A d e i).restrictScalars ℂ

theorem mem_sectorSpace (i : Fin n) (x : Space H) :
    x ∈ sectorSpace A d e i ↔ ∃ y : Space H, sectorIdempotent A d e i • y = x := Iff.rfl

theorem sectorSpace_eq_range (i : Fin n) :
    sectorSpace A d e i = (sectorOperator A d e i).range := by
  ext x
  rfl

theorem sectorSpace_invariant (i : Fin n) (a : A) (x : Space H)
    (hx : x ∈ sectorSpace A d e i) : a • x ∈ sectorSpace A d e i :=
  (sectorSubmodule A d e i).smul_mem a hx

theorem sector_action_mem (i : Fin n) (x : Space H) :
    sectorIdempotent A d e i • x ∈ sectorSpace A d e i := ⟨x,rfl⟩

theorem sector_action_fixed (i : Fin n) (x : Space H) (hx : x ∈ sectorSpace A d e i) :
    sectorIdempotent A d e i • x = x := by
  obtain ⟨y,rfl⟩ := (mem_sectorSpace A d e i x).mp hx
  rw [← mul_smul,sectorIdempotent_mul_self]

theorem sector_inner_zero (i j : Fin n) (hij : i ≠ j) (u v : Space H)
    (hu : u ∈ sectorSpace A d e i) (hv : v ∈ sectorSpace A d e j) :
    inner ℂ u v = 0 := by
  have hui := sector_action_fixed A d e i u hu
  have hvj := sector_action_fixed A d e j v hv
  have hiv : sectorIdempotent A d e i • v = 0 := by
    rw [← hvj,← mul_smul,sectorIdempotent_mul_zero A d e i j hij,zero_smul]
  have hstar : star (sectorIdempotent A d e i) = sectorIdempotent A d e i :=
    sectorIdempotent_selfAdjoint A d e i
  calc
    inner ℂ u v = inner ℂ (sectorIdempotent A d e i • u) v := by rw [hui]
    _ = inner ℂ u (sectorIdempotent A d e i • v) := by
      simpa only [hstar] using
        (StarReducibility.inner_native_smul A (sectorIdempotent A d e i) u v).symm
    _ = 0 := by rw [hiv,inner_zero_right]

set_option maxHeartbeats 800000 in
theorem sectorOrthogonalFamily :
    letI : ∀ i : Fin n, SeminormedAddCommGroup ↥(sectorSpace A d e i) :=
      fun i => inferInstance
    letI : ∀ i : Fin n, InnerProductSpace ℂ ↥(sectorSpace A d e i) :=
      fun i => Submodule.innerProductSpace (sectorSpace A d e i)
    OrthogonalFamily ℂ (fun i : Fin n => ↥(sectorSpace A d e i))
      (fun i => (sectorSpace A d e i).subtypeₗᵢ) := by
  intro i j hij u v
  exact sector_inner_zero A d e i j hij u v u.property v.property

theorem sector_reconstruction (x : Space H) :
    (∑ i, sectorIdempotent A d e i • x) = x := by
  rw [← Finset.sum_smul,sectorIdempotent_sum,one_smul]

theorem sector_iSup_eq_top : (⨆ i, sectorSpace A d e i) = ⊤ := by
  apply top_unique
  intro x hx
  rw [← sector_reconstruction A d e x]
  exact Submodule.sum_mem_iSup (fun i => sector_action_mem A d e i x)

theorem sector_internal : DirectSum.IsInternal (sectorSpace A d e) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (sectorOrthogonalFamily A d e).independent (sector_iSup_eq_top A d e)

/-- Identify each constructed native operator with the ACTUAL Hilbert
orthogonal projection onto its constructed range. -/
theorem sectorOperator_eq_starProjection (i : Fin n) :
    sectorOperator A d e i = (sectorSpace A d e i).starProjection := by
  apply ContinuousLinearMap.ext
  intro x
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact sector_action_mem A d e i x
  · apply ((sectorSpace A d e i).mem_orthogonal _).2
    intro u hu
    change inner ℂ u (x - sectorIdempotent A d e i • x) = 0
    have hstar : star (sectorIdempotent A d e i) = sectorIdempotent A d e i :=
      sectorIdempotent_selfAdjoint A d e i
    rw [inner_sub_right,StarReducibility.inner_native_smul,hstar,
      sector_action_fixed A d e i u hu,sub_self]

theorem sectorSpace_ne_bot (hd : ∀ i, NeZero (d i)) (i : Fin n) :
    sectorSpace A d e i ≠ ⊥ := by
  intro hV
  apply sectorIdempotent_ne_zero A d e hd i
  apply StarReducibility.eq_of_native_basis_action_eq A (sectorIdempotent A d e i) 0
  intro j
  have hx := sector_action_mem A d e i (StarReducibility.basisVector j)
  rw [hV] at hx
  simpa only [Submodule.mem_bot,zero_smul] using hx

end SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors

/-! P1087 SOURCE ONLY. Original arbitrary represented input, through the
P1078 constructed algebraic intermediate, to actual invariant orthogonal
sectors on its original Euclidean carrier. P1069's first whole check is known
failed with no object/accepted partial exports; producer repair/typing is unpaid.
No local matrix-factor/multiplicity intertwiner or uniqueness is claimed. -/
noncomputable section
open scoped BigOperators InnerProductSpace

namespace SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors

universe u
variable {H : Type u} [Fintype H] [DecidableEq H] [Nonempty H]
variable (A : StarSubalgebra ℂ (CMatrix H H))

set_option maxHeartbeats 800000 in
theorem exists_actual_central_orthogonal_sectors :
    ∃ (n : ℕ) (d : Fin n → ℕ) (e : A ≃ₐ[ℂ] ProductAlgebra d),
      letI : ∀ i : Fin n, SeminormedAddCommGroup ↥(sectorSpace A d e i) :=
        fun i => inferInstance
      letI : ∀ i : Fin n, InnerProductSpace ℂ ↥(sectorSpace A d e i) :=
        fun i => Submodule.innerProductSpace (sectorSpace A d e i)
      0 < n ∧ (∀ i, NeZero (d i)) ∧
      (∀ i, IsSelfAdjoint (sectorIdempotent A d e i)) ∧
      (∀ i, sectorSpace A d e i ≠ ⊥) ∧
      OrthogonalFamily ℂ (fun i : Fin n => ↥(sectorSpace A d e i))
        (fun i => (sectorSpace A d e i).subtypeₗᵢ) ∧
      DirectSum.IsInternal (sectorSpace A d e) ∧
      (∀ i, sectorOperator A d e i = (sectorSpace A d e i).starProjection) ∧
      (∀ x : Space H, (∑ i, sectorOperator A d e i x) = x) := by
  obtain ⟨n,d,hn,hd,⟨e⟩⟩ := ComplexSimpleFactors.exists_nonempty_complex_matrix_product A
  refine ⟨n,d,e,hn,hd,sectorIdempotent_selfAdjoint A d e,
    sectorSpace_ne_bot A d e hd,sectorOrthogonalFamily A d e,sector_internal A d e,
    sectorOperator_eq_starProjection A d e,?_⟩
  intro x
  simpa only [sectorOperator_apply] using sector_reconstruction A d e x

end SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors

/-! SOURCE requests only. No full-type or axiom output is claimed. -/
#check SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorIdempotent
#check SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorIdempotent_central
#check SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorIdempotent_sum
#check SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.continuousRepresentation
#check SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.continuousRepresentation_star
#check SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorOperator_normal
#check SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorOperator_selfAdjoint
#check SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorIdempotent_selfAdjoint
#check SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorMatrix_positive
#check SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorAction
#check SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorSubmodule
#check SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorSpace_eq_range
#check SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorOrthogonalFamily
#check SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sector_reconstruction
#check SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sector_internal
#check SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorOperator_eq_starProjection
#check SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.exists_actual_central_orthogonal_sectors
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.productSectorUnit_mul_self
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.productSectorUnit_mul_zero
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.productSectorUnit_central
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.productSectorUnit_sum
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorIdempotent_image
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorIdempotent_mul_self
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorIdempotent_mul_zero
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorIdempotent_central
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorIdempotent_sum
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorIdempotent_ne_zero
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.continuousRepresentation
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.continuousRepresentation_star
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.continuousRepresentation_injective
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorOperator_idempotent
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorOperator_normal
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorOperator_selfAdjoint
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorIdempotent_selfAdjoint
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorMatrix_hermitian
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorMatrix_positive
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorOperator_mul_zero
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorOperator_sum
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorAction
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorSubmodule
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorSpace
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorSpace_eq_range
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorSpace_invariant
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sector_action_fixed
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sector_inner_zero
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorOrthogonalFamily
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sector_reconstruction
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sector_iSup_eq_top
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sector_internal
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorOperator_eq_starProjection
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorSpace_ne_bot
#print axioms SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.exists_actual_central_orthogonal_sectors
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

-- Instrumentation only. All three P1087 science bodies and the author audit are literal; only documented import infrastructure changes.
-- Exact typed P1122 encoding/options slice precedes this command.
open Lean SixBirdsQGGR.Review.StarReducibilityTypeEncoding in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors do
    throwError "P1144 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.ProductAlgebra, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.productSectorUnit, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.productSectorUnit_mul_self, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.productSectorUnit_mul_zero, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.productSectorUnit_central, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.productSectorUnit_sum, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorIdempotent, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorIdempotent_image, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorIdempotent_mul_self, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorIdempotent_mul_zero, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorIdempotent_central, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorIdempotent_sum, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorIdempotent_ne_zero, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.Space, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.continuousRepresentation, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.continuousRepresentation_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.continuousRepresentation_star, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.continuousRepresentation_injective, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorOperator, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorOperator_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorOperator_idempotent, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorOperator_normal, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorOperator_selfAdjoint, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorIdempotent_selfAdjoint, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorMatrix_hermitian, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorMatrix_positive, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorOperator_mul_zero, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorOperator_sum, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorAction, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorSubmodule, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorSpace, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.mem_sectorSpace, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorSpace_eq_range, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorSpace_invariant, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sector_action_mem, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sector_action_fixed, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sector_inner_zero, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorOrthogonalFamily, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sector_reconstruction, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sector_iSup_eq_top, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sector_internal, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorOperator_eq_starProjection, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.sectorSpace_ne_bot, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors.exists_actual_central_orthogonal_sectors, "THEOREM")
]
  let kindOf : ConstantInfo → String := fun info => match info with
    | .thmInfo _ => "THEOREM"
    | .defnInfo _ => "DEFINITION"
    | .inductInfo _ => "INDUCTIVE"
    | .ctorInfo _ => "CONSTRUCTOR"
    | .recInfo _ => "RECURSOR"
    | .axiomInfo _ => "AXIOM"
    | .opaqueInfo _ => "OPAQUE"
    | .quotInfo _ => "QUOTIENT"
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P1144 missing explicit {n}"
    unless kindOf info == wanted do throwError "P1144 wrong explicit kind {n}: {kindOf info}, wanted {wanted}"
    if (env.getModuleIdxFor? n).isSome then throwError "P1144 explicit declaration imported {n}"
  let mut roots : Array Name := #[]
  for (n, _) in env.constants.toList do
    if n.toString.startsWith "SixBirdsQGGR.OperatorAlgebra.CentralOrthogonalSectors." && (env.getModuleIdxFor? n).isNone then
      let some info := env.checked.get.find? n | throwError "P1144 unchecked local export {n}"
      if info.isUnsafe || info.isPartial then throwError "P1144 unsafe/partial export {n}"
      if info.type.hasFVar || info.type.hasMVar || info.type.hasLooseBVars then
        throwError "P1144 open or metavariable-containing type {n}"
      let render (explicit : Bool) := Lean.Elab.Command.liftTermElabM do
        withOptions (fun opts => opts.setBool `pp.explicit explicit) do
          let rendered ← Lean.PrettyPrinter.ppExprWithInfos info.type
          let mut proofs : Array String := #[]
          for (_, entry) in rendered.infos.toList do
            if let .ofDelabTermInfo item := entry then
              if !item.explicit then
                if let some reason := item.docString? then
                  unless reason == "Proof omitted (see option `pp.proofs`)." do
                    throwError "P1144 non-proof printer omission in {n}: {reason}"
                  proofs := proofs.push reason
          pure (rendered.fmt.pretty, proofs)
      let (fullType, fullProofOmissions) ← render true
      let (compactType, compactProofOmissions) ← render false
      let typeIsProp ← Lean.Elab.Command.liftTermElabM do
        Lean.Meta.isProp info.type
      roots := roots.push n
      logInfo m!"P1144_EXPORT:{(Json.mkObj [
        ("name",toJson n.toString),("kind",toJson (kindOf info)),
        ("universe_parameters",toJson (info.levelParams.map Name.toString)),
        ("full_type",toJson fullType),("compact_type",toJson compactType),
        ("full_view_proof_omissions",toJson fullProofOmissions),
        ("compact_view_proof_omissions",toJson compactProofOmissions),
        ("raw_type",rawType info.type),
        ("origin_module",toJson env.mainModule.toString),("module_idx_none",toJson true),
        ("type_is_prop",toJson typeIsProp),
        ("unsafe",toJson info.isUnsafe),("partial",toJson info.isPartial)]).compress}"
  for (n, _) in inventory do
    unless roots.contains n do throwError "P1144 missing explicit declaration in export enumeration {n}"
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P1144 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P1144 unexpected axiom {n}"
  logInfo m!"P1144_MAIN_MODULE:{(toJson env.mainModule.toString).compress}"
  logInfo m!"P1144_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P1144_AUDIT:{(Json.mkObj [
    ("status",toJson "PASS"),("explicit_roots",toJson inventory.size),
    ("all_local_public_exports",toJson roots.size),
    ("export_names",toJson (roots.toList.map Name.toString)),
    ("main_module",toJson env.mainModule.toString),
    ("raw_type_schema",toJson "P1108_ExprDAG_v1"),
    ("pp_deepTerms",toJson true),("pp_maxSteps",toJson (1000000 : Nat)),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"
