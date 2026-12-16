import Lean.Util.CollectAxioms
import SixBirdsQGGR.Foundation.Quantum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.RingTheory.SimpleModule.Basic

/-! P1069 SOURCE CANDIDATE ONLY, never executed by its author.
An arbitrary represented complex matrix star-subalgebra acts on the genuine
Euclidean (L2) space. Star closure constructs invariant orthogonal complements,
commuting orthogonal projections and a semisimple native module. No sector
decomposition, complement, semisimplicity or classification is assumed. -/
noncomputable section
open scoped BigOperators ComplexOrder InnerProductSpace Matrix ENNReal

namespace SixBirdsQGGR.OperatorAlgebra.StarReducibility

universe u
variable {H : Type u} [Fintype H] [DecidableEq H]

abbrev Space (H : Type u) := EuclideanSpace ℂ H

variable (A : StarSubalgebra ℂ (CMatrix H H))

/-- The actual native representation, transported through the L2 matrix/map
algebra equivalence. Its vectors carry the Euclidean inner product, not the
supremum norm on a raw function space. -/
def representation : A →ₐ[ℂ] Module.End ℂ (Space H) :=
  (Matrix.toLpLinAlgEquiv (2 : ℝ≥0∞)).toAlgHom.comp A.subtype.toAlgHom

theorem representation_apply (a : A) :
    representation A a = Matrix.toEuclideanLin (a : CMatrix H H) := rfl

/-- All module laws come from the actual represented algebra homomorphism. -/
instance nativeModule : Module A (Space H) :=
  Module.compHom (Space H) (representation A).toRingHom

theorem native_smul (a : A) (x : Space H) :
    a • x = Matrix.toEuclideanLin (a : CMatrix H H) x := rfl

theorem native_smul_apply (a : A) (x : Space H) (i : H) :
    (a • x) i = ∑ j : H, (a : CMatrix H H) i j * x j := rfl

/-- The inherited complex vector structure is compatible with this action. -/
instance nativeScalarTower : IsScalarTower ℂ A (Space H) :=
  IsScalarTower.of_algebraMap_smul (fun z x => by
    change representation A (algebraMap ℂ A z) x = z • x
    rw [(representation A).commutes]
    simp [Algebra.algebraMap_eq_smul_one])

theorem native_module_finite : Module.Finite A (Space H) :=
  Module.Finite.of_restrictScalars_finite ℂ A (Space H)

/-- Star on the represented algebra is the actual Euclidean adjoint. -/
theorem native_adjoint (a : A) :
    Matrix.toEuclideanLin ((star a : A) : CMatrix H H) =
      (Matrix.toEuclideanLin (a : CMatrix H H)).adjoint := by
  change Matrix.toEuclideanLin ((a : CMatrix H H)ᴴ) = _
  exact Matrix.toEuclideanLin_conjTranspose_eq_adjoint _

/-- This is the exact bridge needed to move a generator across an inner
product. Its arguments remain vectors of the same actual represented space. -/
theorem inner_native_smul (a : A) (w x : Space H) :
    inner ℂ w (a • x) = inner ℂ ((star a) • w) x := by
  change inner ℂ w (Matrix.toEuclideanLin (a : CMatrix H H) x) =
    inner ℂ (Matrix.toEuclideanLin ((star a : A) : CMatrix H H) w) x
  rw [native_adjoint]
  exact (LinearMap.adjoint_inner_left _ x w).symm

def basisVector (j : H) : Space H := WithLp.toLp 2 (Pi.single j 1)

theorem native_smul_basis_entry (a : A) (i j : H) :
    (a • basisVector j) i = (a : CMatrix H H) i j := by
  change (Matrix.toEuclideanLin (a : CMatrix H H) (basisVector j)) i = _
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, basisVector,
    Matrix.mulVec_single_one]

/-- Faithfulness is proved from actual standard-basis matrix coefficients. -/
theorem eq_of_native_basis_action_eq (a b : A)
    (h : ∀ j : H, a • basisVector j = b • basisVector j) : a = b := by
  apply Subtype.ext
  ext i j
  have hij := congrArg (fun x : Space H => x i) (h j)
  simpa only [native_smul_basis_entry] using hij

instance nativeFaithfulSMul : FaithfulSMul A (Space H) where
  eq_of_smul_eq_smul h := eq_of_native_basis_action_eq A _ _ (fun j => h (basisVector j))

theorem representation_injective : Function.Injective (representation A) := by
  intro a b h
  apply eq_of_native_basis_action_eq A a b
  intro j
  exact congrArg (fun f : Module.End ℂ (Space H) => f (basisVector j)) h

/-- The complex subspace underlying an actual A-submodule. -/
def complexCarrier (W : Submodule A (Space H)) : Submodule ℂ (Space H) :=
  W.restrictScalars ℂ

theorem mem_complexCarrier (W : Submodule A (Space H)) (x : Space H) :
    x ∈ complexCarrier A W ↔ x ∈ W := Iff.rfl

theorem complexCarrier_invariant (W : Submodule A (Space H))
    (a : A) (x : Space H) (hx : x ∈ complexCarrier A W) :
    a • x ∈ complexCarrier A W := W.smul_mem a hx

/-- The substantive star-closure step, for every invariant complex subspace.
Final complement/semisimplicity theorems below instantiate invariance from W;
they do not assume it as an additional representation premise. -/
theorem invariant_orthogonal (V : Submodule ℂ (Space H))
    (hV : ∀ (a : A) (x : Space H), x ∈ V → a • x ∈ V)
    (a : A) (x : Space H) (hx : x ∈ Vᗮ) : a • x ∈ Vᗮ := by
  apply (V.mem_orthogonal _).2
  intro w hw
  rw [inner_native_smul]
  exact (V.mem_orthogonal x).1 hx ((star a) • w) (hV (star a) w hw)

/-- The orthogonal complement is an actual A-submodule, not a field supplied
by a complete-reducibility record. Star closure proves its scalar stability. -/
def orthogonalSubmodule (W : Submodule A (Space H)) : Submodule A (Space H) where
  carrier := (complexCarrier A W)ᗮ
  zero_mem' := ((complexCarrier A W)ᗮ).zero_mem
  add_mem' := ((complexCarrier A W)ᗮ).add_mem
  smul_mem' a x hx := invariant_orthogonal A (complexCarrier A W)
    (complexCarrier_invariant A W) a x hx

theorem mem_orthogonalSubmodule (W : Submodule A (Space H)) (x : Space H) :
    x ∈ orthogonalSubmodule A W ↔ x ∈ (complexCarrier A W)ᗮ := Iff.rfl

theorem orthogonalSubmodule_restrictScalars (W : Submodule A (Space H)) :
    (orthogonalSubmodule A W).restrictScalars ℂ = (complexCarrier A W)ᗮ := by
  ext x
  rfl

/-- Finite-dimensional Hilbert subspaces are complete; orthogonal projection
existence is therefore derived for every V, including zero and full space. -/
instance finiteSubspaceProjection (V : Submodule ℂ (Space H)) :
    V.HasOrthogonalProjection := by
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  infer_instance

theorem complexCarrier_closed (W : Submodule A (Space H)) :
    IsClosed (complexCarrier A W : Set (Space H)) :=
  (complexCarrier A W).closed_of_finiteDimensional

theorem orthogonal_isCompl (W : Submodule A (Space H)) :
    IsCompl W (orthogonalSubmodule A W) := by
  have hc : IsCompl (W.restrictScalars ℂ)
      ((orthogonalSubmodule A W).restrictScalars ℂ) := by
    rw [orthogonalSubmodule_restrictScalars]
    exact Submodule.isCompl_orthogonal_of_hasOrthogonalProjection
  apply IsCompl.of_eq
  · apply Submodule.restrictScalars_injective ℂ A (Space H)
    rw [Submodule.restrictScalars_inf, Submodule.restrictScalars_bot]
    exact hc.inf_eq_bot
  · apply Submodule.restrictScalars_injective ℂ A (Space H)
    rw [Submodule.restrictScalars_sup, Submodule.restrictScalars_top]
    exact hc.sup_eq_top

theorem exists_invariant_orthogonal_complement (W : Submodule A (Space H)) :
    ∃ V : Submodule A (Space H),
      V.restrictScalars ℂ = (W.restrictScalars ℂ)ᗮ ∧ IsCompl W V :=
  ⟨orthogonalSubmodule A W,orthogonalSubmodule_restrictScalars A W,
    orthogonal_isCompl A W⟩

/-- Derived complete reducibility of the arbitrary native representation. -/
theorem native_isSemisimpleModule : IsSemisimpleModule A (Space H) := by
  apply (isSemisimpleModule_iff A (Space H)).mpr
  exact ⟨fun W => ⟨orthogonalSubmodule A W,orthogonal_isCompl A W⟩⟩

def projection (W : Submodule A (Space H)) : Space H →L[ℂ] Space H :=
  (complexCarrier A W).starProjection

theorem projection_mem (W : Submodule A (Space H)) (x : Space H) :
    projection A W x ∈ W :=
  Submodule.starProjection_apply_mem (complexCarrier A W) x

theorem sub_projection_mem_orthogonal (W : Submodule A (Space H)) (x : Space H) :
    x - projection A W x ∈ orthogonalSubmodule A W :=
  Submodule.sub_starProjection_mem_orthogonal x

theorem projection_smul (W : Submodule A (Space H)) (a : A) (x : Space H) :
    projection A W (a • x) = a • projection A W x := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact W.smul_mem a (projection_mem A W x)
  · change a • x - a • projection A W x ∈ (complexCarrier A W)ᗮ
    rw [← smul_sub]
    exact (orthogonalSubmodule A W).smul_mem a (sub_projection_mem_orthogonal A W x)

theorem projection_idempotent (W : Submodule A (Space H)) (x : Space H) :
    projection A W (projection A W x) = projection A W x :=
  Submodule.starProjection_eq_self_iff.mpr (projection_mem A W x)

theorem projection_selfAdjoint (W : Submodule A (Space H)) :
    IsSelfAdjoint (projection A W) :=
  isSelfAdjoint_starProjection (complexCarrier A W)

/-- The orthogonal projection is also an A-linear map, derived from commuting
with every native action; its construction does not assume that commutation. -/
def projectionLinear (W : Submodule A (Space H)) : Space H →ₗ[A] Space H where
  toFun := projection A W
  map_add' := (projection A W).map_add
  map_smul' := projection_smul A W

/-- The actual ambient matrix of that orthogonal projection. -/
def projectionMatrix (W : Submodule A (Space H)) : CMatrix H H :=
  (Matrix.toLpLinAlgEquiv (2 : ℝ≥0∞)).symm (projection A W).toLinearMap

theorem projectionMatrix_realization (W : Submodule A (Space H)) :
    Matrix.toEuclideanLin (projectionMatrix A W) = (projection A W).toLinearMap :=
  (Matrix.toLpLinAlgEquiv (2 : ℝ≥0∞)).apply_symm_apply _

theorem projectionMatrix_commutes (W : Submodule A (Space H)) (a : A) :
    projectionMatrix A W * (a : CMatrix H H) =
      (a : CMatrix H H) * projectionMatrix A W := by
  apply (Matrix.toLpLinAlgEquiv (2 : ℝ≥0∞)).injective
  simp only [map_mul, projectionMatrix, AlgEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  exact projection_smul A W a x

theorem projectionMatrix_hermitian (W : Submodule A (Space H)) :
    (projectionMatrix A W).IsHermitian := by
  change (projectionMatrix A W)ᴴ = projectionMatrix A W
  apply Matrix.toEuclideanLin.injective
  simp only [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, projectionMatrix_realization]
  exact (complexCarrier A W).starProjection_isSymmetric.adjoint_eq

theorem projectionMatrix_idempotent (W : Submodule A (Space H)) :
    projectionMatrix A W * projectionMatrix A W = projectionMatrix A W := by
  apply (Matrix.toLpLinAlgEquiv (2 : ℝ≥0∞)).injective
  simp only [map_mul, projectionMatrix, AlgEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  exact projection_idempotent A W x

end SixBirdsQGGR.OperatorAlgebra.StarReducibility

/-! P1069 optional SOURCE extension: derive regular-module semisimplicity by
an actual finite column embedding. This is not a star-unitary Wedderburn
classification or a multiplicity uniqueness theorem. -/
noncomputable section
open scoped BigOperators

namespace SixBirdsQGGR.OperatorAlgebra.StarReducibility

universe u
variable {H : Type u} [Fintype H] [DecidableEq H]
variable (A : StarSubalgebra ℂ (CMatrix H H))

/-- The left regular A-module maps into finitely many copies of the native
module by actual matrix columns. -/
def columnEmbedding : A →ₗ[A] (H → Space H) where
  toFun a j := a • basisVector j
  map_add' a b := by
    funext j
    exact add_smul a b (basisVector j)
  map_smul' a b := by
    funext j
    exact mul_smul a b (basisVector j)

theorem columnEmbedding_entry (a : A) (i j : H) :
    columnEmbedding A a j i = (a : CMatrix H H) i j :=
  native_smul_basis_entry A a i j

theorem columnEmbedding_injective : Function.Injective (columnEmbedding A) := by
  intro a b h
  apply eq_of_native_basis_action_eq A a b
  intro j
  exact congrFun h j

/-- This pays the semisimple-ring input itself. It does not assume that a
faithful representation or a subring of a semisimple ring is semisimple:
the concrete finite A-linear embedding and finite-product theorem prove it. -/
theorem native_isSemisimpleRing : IsSemisimpleRing A := by
  letI : IsSemisimpleModule A (Space H) := native_isSemisimpleModule A
  letI : IsSemisimpleModule A (H → Space H) := inferInstance
  exact IsSemisimpleModule.of_injective (columnEmbedding A) (columnEmbedding_injective A)

/-- A finite algebraic direct-sum decomposition of the native module is now
available. No isometry, sector dimensions, multiplicity factors, tensor-block
image equality or uniqueness is asserted by this algebraic result. -/
theorem exists_finite_simple_module_decomposition :
    ∃ (n : ℕ) (S : Fin n → Submodule A (Space H))
      (_ : Space H ≃ₗ[A] Π₀ i : Fin n, S i),
      ∀ i, IsSimpleModule A (S i) := by
  letI : IsSemisimpleModule A (Space H) := native_isSemisimpleModule A
  letI : Module.Finite A (Space H) := native_module_finite A
  exact IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp A (Space H)

end SixBirdsQGGR.OperatorAlgebra.StarReducibility

/-! Critical SOURCE audit requests, not executed output. A future audit must
also enumerate the entire new export closure and inspect every full type. -/
#check SixBirdsQGGR.OperatorAlgebra.StarReducibility.representation
#check SixBirdsQGGR.OperatorAlgebra.StarReducibility.nativeModule
#check SixBirdsQGGR.OperatorAlgebra.StarReducibility.nativeScalarTower
#check SixBirdsQGGR.OperatorAlgebra.StarReducibility.native_adjoint
#check SixBirdsQGGR.OperatorAlgebra.StarReducibility.inner_native_smul
#check SixBirdsQGGR.OperatorAlgebra.StarReducibility.invariant_orthogonal
#check SixBirdsQGGR.OperatorAlgebra.StarReducibility.orthogonalSubmodule
#check SixBirdsQGGR.OperatorAlgebra.StarReducibility.orthogonal_isCompl
#check SixBirdsQGGR.OperatorAlgebra.StarReducibility.exists_invariant_orthogonal_complement
#check SixBirdsQGGR.OperatorAlgebra.StarReducibility.native_isSemisimpleModule
#check SixBirdsQGGR.OperatorAlgebra.StarReducibility.nativeFaithfulSMul
#check SixBirdsQGGR.OperatorAlgebra.StarReducibility.projectionMatrix_realization
#check SixBirdsQGGR.OperatorAlgebra.StarReducibility.projectionMatrix_commutes
#check SixBirdsQGGR.OperatorAlgebra.StarReducibility.projectionMatrix_hermitian
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.nativeModule
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.nativeScalarTower
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.native_module_finite
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.native_adjoint
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.inner_native_smul
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.native_smul_basis_entry
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.eq_of_native_basis_action_eq
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.nativeFaithfulSMul
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.representation_injective
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.invariant_orthogonal
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.orthogonalSubmodule
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.orthogonalSubmodule_restrictScalars
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.finiteSubspaceProjection
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.complexCarrier_closed
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.orthogonal_isCompl
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.exists_invariant_orthogonal_complement
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.native_isSemisimpleModule
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.projection_smul
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.projection_idempotent
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.projection_selfAdjoint
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.projectionLinear
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.projectionMatrix_realization
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.projectionMatrix_commutes
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.projectionMatrix_hermitian
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.projectionMatrix_idempotent

/-! Optional extension audit requests, not executed output. -/
#check SixBirdsQGGR.OperatorAlgebra.StarReducibility.columnEmbedding
#check SixBirdsQGGR.OperatorAlgebra.StarReducibility.columnEmbedding_entry
#check SixBirdsQGGR.OperatorAlgebra.StarReducibility.columnEmbedding_injective
#check SixBirdsQGGR.OperatorAlgebra.StarReducibility.native_isSemisimpleRing
#check SixBirdsQGGR.OperatorAlgebra.StarReducibility.exists_finite_simple_module_decomposition
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.columnEmbedding
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.columnEmbedding_entry
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.columnEmbedding_injective
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.native_isSemisimpleRing
#print axioms SixBirdsQGGR.OperatorAlgebra.StarReducibility.exists_finite_simple_module_decomposition

-- Instrumentation only. All P1069 science and author-audit bodies are literal.
set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.funBinderTypes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.OperatorAlgebra.StarReducibility do
    throwError "P1079 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.Space, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.representation, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.representation_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.nativeModule, "INSTANCE"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.native_smul, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.native_smul_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.nativeScalarTower, "INSTANCE"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.native_module_finite, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.native_adjoint, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.inner_native_smul, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.basisVector, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.native_smul_basis_entry, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.eq_of_native_basis_action_eq, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.nativeFaithfulSMul, "INSTANCE"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.representation_injective, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.complexCarrier, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.mem_complexCarrier, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.complexCarrier_invariant, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.invariant_orthogonal, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.orthogonalSubmodule, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.mem_orthogonalSubmodule, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.orthogonalSubmodule_restrictScalars, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.finiteSubspaceProjection, "INSTANCE"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.complexCarrier_closed, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.orthogonal_isCompl, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.exists_invariant_orthogonal_complement, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.native_isSemisimpleModule, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.projection, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.projection_mem, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.sub_projection_mem_orthogonal, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.projection_smul, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.projection_idempotent, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.projection_selfAdjoint, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.projectionLinear, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.projectionMatrix, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.projectionMatrix_realization, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.projectionMatrix_commutes, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.projectionMatrix_hermitian, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.projectionMatrix_idempotent, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.columnEmbedding, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.columnEmbedding_entry, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.columnEmbedding_injective, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.native_isSemisimpleRing, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.StarReducibility.exists_finite_simple_module_decomposition, "THEOREM")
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
  for (n, sourceKind) in inventory do
    let some info := env.checked.get.find? n | throwError "P1079 missing explicit {n}"
    let wanted ←
      if sourceKind == "INSTANCE" then
        Lean.Elab.Command.liftTermElabM do
          let typeIsProp ← Lean.Meta.isProp info.type
          pure (if typeIsProp then "THEOREM" else "DEFINITION")
      else
        pure sourceKind
    unless kindOf info == wanted do throwError "P1079 wrong explicit kind {n}: {kindOf info}, wanted {wanted}"
    if (env.getModuleIdxFor? n).isSome then throwError "P1079 explicit declaration imported {n}"
  let mut roots : Array Name := #[]
  for (n, _) in env.constants.toList do
    if n.toString.startsWith "SixBirdsQGGR.OperatorAlgebra.StarReducibility." && (env.getModuleIdxFor? n).isNone then
      let some info := env.checked.get.find? n | throwError "P1079 unchecked local export {n}"
      if info.isUnsafe || info.isPartial then throwError "P1079 unsafe/partial export {n}"
      let fullType ← Lean.Elab.Command.liftTermElabM do
        let f ← Lean.Meta.ppExpr info.type
        pure f.pretty
      let typeIsProp ← Lean.Elab.Command.liftTermElabM do
        Lean.Meta.isProp info.type
      roots := roots.push n
      logInfo m!"P1079_EXPORT:{(Json.mkObj [
        ("name",toJson n.toString),("kind",toJson (kindOf info)),
        ("universe_parameters",toJson (info.levelParams.map Name.toString)),
        ("full_type",toJson fullType),("module_idx_none",toJson true),
        ("type_is_prop",toJson typeIsProp),
        ("unsafe",toJson info.isUnsafe),("partial",toJson info.isPartial)]).compress}"
  for (n, _) in inventory do
    unless roots.contains n do throwError "P1079 missing explicit declaration in export enumeration {n}"
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P1079 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P1079 unexpected axiom {n}"
  logInfo m!"P1079_MAIN_MODULE:{(toJson env.mainModule.toString).compress}"
  logInfo m!"P1079_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P1079_AUDIT:{(Json.mkObj [
    ("status",toJson "PASS"),("explicit_roots",toJson inventory.size),
    ("all_local_public_exports",toJson roots.size),
    ("export_names",toJson (roots.toList.map Name.toString)),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"
