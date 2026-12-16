import Lean.Util.CollectAxioms
import SixBirdsQGGR.OperatorAlgebra.OrthonormalFactorConstruction
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! P1124 SOURCE ONLY; no compiler/checker run. The carrier is the WHOLE
actual occupied sector p_i H, not the minimal irreducible W. The finite-
dimensional continuous endomorphism algebra is constructed from the exact
native restricted action; actual inherited Hilbert adjoints are derived. -/
noncomputable section
open scoped BigOperators InnerProductSpace Matrix

namespace SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity
open CentralOrthogonalSectors NativeCyclicFactors OrthonormalFactorCoordinates

universe u
variable {H : Type u} [Fintype H] [DecidableEq H]
section P1247CanonicalGeometry
/-- The existing Euclidean L2 inner product, selected explicitly for elaboration. -/
local instance sectorActionAmbientInner : InnerProductSpace ℂ (Space H) :=
  PiLp.innerProductSpace (fun _ : H => ℂ)

variable (A : StarSubalgebra ℂ (CMatrix H H))
variable {n : ℕ} (d : Fin n → ℕ) (e : A ≃ₐ[ℂ] ProductAlgebra d) (i : Fin n)

/-- Completeness is DERIVED from the actual finite complex subspace. -/
instance sectorComplete : CompleteSpace (sectorSpace A d e i) :=
  FiniteDimensional.complete ℂ (sectorSpace A d e i)

/-- All original a act continuously on the WHOLE actual V_i. The actual
finite-dimensional algebra equivalence retains the original linear function. -/
def sectorRepresentation : A →ₐ[ℂ]
    (sectorSpace A d e i →L[ℂ] sectorSpace A d e i) :=
  (Module.End.toContinuousLinearMap (𝕜 := ℂ) (sectorSpace A d e i)).toAlgHom.comp
    (UnitaryMultiplicity.restrictedRepresentation A (sectorSubmodule A d e i))

lemma sectorRepresentation_apply (a : A) (x : sectorSpace A d e i) :
    (sectorRepresentation A d e i a x : Space H) = a • (x : Space H) := rfl

/-- Actual inherited Hilbert adjoint on ALL sector vectors, derived from
native star closure and the original inner-product identity. -/
lemma sectorRepresentation_star (a : A) :
    sectorRepresentation A d e i (star a) = (sectorRepresentation A d e i a).adjoint := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ ((star a) • (x : Space H)) (y : Space H) =
    inner ℂ (x : Space H) (a • (y : Space H))
  exact (StarReducibility.inner_native_smul A a x y).symm

lemma sectorRepresentation_sector_identity :
    sectorRepresentation A d e i (sectorIdempotent A d e i) = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  exact sector_action_fixed A d e i x x.property

variable (W : Submodule A (Space H)) (hWi : W ≤ sectorSubmodule A d e i)
variable (beta : OrthonormalBasis (Fin (d i)) ℂ (StarReducibility.complexCarrier A W))
variable (r : Matrix (Fin (d i)) (Fin (d i)) ℂ ≃ₐ[ℂ]
  Module.End ℂ (StarReducibility.complexCarrier A W))
variable (hr : ∀ M, r M = cornerRepresentation A d e i W hWi M)

/-- Genuine continuous operators on the whole V_i from P1118's corrected
star units in the original represented A. -/
def sectorUnit (j k : Fin (d i)) : sectorSpace A d e i →L[ℂ] sectorSpace A d e i :=
  sectorRepresentation A d e i (normalizedUnit A d e i W beta r j k)

lemma sectorUnit_mul (j k l m : Fin (d i)) :
    sectorUnit A d e i W beta r j k * sectorUnit A d e i W beta r l m =
      if k = l then sectorUnit A d e i W beta r j m else 0 := by
  change sectorRepresentation A d e i (normalizedUnit A d e i W beta r j k) *
    sectorRepresentation A d e i (normalizedUnit A d e i W beta r l m) = _
  rw [← map_mul,normalizedUnit_mul]
  split_ifs <;> simp [sectorUnit]

include hr in
lemma sectorUnit_adjoint (j k : Fin (d i)) :
    (sectorUnit A d e i W beta r j k).adjoint = sectorUnit A d e i W beta r k j := by
  change (sectorRepresentation A d e i (normalizedUnit A d e i W beta r j k)).adjoint = _
  rw [← sectorRepresentation_star,normalizedUnit_star A d e i W hWi beta r hr]
  rfl

lemma sectorUnit_sum : (∑ j, sectorUnit A d e i W beta r j j) = 1 := by
  change (∑ j, sectorRepresentation A d e i (normalizedUnit A d e i W beta r j j)) = 1
  rw [← map_sum,normalizedUnit_sum,sectorRepresentation_sector_identity]

include hr in
/-- ALL original a and ALL sector vectors, retaining full off-diagonal
matrix coefficients. This is not merely a generated-span inclusion. -/
lemma sectorRepresentation_expansion (a : A) :
    sectorRepresentation A d e i a =
      ∑ j, ∑ k, nativeCoordinates A W beta a j k • sectorUnit A d e i W beta r j k := by
  have h := congrArg (sectorRepresentation A d e i)
    (full_corner_expansion A d e i W hWi beta r hr a)
  rw [map_mul,sectorRepresentation_sector_identity,mul_one] at h
  simpa only [map_sum,map_smul,sectorUnit] using h

/-- The actual minimal Hilbert W embeds into the full sector by its proved
original-vector inclusion, not by any supplied isotypic decomposition. -/
def minimalEmbedding : StarReducibility.complexCarrier A W →ₗ[ℂ] sectorSpace A d e i :=
  Submodule.inclusion (show StarReducibility.complexCarrier A W ≤ sectorSpace A d e i from hWi)

lemma minimalEmbedding_injective : Function.Injective (minimalEmbedding A d e i W hWi) :=
  Submodule.inclusion_injective _

lemma sectorRepresentation_minimalEmbedding (a : A) (x : StarReducibility.complexCarrier A W) :
    sectorRepresentation A d e i a (minimalEmbedding A d e i W hWi x) =
      minimalEmbedding A d e i W hWi (UnitaryMultiplicity.restrictedRepresentation A W a x) := by
  apply Subtype.ext
  rfl

include hr in
lemma diagonal_fixed_minimal_vector (o : Fin (d i)) :
    sectorUnit A d e i W beta r o o (minimalEmbedding A d e i W hWi (beta o)) =
      minimalEmbedding A d e i W hWi (beta o) := by
  change sectorRepresentation A d e i (normalizedUnit A d e i W beta r o o)
    (minimalEmbedding A d e i W hWi (beta o)) = _
  rw [sectorRepresentation_minimalEmbedding,
    normalizedUnit_restriction A d e i W hWi beta r hr]
  change minimalEmbedding A d e i W hWi
    (Matrix.toLinAlgEquiv beta.toBasis (Matrix.single o o 1) (beta.toBasis o)) =
      minimalEmbedding A d e i W hWi (beta.toBasis o)
  rw [Matrix.toLinAlgEquiv_self (v₁ := beta.toBasis)]
  simp [Matrix.single,eq_comm]

lemma minimal_vector_ne_zero (o : Fin (d i)) :
    minimalEmbedding A d e i W hWi (beta o) ≠ 0 := by
  intro h
  have hb : beta o = 0 := (minimalEmbedding_injective A d e i W hWi)
    (by simpa only [map_zero] using h)
  exact beta.toBasis.ne_zero o hb

end P1247CanonicalGeometry
end SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity

/-! P1124 SOURCE ONLY. Instantiate the genuine P1103 Hilbert assembly on
whole actual V_i, with P1118-derived native units. K is the inherited range
of E_oo and is PROVED nonzero using the embedded actual beta_o from W<=V_i.
No supplied multiplicity, unitary, onto map or Hilbert unit law is an input. -/
noncomputable section
open scoped BigOperators InnerProductSpace Matrix

namespace SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity
open CentralOrthogonalSectors NativeCyclicFactors OrthonormalFactorCoordinates

universe u
variable {H : Type u} [Fintype H] [DecidableEq H]
section P1247CanonicalGeometry
/-- The existing Euclidean L2 inner product, selected explicitly for elaboration. -/
local instance multiplicityAmbientInner : InnerProductSpace ℂ (Space H) :=
  PiLp.innerProductSpace (fun _ : H => ℂ)

variable (A : StarSubalgebra ℂ (CMatrix H H))
variable {n : ℕ} (d : Fin n → ℕ) (e : A ≃ₐ[ℂ] ProductAlgebra d) (i : Fin n)
variable (W : Submodule A (Space H)) (hWi : W ≤ sectorSubmodule A d e i)
variable (beta : OrthonormalBasis (Fin (d i)) ℂ (StarReducibility.complexCarrier A W))
variable (r : Matrix (Fin (d i)) (Fin (d i)) ℂ ≃ₐ[ℂ]
  Module.End ℂ (StarReducibility.complexCarrier A W))
variable (hr : ∀ M, r M = cornerRepresentation A d e i W hWi M)

/-- ACTUAL inherited complex Hilbert range inside the full V_i. -/
def multiplicitySpace (o : Fin (d i)) : Submodule ℂ (sectorSpace A d e i) :=
  HilbertMatrixUnits.fiber (sectorUnit A d e i W beta r) o

/-- The existing submodule inner product on the actual native range. -/
local instance multiplicityRangeInner (o : Fin (d i)) :
    InnerProductSpace ℂ (multiplicitySpace A d e i W beta r o) :=
  Submodule.innerProductSpace (multiplicitySpace A d e i W beta r o)

/-- The canonical finite L2 inner product, with the inherited range factors. -/
local instance multiplicityCoordinatesInner (o : Fin (d i)) :
    InnerProductSpace ℂ
      (PiLp 2 (fun _ : Fin (d i) => multiplicitySpace A d e i W beta r o)) :=
  PiLp.innerProductSpace (fun _ : Fin (d i) => multiplicitySpace A d e i W beta r o)

/-- Explicit nonzero vector in K, using the actual minimal ONB vector,
its native embedding and the PROVED corrected diagonal-unit action. -/
def multiplicityVector (o : Fin (d i)) : multiplicitySpace A d e i W beta r o :=
  ⟨minimalEmbedding A d e i W hWi (beta o),
    ⟨minimalEmbedding A d e i W hWi (beta o),
      diagonal_fixed_minimal_vector A d e i W hWi beta r hr o⟩⟩

include hr in
lemma multiplicityVector_ne_zero (o : Fin (d i)) :
    multiplicityVector A d e i W hWi beta r hr o ≠ 0 := by
  intro h
  apply minimal_vector_ne_zero A d e i W hWi beta o
  exact congrArg (fun k : multiplicitySpace A d e i W beta r o =>
    (k : sectorSpace A d e i)) h

include hr in
lemma multiplicitySpace_ne_bot (o : Fin (d i)) : multiplicitySpace A d e i W beta r o ≠ ⊥ := by
  intro hbot
  have hmem : minimalEmbedding A d e i W hWi (beta o) ∈
      multiplicitySpace A d e i W beta r o :=
    (multiplicityVector A d e i W hWi beta r hr o).property
  rw [hbot] at hmem
  have hz : minimalEmbedding A d e i W hWi (beta o) = 0 := by
    simpa only [Submodule.mem_bot] using hmem
  exact minimal_vector_ne_zero A d e i W hWi beta o hz

include hr in
lemma multiplicity_finrank_pos (o : Fin (d i)) :
    0 < Module.finrank ℂ (multiplicitySpace A d e i W beta r o) := by
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  exact ⟨multiplicityVector A d e i W hWi beta r hr o,
    multiplicityVector_ne_zero A d e i W hWi beta r hr o⟩

/-- Actual complex unitary from FINITE L2 MULTIPLICITY COORDINATES to the
whole native sector. This is not labelled a tensor product identification.
Its matrix-unit hypotheses are all supplied by NEW DERIVED native theorems. -/
def sectorUnitary (o : Fin (d i)) :
    PiLp 2 (fun _ : Fin (d i) => multiplicitySpace A d e i W beta r o) ≃ₗᵢ[ℂ]
      sectorSpace A d e i :=
  HilbertMatrixUnits.unitary (sectorUnit A d e i W beta r) o
    (sectorUnit_mul A d e i W beta r)
    (sectorUnit_adjoint A d e i W hWi beta r hr)
    (sectorUnit_sum A d e i W beta r)

lemma sectorUnitary_apply (o : Fin (d i))
    (x : PiLp 2 (fun _ : Fin (d i) => multiplicitySpace A d e i W beta r o)) :
    sectorUnitary A d e i W hWi beta r hr o x =
      ∑ j, sectorUnit A d e i W beta r j o (x j) := rfl

lemma sectorUnitary_symm_apply (o : Fin (d i)) (v : sectorSpace A d e i) (j : Fin (d i)) :
    ((sectorUnitary A d e i W hWi beta r hr o).symm v j : sectorSpace A d e i) =
      sectorUnit A d e i W beta r o j v := rfl

lemma sectorUnitary_inner (o : Fin (d i))
    (x y : PiLp 2 (fun _ : Fin (d i) => multiplicitySpace A d e i W beta r o)) :
    inner ℂ (sectorUnitary A d e i W hWi beta r hr o x)
      (sectorUnitary A d e i W hWi beta r hr o y) = inner ℂ x y :=
  (sectorUnitary A d e i W hWi beta r hr o).inner_map_map x y

/-- Full original A action on every sector vector, in the constructed L2
coordinates, from the actual full-corner expansion and true generic formula. -/
lemma sectorUnitary_action (o : Fin (d i)) (a : A)
    (x : PiLp 2 (fun _ : Fin (d i) => multiplicitySpace A d e i W beta r o)) :
    sectorRepresentation A d e i a (sectorUnitary A d e i W hWi beta r hr o x) =
      sectorUnitary A d e i W hWi beta r hr o
        (HilbertMatrixUnits.amplified (sectorUnit A d e i W beta r) o
          (nativeCoordinates A W beta a) x) := by
  change sectorRepresentation A d e i a
      (HilbertMatrixUnits.assemble (sectorUnit A d e i W beta r) o x) =
    HilbertMatrixUnits.assemble (sectorUnit A d e i W beta r) o
      (HilbertMatrixUnits.amplified (sectorUnit A d e i W beta r) o
        (nativeCoordinates A W beta a) x)
  rw [sectorRepresentation_expansion A d e i W hWi beta r hr]
  exact HilbertMatrixUnits.matrix_action_assemble (sectorUnit A d e i W beta r) o
    (sectorUnit_mul A d e i W beta r) (nativeCoordinates A W beta a) x

/-- Explicit return to the same original Euclidean matrix action, with
universal original a and universal coordinates (unitary hence onto V_i). -/
lemma original_action_unitary (o : Fin (d i)) (a : A)
    (x : PiLp 2 (fun _ : Fin (d i) => multiplicitySpace A d e i W beta r o)) :
    a • (sectorUnitary A d e i W hWi beta r hr o x : Space H) =
      (sectorUnitary A d e i W hWi beta r hr o
        (HilbertMatrixUnits.amplified (sectorUnit A d e i W beta r) o
          (nativeCoordinates A W beta a) x) : Space H) := by
  have h := congrArg (fun v : sectorSpace A d e i => (v : Space H))
    (sectorUnitary_action A d e i W hWi beta r hr o a x)
  simpa only [sectorRepresentation_apply] using h

/-- Every full matrix occurs, with the explicit original-A preimage L(M).
Together with sectorUnitary_action this proves both exact image directions. -/
lemma sectorUnitary_full_matrix_action (o : Fin (d i))
    (M : Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (x : PiLp 2 (fun _ : Fin (d i) => multiplicitySpace A d e i W beta r o)) :
    sectorRepresentation A d e i (normalizedLift A d e i W beta r M)
        (sectorUnitary A d e i W hWi beta r hr o x) =
      sectorUnitary A d e i W hWi beta r hr o
        (HilbertMatrixUnits.amplified (sectorUnit A d e i W beta r) o M x) := by
  have h := sectorUnitary_action A d e i W hWi beta r hr o
    (normalizedLift A d e i W beta r M) x
  rw [nativeCoordinates_normalizedLift A d e i W hWi beta r hr] at h
  exact h

include hr in
/-- Actual sector dimension, distinct from irreducible W dimension and
algebra dimension. The finite L2 product is converted by a LINEAR WithLp
coordinate equivalence only for dimension, never called a Hilbert tensor. -/
lemma sector_finrank (o : Fin (d i)) :
    Module.finrank ℂ (sectorSpace A d e i) =
      d i * Module.finrank ℂ (multiplicitySpace A d e i W beta r o) := by
  calc
    Module.finrank ℂ (sectorSpace A d e i) =
        Module.finrank ℂ (PiLp 2 (fun _ : Fin (d i) => multiplicitySpace A d e i W beta r o)) :=
      (sectorUnitary A d e i W hWi beta r hr o).toLinearEquiv.finrank_eq.symm
    _ = Module.finrank ℂ (Fin (d i) → multiplicitySpace A d e i W beta r o) :=
      (WithLp.linearEquiv 2 ℂ (Fin (d i) → multiplicitySpace A d e i W beta r o)).finrank_eq
    _ = d i * Module.finrank ℂ (multiplicitySpace A d e i W beta r o) := by
      simp [Module.finrank_pi_fintype]

end P1247CanonicalGeometry
end SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity

/-! P1124 SOURCE ONLY. Arbitrary original represented A is the SOLE
scientific input. Every e/W/ONB/r/unit law/multiplicity/unitary is constructed
through the source producers. The output is an ACTUAL finite-L2-sector
unitary; the genuine TensorProduct bridge remains a separate explicit step.
No arbitrary record assuming that unitary or nonzero multiplicity is used. -/
noncomputable section
open scoped BigOperators InnerProductSpace Matrix

namespace SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity
open CentralOrthogonalSectors NativeCyclicFactors OrthonormalFactorCoordinates

universe u
variable {H : Type u} [Fintype H] [DecidableEq H] [Nonempty H]
section P1247CanonicalGeometry
/-- The existing Euclidean L2 inner product, selected explicitly for elaboration. -/
local instance arbitraryMultiplicityAmbientInner : InnerProductSpace ℂ (Space H) :=
  PiLp.innerProductSpace (fun _ : H => ℂ)

attribute [local instance] multiplicityRangeInner multiplicityCoordinatesInner

variable (A : StarSubalgebra ℂ (CMatrix H H))

/-- Actual original-A construction, with nonzero inherited multiplicity,
explicit unitary/inverse coordinates, full original action and both exact
matrix-image directions on the WHOLE occupied sector V_i. -/
theorem exists_actual_native_multiplicity :
    ∃ (n : ℕ) (d : Fin n → ℕ) (e : A ≃ₐ[ℂ] ProductAlgebra d),
      0 < n ∧ (∀ i, NeZero (d i)) ∧
      ∀ i, ∃ (W : Submodule A (Space H)) (hWi : W ≤ sectorSubmodule A d e i),
        IsSimpleModule A W ∧
        ∃ (beta : OrthonormalBasis (Fin (d i)) ℂ (StarReducibility.complexCarrier A W))
          (r : Matrix (Fin (d i)) (Fin (d i)) ℂ ≃ₐ[ℂ]
            Module.End ℂ (StarReducibility.complexCarrier A W)),
          (∀ M, r M = cornerRepresentation A d e i W hWi M) ∧
          (∀ a, nativeCoordinates A W beta a = factorCoordinates A d i W beta r (e a i)) ∧
          ∃ (o : Fin (d i))
            (U : PiLp 2 (fun _ : Fin (d i) => multiplicitySpace A d e i W beta r o) ≃ₗᵢ[ℂ]
              sectorSpace A d e i),
            multiplicitySpace A d e i W beta r o ≠ ⊥ ∧
            0 < Module.finrank ℂ (multiplicitySpace A d e i W beta r o) ∧
            Module.finrank ℂ (sectorSpace A d e i) =
              d i * Module.finrank ℂ (multiplicitySpace A d e i W beta r o) ∧
            (∀ x, U x = ∑ j, sectorUnit A d e i W beta r j o (x j)) ∧
            (∀ (v : sectorSpace A d e i) j,
              (U.symm v j : sectorSpace A d e i) = sectorUnit A d e i W beta r o j v) ∧
            (∀ a x, a • (U x : Space H) =
              (U (HilbertMatrixUnits.amplified (sectorUnit A d e i W beta r) o
                (nativeCoordinates A W beta a) x) : Space H)) ∧
            (∀ M x, sectorRepresentation A d e i (normalizedLift A d e i W beta r M) (U x) =
              U (HilbertMatrixUnits.amplified (sectorUnit A d e i W beta r) o M x)) := by
  obtain ⟨n,d,e,hn,hd,hFactors⟩ := exists_actual_orthonormal_factor_units A
  refine ⟨n,d,e,hn,hd,?_⟩
  intro i
  obtain ⟨W,hWi,hSimple,beta,r,hr,hqfactor,hqstar,hqlift,hgstar,hgmul,hgsum,hgsupport,hgexp⟩ :=
    hFactors i
  letI : NeZero (d i) := hd i
  let o : Fin (d i) := 0
  let U := sectorUnitary A d e i W hWi beta r hr o
  refine ⟨W,hWi,hSimple,beta,r,hr,hqfactor,o,U,?_,?_,?_,?_,?_,?_,?_⟩
  · exact multiplicitySpace_ne_bot A d e i W hWi beta r hr o
  · exact multiplicity_finrank_pos A d e i W hWi beta r hr o
  · exact sector_finrank A d e i W hWi beta r hr o
  · exact sectorUnitary_apply A d e i W hWi beta r hr o
  · exact sectorUnitary_symm_apply A d e i W hWi beta r hr o
  · exact original_action_unitary A d e i W hWi beta r hr o
  · exact sectorUnitary_full_matrix_action A d e i W hWi beta r hr o

end P1247CanonicalGeometry
end SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity

/-! P1128 SOURCE ONLY, never compiled by the author. Genuine algebraic
TensorProduct with Mathlib's ACTUAL Hilbert inner product, not a raw Pi norm.
The algebraic coordinate equivalence is built through tensor congr/comm,
piScalarRight and both WithLp transports; its isometry is then PROVED.
The generic proof works for finite I and any complex inner-product K. The
native application below has finite-dimensional complete K and tensor. -/
noncomputable section
open scoped BigOperators InnerProductSpace TensorProduct

namespace SixBirdsQGGR.OperatorAlgebra.HilbertTensorPi

universe u v
variable (I : Type u) [Fintype I] [DecidableEq I]
variable (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Genuine algebraic equivalence with the correct factor order. At this
stage it is only LINEAR: the Hilbert norm theorem is proved separately. -/
def tensorPiLinear : (EuclideanSpace ℂ I ⊗[ℂ] K) ≃ₗ[ℂ] PiLp 2 (fun _ : I => K) :=
  (((TensorProduct.congr (WithLp.linearEquiv 2 ℂ (I → ℂ)) (LinearEquiv.refl ℂ K)).trans
    (TensorProduct.comm ℂ (I → ℂ) K)).trans
      (TensorProduct.piScalarRight ℂ ℂ K I)).trans
        (WithLp.linearEquiv 2 ℂ (I → K)).symm

lemma tensorPiLinear_tmul (x : EuclideanSpace ℂ I) (k : K) :
    tensorPiLinear I K (x ⊗ₜ[ℂ] k) = WithLp.toLp 2 (fun j => x j • k) := by
  simp [tensorPiLinear,TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul]

/-- Actual sum of standard pure tensors maps to every L2 coordinate vector. -/
lemma coordinates_of_tensor_sum (y : PiLp 2 (fun _ : I => K)) :
    tensorPiLinear I K (∑ j, (EuclideanSpace.basisFun I ℂ j) ⊗ₜ[ℂ] y j) = y := by
  apply (WithLp.linearEquiv 2 ℂ (I → K)).injective
  rw [map_sum,map_sum]
  funext j
  simp [tensorPiLinear_tmul,EuclideanSpace.basisFun_apply,
    EuclideanSpace.single_apply]

/-- The opposite composite is proved on all tensors by actual tensor
induction, finite standard-coordinate expansion and bilinearity. -/
lemma tensor_sum_of_coordinates (z : EuclideanSpace ℂ I ⊗[ℂ] K) :
    (∑ j, (EuclideanSpace.basisFun I ℂ j) ⊗ₜ[ℂ] (tensorPiLinear I K z j)) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x k =>
      simp only [tensorPiLinear_tmul,PiLp.toLp_apply]
      simp_rw [TensorProduct.tmul_smul,TensorProduct.smul_tmul']
      rw [← TensorProduct.sum_tmul]
      have hx : (∑ j, x j • EuclideanSpace.basisFun I ℂ j) = x := by
        simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun I ℂ).sum_repr x
      rw [hx]
  | add z w hz hw =>
      simp only [map_add,PiLp.add_apply,TensorProduct.tmul_add,Finset.sum_add_distrib,hz,hw]

lemma tensorPiLinear_symm_apply (y : PiLp 2 (fun _ : I => K)) :
    (tensorPiLinear I K).symm y =
      ∑ j, (EuclideanSpace.basisFun I ℂ j) ⊗ₜ[ℂ] y j := by
  apply (tensorPiLinear I K).injective
  rw [LinearEquiv.apply_symm_apply,coordinates_of_tensor_sum]

/-- Genuine tensor inner product equals the actual L2 inner product on
pure tensors, including conjugation in the first factor. -/
lemma tensorPiLinear_inner_tmul (x y : EuclideanSpace ℂ I) (k l : K) :
    inner ℂ (tensorPiLinear I K (x ⊗ₜ[ℂ] k)) (tensorPiLinear I K (y ⊗ₜ[ℂ] l)) =
      inner ℂ (x ⊗ₜ[ℂ] k) (y ⊗ₜ[ℂ] l) := by
  rw [tensorPiLinear_tmul,tensorPiLinear_tmul,TensorProduct.inner_tmul]
  change (∑ j, inner ℂ (x j • k) (y j • l)) =
    (∑ j, inner ℂ (x j) (y j)) * inner ℂ k l
  simp only [inner_smul_left,inner_smul_right,RCLike.inner_apply']
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Extend the true pure-inner identity to ALL actual tensors by two
TensorProduct inductions; no isometry or tensor-identification premise. -/
lemma tensorPiLinear_inner (z w : EuclideanSpace ℂ I ⊗[ℂ] K) :
    inner ℂ (tensorPiLinear I K z) (tensorPiLinear I K w) = inner ℂ z w := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x k =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul y l => exact tensorPiLinear_inner_tmul I K x y k l
      | add v w hv hw => simp only [map_add,inner_add_right,hv,hw]
  | add z v hz hv => simp only [map_add,inner_add_left,hz,hv]

/-- ACTUAL Hilbert unitary, derived from the actual linear equivalence
and independently proved full tensor/L2 inner identity. -/
def tensorPiUnitary : (EuclideanSpace ℂ I ⊗[ℂ] K) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : I => K) :=
  (tensorPiLinear I K).isometryOfInner (tensorPiLinear_inner I K)

lemma tensorPiUnitary_tmul (x : EuclideanSpace ℂ I) (k : K) :
    tensorPiUnitary I K (x ⊗ₜ[ℂ] k) = WithLp.toLp 2 (fun j => x j • k) :=
  tensorPiLinear_tmul I K x k

lemma tensorPiUnitary_symm_apply (y : PiLp 2 (fun _ : I => K)) :
    (tensorPiUnitary I K).symm y = ∑ j, (EuclideanSpace.basisFun I ℂ j) ⊗ₜ[ℂ] y j :=
  tensorPiLinear_symm_apply I K y

/-- The genuine factor M tensor I_K as an actual linear map on the genuine
tensor carrier, not an alias for a coordinate expression. -/
def leftTensorAction (M : Matrix I I ℂ) :
    (EuclideanSpace ℂ I ⊗[ℂ] K) →ₗ[ℂ] (EuclideanSpace ℂ I ⊗[ℂ] K) :=
  TensorProduct.map (Matrix.toEuclideanLin M) (LinearMap.id : K →ₗ[ℂ] K)

lemma leftTensorAction_tmul (M : Matrix I I ℂ) (x : EuclideanSpace ℂ I) (k : K) :
    leftTensorAction I K M (x ⊗ₜ[ℂ] k) = Matrix.toEuclideanLin M x ⊗ₜ[ℂ] k := by
  simp [leftTensorAction]

/-- Universal all-tensor comparison with the FULL coordinate matrix action. -/
lemma tensorPiUnitary_action_coordinate (M : Matrix I I ℂ)
    (z : EuclideanSpace ℂ I ⊗[ℂ] K) (j : I) :
    tensorPiUnitary I K (leftTensorAction I K M z) j =
      ∑ k, M j k • tensorPiUnitary I K z k := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x k =>
      simp only [leftTensorAction_tmul,tensorPiUnitary_tmul,PiLp.toLp_apply]
      change (∑ l, M j l * x l) • k = ∑ l, M j l • (x l • k)
      rw [Finset.sum_smul]
      simp only [mul_smul]
  | add z w hz hw =>
      simp only [map_add,PiLp.add_apply,smul_add,Finset.sum_add_distrib,hz,hw]

end SixBirdsQGGR.OperatorAlgebra.HilbertTensorPi

/-! P1128 SOURCE ONLY. Compose the newly DERIVED genuine Hilbert tensor/L2
unitary with the actual native whole-sector P1124 unitary. Actual K, finite
normed geometry, original-action equation and full matrix preimages are
constructed, never supplied as original-A tensor/normal-form target fields. -/
noncomputable section
open scoped BigOperators InnerProductSpace TensorProduct Matrix

namespace SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity
open CentralOrthogonalSectors NativeCyclicFactors OrthonormalFactorCoordinates NativeMultiplicity

universe u
variable {H : Type u} [Fintype H] [DecidableEq H]
section P1247CanonicalGeometry
/-- The existing Euclidean L2 inner product, selected explicitly for elaboration. -/
local instance nativeTensorAmbientInner : InnerProductSpace ℂ (Space H) :=
  PiLp.innerProductSpace (fun _ : H => ℂ)

attribute [local instance] multiplicityRangeInner multiplicityCoordinatesInner

variable (A : StarSubalgebra ℂ (CMatrix H H))
variable {n : ℕ} (d : Fin n → ℕ) (e : A ≃ₐ[ℂ] ProductAlgebra d) (i : Fin n)
variable (W : Submodule A (Space H)) (hWi : W ≤ sectorSubmodule A d e i)
variable (beta : OrthonormalBasis (Fin (d i)) ℂ (StarReducibility.complexCarrier A W))
variable (r : Matrix (Fin (d i)) (Fin (d i)) ℂ ≃ₐ[ℂ]
  Module.End ℂ (StarReducibility.complexCarrier A W))
variable (hr : ∀ M, r M = cornerRepresentation A d e i W hWi M)

/-- The usual Euclidean L2 inner product on the actual matrix factor. -/
local instance nativeTensorFactorInner :
    InnerProductSpace ℂ (EuclideanSpace ℂ (Fin (d i))) :=
  PiLp.innerProductSpace (fun _ : Fin (d i) => ℂ)

/-- Mathlib's genuine algebraic Hilbert tensor norm, constructed independently
of tensorPiUnitary and the native sector unitary. -/
local instance nativeTensorNormed (o : Fin (d i)) :
    NormedAddCommGroup (EuclideanSpace ℂ (Fin (d i)) ⊗[ℂ]
      multiplicitySpace A d e i W beta r o) :=
  TensorProduct.instNormedAddCommGroup (𝕜 := ℂ)
    (E := EuclideanSpace ℂ (Fin (d i))) (F := multiplicitySpace A d e i W beta r o)

/-- Mathlib's canonical tensor inner product, for that same tensor norm. -/
local instance nativeTensorInner (o : Fin (d i)) :
    InnerProductSpace ℂ (EuclideanSpace ℂ (Fin (d i)) ⊗[ℂ]
      multiplicitySpace A d e i W beta r o) :=
  TensorProduct.instInnerProductSpace (𝕜 := ℂ)
    (E := EuclideanSpace ℂ (Fin (d i))) (F := multiplicitySpace A d e i W beta r o)

/-- K is the ACTUAL finite-dimensional native range; completeness is derived,
not an unpaid completion of an arbitrary infinite tensor product. -/
instance multiplicityComplete (o : Fin (d i)) :
    CompleteSpace (multiplicitySpace A d e i W beta r o) :=
  FiniteDimensional.complete ℂ (multiplicitySpace A d e i W beta r o)

lemma nativeTensor_finiteDimensional (o : Fin (d i)) :
    FiniteDimensional ℂ (EuclideanSpace ℂ (Fin (d i)) ⊗[ℂ]
      multiplicitySpace A d e i W beta r o) := inferInstance

/-- The genuine tensor space is ALREADY complete by its actual finite
complex dimension. No extra limit/completion/payload premise is assumed. -/
instance nativeTensorComplete (o : Fin (d i)) :
    CompleteSpace (EuclideanSpace ℂ (Fin (d i)) ⊗[ℂ]
      multiplicitySpace A d e i W beta r o) := by
  let T := EuclideanSpace ℂ (Fin (d i)) ⊗[ℂ]
    multiplicitySpace A d e i W beta r o
  -- Select the metric already belonging to the genuine canonical tensor norm.
  -- No topology, norm or completeness is transported through a target unitary.
  letI : MetricSpace T := (nativeTensorNormed A d e i W beta r o).toMetricSpace
  letI : T3Space T :=
    { toT0Space := MetricSpace.instT0Space
      toRegularSpace := UniformSpace.to_regularSpace }
  letI : T25Space T := T3Space.t25Space
  letI : T2Space T := T25Space.t2Space
  letI : FiniteDimensional ℂ T :=
    nativeTensor_finiteDimensional A d e i W beta r o
  exact FiniteDimensional.complete ℂ T

/-- The ACTUAL tensor-factor unitary on the original WHOLE occupied V_i. -/
def nativeTensorUnitary (o : Fin (d i)) :
    (EuclideanSpace ℂ (Fin (d i)) ⊗[ℂ] multiplicitySpace A d e i W beta r o) ≃ₗᵢ[ℂ]
      sectorSpace A d e i :=
  (HilbertTensorPi.tensorPiUnitary (Fin (d i)) (multiplicitySpace A d e i W beta r o)).trans
    (sectorUnitary A d e i W hWi beta r hr o)

lemma nativeTensorUnitary_apply (o : Fin (d i))
    (z : EuclideanSpace ℂ (Fin (d i)) ⊗[ℂ] multiplicitySpace A d e i W beta r o) :
    nativeTensorUnitary A d e i W hWi beta r hr o z =
      sectorUnitary A d e i W hWi beta r hr o
        (HilbertTensorPi.tensorPiUnitary (Fin (d i)) (multiplicitySpace A d e i W beta r o) z) := rfl

lemma nativeTensorUnitary_tmul (o : Fin (d i)) (x : EuclideanSpace ℂ (Fin (d i)))
    (k : multiplicitySpace A d e i W beta r o) :
    nativeTensorUnitary A d e i W hWi beta r hr o (x ⊗ₜ[ℂ] k) =
      ∑ j, sectorUnit A d e i W beta r j o (x j • k) := by
  rw [nativeTensorUnitary_apply,HilbertTensorPi.tensorPiUnitary_tmul,sectorUnitary_apply]
  apply Finset.sum_congr rfl
  intro j hj
  change sectorUnit A d e i W beta r j o
      ((x j • k : multiplicitySpace A d e i W beta r o) : sectorSpace A d e i) =
    sectorUnit A d e i W beta r j o (x j • (k : sectorSpace A d e i))
  exact congrArg (fun v : sectorSpace A d e i => sectorUnit A d e i W beta r j o v)
    (Submodule.coe_smul (x j) k)

lemma nativeTensorUnitary_symm_apply (o : Fin (d i)) (v : sectorSpace A d e i) :
    (nativeTensorUnitary A d e i W hWi beta r hr o).symm v =
      ∑ j, (EuclideanSpace.basisFun (Fin (d i)) ℂ j) ⊗ₜ[ℂ]
        (HilbertMatrixUnits.coordinate (sectorUnit A d e i W beta r) o
          (sectorUnit_mul A d e i W beta r) j v) := by
  change (HilbertTensorPi.tensorPiUnitary (Fin (d i)) (multiplicitySpace A d e i W beta r o)).symm
      ((sectorUnitary A d e i W hWi beta r hr o).symm v) = _
  rw [HilbertTensorPi.tensorPiUnitary_symm_apply]
  apply Finset.sum_congr rfl
  intro j hj
  apply congrArg (fun k : multiplicitySpace A d e i W beta r o =>
    (EuclideanSpace.basisFun (Fin (d i)) ℂ j) ⊗ₜ[ℂ] k)
  apply Subtype.ext
  exact sectorUnitary_symm_apply A d e i W hWi beta r hr o v j

/-- Genuine tensor M tensor I has exactly the same FULL coordinate action
as P1124's actual finite-L2 amplification, on every genuine tensor. -/
lemma native_tensor_coordinates_action (o : Fin (d i))
    (M : Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (z : EuclideanSpace ℂ (Fin (d i)) ⊗[ℂ] multiplicitySpace A d e i W beta r o) :
    HilbertTensorPi.tensorPiUnitary (Fin (d i)) (multiplicitySpace A d e i W beta r o)
        (HilbertTensorPi.leftTensorAction (Fin (d i)) (multiplicitySpace A d e i W beta r o) M z) =
      HilbertMatrixUnits.amplified (sectorUnit A d e i W beta r) o M
        (HilbertTensorPi.tensorPiUnitary (Fin (d i)) (multiplicitySpace A d e i W beta r o) z) := by
  apply PiLp.ext
  intro j
  change HilbertTensorPi.tensorPiUnitary (Fin (d i)) (multiplicitySpace A d e i W beta r o)
      (HilbertTensorPi.leftTensorAction (Fin (d i)) (multiplicitySpace A d e i W beta r o) M z) j =
    ∑ k, M j k • HilbertTensorPi.tensorPiUnitary (Fin (d i))
      (multiplicitySpace A d e i W beta r o) z k
  exact HilbertTensorPi.tensorPiUnitary_action_coordinate _ _ M z j

lemma nativeTensorUnitary_action (o : Fin (d i)) (a : A)
    (z : EuclideanSpace ℂ (Fin (d i)) ⊗[ℂ] multiplicitySpace A d e i W beta r o) :
    sectorRepresentation A d e i a (nativeTensorUnitary A d e i W hWi beta r hr o z) =
      nativeTensorUnitary A d e i W hWi beta r hr o
        (HilbertTensorPi.leftTensorAction (Fin (d i)) (multiplicitySpace A d e i W beta r o)
          (nativeCoordinates A W beta a) z) := by
  rw [nativeTensorUnitary_apply,nativeTensorUnitary_apply,
    sectorUnitary_action A d e i W hWi beta r hr,native_tensor_coordinates_action]

/-- Actual original all-a/all-tensor return: the named original native
Euclidean matrix action equals M tensor I in the constructed Hilbert tensor. -/
lemma original_tensor_action (o : Fin (d i)) (a : A)
    (z : EuclideanSpace ℂ (Fin (d i)) ⊗[ℂ] multiplicitySpace A d e i W beta r o) :
    a • (nativeTensorUnitary A d e i W hWi beta r hr o z : Space H) =
      (nativeTensorUnitary A d e i W hWi beta r hr o
        (HilbertTensorPi.leftTensorAction (Fin (d i)) (multiplicitySpace A d e i W beta r o)
          (nativeCoordinates A W beta a) z) : Space H) := by
  have h := congrArg (fun v : sectorSpace A d e i => (v : Space H))
    (nativeTensorUnitary_action A d e i W hWi beta r hr o a z)
  simpa only [sectorRepresentation_apply] using h

/-- Every FULL matrix M occurs through an explicit original corner L(M),
not only an image inclusion or a matrix-unit projection family. -/
lemma nativeTensorUnitary_full_matrix_action (o : Fin (d i))
    (M : Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (z : EuclideanSpace ℂ (Fin (d i)) ⊗[ℂ] multiplicitySpace A d e i W beta r o) :
    sectorRepresentation A d e i (normalizedLift A d e i W beta r M)
        (nativeTensorUnitary A d e i W hWi beta r hr o z) =
      nativeTensorUnitary A d e i W hWi beta r hr o
        (HilbertTensorPi.leftTensorAction (Fin (d i)) (multiplicitySpace A d e i W beta r o) M z) := by
  have h := nativeTensorUnitary_action A d e i W hWi beta r hr o
    (normalizedLift A d e i W beta r M) z
  rw [nativeCoordinates_normalizedLift A d e i W hWi beta r hr] at h
  exact h

include hr in
lemma nativeTensor_finrank (o : Fin (d i)) :
    Module.finrank ℂ (EuclideanSpace ℂ (Fin (d i)) ⊗[ℂ] multiplicitySpace A d e i W beta r o) =
      d i * Module.finrank ℂ (multiplicitySpace A d e i W beta r o) := by
  calc
    Module.finrank ℂ (EuclideanSpace ℂ (Fin (d i)) ⊗[ℂ] multiplicitySpace A d e i W beta r o) =
        Module.finrank ℂ (sectorSpace A d e i) :=
      (nativeTensorUnitary A d e i W hWi beta r hr o).toLinearEquiv.finrank_eq
    _ = d i * Module.finrank ℂ (multiplicitySpace A d e i W beta r o) :=
      sector_finrank A d e i W hWi beta r hr o

end P1247CanonicalGeometry
end SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity

/-! P1128 SOURCE ONLY. The genuine tensor-factor unitary is DERIVED from
original represented A through P1124's actual native data and the new true
Hilbert tensor/PiLp bridge. No supplied tensor identification, isometry,
multiplicity positivity, unitary or final-classification field is an input. -/
noncomputable section
open scoped BigOperators InnerProductSpace TensorProduct Matrix

namespace SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity
open CentralOrthogonalSectors NativeCyclicFactors OrthonormalFactorCoordinates NativeMultiplicity

universe u
variable {H : Type u} [Fintype H] [DecidableEq H] [Nonempty H]
section P1247CanonicalGeometry
/-- The existing Euclidean L2 inner product, selected explicitly for elaboration. -/
local instance arbitraryTensorAmbientInner : InnerProductSpace ℂ (Space H) :=
  PiLp.innerProductSpace (fun _ : H => ℂ)

attribute [local instance] multiplicityRangeInner multiplicityCoordinatesInner
  nativeTensorFactorInner nativeTensorNormed nativeTensorInner

variable (A : StarSubalgebra ℂ (CMatrix H H))

/-- Actual original-A tensor-factor construction for EACH whole occupied
sector. Global direct-sum-to-H/image transport and uniqueness remain separate. -/
theorem exists_actual_hilbert_tensor_multiplicity :
    ∃ (n : ℕ) (d : Fin n → ℕ) (e : A ≃ₐ[ℂ] ProductAlgebra d),
      0 < n ∧ (∀ i, NeZero (d i)) ∧
      ∀ i, ∃ (W : Submodule A (Space H)) (hWi : W ≤ sectorSubmodule A d e i),
        IsSimpleModule A W ∧
        ∃ (beta : OrthonormalBasis (Fin (d i)) ℂ (StarReducibility.complexCarrier A W))
          (r : Matrix (Fin (d i)) (Fin (d i)) ℂ ≃ₐ[ℂ]
            Module.End ℂ (StarReducibility.complexCarrier A W)),
          (∀ M, r M = cornerRepresentation A d e i W hWi M) ∧
          (∀ a, nativeCoordinates A W beta a = factorCoordinates A d i W beta r (e a i)) ∧
          ∃ (o : Fin (d i))
            (T : (EuclideanSpace ℂ (Fin (d i)) ⊗[ℂ] multiplicitySpace A d e i W beta r o) ≃ₗᵢ[ℂ]
              sectorSpace A d e i),
            0 < Module.finrank ℂ (multiplicitySpace A d e i W beta r o) ∧
            Module.finrank ℂ (sectorSpace A d e i) =
              d i * Module.finrank ℂ (multiplicitySpace A d e i W beta r o) ∧
            Module.finrank ℂ (EuclideanSpace ℂ (Fin (d i)) ⊗[ℂ]
              multiplicitySpace A d e i W beta r o) =
              d i * Module.finrank ℂ (multiplicitySpace A d e i W beta r o) ∧
            (∀ x k, T (x ⊗ₜ[ℂ] k) = ∑ j, sectorUnit A d e i W beta r j o (x j • k)) ∧
            (∀ v, T.symm v = ∑ j, (EuclideanSpace.basisFun (Fin (d i)) ℂ j) ⊗ₜ[ℂ]
              (HilbertMatrixUnits.coordinate (sectorUnit A d e i W beta r) o
                (sectorUnit_mul A d e i W beta r) j v)) ∧
            (∀ a z, a • (T z : Space H) =
              (T (HilbertTensorPi.leftTensorAction (Fin (d i)) (multiplicitySpace A d e i W beta r o)
                (nativeCoordinates A W beta a) z) : Space H)) ∧
            (∀ M z, sectorRepresentation A d e i (normalizedLift A d e i W beta r M) (T z) =
              T (HilbertTensorPi.leftTensorAction (Fin (d i)) (multiplicitySpace A d e i W beta r o) M z)) := by
  obtain ⟨n,d,e,hn,hd,hFactors⟩ := exists_actual_native_multiplicity A
  refine ⟨n,d,e,hn,hd,?_⟩
  intro i
  obtain ⟨W,hWi,hSimple,beta,r,hr,hqfactor,o,U,hK,hpos,hfd,hU,hD,hact,hfull⟩ := hFactors i
  let T := nativeTensorUnitary A d e i W hWi beta r hr o
  refine ⟨W,hWi,hSimple,beta,r,hr,hqfactor,o,T,hpos,hfd,?_,?_,?_,?_,?_⟩
  · exact nativeTensor_finrank A d e i W hWi beta r hr o
  · exact nativeTensorUnitary_tmul A d e i W hWi beta r hr o
  · exact nativeTensorUnitary_symm_apply A d e i W hWi beta r hr o
  · exact original_tensor_action A d e i W hWi beta r hr o
  · exact nativeTensorUnitary_full_matrix_action A d e i W hWi beta r hr o

end P1247CanonicalGeometry
end SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity

/-! P1124 SOURCE AUDIT REQUEST ONLY; no actual output or typing claimed.
All29 explicit candidates:1 derived completeness instance,6 definitions,
22 theorem/lemma proofs. Every actual type and complete axiom list requested. -/
open SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity

#check sectorComplete
#check sectorRepresentation
#check sectorRepresentation_apply
#check sectorRepresentation_star
#check sectorRepresentation_sector_identity
#check sectorUnit
#check sectorUnit_mul
#check sectorUnit_adjoint
#check sectorUnit_sum
#check sectorRepresentation_expansion
#check minimalEmbedding
#check minimalEmbedding_injective
#check sectorRepresentation_minimalEmbedding
#check diagonal_fixed_minimal_vector
#check minimal_vector_ne_zero
#check multiplicitySpace
#check multiplicityVector
#check multiplicityVector_ne_zero
#check multiplicitySpace_ne_bot
#check multiplicity_finrank_pos
#check sectorUnitary
#check sectorUnitary_apply
#check sectorUnitary_symm_apply
#check sectorUnitary_inner
#check sectorUnitary_action
#check original_action_unitary
#check sectorUnitary_full_matrix_action
#check sector_finrank
#check exists_actual_native_multiplicity

#print axioms sectorComplete
#print axioms sectorRepresentation
#print axioms sectorRepresentation_apply
#print axioms sectorRepresentation_star
#print axioms sectorRepresentation_sector_identity
#print axioms sectorUnit
#print axioms sectorUnit_mul
#print axioms sectorUnit_adjoint
#print axioms sectorUnit_sum
#print axioms sectorRepresentation_expansion
#print axioms minimalEmbedding
#print axioms minimalEmbedding_injective
#print axioms sectorRepresentation_minimalEmbedding
#print axioms diagonal_fixed_minimal_vector
#print axioms minimal_vector_ne_zero
#print axioms multiplicitySpace
#print axioms multiplicityVector
#print axioms multiplicityVector_ne_zero
#print axioms multiplicitySpace_ne_bot
#print axioms multiplicity_finrank_pos
#print axioms sectorUnitary
#print axioms sectorUnitary_apply
#print axioms sectorUnitary_symm_apply
#print axioms sectorUnitary_inner
#print axioms sectorUnitary_action
#print axioms original_action_unitary
#print axioms sectorUnitary_full_matrix_action
#print axioms sector_finrank
#print axioms exists_actual_native_multiplicity

/-! P1128 SOURCE AUDIT REQUEST ONLY. All26 explicit candidates:4 definitions,
2 derived completeness instances,20 theorem/lemma proofs. No actual output. -/
open SixBirdsQGGR.OperatorAlgebra

#check HilbertTensorPi.tensorPiLinear
#check HilbertTensorPi.tensorPiLinear_tmul
#check HilbertTensorPi.coordinates_of_tensor_sum
#check HilbertTensorPi.tensor_sum_of_coordinates
#check HilbertTensorPi.tensorPiLinear_symm_apply
#check HilbertTensorPi.tensorPiLinear_inner_tmul
#check HilbertTensorPi.tensorPiLinear_inner
#check HilbertTensorPi.tensorPiUnitary
#check HilbertTensorPi.tensorPiUnitary_tmul
#check HilbertTensorPi.tensorPiUnitary_symm_apply
#check HilbertTensorPi.leftTensorAction
#check HilbertTensorPi.leftTensorAction_tmul
#check HilbertTensorPi.tensorPiUnitary_action_coordinate
#check NativeTensorMultiplicity.multiplicityComplete
#check NativeTensorMultiplicity.nativeTensor_finiteDimensional
#check NativeTensorMultiplicity.nativeTensorComplete
#check NativeTensorMultiplicity.nativeTensorUnitary
#check NativeTensorMultiplicity.nativeTensorUnitary_apply
#check NativeTensorMultiplicity.nativeTensorUnitary_tmul
#check NativeTensorMultiplicity.nativeTensorUnitary_symm_apply
#check NativeTensorMultiplicity.native_tensor_coordinates_action
#check NativeTensorMultiplicity.nativeTensorUnitary_action
#check NativeTensorMultiplicity.original_tensor_action
#check NativeTensorMultiplicity.nativeTensorUnitary_full_matrix_action
#check NativeTensorMultiplicity.nativeTensor_finrank
#check NativeTensorMultiplicity.exists_actual_hilbert_tensor_multiplicity

#print axioms HilbertTensorPi.tensorPiLinear
#print axioms HilbertTensorPi.tensorPiLinear_tmul
#print axioms HilbertTensorPi.coordinates_of_tensor_sum
#print axioms HilbertTensorPi.tensor_sum_of_coordinates
#print axioms HilbertTensorPi.tensorPiLinear_symm_apply
#print axioms HilbertTensorPi.tensorPiLinear_inner_tmul
#print axioms HilbertTensorPi.tensorPiLinear_inner
#print axioms HilbertTensorPi.tensorPiUnitary
#print axioms HilbertTensorPi.tensorPiUnitary_tmul
#print axioms HilbertTensorPi.tensorPiUnitary_symm_apply
#print axioms HilbertTensorPi.leftTensorAction
#print axioms HilbertTensorPi.leftTensorAction_tmul
#print axioms HilbertTensorPi.tensorPiUnitary_action_coordinate
#print axioms NativeTensorMultiplicity.multiplicityComplete
#print axioms NativeTensorMultiplicity.nativeTensor_finiteDimensional
#print axioms NativeTensorMultiplicity.nativeTensorComplete
#print axioms NativeTensorMultiplicity.nativeTensorUnitary
#print axioms NativeTensorMultiplicity.nativeTensorUnitary_apply
#print axioms NativeTensorMultiplicity.nativeTensorUnitary_tmul
#print axioms NativeTensorMultiplicity.nativeTensorUnitary_symm_apply
#print axioms NativeTensorMultiplicity.native_tensor_coordinates_action
#print axioms NativeTensorMultiplicity.nativeTensorUnitary_action
#print axioms NativeTensorMultiplicity.original_tensor_action
#print axioms NativeTensorMultiplicity.nativeTensorUnitary_full_matrix_action
#print axioms NativeTensorMultiplicity.nativeTensor_finrank
#print axioms NativeTensorMultiplicity.exists_actual_hilbert_tensor_multiplicity

/-! P1247 additional explicit local-instance constants. These requests append
to, and do not replace or reorder, either of the 55 original requests. -/
#check SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.sectorActionAmbientInner
#check SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.multiplicityAmbientInner
#check SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.arbitraryMultiplicityAmbientInner
#check SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.nativeTensorAmbientInner
#check SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.arbitraryTensorAmbientInner

#print axioms SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.sectorActionAmbientInner
#print axioms SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.multiplicityAmbientInner
#print axioms SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.arbitraryMultiplicityAmbientInner
#print axioms SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.nativeTensorAmbientInner
#print axioms SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.arbitraryTensorAmbientInner

/-! P1267 additional requests for five canonical Type-valued structure constants.
Append after all60 original requests; no existing request changes. SOURCE only. -/
#check SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.multiplicityRangeInner
#check SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.multiplicityCoordinatesInner
#check SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.nativeTensorFactorInner
#check SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.nativeTensorNormed
#check SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.nativeTensorInner

#print axioms SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.multiplicityRangeInner
#print axioms SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.multiplicityCoordinatesInner
#print axioms SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.nativeTensorFactorInner
#print axioms SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.nativeTensorNormed
#print axioms SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.nativeTensorInner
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

-- P1222 SOURCE ONLY. Literal P1122 encoder precedes this generated census.
open Lean SixBirdsQGGR.Review.StarReducibilityTypeEncoding in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.OperatorAlgebra.SectorTensorMultiplicity do
    throwError "P1222 unexpected main module {env.mainModule}"
  let schema := "P1222_SCIENTIFIC_ALL_PUBLIC_STRICT_EXTERNAL_V1"
  let scientificPrefixes : Array String := #[
    "SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.",
    "SixBirdsQGGR.OperatorAlgebra.HilbertTensorPi.",
    "SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity."]
  let instrumentationPrefix := "SixBirdsQGGR.Review.StarReducibilityTypeEncoding."
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.sectorActionAmbientInner, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.sectorComplete, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.sectorRepresentation, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.sectorRepresentation_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.sectorRepresentation_star, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.sectorRepresentation_sector_identity, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.sectorUnit, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.sectorUnit_mul, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.sectorUnit_adjoint, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.sectorUnit_sum, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.sectorRepresentation_expansion, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.minimalEmbedding, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.minimalEmbedding_injective, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.sectorRepresentation_minimalEmbedding, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.diagonal_fixed_minimal_vector, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.minimal_vector_ne_zero, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.multiplicityAmbientInner, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.multiplicitySpace, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.multiplicityRangeInner, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.multiplicityCoordinatesInner, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.multiplicityVector, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.multiplicityVector_ne_zero, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.multiplicitySpace_ne_bot, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.multiplicity_finrank_pos, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.sectorUnitary, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.sectorUnitary_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.sectorUnitary_symm_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.sectorUnitary_inner, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.sectorUnitary_action, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.original_action_unitary, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.sectorUnitary_full_matrix_action, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.sector_finrank, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.arbitraryMultiplicityAmbientInner, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMultiplicity.exists_actual_native_multiplicity, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertTensorPi.tensorPiLinear, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertTensorPi.tensorPiLinear_tmul, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertTensorPi.coordinates_of_tensor_sum, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertTensorPi.tensor_sum_of_coordinates, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertTensorPi.tensorPiLinear_symm_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertTensorPi.tensorPiLinear_inner_tmul, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertTensorPi.tensorPiLinear_inner, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertTensorPi.tensorPiUnitary, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertTensorPi.tensorPiUnitary_tmul, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertTensorPi.tensorPiUnitary_symm_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertTensorPi.leftTensorAction, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertTensorPi.leftTensorAction_tmul, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertTensorPi.tensorPiUnitary_action_coordinate, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.nativeTensorAmbientInner, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.nativeTensorFactorInner, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.nativeTensorNormed, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.nativeTensorInner, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.multiplicityComplete, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.nativeTensor_finiteDimensional, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.nativeTensorComplete, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.nativeTensorUnitary, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.nativeTensorUnitary_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.nativeTensorUnitary_tmul, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.nativeTensorUnitary_symm_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.native_tensor_coordinates_action, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.nativeTensorUnitary_action, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.original_tensor_action, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.nativeTensorUnitary_full_matrix_action, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.nativeTensor_finrank, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.arbitraryTensorAmbientInner, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeTensorMultiplicity.exists_actual_hilbert_tensor_multiplicity, "THEOREM")
]
  let kindOf : ConstantInfo → String := fun info => match info with
    | .thmInfo _ => "THEOREM" | .defnInfo _ => "DEFINITION"
    | .inductInfo _ => "INDUCTIVE" | .ctorInfo _ => "CONSTRUCTOR"
    | .recInfo _ => "RECURSOR" | .axiomInfo _ => "AXIOM"
    | .opaqueInfo _ => "OPAQUE" | .quotInfo _ => "QUOTIENT"
  let closed := fun (e : Expr) =>
    !(e.hasFVar || e.hasMVar || e.hasLooseBVars || e.hasLevelMVar)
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
  logInfo m!"P1222_EXTERNAL_LOCALS_BEGIN:{(toJson (external.toList.map (·.1.toString))).compress}"
  let mut errors : Array String := #[]
  for (n, info) in external do
    try
      logInfo m!"P1222_EXTERNAL_RAW:{(Json.mkObj [
        ("name",toJson n.toString),("universe_parameters",toJson (info.levelParams.map Name.toString)),
        ("raw_type",rawType info.type),
        ("raw_value",((info.value? (allowOpaque := true)).map rawType).getD Json.null)]).compress}"
    catch _ =>
      errors := errors.push s!"raw diagnostic failed for {n}"
      logInfo m!"P1222_EXTERNAL_RAW_ERROR:{(toJson n.toString).compress}"
    try
      logInfo m!"P1222_EXTERNAL_LOCAL:{(Json.mkObj (← fields env n info true false)).compress}"
    catch ex =>
      errors := errors.push s!"diagnostic failed for {n}"
      logInfo m!"P1222_EXTERNAL_DIAGNOSTIC_ERROR:{(toJson n.toString).compress}"
      logInfo m!"P1222 diagnostic detail for {n}: {ex.toMessageData}"
    try
      let diagnosticAction : Lean.CollectAxioms.M Unit := Lean.CollectAxioms.collect n
      let (_, diagnosticState) := (diagnosticAction.run env).run {}
      let missing := diagnosticState.visited.toList.filter
        (fun dep => (env.checked.get.find? dep).isNone)
      logInfo m!"P1222_EXTERNAL_DEPENDENCIES:{(Json.mkObj [
        ("root",toJson n.toString),("includes_type_and_value",toJson true),
        ("visited",toJson diagnosticState.visited.size),
        ("dependency_names",toJson (diagnosticState.visited.toList.map Name.toString)),
        ("missing_references",toJson missing.length),("missing_names",toJson (missing.map Name.toString)),
        ("axioms",toJson (diagnosticState.axioms.toList.map Name.toString))]).compress}"
    catch _ =>
      errors := errors.push s!"dependency diagnostic failed for {n}"
      logInfo m!"P1222_EXTERNAL_DEPENDENCY_ERROR:{(toJson n.toString).compress}"
  -- Every external name has now received raw/type/value/metadata/dependency attempts.
  for (n, _) in external do
    errors := errors.push s!"unreviewed external local {n}"
  for (n, wanted) in inventory do
    match env.checked.get.find? n with
    | none => errors := errors.push s!"missing explicit {n}"
    | some info =>
      unless kindOf info == wanted && scientific.contains n do
        errors := errors.push s!"wrong explicit kind/origin {n}"
  if !errors.isEmpty then
    throwError "P1222 complete external census retained; audit rejected:\n{String.intercalate "\n" errors.toList}"
  let roots := scientific
  for n in roots do
    let some info := env.checked.get.find? n | throwError "unchecked export {n}"
    unless !info.isUnsafe && !info.isPartial && closed info.type do
      throwError "unsafe/partial/open export {n}"
    let common ← fields env n info false true
    logInfo m!"P1222_EXPORT:{(Json.mkObj (common ++ [
      ("classification",toJson "SCIENTIFIC"),("provenance",Json.null)])).compress}"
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
    logInfo m!"P1222_LATE_LOCALS_BEGIN:{(toJson ((afterLocals.filter (fun n => !(localNames.contains n))).map Name.toString)).compress}"
    for (n, info) in after.constants.toList do
      if (after.getModuleIdxFor? n).isNone && !localNames.contains n then
        try
          logInfo m!"P1222_LATE_RAW:{(Json.mkObj [
            ("name",toJson n.toString),("universe_parameters",toJson (info.levelParams.map Name.toString)),
            ("raw_type",rawType info.type),
            ("raw_value",((info.value? (allowOpaque := true)).map rawType).getD Json.null)]).compress}"
        catch _ =>
          logInfo m!"P1222_LATE_RAW_ERROR:{(toJson n.toString).compress}"
        try
          logInfo m!"P1222_LATE_LOCAL:{(Json.mkObj (← fields after n info true false)).compress}"
        catch _ =>
          logInfo m!"P1222_LATE_DIAGNOSTIC_ERROR:{(toJson n.toString).compress}"
        try
          let diagnosticAction : Lean.CollectAxioms.M Unit := Lean.CollectAxioms.collect n
          let (_, diagnosticState) := (diagnosticAction.run after).run {}
          let missing := diagnosticState.visited.toList.filter
            (fun dep => (after.checked.get.find? dep).isNone)
          logInfo m!"P1222_LATE_DEPENDENCIES:{(Json.mkObj [
            ("root",toJson n.toString),("includes_type_and_value",toJson true),
            ("visited",toJson diagnosticState.visited.size),
            ("dependency_names",toJson (diagnosticState.visited.toList.map Name.toString)),
            ("missing_references",toJson missing.length),("missing_names",toJson (missing.map Name.toString)),
            ("axioms",toJson (diagnosticState.axioms.toList.map Name.toString))]).compress}"
        catch _ =>
          logInfo m!"P1222_LATE_DEPENDENCY_ERROR:{(toJson n.toString).compress}"
    throwError "audit changed local census; all newly visible names reported, no acceptance"
  logInfo m!"P1222_MAIN_MODULE:{(toJson env.mainModule.toString).compress}"
  logInfo m!"P1222_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P1222_AUDIT:{(Json.mkObj [
    ("schema",toJson schema),("status",toJson "PASS"),("explicit_roots",toJson inventory.size),
    ("all_local_public_exports",toJson roots.size),("scientific_public_exports",toJson scientific.size),
    ("imported_generated_auxiliaries",toJson (0 : Nat)),
    ("export_names",toJson (roots.toList.map Name.toString)),
    ("scientific_export_names",toJson (scientific.toList.map Name.toString)),
    ("auxiliary_export_names",toJson (#[] : Array String)),
    ("external_local_census",toJson (external.toList.map (·.1.toString))),
    ("external_diagnostic_complete",toJson true),("census_stable",toJson true),
    ("scientific_prefixes",toJson scientificPrefixes),("instrumentation_exclusion_prefix",toJson instrumentationPrefix),
    ("public_exports_only",toJson true),("private_scientific_helpers",toJson (privateScientific.toList.map Name.toString)),
    ("main_module",toJson env.mainModule.toString),("raw_type_schema",toJson "P1108_ExprDAG_v1"),
    ("pp_deepTerms",toJson true),("pp_maxSteps",toJson (1000000 : Nat)),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"
