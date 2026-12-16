import Lean.Util.CollectAxioms
import SixBirdsQGGR.OperatorAlgebra.SectorTensorMultiplicity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Tactic.Choose

/-! P1132 SOURCE ONLY. Original Euclidean carrier and ONE common algebraic
sector decomposition. The genuine finite L2 orthogonal sum is constructed
from P1087's DERIVED internal/orthogonal family, with actual sum/projection
inverse equations. No supplied whole-H unitary or decomposition record. -/
noncomputable section
open scoped BigOperators InnerProductSpace

namespace SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm
open CentralOrthogonalSectors

universe u
variable {H : Type u} [Fintype H] [DecidableEq H]
section P1320CanonicalSectorSum
/-- The original Euclidean L2 inner product, selected before sum assembly. -/
local instance sectorSumAmbientInner : InnerProductSpace ℂ (Space H) :=
  PiLp.innerProductSpace (fun _ : H => ℂ)

variable (A : StarSubalgebra ℂ (CMatrix H H))
variable {n : ℕ} (d : Fin n → ℕ) (e : A ≃ₐ[ℂ] ProductAlgebra d)

/-- Each actual sector has its original inherited subspace inner product. -/
local instance sectorSumFactorInner :
    ∀ i : Fin n, InnerProductSpace ℂ (sectorSpace A d e i) :=
  fun i => Submodule.innerProductSpace (sectorSpace A d e i)

/-- Actual finite L2 coordinates, independent of the target sum unitary. -/
local instance sectorSumCoordinatesInner :
    InnerProductSpace ℂ (PiLp 2 (fun i => sectorSpace A d e i)) :=
  PiLp.innerProductSpace (fun i => sectorSpace A d e i)

/-- Actual original-vector projection coordinates, with range witnesses. -/
def sectorCoordinates (x : Space H) : PiLp 2 (fun i => sectorSpace A d e i) :=
  WithLp.toLp 2 (fun i => ⟨sectorIdempotent A d e i • x,sector_action_mem A d e i x⟩)

/-- True L2 orthogonal sum unitary from the ACTUAL native sectors to H.
Both applicability hypotheses are the independently DERIVED P1087 theorems. -/
def sectorSumUnitary : PiLp 2 (fun i => sectorSpace A d e i) ≃ₗᵢ[ℂ] Space H :=
  ((sector_internal A d e).isometryL2OfOrthogonalFamily (sectorOrthogonalFamily A d e)).symm

lemma sectorSumUnitary_apply (v : PiLp 2 (fun i => sectorSpace A d e i)) :
    sectorSumUnitary A d e v = ∑ i, (v i : Space H) :=
  DirectSum.IsInternal.isometryL2OfOrthogonalFamily_symm_apply _ _ v

/-- Native first inverse composite, on EVERY original vector. -/
lemma sectorSum_coordinates (x : Space H) :
    sectorSumUnitary A d e (sectorCoordinates A d e x) = x := by
  rw [sectorSumUnitary_apply]
  exact sector_reconstruction A d e x

lemma projection_on_sector (i j : Fin n) (v : sectorSpace A d e j) :
    sectorIdempotent A d e i • (v : Space H) = if i = j then (v : Space H) else 0 := by
  by_cases h : i = j
  · subst j
    simpa using sector_action_fixed A d e i v v.property
  · rw [if_neg h,← sector_action_fixed A d e j v v.property,← mul_smul,
      sectorIdempotent_mul_zero A d e i j h,zero_smul]

/-- Native opposite composite, retaining every component and actual range
subtype. Proved from all cross-products, not a dimension count. -/
lemma sectorCoordinates_sum (v : PiLp 2 (fun i => sectorSpace A d e i)) :
    sectorCoordinates A d e (sectorSumUnitary A d e v) = v := by
  rw [sectorSumUnitary_apply]
  apply PiLp.ext
  intro i
  apply Subtype.ext
  change sectorIdempotent A d e i • (∑ j, (v j : Space H)) = (v i : Space H)
  rw [Finset.smul_sum,Finset.sum_eq_single i]
  · exact sector_action_fixed A d e i (v i) (v i).property
  · intro j hj hji
    rw [projection_on_sector]
    exact if_neg (Ne.symm hji)
  · simp

lemma sectorSumUnitary_symm_apply (x : Space H) :
    (sectorSumUnitary A d e).symm x = sectorCoordinates A d e x := by
  apply (sectorSumUnitary A d e).injective
  rw [LinearIsometryEquiv.apply_symm_apply,sectorSum_coordinates]

/-- Actual L2 inner preservation of the already constructed native sum.
Its isometry comes from the derived internal orthogonal family above. -/
lemma sectorSumUnitary_inner (v w : PiLp 2 (fun i => sectorSpace A d e i)) :
    inner ℂ (sectorSumUnitary A d e v) (sectorSumUnitary A d e w) = inner ℂ v w :=
  (sectorSumUnitary A d e).inner_map_map v w

end P1320CanonicalSectorSum
end SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm

/-! P1132 SOURCE ONLY. ONE n,d,e controls every chosen sector datum.
All global tensor/block objects use that same family once; original-A
applicability is constructed in the final wrapper, never assumed as a record
of whole-H unitary/image/star-classification fields. -/
noncomputable section
open scoped BigOperators InnerProductSpace TensorProduct Matrix

namespace SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm
open CentralOrthogonalSectors NativeCyclicFactors OrthonormalFactorCoordinates
open NativeMultiplicity NativeTensorMultiplicity

universe u
variable {H : Type u} [Fintype H] [DecidableEq H]
section P1320CanonicalGeometry
/-- The original Euclidean L2 inner product; no extra geometry premise. -/
local instance globalTensorAmbientInner : InnerProductSpace ℂ (Space H) :=
  PiLp.innerProductSpace (fun _ : H => ℂ)

variable (A : StarSubalgebra ℂ (CMatrix H H))
variable {n : ℕ} (d : Fin n → ℕ) (e : A ≃ₐ[ℂ] ProductAlgebra d)
variable (W : ∀ i : Fin n, Submodule A (Space H))
variable (hWi : ∀ i, W i ≤ sectorSubmodule A d e i)
variable (beta : ∀ i, OrthonormalBasis (Fin (d i)) ℂ (StarReducibility.complexCarrier A (W i)))
variable (r : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ ≃ₐ[ℂ]
  Module.End ℂ (StarReducibility.complexCarrier A (W i)))
variable (hr : ∀ i M, r i M = cornerRepresentation A d e i (W i) (hWi i) M)
variable (o : ∀ i, Fin (d i))

abbrev Fiber (i : Fin n) := multiplicitySpace A d e i (W i) (beta i) (r i) (o i)
abbrev TensorSector (i : Fin n) := EuclideanSpace ℂ (Fin (d i)) ⊗[ℂ] Fiber A d e W beta r o i
abbrev TensorSum := PiLp 2 (TensorSector A d e W beta r o)

/-- The actual native range carries its inherited subspace norm. -/
local instance tensorFiberNormed :
    ∀ i : Fin n, NormedAddCommGroup (Fiber A d e W beta r o i) :=
  fun i => Submodule.normedAddCommGroup (Fiber A d e W beta r o i)

/-- Its inherited inner product is the accepted parent's canonical one. -/
local instance tensorFiberInner :
    ∀ i : Fin n, InnerProductSpace ℂ (Fiber A d e W beta r o i) :=
  fun i => multiplicityRangeInner A d e i (W i) (beta i) (r i) (o i)

/-- Genuine Hilbert tensor norm, selected before any global target unitary. -/
local instance tensorSectorNormed :
    ∀ i : Fin n, NormedAddCommGroup (TensorSector A d e W beta r o i) :=
  fun i => nativeTensorNormed A d e i (W i) (beta i) (r i) (o i)

/-- Genuine canonical tensor inner product for that same tensor norm. -/
local instance tensorSectorInner :
    ∀ i : Fin n, InnerProductSpace ℂ (TensorSector A d e W beta r o i) :=
  fun i => nativeTensorInner A d e i (W i) (beta i) (r i) (o i)

/-- Canonical L2 sum norm, with the native tensor factors above. -/
local instance tensorSumNormed : NormedAddCommGroup (TensorSum A d e W beta r o) :=
  PiLp.normedAddCommGroup 2 (TensorSector A d e W beta r o)

/-- Canonical L2 inner sum, independent of the desired global isometry. -/
local instance tensorSumInner : InnerProductSpace ℂ (TensorSum A d e W beta r o) :=
  PiLp.innerProductSpace (TensorSector A d e W beta r o)

/-- Compatible multiplicities are intrinsic dimensions of this ONE actual
family of native ranges; no independent numerical sector dimensions chosen. -/
def multiplicityDimensions (i : Fin n) : ℕ := Module.finrank ℂ (Fiber A d e W beta r o i)

instance tensorSumFinite : FiniteDimensional ℂ (TensorSum A d e W beta r o) := by
  exact FiniteDimensional.of_injective
    (WithLp.linearEquiv 2 ℂ (∀ i, TensorSector A d e W beta r o i)).toLinearMap
    (WithLp.linearEquiv 2 ℂ (∀ i, TensorSector A d e W beta r o i)).injective

instance tensorSumComplete : CompleteSpace (TensorSum A d e W beta r o) := by
  letI : ∀ i : Fin n, CompleteSpace (TensorSector A d e W beta r o i) :=
    fun i => nativeTensorComplete A d e i (W i) (beta i) (r i) (o i)
  exact PiLp.completeSpace 2 (TensorSector A d e W beta r o)

/-- Each factor unitary is the actual constructed P1128 native unitary,
using its own proved data from the SAME e. No arbitrary local isometry input. -/
def tensorSectorUnitary (i : Fin n) : TensorSector A d e W beta r o i ≃ₗᵢ[ℂ] sectorSpace A d e i :=
  nativeTensorUnitary A d e i (W i) (hWi i) (beta i) (r i) (hr i) (o i)

/-- Coherent genuine finite-L2 orthosum of actual tensor sectors to the
ORIGINAL Euclidean H, not raw Pi or a separately selected block carrier. -/
def globalTensorUnitary : TensorSum A d e W beta r o ≃ₗᵢ[ℂ] Space H :=
  (LinearIsometryEquiv.piLpCongrRight 2 (tensorSectorUnitary A d e W hWi beta r hr o)).trans
    (sectorSumUnitary A d e)

lemma globalTensorUnitary_apply (z : TensorSum A d e W beta r o) :
    globalTensorUnitary A d e W hWi beta r hr o z =
      ∑ i, (tensorSectorUnitary A d e W hWi beta r hr o i (z i) : Space H) := by
  change sectorSumUnitary A d e
    (LinearIsometryEquiv.piLpCongrRight 2 (tensorSectorUnitary A d e W hWi beta r hr o) z) = _
  rw [sectorSumUnitary_apply]
  simp only [LinearIsometryEquiv.piLpCongrRight_apply,PiLp.toLp_apply]

lemma globalTensorUnitary_symm_apply (x : Space H) (i : Fin n) :
    (globalTensorUnitary A d e W hWi beta r hr o).symm x i =
      (tensorSectorUnitary A d e W hWi beta r hr o i).symm
        ⟨sectorIdempotent A d e i • x,sector_action_mem A d e i x⟩ := by
  change ((LinearIsometryEquiv.piLpCongrRight 2 (tensorSectorUnitary A d e W hWi beta r hr o)).symm
    ((sectorSumUnitary A d e).symm x)) i = _
  rw [sectorSumUnitary_symm_apply,LinearIsometryEquiv.piLpCongrRight_symm,
    LinearIsometryEquiv.piLpCongrRight_apply]
  simp only [PiLp.toLp_apply,sectorCoordinates]

lemma globalTensorUnitary_inner (z w : TensorSum A d e W beta r o) :
    inner ℂ (globalTensorUnitary A d e W hWi beta r hr o z)
      (globalTensorUnitary A d e W hWi beta r hr o w) = inner ℂ z w :=
  (globalTensorUnitary A d e W hWi beta r hr o).inner_map_map z w

lemma global_tensor_left_inverse (z : TensorSum A d e W beta r o) :
    (globalTensorUnitary A d e W hWi beta r hr o).symm
      (globalTensorUnitary A d e W hWi beta r hr o z) = z :=
  (globalTensorUnitary A d e W hWi beta r hr o).symm_apply_apply z

lemma global_tensor_right_inverse (x : Space H) :
    globalTensorUnitary A d e W hWi beta r hr o
      ((globalTensorUnitary A d e W hWi beta r hr o).symm x) = x :=
  (globalTensorUnitary A d e W hWi beta r hr o).apply_symm_apply x

/-- Corrected GLOBAL readout, using the SAME e and every native ONB factor
coordinate equivalence once. Old e is not declared to preserve star. -/
def globalReadout : A ≃ₐ[ℂ] ProductAlgebra d :=
  e.trans (AlgEquiv.piCongrRight (fun i => factorCoordinates A d i (W i) (beta i) (r i)))

lemma globalReadout_component (a : A) (i : Fin n) :
    globalReadout A d e W beta r a i = factorCoordinates A d i (W i) (beta i) (r i) (e a i) := rfl

include hr in
lemma globalReadout_native (a : A) (i : Fin n) :
    globalReadout A d e W beta r a i = nativeCoordinates A (W i) (beta i) a := by
  rw [globalReadout_component]
  exact (nativeCoordinates_factorization A d e i (W i) (hWi i) (beta i) (r i) (hr i) a).symm

include hr in
lemma globalReadout_star (a : A) :
    globalReadout A d e W beta r (star a) = star (globalReadout A d e W beta r a) := by
  funext i
  change globalReadout A d e W beta r (star a) i = (globalReadout A d e W beta r a i)ᴴ
  rw [globalReadout_native A d e W hWi beta r hr,
    globalReadout_native A d e W hWi beta r hr,nativeCoordinates_star]

/-- Star preservation is a DERIVED theorem before it is packaged here;
no star-classification equivalence is an original-A premise. -/
def globalStarReadout : A ≃⋆ₐ[ℂ] ProductAlgebra d :=
  StarAlgEquiv.ofAlgEquiv (globalReadout A d e W beta r) (globalReadout_star A d e W hWi beta r hr)

/-- Independent genuine block tensor action, built from actual M_i tensor I
on every tensor sector, not defined by conjugating the original action. -/
def blockTensorAction (M : ProductAlgebra d) : Module.End ℂ (TensorSum A d e W beta r o) where
  toFun z := WithLp.toLp 2 (fun i =>
    HilbertTensorPi.leftTensorAction (Fin (d i)) (Fiber A d e W beta r o i) (M i) (z i))
  map_add' z w := by
    apply PiLp.ext
    intro i
    exact map_add _ _ _
  map_smul' c z := by
    apply PiLp.ext
    intro i
    let L : Module.End ℂ (TensorSector A d e W beta r o i) :=
      HilbertTensorPi.leftTensorAction (Fin (d i)) (Fiber A d e W beta r o i) (M i)
    change L (c • z i) = c • L (z i)
    exact L.map_smul c (z i)

/-- ALL original a and ALL full global tensor vectors, with one coherent
readout of ALL sector blocks. No diagonal-only image or dimension surrogate. -/
lemma globalTensorUnitary_action (a : A) (z : TensorSum A d e W beta r o) :
    a • globalTensorUnitary A d e W hWi beta r hr o z =
      globalTensorUnitary A d e W hWi beta r hr o
        (blockTensorAction A d e W beta r o (globalReadout A d e W beta r a) z) := by
  rw [globalTensorUnitary_apply,globalTensorUnitary_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change a • (nativeTensorUnitary A d e i (W i) (hWi i) (beta i) (r i) (hr i) (o i) (z i) : Space H) =
    (nativeTensorUnitary A d e i (W i) (hWi i) (beta i) (r i) (hr i) (o i)
      (HilbertTensorPi.leftTensorAction (Fin (d i)) (Fiber A d e W beta r o i)
        (globalReadout A d e W beta r a i) (z i)) : Space H)
  rw [globalReadout_native A d e W hWi beta r hr]
  exact original_tensor_action A d e i (W i) (hWi i) (beta i) (r i) (hr i) (o i) a (z i)

/-- Explicit preimage of ANY full product tuple, paid by the actual
bijective global readout, retaining all sectors simultaneously. -/
lemma globalTensorUnitary_full_image (M : ProductAlgebra d) (z : TensorSum A d e W beta r o) :
    (globalReadout A d e W beta r).symm M • globalTensorUnitary A d e W hWi beta r hr o z =
      globalTensorUnitary A d e W hWi beta r hr o (blockTensorAction A d e W beta r o M z) := by
  have h := globalTensorUnitary_action A d e W hWi beta r hr o
    ((globalReadout A d e W beta r).symm M) z
  rw [AlgEquiv.apply_symm_apply] at h
  exact h

/-- Actual original represented endomorphism after conjugating by the
constructed whole-H unitary. This definition is independent of block action. -/
def globalConjugatedAction (G : TensorSum A d e W beta r o ≃ₗᵢ[ℂ] Space H)
    (a : A) : Module.End ℂ (TensorSum A d e W beta r o) :=
  G.toLinearEquiv.symm.conj
    (StarReducibility.representation A a)

lemma globalConjugatedAction_eq (a : A) :
    globalConjugatedAction A d e W beta r o (globalTensorUnitary A d e W hWi beta r hr o) a =
      blockTensorAction A d e W beta r o (globalReadout A d e W beta r a) := by
  apply LinearMap.ext
  intro z
  change (globalTensorUnitary A d e W hWi beta r hr o).symm
    (a • globalTensorUnitary A d e W hWi beta r hr o z) = _
  apply (globalTensorUnitary A d e W hWi beta r hr o).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact globalTensorUnitary_action A d e W hWi beta r hr o a z

include hWi hr in
/-- BOTH full image containments as an actual endomorphism-set equality,
using explicit readout/preimage rather than matching dimensions. -/
lemma global_operator_image :
    Set.range (globalConjugatedAction A d e W beta r o (globalTensorUnitary A d e W hWi beta r hr o)) =
      Set.range (blockTensorAction A d e W beta r o) := by
  ext f
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨globalReadout A d e W beta r a,(globalConjugatedAction_eq A d e W hWi beta r hr o a).symm⟩
  · rintro ⟨M,rfl⟩
    refine ⟨(globalReadout A d e W beta r).symm M,?_⟩
    rw [globalConjugatedAction_eq,AlgEquiv.apply_symm_apply]

include hr in
lemma multiplicities_positive : ∀ i, 0 < multiplicityDimensions A d e W beta r o i := by
  intro i
  exact multiplicity_finrank_pos A d e i (W i) (hWi i) (beta i) (r i) (hr i) (o i)

include hr in
lemma global_dimension : Fintype.card H = ∑ i, d i * multiplicityDimensions A d e W beta r o i := by
  calc
    Fintype.card H = Module.finrank ℂ (Space H) := (finrank_euclideanSpace (𝕜 := ℂ) (ι := H)).symm
    _ = Module.finrank ℂ (TensorSum A d e W beta r o) :=
      (globalTensorUnitary A d e W hWi beta r hr o).toLinearEquiv.finrank_eq.symm
    _ = Module.finrank ℂ (∀ i, TensorSector A d e W beta r o i) :=
      (WithLp.linearEquiv 2 ℂ (∀ i, TensorSector A d e W beta r o i)).finrank_eq
    _ = ∑ i, Module.finrank ℂ (TensorSector A d e W beta r o i) := Module.finrank_pi_fintype ℂ
    _ = ∑ i, d i * multiplicityDimensions A d e W beta r o i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact nativeTensor_finrank A d e i (W i) (hWi i) (beta i) (r i) (hr i) (o i)

end P1320CanonicalGeometry
end SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm

/-! P1132 SOURCE ONLY. Choose ALL finite sector data under ONE original
n,d,e from P1128. The whole-H unitary and exact full product image are
CONSTRUCTED outputs; no whole-classification record/axiom is an input.
Nonempty H retains positive factors; the separate empty-carrier source
retains the zero-sector boundary without asserting positive occupancy there. -/
noncomputable section
open scoped BigOperators InnerProductSpace TensorProduct Matrix

namespace SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm
open CentralOrthogonalSectors NativeCyclicFactors OrthonormalFactorCoordinates
open NativeMultiplicity NativeTensorMultiplicity

universe u
variable {H : Type u} [Fintype H] [DecidableEq H] [Nonempty H]
section P1320CanonicalGeometry
attribute [local instance] globalTensorAmbientInner tensorFiberNormed tensorFiberInner
  tensorSectorNormed tensorSectorInner tensorSumNormed tensorSumInner

variable (A : StarSubalgebra ℂ (CMatrix H H))

/-- Actual coherent whole-H tensor normal form, exact all-a action and BOTH
full tuple image directions. The global commutant/center and uniqueness
transport remain separately unpaid, as does all source typing. -/
theorem exists_actual_global_tensor_normal_form :
    ∃ (n : ℕ) (d : Fin n → ℕ) (e : A ≃ₐ[ℂ] ProductAlgebra d),
      0 < n ∧ (∀ i, NeZero (d i)) ∧
      ∃ (W : ∀ i : Fin n, Submodule A (Space H))
        (hWi : ∀ i, W i ≤ sectorSubmodule A d e i)
        (beta : ∀ i, OrthonormalBasis (Fin (d i)) ℂ (StarReducibility.complexCarrier A (W i)))
        (r : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ ≃ₐ[ℂ]
          Module.End ℂ (StarReducibility.complexCarrier A (W i)))
        (hr : ∀ i M, r i M = cornerRepresentation A d e i (W i) (hWi i) M)
        (o : ∀ i, Fin (d i)),
        (∀ i, IsSimpleModule A (W i)) ∧
        (∀ i, 0 < multiplicityDimensions A d e W beta r o i) ∧
        Fintype.card H = ∑ i, d i * multiplicityDimensions A d e W beta r o i ∧
        (∀ a, globalReadout A d e W beta r (star a) = star (globalReadout A d e W beta r a)) ∧
        ∃ (G : TensorSum A d e W beta r o ≃ₗᵢ[ℂ] Space H),
          (∀ z, G z = ∑ i, (tensorSectorUnitary A d e W hWi beta r hr o i (z i) : Space H)) ∧
          (∀ x i, G.symm x i = (tensorSectorUnitary A d e W hWi beta r hr o i).symm
            ⟨sectorIdempotent A d e i • x,sector_action_mem A d e i x⟩) ∧
          (∀ z w, inner ℂ (G z) (G w) = inner ℂ z w) ∧
          (∀ a z, a • G z = G (blockTensorAction A d e W beta r o (globalReadout A d e W beta r a) z)) ∧
          (∀ M z, (globalReadout A d e W beta r).symm M • G z =
            G (blockTensorAction A d e W beta r o M z)) ∧
          Set.range (globalConjugatedAction A d e W beta r o G) =
            Set.range (blockTensorAction A d e W beta r o) := by
  classical
  obtain ⟨n,d,e,hn,hd,hFactors⟩ := exists_actual_hilbert_tensor_multiplicity A
  choose W hWi hSimple beta r hr hq o T hpos hfd htd hpure hinverse haction hfull using hFactors
  let G := globalTensorUnitary A d e W hWi beta r hr o
  refine ⟨n,d,e,hn,hd,W,hWi,beta,r,hr,o,hSimple,?_,?_,?_,G,?_,?_,?_,?_,?_,?_⟩
  · exact multiplicities_positive A d e W hWi beta r hr o
  · exact global_dimension A d e W hWi beta r hr o
  · exact globalReadout_star A d e W hWi beta r hr
  · exact globalTensorUnitary_apply A d e W hWi beta r hr o
  · exact globalTensorUnitary_symm_apply A d e W hWi beta r hr o
  · exact globalTensorUnitary_inner A d e W hWi beta r hr o
  · exact globalTensorUnitary_action A d e W hWi beta r hr o
  · exact globalTensorUnitary_full_image A d e W hWi beta r hr o
  · exact global_operator_image A d e W hWi beta r hr o

end P1320CanonicalGeometry
end SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm

/-! P1132 SOURCE ONLY. Separate actual zero-sector boundary for empty H.
No positive occupied sector is asserted here. The nonempty original-A
endpoint retains its original Nonempty H hypothesis and positive n,d,m. -/
noncomputable section
open scoped BigOperators InnerProductSpace TensorProduct

namespace SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm
open CentralOrthogonalSectors

universe u
variable {H : Type u} [Fintype H] [DecidableEq H] [IsEmpty H]
variable (A : StarSubalgebra ℂ (CMatrix H H))

abbrev EmptyProduct := Π _ : Fin 0, Matrix (Fin 0) (Fin 0) ℂ
abbrev EmptyTensorSum := PiLp 2 (fun _ : Fin 0 => EuclideanSpace ℂ (Fin 0) ⊗[ℂ] EuclideanSpace ℂ (Fin 0))

/-- Actual empty represented algebra has the actual zero-factor product.
The scalar/ring equations follow from genuine empty-carrier subsingletons. -/
def emptyGlobalReadout : A ≃ₐ[ℂ] EmptyProduct :=
  AlgEquiv.ofBijective
    { toFun := fun _ => 0
      map_zero' := rfl
      map_one' := Subsingleton.elim _ _
      map_add' := fun _ _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _
      commutes' := fun _ => Subsingleton.elim _ _ }
    ⟨fun _ _ _ => Subsingleton.elim _ _,fun M => ⟨0,Subsingleton.elim _ _⟩⟩

/-- The empty orthogonal tensor sum is genuinely unitary to the original
zero-dimensional Euclidean space, not a false positive-sector assertion. -/
def emptyGlobalUnitary : EmptyTensorSum ≃ₗᵢ[ℂ] Space H :=
  (LinearEquiv.ofLinear (0 : EmptyTensorSum →ₗ[ℂ] Space H) (0 : Space H →ₗ[ℂ] EmptyTensorSum)
    (by apply LinearMap.ext; intro x; exact Subsingleton.elim _ _)
    (by apply LinearMap.ext; intro x; exact Subsingleton.elim _ _)).isometryOfInner
      (by
        intro x y
        have hx : x = 0 := Subsingleton.elim _ _
        have hy : y = 0 := Subsingleton.elim _ _
        rw [hx,hy]
        simp)

lemma emptyGlobalReadout_star (a : A) :
    emptyGlobalReadout A (star a) = star (emptyGlobalReadout A a) := Subsingleton.elim _ _

lemma empty_original_dimension : Module.finrank ℂ (Space H) = 0 := by
  simpa using (finrank_euclideanSpace (𝕜 := ℂ) (ι := H))

lemma empty_original_action (a : A) (z : EmptyTensorSum) :
    a • (emptyGlobalUnitary (H := H) z) = 0 := Subsingleton.elim _ _

lemma empty_original_image : Set.range (StarReducibility.representation A) = {0} := by
  ext f
  constructor
  · rintro ⟨a,rfl⟩
    exact Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)
  · intro hf
    rw [Set.mem_singleton_iff] at hf
    subst f
    exact ⟨0,map_zero _⟩

end SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm

/-! P1132 SOURCE AUDIT REQUEST ONLY. All43 explicit candidates:
11 definitions,5 abbreviations,2 derived instances,25 theorem/lemma proofs.
All actual public types and complete axioms requested; no actual output. -/
open SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm

#check sectorCoordinates
#check sectorSumUnitary
#check sectorSumUnitary_apply
#check sectorSum_coordinates
#check projection_on_sector
#check sectorCoordinates_sum
#check sectorSumUnitary_symm_apply
#check sectorSumUnitary_inner
#check Fiber
#check TensorSector
#check TensorSum
#check multiplicityDimensions
#check tensorSumFinite
#check tensorSumComplete
#check tensorSectorUnitary
#check globalTensorUnitary
#check globalTensorUnitary_apply
#check globalTensorUnitary_symm_apply
#check globalTensorUnitary_inner
#check global_tensor_left_inverse
#check global_tensor_right_inverse
#check globalReadout
#check globalReadout_component
#check globalReadout_native
#check globalReadout_star
#check globalStarReadout
#check blockTensorAction
#check globalTensorUnitary_action
#check globalTensorUnitary_full_image
#check globalConjugatedAction
#check globalConjugatedAction_eq
#check global_operator_image
#check multiplicities_positive
#check global_dimension
#check exists_actual_global_tensor_normal_form
#check EmptyProduct
#check EmptyTensorSum
#check emptyGlobalReadout
#check emptyGlobalUnitary
#check emptyGlobalReadout_star
#check empty_original_dimension
#check empty_original_action
#check empty_original_image

#print axioms sectorCoordinates
#print axioms sectorSumUnitary
#print axioms sectorSumUnitary_apply
#print axioms sectorSum_coordinates
#print axioms projection_on_sector
#print axioms sectorCoordinates_sum
#print axioms sectorSumUnitary_symm_apply
#print axioms sectorSumUnitary_inner
#print axioms Fiber
#print axioms TensorSector
#print axioms TensorSum
#print axioms multiplicityDimensions
#print axioms tensorSumFinite
#print axioms tensorSumComplete
#print axioms tensorSectorUnitary
#print axioms globalTensorUnitary
#print axioms globalTensorUnitary_apply
#print axioms globalTensorUnitary_symm_apply
#print axioms globalTensorUnitary_inner
#print axioms global_tensor_left_inverse
#print axioms global_tensor_right_inverse
#print axioms globalReadout
#print axioms globalReadout_component
#print axioms globalReadout_native
#print axioms globalReadout_star
#print axioms globalStarReadout
#print axioms blockTensorAction
#print axioms globalTensorUnitary_action
#print axioms globalTensorUnitary_full_image
#print axioms globalConjugatedAction
#print axioms globalConjugatedAction_eq
#print axioms global_operator_image
#print axioms multiplicities_positive
#print axioms global_dimension
#print axioms exists_actual_global_tensor_normal_form
#print axioms EmptyProduct
#print axioms EmptyTensorSum
#print axioms emptyGlobalReadout
#print axioms emptyGlobalUnitary
#print axioms emptyGlobalReadout_star
#print axioms empty_original_dimension
#print axioms empty_original_action
#print axioms empty_original_image

/-! P1320 SOURCE AUDIT REQUEST ONLY. Ten canonical structural definitions;
all original43 check/axiom pairs remain in GlobalTensorFormAudit.lean. -/
open SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm

#check sectorSumAmbientInner
#check sectorSumFactorInner
#check sectorSumCoordinatesInner
#check globalTensorAmbientInner
#check tensorFiberNormed
#check tensorFiberInner
#check tensorSectorNormed
#check tensorSectorInner
#check tensorSumNormed
#check tensorSumInner

#print axioms sectorSumAmbientInner
#print axioms sectorSumFactorInner
#print axioms sectorSumCoordinatesInner
#print axioms globalTensorAmbientInner
#print axioms tensorFiberNormed
#print axioms tensorFiberInner
#print axioms tensorSectorNormed
#print axioms tensorSectorInner
#print axioms tensorSumNormed
#print axioms tensorSumInner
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

-- P1399 SOURCE ONLY. Literal P1122 encoder precedes this generated census.
open Lean SixBirdsQGGR.Review.StarReducibilityTypeEncoding in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.OperatorAlgebra.GlobalTensorNormalForm do
    throwError "P1399 unexpected main module {env.mainModule}"
  let schema := "P1399_SCIENTIFIC_ALL_PUBLIC_STRICT_EXTERNAL_V1"
  let scientificPrefixes : Array String := #[
    "SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm."]
  let instrumentationPrefix := "SixBirdsQGGR.Review.StarReducibilityTypeEncoding."
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.sectorSumAmbientInner, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.sectorSumFactorInner, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.sectorSumCoordinatesInner, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.sectorCoordinates, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.sectorSumUnitary, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.sectorSumUnitary_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.sectorSum_coordinates, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.projection_on_sector, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.sectorCoordinates_sum, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.sectorSumUnitary_symm_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.sectorSumUnitary_inner, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.globalTensorAmbientInner, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.Fiber, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.TensorSector, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.TensorSum, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.tensorFiberNormed, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.tensorFiberInner, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.tensorSectorNormed, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.tensorSectorInner, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.tensorSumNormed, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.tensorSumInner, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.multiplicityDimensions, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.tensorSumFinite, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.tensorSumComplete, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.tensorSectorUnitary, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.globalTensorUnitary, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.globalTensorUnitary_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.globalTensorUnitary_symm_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.globalTensorUnitary_inner, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.global_tensor_left_inverse, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.global_tensor_right_inverse, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.globalReadout, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.globalReadout_component, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.globalReadout_native, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.globalReadout_star, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.globalStarReadout, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.blockTensorAction, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.globalTensorUnitary_action, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.globalTensorUnitary_full_image, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.globalConjugatedAction, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.globalConjugatedAction_eq, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.global_operator_image, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.multiplicities_positive, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.global_dimension, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.exists_actual_global_tensor_normal_form, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.EmptyProduct, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.EmptyTensorSum, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.emptyGlobalReadout, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.emptyGlobalUnitary, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.emptyGlobalReadout_star, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.empty_original_dimension, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.empty_original_action, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.empty_original_image, "THEOREM")
]
  let kindOf : ConstantInfo → String := fun info => match info with
    | .thmInfo _ => "THEOREM" | .defnInfo _ => "DEFINITION"
    | .inductInfo _ => "INDUCTIVE" | .ctorInfo _ => "CONSTRUCTOR"
    | .recInfo _ => "RECURSOR" | .axiomInfo _ => "AXIOM"
    | .opaqueInfo _ => "OPAQUE" | .quotInfo _ => "QUOTIENT"
  let closed := fun (e : Expr) =>
    !(e.hasFVar || e.hasMVar || e.hasLooseBVars || e.hasLevelMVar)
  let render := fun (e : Expr) (explicit : Bool) =>
    Lean.Elab.Command.withScope
      (fun scope => { scope with opts := Lean.Options.set scope.opts `maxHeartbeats (1000000 : Nat) }) do
      Lean.Elab.Command.liftTermElabM do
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
  logInfo m!"P1399_EXTERNAL_LOCALS_BEGIN:{(toJson (external.toList.map (·.1.toString))).compress}"
  let mut errors : Array String := #[]
  for (n, info) in external do
    try
      logInfo m!"P1399_EXTERNAL_RAW:{(Json.mkObj [
        ("name",toJson n.toString),("universe_parameters",toJson (info.levelParams.map Name.toString)),
        ("raw_type",rawType info.type),
        ("raw_value",((info.value? (allowOpaque := true)).map rawType).getD Json.null)]).compress}"
    catch _ =>
      errors := errors.push s!"raw diagnostic failed for {n}"
      logInfo m!"P1399_EXTERNAL_RAW_ERROR:{(toJson n.toString).compress}"
    try
      logInfo m!"P1399_EXTERNAL_LOCAL:{(Json.mkObj (← fields env n info true false)).compress}"
    catch ex =>
      errors := errors.push s!"diagnostic failed for {n}"
      logInfo m!"P1399_EXTERNAL_DIAGNOSTIC_ERROR:{(toJson n.toString).compress}"
      logInfo m!"P1399 diagnostic detail for {n}: {ex.toMessageData}"
    try
      let diagnosticAction : Lean.CollectAxioms.M Unit := Lean.CollectAxioms.collect n
      let (_, diagnosticState) := (diagnosticAction.run env).run {}
      let missing := diagnosticState.visited.toList.filter
        (fun dep => (env.checked.get.find? dep).isNone)
      logInfo m!"P1399_EXTERNAL_DEPENDENCIES:{(Json.mkObj [
        ("root",toJson n.toString),("includes_type_and_value",toJson true),
        ("visited",toJson diagnosticState.visited.size),
        ("dependency_names",toJson (diagnosticState.visited.toList.map Name.toString)),
        ("missing_references",toJson missing.length),("missing_names",toJson (missing.map Name.toString)),
        ("axioms",toJson (diagnosticState.axioms.toList.map Name.toString))]).compress}"
    catch _ =>
      errors := errors.push s!"dependency diagnostic failed for {n}"
      logInfo m!"P1399_EXTERNAL_DEPENDENCY_ERROR:{(toJson n.toString).compress}"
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
    throwError "P1399 complete external census retained; audit rejected:\n{String.intercalate "\n" errors.toList}"
  let roots := scientific
  for n in roots do
    let some info := env.checked.get.find? n | throwError "unchecked export {n}"
    unless !info.isUnsafe && !info.isPartial && closed info.type do
      throwError "unsafe/partial/open export {n}"
    let common ← fields env n info false true
    logInfo m!"P1399_EXPORT:{(Json.mkObj (common ++ [
      ("classification",toJson "SCIENTIFIC"),("provenance",Json.null)])).compress}"
  for n in privateScientific do
    let some info := env.checked.get.find? n | throwError "unchecked private scientific {n}"
    unless !info.isUnsafe && !info.isPartial && closed info.type do
      throwError "unsafe/partial/open private scientific {n}"
    let common ← fields env n info false true
    logInfo m!"P1399_PRIVATE:{(Json.mkObj (common ++ [
      ("user_name",toJson (privateToUserName n).toString)])).compress}"
  let action : Lean.CollectAxioms.M Unit := do
    roots.forM Lean.CollectAxioms.collect
    privateScientific.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "unexpected axiom {n}"
  let after ← getEnv
  let afterLocals := after.constants.toList.filterMap fun (n, _) =>
    if (after.getModuleIdxFor? n).isNone then some n else none
  unless localNames.length == afterLocals.length && localNames.all afterLocals.contains do
    logInfo m!"P1399_LATE_LOCALS_BEGIN:{(toJson ((afterLocals.filter (fun n => !(localNames.contains n))).map Name.toString)).compress}"
    for (n, info) in after.constants.toList do
      if (after.getModuleIdxFor? n).isNone && !localNames.contains n then
        try
          logInfo m!"P1399_LATE_RAW:{(Json.mkObj [
            ("name",toJson n.toString),("universe_parameters",toJson (info.levelParams.map Name.toString)),
            ("raw_type",rawType info.type),
            ("raw_value",((info.value? (allowOpaque := true)).map rawType).getD Json.null)]).compress}"
        catch _ =>
          logInfo m!"P1399_LATE_RAW_ERROR:{(toJson n.toString).compress}"
        try
          logInfo m!"P1399_LATE_LOCAL:{(Json.mkObj (← fields after n info true false)).compress}"
        catch _ =>
          logInfo m!"P1399_LATE_DIAGNOSTIC_ERROR:{(toJson n.toString).compress}"
        try
          let diagnosticAction : Lean.CollectAxioms.M Unit := Lean.CollectAxioms.collect n
          let (_, diagnosticState) := (diagnosticAction.run after).run {}
          let missing := diagnosticState.visited.toList.filter
            (fun dep => (after.checked.get.find? dep).isNone)
          logInfo m!"P1399_LATE_DEPENDENCIES:{(Json.mkObj [
            ("root",toJson n.toString),("includes_type_and_value",toJson true),
            ("visited",toJson diagnosticState.visited.size),
            ("dependency_names",toJson (diagnosticState.visited.toList.map Name.toString)),
            ("missing_references",toJson missing.length),("missing_names",toJson (missing.map Name.toString)),
            ("axioms",toJson (diagnosticState.axioms.toList.map Name.toString))]).compress}"
        catch _ =>
          logInfo m!"P1399_LATE_DEPENDENCY_ERROR:{(toJson n.toString).compress}"
    throwError "audit changed local census; all newly visible names reported, no acceptance"
  logInfo m!"P1399_MAIN_MODULE:{(toJson env.mainModule.toString).compress}"
  logInfo m!"P1399_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P1399_AUDIT:{(Json.mkObj [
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

