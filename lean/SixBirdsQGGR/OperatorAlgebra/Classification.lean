import SixBirdsQGGR.OperatorAlgebra.GlobalTensorNormalForm
import SixBirdsQGGR.OperatorAlgebra.IntrinsicNormalFormUniqueness
import SixBirdsQGGR.OperatorAlgebra.WedgeCenter
import SixBirdsQGGR.OperatorAlgebra.WedgeProjections
import SixBirdsQGGR.OperatorAlgebra.WedgeDimensions
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

/-! P1649 SOURCE ONLY; prospective owning module
SixBirdsQGGR.OperatorAlgebra.Classification.
Seven historical science bodies follow in their original order, with only
leading imports relocated here. The native global and independent uniqueness
parents retain their true owners. No accepted object is copied or rebuilt.
New independently proved transport and original-A return lemmas follow last.
No observed typing, generated census, transitive axiom audit or acceptance is
asserted by this source file. Historical SOURCE comments remain literal.
-/

/-! P1897 SOURCE repair against P1886's checked uniqueness proof source.
The original 120 named roots and ordered audit requests are retained.
Proof-only F/hd and hL/he parameters are explicitly included in the three
formerly unelaborated theorem headers; this corrects their formal TYPEs to
the existing intended positive/occupied/empty-H comparison hypotheses.
The arbitrary finite original-H/A existence and uniqueness scope is retained.
No compilation, generated-export census or production acceptance is asserted.
-/

attribute [local instance]
  SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.globalTensorAmbientInner
  SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.tensorFiberNormed
  SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.tensorFiberInner
  SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.tensorSectorNormed
  SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.tensorSectorInner
  SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.tensorSumNormed
  SixBirdsQGGR.OperatorAlgebra.GlobalTensorForm.tensorSumInner


/-! P1140 SOURCE ONLY. Native return to the SAME P1132 G/Q and actual
multiplicity ranges. The coordinate isometry is only a proved re-expression
through true tensor/PiLp J, not a replacement original decomposition. -/
noncomputable section
open scoped BigOperators InnerProductSpace TensorProduct Matrix

namespace SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter
open CentralOrthogonalSectors NativeCyclicFactors OrthonormalFactorCoordinates
open NativeMultiplicity NativeTensorMultiplicity GlobalTensorForm

lemma tensor_right_coordinate {J : Type*} [Fintype J] [DecidableEq J]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (B : Module.End ℂ K) (z : EuclideanSpace ℂ J ⊗[ℂ] K) (j : J) :
    HilbertTensorPi.tensorPiUnitary J K
      (TensorProduct.map (LinearMap.id : Module.End ℂ (EuclideanSpace ℂ J)) B z) j =
      B (HilbertTensorPi.tensorPiUnitary J K z j) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x k =>
      simp only [TensorProduct.map_tmul,LinearMap.id_apply,
        HilbertTensorPi.tensorPiUnitary_tmul,PiLp.toLp_apply,map_smul]
  | add z w hz hw => simp only [map_add,PiLp.add_apply,hz,hw]

lemma tensorPi_symm_single {J : Type*} [Fintype J] [DecidableEq J]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (j : J) (k : K) :
    (HilbertTensorPi.tensorPiUnitary J K).symm (PiLpBlockCommutant.singleLp j k) =
      EuclideanSpace.basisFun J ℂ j ⊗ₜ[ℂ] k := by
  apply (HilbertTensorPi.tensorPiUnitary J K).injective
  rw [LinearIsometryEquiv.apply_symm_apply,HilbertTensorPi.tensorPiUnitary_tmul]
  ext r
  by_cases h : r = j
  · subst r
    simp [PiLpBlockCommutant.singleLp,EuclideanSpace.basisFun_apply,
      EuclideanSpace.single_apply]
  · simp [PiLpBlockCommutant.singleLp,EuclideanSpace.basisFun_apply,
      EuclideanSpace.single_apply,h,Ne.symm h]

universe u
variable {H : Type u} [Fintype H] [DecidableEq H]
variable (A : StarSubalgebra ℂ (CMatrix H H))
variable {n : ℕ} (d : Fin n → ℕ) (e : A ≃ₐ[ℂ] ProductAlgebra d)
variable (W : ∀ i : Fin n, Submodule A (Space H))
variable (hWi : ∀ i, W i ≤ sectorSubmodule A d e i)
variable (beta : ∀ i, OrthonormalBasis (Fin (d i)) ℂ (StarReducibility.complexCarrier A (W i)))
variable (r : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ ≃ₐ[ℂ]
  Module.End ℂ (StarReducibility.complexCarrier A (W i)))
variable (hr : ∀ i M, r i M = cornerRepresentation A d e i (W i) (hWi i) M)
variable (o : ∀ i, Fin (d i))

abbrev CoordinateSpace := PiLpBlockCommutant.Carrier d (fun i => ↥(Fiber A d e W beta r o i))

/-- Actual tensor/L2 coordinate isometry, componentwise genuine P1128 J. -/
def coordinateTransport : TensorSum A d e W beta r o ≃ₗᵢ[ℂ] CoordinateSpace A d e W beta r o :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i =>
    HilbertTensorPi.tensorPiUnitary (Fin (d i)) (Fiber A d e W beta r o i))

/-- This is the SAME original G after a proved coordinate re-expression. -/
def coordinateToOriginal : CoordinateSpace A d e W beta r o ≃ₗᵢ[ℂ] Space H :=
  (coordinateTransport A d e W beta r o).symm.trans (globalTensorUnitary A d e W hWi beta r hr o)

lemma coordinateTransport_symm_apply (x : CoordinateSpace A d e W beta r o) (i : Fin n) :
    (coordinateTransport A d e W beta r o).symm x i =
      (HilbertTensorPi.tensorPiUnitary (Fin (d i)) (Fiber A d e W beta r o i)).symm (x i) := rfl

/-- Coordinate E00 embedding is LITERALLY the original native K_i inclusion.
This pays applicability of the extracted B_i as T restricted to actual K_i. -/
lemma coordinateToOriginal_embed_fiber (i : Fin n) (k : Fiber A d e W beta r o i) :
    coordinateToOriginal A d e W hWi beta r hr o
      (PiLpBlockCommutant.embed d (fun i => ↥(Fiber A d e W beta r o i)) i (o i) k) =
      ((k : sectorSpace A d e i) : Space H) := by
  change globalTensorUnitary A d e W hWi beta r hr o
    ((coordinateTransport A d e W beta r o).symm _) = _
  rw [globalTensorUnitary_apply]
  simp_rw [coordinateTransport_symm_apply]
  rw [Finset.sum_eq_single i]
  · rw [PiLpBlockCommutant.embed_outer_same,tensorPi_symm_single]
    change (nativeTensorUnitary A d e i (W i) (hWi i) (beta i) (r i) (hr i) (o i)
      (EuclideanSpace.basisFun (Fin (d i)) ℂ (o i) ⊗ₜ[ℂ] k) : Space H) = _
    apply congrArg (fun v : sectorSpace A d e i => (v : Space H))
    rw [nativeTensorUnitary_tmul]
    rw [Finset.sum_eq_single (o i)]
    · have hf := HilbertMatrixUnits.fiber_fixed (sectorUnit A d e i (W i) (beta i) (r i))
        (o i) (sectorUnit_mul A d e i (W i) (beta i) (r i)) k
      simpa only [EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply,
        if_pos rfl,ite_true,one_smul] using hf
    · intro j hj hjo
      have hb : EuclideanSpace.basisFun (Fin (d i)) ℂ (o i) j = 0 := by
        simp [EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply,hjo,Ne.symm hjo]
      simpa only [hb,zero_smul] using
        (sectorUnit A d e i (W i) (beta i) (r i) j (o i)).map_zero
    · intro hnot
      exact (hnot (Finset.mem_univ (o i))).elim
  · intro j hj hji
    rw [PiLpBlockCommutant.embed_outer_ne d (fun i => ↥(Fiber A d e W beta r o i)) i j hji]
    change (tensorSectorUnitary A d e W hWi beta r hr o j
      ((HilbertTensorPi.tensorPiUnitary (Fin (d j)) (Fiber A d e W beta r o j)).symm
        (0 : PiLp 2 (fun _ : Fin (d j) => ↥(Fiber A d e W beta r o j)))) : Space H) = 0
    have hJ0 := (HilbertTensorPi.tensorPiUnitary (Fin (d j))
      (Fiber A d e W beta r o j)).symm.toLinearEquiv.toLinearMap.map_zero
    have hT0 := (tensorSectorUnitary A d e W hWi beta r hr o j).toLinearEquiv.toLinearMap.map_zero
    exact (congrArg (fun z : TensorSector A d e W beta r o j =>
      (tensorSectorUnitary A d e W hWi beta r hr o j z : Space H)) hJ0).trans
        (congrArg (fun v : sectorSpace A d e j => (v : Space H)) hT0)
  · intro hnot
    exact (hnot (Finset.mem_univ i)).elim

lemma coordinate_left_action (M : ProductAlgebra d) (z : TensorSum A d e W beta r o) :
    coordinateTransport A d e W beta r o (blockTensorAction A d e W beta r o M z) =
      PiLpBlockCommutant.leftBlock d (fun i => ↥(Fiber A d e W beta r o i)) M (coordinateTransport A d e W beta r o z) := by
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  change HilbertTensorPi.tensorPiUnitary (Fin (d i)) (Fiber A d e W beta r o i)
      (HilbertTensorPi.leftTensorAction (Fin (d i)) (Fiber A d e W beta r o i) (M i) (z i)) j =
    ∑ k, M i j k • HilbertTensorPi.tensorPiUnitary (Fin (d i)) (Fiber A d e W beta r o i) (z i) k
  exact HilbertTensorPi.tensorPiUnitary_action_coordinate _ _ _ _ _

/-- Genuine I_(d_i) tensor B_i on the SAME true tensor sum; it is NOT
merely defined as a conjugated coordinate right action. -/
def rightTensorBlock (B : ∀ i, Module.End ℂ (Fiber A d e W beta r o i)) :
    Module.End ℂ (TensorSum A d e W beta r o) where
  toFun z := WithLp.toLp 2 (fun i => TensorProduct.map
    (LinearMap.id : Module.End ℂ (EuclideanSpace ℂ (Fin (d i)))) (B i) (z i))
  map_add' z w := by
    ext i
    exact (TensorProduct.map
      (LinearMap.id : Module.End ℂ (EuclideanSpace ℂ (Fin (d i)))) (B i)).map_add (z i) (w i)
  map_smul' c z := by
    ext i
    exact (TensorProduct.map
      (LinearMap.id : Module.End ℂ (EuclideanSpace ℂ (Fin (d i)))) (B i)).map_smul c (z i)

lemma coordinate_right_action (B : ∀ i, Module.End ℂ (Fiber A d e W beta r o i))
    (z : TensorSum A d e W beta r o) :
    coordinateTransport A d e W beta r o (rightTensorBlock A d e W beta r o B z) =
      PiLpBlockCommutant.rightBlock d (fun i => ↥(Fiber A d e W beta r o i)) B
        (coordinateTransport A d e W beta r o z) := by
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  exact tensor_right_coordinate (B i) (z i) j

lemma coordinateToOriginal_action (a : A) (x : CoordinateSpace A d e W beta r o) :
    a • coordinateToOriginal A d e W hWi beta r hr o x =
      coordinateToOriginal A d e W hWi beta r hr o
        (PiLpBlockCommutant.leftBlock d (fun i => ↥(Fiber A d e W beta r o i))
          (globalReadout A d e W beta r a) x) := by
  change a • globalTensorUnitary A d e W hWi beta r hr o
      ((coordinateTransport A d e W beta r o).symm x) =
    globalTensorUnitary A d e W hWi beta r hr o
      ((coordinateTransport A d e W beta r o).symm _)
  rw [globalTensorUnitary_action]
  apply congrArg (globalTensorUnitary A d e W hWi beta r hr o)
  apply (coordinateTransport A d e W beta r o).injective
  rw [coordinate_left_action,LinearIsometryEquiv.apply_symm_apply]
  exact ((coordinateTransport A d e W beta r o).apply_symm_apply _).symm

/-- Actual ALL-End ring conjugation, so no continuity or self-adjointness
restriction is imposed on the candidate commutant operator. -/
def coordinateConjugation : Module.End ℂ (Space H) ≃+*
    Module.End ℂ (CoordinateSpace A d e W beta r o) :=
  (coordinateToOriginal A d e W hWi beta r hr o).toLinearEquiv.symm.conjRingEquiv

lemma coordinateConjugation_representation (a : A) :
    coordinateConjugation A d e W hWi beta r hr o (StarReducibility.representation A a) =
      PiLpBlockCommutant.leftBlock d (fun i => ↥(Fiber A d e W beta r o i)) (globalReadout A d e W beta r a) := by
  apply LinearMap.ext
  intro x
  apply (coordinateToOriginal A d e W hWi beta r hr o).injective
  change coordinateToOriginal A d e W hWi beta r hr o
      ((coordinateToOriginal A d e W hWi beta r hr o).symm
        (a • coordinateToOriginal A d e W hWi beta r hr o x)) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact coordinateToOriginal_action A d e W hWi beta r hr o a x

def OriginalCommutes (T : Module.End ℂ (Space H)) : Prop :=
  ∀ a : A, T * StarReducibility.representation A a = StarReducibility.representation A a * T

lemma original_commutes_iff_coordinate (T : Module.End ℂ (Space H)) :
    OriginalCommutes A T ↔ PiLpBlockCommutant.CommutesLeft d (fun i => ↥(Fiber A d e W beta r o i))
      (coordinateConjugation A d e W hWi beta r hr o T) := by
  constructor
  · intro hc M
    have h := congrArg (coordinateConjugation A d e W hWi beta r hr o)
      (hc ((globalReadout A d e W beta r).symm M))
    rw [(coordinateConjugation A d e W hWi beta r hr o).map_mul T
        (StarReducibility.representation A ((globalReadout A d e W beta r).symm M)),
      (coordinateConjugation A d e W hWi beta r hr o).map_mul
        (StarReducibility.representation A ((globalReadout A d e W beta r).symm M)) T] at h
    simpa only [coordinateConjugation_representation,AlgEquiv.apply_symm_apply] using h
  · intro hc a
    apply (coordinateConjugation A d e W hWi beta r hr o).injective
    rw [(coordinateConjugation A d e W hWi beta r hr o).map_mul T
        (StarReducibility.representation A a),
      (coordinateConjugation A d e W hWi beta r hr o).map_mul
        (StarReducibility.representation A a) T,
      coordinateConjugation_representation]
    exact hc (globalReadout A d e W beta r a)

/-- Explicit native preimage for EVERY multiplicity tuple, through the
SAME G and genuine I tensor B, not a noninjective sector-readout inverse. -/
def originalRightBlock (B : ∀ i, Module.End ℂ (Fiber A d e W beta r o i)) : Module.End ℂ (Space H) :=
  (globalTensorUnitary A d e W hWi beta r hr o).toLinearEquiv.conj
    (rightTensorBlock A d e W beta r o B)

lemma coordinateConjugation_right (B : ∀ i, Module.End ℂ (Fiber A d e W beta r o i)) :
    coordinateConjugation A d e W hWi beta r hr o (originalRightBlock A d e W hWi beta r hr o B) =
      PiLpBlockCommutant.rightBlock d (fun i => ↥(Fiber A d e W beta r o i)) B := by
  apply LinearMap.ext
  intro x
  apply (coordinateToOriginal A d e W hWi beta r hr o).injective
  change coordinateToOriginal A d e W hWi beta r hr o
      ((coordinateToOriginal A d e W hWi beta r hr o).symm
        (globalTensorUnitary A d e W hWi beta r hr o
          (rightTensorBlock A d e W beta r o B
            ((globalTensorUnitary A d e W hWi beta r hr o).symm
              (coordinateToOriginal A d e W hWi beta r hr o x))))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  change globalTensorUnitary A d e W hWi beta r hr o
      (rightTensorBlock A d e W beta r o B
        ((globalTensorUnitary A d e W hWi beta r hr o).symm
          (globalTensorUnitary A d e W hWi beta r hr o ((coordinateTransport A d e W beta r o).symm x)))) =
    globalTensorUnitary A d e W hWi beta r hr o
      ((coordinateTransport A d e W beta r o).symm
        (PiLpBlockCommutant.rightBlock d (fun i => ↥(Fiber A d e W beta r o i)) B x))
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply congrArg (globalTensorUnitary A d e W hWi beta r hr o)
  apply (coordinateTransport A d e W beta r o).injective
  rw [coordinate_right_action,LinearIsometryEquiv.apply_symm_apply]
  exact ((coordinateTransport A d e W beta r o).apply_symm_apply _).symm

/-- Actual original-H ALL-End commutant, BOTH directions and explicit true
tensor/native preimages. Every B_i is arbitrary complex-linear End(K_i). -/
lemma original_commutant_iff (T : Module.End ℂ (Space H)) :
    OriginalCommutes A T ↔ ∃ B : ∀ i, Module.End ℂ (Fiber A d e W beta r o i),
      T = originalRightBlock A d e W hWi beta r hr o B := by
  rw [original_commutes_iff_coordinate A d e W hWi beta r hr o T]
  constructor
  · intro hc
    obtain ⟨B,hB⟩ := (PiLpBlockCommutant.commutant_iff d (fun i => ↥(Fiber A d e W beta r o i)) o _).mp hc
    refine ⟨B,?_⟩
    apply (coordinateConjugation A d e W hWi beta r hr o).injective
    rw [coordinateConjugation_right]
    exact hB
  · rintro ⟨B,rfl⟩
    rw [coordinateConjugation_right]
    exact PiLpBlockCommutant.rightBlock_commutes d (fun i => ↥(Fiber A d e W beta r o i)) B

/-- No existential choice: actual E00 coordinate extraction from the
original operator, on the actual previously constructed native K_i. -/
def nativeExtracted (T : Module.End ℂ (Space H)) (i : Fin n) :
    Module.End ℂ (Fiber A d e W beta r o i) :=
  PiLpBlockCommutant.extracted d (fun i => ↥(Fiber A d e W beta r o i)) o
    (coordinateConjugation A d e W hWi beta r hr o T) i

lemma original_commutant_explicit (T : Module.End ℂ (Space H)) (hc : OriginalCommutes A T) :
    T = originalRightBlock A d e W hWi beta r hr o
      (nativeExtracted A d e W hWi beta r hr o T) := by
  apply (coordinateConjugation A d e W hWi beta r hr o).injective
  rw [coordinateConjugation_right]
  exact PiLpBlockCommutant.equals_extracted_right d (fun i => ↥(Fiber A d e W beta r o i)) o _
    ((original_commutes_iff_coordinate A d e W hWi beta r hr o T).mp hc)

/-- Literal original-space restriction: commutation DERIVES preservation
of K_i, and B_i(k) is exactly T(k) after its original native inclusion.
The premise does not contain K_i-invariance, a block form, or an inverse
of the nonfaithful sector readout q_i. -/
lemma nativeExtracted_restriction (T : Module.End ℂ (Space H))
    (hc : OriginalCommutes A T) (i : Fin n) (k : Fiber A d e W beta r o i) :
    T ((k : sectorSpace A d e i) : Space H) =
      ((nativeExtracted A d e W hWi beta r hr o T i k : sectorSpace A d e i) : Space H) := by
  have he : coordinateConjugation A d e W hWi beta r hr o T =
      PiLpBlockCommutant.rightBlock d (fun i => ↥(Fiber A d e W beta r o i))
        (nativeExtracted A d e W hWi beta r hr o T) :=
    PiLpBlockCommutant.equals_extracted_right d (fun i => ↥(Fiber A d e W beta r o i)) o _
      ((original_commutes_iff_coordinate A d e W hWi beta r hr o T).mp hc)
  have hv := congrArg (fun F : Module.End ℂ (CoordinateSpace A d e W beta r o) =>
    coordinateToOriginal A d e W hWi beta r hr o
      (F (PiLpBlockCommutant.embed d (fun i => ↥(Fiber A d e W beta r o i)) i (o i) k))) he
  change coordinateToOriginal A d e W hWi beta r hr o
      ((coordinateToOriginal A d e W hWi beta r hr o).symm
        (T (coordinateToOriginal A d e W hWi beta r hr o
          (PiLpBlockCommutant.embed d (fun i => ↥(Fiber A d e W beta r o i)) i (o i) k)))) =
    coordinateToOriginal A d e W hWi beta r hr o
      (PiLpBlockCommutant.rightBlock d (fun i => ↥(Fiber A d e W beta r o i))
        (nativeExtracted A d e W hWi beta r hr o T)
        (PiLpBlockCommutant.embed d (fun i => ↥(Fiber A d e W beta r o i)) i (o i) k)) at hv
  rw [LinearIsometryEquiv.apply_symm_apply,PiLpBlockCommutant.rightBlock_embed,
    coordinateToOriginal_embed_fiber,coordinateToOriginal_embed_fiber] at hv
  exact hv

/-- Uniqueness refers to actual multiplicity endomorphisms on the SAME K_i,
not to a matrix-coordinate surrogate. -/
lemma originalRightBlock_injective : Function.Injective (originalRightBlock A d e W hWi beta r hr o) := by
  intro B C h
  have he := congrArg (coordinateConjugation A d e W hWi beta r hr o) h
  rw [coordinateConjugation_right,coordinateConjugation_right] at he
  exact PiLpBlockCommutant.rightBlock_injective d (fun i => ↥(Fiber A d e W beta r o i)) o he

end SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter

/-! P1148 SOURCE ONLY. Actual ONBs of actual native K_i, indexed by their
ACTUAL finrank, then genuine tensor/L2/full dependent matrix coordinates.
The original global G/Q/factor family is unchanged. -/
noncomputable section
open scoped BigOperators InnerProductSpace TensorProduct Matrix

namespace SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm
open CentralOrthogonalSectors NativeCyclicFactors OrthonormalFactorCoordinates
open NativeMultiplicity NativeTensorMultiplicity GlobalTensorForm NativeCommutantCenter

universe u
variable {H : Type u} [Fintype H] [DecidableEq H]
variable (A : StarSubalgebra ℂ (CMatrix H H))
variable {n : ℕ} (d : Fin n → ℕ) (e : A ≃ₐ[ℂ] ProductAlgebra d)
variable (W : ∀ i : Fin n, Submodule A (Space H))
variable (hWi : ∀ i, W i ≤ sectorSubmodule A d e i)
variable (beta : ∀ i, OrthonormalBasis (Fin (d i)) ℂ (StarReducibility.complexCarrier A (W i)))
variable (r : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ ≃ₐ[ℂ]
  Module.End ℂ (StarReducibility.complexCarrier A (W i)))
variable (hr : ∀ i M, r i M = cornerRepresentation A d e i (W i) (hWi i) M)
variable (o : ∀ i, Fin (d i))

abbrev NativeBlockCarrier := HilbertBlockCoordinates.BlockCarrier d (multiplicityDimensions A d e W beta r o)

/-- Actual finite Hilbert ONB; its index is DEFINITIONALLY Fin(finrank K_i).
No external multiplicity cardinal, ONB or isometry field is supplied. -/
def multiplicityBasis (i : Fin n) :
    OrthonormalBasis (Fin (multiplicityDimensions A d e W beta r o i)) ℂ (Fiber A d e W beta r o i) :=
  stdOrthonormalBasis ℂ (Fiber A d e W beta r o i)

def multiplicityCoordinate (i : Fin n) : Fiber A d e W beta r o i ≃ₗᵢ[ℂ]
    EuclideanSpace ℂ (Fin (multiplicityDimensions A d e W beta r o i)) :=
  (multiplicityBasis A d e W beta r o i).repr

lemma multiplicityCoordinate_apply (i : Fin n) (k : Fiber A d e W beta r o i)
    (t : Fin (multiplicityDimensions A d e W beta r o i)) :
    multiplicityCoordinate A d e W beta r o i k t =
      inner ℂ (multiplicityBasis A d e W beta r o i t) k :=
  (multiplicityBasis A d e W beta r o i).repr_apply_apply k t

lemma multiplicityCoordinate_symm_apply (i : Fin n)
    (x : EuclideanSpace ℂ (Fin (multiplicityDimensions A d e W beta r o i))) :
    (multiplicityCoordinate A d e W beta r o i).symm x =
      ∑ t, x t • multiplicityBasis A d e W beta r o i t :=
  ((multiplicityBasis A d e W beta r o i).sum_repr_symm x).symm

/-- Genuine inner/outer L2 congruences, with the actual ONB unitary on EVERY
row of EVERY multiplicity space. No raw Pi supnorm equivalence is used. -/
def fiberCoordinateTransport : CoordinateSpace A d e W beta r o ≃ₗᵢ[ℂ]
    HilbertBlockCoordinates.Nested d (multiplicityDimensions A d e W beta r o) :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i =>
    LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin (d i) =>
      multiplicityCoordinate A d e W beta r o i))

/-- Full original tensor-space coordinate unitary onto EXACT owning
NormalForm.Carrier; all three indices i,row,multiplicity are retained. -/
def tensorMatrixCoordinates : TensorSum A d e W beta r o ≃ₗᵢ[ℂ]
    EuclideanSpace ℂ (NativeBlockCarrier A d e W beta r o) :=
  ((coordinateTransport A d e W beta r o).trans (fiberCoordinateTransport A d e W beta r o)).trans
    (HilbertBlockCoordinates.flattenUnitary d (multiplicityDimensions A d e W beta r o))

lemma tensorMatrixCoordinates_apply (z : TensorSum A d e W beta r o)
    (i : Fin n) (s : Fin (d i)) (t : Fin (multiplicityDimensions A d e W beta r o i)) :
    tensorMatrixCoordinates A d e W beta r o z ⟨i,(s,t)⟩ =
      multiplicityCoordinate A d e W beta r o i
        (HilbertTensorPi.tensorPiUnitary (Fin (d i)) (Fiber A d e W beta r o i) (z i) s) t := rfl

lemma tensorMatrixCoordinates_symm_apply
    (x : EuclideanSpace ℂ (NativeBlockCarrier A d e W beta r o)) (i : Fin n) :
    (tensorMatrixCoordinates A d e W beta r o).symm x i =
      (HilbertTensorPi.tensorPiUnitary (Fin (d i)) (Fiber A d e W beta r o i)).symm
        (WithLp.toLp 2 (fun s => (multiplicityCoordinate A d e W beta r o i).symm
          (WithLp.toLp 2 (fun t => x ⟨i,(s,t)⟩)))) := rfl

/-- Actual full matrix-coordinate to ORIGINAL H unitary from the SAME G. -/
def matrixToOriginal : EuclideanSpace ℂ (NativeBlockCarrier A d e W beta r o) ≃ₗᵢ[ℂ] Space H :=
  (tensorMatrixCoordinates A d e W beta r o).symm.trans (globalTensorUnitary A d e W hWi beta r hr o)

lemma matrixToOriginal_tensorCoordinates (z : TensorSum A d e W beta r o) :
    matrixToOriginal A d e W hWi beta r hr o (tensorMatrixCoordinates A d e W beta r o z) =
      globalTensorUnitary A d e W hWi beta r hr o z := by
  change globalTensorUnitary A d e W hWi beta r hr o
    ((tensorMatrixCoordinates A d e W beta r o).symm (tensorMatrixCoordinates A d e W beta r o z)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

lemma matrixToOriginal_apply (x : EuclideanSpace ℂ (NativeBlockCarrier A d e W beta r o)) :
    matrixToOriginal A d e W hWi beta r hr o x =
      ∑ i, (tensorSectorUnitary A d e W hWi beta r hr o i
        ((HilbertTensorPi.tensorPiUnitary (Fin (d i)) (Fiber A d e W beta r o i)).symm
          (WithLp.toLp 2 (fun s => (multiplicityCoordinate A d e W beta r o i).symm
            (WithLp.toLp 2 (fun t => x ⟨i,(s,t)⟩))))) : Space H) := by
  change globalTensorUnitary A d e W hWi beta r hr o
    ((tensorMatrixCoordinates A d e W beta r o).symm x) = _
  rw [globalTensorUnitary_apply]
  simp_rw [tensorMatrixCoordinates_symm_apply]

lemma matrixToOriginal_symm_apply (x : Space H) (i : Fin n) (s : Fin (d i))
    (t : Fin (multiplicityDimensions A d e W beta r o i)) :
    (matrixToOriginal A d e W hWi beta r hr o).symm x ⟨i,(s,t)⟩ =
      inner ℂ (multiplicityBasis A d e W beta r o i t)
        (HilbertTensorPi.tensorPiUnitary (Fin (d i)) (Fiber A d e W beta r o i)
          ((globalTensorUnitary A d e W hWi beta r hr o).symm x i) s) := by
  change tensorMatrixCoordinates A d e W beta r o
    ((globalTensorUnitary A d e W hWi beta r hr o).symm x) ⟨i,(s,t)⟩ = _
  rw [tensorMatrixCoordinates_apply,multiplicityCoordinate_apply]

lemma matrixToOriginal_left_inverse (x : EuclideanSpace ℂ (NativeBlockCarrier A d e W beta r o)) :
    (matrixToOriginal A d e W hWi beta r hr o).symm
      (matrixToOriginal A d e W hWi beta r hr o x) = x :=
  (matrixToOriginal A d e W hWi beta r hr o).symm_apply_apply x

lemma matrixToOriginal_right_inverse (x : Space H) :
    matrixToOriginal A d e W hWi beta r hr o
      ((matrixToOriginal A d e W hWi beta r hr o).symm x) = x :=
  (matrixToOriginal A d e W hWi beta r hr o).apply_symm_apply x

lemma tensorMatrixCoordinates_left_action (M : ProductAlgebra d) (z : TensorSum A d e W beta r o) :
    tensorMatrixCoordinates A d e W beta r o (blockTensorAction A d e W beta r o M z) =
      Matrix.toEuclideanLin (NormalForm.leftHom (fun i => Fin (d i))
        (fun i => Fin (multiplicityDimensions A d e W beta r o i)) M)
          (tensorMatrixCoordinates A d e W beta r o z) := by
  ext ⟨i,s,t⟩
  rw [HilbertBlockCoordinates.normalForm_left_action]
  change multiplicityCoordinate A d e W beta r o i
      (HilbertTensorPi.tensorPiUnitary (Fin (d i)) (Fiber A d e W beta r o i)
        (HilbertTensorPi.leftTensorAction (Fin (d i)) (Fiber A d e W beta r o i) (M i) (z i)) s) t = _
  rw [HilbertTensorPi.tensorPiUnitary_action_coordinate]
  let ev : EuclideanSpace ℂ (Fin (multiplicityDimensions A d e W beta r o i)) →ₗ[ℂ] ℂ :=
    { toFun := fun x => x t
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  change (ev.comp (multiplicityCoordinate A d e W beta r o i).toLinearEquiv.toLinearMap)
    (∑ j, M i s j • HilbertTensorPi.tensorPiUnitary (Fin (d i)) (Fiber A d e W beta r o i) (z i) j) = _
  simp only [map_sum,map_smul,LinearMap.comp_apply]
  rfl

/-- Actual FULL multiplicity-End matrix readout and explicit inverse,
constructed by actual ONB conjugation and the genuine L2 matrix API. -/
def multiplicityEndReadout (i : Fin n) : Module.End ℂ (Fiber A d e W beta r o i) ≃ₐ[ℂ]
    CMatrix (Fin (multiplicityDimensions A d e W beta r o i))
      (Fin (multiplicityDimensions A d e W beta r o i)) :=
  ((multiplicityCoordinate A d e W beta r o i).toLinearEquiv.conjAlgEquiv ℂ).trans
    (Matrix.toLpLinAlgEquiv (2 : ENNReal)).symm

lemma multiplicityEndReadout_action (i : Fin n) (B : Module.End ℂ (Fiber A d e W beta r o i))
    (k : Fiber A d e W beta r o i) :
    multiplicityCoordinate A d e W beta r o i (B k) =
      Matrix.toEuclideanLin (multiplicityEndReadout A d e W beta r o i B)
        (multiplicityCoordinate A d e W beta r o i k) := by
  change _ = Matrix.toLpLinAlgEquiv (2 : ENNReal)
    ((Matrix.toLpLinAlgEquiv (2 : ENNReal)).symm
      ((multiplicityCoordinate A d e W beta r o i).toLinearEquiv.conjAlgEquiv ℂ B)) _
  rw [AlgEquiv.apply_symm_apply]
  change _ = multiplicityCoordinate A d e W beta r o i
    (B ((multiplicityCoordinate A d e W beta r o i).symm (multiplicityCoordinate A d e W beta r o i k)))
  rw [LinearIsometryEquiv.symm_apply_apply]

lemma tensorMatrixCoordinates_right_action (B : ∀ i, Module.End ℂ (Fiber A d e W beta r o i))
    (z : TensorSum A d e W beta r o) :
    tensorMatrixCoordinates A d e W beta r o (rightTensorBlock A d e W beta r o B z) =
      Matrix.toEuclideanLin (NormalForm.rightHom (fun i => Fin (d i))
        (fun i => Fin (multiplicityDimensions A d e W beta r o i))
          (fun i => multiplicityEndReadout A d e W beta r o i (B i)))
            (tensorMatrixCoordinates A d e W beta r o z) := by
  ext ⟨i,s,t⟩
  rw [HilbertBlockCoordinates.normalForm_right_action]
  change multiplicityCoordinate A d e W beta r o i
    (HilbertTensorPi.tensorPiUnitary (Fin (d i)) (Fiber A d e W beta r o i)
      (TensorProduct.map
        (LinearMap.id : Module.End ℂ (EuclideanSpace ℂ (Fin (d i)))) (B i) (z i)) s) t = _
  rw [tensor_right_coordinate,multiplicityEndReadout_action]
  rfl

end SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm

/-! P1148 SOURCE ONLY. Actual rectangular original-H matrix U, BOTH unitary
identities, full all-a intertwiner and EXACT owning leftStarAlgebra image.
No normal-form field is assumed; U is constructed from the actual ONB. -/
noncomputable section
open scoped BigOperators InnerProductSpace Matrix

namespace SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm
open CentralOrthogonalSectors NativeCyclicFactors OrthonormalFactorCoordinates
open NativeMultiplicity NativeTensorMultiplicity GlobalTensorForm NativeCommutantCenter

universe u
variable {H : Type u} [Fintype H] [DecidableEq H]
variable (A : StarSubalgebra ℂ (CMatrix H H))
variable {n : ℕ} (d : Fin n → ℕ) (e : A ≃ₐ[ℂ] ProductAlgebra d)
variable (W : ∀ i : Fin n, Submodule A (Space H))
variable (hWi : ∀ i, W i ≤ sectorSubmodule A d e i)
variable (beta : ∀ i, OrthonormalBasis (Fin (d i)) ℂ (StarReducibility.complexCarrier A (W i)))
variable (r : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ ≃ₐ[ℂ]
  Module.End ℂ (StarReducibility.complexCarrier A (W i)))
variable (hr : ∀ i M, r i M = cornerRepresentation A d e i (W i) (hWi i) M)
variable (o : ∀ i, Fin (d i))

def originalMatrixBasis : OrthonormalBasis (NativeBlockCarrier A d e W beta r o) ℂ (Space H) :=
  (EuclideanSpace.basisFun (NativeBlockCarrier A d e W beta r o) ℂ).map
    (matrixToOriginal A d e W hWi beta r hr o)

/-- ACTUAL H-by-(Sigma sector,row,multiplicity) matrix. Its columns are
the actual constructed orthonormal basis of the original native Hilbert H. -/
def implementationMatrix : CMatrix H (NativeBlockCarrier A d e W beta r o) :=
  (EuclideanSpace.basisFun H ℂ).toBasis.toMatrix (originalMatrixBasis A d e W hWi beta r hr o)

lemma implementationMatrix_entry (h : H) (q : NativeBlockCarrier A d e W beta r o) :
    implementationMatrix A d e W hWi beta r hr o h q =
      matrixToOriginal A d e W hWi beta r hr o
        (EuclideanSpace.basisFun (NativeBlockCarrier A d e W beta r o) ℂ q) h := by
  simp [implementationMatrix,Module.Basis.toMatrix_apply,originalMatrixBasis,
    EuclideanSpace.basisFun_repr]

lemma implementationMatrix_eq_toMatrix :
    implementationMatrix A d e W hWi beta r hr o =
      LinearMap.toMatrix
        (EuclideanSpace.basisFun (NativeBlockCarrier A d e W beta r o) ℂ).toBasis
        (EuclideanSpace.basisFun H ℂ).toBasis
        (matrixToOriginal A d e W hWi beta r hr o).toLinearEquiv.toLinearMap := by
  ext h q
  rw [implementationMatrix_entry,LinearMap.toMatrix_apply]
  simp [EuclideanSpace.basisFun_repr]

lemma implementationMatrix_toEuclideanLin :
    Matrix.toEuclideanLin (implementationMatrix A d e W hWi beta r hr o) =
      (matrixToOriginal A d e W hWi beta r hr o).toLinearEquiv.toLinearMap := by
  rw [implementationMatrix_eq_toMatrix,Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_toMatrix]

/-- First actual rectangular unitarity composite, on the full block carrier. -/
lemma implementationMatrix_conjTranspose_mul :
    (implementationMatrix A d e W hWi beta r hr o)ᴴ * implementationMatrix A d e W hWi beta r hr o = 1 :=
  (EuclideanSpace.basisFun H ℂ).toMatrix_orthonormalBasis_conjTranspose_mul_self
    (originalMatrixBasis A d e W hWi beta r hr o)

/-- Opposite composite, on ORIGINAL H: onto is proved, not merely encoding. -/
lemma implementationMatrix_mul_conjTranspose :
    implementationMatrix A d e W hWi beta r hr o * (implementationMatrix A d e W hWi beta r hr o)ᴴ = 1 :=
  (EuclideanSpace.basisFun H ℂ).toMatrix_orthonormalBasis_self_mul_conjTranspose
    (originalMatrixBasis A d e W hWi beta r hr o)

lemma implementationMatrix_conjTranspose_toEuclideanLin :
    Matrix.toEuclideanLin (implementationMatrix A d e W hWi beta r hr o)ᴴ =
      (matrixToOriginal A d e W hWi beta r hr o).symm.toLinearEquiv.toLinearMap := by
  apply LinearMap.ext
  intro x
  have hc := congrArg
    (fun N : CMatrix (NativeBlockCarrier A d e W beta r o) (NativeBlockCarrier A d e W beta r o) =>
      Matrix.toEuclideanLin N ((matrixToOriginal A d e W hWi beta r hr o).symm x))
    (implementationMatrix_conjTranspose_mul A d e W hWi beta r hr o)
  simp only [Matrix.toLpLin_mul_same,LinearMap.comp_apply,Matrix.toLpLin_one,LinearMap.id_apply] at hc
  rw [implementationMatrix_toEuclideanLin] at hc
  change Matrix.toEuclideanLin (implementationMatrix A d e W hWi beta r hr o)ᴴ
    (matrixToOriginal A d e W hWi beta r hr o
      ((matrixToOriginal A d e W hWi beta r hr o).symm x)) =
    (matrixToOriginal A d e W hWi beta r hr o).symm x at hc
  simpa only [LinearIsometryEquiv.apply_symm_apply] using hc

lemma matrixToOriginal_action (a : A)
    (x : EuclideanSpace ℂ (NativeBlockCarrier A d e W beta r o)) :
    a • matrixToOriginal A d e W hWi beta r hr o x =
      matrixToOriginal A d e W hWi beta r hr o
        (Matrix.toEuclideanLin (NormalForm.leftHom (fun i => Fin (d i))
          (fun i => Fin (multiplicityDimensions A d e W beta r o i))
            (globalReadout A d e W beta r a)) x) := by
  change a • globalTensorUnitary A d e W hWi beta r hr o
    ((tensorMatrixCoordinates A d e W beta r o).symm x) =
      globalTensorUnitary A d e W hWi beta r hr o ((tensorMatrixCoordinates A d e W beta r o).symm _)
  rw [globalTensorUnitary_action]
  apply congrArg (globalTensorUnitary A d e W hWi beta r hr o)
  apply (tensorMatrixCoordinates A d e W beta r o).injective
  rw [tensorMatrixCoordinates_left_action,LinearIsometryEquiv.apply_symm_apply]
  exact ((tensorMatrixCoordinates A d e W beta r o).apply_symm_apply _).symm

/-- EVERY original a, all original rows and all sector/row/multiplicity
columns, including all off-diagonal coefficients. -/
lemma implementationMatrix_intertwines (a : A) :
    (a : CMatrix H H) * implementationMatrix A d e W hWi beta r hr o =
      implementationMatrix A d e W hWi beta r hr o *
        NormalForm.leftHom (fun i => Fin (d i))
          (fun i => Fin (multiplicityDimensions A d e W beta r o i))
            (globalReadout A d e W beta r a) := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  simp only [Matrix.toLpLin_mul_same,LinearMap.comp_apply,implementationMatrix_toEuclideanLin]
  exact matrixToOriginal_action A d e W hWi beta r hr o a x

lemma matrix_compression_original (a : A) :
    (implementationMatrix A d e W hWi beta r hr o)ᴴ * (a : CMatrix H H) *
      implementationMatrix A d e W hWi beta r hr o =
        NormalForm.leftHom (fun i => Fin (d i))
          (fun i => Fin (multiplicityDimensions A d e W beta r o i))
            (globalReadout A d e W beta r a) := by
  rw [Matrix.mul_assoc,implementationMatrix_intertwines,← Matrix.mul_assoc,
    implementationMatrix_conjTranspose_mul,Matrix.one_mul]

lemma matrix_expansion_original (a : A) :
    implementationMatrix A d e W hWi beta r hr o *
      NormalForm.leftHom (fun i => Fin (d i))
        (fun i => Fin (multiplicityDimensions A d e W beta r o i))
          (globalReadout A d e W beta r a) * (implementationMatrix A d e W hWi beta r hr o)ᴴ =
            (a : CMatrix H H) := by
  rw [← implementationMatrix_intertwines,Matrix.mul_assoc,
    implementationMatrix_mul_conjTranspose,Matrix.mul_one]

/-- Actual ambient algebra equivalence, CONSTRUCTED from the actual unitary.
Its explicit rectangular matrix formula is established next, before star. -/
def ambientMatrixReadout : CMatrix H H ≃ₐ[ℂ]
    CMatrix (NativeBlockCarrier A d e W beta r o) (NativeBlockCarrier A d e W beta r o) :=
  ((Matrix.toLpLinAlgEquiv (2 : ENNReal)).trans
    ((matrixToOriginal A d e W hWi beta r hr o).toLinearEquiv.symm.conjAlgEquiv ℂ)).trans
      (Matrix.toLpLinAlgEquiv (2 : ENNReal)).symm

lemma ambientMatrixReadout_apply (M : CMatrix H H) :
    ambientMatrixReadout A d e W hWi beta r hr o M =
      (implementationMatrix A d e W hWi beta r hr o)ᴴ * M * implementationMatrix A d e W hWi beta r hr o := by
  apply Matrix.toEuclideanLin.injective
  change Matrix.toLpLinAlgEquiv (2 : ENNReal)
    ((Matrix.toLpLinAlgEquiv (2 : ENNReal)).symm
      ((matrixToOriginal A d e W hWi beta r hr o).toLinearEquiv.symm.conjAlgEquiv ℂ
        (Matrix.toLpLinAlgEquiv (2 : ENNReal) M))) = _
  rw [AlgEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  change (matrixToOriginal A d e W hWi beta r hr o).symm
      (Matrix.toEuclideanLin M (matrixToOriginal A d e W hWi beta r hr o x)) = _
  simp only [Matrix.toLpLin_mul_same,LinearMap.comp_apply,implementationMatrix_toEuclideanLin,
    implementationMatrix_conjTranspose_toEuclideanLin]
  rfl

lemma ambientMatrixReadout_symm_apply
    (M : CMatrix (NativeBlockCarrier A d e W beta r o) (NativeBlockCarrier A d e W beta r o)) :
    (ambientMatrixReadout A d e W hWi beta r hr o).symm M =
      implementationMatrix A d e W hWi beta r hr o * M * (implementationMatrix A d e W hWi beta r hr o)ᴴ := by
  apply Matrix.toEuclideanLin.injective
  change Matrix.toLpLinAlgEquiv (2 : ENNReal)
    ((Matrix.toLpLinAlgEquiv (2 : ENNReal)).symm
      ((matrixToOriginal A d e W hWi beta r hr o).toLinearEquiv.conjAlgEquiv ℂ
        (Matrix.toLpLinAlgEquiv (2 : ENNReal) M))) = _
  rw [AlgEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  change matrixToOriginal A d e W hWi beta r hr o
    (Matrix.toEuclideanLin M ((matrixToOriginal A d e W hWi beta r hr o).symm x)) = _
  simp only [Matrix.toLpLin_mul_same,LinearMap.comp_apply,implementationMatrix_toEuclideanLin,
    implementationMatrix_conjTranspose_toEuclideanLin]
  rfl

lemma ambientMatrixReadout_star (M : CMatrix H H) :
    ambientMatrixReadout A d e W hWi beta r hr o (star M) =
      star (ambientMatrixReadout A d e W hWi beta r hr o M) := by
  rw [ambientMatrixReadout_apply,ambientMatrixReadout_apply]
  simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- Star preservation has just been proved from the ACTUAL U; an arbitrary
algebra equivalence is not silently relabeled star or unitary. -/
def ambientMatrixStarReadout : CMatrix H H ≃⋆ₐ[ℂ]
    CMatrix (NativeBlockCarrier A d e W beta r o) (NativeBlockCarrier A d e W beta r o) :=
  StarAlgEquiv.ofAlgEquiv (ambientMatrixReadout A d e W hWi beta r hr o)
    (ambientMatrixReadout_star A d e W hWi beta r hr o)

lemma ambientMatrixReadout_original (a : A) :
    ambientMatrixReadout A d e W hWi beta r hr o (a : CMatrix H H) =
      NormalForm.leftHom (fun i => Fin (d i))
        (fun i => Fin (multiplicityDimensions A d e W beta r o i)) (globalReadout A d e W beta r a) := by
  rw [ambientMatrixReadout_apply,matrix_compression_original]

/-- BOTH full image containments into the EXACT owning API; every full
independent tuple M has the actual original preimage Q.symm M. -/
lemma original_matrix_image :
    Set.range (fun a : A => ambientMatrixReadout A d e W hWi beta r hr o (a : CMatrix H H)) =
      (NormalForm.leftAlgebra (fun i => Fin (d i))
        (fun i => Fin (multiplicityDimensions A d e W beta r o i)) : Set _) := by
  ext M
  constructor
  · rintro ⟨a,rfl⟩
    change ambientMatrixReadout A d e W hWi beta r hr o (a : CMatrix H H) ∈
      NormalForm.leftAlgebra (fun i => Fin (d i))
        (fun i => Fin (multiplicityDimensions A d e W beta r o i))
    rw [ambientMatrixReadout_original]
    exact ⟨globalReadout A d e W beta r a,rfl⟩
  · rintro ⟨M,rfl⟩
    refine ⟨(globalReadout A d e W beta r).symm M,?_⟩
    change ambientMatrixReadout A d e W hWi beta r hr o
      ((globalReadout A d e W beta r).symm M : CMatrix H H) =
        NormalForm.leftHom (fun i => Fin (d i))
          (fun i => Fin (multiplicityDimensions A d e W beta r o i)) M
    rw [ambientMatrixReadout_original,AlgEquiv.apply_symm_apply]

/-- Actual owning star-subalgebra equality, constructed by the proved
full all-coefficient image, not dimension matching or a record field. -/
lemma original_starAlgebra_image :
    A.map (StarAlgHomClass.toStarAlgHom (ambientMatrixStarReadout A d e W hWi beta r hr o)) =
      NormalForm.leftStarAlgebra (fun i => Fin (d i))
        (fun i => Fin (multiplicityDimensions A d e W beta r o i)) := by
  ext M
  change (∃ a : CMatrix H H, a ∈ A ∧ ambientMatrixReadout A d e W hWi beta r hr o a = M) ↔ _
  constructor
  · rintro ⟨a,ha,h⟩
    have hrange : M ∈ Set.range (fun a : A => ambientMatrixReadout A d e W hWi beta r hr o (a : CMatrix H H)) :=
      ⟨⟨a,ha⟩,h⟩
    rw [original_matrix_image] at hrange
    exact hrange
  · intro hM
    have hrange : M ∈ Set.range (fun a : A => ambientMatrixReadout A d e W hWi beta r hr o (a : CMatrix H H)) := by
      rw [original_matrix_image]
      exact hM
    obtain ⟨a,ha⟩ := hrange
    exact ⟨a,a.property,ha⟩

end SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm

/-! P1148 SOURCE ONLY. Return to EXACT owning NormalForm commutant/center
consumers, with actual original matrix preimages and all offdiagonal entries.
No new classification fields or second-decomposition uniqueness are assumed. -/
noncomputable section
open scoped BigOperators InnerProductSpace Matrix

namespace SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm
open CentralOrthogonalSectors NativeCyclicFactors OrthonormalFactorCoordinates
open NativeMultiplicity NativeTensorMultiplicity GlobalTensorForm NativeCommutantCenter

universe u
variable {H : Type u} [Fintype H] [DecidableEq H]
variable (A : StarSubalgebra ℂ (CMatrix H H))
variable {n : ℕ} (d : Fin n → ℕ) (e : A ≃ₐ[ℂ] ProductAlgebra d)
variable (W : ∀ i : Fin n, Submodule A (Space H))
variable (hWi : ∀ i, W i ≤ sectorSubmodule A d e i)
variable (beta : ∀ i, OrthonormalBasis (Fin (d i)) ℂ (StarReducibility.complexCarrier A (W i)))
variable (r : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ ≃ₐ[ℂ]
  Module.End ℂ (StarReducibility.complexCarrier A (W i)))
variable (hr : ∀ i M, r i M = cornerRepresentation A d e i (W i) (hWi i) M)
variable (o : ∀ i, Fin (d i))

/-- P1140's genuine native I tensor B action becomes the EXACT owning
rightHom with actual ONB multiplicity matrices, on EVERY coordinate vector. -/
lemma matrixToOriginal_right_action (B : ∀ i, Module.End ℂ (Fiber A d e W beta r o i))
    (x : EuclideanSpace ℂ (NativeBlockCarrier A d e W beta r o)) :
    originalRightBlock A d e W hWi beta r hr o B (matrixToOriginal A d e W hWi beta r hr o x) =
      matrixToOriginal A d e W hWi beta r hr o
        (Matrix.toEuclideanLin (NormalForm.rightHom (fun i => Fin (d i))
          (fun i => Fin (multiplicityDimensions A d e W beta r o i))
            (fun i => multiplicityEndReadout A d e W beta r o i (B i))) x) := by
  change globalTensorUnitary A d e W hWi beta r hr o
      (rightTensorBlock A d e W beta r o B
        ((globalTensorUnitary A d e W hWi beta r hr o).symm
          (globalTensorUnitary A d e W hWi beta r hr o ((tensorMatrixCoordinates A d e W beta r o).symm x)))) =
    globalTensorUnitary A d e W hWi beta r hr o ((tensorMatrixCoordinates A d e W beta r o).symm _)
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply congrArg (globalTensorUnitary A d e W hWi beta r hr o)
  apply (tensorMatrixCoordinates A d e W beta r o).injective
  rw [tensorMatrixCoordinates_right_action,LinearIsometryEquiv.apply_symm_apply]
  exact ((tensorMatrixCoordinates A d e W beta r o).apply_symm_apply _).symm

def OriginalMatrixCommutes (T : CMatrix H H) : Prop := ∀ a : A, T * (a : CMatrix H H) = (a : CMatrix H H) * T

/-- Entire original matrix commutant, transported into EXACT rightAlgebra.
The owning theorem uses independent central selectors AND offdiagonal units. -/
lemma originalMatrixCommutes_iff_owning (T : CMatrix H H) :
    OriginalMatrixCommutes A T ↔ ambientMatrixReadout A d e W hWi beta r hr o T ∈
      NormalForm.rightAlgebra (fun i => Fin (d i)) (fun i => Fin (multiplicityDimensions A d e W beta r o i)) := by
  letI : ∀ i, Nonempty (Fin (d i)) := fun i => ⟨o i⟩
  rw [← NormalForm.commutant_leftHom_iff]
  constructor
  · intro hc M
    have he := congrArg (ambientMatrixReadout A d e W hWi beta r hr o)
      (hc ((globalReadout A d e W beta r).symm M))
    simp only [map_mul,ambientMatrixReadout_original,AlgEquiv.apply_symm_apply] at he
    exact he.symm
  · intro hc a
    apply (ambientMatrixReadout A d e W hWi beta r hr o).injective
    simp only [map_mul,ambientMatrixReadout_original]
    exact (hc (globalReadout A d e W beta r a)).symm

/-- BOTH actual original matrix commutant containments with explicit
preimages for EVERY full tuple of multiplicity matrices. -/
lemma original_matrix_commutant_preimages (T : CMatrix H H) :
    OriginalMatrixCommutes A T ↔
      ∃ B : ∀ i, CMatrix (Fin (multiplicityDimensions A d e W beta r o i))
        (Fin (multiplicityDimensions A d e W beta r o i)),
          T = implementationMatrix A d e W hWi beta r hr o *
            NormalForm.rightHom (fun i => Fin (d i))
              (fun i => Fin (multiplicityDimensions A d e W beta r o i)) B *
                (implementationMatrix A d e W hWi beta r hr o)ᴴ := by
  rw [originalMatrixCommutes_iff_owning A d e W hWi beta r hr o T]
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨B,?_⟩
    have he := congrArg (ambientMatrixReadout A d e W hWi beta r hr o).symm hB
    rw [AlgEquiv.symm_apply_apply,ambientMatrixReadout_symm_apply] at he
    exact he.symm
  · rintro ⟨B,rfl⟩
    rw [← ambientMatrixReadout_symm_apply,AlgEquiv.apply_symm_apply]
    exact ⟨B,rfl⟩

/-- Actual original center membership transported to the EXACT owning
represented ambientCenter, not just an isomorphic abstract scalar algebra. -/
lemma original_center_iff_owning (a : A) :
    a ∈ Subalgebra.center ℂ A ↔ ambientMatrixReadout A d e W hWi beta r hr o (a : CMatrix H H) ∈
      NormalForm.ambientCenter (NormalForm.leftAlgebra (fun i => Fin (d i))
        (fun i => Fin (multiplicityDimensions A d e W beta r o i))) := by
  letI : ∀ i, Nonempty (Fin (d i)) := fun i => ⟨o i⟩
  letI : ∀ i, Nonempty (Fin (multiplicityDimensions A d e W beta r o i)) := fun i =>
    ⟨⟨0,multiplicities_positive A d e W hWi beta r hr o i⟩⟩
  rw [NormalForm.left_center_eq_intersection]
  change a ∈ Subalgebra.center ℂ A ↔
    ambientMatrixReadout A d e W hWi beta r hr o (a : CMatrix H H) ∈
      NormalForm.leftAlgebra (fun i => Fin (d i)) (fun i => Fin (multiplicityDimensions A d e W beta r o i)) ∧
    ambientMatrixReadout A d e W hWi beta r hr o (a : CMatrix H H) ∈
      NormalForm.rightAlgebra (fun i => Fin (d i)) (fun i => Fin (multiplicityDimensions A d e W beta r o i))
  have hleft : ambientMatrixReadout A d e W hWi beta r hr o (a : CMatrix H H) ∈
      NormalForm.leftAlgebra (fun i => Fin (d i)) (fun i => Fin (multiplicityDimensions A d e W beta r o i)) :=
    ⟨globalReadout A d e W beta r a,(ambientMatrixReadout_original A d e W hWi beta r hr o a).symm⟩
  simp only [hleft,true_and]
  rw [← originalMatrixCommutes_iff_owning A d e W hWi beta r hr o (a : CMatrix H H),Subalgebra.mem_center_iff]
  constructor
  · intro hc b
    exact (congrArg (fun a : A => (a : CMatrix H H)) (hc b)).symm
  · intro hc b
    apply Subtype.ext
    exact (hc b).symm

end SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm

/-! P1255 SOURCE ONLY, uncompiled. Total original finite-H construction.
SectorData records primitive native choices, not a global normal form target.
CompleteReturn is OUTPUT: every field is constructed below from the generic
P1132/P1148 producers. Existence assumes only the original represented A.
The positive producer and its source closure remain uncompiled dependencies. -/
noncomputable section
open scoped BigOperators InnerProductSpace TensorProduct Matrix

namespace SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm
open CentralOrthogonalSectors NativeCyclicFactors OrthonormalFactorCoordinates
open NativeMultiplicity NativeTensorMultiplicity GlobalTensorForm NativeMatrixNormalForm

universe u
variable {H : Type u} [Fintype H] [DecidableEq H]
section CanonicalGeometry
local instance totalAmbientInner : InnerProductSpace ℂ (Space H) :=
  PiLp.innerProductSpace (fun _ : H => ℂ)
variable (A : StarSubalgebra ℂ (CMatrix H H))

/-- Primitive SAME-family choices. No G, U, full image, commutant, center or
uniqueness conclusion occurs among these fields. Existence is proved below. -/
structure SectorData where
  n : ℕ
  d : Fin n → ℕ
  e : A ≃ₐ[ℂ] ProductAlgebra d
  factor_nonzero : ∀ i, NeZero (d i)
  W : ∀ i : Fin n, Submodule A (Space H)
  hWi : ∀ i, W i ≤ sectorSubmodule A d e i
  simple : ∀ i, IsSimpleModule A (W i)
  beta : ∀ i, OrthonormalBasis (Fin (d i)) ℂ (StarReducibility.complexCarrier A (W i))
  r : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ ≃ₐ[ℂ]
    Module.End ℂ (StarReducibility.complexCarrier A (W i))
  hr : ∀ i M, r i M = cornerRepresentation A d e i (W i) (hWi i) M
  o : ∀ i, Fin (d i)

variable {A}
namespace SectorData
variable (S : SectorData A)
abbrev m := multiplicityDimensions A S.d S.e S.W S.beta S.r S.o
abbrev T := TensorSum A S.d S.e S.W S.beta S.r S.o
abbrev B := NativeBlockCarrier A S.d S.e S.W S.beta S.r S.o
abbrev Q := globalReadout A S.d S.e S.W S.beta S.r
abbrev G := globalTensorUnitary A S.d S.e S.W S.hWi S.beta S.r S.hr S.o
abbrev U := implementationMatrix A S.d S.e S.W S.hWi S.beta S.r S.hr S.o
abbrev R := ambientMatrixReadout A S.d S.e S.W S.hWi S.beta S.r S.hr S.o
abbrev Rstar := ambientMatrixStarReadout A S.d S.e S.W S.hWi S.beta S.r S.hr S.o

/-- Occupied factors stay positive. For empty H the quantified index is empty. -/
theorem multiplicity_positive : ∀ i, 0 < S.m i :=
  multiplicities_positive A S.d S.e S.W S.hWi S.beta S.r S.hr S.o

theorem dimension : Fintype.card H = ∑ i, S.d i * S.m i :=
  global_dimension A S.d S.e S.W S.hWi S.beta S.r S.hr S.o

/-- Correct total replacement for the positive wrapper's 0<n. This is
DERIVED from the actual unitary dimension identity and positive factors. -/
theorem zero_sectors_iff_empty : S.n = 0 ↔ IsEmpty H := by
  constructor
  · intro hn
    letI : IsEmpty (Fin S.n) :=
      ⟨fun i => Nat.not_lt_zero i.val (hn ▸ i.isLt)⟩
    apply Fintype.card_eq_zero_iff.mp
    simpa using S.dimension
  · intro hH
    by_contra hn
    let i : Fin S.n := ⟨0,Nat.pos_of_ne_zero hn⟩
    have hd : 0 < S.d i := lt_of_le_of_lt (Nat.zero_le (S.o i).val) (S.o i).isLt
    have hp : 0 < S.d i * S.m i := Nat.mul_pos hd (S.multiplicity_positive i)
    have hle : S.d i * S.m i ≤ ∑ j, S.d j * S.m j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (S.d j * S.m j)) (Finset.mem_univ i)
    have hz : (∑ j, S.d j * S.m j) = 0 :=
      S.dimension.symm.trans (Fintype.card_eq_zero_iff.mpr hH)
    rw [hz] at hle
    exact (Nat.not_lt_zero _) (lt_of_lt_of_le hp hle)
end SectorData

/-- Full matched global/tensor AND owning matrix return. This record is a
constructed output, never a premise of exists_total_normal_form. All matrix
fields use exactly the SAME S as the global tensor fields. -/
structure CompleteReturn (S : SectorData A) where
  zero_sectors_iff_empty : S.n = 0 ↔ IsEmpty H
  multiplicity_positive : ∀ i, 0 < S.m i
  dimension : Fintype.card H = ∑ i, S.d i * S.m i
  readout_star : ∀ a : A, S.Q (star a) = star (S.Q a)
  G : S.T ≃ₗᵢ[ℂ] Space H
  G_canonical : G = S.G
  G_apply : ∀ z, G z = ∑ i,
    (tensorSectorUnitary A S.d S.e S.W S.hWi S.beta S.r S.hr S.o i (z i) : Space H)
  G_symm : ∀ x i, G.symm x i =
    (tensorSectorUnitary A S.d S.e S.W S.hWi S.beta S.r S.hr S.o i).symm
      ⟨sectorIdempotent A S.d S.e i • x,sector_action_mem A S.d S.e i x⟩
  G_inner : ∀ z w, inner ℂ (G z) (G w) = inner ℂ z w
  G_action : ∀ a z, a • G z =
    G (blockTensorAction A S.d S.e S.W S.beta S.r S.o (S.Q a) z)
  G_full : ∀ M z, S.Q.symm M • G z =
    G (blockTensorAction A S.d S.e S.W S.beta S.r S.o M z)
  operator_image : Set.range (globalConjugatedAction A S.d S.e S.W S.beta S.r S.o G) =
    Set.range (blockTensorAction A S.d S.e S.W S.beta S.r S.o)
  U : CMatrix H S.B
  U_canonical : U = S.U
  U_left : Uᴴ * U = 1
  U_right : U * Uᴴ = 1
  compression : ∀ a : A, Uᴴ * (a : CMatrix H H) * U =
    NormalForm.leftHom (fun i => Fin (S.d i)) (fun i => Fin (S.m i)) (S.Q a)
  expansion : ∀ M : ProductAlgebra S.d, (S.Q.symm M : CMatrix H H) =
    U * NormalForm.leftHom (fun i => Fin (S.d i)) (fun i => Fin (S.m i)) M * Uᴴ
  matrix_image : Set.range (fun a : A => S.R (a : CMatrix H H)) =
    (NormalForm.leftAlgebra (fun i => Fin (S.d i)) (fun i => Fin (S.m i)) : Set _)
  starAlgebra_image : A.map (StarAlgHomClass.toStarAlgHom S.Rstar) =
    NormalForm.leftStarAlgebra (fun i => Fin (S.d i)) (fun i => Fin (S.m i))
  commutant : ∀ T : CMatrix H H, OriginalMatrixCommutes A T ↔
    ∃ B : ∀ i, CMatrix (Fin (S.m i)) (Fin (S.m i)),
      T = U * NormalForm.rightHom (fun i => Fin (S.d i)) (fun i => Fin (S.m i)) B * Uᴴ
  center : ∀ a : A, a ∈ Subalgebra.center ℂ A ↔ S.R (a : CMatrix H H) ∈
    NormalForm.ambientCenter (NormalForm.leftAlgebra
      (fun i => Fin (S.d i)) (fun i => Fin (S.m i)))

/-- Every global target field is supplied by its existing constructive
producer. This function does not take a target-shaped hypothesis. -/
def assemble (S : SectorData A) : CompleteReturn S where
  zero_sectors_iff_empty := S.zero_sectors_iff_empty
  multiplicity_positive := S.multiplicity_positive
  dimension := S.dimension
  readout_star := globalReadout_star A S.d S.e S.W S.hWi S.beta S.r S.hr
  G := S.G
  G_canonical := rfl
  G_apply := globalTensorUnitary_apply A S.d S.e S.W S.hWi S.beta S.r S.hr S.o
  G_symm := globalTensorUnitary_symm_apply A S.d S.e S.W S.hWi S.beta S.r S.hr S.o
  G_inner := globalTensorUnitary_inner A S.d S.e S.W S.hWi S.beta S.r S.hr S.o
  G_action := globalTensorUnitary_action A S.d S.e S.W S.hWi S.beta S.r S.hr S.o
  G_full := globalTensorUnitary_full_image A S.d S.e S.W S.hWi S.beta S.r S.hr S.o
  operator_image := global_operator_image A S.d S.e S.W S.hWi S.beta S.r S.hr S.o
  U := S.U
  U_canonical := rfl
  U_left := implementationMatrix_conjTranspose_mul A S.d S.e S.W S.hWi S.beta S.r S.hr S.o
  U_right := implementationMatrix_mul_conjTranspose A S.d S.e S.W S.hWi S.beta S.r S.hr S.o
  compression := matrix_compression_original A S.d S.e S.W S.hWi S.beta S.r S.hr S.o
  expansion := by
    intro M
    have h := matrix_expansion_original A S.d S.e S.W S.hWi S.beta S.r S.hr S.o (S.Q.symm M)
    rw [AlgEquiv.apply_symm_apply] at h
    exact h.symm
  matrix_image := original_matrix_image A S.d S.e S.W S.hWi S.beta S.r S.hr S.o
  starAlgebra_image := original_starAlgebra_image A S.d S.e S.W S.hWi S.beta S.r S.hr S.o
  commutant := original_matrix_commutant_preimages A S.d S.e S.W S.hWi S.beta S.r S.hr S.o
  center := original_center_iff_owning A S.d S.e S.W S.hWi S.beta S.r S.hr S.o

variable (A)
/-- Explicit zero primitive family; every dependent sector field eliminates
Fin 0. The algebra readout is the ACTUAL empty original-A equivalence. -/
def emptySectorData [IsEmpty H] : SectorData A where
  n := 0
  d := fun _ => 0
  e := emptyGlobalReadout A
  factor_nonzero := fun i => Fin.elim0 i
  W := fun i => Fin.elim0 i
  hWi := fun i => Fin.elim0 i
  simple := fun i => Fin.elim0 i
  beta := fun i => Fin.elim0 i
  r := fun i => Fin.elim0 i
  hr := fun i => Fin.elim0 i
  o := fun i => Fin.elim0 i

def emptyCompleteReturn [IsEmpty H] : CompleteReturn (emptySectorData A) :=
  assemble (emptySectorData A)

/-- The zero branch exposes actual zero operators in the SAME native API,
not just existence of some unrelated empty-product form. -/
theorem empty_matrix_is_zero [IsEmpty H] : (emptyCompleteReturn A).U = 0 := by
  ext h q
  exact isEmptyElim h

theorem empty_global_is_zero [IsEmpty H] (z : (emptySectorData A).T) :
    (emptyCompleteReturn A).G z = 0 := by
  ext h
  exact isEmptyElim h

/-- Original arbitrary A is the only scientific input. Positive SOURCE
construction supplies actual primitive choices; empty H supplies the actual
zero family. No branch merely assumes that a full normal form exists. -/
theorem exists_total_normal_form : Nonempty (Σ S : SectorData A, CompleteReturn S) := by
  classical
  by_cases hH : Nonempty H
  · letI : Nonempty H := hH
    obtain ⟨n,d,e,hn,hd,W,hWi,beta,r,hr,o,hSimple,hpos,hdim,hstar,
      G,hG,hInv,hInner,hAction,hFull,hImage⟩ := exists_actual_global_tensor_normal_form A
    let S : SectorData A := ⟨n,d,e,hd,W,hWi,hSimple,beta,r,hr,o⟩
    exact ⟨⟨S,assemble S⟩⟩
  · letI : IsEmpty H := ⟨fun h => hH ⟨h⟩⟩
    exact ⟨⟨emptySectorData A,emptyCompleteReturn A⟩⟩

end CanonicalGeometry
end SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm

/-! P1255 SOURCE ONLY. Empty original-H uniqueness at the ACTUAL P1158
FullForm comparison API. Positive-factor full forms have EMPTY sector index;
there is no choice of a positive occupied sector on zero H. We construct the
empty permutation and factor/multiplicity unitary families, then prove an
identity for the whole actual original-frame change. -/
noncomputable section
open scoped BigOperators Matrix InnerProductSpace TensorProduct
namespace SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness
open PiLpBlockCommutant

universe u v w t s
variable {H : Type u} [Fintype H] [DecidableEq H] [IsEmpty H]
variable {A : StarSubalgebra C (Matrix H H C)}
variable {I : Type v} [Fintype I] [DecidableEq I] {d : I → ℕ}
variable {K : I → Type w} [∀ i, NormedAddCommGroup (K i)]
  [∀ i, InnerProductSpace C (K i)] [∀ i, FiniteDimensional C (K i)]
variable {J : Type t} [Fintype J] [DecidableEq J] {e : J → ℕ}
variable {L : J → Type s} [∀ j, NormedAddCommGroup (L j)]
  [∀ j, InnerProductSpace C (L j)] [∀ j, FiniteDimensional C (L j)]
variable (F : FullForm A d K) (F' : FullForm A e L)
variable (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j)

include F hd in
/-- A positive factor would give a nonzero selector in the full readout,
but original A is genuinely subsingleton when H is empty. No occupancy or
comparison conclusion is assumed. This even avoids a multiplicity premise. -/
theorem FullForm.index_isEmpty_of_empty : IsEmpty I := by
  refine ⟨fun i => ?_⟩
  apply selector_nonzero hd i
  have hz : F.readout.symm (selector d i) = 0 := Subsingleton.elim _ _
  have h := congrArg F.readout hz
  simpa only [F.readout.apply_symm_apply,map_zero] using h

include F hd in
/-- In particular an n>0 full form of positive factors cannot exist on
empty H. The valid zero form instead has n=0 and vacuous positive factors. -/
theorem FullForm.no_nonempty_sector_index [Nonempty I] : False := by
  letI : IsEmpty I := F.index_isEmpty_of_empty hd
  obtain ⟨i⟩ := ‹Nonempty I›
  exact isEmptyElim i

def emptyFormPermutation : I ≃ J := by
  letI : IsEmpty I := F.index_isEmpty_of_empty hd
  letI : IsEmpty J := F'.index_isEmpty_of_empty he
  exact Equiv.equivOfIsEmpty I J

def emptyFactorUnitaries (i : I) :
    EuclideanSpace C (Fin (d i)) ≃ₗᵢ[C]
      EuclideanSpace C (Fin (e (emptyFormPermutation F F' hd he i))) := by
  letI : IsEmpty I := F.index_isEmpty_of_empty hd
  exact isEmptyElim i

def emptyMultiplicityUnitaries (i : I) :
    K i ≃ₗᵢ[C] L (emptyFormPermutation F F' hd he i) := by
  letI : IsEmpty I := F.index_isEmpty_of_empty hd
  exact isEmptyElim i

/-- The actual coordinate map uses the same permutation/row-unitary pattern
as P1158 baseChange. The empty families contain no fictitious implementer. -/
def emptyCoordinateChange : Carrier d K ≃ₗᵢ[C] Carrier e L :=
  (LinearIsometryEquiv.piLpCongrRight 2 (fun i =>
    rowUnitary (emptyFactorUnitaries F F' hd he i)
      (emptyMultiplicityUnitaries F F' hd he i))).trans
    (dependentReindex (Rows e L) (emptyFormPermutation F F' hd he))

theorem empty_factor_multiplicity_dimensions (i : I) :
    d i = e (emptyFormPermutation F F' hd he i) ∧
      Module.finrank C (K i) =
        Module.finrank C (L (emptyFormPermutation F F' hd he i)) := by
  letI : IsEmpty I := F.index_isEmpty_of_empty hd
  exact isEmptyElim i

/-- Whole actual coordinate-change equality, rather than only a vacuous
per-sector formula. Both original given frames occur in this statement. -/
theorem empty_actualChange_factorization (x : Carrier d K) :
    F.actualChange F' x = emptyCoordinateChange F F' hd he x := by
  letI : IsEmpty J := F'.index_isEmpty_of_empty he
  apply PiLp.ext
  intro j
  exact isEmptyElim j

theorem empty_actual_original_frame_return (x : StarReducibility.Space H) :
    F'.frame.symm x = emptyCoordinateChange F F' hd he (F.frame.symm x) := by
  have h := empty_actualChange_factorization F F' hd he (F.frame.symm x)
  simpa only [FullForm.actualChange,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply] using h

/-- Exact tensor comparison formula at P1158's original FullForm API. -/
theorem empty_actualChange_tensor_formula (x : Carrier d K) (i : I) :
    F.actualChange F' x (emptyFormPermutation F F' hd he i) =
      HilbertTensorPi.tensorPiUnitary (Fin (e (emptyFormPermutation F F' hd he i)))
        (L (emptyFormPermutation F F' hd he i))
        (TensorProduct.congrIsometry (emptyFactorUnitaries F F' hd he i)
          (emptyMultiplicityUnitaries F F' hd he i)
          ((HilbertTensorPi.tensorPiUnitary (Fin (d i)) (K i)).symm (x i))) := by
  letI : IsEmpty I := F.index_isEmpty_of_empty hd
  exact isEmptyElim i

/-- Sector matching is actually unique; there are no choices on an empty
index, irrespective of how a second valid form was constructed. -/
theorem empty_sector_permutation_unique (τ : I ≃ J) :
    τ = emptyFormPermutation F F' hd he := by
  letI : IsEmpty I := F.index_isEmpty_of_empty hd
  apply Equiv.ext
  intro i
  exact isEmptyElim i

end SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness

namespace SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness
universe u v
variable {H : Type u} [Fintype H] [DecidableEq H] [IsEmpty H]
variable {I : Type v} [Fintype I] [DecidableEq I]

/-- Image-only rectangular matrix forms need no supplied algebra readout
for this zero-case exclusion. The actual UᴴU=1 equation and positive factor
and multiplicity sizes already force the sector index empty. -/
theorem empty_rectangular_index_isEmpty (d m : I → ℕ)
    (U : Matrix H (NormalForm.Carrier (fun i => Fin (d i)) (fun i => Fin (m i))) ℂ)
    (hU : Uᴴ * U = 1) (hd : ∀ i, 0 < d i) (hm : ∀ i, 0 < m i) : IsEmpty I := by
  refine ⟨fun i => ?_⟩
  let q : NormalForm.Carrier (fun i => Fin (d i)) (fun i => Fin (m i)) :=
    ⟨i,(⟨0,hd i⟩,⟨0,hm i⟩)⟩
  have h := congrArg (fun M => M q q) hU
  have h01 : (0 : ℂ) = 1 := by simpa [Matrix.mul_apply] using h
  exact zero_ne_one h01

end SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness

/-! P1255 SOURCE ONLY. The total existence output supplies the ACTUAL P1158
FullForm data. Its frame/readout are not an extra input for existence. Generic
P1158 uniqueness applies without a Nonempty H or Nonempty sector hypothesis;
the separate zero comparison gives an explicit empty permutation/frame map. -/
noncomputable section
open scoped BigOperators Matrix InnerProductSpace TensorProduct
namespace SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm
open CentralOrthogonalSectors GlobalTensorForm NativeMultiplicity
open IntrinsicUniqueness PiLpBlockCommutant

universe u v w
variable {H : Type u} [Fintype H] [DecidableEq H]
section CanonicalGeometry
local instance comparisonAmbientInner : InnerProductSpace ℂ (Space H) :=
  PiLp.innerProductSpace (fun _ : H => ℂ)
variable {A : StarSubalgebra ℂ (CMatrix H H)}
variable (S : SectorData A)

abbrev NativeFiber (i : Fin S.n) := ↥(Fiber A S.d S.e S.W S.beta S.r S.o i)

/-- The constructed total tensor form becomes exactly the established
arbitrary-form comparison input, with the SAME readout and original frame. -/
def constructedFullForm : FullForm A S.d (NativeFiber S) :=
  fullFormOfTensor (A := A) (d := S.d) (K := NativeFiber S) S.Q S.G (by
    intro a z
    exact globalTensorUnitary_action A S.d S.e S.W S.hWi S.beta S.r S.hr S.o a z)

theorem constructed_factor_positive (i : Fin S.n) : 0 < S.d i :=
  lt_of_le_of_lt (Nat.zero_le (S.o i).val) (S.o i).isLt

theorem constructed_fiber_nonzero (i : Fin S.n) :
    ∃ k : NativeFiber S i, k ≠ 0 :=
  ⟨multiplicityVector A S.d S.e i (S.W i) (S.hWi i) (S.beta i) (S.r i) (S.hr i) (S.o i),
    multiplicityVector_ne_zero A S.d S.e i (S.W i) (S.hWi i)
      (S.beta i) (S.r i) (S.hr i) (S.o i)⟩

variable {J : Type v} [Fintype J] [DecidableEq J] {e : J → ℕ}
variable {L : J → Type w} [∀ j, NormedAddCommGroup (L j)]
  [∀ j, InnerProductSpace ℂ (L j)] [∀ j, FiniteDimensional ℂ (L j)]
variable (F' : FullForm A e L) (hL : ∀ j, ∃ l : L j, l ≠ 0) (he : ∀ j, 0 < e j)

include hL he in
/-- Total-H comparison with ANY second valid full form of the same original
A. Returns matched dimensions and the exact given original-frame readout,
not an independently chosen intertwiner. All positive sector premises are
quantified over the possibly empty sector indices. -/
theorem constructed_vs_arbitrary_full_form :
    ∃ (σ : Fin S.n ≃ J)
      (U : ∀ i, EuclideanSpace ℂ (Fin (S.d i)) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin (e (σ i))))
      (V : ∀ i, NativeFiber S i ≃ₗᵢ[ℂ] L (σ i)),
      (∀ i, S.d i = e (σ i) ∧
        Module.finrank ℂ (NativeFiber S i) = Module.finrank ℂ (L (σ i))) ∧
      ∀ (x : Space H) (i : Fin S.n),
        F'.frame.symm x (σ i) =
          HilbertTensorPi.tensorPiUnitary (Fin (e (σ i))) (L (σ i))
            (TensorProduct.congrIsometry (U i) (V i)
              ((HilbertTensorPi.tensorPiUnitary (Fin (S.d i)) (NativeFiber S i)).symm
                ((constructedFullForm S).frame.symm x i))) := by
  let F := constructedFullForm S
  let hK := constructed_fiber_nonzero S
  let hd := constructed_factor_positive S
  refine ⟨matching F F' hK hL hd he,
    factorUnitary F F' hK hL hd he,finalMultiplicity F F' hK hL hd he,?_,?_⟩
  · exact matched_pairs F F' hK hL hd he
  · intro x i
    have h := actualChange_tensor_formula F F' hK hL hd he (F.frame.symm x) i
    simpa only [FullForm.actualChange,LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply] using h

/-- Explicit zero branch at the exact constructed-versus-arbitrary API. -/
theorem constructed_empty_original_frame_return [IsEmpty H] (x : Space H) :
    F'.frame.symm x =
      emptyCoordinateChange (constructedFullForm S) F'
        (constructed_factor_positive S) he ((constructedFullForm S).frame.symm x) :=
  empty_actual_original_frame_return (constructedFullForm S) F'
    (constructed_factor_positive S) he x

end CanonicalGeometry
end SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm

/-! P1649 NEW SOURCE PROOFS. Ambient transport is independent of finite
classification. The original-A instances below use the actual S.R produced
from the native global unitary, with both factor nonemptiness witnesses
derived from this same primitive S. Empty H is included. -/
noncomputable section
open scoped BigOperators Matrix

namespace SixBirdsQGGR.OperatorAlgebra.ClassificationTransport

section Generic
variable {R V W : Type*} [CommSemiring R] [Semiring V] [Semiring W]
  [Algebra R V] [Algebra R W]

/-- Centralizer transport uses surjectivity on the ambient algebra as well
as injectivity and multiplication preservation. No representation hypothesis. -/
theorem map_centralizer (E : V ≃ₐ[R] W) (S : Subalgebra R V) :
    (Subalgebra.centralizer R (S : Set V)).map E.toAlgHom =
      Subalgebra.centralizer R (S.map E.toAlgHom : Set W) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change x ∈ Subalgebra.centralizer R (S : Set V) at hx
    change E x ∈ Subalgebra.centralizer R (S.map E.toAlgHom : Set W)
    rw [Subalgebra.mem_centralizer_iff] at hx ⊢
    rintro _ ⟨z,hz,rfl⟩
    simpa only [map_mul] using congrArg E (hx z hz)
  · intro hy
    refine ⟨E.symm y,?_,E.apply_symm_apply y⟩
    change E.symm y ∈ Subalgebra.centralizer R (S : Set V)
    rw [Subalgebra.mem_centralizer_iff] at hy ⊢
    intro z hz
    apply E.injective
    simpa only [map_mul,AlgEquiv.apply_symm_apply] using
      hy (E z) ⟨z,hz,rfl⟩

theorem map_sup (E : V ≃ₐ[R] W) (S T : Subalgebra R V) :
    (S ⊔ T).map E.toAlgHom = S.map E.toAlgHom ⊔ T.map E.toAlgHom :=
  Algebra.map_sup E.toAlgHom S T

end Generic

section Matrix
variable {I J : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

/-- Transport of the actual center embedded in the ambient matrix algebra. -/
theorem map_ambientCenter (E : CMatrix I I ≃ₐ[ℂ] CMatrix J J)
    (S : Subalgebra ℂ (CMatrix I I)) :
    (NormalForm.ambientCenter S).map E.toAlgHom =
      NormalForm.ambientCenter (S.map E.toAlgHom) := by
  calc
    (NormalForm.ambientCenter S).map E.toAlgHom =
        (S ⊓ Subalgebra.centralizer ℂ (S : Set _)).map E.toAlgHom := by
      rw [NormalForm.ambientCenter_eq_inf]
    _ = S.map E.toAlgHom ⊓
        (Subalgebra.centralizer ℂ (S : Set _)).map E.toAlgHom :=
      Algebra.map_inf E.toAlgHom E.injective _ _
    _ = S.map E.toAlgHom ⊓
        Subalgebra.centralizer ℂ (S.map E.toAlgHom : Set _) := by
      rw [map_centralizer]
    _ = NormalForm.ambientCenter (S.map E.toAlgHom) :=
      (NormalForm.ambientCenter_eq_inf _).symm

/-- The same actual ambient map restricts to an isomorphism on each
subalgebra and therefore preserves its complex dimension. -/
theorem finrank_map (E : CMatrix I I ≃ₐ[ℂ] CMatrix J J)
    (S : Subalgebra ℂ (CMatrix I I)) :
    Module.finrank ℂ S = Module.finrank ℂ (S.map E.toAlgHom) :=
  (Subalgebra.equivMapOfInjective S E.toAlgHom E.injective).toLinearEquiv.finrank_eq

end Matrix
end SixBirdsQGGR.OperatorAlgebra.ClassificationTransport

namespace SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm
open CentralOrthogonalSectors NativeMatrixNormalForm ClassificationTransport

universe u
variable {H : Type u} [Fintype H] [DecidableEq H]
variable {A : StarSubalgebra ℂ (CMatrix H H)} (S : SectorData A)

/-- Both containments use the actual native ambient matrix readout, not
an arbitrary equivalence assigned the desired image. -/
theorem original_algebra_map :
    A.toSubalgebra.map S.R.toAlgHom =
      NormalForm.leftAlgebra (fun i => Fin (S.d i)) (fun i => Fin (S.m i)) := by
  ext M
  change (∃ x ∈ A.toSubalgebra, S.R x = M) ↔ _
  constructor
  · rintro ⟨x,hx,h⟩
    have hm : M ∈ Set.range (fun a : A => S.R (a : CMatrix H H)) :=
      ⟨⟨x,hx⟩,h⟩
    rw [original_matrix_image A S.d S.e S.W S.hWi S.beta S.r S.hr S.o] at hm
    exact hm
  · intro hm
    have hr : M ∈ Set.range (fun a : A => S.R (a : CMatrix H H)) := by
      rw [original_matrix_image A S.d S.e S.W S.hWi S.beta S.r S.hr S.o]
      exact hm
    obtain ⟨a,ha⟩ := hr
    exact ⟨a,a.property,ha⟩

/-- Whole original commutant as an equality of actual ambient subalgebras. -/
theorem original_commutant_map :
    (Subalgebra.centralizer ℂ (A.toSubalgebra : Set (CMatrix H H))).map S.R.toAlgHom =
      NormalForm.rightAlgebra (fun i => Fin (S.d i)) (fun i => Fin (S.m i)) := by
  letI : ∀ i, Nonempty (Fin (S.d i)) := fun i => ⟨S.o i⟩
  rw [ClassificationTransport.map_centralizer,original_algebra_map,
    NormalForm.centralizer_left]

include S in
/-- First exact missing readout: original A is the commutant of its
whole original commutant. Multiplicity nonemptiness is derived, including
the vacuous family in the actual empty-H branch. -/
theorem original_mutual_commutant :
    Subalgebra.centralizer ℂ
      (↑(Subalgebra.centralizer ℂ (A.toSubalgebra : Set (CMatrix H H))) :
        Set (CMatrix H H)) = A.toSubalgebra := by
  letI : ∀ i, Nonempty (Fin (S.m i)) := fun i =>
    ⟨⟨0,S.multiplicity_positive i⟩⟩
  apply Subalgebra.map_injective (f := S.R.toAlgHom) S.R.injective
  rw [ClassificationTransport.map_centralizer,original_commutant_map,
    original_algebra_map,NormalForm.centralizer_right]

/-- Second exact missing readout: the join is the sector-preserving full
block algebra under the SAME original-to-normal-form map. In general this
is not the entire ambient matrix algebra. -/
theorem original_generated_map :
    (A.toSubalgebra ⊔ Subalgebra.centralizer ℂ (A.toSubalgebra : Set (CMatrix H H))).map
      S.R.toAlgHom =
        (NormalForm.nativeHom (fun i => Fin (S.d i))
          (fun i => Fin (S.m i))).range := by
  rw [ClassificationTransport.map_sup,original_algebra_map,
    original_commutant_map,NormalForm.left_sup_right]

/-- Third exact missing readout: actual embedded original center. -/
theorem original_ambient_center_map :
    (NormalForm.ambientCenter A.toSubalgebra).map S.R.toAlgHom =
      NormalForm.ambientCenter (NormalForm.leftAlgebra
        (fun i => Fin (S.d i)) (fun i => Fin (S.m i))) := by
  rw [ClassificationTransport.map_ambientCenter,original_algebra_map]

include S in
/-- Fourth exact missing readout: original generated algebra equals the
commutant of the actual embedded original center. -/
theorem original_generated_eq_center_commutant :
    A.toSubalgebra ⊔ Subalgebra.centralizer ℂ (A.toSubalgebra : Set (CMatrix H H)) =
      Subalgebra.centralizer ℂ
        (NormalForm.ambientCenter A.toSubalgebra : Set (CMatrix H H)) := by
  letI : ∀ i, Nonempty (Fin (S.d i)) := fun i => ⟨S.o i⟩
  letI : ∀ i, Nonempty (Fin (S.m i)) := fun i =>
    ⟨⟨0,S.multiplicity_positive i⟩⟩
  apply Subalgebra.map_injective (f := S.R.toAlgHom) S.R.injective
  rw [ClassificationTransport.map_sup,original_algebra_map,original_commutant_map,
    ClassificationTransport.map_centralizer,original_ambient_center_map]
  exact NormalForm.left_sup_right_eq_center_commutant _ _

theorem original_finrank_algebra :
    Module.finrank ℂ A.toSubalgebra = ∑ i, (S.d i)^2 := by
  letI : ∀ i, Nonempty (Fin (S.m i)) := fun i =>
    ⟨⟨0,S.multiplicity_positive i⟩⟩
  rw [ClassificationTransport.finrank_map S.R A.toSubalgebra,original_algebra_map,
    NormalForm.finrank_left]
  simp only [Fintype.card_fin]

theorem original_finrank_commutant :
    Module.finrank ℂ ↥(Subalgebra.centralizer ℂ (A.toSubalgebra : Set (CMatrix H H))) =
      ∑ i, (S.m i)^2 := by
  letI : ∀ i, Nonempty (Fin (S.d i)) := fun i => ⟨S.o i⟩
  rw [ClassificationTransport.finrank_map S.R,original_commutant_map,
    NormalForm.finrank_right]
  simp only [Fintype.card_fin]

theorem original_finrank_generated :
    Module.finrank ℂ
      ↥(A.toSubalgebra ⊔ Subalgebra.centralizer ℂ (A.toSubalgebra : Set (CMatrix H H))) =
        ∑ i, (S.d i * S.m i)^2 := by
  rw [ClassificationTransport.finrank_map S.R,original_generated_map,
    NormalForm.finrank_native]
  simp only [Fintype.card_fin]

theorem original_finrank_center :
    Module.finrank ℂ (Subalgebra.center ℂ A.toSubalgebra) = S.n := by
  letI : ∀ i, Nonempty (Fin (S.d i)) := fun i => ⟨S.o i⟩
  letI : ∀ i, Nonempty (Fin (S.m i)) := fun i =>
    ⟨⟨0,S.multiplicity_positive i⟩⟩
  rw [NormalForm.finrank_center_eq_ambient,ClassificationTransport.finrank_map S.R,
    original_ambient_center_map,← NormalForm.finrank_center_eq_ambient,
    NormalForm.finrank_left_center]
  exact Fintype.card_fin S.n

variable (A)
/-- Original A alone supplies S and CompleteReturn through the actual
global producer and assemble. The four additional conclusions are DERIVED
above; none is a field assumed by an existence constructor. Second-form
comparison remains constructed_vs_arbitrary_full_form for this same S. -/
theorem exists_total_classification :
    ∃ S : SectorData A, Nonempty (CompleteReturn S) ∧
      Subalgebra.centralizer ℂ
        (↑(Subalgebra.centralizer ℂ (A.toSubalgebra : Set (CMatrix H H))) :
          Set (CMatrix H H)) = A.toSubalgebra ∧
      (A.toSubalgebra ⊔ Subalgebra.centralizer ℂ (A.toSubalgebra : Set (CMatrix H H))).map
        S.R.toAlgHom =
          (NormalForm.nativeHom (fun i => Fin (S.d i))
            (fun i => Fin (S.m i))).range ∧
      (NormalForm.ambientCenter A.toSubalgebra).map S.R.toAlgHom =
        NormalForm.ambientCenter (NormalForm.leftAlgebra
          (fun i => Fin (S.d i)) (fun i => Fin (S.m i))) ∧
      A.toSubalgebra ⊔ Subalgebra.centralizer ℂ (A.toSubalgebra : Set (CMatrix H H)) =
        Subalgebra.centralizer ℂ
          (NormalForm.ambientCenter A.toSubalgebra : Set (CMatrix H H)) := by
  obtain ⟨⟨S,hS⟩⟩ := exists_total_normal_form A
  exact ⟨S,⟨hS⟩,original_mutual_commutant S,original_generated_map S,
    original_ambient_center_map S,original_generated_eq_center_commutant S⟩

end SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm


/-! FORECAST / REQUEST ONLY. This file has not been run.
The old requests below are restricted to this owner's seven science bodies;
P1502's independently owned roots are imported, not duplicated here.
Future acceptance requires actual full exported types AND values, all generated
constructor/recursor/projection/helper declarations, and complete transitive
type-and-value dependencies with zero missing references and only standard
propext, Classical.choice and Quot.sound axioms. Written requests are not an
observed generated-export census or proof audit. -/
set_option pp.all true

namespace SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter
#check tensor_right_coordinate
#print axioms tensor_right_coordinate
#check tensorPi_symm_single
#print axioms tensorPi_symm_single
#check CoordinateSpace
#print axioms CoordinateSpace
#check coordinateTransport
#print axioms coordinateTransport
#check coordinateToOriginal
#print axioms coordinateToOriginal
#check coordinateTransport_symm_apply
#print axioms coordinateTransport_symm_apply
#check coordinateToOriginal_embed_fiber
#print axioms coordinateToOriginal_embed_fiber
#check coordinate_left_action
#print axioms coordinate_left_action
#check rightTensorBlock
#print axioms rightTensorBlock
#check coordinate_right_action
#print axioms coordinate_right_action
#check coordinateToOriginal_action
#print axioms coordinateToOriginal_action
#check coordinateConjugation
#print axioms coordinateConjugation
#check coordinateConjugation_representation
#print axioms coordinateConjugation_representation
#check OriginalCommutes
#print axioms OriginalCommutes
#check original_commutes_iff_coordinate
#print axioms original_commutes_iff_coordinate
#check originalRightBlock
#print axioms originalRightBlock
#check coordinateConjugation_right
#print axioms coordinateConjugation_right
#check original_commutant_iff
#print axioms original_commutant_iff
#check nativeExtracted
#print axioms nativeExtracted
#check original_commutant_explicit
#print axioms original_commutant_explicit
#check nativeExtracted_restriction
#print axioms nativeExtracted_restriction
#check originalRightBlock_injective
#print axioms originalRightBlock_injective
end SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter
namespace SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm
#check NativeBlockCarrier
#print axioms NativeBlockCarrier
#check multiplicityBasis
#print axioms multiplicityBasis
#check multiplicityCoordinate
#print axioms multiplicityCoordinate
#check multiplicityCoordinate_apply
#print axioms multiplicityCoordinate_apply
#check multiplicityCoordinate_symm_apply
#print axioms multiplicityCoordinate_symm_apply
#check fiberCoordinateTransport
#print axioms fiberCoordinateTransport
#check tensorMatrixCoordinates
#print axioms tensorMatrixCoordinates
#check tensorMatrixCoordinates_apply
#print axioms tensorMatrixCoordinates_apply
#check tensorMatrixCoordinates_symm_apply
#print axioms tensorMatrixCoordinates_symm_apply
#check matrixToOriginal
#print axioms matrixToOriginal
#check matrixToOriginal_tensorCoordinates
#print axioms matrixToOriginal_tensorCoordinates
#check matrixToOriginal_apply
#print axioms matrixToOriginal_apply
#check matrixToOriginal_symm_apply
#print axioms matrixToOriginal_symm_apply
#check matrixToOriginal_left_inverse
#print axioms matrixToOriginal_left_inverse
#check matrixToOriginal_right_inverse
#print axioms matrixToOriginal_right_inverse
#check tensorMatrixCoordinates_left_action
#print axioms tensorMatrixCoordinates_left_action
#check multiplicityEndReadout
#print axioms multiplicityEndReadout
#check multiplicityEndReadout_action
#print axioms multiplicityEndReadout_action
#check tensorMatrixCoordinates_right_action
#print axioms tensorMatrixCoordinates_right_action
#check originalMatrixBasis
#print axioms originalMatrixBasis
#check implementationMatrix
#print axioms implementationMatrix
#check implementationMatrix_entry
#print axioms implementationMatrix_entry
#check implementationMatrix_eq_toMatrix
#print axioms implementationMatrix_eq_toMatrix
#check implementationMatrix_toEuclideanLin
#print axioms implementationMatrix_toEuclideanLin
#check implementationMatrix_conjTranspose_mul
#print axioms implementationMatrix_conjTranspose_mul
#check implementationMatrix_mul_conjTranspose
#print axioms implementationMatrix_mul_conjTranspose
#check implementationMatrix_conjTranspose_toEuclideanLin
#print axioms implementationMatrix_conjTranspose_toEuclideanLin
#check matrixToOriginal_action
#print axioms matrixToOriginal_action
#check implementationMatrix_intertwines
#print axioms implementationMatrix_intertwines
#check matrix_compression_original
#print axioms matrix_compression_original
#check matrix_expansion_original
#print axioms matrix_expansion_original
#check ambientMatrixReadout
#print axioms ambientMatrixReadout
#check ambientMatrixReadout_apply
#print axioms ambientMatrixReadout_apply
#check ambientMatrixReadout_symm_apply
#print axioms ambientMatrixReadout_symm_apply
#check ambientMatrixReadout_star
#print axioms ambientMatrixReadout_star
#check ambientMatrixStarReadout
#print axioms ambientMatrixStarReadout
#check ambientMatrixReadout_original
#print axioms ambientMatrixReadout_original
#check original_matrix_image
#print axioms original_matrix_image
#check original_starAlgebra_image
#print axioms original_starAlgebra_image
#check matrixToOriginal_right_action
#print axioms matrixToOriginal_right_action
#check OriginalMatrixCommutes
#print axioms OriginalMatrixCommutes
#check originalMatrixCommutes_iff_owning
#print axioms originalMatrixCommutes_iff_owning
#check original_matrix_commutant_preimages
#print axioms original_matrix_commutant_preimages
#check original_center_iff_owning
#print axioms original_center_iff_owning
end SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm
open SixBirdsQGGR.OperatorAlgebra

#check TotalFiniteNormalForm.totalAmbientInner
#check TotalFiniteNormalForm.SectorData
#check TotalFiniteNormalForm.SectorData.m
#check TotalFiniteNormalForm.SectorData.T
#check TotalFiniteNormalForm.SectorData.B
#check TotalFiniteNormalForm.SectorData.Q
#check TotalFiniteNormalForm.SectorData.G
#check TotalFiniteNormalForm.SectorData.U
#check TotalFiniteNormalForm.SectorData.R
#check TotalFiniteNormalForm.SectorData.Rstar
#check TotalFiniteNormalForm.SectorData.multiplicity_positive
#check TotalFiniteNormalForm.SectorData.dimension
#check TotalFiniteNormalForm.SectorData.zero_sectors_iff_empty
#check TotalFiniteNormalForm.CompleteReturn
#check TotalFiniteNormalForm.assemble
#check TotalFiniteNormalForm.emptySectorData
#check TotalFiniteNormalForm.emptyCompleteReturn
#check TotalFiniteNormalForm.empty_matrix_is_zero
#check TotalFiniteNormalForm.empty_global_is_zero
#check TotalFiniteNormalForm.exists_total_normal_form
#check IntrinsicUniqueness.FullForm.index_isEmpty_of_empty
#check IntrinsicUniqueness.FullForm.no_nonempty_sector_index
#check IntrinsicUniqueness.emptyFormPermutation
#check IntrinsicUniqueness.emptyFactorUnitaries
#check IntrinsicUniqueness.emptyMultiplicityUnitaries
#check IntrinsicUniqueness.emptyCoordinateChange
#check IntrinsicUniqueness.empty_factor_multiplicity_dimensions
#check IntrinsicUniqueness.empty_actualChange_factorization
#check IntrinsicUniqueness.empty_actual_original_frame_return
#check IntrinsicUniqueness.empty_actualChange_tensor_formula
#check IntrinsicUniqueness.empty_sector_permutation_unique
#check TotalFiniteNormalForm.comparisonAmbientInner
#check TotalFiniteNormalForm.NativeFiber
#check TotalFiniteNormalForm.constructedFullForm
#check TotalFiniteNormalForm.constructed_factor_positive
#check TotalFiniteNormalForm.constructed_fiber_nonzero
#check TotalFiniteNormalForm.constructed_vs_arbitrary_full_form
#check TotalFiniteNormalForm.constructed_empty_original_frame_return

#print axioms TotalFiniteNormalForm.totalAmbientInner
#print axioms TotalFiniteNormalForm.SectorData
#print axioms TotalFiniteNormalForm.SectorData.m
#print axioms TotalFiniteNormalForm.SectorData.T
#print axioms TotalFiniteNormalForm.SectorData.B
#print axioms TotalFiniteNormalForm.SectorData.Q
#print axioms TotalFiniteNormalForm.SectorData.G
#print axioms TotalFiniteNormalForm.SectorData.U
#print axioms TotalFiniteNormalForm.SectorData.R
#print axioms TotalFiniteNormalForm.SectorData.Rstar
#print axioms TotalFiniteNormalForm.SectorData.multiplicity_positive
#print axioms TotalFiniteNormalForm.SectorData.dimension
#print axioms TotalFiniteNormalForm.SectorData.zero_sectors_iff_empty
#print axioms TotalFiniteNormalForm.CompleteReturn
#print axioms TotalFiniteNormalForm.assemble
#print axioms TotalFiniteNormalForm.emptySectorData
#print axioms TotalFiniteNormalForm.emptyCompleteReturn
#print axioms TotalFiniteNormalForm.empty_matrix_is_zero
#print axioms TotalFiniteNormalForm.empty_global_is_zero
#print axioms TotalFiniteNormalForm.exists_total_normal_form
#print axioms IntrinsicUniqueness.FullForm.index_isEmpty_of_empty
#print axioms IntrinsicUniqueness.FullForm.no_nonempty_sector_index
#print axioms IntrinsicUniqueness.emptyFormPermutation
#print axioms IntrinsicUniqueness.emptyFactorUnitaries
#print axioms IntrinsicUniqueness.emptyMultiplicityUnitaries
#print axioms IntrinsicUniqueness.emptyCoordinateChange
#print axioms IntrinsicUniqueness.empty_factor_multiplicity_dimensions
#print axioms IntrinsicUniqueness.empty_actualChange_factorization
#print axioms IntrinsicUniqueness.empty_actual_original_frame_return
#print axioms IntrinsicUniqueness.empty_actualChange_tensor_formula
#print axioms IntrinsicUniqueness.empty_sector_permutation_unique
#print axioms TotalFiniteNormalForm.comparisonAmbientInner
#print axioms TotalFiniteNormalForm.NativeFiber
#print axioms TotalFiniteNormalForm.constructedFullForm
#print axioms TotalFiniteNormalForm.constructed_factor_positive
#print axioms TotalFiniteNormalForm.constructed_fiber_nonzero
#print axioms TotalFiniteNormalForm.constructed_vs_arbitrary_full_form
#print axioms TotalFiniteNormalForm.constructed_empty_original_frame_return

#check IntrinsicUniqueness.empty_rectangular_index_isEmpty
#print axioms IntrinsicUniqueness.empty_rectangular_index_isEmpty

namespace SixBirdsQGGR.OperatorAlgebra.ClassificationTransport
#check map_centralizer
#print axioms map_centralizer
#check map_sup
#print axioms map_sup
#check map_ambientCenter
#print axioms map_ambientCenter
#check finrank_map
#print axioms finrank_map
end SixBirdsQGGR.OperatorAlgebra.ClassificationTransport

namespace SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm
#check original_algebra_map
#print axioms original_algebra_map
#check original_commutant_map
#print axioms original_commutant_map
#check original_mutual_commutant
#print axioms original_mutual_commutant
#check original_generated_map
#print axioms original_generated_map
#check original_ambient_center_map
#print axioms original_ambient_center_map
#check original_generated_eq_center_commutant
#print axioms original_generated_eq_center_commutant
#check original_finrank_algebra
#print axioms original_finrank_algebra
#check original_finrank_commutant
#print axioms original_finrank_commutant
#check original_finrank_generated
#print axioms original_finrank_generated
#check original_finrank_center
#print axioms original_finrank_center
#check exists_total_classification
#print axioms exists_total_classification
end SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm

set_option maxRecDepth 16384

namespace SixBirdsQGGR.Review.ClassificationTypeEncoding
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

end SixBirdsQGGR.Review.ClassificationTypeEncoding


-- P1972 SOURCE: complete checked raw DAG primary; absent secondary display; streamed rows.
open Lean SixBirdsQGGR.Review.ClassificationTypeEncoding in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.OperatorAlgebra.Classification do
    throwError "P1972 unexpected main module {env.mainModule}"
  let schema := "P1972_SCIENTIFIC_ALL_PUBLIC_RAW_DAG_PRIMARY_V1"
  let primaryRepresentation := "COMPLETE_CHECKED_EXPR_DAG"
  let displayPolicy := "ABSENT_BY_POLICY_NO_DELABORATOR"
  let emit := fun (marker : String) (value : Json) =>
    Lean.Elab.Command.liftIO <| IO.println (marker ++ value.compress)
  let scientificPrefixes : Array String := #["SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter.",
    "SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.",
    "SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.",
    "SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.",
    "SixBirdsQGGR.OperatorAlgebra.ClassificationTransport."]
  let instrumentationPrefix := "SixBirdsQGGR.Review.ClassificationTypeEncoding."
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter.tensor_right_coordinate, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter.tensorPi_symm_single, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter.CoordinateSpace, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter.coordinateTransport, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter.coordinateToOriginal, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter.coordinateTransport_symm_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter.coordinateToOriginal_embed_fiber, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter.coordinate_left_action, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter.rightTensorBlock, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter.coordinate_right_action, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter.coordinateToOriginal_action, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter.coordinateConjugation, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter.coordinateConjugation_representation, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter.OriginalCommutes, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter.original_commutes_iff_coordinate, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter.originalRightBlock, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter.coordinateConjugation_right, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter.original_commutant_iff, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter.nativeExtracted, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter.original_commutant_explicit, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter.nativeExtracted_restriction, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeCommutantCenter.originalRightBlock_injective, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.NativeBlockCarrier, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.multiplicityBasis, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.multiplicityCoordinate, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.multiplicityCoordinate_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.multiplicityCoordinate_symm_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.fiberCoordinateTransport, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.tensorMatrixCoordinates, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.tensorMatrixCoordinates_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.tensorMatrixCoordinates_symm_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.matrixToOriginal, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.matrixToOriginal_tensorCoordinates, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.matrixToOriginal_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.matrixToOriginal_symm_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.matrixToOriginal_left_inverse, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.matrixToOriginal_right_inverse, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.tensorMatrixCoordinates_left_action, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.multiplicityEndReadout, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.multiplicityEndReadout_action, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.tensorMatrixCoordinates_right_action, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.originalMatrixBasis, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.implementationMatrix, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.implementationMatrix_entry, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.implementationMatrix_eq_toMatrix, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.implementationMatrix_toEuclideanLin, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.implementationMatrix_conjTranspose_mul, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.implementationMatrix_mul_conjTranspose, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.implementationMatrix_conjTranspose_toEuclideanLin, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.matrixToOriginal_action, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.implementationMatrix_intertwines, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.matrix_compression_original, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.matrix_expansion_original, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.ambientMatrixReadout, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.ambientMatrixReadout_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.ambientMatrixReadout_symm_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.ambientMatrixReadout_star, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.ambientMatrixStarReadout, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.ambientMatrixReadout_original, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.original_matrix_image, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.original_starAlgebra_image, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.matrixToOriginal_right_action, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.OriginalMatrixCommutes, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.originalMatrixCommutes_iff_owning, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.original_matrix_commutant_preimages, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.NativeMatrixNormalForm.original_center_iff_owning, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.totalAmbientInner, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.SectorData, "INDUCTIVE"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.SectorData.m, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.SectorData.T, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.SectorData.B, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.SectorData.Q, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.SectorData.G, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.SectorData.U, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.SectorData.R, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.SectorData.Rstar, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.SectorData.multiplicity_positive, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.SectorData.dimension, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.SectorData.zero_sectors_iff_empty, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.CompleteReturn, "INDUCTIVE"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.assemble, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.emptySectorData, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.emptyCompleteReturn, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.empty_matrix_is_zero, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.empty_global_is_zero, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.exists_total_normal_form, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.FullForm.index_isEmpty_of_empty, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.FullForm.no_nonempty_sector_index, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.emptyFormPermutation, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.emptyFactorUnitaries, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.emptyMultiplicityUnitaries, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.emptyCoordinateChange, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.empty_factor_multiplicity_dimensions, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.empty_actualChange_factorization, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.empty_actual_original_frame_return, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.empty_actualChange_tensor_formula, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.empty_sector_permutation_unique, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.comparisonAmbientInner, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.NativeFiber, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.constructedFullForm, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.constructed_factor_positive, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.constructed_fiber_nonzero, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.constructed_vs_arbitrary_full_form, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.constructed_empty_original_frame_return, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.empty_rectangular_index_isEmpty, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.ClassificationTransport.map_centralizer, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.ClassificationTransport.map_sup, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.ClassificationTransport.map_ambientCenter, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.ClassificationTransport.finrank_map, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.original_algebra_map, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.original_commutant_map, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.original_mutual_commutant, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.original_generated_map, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.original_ambient_center_map, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.original_generated_eq_center_commutant, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.original_finrank_algebra, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.original_finrank_commutant, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.original_finrank_generated, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.original_finrank_center, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.TotalFiniteNormalForm.exists_total_classification, "THEOREM")
]
  let kindOf : ConstantInfo → String := fun info => match info with
    | .thmInfo _ => "THEOREM" | .defnInfo _ => "DEFINITION"
    | .inductInfo _ => "INDUCTIVE" | .ctorInfo _ => "CONSTRUCTOR"
    | .recInfo _ => "RECURSOR" | .axiomInfo _ => "AXIOM"
    | .opaqueInfo _ => "OPAQUE" | .quotInfo _ => "QUOTIENT"
  let closed := fun (e : Expr) =>
    !(e.hasFVar || e.hasMVar || e.hasLooseBVars || e.hasLevelMVar)
  let fields := fun (observedEnv : Environment) (n : Name) (info : ConstantInfo) (includeValue : Bool) => do
    let exactType := rawType info.type
    let typeIsProp ← Lean.Elab.Command.liftTermElabM <| Lean.Meta.isProp info.type
    pure [
      ("name",toJson (n.toString false)),("raw_name",nameJson n),("kind",toJson (kindOf info)),
      ("universe_parameters",toJson (info.levelParams.map (fun u => u.toString false))),
      ("raw_universe_parameters",Json.arr (info.levelParams.toArray.map nameJson)),
      ("primary_type_representation",toJson primaryRepresentation),
      ("secondary_type_display",Json.null),("secondary_type_display_policy",toJson displayPolicy),
      ("raw_type",exactType),("type_closed",toJson (closed info.type)),
      ("raw_value",if includeValue then
        ((info.value? (allowOpaque := true)).map rawType).getD Json.null else Json.null),
      ("origin_module",toJson (observedEnv.mainModule.toString false)),
      ("raw_origin_module",nameJson observedEnv.mainModule),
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
    let targetName := (privateToUserName n).toString
    if (env.getModuleIdxFor? n).isNone &&
        !(targetName.startsWith instrumentationPrefix) then
      if scientificPrefixes.any (fun p => targetName.startsWith p) then
        if isPrivateName n then privateScientific := privateScientific.push n
        else scientific := scientific.push n
      else external := external.push (n, info)
  -- Announce ALL external names first. Never reject on the first unknown name.
  emit "P1972_EXTERNAL_LOCALS_BEGIN:" (toJson (external.toList.map (fun entry => entry.1.toString false)))
  emit "P1972_EXTERNAL_LOCALS_RAW_BEGIN:" (toJson (external.toList.map (fun entry => nameJson entry.1)))
  let mut errors : Array String := #[]
  for (n, info) in external do
    try
      emit "P1972_EXTERNAL_RAW:" (Json.mkObj [
        ("name",toJson (n.toString false)),("raw_name",nameJson n),
        ("universe_parameters",toJson (info.levelParams.map (fun u => u.toString false))),
        ("raw_universe_parameters",Json.arr (info.levelParams.toArray.map nameJson)),
        ("raw_type",rawType info.type),
        ("raw_value",((info.value? (allowOpaque := true)).map rawType).getD Json.null)])
    catch _ =>
      errors := errors.push s!"raw diagnostic failed for {n}"
      emit "P1972_EXTERNAL_RAW_ERROR:" (toJson (n.toString false))
    try
      emit "P1972_EXTERNAL_LOCAL:" (Json.mkObj (← fields env n info true))
    catch _ =>
      errors := errors.push s!"diagnostic failed for {n}"
      emit "P1972_EXTERNAL_DIAGNOSTIC_ERROR:" (toJson (n.toString false))
    try
      let diagnosticAction : Lean.CollectAxioms.M Unit := Lean.CollectAxioms.collect n
      let (_, diagnosticState) := (diagnosticAction.run env).run {}
      let missing := diagnosticState.visited.toList.filter
        (fun dep => (env.checked.get.find? dep).isNone)
      emit "P1972_EXTERNAL_DEPENDENCIES:" (Json.mkObj [
        ("root",toJson n.toString),("includes_type_and_value",toJson true),
        ("visited",toJson diagnosticState.visited.size),
        ("dependency_names",toJson (diagnosticState.visited.toList.map Name.toString)),
        ("missing_references",toJson missing.length),("missing_names",toJson (missing.map Name.toString)),
        ("axioms",toJson (diagnosticState.axioms.toList.map Name.toString))])
    catch _ =>
      errors := errors.push s!"dependency diagnostic failed for {n}"
      emit "P1972_EXTERNAL_DEPENDENCY_ERROR:" (toJson (n.toString false))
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
    throwError "P1972 complete external census retained; audit rejected:\n{String.intercalate "\n" errors.toList}"
  let roots := scientific
  for n in roots do
    let some info := env.checked.get.find? n | throwError "unchecked export {n}"
    unless !info.isUnsafe && !info.isPartial && closed info.type do
      throwError "unsafe/partial/open export {n}"
    let common ← fields env n info false
    emit "P1972_EXPORT:" (Json.mkObj (common ++ [
      ("classification",toJson "SCIENTIFIC"),("provenance",Json.null)]))
  for n in privateScientific do
    let some info := env.checked.get.find? n | throwError "unchecked private scientific {n}"
    unless !info.isUnsafe && !info.isPartial && closed info.type do
      throwError "unsafe/partial/open private scientific {n}"
    let common ← fields env n info false
    emit "P1972_PRIVATE:" (Json.mkObj (common ++ [
      ("user_name",toJson ((privateToUserName n).toString false)),
      ("raw_user_name",nameJson (privateToUserName n))]))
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
    emit "P1972_LATE_LOCALS_BEGIN:" (toJson ((afterLocals.filter (fun n => !(localNames.contains n))).map (fun n => n.toString false)))
    emit "P1972_LATE_LOCALS_RAW_BEGIN:" (toJson ((afterLocals.filter (fun n => !(localNames.contains n))).map nameJson))
    for (n, info) in after.constants.toList do
      if (after.getModuleIdxFor? n).isNone && !localNames.contains n then
        try
          emit "P1972_LATE_RAW:" (Json.mkObj [
            ("name",toJson (n.toString false)),("raw_name",nameJson n),
            ("universe_parameters",toJson (info.levelParams.map (fun u => u.toString false))),
            ("raw_universe_parameters",Json.arr (info.levelParams.toArray.map nameJson)),
            ("raw_type",rawType info.type),
            ("raw_value",((info.value? (allowOpaque := true)).map rawType).getD Json.null)])
        catch _ =>
          emit "P1972_LATE_RAW_ERROR:" (toJson (n.toString false))
        try
          emit "P1972_LATE_LOCAL:" (Json.mkObj (← fields after n info true))
        catch _ =>
          emit "P1972_LATE_DIAGNOSTIC_ERROR:" (toJson (n.toString false))
        try
          let diagnosticAction : Lean.CollectAxioms.M Unit := Lean.CollectAxioms.collect n
          let (_, diagnosticState) := (diagnosticAction.run after).run {}
          let missing := diagnosticState.visited.toList.filter
            (fun dep => (after.checked.get.find? dep).isNone)
          emit "P1972_LATE_DEPENDENCIES:" (Json.mkObj [
            ("root",toJson n.toString),("includes_type_and_value",toJson true),
            ("visited",toJson diagnosticState.visited.size),
            ("dependency_names",toJson (diagnosticState.visited.toList.map Name.toString)),
            ("missing_references",toJson missing.length),("missing_names",toJson (missing.map Name.toString)),
            ("axioms",toJson (diagnosticState.axioms.toList.map Name.toString))])
        catch _ =>
          emit "P1972_LATE_DEPENDENCY_ERROR:" (toJson (n.toString false))
    throwError "audit changed local census; all newly visible names reported, no acceptance"
  emit "P1972_MAIN_MODULE:" (toJson (env.mainModule.toString false))
  emit "P1972_RAW_MAIN_MODULE:" (nameJson env.mainModule)
  emit "P1972_IMPORTS:" (toJson (env.header.moduleNames.toList.map (fun n => n.toString false)))
  emit "P1972_RAW_IMPORTS:" (toJson (env.header.moduleNames.toList.map nameJson))
  emit "P1972_AUDIT:" (Json.mkObj [
    ("schema",toJson schema),("status",toJson "PASS"),("explicit_roots",toJson inventory.size),
    ("all_local_public_exports",toJson roots.size),("scientific_public_exports",toJson scientific.size),
    ("imported_generated_auxiliaries",toJson (0 : Nat)),
    ("export_names",toJson (roots.toList.map (fun n => n.toString false))),
    ("raw_export_names",toJson (roots.toList.map nameJson)),
    ("scientific_export_names",toJson (scientific.toList.map (fun n => n.toString false))),
    ("raw_scientific_export_names",toJson (scientific.toList.map nameJson)),
    ("auxiliary_export_names",toJson (#[] : Array String)),
    ("external_local_census",toJson (external.toList.map (·.1.toString))),
    ("external_diagnostic_complete",toJson true),("census_stable",toJson true),
    ("scientific_prefixes",toJson scientificPrefixes),("instrumentation_exclusion_prefix",toJson instrumentationPrefix),
    ("public_exports_only",toJson true),("private_scientific_helpers",toJson (privateScientific.toList.map (fun n => n.toString false))),
    ("raw_private_scientific_helpers",toJson (privateScientific.toList.map nameJson)),
    ("main_module",toJson (env.mainModule.toString false)),("raw_main_module",nameJson env.mainModule),
    ("raw_type_schema",toJson "P1108_ExprDAG_v1"),
    ("primary_type_representation",toJson primaryRepresentation),
    ("secondary_type_display_policy",toJson displayPolicy),("authoritative_delaboration",toJson false),
    ("structured_names_and_ordered_universes",toJson true),("output_protocol",toJson "STREAMED_JSON_LINES"),
    ("method_spec_sha256",toJson "85663db3ae062579ac44d37836ba7cc7e8e0f9b7d27c6195ded0f361da3c7984"),
    ("type_and_value_axiom_traversal",toJson true),("scientific_raw_values_null",toJson true),
    ("separate_scientific_value_closedness_gate",toJson false),
    ("separate_scientific_value_reinference_gate",toJson false),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))])
  Lean.Elab.Command.liftIO do
    let stdout ← IO.getStdout
    stdout.flush

