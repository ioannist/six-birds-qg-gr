import Lean.Util.CollectAxioms
import SixBirdsQGGR.Mediation.ControlledSchur
import SixBirdsQGGR.Foundation.TwoQubit
import SixBirdsQGGR.Mediation.Classification
import SixBirdsQGGR.Entropy.Scaling
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Group.Pi.Units

-- Required-core port: ProductFilter

/-! SOURCE ONLY. Native complex two-qubit Schur action and diagonal filters.
No PPT criterion, separability, LOCC or full-support premise is hidden in data. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.P577
open Mediation

abbrev Bit := Fin 2
abbrev Path := Bit × Bit

def projector {ι : Type*} (v : ι → ℂ) : CMatrix ι ι :=
  Matrix.vecMulVec v (star v)

def localFilter (u v : Bit → ℂ) : CMatrix Path Path :=
  Matrix.diagonal u ⊗ₖ Matrix.diagonal v

def filtered (G : CMatrix Path Path) (u v : Bit → ℂ) : CMatrix Path Path :=
  localFilter u v * G * (localFilter u v)ᴴ

def pt (G : CMatrix Path Path) : CMatrix Path Path :=
  fun i j => G (i.1,j.2) (j.1,i.2)

theorem localFilter_diagonal (u v : Bit → ℂ) :
    localFilter u v = Matrix.diagonal (fun i : Path => u i.1 * v i.2) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases h : a = c <;> by_cases k : b = d <;>
    simp [localFilter, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
      Prod.ext_iff, h, k]

theorem filtered_entry (G : CMatrix Path Path) (u v : Bit → ℂ) (i j : Path) :
    filtered G u v i j = u i.1 * v i.2 * G i j * star (u j.1 * v j.2) := by
  simp [filtered, localFilter_diagonal, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul, Matrix.mul_diagonal]

theorem product_input_filter (G : CMatrix Path Path) (u v : Bit → ℂ) :
    ControlledSchur.schur G (projector u ⊗ₖ projector v) = filtered G u v := by
  ext i j
  rw [filtered_entry]
  simp only [ControlledSchur.schur, Matrix.kroneckerMap_apply, projector,
    Matrix.vecMulVec_apply, Pi.star_apply, star_mul]
  ring

theorem schur_filter_commutes (G A : CMatrix Path Path) (u v : Bit → ℂ) :
    ControlledSchur.schur G (filtered A u v) =
      filtered (ControlledSchur.schur G A) u v := by
  ext i j
  simp only [ControlledSchur.schur, filtered_entry]
  ring

theorem product_output_positive (G : CMatrix Path Path) (hG : G.PosSemidef)
    (u v : Bit → ℂ) :
    (ControlledSchur.schur G (projector u ⊗ₖ projector v)).PosSemidef := by
  rw [product_input_filter]
  exact hG.mul_mul_conjTranspose_same _

theorem product_output_trace (G : CMatrix Path Path) (hd : ∀ i, G i i = 1)
    (u v : Bit → ℂ) (hu : ∑ a, u a * star (u a) = 1)
    (hv : ∑ b, v b * star (v b) = 1) :
    Matrix.trace (ControlledSchur.schur G (projector u ⊗ₖ projector v)) = 1 := by
  calc
    _ = (∑ a, u a * star (u a)) * (∑ b, v b * star (v b)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
        ControlledSchur.schur, hd, one_mul, Matrix.kroneckerMap_apply,
        projector, Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_mul,
        Finset.mul_sum]
      exact Finset.sum_comm
    _ = 1 := by rw [hu, hv, mul_one]

def productOutputDensity (G : CMatrix Path Path) (hG : G.PosSemidef)
    (hd : ∀ i, G i i = 1) (u v : Bit → ℂ)
    (hu : ∑ a, u a * star (u a) = 1) (hv : ∑ b, v b * star (v b) = 1) :
    Density Path where
  matrix := ControlledSchur.schur G (projector u ⊗ₖ projector v)
  positive := product_output_positive G hG u v
  trace_one := product_output_trace G hd u v hu hv

theorem pt_twice (G : CMatrix Path Path) : pt (pt G) = G := rfl

theorem pt_filter (G : CMatrix Path Path) (u v : Bit → ℂ) :
    pt (filtered G u v) = filtered (pt G) u (star v) := by
  ext i j
  simp only [pt, filtered_entry, Pi.star_apply, star_mul, star_star]
  ring

theorem product_output_ppt (G : CMatrix Path Path) (hpt : (pt G).PosSemidef)
    (u v : Bit → ℂ) :
    (pt (ControlledSchur.schur G (projector u ⊗ₖ projector v))).PosSemidef := by
  rw [product_input_filter, pt_filter]
  exact hpt.mul_mul_conjTranspose_same _

theorem diagonal_unit (u : Bit → ℂ) (hu : ∀ a, u a ≠ 0) :
    IsUnit (Matrix.diagonal u) := by
  apply Matrix.isUnit_diagonal.mpr
  exact Pi.isUnit_iff.mpr (fun a => isUnit_iff_ne_zero.mpr (hu a))

theorem localFilter_unit (u v : Bit → ℂ) (hu : ∀ a, u a ≠ 0)
    (hv : ∀ b, v b ≠ 0) : IsUnit (localFilter u v) := by
  rw [localFilter_diagonal]
  apply Matrix.isUnit_diagonal.mpr
  exact Pi.isUnit_iff.mpr (fun i => isUnit_iff_ne_zero.mpr (mul_ne_zero (hu i.1) (hv i.2)))

theorem reciprocal_return (G : CMatrix Path Path) (u v : Bit → ℂ)
    (hu : ∀ a, u a ≠ 0) (hv : ∀ b, v b ≠ 0) :
    filtered (filtered G u v) (fun a => (u a)⁻¹) (fun b => (v b)⁻¹) = G := by
  ext i j
  simp only [filtered_entry, star_mul, star_inv₀]
  field_simp [hu i.1, hu j.1, hv i.2, hv j.2,
    star_ne_zero.mpr (hu j.1), star_ne_zero.mpr (hv j.2)] <;> ring

theorem product_output_ppt_iff (G : CMatrix Path Path) (u v : Bit → ℂ)
    (hu : ∀ a, u a ≠ 0) (hv : ∀ b, v b ≠ 0) :
    (pt (ControlledSchur.schur G (projector u ⊗ₖ projector v))).PosSemidef ↔
      (pt G).PosSemidef := by
  constructor
  · intro h
    rw [product_input_filter, pt_filter] at h
    have hh := h.mul_mul_conjTranspose_same
      (localFilter (fun a => (u a)⁻¹) (fun b => (star (v b))⁻¹))
    change (filtered (filtered (pt G) u (star v))
      (fun a => (u a)⁻¹) (fun b => (star (v b))⁻¹)).PosSemidef at hh
    have hreturn : filtered (filtered (pt G) u (star v))
        (fun a => (u a)⁻¹) (fun b => (star (v b))⁻¹) = pt G := by
      simpa only [Pi.star_apply] using
        reciprocal_return (pt G) u (star v) hu (fun b => star_ne_zero.mpr (hv b))
    exact hreturn ▸ hh
  · exact fun h => product_output_ppt G h u v

theorem schur_finite_mixture {α : Type*} [Fintype α]
    (G : CMatrix Path Path) (w : α → ℝ) (u v : α → Bit → ℂ) :
    ControlledSchur.schur G (∑ k, w k • (projector (u k) ⊗ₖ projector (v k))) =
      ∑ k, w k • filtered G (u k) (v k) := by
  ext i j
  simp only [ControlledSchur.schur, Matrix.sum_apply, Matrix.smul_apply,
    Complex.real_smul, Finset.mul_sum, filtered_entry, Matrix.kroneckerMap_apply,
    projector, Matrix.vecMulVec_apply, Pi.star_apply, star_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem mixture_output_positive {α : Type*} [Fintype α]
    (G : CMatrix Path Path) (hG : G.PosSemidef) (w : α → ℝ)
    (hw : ∀ k, 0 ≤ w k) (u v : α → Bit → ℂ) :
    (ControlledSchur.schur G (∑ k, w k • (projector (u k) ⊗ₖ projector (v k)))).PosSemidef := by
  rw [schur_finite_mixture]
  exact Matrix.posSemidef_sum _ (fun k _ =>
    (hG.mul_mul_conjTranspose_same (localFilter (u k) (v k))).smul (hw k))

theorem mixture_output_trace {α : Type*} [Fintype α]
    (G : CMatrix Path Path) (hd : ∀ i, G i i = 1) (w : α → ℝ)
    (hw : ∑ k, w k = 1) (u v : α → Bit → ℂ)
    (hu : ∀ k, ∑ a, u k a * star (u k a) = 1)
    (hv : ∀ k, ∑ b, v k b * star (v k b) = 1) :
    Matrix.trace (ControlledSchur.schur G
      (∑ k, w k • (projector (u k) ⊗ₖ projector (v k)))) = 1 := by
  rw [schur_finite_mixture, Matrix.trace_sum]
  have ht (k : α) : Matrix.trace (filtered G (u k) (v k)) = 1 := by
    rw [← product_input_filter]
    exact product_output_trace G hd (u k) (v k) (hu k) (hv k)
  simp only [Matrix.trace_smul, ht, Complex.real_smul, mul_one,
    ← Complex.ofReal_sum, hw, Complex.ofReal_one]

def flatten (G : CMatrix Path Path) : CMatrix (Fin 4) (Fin 4) :=
  G.submatrix (finProdFinEquiv (m := 2) (n := 2)).symm
    (finProdFinEquiv (m := 2) (n := 2)).symm

theorem schur_flatten (G A : CMatrix Path Path) :
    flatten (ControlledSchur.schur G A) =
      ControlledSchur.schur (flatten G) (flatten A) := rfl

theorem pt_flatten (G : CMatrix Path Path) :
    TwoQubit.partialTranspose (flatten G) = flatten (pt G) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end SixBirdsQGGR.P577

end

-- Required-core port: ChoiEmbedding

/-! SOURCE ONLY. Output-reference ordering (AB)(A'B') is explicitly regrouped
to (AA')(BB'). Bell4 is normalized before the actual block amplification. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.P577
open Mediation

def regroup : (Path × Path) ≃ (Path × Path) where
  toFun i := ((i.1.1,i.2.1),(i.1.2,i.2.2))
  invFun i := ((i.1.1,i.2.1),(i.1.2,i.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def copyLocal : CMatrix Path Bit := fun i a => if i = (a,a) then 1 else 0

def copyProduct : CMatrix (Path × Path) Path := copyLocal ⊗ₖ copyLocal

def encode (G : CMatrix Path Path) : CMatrix (Path × Path) (Path × Path) :=
  copyProduct * G * copyProductᴴ

def bell4 : Path × Path → ℂ := fun i => if i.1 = i.2 then 1 / 2 else 0

def normalizedChoi (G : CMatrix Path Path) : CMatrix (Path × Path) (Path × Path) :=
  (matrixAmplification (ControlledSchur.schur G) (projector bell4)).submatrix
    regroup.symm regroup.symm

theorem copyLocal_isometry : IsEncoding copyLocal := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [copyLocal, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]

theorem copyProduct_isometry : IsEncoding copyProduct := by
  have h : copyLocalᴴ * copyLocal = 1 := copyLocal_isometry
  change (copyLocal ⊗ₖ copyLocal)ᴴ * (copyLocal ⊗ₖ copyLocal) = 1
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  simp only [h, Matrix.one_kronecker_one]

theorem encode_entry (G : CMatrix Path Path) (i j : Path × Path) :
    encode G i j = if i.1.1 = i.1.2 ∧ i.2.1 = i.2.2 ∧
      j.1.1 = j.1.2 ∧ j.2.1 = j.2.2 then
      G (i.1.1,i.2.1) (j.1.1,j.2.1) else 0 := by
  rcases i with ⟨⟨a,a'⟩,⟨b,b'⟩⟩
  rcases j with ⟨⟨c,c'⟩,⟨d,d'⟩⟩
  by_cases ha : a = a' <;> by_cases hb : b = b' <;>
    by_cases hc : c = c' <;> by_cases hd : d = d' <;>
    simp_all [encode, copyProduct, copyLocal, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Prod.ext_iff, ite_and, ite_mul, mul_ite,
      Complex.star_def, apply_ite, map_one, map_zero, eq_comm]

theorem bell4_normalized : ∑ i, bell4 i * star (bell4 i) = 1 := by
  norm_num [bell4, Fintype.sum_prod_type, Fin.sum_univ_two, Prod.ext_iff,
    Complex.star_def, Complex.conj_ofNat]

def bellDensity : Density (Path × Path) := Density.pure bell4 bell4_normalized

theorem normalizedChoi_entry (G : CMatrix Path Path) (i j : Path × Path) :
    normalizedChoi G i j = if i.1.1 = i.1.2 ∧ i.2.1 = i.2.2 ∧
      j.1.1 = j.1.2 ∧ j.2.1 = j.2.2 then
      (1 / 4 : ℂ) * G (i.1.1,i.2.1) (j.1.1,j.2.1) else 0 := by
  by_cases ha : i.1.1 = i.1.2 <;> by_cases hb : i.2.1 = i.2.2 <;>
    by_cases hc : j.1.1 = j.1.2 <;> by_cases hd : j.2.1 = j.2.2 <;>
    simp [normalizedChoi, matrixAmplification, ControlledSchur.schur,
      Matrix.submatrix_apply, regroup, projector, Matrix.vecMulVec_apply,
      Pi.star_apply, bell4, Prod.ext_iff, ha, hb, hc, hd] <;> ring

theorem normalizedChoi_isometric (G : CMatrix Path Path) :
    normalizedChoi G = encode ((1 / 4 : ℝ) • G) := by
  ext i j
  rw [normalizedChoi_entry, encode_entry]
  split_ifs <;> simp [Matrix.smul_apply, Complex.real_smul]

theorem encode_positive (G : CMatrix Path Path) (hG : G.PosSemidef) :
    (encode G).PosSemidef := hG.mul_mul_conjTranspose_same copyProduct

theorem encode_trace (G : CMatrix Path Path) : Matrix.trace (encode G) = Matrix.trace G :=
  encoding_trace copyProduct copyProduct_isometry G

theorem encode_reconstruct (G : CMatrix Path Path) :
    copyProductᴴ * encode G * copyProduct = G := by
  have h : copyProductᴴ * copyProduct = 1 := copyProduct_isometry
  calc
    _ = (copyProductᴴ * copyProduct) * G * (copyProductᴴ * copyProduct) := by
      simp only [encode, Matrix.mul_assoc]
    _ = G := by simp only [h, Matrix.one_mul, Matrix.mul_one]

theorem normalizedChoi_positive (G : CMatrix Path Path) (hG : G.PosSemidef) :
    (normalizedChoi G).PosSemidef := by
  rw [normalizedChoi_isometric]
  exact encode_positive _ (hG.smul (by norm_num : (0 : ℝ) ≤ 1 / 4))

theorem normalizedChoi_trace (G : CMatrix Path Path) (hd : ∀ i, G i i = 1) :
    Matrix.trace (normalizedChoi G) = 1 := by
  rw [normalizedChoi_isometric, encode_trace, Matrix.trace_smul]
  have ht : Matrix.trace G = 4 := by
    norm_num [Matrix.trace, Matrix.diag_apply, hd, Fintype.sum_prod_type,
      Fin.sum_univ_two]
  rw [ht]
  norm_num

def choiDensity (G : CMatrix Path Path) (hG : G.PosSemidef)
    (hd : ∀ i, G i i = 1) : Density (Path × Path) where
  matrix := normalizedChoi G
  positive := normalizedChoi_positive G hG
  trace_one := normalizedChoi_trace G hd

def plusPair : Path → ℂ := fun _ => 1 / 2

theorem plusPair_normalized : ∑ i, plusPair i * star (plusPair i) = 1 := by
  norm_num [plusPair, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem plus_output (G : CMatrix Path Path) :
    ControlledSchur.schur G (projector plusPair) = (1 / 4 : ℝ) • G := by
  ext i j
  simp [ControlledSchur.schur, projector, Matrix.vecMulVec_apply, plusPair,
    Complex.real_smul] <;> ring

theorem controlled_normalizedChoi {M : Type*} [Fintype M] [DecidableEq M]
    (σ : Density M) (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) :
    (matrixAmplification (krausMap (ControlledSchur.channel σ U hU).operator)
      bellDensity.matrix).submatrix regroup.symm regroup.symm =
        encode ((1 / 4 : ℝ) • ControlledSchur.gram σ.matrix U) := by
  have hfun : krausMap (ControlledSchur.channel σ U hU).operator =
      ControlledSchur.schur (ControlledSchur.gram σ.matrix U) := by
    funext A
    exact ControlledSchur.channel_on_all_matrices σ U hU A
  rw [hfun]
  exact normalizedChoi_isometric _

def copyVector (u : Bit → ℂ) : Path → ℂ := fun i => if i.1 = i.2 then u i.1 else 0

theorem copyVector_normalized (u : Bit → ℂ) (hu : ∑ a, u a * star (u a) = 1) :
    ∑ i, copyVector u i * star (copyVector u i) = 1 := by
  simpa [copyVector, Fintype.sum_prod_type] using hu

theorem encode_product (u v : Bit → ℂ) :
    encode (projector u ⊗ₖ projector v) =
      projector (copyVector u) ⊗ₖ projector (copyVector v) := by
  ext i j
  rw [encode_entry]
  by_cases ha : i.1.1 = i.1.2 <;> by_cases hb : i.2.1 = i.2.2 <;>
    by_cases hc : j.1.1 = j.1.2 <;> by_cases hd : j.2.1 = j.2.2 <;>
    simp [copyVector, projector, Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply,
      Pi.star_apply, ha, hb, hc, hd]

theorem encode_finite_product_mixture {α : Type*} [Fintype α]
    (w : α → ℝ) (u v : α → Bit → ℂ) :
    encode (∑ k, w k • (projector (u k) ⊗ₖ projector (v k))) =
      ∑ k, w k • (projector (copyVector (u k)) ⊗ₖ projector (copyVector (v k))) := by
  unfold encode
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg (fun A => w k • A) (encode_product (u k) (v k))

end SixBirdsQGGR.P577

end

-- Required-core port: BoundaryControls

/-! SOURCE ONLY. Genuine phase-sensitive support-loss control: positive unit
diagonal G is not PPT, but a normalized basis-product input has PPT output. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.P577
open Mediation

def phaseVector : Path → ℂ := fun i => if i = (1,1) then -1 else 1
def phaseGram : CMatrix Path Path := projector phaseVector
def negativeVector : Path → ℂ := fun i => if i = (0,0) then -1 else 1
def basisZero : Bit → ℂ := fun a => if a = 0 then 1 else 0

theorem phaseGram_positive : phaseGram.PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star phaseVector

theorem phaseGram_diagonal (i : Path) : phaseGram i i = 1 := by
  by_cases h : i = (1,1) <;> simp [phaseGram, projector, Matrix.vecMulVec_apply,
    phaseVector, Pi.star_apply, h]

theorem negative_quadratic :
    star negativeVector ⬝ᵥ (pt phaseGram *ᵥ negativeVector) = (-8 : ℂ) := by
  norm_num [pt, phaseGram, projector, Matrix.vecMulVec_apply, phaseVector,
    negativeVector, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem phaseGram_not_ppt : ¬ (pt phaseGram).PosSemidef := by
  intro h
  have hn := h.dotProduct_mulVec_nonneg negativeVector
  rw [negative_quadratic] at hn
  norm_num at hn

theorem basisZero_normalized : ∑ a, basisZero a * star (basisZero a) = 1 := by
  norm_num [basisZero, Fin.sum_univ_two]

theorem basisZero_loses_support : basisZero 1 = 0 := by norm_num [basisZero]

theorem basis_output (G : CMatrix Path Path) (hd : G (0,0) (0,0) = 1) :
    ControlledSchur.schur G (projector basisZero ⊗ₖ projector basisZero) =
      projector basisZero ⊗ₖ projector basisZero := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [ControlledSchur.schur, projector, basisZero, Matrix.vecMulVec_apply,
      Matrix.kroneckerMap_apply, hd]

theorem support_loss_ppt_control :
    ¬ (pt phaseGram).PosSemidef ∧
      (pt (ControlledSchur.schur phaseGram
        (projector basisZero ⊗ₖ projector basisZero))).PosSemidef := by
  refine ⟨phaseGram_not_ppt,?_⟩
  rw [basis_output phaseGram (phaseGram_diagonal (0,0))]
  have he : pt (projector basisZero ⊗ₖ projector basisZero) =
      projector basisZero ⊗ₖ projector basisZero := by
    ext ⟨a,b⟩ ⟨c,d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [pt, projector, basisZero, Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply]
  rw [he]
  exact (Matrix.posSemidef_vecMulVec_self_star basisZero).kronecker
    (Matrix.posSemidef_vecMulVec_self_star basisZero)

theorem grouping_control : regroup ((0,1),(1,0)) = ((0,1),(1,0)) ∧
    regroup ((0,0),(1,1)) = ((0,1),(0,1)) := ⟨rfl,rfl⟩

theorem choi_reference_coherence :
    normalizedChoi (fun _ _ : Path => (1 : ℂ)) ((0,0),(0,0)) ((1,1),(1,1)) = 1 / 4 := by
  rw [normalizedChoi_entry]
  norm_num

end SixBirdsQGGR.P577

end

-- Required-core port: MixedSeparableOperation

/-! SOURCE ONLY: full mixed-density bridges for original T9.CHOI.
ChoiEmbedding is the exact untyped P577 Source dependency, not a claimed
checked import. Its actual amplification/copy/filter proofs are reused.
No PPT, SEP-operation equivalence or LOCC assumption is introduced.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Mediation.SeparableOperation
open Classification (SeparableMatrix)

section Normalization
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Zero-mass branches get an independently supplied fallback density. The
fallback has zero coefficient and never changes the reconstructed matrix. -/
def normalizedOr (R : CMatrix A A) (hR : R.PosSemidef) (fallback : Density A) : Density A :=
  if hp : 0 < (Matrix.trace R).re then Density.normalize R hR hp else fallback

theorem mass_normalizedOr (R : CMatrix A A) (hR : R.PosSemidef) (fallback : Density A) :
    (Matrix.trace R).re • (normalizedOr R hR fallback).matrix = R := by
  unfold normalizedOr
  split_ifs with hp
  · exact Density.weight_smul_normalize R hR hp
  · have hz : (Matrix.trace R).re = 0 :=
      le_antisymm (le_of_not_gt hp) (psd_real_trace_nonneg R hR)
    have hzero : R = 0 := (psd_real_trace_zero_iff R hR).mp hz
    simp [hz, hzero]

end Normalization

section Convexity
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem separable_trace_one (R : CMatrix (A × B) (A × B)) (hR : SeparableMatrix R) :
    Matrix.trace R = 1 := by
  obtain ⟨n, p, α, β, hp, hsum, hreturn⟩ := hR
  rw [hreturn, Matrix.trace_sum]
  simp only [Matrix.trace_smul, Matrix.trace_kronecker, Density.trace_one,
    mul_one, Complex.real_smul, ← Complex.ofReal_sum, hsum,
    Complex.ofReal_one]

/-- Arbitrary finite PSD product factors are converted to the ORIGINAL convex
mixed-density predicate, deriving the weight sum from the SAME output trace.
Singular factors, zero factors, zero weights and arbitrary finite length remain.
-/
theorem separable_of_positive_product_sum {I : Type*} [Fintype I]
    (R : CMatrix (A × B) (A × B)) (p : I → ℝ)
    (α : I → CMatrix A A) (β : I → CMatrix B B)
    (hp : ∀ i, 0 ≤ p i) (hα : ∀ i, (α i).PosSemidef) (hβ : ∀ i, (β i).PosSemidef)
    (fallbackA : Density A) (fallbackB : Density B)
    (hreturn : R = ∑ i, p i • (α i ⊗ₖ β i)) (htrace : Matrix.trace R = 1) :
    SeparableMatrix R := by
  let a : I → Density A := fun i => normalizedOr (α i) (hα i) fallbackA
  let b : I → Density B := fun i => normalizedOr (β i) (hβ i) fallbackB
  let q : I → ℝ := fun i => p i * (Matrix.trace (α i)).re * (Matrix.trace (β i)).re
  have hterm (i : I) : q i • ((a i).matrix ⊗ₖ (b i).matrix) = p i • (α i ⊗ₖ β i) := by
    calc
      _ = p i • (((Matrix.trace (α i)).re • (a i).matrix) ⊗ₖ
          ((Matrix.trace (β i)).re • (b i).matrix)) := by
        simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, q]
        congr 1
        ring
      _ = _ := by rw [mass_normalizedOr, mass_normalizedOr]
  have heq : R = ∑ i, q i • ((a i).matrix ⊗ₖ (b i).matrix) := by
    simp_rw [hterm]
    exact hreturn
  have hq : ∀ i, 0 ≤ q i := fun i =>
    mul_nonneg (mul_nonneg (hp i) (psd_real_trace_nonneg _ (hα i)))
      (psd_real_trace_nonneg _ (hβ i))
  have hqsum : ∑ i, q i = 1 := by
    have ht : ((∑ i, q i : ℝ) : ℂ) = 1 := by
      rw [heq, Matrix.trace_sum] at htrace
      simpa only [Matrix.trace_smul, Matrix.trace_kronecker, Density.trace_one,
        mul_one, Complex.real_smul, ← Complex.ofReal_sum] using htrace
    simpa only [Complex.ofReal_re, Complex.one_re] using congrArg Complex.re ht
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, q ∘ e.symm, a ∘ e.symm, b ∘ e.symm,
    fun i => hq (e.symm i), ?_, ?_⟩
  · exact (e.symm.sum_comp q).trans hqsum
  · exact heq.trans (e.symm.sum_comp (fun i => q i • ((a i).matrix ⊗ₖ (b i).matrix))).symm

end Convexity

section LocalMaps
variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

def localCongruence (L : CMatrix C A) (M : CMatrix D B)
    (R : CMatrix (A × B) (A × B)) : CMatrix (C × D) (C × D) :=
  (L ⊗ₖ M) * R * (L ⊗ₖ M)ᴴ

theorem localCongruence_product (L : CMatrix C A) (M : CMatrix D B)
    (R : CMatrix A A) (S : CMatrix B B) :
    localCongruence L M (R ⊗ₖ S) = (L * R * Lᴴ) ⊗ₖ (M * S * Mᴴ) := by
  rw [localCongruence, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

/-- Local filters need not be invertible or trace preserving. Only the actual
total output trace is one; every branch is normalized without dividing at zero.
-/
theorem separable_local_congruence (L : CMatrix C A) (M : CMatrix D B)
    (R : CMatrix (A × B) (A × B)) (hR : SeparableMatrix R)
    (fallbackC : Density C) (fallbackD : Density D)
    (htrace : Matrix.trace (localCongruence L M R) = 1) :
    SeparableMatrix (localCongruence L M R) := by
  obtain ⟨n, p, α, β, hp, hsum, hreturn⟩ := hR
  apply separable_of_positive_product_sum _ p
    (fun i => L * (α i).matrix * Lᴴ) (fun i => M * (β i).matrix * Mᴴ) hp
    (fun i => (α i).positive.mul_mul_conjTranspose_same L)
    (fun i => (β i).positive.mul_mul_conjTranspose_same M) fallbackC fallbackD _ htrace
  rw [hreturn, localCongruence, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg (fun T => p i • T) (localCongruence_product L M (α i).matrix (β i).matrix)

theorem tensor_isometry (L : CMatrix C A) (M : CMatrix D B)
    (hL : IsEncoding L) (hM : IsEncoding M) : IsEncoding (L ⊗ₖ M) := by
  change (L ⊗ₖ M)ᴴ * (L ⊗ₖ M) = 1
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hL, hM,
    Matrix.one_kronecker_one]

theorem local_encoding_reconstruct (L : CMatrix C A) (M : CMatrix D B)
    (hL : IsEncoding L) (hM : IsEncoding M) (R : CMatrix (A × B) (A × B)) :
    localCongruence Lᴴ Mᴴ (localCongruence L M R) = R := by
  have hV : (L ⊗ₖ M)ᴴ * (L ⊗ₖ M) = 1 := tensor_isometry L M hL hM
  simp only [localCongruence, ← Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose]
  calc
    _ = ((L ⊗ₖ M)ᴴ * (L ⊗ₖ M)) * R * ((L ⊗ₖ M)ᴴ * (L ⊗ₖ M)) := by
      simp only [Matrix.mul_assoc]
    _ = R := by rw [hV, Matrix.one_mul, Matrix.mul_one]

/-- Full original mixed-density separability is preserved AND reflected by the
local rectangular isometries. Compression normalization is derived, not assumed.
-/
theorem separable_local_encoding_iff [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (L : CMatrix C A) (M : CMatrix D B) (hL : IsEncoding L) (hM : IsEncoding M)
    (R : CMatrix (A × B) (A × B)) :
    SeparableMatrix (localCongruence L M R) ↔ SeparableMatrix R := by
  have htrace := encoding_trace (L ⊗ₖ M) (tensor_isometry L M hL hM) R
  constructor
  · intro h
    have ht : Matrix.trace R = 1 := htrace.symm.trans (separable_trace_one _ h)
    have hback := local_encoding_reconstruct L M hL hM R
    have hout := separable_local_congruence Lᴴ Mᴴ (localCongruence L M R) h
      (Density.basis (Classical.arbitrary A)) (Density.basis (Classical.arbitrary B))
      (by rw [hback]; exact ht)
    simpa only [hback] using hout
  · intro h
    exact separable_local_congruence L M R h
      (Density.basis (Classical.arbitrary C)) (Density.basis (Classical.arbitrary D))
      (htrace.trans (separable_trace_one _ h))

end LocalMaps

open P577

/-- The exact amplification-defined P577 Choi, with its ORIGINAL AA'|BB' cut.
This strengthens the old pure-ensemble forward adapter to the full mixed class.
-/
theorem normalizedChoi_separable_iff (G : CMatrix Path Path) :
    SeparableMatrix (normalizedChoi G) ↔ SeparableMatrix ((1 / 4 : ℝ) • G) := by
  rw [normalizedChoi_isometric]
  exact separable_local_encoding_iff copyLocal copyLocal copyLocal_isometry copyLocal_isometry _

/-- Actual local operators taking a normalized plus qubit to u, including zero
coordinates. Their tensor acts on G/4; no reciprocal/full-support premise occurs.
-/
def filterFromPlus (u : Bit → ℂ) : CMatrix Bit Bit :=
  Matrix.diagonal (fun a => (Real.sqrt 2 : ℂ) * u a)

theorem filterFromPlus_return (G : CMatrix Path Path) (u v : Bit → ℂ) :
    localCongruence (filterFromPlus u) (filterFromPlus v) ((1 / 4 : ℝ) • G) = filtered G u v := by
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  change filtered ((1 / 4 : ℝ) • G)
    (fun a => (Real.sqrt 2 : ℂ) * u a) (fun b => (Real.sqrt 2 : ℂ) * v b) = _
  ext i j
  simp only [filtered_entry, Matrix.smul_apply, Complex.real_smul, star_mul,
    Complex.star_def, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  calc
    _ = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) *
        ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) * (1 / 4 : ℂ) *
        (u i.1 * v i.2 * G i j * star (u j.1 * v j.2)) := by
      simp only [star_mul, Complex.star_def]
      ring
    _ = _ := by
      simp only [star_mul, Complex.star_def]
      rw [hs]
      ring

theorem product_input_from_plus (u v : Bit → ℂ) :
    localCongruence (filterFromPlus u) (filterFromPlus v) (projector plusPair) =
      projector u ⊗ₖ projector v := by
  have hp : projector plusPair = (1 / 4 : ℝ) • (fun _ _ : Path => (1 : ℂ)) := by
    ext i j
    norm_num [projector, plusPair, Matrix.vecMulVec_apply, Complex.real_smul]
  rw [hp, filterFromPlus_return, ← product_input_filter]
  ext i j
  simp [ControlledSchur.schur]

theorem separable_product_output (G : CMatrix Path Path) (hd : ∀ i, G i i = 1)
    (hsep : SeparableMatrix ((1 / 4 : ℝ) • G)) (u v : Bit → ℂ)
    (hu : ∑ a, u a * star (u a) = 1) (hv : ∑ b, v b * star (v b) = 1) :
    SeparableMatrix (ControlledSchur.schur G (projector u ⊗ₖ projector v)) := by
  rw [product_input_filter, ← filterFromPlus_return]
  apply separable_local_congruence _ _ _ hsep (Density.basis 0) (Density.basis 0)
  rw [filterFromPlus_return, ← product_input_filter]
  exact product_output_trace G hd u v hu hv

/-- Schur positivity on every finite complex carrier follows from a positive
Kronecker matrix by restriction to the diagonal copy, with no unit diagonal.
-/
theorem schur_positive {A : Type*} [Fintype A] [DecidableEq A]
    (R S : CMatrix A A) (hR : R.PosSemidef) (hS : S.PosSemidef) :
    (ControlledSchur.schur R S).PosSemidef :=
  (hR.kronecker hS).submatrix (fun a => (a, a))

/-- Both input and Gram state use the FULL arbitrary finite mixed-density
definition. The product index and new masses are constructed; zero branches
are retained. This is the finite convexity adapter, without a PPT theorem.
-/
theorem separable_input_output (G R : CMatrix Path Path) (hd : ∀ i, G i i = 1)
    (hG : SeparableMatrix ((1 / 4 : ℝ) • G)) (hR : SeparableMatrix R) :
    SeparableMatrix (ControlledSchur.schur G R) := by
  obtain ⟨n, p, α, β, hp, hpsum, hGreturn⟩ := hG
  obtain ⟨m, q, γ, δ, hq, hqsum, hRreturn⟩ := hR
  have htrace : Matrix.trace (ControlledSchur.schur G R) = 1 := by
    have heq : Matrix.trace (ControlledSchur.schur G R) = Matrix.trace R := by
      simp only [Matrix.trace, Matrix.diag_apply, ControlledSchur.schur, hd, one_mul]
    exact heq.trans (separable_trace_one R ⟨m, q, γ, δ, hq, hqsum, hRreturn⟩)
  apply separable_of_positive_product_sum _
    (fun k : Fin n × Fin m => 4 * p k.1 * q k.2)
    (fun k => ControlledSchur.schur (α k.1).matrix (γ k.2).matrix)
    (fun k => ControlledSchur.schur (β k.1).matrix (δ k.2).matrix)
    (fun k => mul_nonneg (mul_nonneg (by norm_num) (hp k.1)) (hq k.2))
    (fun k => schur_positive _ _ (α k.1).positive (γ k.2).positive)
    (fun k => schur_positive _ _ (β k.1).positive (δ k.2).positive)
    (Density.basis 0) (Density.basis 0) _ htrace
  have hg : G = (4 : ℝ) • (∑ i, p i • ((α i).matrix ⊗ₖ (β i).matrix)) := by
    rw [← hGreturn, smul_smul]
    norm_num
  rw [hg, hRreturn]
  ext i j
  simp only [ControlledSchur.schur, Matrix.smul_apply, Matrix.sum_apply,
    Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [mul_assoc, Fintype.sum_mul_sum]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

end SixBirdsQGGR.Mediation.SeparableOperation

#print axioms SixBirdsQGGR.Mediation.SeparableOperation.mass_normalizedOr
#print axioms SixBirdsQGGR.Mediation.SeparableOperation.separable_of_positive_product_sum
#print axioms SixBirdsQGGR.Mediation.SeparableOperation.separable_local_encoding_iff
#print axioms SixBirdsQGGR.Mediation.SeparableOperation.normalizedChoi_separable_iff
#print axioms SixBirdsQGGR.Mediation.SeparableOperation.filterFromPlus_return
#print axioms SixBirdsQGGR.Mediation.SeparableOperation.product_input_from_plus
#print axioms SixBirdsQGGR.Mediation.SeparableOperation.separable_product_output
#print axioms SixBirdsQGGR.Mediation.SeparableOperation.separable_input_output

end
