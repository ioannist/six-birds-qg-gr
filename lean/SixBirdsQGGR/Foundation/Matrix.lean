import SixBirdsQGGR.Foundation.RectangularAmplification
import SixBirdsQGGR.Foundation.Heisenberg
import SixBirdsQGGR.Tensors.FiniteProduct

/-! Shared heterogeneous tensor and adjoint interfaces. All carriers are finite;
no nonempty hypothesis. System/ancilla coordinate order is explicit. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.RectangularAmplification
variable {ι κ μ ν γ δ α : Type*}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  [Fintype γ] [Fintype δ] [Fintype α]

def tensorFamily (K : γ → CMatrix κ ι) (L : δ → CMatrix ν μ)
    (r : γ × δ) : CMatrix (κ × ν) (ι × μ) := K r.1 ⊗ₖ L r.2

theorem tensor_map (K : γ → CMatrix κ ι) (L : δ → CMatrix ν μ)
    (A : CMatrix ι ι) (B : CMatrix μ μ) :
    krausMap (tensorFamily K L) (A ⊗ₖ B) = krausMap K A ⊗ₖ krausMap L B := by
  simp only [tensorFamily,krausMap,Fintype.sum_prod_type,
    Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul]
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

theorem tensor_complete [DecidableEq ι] [DecidableEq μ]
    (K : γ → CMatrix κ ι) (L : δ → CMatrix ν μ)
    (hK : ∑ r, (K r)ᴴ*K r=1) (hL : ∑ s, (L s)ᴴ*L s=1) :
    ∑ r, (tensorFamily K L r)ᴴ*tensorFamily K L r=1 := by
  simp only [tensorFamily,Fintype.sum_prod_type,
    Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul]
  calc
    (∑ r, ∑ s, ((K r)ᴴ*K r) ⊗ₖ ((L s)ᴴ*L s)) =
        (∑ r, (K r)ᴴ*K r) ⊗ₖ (∑ s, (L s)ᴴ*L s) := by
      ext ⟨i,a⟩ ⟨j,b⟩
      simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_comm
    _ = 1 := by rw [hK,hL,Matrix.one_kronecker_one]

/-- The actual real Hilbert–Schmidt adjoint of the amplified rectangular map. -/
theorem amplified_adjoint [DecidableEq α] (K : γ → CMatrix κ ι) :
    (HS.kraus (fun r => K r ⊗ₖ (1 : CMatrix α α))).adjoint =
      HS.kraus (fun r => (K r)ᴴ ⊗ₖ (1 : CMatrix α α)) := by
  simpa only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one] using
    HS.kraus_adjoint (fun r => K r ⊗ₖ (1 : CMatrix α α))

/-- The adjoint continuous map acts on exactly the block-amplified matrix. -/
theorem toMatrix_amplified [DecidableEq α] (K : γ → CMatrix κ ι)
    (A : HS.HermitianSpace (ι × α)) :
    HS.toMatrix (HS.kraus (fun r => K r ⊗ₖ (1 : CMatrix α α)) A) =
      block (krausMap K) (HS.toMatrix A) := by
  rw [HS.toMatrix_kraus,block_kraus]

/-- Explicit independent input/output/ancilla equivalences preserve all
matrix coordinates. Ancilla off-diagonal coordinates move together. -/
theorem reindex_block {ι' κ' α' : Type*}
    (e : ι' ≃ ι) (f : κ' ≃ κ) (g : α' ≃ α)
    (Φ : CMatrix ι ι → CMatrix κ κ) (M : CMatrix (ι × α) (ι × α)) :
    block (fun A : CMatrix ι' ι' =>
      (Φ (A.submatrix e.symm e.symm)).submatrix f f)
      (M.submatrix (e.prodCongr g) (e.prodCongr g)) =
      (block Φ M).submatrix (f.prodCongr g) (f.prodCongr g) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  change Φ (fun p q => M (e (e.symm p),g a) (e (e.symm q),g b)) (f i) (f j) =
    Φ (fun p q => M (p,g a) (q,g b)) (f i) (f j)
  simp only [Equiv.apply_symm_apply]

end SixBirdsQGGR.RectangularAmplification
