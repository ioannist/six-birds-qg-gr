import SixBirdsQGGR.Tensors.FiniteProduct
import SixBirdsQGGR.Foundation.PartialTrace

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.IsometricCut

variable {ι κ α β : Type*} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ]

/-- Coefficient matrix of a genuine bipartite ket. -/
def pureMatrix (Z : CMatrix α β) : CMatrix (α × β) (α × β) :=
  Matrix.vecMulVec (fun p => Z p.1 p.2) (star (fun p => Z p.1 p.2))

theorem partialTrace_pureMatrix (Z : CMatrix α β) :
    partialTraceRight (pureMatrix Z)=Z*Zᴴ := by
  ext a b
  simp [partialTraceRight,pureMatrix,Matrix.vecMulVec,Matrix.mul_apply,Matrix.conjTranspose_apply]

/-- Both wedges are needed: the right isometry disappears under the actual
partial trace, leaving the actual left encoded bond Gram matrix. -/
theorem two_wedge_reduction (L : CMatrix α ι) (R : CMatrix β κ)
    (hR : IsEncoding R) (B : CMatrix ι κ) :
    partialTraceRight (pureMatrix (L*B*R.transpose))=L*(B*Bᴴ)*Lᴴ := by
  have hr : R.transpose*(R.transpose)ᴴ=1 := by
    have h := congrArg Matrix.transpose hR
    simpa only [Matrix.transpose_mul,Matrix.conjTranspose_transpose,
      Matrix.transpose_conjTranspose,Matrix.transpose_one] using h
  rw [partialTrace_pureMatrix,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul]
  calc
    L*B*R.transpose*((R.transpose)ᴴ*(Bᴴ*Lᴴ))=
        L*B*(R.transpose*(R.transpose)ᴴ)*Bᴴ*Lᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hr]; simp only [Matrix.mul_one,Matrix.mul_assoc]

variable {E : Type*} [Fintype E] [DecidableEq E]
variable {δ η : E → Type*} [∀ e, Fintype (δ e)] [∀ e, Fintype (η e)]
  [∀ e, DecidableEq (δ e)] [∀ e, DecidableEq (η e)]

/-- The arbitrary-finite-bond version: cut factorization is an input equality
of the full boundary state, not the reduced product-state conclusion. -/
theorem finite_cut_reduction (L : CMatrix α (∀ e, δ e)) (R : CMatrix β (∀ e, η e))
    (hR : IsEncoding R) (bond : ∀ e, CMatrix (δ e) (η e))
    (ρ : Density (α × β))
    (hfactor : ρ.matrix=pureMatrix (L*FiniteTensor.matrix bond*R.transpose)) :
    ρ.marginalRight.matrix=L*FiniteTensor.matrix (fun e => bond e*(bond e)ᴴ)*Lᴴ := by
  change partialTraceRight ρ.matrix=_
  rw [hfactor,two_wedge_reduction L R hR,← FiniteTensor.matrix_conjTranspose,
    ← FiniteTensor.matrix_mul]

end SixBirdsQGGR.IsometricCut
