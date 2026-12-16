import SixBirdsQGGR.Foundation.Quantum

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR

def basisEncoding {ι κ : Type*} [DecidableEq κ] (f : ι → κ) : CMatrix κ ι :=
  fun p j => if p = f j then 1 else 0

theorem basisEncoding_isometry {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (f : ι → κ) (hf : Function.Injective f) :
    IsEncoding (basisEncoding f) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [IsEncoding, basisEncoding, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · have hfi : f i ≠ f j := fun h => hij (hf h)
    simp [IsEncoding, basisEncoding, Matrix.mul_apply, Matrix.conjTranspose_apply,
      mul_ite, ite_mul, hij, hfi, Ne.symm hfi]

theorem basisEncoding_compression {ι κ : Type*} [Fintype κ]
    [DecidableEq κ] (f : ι → κ) (A : CMatrix κ κ) :
    (basisEncoding f).conjTranspose * A * basisEncoding f = A.submatrix f f := by
  ext i j
  simp [basisEncoding, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, mul_ite, ite_mul, Finset.sum_mul]

theorem mul_basisEncoding {ι κ τ : Type*} [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (M : CMatrix τ κ) (p : τ) (j : ι) :
    (M*basisEncoding f) p j=M p (f j) := by
  simp [Matrix.mul_apply, basisEncoding, mul_ite]

theorem basisEncoding_mul_at {ι κ τ : Type*} [Fintype ι] [DecidableEq κ]
    (f : ι → κ) (hf : Function.Injective f) (M : CMatrix ι τ) (i : ι) (j : τ) :
    (basisEncoding f*M) (f i) j=M i j := by
  classical
  simp [Matrix.mul_apply, basisEncoding, hf.eq_iff, ite_mul]

end SixBirdsQGGR
