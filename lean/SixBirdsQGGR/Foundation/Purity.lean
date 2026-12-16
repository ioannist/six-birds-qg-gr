import SixBirdsQGGR.Foundation.Frobenius
import SixBirdsQGGR.Foundation.SparseGram

/-! Exact ordinary-trace purity formulas and a finite source-pair return for
pushforward probabilities. Zero physical labels remain in the original sum. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR

theorem matrixPurity_gram_products {I J : Type*} [Fintype I] [Fintype J]
    (Z : CMatrix I J) : matrixPurity (Z*Zᴴ)=matrixPurity (Zᴴ*Z) := by
  rw [pure_complement_purity]
  have ht : Zᵀ*(Zᵀ)ᴴ=(Zᴴ*Z)ᵀ := by
    simp only [Matrix.transpose_mul,Matrix.transpose_conjTranspose,Matrix.conjTranspose_transpose]
  rw [ht,matrixPurity_transpose]

theorem matrixPurity_real_diagonal {I : Type*} [Fintype I] [DecidableEq I] (q : I → ℝ) :
    matrixPurity (Matrix.diagonal (fun i => (q i : ℂ)))=∑ i,q i^2 := by
  unfold matrixPurity
  rw [Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  simp [Complex.mul_re,pow_two]

theorem fiberSum_sq_sum {U A R : Type*} [Fintype U] [Fintype A] [DecidableEq A]
    [Semiring R] (f : U → A) (w : U → R) :
    ∑ a,(fiberSum f w a)^2=∑ u,∑ v,if f u=f v then w u*w v else 0 := by
  calc
    _ = ∑ a,∑ u,if f u=a then w u*fiberSum f w a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [pow_two]
      conv_lhs => lhs; unfold fiberSum
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      split_ifs <;> simp
    _ = ∑ u,w u*fiberSum f w (f u) := by
      rw [Finset.sum_comm]
      simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      unfold fiberSum
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : f u=f v
      · simp [h]
      · simp [h,Ne.symm h]

end SixBirdsQGGR
