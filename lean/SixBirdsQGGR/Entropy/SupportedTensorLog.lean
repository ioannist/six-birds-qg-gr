import SixBirdsQGGR.Entropy.TensorLog

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.FiniteTensor
variable {E : Type*} [Fintype E] [DecidableEq E]
variable {δ μ : E → Type*} [∀ e, Fintype (δ e)] [∀ e, Fintype (μ e)]
  [∀ e, DecidableEq (δ e)] [∀ e, DecidableEq (μ e)]

/-- Rectangular support transport of a placed operator retains the support
projector on every other factor. These are actual full ambient matrices. -/
theorem encoded_place (J : ∀ e, CMatrix (μ e) (δ e)) (e : E)
    (H : CMatrix (δ e) (δ e)) :
    matrix J*place e H*(matrix J)ᴴ=
      matrix (Function.update (fun k => J k*(J k)ᴴ) e (J e*H*(J e)ᴴ)) := by
  have hm : (fun k => J k*(Function.update (fun k => (1 : CMatrix (δ k) (δ k))) e H) k*(J k)ᴴ)=
      Function.update (fun k => J k*(J k)ᴴ) e (J e*H*(J e)ᴴ) := by
    funext k
    by_cases hk : k=e
    · subst k; simp
    · simp [hk]
  change matrix J*matrix _*(matrix J)ᴴ=_
  rw [← matrix_conjTranspose,← matrix_mul,← matrix_mul,hm]

/-- Kernel-safe tensor logarithm in the full ambient bond space. The other
bond factors are their genuine support projectors, not ambient identities. -/
theorem supportedLog_fixed_support (J : ∀ e, CMatrix (μ e) (δ e))
    (hJ : ∀ e, IsEncoding (J e)) (τ : ∀ e, Density (δ e))
    (hτ : ∀ e, (τ e).matrix.PosDef) :
    supportedLog (matrix (fun e => J e*(τ e).matrix*(J e)ᴴ))=
      ∑ e, matrix (Function.update (fun k => J k*(J k)ᴴ) e
        (supportedLog (J e*(τ e).matrix*(J e)ᴴ))) := by
  have hm : matrix (fun e => J e*(τ e).matrix*(J e)ᴴ)=
      matrix J*(density τ).matrix*(matrix J)ᴴ := by
    rw [matrix_mul,matrix_mul,matrix_conjTranspose]
    rfl
  rw [hm,supportedLog_isometry (matrix J) (matrix_isometry J hJ) _ (density τ).positive.isHermitian]
  change matrix J*supportedLog (matrix (fun e => (τ e).matrix))*(matrix J)ᴴ=_
  rw [supportedLog_matrix _ hτ,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  rw [encoded_place,supportedLog_isometry (J e) (hJ e) _ (τ e).positive.isHermitian]

end SixBirdsQGGR.FiniteTensor
