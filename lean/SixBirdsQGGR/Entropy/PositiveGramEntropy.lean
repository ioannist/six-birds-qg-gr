import SixBirdsQGGR.Foundation.PositiveGramFactor

/-! The owned reduced spectral factor has the same intrinsic entropy in both
Gram orientations. No rectangular SVD or smooth eigenbasis is assumed. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.PositiveGramFactor
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (H : CMatrix I I) (hH : H.PosSemidef)

/-- The original PSD matrix is the isometric image of the actual reverse Gram. -/
theorem reverse_gram_transport :
    H=columns H hH*(factor H hH*(factor H hH)ᴴ)*(columns H hH)ᴴ := by
  have hi := columns_isometry H hH
  change (columns H hH)ᴴ*columns H hH=1 at hi
  have hd : (Matrix.diagonal (fun e : Support H hH =>
      (Real.sqrt (hH.isHermitian.eigenvalues e.1) : ℂ)))ᴴ=
    Matrix.diagonal (fun e : Support H hH =>
      (Real.sqrt (hH.isHermitian.eigenvalues e.1) : ℂ)) := by
    simp [Matrix.diagonal_conjTranspose,Complex.star_def]
  calc
    H = (factor H hH)ᴴ*factor H hH := (factor_gram H hH).symm
    _ = _ := by
      unfold factor
      simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hd]
      simp only [Matrix.mul_assoc,← Matrix.mul_assoc (columns H hH)ᴴ,hi,Matrix.one_mul]

theorem entropy_reverse_gram :
    vonNeumannEntropy H=vonNeumannEntropy (factor H hH*(factor H hH)ᴴ) := by
  have he := vonNeumannEntropy_isometry (columns H hH) (columns_isometry H hH)
    (factor H hH*(factor H hH)ᴴ) (Matrix.posSemidef_self_mul_conjTranspose _).isHermitian
  rw [← reverse_gram_transport H hH] at he
  exact he

end SixBirdsQGGR.PositiveGramFactor
