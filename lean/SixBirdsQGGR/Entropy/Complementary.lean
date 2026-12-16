import SixBirdsQGGR.Entropy.GramProducts

/-! Intrinsic entropy of both original pure-state marginals, including complex
phases and unequal rectangular carriers. All zero modes are retained. -/
noncomputable section
open scoped Matrix ComplexOrder
namespace SixBirdsQGGR
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem vonNeumannEntropy_transpose (M : CMatrix A A) (hM : M.IsHermitian) :
    vonNeumannEntropy Mᵀ=vonNeumannEntropy M := by
  rw [vonNeumannEntropy_roots _ hM.transpose,Matrix.charpoly_transpose,
    vonNeumannEntropy_roots M hM]

theorem vonNeumannEntropy_pure_complement (Z : CMatrix A B) :
    vonNeumannEntropy (Z*Zᴴ)=vonNeumannEntropy (Zᵀ*(Zᵀ)ᴴ) := by
  calc
    _ = vonNeumannEntropy (Zᴴ*Z) := vonNeumannEntropy_gram_products Z
    _ = vonNeumannEntropy (Zᴴ*Z)ᵀ :=
      (vonNeumannEntropy_transpose _ (Matrix.posSemidef_conjTranspose_mul_self Z).isHermitian).symm
    _ = _ := by simp only [Matrix.transpose_mul,Matrix.conjTranspose_transpose,Matrix.transpose_conjTranspose]

end SixBirdsQGGR
