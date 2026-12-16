import SixBirdsQGGR.Foundation.Quantum

/-! Conjugation-correct synthesis of ket coefficient rows through an isometry.
The transpose, rather than the adjoint, appears in ket amplitude transport. -/
noncomputable section
open scoped Matrix ComplexOrder
namespace SixBirdsQGGR
variable {E F Q : Type*} [Fintype E] [Fintype F] [Fintype Q]
  [DecidableEq E] [DecidableEq F] [DecidableEq Q]

theorem row_synthesis_gram (χ : CMatrix E F) (V : CMatrix Q F) (hV : IsEncoding V) :
    (χ*Vᵀ)*(χ*Vᵀ)ᴴ=χ*χᴴ := by
  have he := congrArg Matrix.transpose hV
  have ht : Vᵀ*(Vᵀ)ᴴ=1 := by
    simpa only [Matrix.transpose_mul,Matrix.conjTranspose_transpose,
      Matrix.transpose_conjTranspose,Matrix.transpose_one] using he
  calc
    _ = χ*(Vᵀ*(Vᵀ)ᴴ)*χᴴ := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [ht,Matrix.mul_one]

end SixBirdsQGGR
