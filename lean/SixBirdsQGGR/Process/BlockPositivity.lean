import SixBirdsQGGR.Foundation.PositiveGramFactor

noncomputable section
open scoped Matrix ComplexOrder
namespace SixBirdsQGGR.Process

/-- Assemble actual PSD blocks, including singular blocks and empty spectra. -/
theorem blockDiagonal_positive {B : Type*} [Fintype B] [DecidableEq B]
    {I : B → Type*} [∀ b, Fintype (I b)] [∀ b, DecidableEq (I b)]
    (A : ∀ b, CMatrix (I b) (I b)) (hA : ∀ b, (A b).PosSemidef) :
    (Matrix.blockDiagonal' A).PosSemidef := by
  let K := fun b => PositiveGramFactor.factor (A b) (hA b)
  have h := Matrix.posSemidef_conjTranspose_mul_self (Matrix.blockDiagonal' K)
  rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul] at h
  simpa only [K, PositiveGramFactor.factor_gram] using h

end SixBirdsQGGR.Process
