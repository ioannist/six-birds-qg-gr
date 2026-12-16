import SixBirdsQGGR.Foundation.PositiveGramFactor

/-! The Born trace pairing of PSD matrices is nonnegative even when their
matrix product is neither Hermitian nor PSD. Singular/zero factors are allowed. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process

theorem trace_psd_pairing {ι : Type*} [Fintype ι]
    (T W : CMatrix ι ι) (hT : T.PosSemidef) (hW : W.PosSemidef) :
    0 ≤ Matrix.trace (T * W) := by
  classical
  let B := PositiveGramFactor.factor T hT
  have hB : B.conjTranspose * B = T := PositiveGramFactor.factor_gram T hT
  have hp := (hW.mul_mul_conjTranspose_same B).trace_nonneg
  rwa [Matrix.trace_mul_cycle,hB] at hp

end SixBirdsQGGR.Process
