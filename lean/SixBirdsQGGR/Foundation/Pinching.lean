import SixBirdsQGGR.Foundation.Quantum
import Sbtq.QuantumChannel

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR

/-- Conditional expectation onto the algebra block-diagonal in the declared labels. -/
abbrev pinching {ι X : Type*} [DecidableEq X] (labels : ι → X)
    (A : CMatrix ι ι) : CMatrix ι ι := Sbtq.recordPinch labels A

/-- Every ancillary matrix block is retained; only the system sector label is observed. -/
def amplifiedPinching {ι κ X : Type*} [DecidableEq X] (labels : ι → X)
    (A : CMatrix (ι × κ) (ι × κ)) : CMatrix (ι × κ) (ι × κ) :=
  pinching (fun p : ι × κ => labels p.1) A

theorem amplifiedPinching_positive {ι κ X : Type*} [Finite ι] [Finite κ]
    [Finite X] [DecidableEq X] (labels : ι → X)
    (A : CMatrix (ι × κ) (ι × κ)) (hA : A.PosSemidef) :
    (amplifiedPinching labels A).PosSemidef :=
  Sbtq.recordPinch_posSemidef _ A hA

theorem amplifiedPinching_entry {ι κ X : Type*} [DecidableEq X]
    (labels : ι → X) (A : CMatrix (ι × κ) (ι × κ)) (i j : ι) (a b : κ) :
    amplifiedPinching labels A (i, a) (j, b) =
      if labels i = labels j then A (i, a) (j, b) else 0 := rfl

def Density.pinch {ι X : Type*} [Fintype ι] [Finite X] [DecidableEq X]
    (ρ : Density ι) (labels : ι → X) : Density ι where
  matrix := pinching labels ρ.matrix
  positive := Sbtq.recordPinch_posSemidef labels ρ.matrix ρ.positive
  trace_one := (Sbtq.trace_recordPinch labels ρ.matrix).trans ρ.trace_one

/-- Pinching is self-adjoint for the trace pairing, before any state restrictions. -/
theorem trace_pinching_adjoint {ι X : Type*} [Fintype ι] [DecidableEq X]
    (labels : ι → X) (A B : CMatrix ι ι) :
    Matrix.trace (A * pinching labels B) = Matrix.trace (pinching labels A * B) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change A i j * (if labels j = labels i then B j i else 0) =
    (if labels i = labels j then A i j else 0) * B j i
  by_cases h : labels i = labels j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero, zero_mul]

end SixBirdsQGGR
