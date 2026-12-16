import SixBirdsQGGR.Verdict.TemporalTest

/-! Complementary recordings of the two latch labels supply the phase frame
for the original order detector, including all outcomes of either sign. -/

namespace SixBirdsQGGR.Verdict.TemporalLatchReadout

open Process Mediation
open scoped Matrix Kronecker

noncomputable section

def frame (odd : Bool) : CMatrix Qubit Qubit :=
  if odd then Classification.pauliZ else 1

def rawFor (odd : Bool) (label : Qubit) : Qubit :=
  if odd then 1 - label else label

def sign (result label : Qubit) : ℂ :=
  if result = 1 ∧ label = 1 then -1 else 1

/-- Two complementary latch projections each have amplitude 1/√2. -/
theorem two_latch_amplitude (p q : Qubit) :
    Matrix.diagonal (fun m => (1 / 2 : ℂ) * sign p m * sign q m) =
      (1 / 2 : ℂ) • frame (p != q) := by
  ext i j
  fin_cases p <;> fin_cases q <;> fin_cases i <;> fin_cases j <;>
    norm_num [sign, frame, Classification.pauliZ, Matrix.diagonal_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]

theorem frame_square (odd : Bool) : frame odd * frame odd = 1 := by
  cases odd with
  | false => simp [frame]
  | true =>
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [frame, Classification.pauliZ, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.one_apply]

theorem decoded_projector (odd : Bool) (label : Qubit) :
    frame odd * TemporalTest.orderProjector (rawFor odd label) * frame odd =
      TemporalTest.orderProjector label := by
  cases odd with
  | false => simp [frame, rawFor]
  | true =>
    ext i j
    fin_cases label <;> fin_cases i <;> fin_cases j <;>
      norm_num [frame, rawFor, TemporalTest.orderProjector, Classification.plusDensity,
        Classification.pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.sub_apply, Matrix.one_apply]

/-- Exact raw-to-corrected pairing with any remaining orbit, matter or
reference factor and any weight on those factors. -/
theorem decoded_order_weight {R : Type*} [Fintype R] [DecidableEq R]
    (odd : Bool) (label : Qubit) (effect : CMatrix R R)
    (ρ : CMatrix (Qubit × R) (Qubit × R)) :
    Matrix.trace ((TemporalTest.orderProjector (rawFor odd label) ⊗ₖ effect) *
      ((frame odd ⊗ₖ (1 : CMatrix R R)) * ρ * (frame odd ⊗ₖ (1 : CMatrix R R)))) =
    Matrix.trace ((TemporalTest.orderProjector label ⊗ₖ effect) * ρ) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, decoded_projector]

/-- A miss effect carries the identity on the spin and keeps its label. -/
theorem decoded_miss_weight {R : Type*} [Fintype R] [DecidableEq R]
    (odd : Bool) (effect : CMatrix R R)
    (ρ : CMatrix (Qubit × R) (Qubit × R)) :
    Matrix.trace (((1 : CMatrix Qubit Qubit) ⊗ₖ effect) *
      ((frame odd ⊗ₖ (1 : CMatrix R R)) * ρ * (frame odd ⊗ₖ (1 : CMatrix R R)))) =
    Matrix.trace (((1 : CMatrix Qubit Qubit) ⊗ₖ effect) * ρ) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, frame_square]

end

end SixBirdsQGGR.Verdict.TemporalLatchReadout

#print axioms SixBirdsQGGR.Verdict.TemporalLatchReadout.two_latch_amplitude
#print axioms SixBirdsQGGR.Verdict.TemporalLatchReadout.frame_square
#print axioms SixBirdsQGGR.Verdict.TemporalLatchReadout.decoded_projector
#print axioms SixBirdsQGGR.Verdict.TemporalLatchReadout.decoded_order_weight
#print axioms SixBirdsQGGR.Verdict.TemporalLatchReadout.decoded_miss_weight
