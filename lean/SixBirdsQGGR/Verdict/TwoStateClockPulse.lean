import Mathlib.Data.Matrix.Block
import Lean.Util.CollectAxioms

namespace SixBirdsQGGR.Verdict.TwoStateClockPulse

/-- One controlled pulse, expressed in the first clock basis. -/
def pulse {ι R : Type*} [Zero R] (a b : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  Matrix.fromBlocks a 0 0 b

/-- The common free clock evolution exchanges the two clock basis states. -/
def flip {ι R : Type*} [DecidableEq ι] [Zero R] [One R] : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  Matrix.fromBlocks 0 1 1 0

/-- Apply the identical local pulse at two times separated by a clock flip.
The interaction picture refers the second pulse back to the first clock basis,
and returns the two opposite chronological products without measuring the clock. -/
theorem two_pulse_return {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (a b : Matrix ι ι R) :
    flip * pulse a b * flip * pulse a b = pulse (b * a) (a * b) := by
  simp [flip, pulse, Matrix.fromBlocks_multiply]

/-- The first and middle switches act. The slow latch is restored after
the two selected data operations (a), then (b). -/
theorem tidal_latch_branch_zero {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (a b : Matrix ι ι R) :
    pulse a b * flip * pulse a b * flip * pulse 0 1 = pulse 0 (b * a) := by
  simp [flip, pulse, Matrix.fromBlocks_multiply]

/-- The middle and last switches act. The same slow latch is restored after
the opposite pair of data operations. -/
theorem tidal_latch_branch_one {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (a b : Matrix ι ι R) :
    flip * pulse a b * flip * pulse a b * pulse 0 1 = pulse 0 (a * b) := by
  simp [flip, pulse, Matrix.fromBlocks_multiply]

end SixBirdsQGGR.Verdict.TwoStateClockPulse

#print axioms SixBirdsQGGR.Verdict.TwoStateClockPulse.two_pulse_return
#print axioms SixBirdsQGGR.Verdict.TwoStateClockPulse.tidal_latch_branch_zero
#print axioms SixBirdsQGGR.Verdict.TwoStateClockPulse.tidal_latch_branch_one
