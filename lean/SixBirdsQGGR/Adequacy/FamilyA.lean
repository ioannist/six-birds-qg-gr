import SixBirdsQGGR.Foundation.States
import SixBirdsQGGR.Foundation.QubitGates
import SixBirdsQGGR.Adequacy.HermitianAdapter

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.FamilyA

/-- |+>_g |+>_a |0>_b and |->_g |+>_a |0>_b, in flat order 4*g+2*a+b. -/
def ketPlus (i : Fin 8) : ℂ := if i.val % 2 = 0 then 1 / 2 else 0
def ketMinus (i : Fin 8) : ℂ :=
  if i.val % 2 = 0 then (if i.val < 4 then 1 / 2 else -(1 / 2)) else 0

theorem ketPlus_normalized : ∑ i, ketPlus i * star (ketPlus i) = 1 := by
  norm_num [ketPlus, Fin.sum_univ_succ, map_ofNat]

theorem ketMinus_normalized : ∑ i, ketMinus i * star (ketMinus i) = 1 := by
  norm_num [ketMinus, Fin.sum_univ_succ, map_ofNat]

def state (t : ℝ) (ht0 : -1 ≤ t) (ht1 : t ≤ 1) : Density (Fin 8) :=
  Density.mix ((1 + t) / 2) (by linarith) (by linarith)
    (Density.pure ketPlus ketPlus_normalized) (Density.pure ketMinus ketMinus_normalized)

/-- The declared tensor family (I+tX)/2 tensor |+><+| tensor |0><0|. -/
def matrix (t : ℝ) : CMatrix (Fin 8) (Fin 8) := fun i j =>
  if i.val % 2 = 0 ∧ j.val % 2 = 0 then
    (if i.val / 4 = j.val / 4 then 1 / 4 else (t : ℂ) / 4) else 0

set_option maxHeartbeats 1600000 in
theorem state_matrix (t : ℝ) (ht0 : -1 ≤ t) (ht1 : t ≤ 1) :
    (state t ht0 ht1).matrix = matrix t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [state, Density.mix, Density.pure, matrix, ketPlus, ketMinus,
      Matrix.vecMulVec, smul_eq_mul, map_ofNat] <;> push_cast <;> ring

def sector : Fin 8 → Fin 2 := Adequacy.FamilyAProbe.sector

theorem pinched_constant (t : ℝ) : pinching sector (matrix t) = matrix 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pinching, Sbtq.recordPinch, matrix, sector, Adequacy.FamilyAProbe.sector,
      Fin.ext_iff]

theorem coherence_expectation (t : ℝ) : Matrix.trace (matrix t * QubitGates.xg) = (t : ℂ) := by
  norm_num [Matrix.trace, Matrix.mul_apply, matrix, QubitGates.xg, Fin.sum_univ_succ]
  ring

theorem probe_identification : QubitGates.xg = Adequacy.FamilyAProbe.matrix := rfl

end SixBirdsQGGR.FamilyA
