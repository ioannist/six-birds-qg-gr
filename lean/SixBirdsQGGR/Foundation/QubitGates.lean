import SixBirdsQGGR.Foundation.Channel
import SixBirdsQGGR.Codes.Code8

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.QubitGates

/-- Flat logical order is 4*g+2*a+b; H acts on g and retains both matter bits. -/
def hadamard (r : ℂ) : CMatrix (Fin 8) (Fin 8) := fun i j =>
  if i.val % 4 = j.val % 4 then
    (if i.val / 4 = 1 ∧ j.val / 4 = 1 then -r else r) else 0

def czPhase (i : Fin 8) : ℂ :=
  if i.val / 4 = 1 ∧ (i.val / 2) % 2 = 1 then -1 else 1

def cz : CMatrix (Fin 8) (Fin 8) := Matrix.diagonal czPhase

def zz : CMatrix (Fin 8) (Fin 8) :=
  Matrix.diagonal (fun i => if i.val / 4 = (i.val / 2) % 2 then 1 else -1)

def xg : CMatrix (Fin 8) (Fin 8) := fun i j =>
  if i.val / 4 ≠ j.val / 4 ∧ i.val % 4 = j.val % 4 then 1 else 0

def xgza : CMatrix (Fin 8) (Fin 8) := fun i j =>
  if i.val / 4 ≠ j.val / 4 ∧ i.val % 4 = j.val % 4 then
    (if (i.val / 2) % 2 = 0 then 1 else -1) else 0

set_option maxHeartbeats 1600000 in
theorem hadamard_isometry (r : ℂ) (hr : star r * r = (1 / 2 : ℂ)) :
    IsEncoding (hadamard r) := by
  have hr' : (starRingEnd ℂ) r * r = (1 / 2 : ℂ) := hr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hadamard, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ, Fin.ext_iff] <;> linear_combination 2 * hr'

theorem cz_adjoint : cz.conjTranspose = cz := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cz, czPhase, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.ext_iff]

theorem cz_isometry : IsEncoding cz := by
  rw [IsEncoding, cz_adjoint]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cz, czPhase, Matrix.diagonal_mul, Matrix.diagonal_apply, Fin.ext_iff]

set_option maxHeartbeats 1600000 in
theorem hadamard_pullback_zz (r : ℂ) (hr : star r * r = (1 / 2 : ℂ)) :
    (hadamard r).conjTranspose * zz * hadamard r = xgza := by
  have hr' : (starRingEnd ℂ) r * r = (1 / 2 : ℂ) := hr
  ext i j
  change (∑ k, ((hadamard r).conjTranspose * zz) i k * hadamard r k j) = xgza i j
  simp only [zz, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [hadamard, xgza, Fin.sum_univ_succ, Fin.ext_iff] <;>
    first | linear_combination 2 * hr' | linear_combination -2 * hr'

theorem cz_pullback_xgza : cz.conjTranspose * xgza * cz = xg := by
  rw [cz_adjoint]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cz, czPhase, xgza, xg, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Chronological CZ then H: the later native ZZ observable pulls back to X_g. -/
theorem ordered_pullback (r : ℂ) (hr : star r * r = (1 / 2 : ℂ)) :
    (hadamard r * cz).conjTranspose * zz * (hadamard r * cz) = xg := by
  calc
    _ = cz.conjTranspose * ((hadamard r).conjTranspose * zz * hadamard r) * cz := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = xg := by rw [hadamard_pullback_zz r hr, cz_pullback_xgza]

def hChannel : KrausChannel (Fin 8) :=
  KrausChannel.ofIsometry (hadamard Code8.edgeCoefficient)
    (hadamard_isometry _ Code8.edgeCoefficient_norm)

def czChannel : KrausChannel (Fin 8) := KrausChannel.ofIsometry cz cz_isometry

end SixBirdsQGGR.QubitGates
