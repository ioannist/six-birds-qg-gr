import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

open scoped BigOperators Matrix

namespace SixBirdsQGGR.Mediation.OrderTransferEcho

/-- In a basis with distinct first relative phases, a second diagonal relative
action allows noncommuting branches only through an exchange of the two lines.
A nonzero trace excludes that exchange. The two equations use the same basis. -/
theorem commute_of_two_diagonal_relative_actions
    (first second : Matrix (Fin 2) (Fin 2) ℂ) (r s : Fin 2 → ℂ)
    (hunit : secondᴴ * second = 1)
    (hfirst : first = second * Matrix.diagonal r)
    (hsecond : first * first = (second * second) * Matrix.diagonal s)
    (hnz : ∀ i, r i ≠ 0) (hdistinct : r 0 ≠ r 1)
    (htrace : second.trace ≠ 0) : first * second = second * first := by
  have hr : Matrix.diagonal r * second * Matrix.diagonal r = second * Matrix.diagonal s := by
    rw [hfirst] at hsecond
    have eq := congrArg (fun X => secondᴴ * X) hsecond
    simpa only [← Matrix.mul_assoc, hunit, one_mul] using eq
  have he (i j : Fin 2) : r i * second i j * r j = second i j * s j := by
    simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) hr
  have eigenvalueProduct (i j : Fin 2) (hn : second i j ≠ 0) : r i * r j = s j := by
    apply mul_left_cancel₀ hn
    calc
      second i j * (r i * r j) = r i * second i j * r j := by ac_rfl
      _ = second i j * s j := he i j
  have sameColumn (j : Fin 2) (h0 : second 0 j ≠ 0) (h1 : second 1 j ≠ 0) : False := by
    exact hdistinct (mul_right_cancel₀ (hnz j)
      ((eigenvalueProduct 0 j h0).trans (eigenvalueProduct 1 j h1).symm))
  have horth : star (second 0 0) * second 0 1 + star (second 1 0) * second 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hunit
  have hdiag (h0 : second 0 0 ≠ 0 ∨ second 1 1 ≠ 0) :
      second 1 0 = 0 ∧ second 0 1 = 0 := by
    rcases h0 with nz | nz
    · have off : second 1 0 = 0 := by
        by_contra hz
        exact sameColumn 0 nz hz
      have off' : second 0 1 = 0 := by
        simpa [off, nz, mul_eq_zero] using horth
      exact ⟨off, off'⟩
    · have off : second 0 1 = 0 := by
        by_contra hz
        exact sameColumn 1 hz nz
      have off' : second 1 0 = 0 := by
        simpa [off, nz, mul_eq_zero] using horth
      exact ⟨off', off⟩
  have hd := hdiag (by
    by_cases hn : second 0 0 = 0
    · right
      simpa [Matrix.trace, Fin.sum_univ_two, hn] using htrace
    · exact Or.inl hn)
  have hcomm : Matrix.diagonal r * second = second * Matrix.diagonal r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal, hd.1, hd.2, mul_comm]
  rw [hfirst, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, Matrix.mul_assoc second]

end SixBirdsQGGR.Mediation.OrderTransferEcho

#print axioms SixBirdsQGGR.Mediation.OrderTransferEcho.commute_of_two_diagonal_relative_actions
