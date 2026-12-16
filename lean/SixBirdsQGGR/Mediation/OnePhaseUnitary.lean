import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.Ring

/-! A necessary unitary constraint on a single Hermitian off-diagonal line. -/

open scoped Matrix

namespace SixBirdsQGGR.Mediation.OnePhaseUnitary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A two-step matrix entry outside the declared off-diagonal line forces
every unitary on that line to be diagonal. No gate factorization is used. -/
theorem diagonal_of_missing_square
    {H U : Matrix ι ι ℂ} (hermitian : H.IsHermitian)
    (unitary : Uᴴ * U = 1) (z : ℂ)
    (off : ∀ i j, i ≠ j → U i j = z * H i j)
    {i j : ι} (distinct : i ≠ j) (missing : H i j = 0)
    (square : (H * H) i j ≠ 0) :
    ∀ a b, a ≠ b → U a b = 0 := by
  have hermitianEntry (k : ι) : star (H k i) = H i k := by
    exact congrArg (fun M : Matrix ι ι ℂ => M i k) hermitian
  have entry (k : ι) :
      star (U k i) * U k j = (star z * z) * (H i k * H k j) := by
    by_cases hi : k = i
    · subst k
      rw [off i j distinct, missing]
      simp
    by_cases hj : k = j
    · subst k
      rw [off j i (Ne.symm distinct), star_mul, hermitianEntry j, missing]
      simp
    rw [off k i hi, off k j hj, star_mul, hermitianEntry k]
    ring
  have vanishes : (star z * z) * (H * H) i j = 0 := by
    calc
      (star z * z) * (H * H) i j =
          ∑ k, (star z * z) * (H i k * H k j) := by
        rw [Matrix.mul_apply, Finset.mul_sum]
      _ = (Uᴴ * U) i j := by simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, entry]
      _ = 0 := by rw [unitary, Matrix.one_apply_ne distinct]
  have hz : z = 0 := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp vanishes).resolve_right square) with h | h
    · simpa using congrArg star h
    · exact h
  intro a b hab
  rw [off a b hab, hz, zero_mul]

end SixBirdsQGGR.Mediation.OnePhaseUnitary
