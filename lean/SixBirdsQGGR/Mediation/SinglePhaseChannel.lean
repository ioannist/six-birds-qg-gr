import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

namespace SixBirdsQGGR.Mediation.SinglePhaseChannel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Equal magnitudes in opposite entries give identical row and column
Gram diagonals. A diagonal column Gram then forces normality. -/
theorem normal_of_diagonal_gram (C : Matrix ι ι ℂ)
    (hmag : ∀ i j, Complex.normSq (C i j) = Complex.normSq (C j i))
    (hoff : ∀ i j, i ≠ j → (Cᴴ * C) i j = 0) :
    C * Cᴴ = Cᴴ * C := by
  let X := Cᴴ * C
  let Y := C * Cᴴ
  have hx : Xᴴ = X := by simp [X]
  have hy : Yᴴ = Y := by simp [Y]
  have hdiag (i : ι) : Y i i = X i i := by
    simp only [X, Y, Matrix.mul_apply, Matrix.conjTranspose_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (star (C j i)) (C j i)]
    change C i j * conj (C i j) = C j i * conj (C j i)
    rw [Complex.mul_conj, Complex.mul_conj, hmag i j]
  have hX : X = Matrix.diagonal (fun i => X i i) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact hoff i j hij
  have hcross : (Y * X).trace = (X * X).trace := by
    change ∑ i, (Y * X) i i = ∑ i, (X * X) i i
    apply Finset.sum_congr rfl
    intro i _
    calc
      (Y * X) i i = Y i i * X i i := by
        conv_lhs => rw [hX]
        simp [Matrix.mul_diagonal]
      _ = X i i * X i i := by rw [hdiag]
      _ = (X * X) i i := by
        conv_rhs => rw [hX]
        simp [Matrix.mul_diagonal]
  have hsq : (Y * Y).trace = (X * X).trace := by
    calc
      (Y * Y).trace = (C * (Cᴴ * C * Cᴴ)).trace := by simp [Y, Matrix.mul_assoc]
      _ = (Cᴴ * C * Cᴴ * C).trace := Matrix.trace_mul_comm _ _
      _ = (X * X).trace := by simp [X, Matrix.mul_assoc]
  have hz : ((Y - X)ᴴ * (Y - X)).trace = 0 := by
    simp only [Matrix.conjTranspose_sub, hx, hy, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.trace_sub, hsq, Matrix.trace_mul_comm X Y, hcross, sub_self]
  exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz)

end SixBirdsQGGR.Mediation.SinglePhaseChannel

#print axioms SixBirdsQGGR.Mediation.SinglePhaseChannel.normal_of_diagonal_gram
