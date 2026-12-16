import SixBirdsQGGR.Adequacy.SAU

noncomputable section
open scoped BigOperators Kronecker
namespace SixBirdsQGGR.SAU.SquaringControl

def x : CMatrix (Fin 2) (Fin 2) := fun i j => if i = j then 0 else 1

theorem x_squared : x * x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [x, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

/-- X tensor X on the declared g,a mass paths. -/
def xx : CMatrix (Fin 4) (Fin 4) :=
  (x ⊗ₖ x).submatrix (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm
    (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm

theorem xx_squared : xx * xx = 1 := by
  unfold xx
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, x_squared]
  simp

def observable : CMatrix (Fin 8) (Fin 8) :=
  (xx ⊗ₖ (1 : CMatrix (Fin 2) (Fin 2))).submatrix
    (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).symm
    (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).symm

theorem observable_squared : observable * observable = 1 := by
  unfold observable
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, xx_squared]
  simp

set_option maxRecDepth 4096 in
theorem family_expectation (t : ℝ) :
    Matrix.trace (FamilyA.matrix t * observable) = (t : ℂ) := by
  norm_num [Matrix.trace, Matrix.mul_apply, FamilyA.matrix, observable, xx, x,
    Matrix.kronecker_apply, Matrix.submatrix_apply, Matrix.one_apply,
    finProdFinEquiv, Fin.sum_univ_succ]
  norm_num [Fin.ext_iff]
  ring

/-- This squares the operator before taking the expectation. -/
theorem squared_expectation (ρ : Density (Fin 8)) :
    Matrix.trace (ρ.matrix * (observable * observable)) = 1 := by
  rw [observable_squared, Matrix.mul_one, ρ.trace_one]

def squaredReadout (p : AParameter) : ℝ :=
  (Matrix.trace ((aInput p).matrix * (observable * observable))).re

theorem squaredReadout_constant (p : AParameter) : squaredReadout p = 1 := by
  simp only [squaredReadout, squared_expectation, Complex.one_re]

/-- The unsquared operator sees the endpoint split; the squared one loses it. -/
theorem unsquaredReadout_parameter (p : AParameter) :
    (Matrix.trace ((aInput p).matrix * observable)).re = p.val := by
  rw [aInput, FamilyA.state_matrix, family_expectation, Complex.ofReal_re]

theorem squaredReadout_half_gap (f : ℝ → ℝ) :
    1 / 4 ≤ max |aTarget aOne - f (squaredReadout aOne)|
      |aTarget aZero - f (squaredReadout aZero)| := by
  have h := predictor_half_gap squaredReadout aTarget aOne aZero
    ((squaredReadout_constant aOne).trans (squaredReadout_constant aZero).symm) f
  norm_num [a_target, aOne, aZero] at h ⊢
  exact h

theorem squaredReadout_cannot_return :
    ¬ ∃ f : ℝ → ℝ, ∀ p, f (squaredReadout p) = aTarget p := by
  rintro ⟨f, hf⟩
  have h := squaredReadout_half_gap f
  rw [← hf aOne, ← hf aZero] at h
  norm_num at h

end SixBirdsQGGR.SAU.SquaringControl
