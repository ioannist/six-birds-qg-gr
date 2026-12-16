import SixBirdsQGGR.Verdict.PositiveBusBridge

/-! The two-state Weyl phase cannot entangle separable matter whose two
opposite-corner coherences vanish. The matrix and negativity are original. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace SixBirdsQGGR.Verdict.HeadlineWeylMatter
open Mediation
open FixedMediatorWords.RetainedQubitFamilies (phaseSign)
open PositiveBusBridge (cz cz_isometry)

private theorem corner_free_transpose (R : CMatrix Classification.Path Classification.Path)
    (vanishes : ∀ i j, i.1 ≠ j.1 → i.2 ≠ j.2 → R i j = 0) :
    Classification.partialTranspose (cz * R * czᴴ) =
      cz * Classification.partialTranspose R * czᴴ := by
  simp only [cz, Matrix.diagonal_conjTranspose]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Classification.partialTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply]
  by_cases ha : a = c
  · subst c
    fin_cases a <;> fin_cases b <;> fin_cases d <;> simp [phaseSign]
  · by_cases hb : b = d
    · subst d
      rfl
    · rw [vanishes (a,d) (c,b) ha (Ne.symm hb)]
      simp

/-- Any separable matter input hiding both opposite-corner coherences has
zero original negativity after the actual two-state controlled phase. -/
theorem cz_corner_free_negativity_zero (R : Density Classification.Path)
    (hsep : Classification.SeparableMatrix R.matrix)
    (vanishes : ∀ i j, i.1 ≠ j.1 → i.2 ≠ j.2 → R.matrix i j = 0) :
    negativity (Classification.partialTranspose (cz * R.matrix * czᴴ)) = 0 := by
  have hp := Classification.separable_partialTranspose_positive R.matrix hsep
  have hout : (Classification.partialTranspose (cz * R.matrix * czᴴ)).PosSemidef := by
    rw [corner_free_transpose R.matrix vanishes]
    exact hp.mul_mul_conjTranspose_same cz
  have ht : Matrix.trace (Classification.partialTranspose (cz * R.matrix * czᴴ)) = 1 :=
    (R.encode cz cz_isometry).trace_one
  rw [negativity_eq_sum_negative _ hout.isHermitian ht]
  apply Finset.sum_eq_zero
  intro i _
  exact max_eq_left (neg_nonpos.mpr (hout.eigenvalues_nonneg i))

end SixBirdsQGGR.Verdict.HeadlineWeylMatter
