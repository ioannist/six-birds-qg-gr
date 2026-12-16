import SixBirdsQGGR.Mediation.ControlledSchur

/-! A matrix response algebra with at most one Hermitian off-diagonal
direction cannot implement two noncommuting controlled responses. -/
noncomputable section
set_option autoImplicit false
open scoped Matrix Kronecker Classical

namespace SixBirdsQGGR.Mediation.OneCoherenceAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem diagonal_member_commutes (A : Subalgebra ℂ (CMatrix ι ι))
    (H : CMatrix ι ι) (hH : H.IsHermitian)
    (line : ∀ X ∈ A, ∃ z : ℂ, ∀ i j, i ≠ j → X i j = z * H i j)
    {D X : CMatrix ι ι} (hD : D ∈ A) (hX : X ∈ A)
    (zeroOff : ∀ i j, i ≠ j → D i j = 0) : D * X = X * D := by
  have hd : D = Matrix.diagonal (fun i => D i i) := by
    ext i j
    by_cases hs : i = j
    · subst j
      exact (Matrix.diagonal_apply_eq _ _).symm
    · rw [zeroOff i j hs, Matrix.diagonal_apply_ne _ hs]
  have entry (i j : ι) : (D * X - X * D) i j = (D i i - D j j) * X i j := by
    conv_lhs => rw [hd]
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  obtain ⟨x, hx⟩ := line X hX
  obtain ⟨z, hz⟩ := line (D * X - X * D) (A.sub_mem (A.mul_mem hD hX) (A.mul_mem hX hD))
  ext i j
  change (D * X) i j = (X * D) i j
  apply sub_eq_zero.mp
  change (D * X - X * D) i j = 0
  by_cases hij : i = j
  · subst j
    rw [entry, sub_self, zero_mul]
  · by_cases hzero : H i j = 0
    · rw [hz i j hij, hzero, mul_zero]
    · have hrev : H j i ≠ 0 := by
        have he := congrArg (fun R : CMatrix ι ι => R i j) hH
        change star (H j i) = H i j at he
        intro h
        rw [h, star_zero] at he
        exact hzero he.symm
      have coefficient (k l : ι) (hne : k ≠ l) (hnz : H k l ≠ 0) :
          (D k k - D l l) * x = z := by
        apply mul_right_cancel₀ hnz
        rw [mul_assoc, ← hx k l hne, ← entry, hz k l hne]
      have hforward := coefficient i j hij hzero
      have hback := coefficient j i (Ne.symm hij) hrev
      have hz0 : z = 0 := by linear_combination -(hforward + hback) / 2
      rw [hz i j hij, hz0, zero_mul]

/-- In a complex matrix algebra, a single Hermitian direction for all
non-diagonal entries forces multiplication to commute. -/
theorem commutes (A : Subalgebra ℂ (CMatrix ι ι))
    (H : CMatrix ι ι) (hH : H.IsHermitian)
    (line : ∀ X ∈ A, ∃ z : ℂ, ∀ i j, i ≠ j → X i j = z * H i j)
    {X Y : CMatrix ι ι} (hX : X ∈ A) (hY : Y ∈ A) : Commute X Y := by
  change X * Y = Y * X
  obtain ⟨a, ha⟩ := line X hX
  by_cases hzero : a = 0
  · exact diagonal_member_commutes A H hH line hX hY (by
      intro i j hij
      rw [ha i j hij, hzero, zero_mul])
  · obtain ⟨b, hb⟩ := line Y hY
    let D := a • Y - b • X
    have hD : D ∈ A := A.sub_mem (A.smul_mem hY a) (A.smul_mem hX b)
    have off (i j : ι) (h : i ≠ j) : D i j = 0 := by
      simp only [D, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ha i j h, hb i j h]
      ring
    have hc := diagonal_member_commutes A H hH line hD hX off
    change (a • Y - b • X) * X = X * (a • Y - b • X) at hc
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul] at hc
    exact ((smul_right_injective (M := CMatrix ι ι) hzero) (sub_left_injective hc)).symm

/-- The full complex matter entry against an identity branch observes the
literal mediator response, with the original matter entry as coefficient. -/
theorem controlled_identity_anchor {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : κ → CMatrix ι ι) (R : CMatrix κ κ) (S : CMatrix ι ι)
    (a b : κ) (hb : U b = 1) :
    partialTraceRight (ControlledSchur.controlled U * (R ⊗ₖ S) *
      (ControlledSchur.controlled U)ᴴ) a b = R a b * Matrix.trace (U a * S) := by
  rw [ControlledSchur.partial_trace_schur]
  change Matrix.trace (S * (U b)ᴴ * U a) * R a b = _
  rw [hb, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.trace_mul_comm]
  exact mul_comm _ _

end SixBirdsQGGR.Mediation.OneCoherenceAlgebra
