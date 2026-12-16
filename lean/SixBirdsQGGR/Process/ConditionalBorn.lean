import SixBirdsQGGR.Process.ConditionalSlices

/-! Actual fixed-order conditional statistics: the numerator is the Born
probability for a final target effect and a specified computational flag. The
normalizing event uses identity labs and the complete target identity. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process

def flaggedEffect (H : CMatrix Qubit Qubit) (c : Qubit) := H ⊗ₖ (sectorDensity c).matrix

theorem flaggedEffect_positive (H : CMatrix Qubit Qubit) (hH : H.PosSemidef) (c : Qubit) :
    (flaggedEffect H c).PosSemidef := hH.kronecker (sectorDensity c).positive

theorem bornFinal_smul_process (a : ℂ) (M N : Choi)
    (E : CMatrix (Qubit × Qubit) (Qubit × Qubit)) (W : CMatrix Wire Wire) :
    bornFinal M N E (a • W) = a * bornFinal M N E W := by
  simp [bornFinal, Matrix.submatrix_smul, Matrix.trace_smul]

theorem flagged_effect_restricts_sector (M N : Choi) (H : CMatrix Qubit Qubit)
    (W : CMatrix Wire Wire) (c : Qubit) :
    bornFinal M N (flaggedEffect H c) W =
      bornFinal M N (flaggedEffect H c) (sectorBlock W c) := by
  unfold bornFinal
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro r _
  simp only [Matrix.kroneckerMap_apply, flaggedEffect, sectorDensity_entry,
    Matrix.submatrix_apply, sectorBlock, splitWire, Equiv.coe_fn_symm_mk, attach]
  by_cases hp : p.2.2 = c <;> by_cases hr : r.2.2 = c <;>
    simp_all [eq_comm]

/-- Applies to arbitrary local outcome matrices and target effects; hence to
every trusted instrument outcome, not merely nonselective TP totals. -/
theorem conditioned_born_numerator (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : CMatrix Qubit Qubit) (M N : Choi) (H : CMatrix Qubit Qubit)
    (c : Qubit) (hc : ρ c c ≠ 0) :
    bornFinal M N (flaggedEffect H c) (switch ψ ρ) =
      ρ c c * bornFinal M N (flaggedEffect H c) (conditionalComb (switch ψ ρ) c) := by
  rw [flagged_effect_restricts_sector M N H (switch ψ ρ) c,
    sectorBlock_switch, bornFinal_smul_process,
    conditionalComb_switch_nonzero ψ hψ ρ c hc]

theorem conditioned_born_division (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : CMatrix Qubit Qubit) (M N : Choi) (H : CMatrix Qubit Qubit)
    (c : Qubit) (hc : ρ c c ≠ 0) :
    bornFinal M N (flaggedEffect H c) (switch ψ ρ) / sectorWeight (switch ψ ρ) c =
      bornFinal M N (flaggedEffect H c) (conditionalComb (switch ψ ρ) c) := by
  rw [conditioned_born_numerator ψ hψ ρ M N H c hc, sectorWeight_switch ψ hψ]
  exact mul_div_cancel_left₀ _ hc

theorem flagged_identity_is_sector (c : Qubit) :
    flaggedEffect (1 : CMatrix Qubit Qubit) c = sectorEffect c := by
  ext ⟨t,g⟩ ⟨u,h⟩
  simp only [flaggedEffect, Matrix.kroneckerMap_apply, Matrix.one_apply,
    sectorDensity_entry, sectorEffect, Matrix.diagonal_apply]
  by_cases ht : t = u <;> by_cases hg : g = h <;>
    by_cases hc : g = c <;> simp_all

theorem density_nonzero_iff_positive (ρ : Density Qubit) (c : Qubit) :
    ρ.matrix c c ≠ 0 ↔ 0 < ρ.matrix c c := by
  constructor
  · intro h
    exact lt_of_le_of_ne ρ.positive.diag_nonneg h.symm
  · exact ne_of_gt

end SixBirdsQGGR.Process
