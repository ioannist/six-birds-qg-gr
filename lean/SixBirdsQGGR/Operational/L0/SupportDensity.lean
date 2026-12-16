import SixBirdsQGGR.Operational.L0.NominalAssembly

/-! Qubit support-uniform preparation. Both active sectors get 1/2; a sole
active sector gets weight 1. Every absent sector stays absent. This is an
actual density preparation with the existing canonical operational source. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.History.FullParentSections
open Process Experiments Experiments.Physical Experiments.Physical.Nominal

def halfDensity : Density Qubit := Parents.diagonalMix (1/2) (by norm_num) (by norm_num)

def supportDensity (ρ : Density Qubit) : Density Qubit :=
  if ρ.matrix 0 0 = 0 then sectorDensity 1
  else if ρ.matrix 1 1 = 0 then sectorDensity 0 else halfDensity

theorem density_diagonal_sum (ρ : Density Qubit) : ρ.matrix 0 0 + ρ.matrix 1 1 = 1 := by
  simpa only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two] using ρ.trace_one

theorem density_not_both_zero (ρ : Density Qubit) :
    ¬ (ρ.matrix 0 0 = 0 ∧ ρ.matrix 1 1 = 0) := by
  rintro ⟨h0,h1⟩
  have h := density_diagonal_sum ρ
  rw [h0,h1] at h
  norm_num at h

theorem half_diag (c : Qubit) : halfDensity.matrix c c = 1/2 := by
  fin_cases c <;> norm_num [halfDensity,Parents.diagonalMix_diag]

theorem support_zero_iff (ρ : Density Qubit) (c : Qubit) :
    (supportDensity ρ).matrix c c = 0 ↔ ρ.matrix c c = 0 := by
  by_cases h0 : ρ.matrix 0 0 = 0
  · have h1 : ρ.matrix 1 1 ≠ 0 := fun h => density_not_both_zero ρ ⟨h0,h⟩
    fin_cases c <;> simp [supportDensity,h0,h1,sectorDensity_entry]
  · by_cases h1 : ρ.matrix 1 1 = 0
    · fin_cases c <;> simp [supportDensity,h0,h1,sectorDensity_entry]
    · fin_cases c <;> simp [supportDensity,h0,h1,half_diag]

theorem branch_ne_zero (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ) (c : Qubit) :
    Process.branch ψ c ≠ 0 := by
  intro h
  have ht := Process.branch_trace ψ hψ c
  rw [h,Matrix.trace_zero] at ht
  norm_num at ht

theorem support_conditional_return (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ)
    (ρ : Density Qubit) (c : Qubit) :
    conditionalComb (switch ψ (supportDensity ρ).matrix) c = conditionalComb (switch ψ ρ.matrix) c := by
  rw [conditionalComb_switch ψ hψ,conditionalComb_switch ψ hψ]
  by_cases h : ρ.matrix c c = 0
  · rw [if_pos h,if_pos ((support_zero_iff ρ c).mpr h)]
  · rw [if_neg h,if_neg (fun hz => h ((support_zero_iff ρ c).mp hz))]

def supportQuantumMatrix (q : Qubit → CMatrix Wire Wire) : CMatrix Wire Wire :=
  if q 0 = 0 then q 1 else if q 1 = 0 then q 0 else (1/2 : ℂ) • q 0 + (1/2 : ℂ) • q 1

theorem half_switch_decomposition (ψ : Qubit → ℂ) :
    switch ψ halfDensity.matrix = (1/2 : ℂ) • Process.branch ψ 0 + (1/2 : ℂ) • Process.branch ψ 1 := by
  have h := dephase_branch_decomposition ψ halfDensity.matrix
  rw [dephase_switch,show diagonalControl halfDensity.matrix = halfDensity.matrix from
    Parents.diagonalMix_fixed _ _ _] at h
  simpa only [half_diag,branchAB,branchBA,Process.branch] using h

theorem support_switch_formula (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ) (ρ : Density Qubit) :
    switch ψ (supportDensity ρ).matrix = supportQuantumMatrix (fun c => conditionalComb (switch ψ ρ.matrix) c) := by
  simp only [conditionalComb_switch ψ hψ]
  by_cases h0 : ρ.matrix 0 0 = 0
  · have h1 : ρ.matrix 1 1 ≠ 0 := fun h => density_not_both_zero ρ ⟨h0,h⟩
    simp [supportDensity,supportQuantumMatrix,h0,h1,Process.branch]
  · by_cases h1 : ρ.matrix 1 1 = 0
    · simp [supportDensity,supportQuantumMatrix,h0,h1,branch_ne_zero ψ hψ] <;> rfl
    · simpa [supportDensity,supportQuantumMatrix,h0,h1,branch_ne_zero ψ hψ] using half_switch_decomposition ψ

end SixBirdsQGGR.Operational.History.FullParentSections
