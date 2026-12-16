import SixBirdsQGGR.Process.Validity

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process

/-- Independently selectable endpoint control preparations. -/
def sectorDensity (c : Qubit) : Density Qubit where
  matrix := Matrix.diagonal (fun a => if a = c then 1 else 0)
  positive := Matrix.PosSemidef.diagonal (by intro a; change 0 ≤ (if a = c then (1 : ℂ) else 0); split_ifs <;> simp)
  trace_one := by simp [Matrix.trace]

theorem sectorDensity_entry (c a b : Qubit) :
    (sectorDensity c).matrix a b = if a = b ∧ a = c then 1 else 0 := by
  simp [sectorDensity, Matrix.diagonal_apply, ite_and]

/-- These branches are actual process-family matrices, not supplied records. -/
def branchAB (ψ : Qubit → ℂ) : CMatrix Wire Wire := switch ψ (sectorDensity 0).matrix

def branchBA (ψ : Qubit → ℂ) : CMatrix Wire Wire := switch ψ (sectorDensity 1).matrix

theorem branchAB_positive (ψ : Qubit → ℂ) : (branchAB ψ).PosSemidef :=
  switch_positive ψ _

theorem branchBA_positive (ψ : Qubit → ℂ) : (branchBA ψ).PosSemidef :=
  switch_positive ψ _

theorem branchAB_trace (ψ : Qubit → ℂ) (hψ : Normalized ψ) : Matrix.trace (branchAB ψ) = 4 :=
  switch_trace ψ hψ _

theorem branchBA_trace (ψ : Qubit → ℂ) (hψ : Normalized ψ) : Matrix.trace (branchBA ψ) = 4 :=
  switch_trace ψ hψ _

theorem branchAB_reduction (ψ : Qubit → ℂ) : discardFinal (branchAB ψ) = labAB ψ := by
  simp [branchAB, discardFinal_switch, sectorDensity]

theorem branchBA_reduction (ψ : Qubit → ℂ) : discardFinal (branchBA ψ) = labBA ψ := by
  simp [branchBA, discardFinal_switch, sectorDensity]

/-- The two ordered constraints after the final partial trace. The omitted
final-output constraint is trivial because that output is one-dimensional. -/
def ReducedOrderedAB (W : CMatrix Wire Wire) : Prop :=
  replaceBO (discardFinal W) = discardFinal W ∧
  replaceAO (replaceB (discardFinal W)) = replaceB (discardFinal W)

def ReducedOrderedBA (W : CMatrix Wire Wire) : Prop :=
  replaceAO (discardFinal W) = discardFinal W ∧
  replaceBO (replaceA (discardFinal W)) = replaceA (discardFinal W)

theorem branchAB_reduced_order (ψ : Qubit → ℂ) : ReducedOrderedAB (branchAB ψ) := by
  simp only [ReducedOrderedAB, branchAB_reduction]
  exact ⟨labAB_replaceBO ψ, labAB_ordered_second ψ⟩

theorem branchBA_reduced_order (ψ : Qubit → ℂ) : ReducedOrderedBA (branchBA ψ) := by
  simp only [ReducedOrderedBA, branchBA_reduction]
  exact ⟨labBA_replaceAO ψ, labBA_ordered_second ψ⟩

/-- Actual matrix decomposition, valid even for unnormalized control matrices. -/
theorem dephase_branch_decomposition (ψ : Qubit → ℂ) (ρ : CMatrix Qubit Qubit) :
    dephase (switch ψ ρ) = ρ 0 0 • branchAB ψ + ρ 1 1 • branchBA ψ := by
  rw [dephase_switch]
  ext i j
  rcases i with ⟨ai,ao,bi,bo,ft,fc⟩
  rcases j with ⟨aj,ao',bj,bo',ft',fc'⟩
  fin_cases fc <;> fin_cases fc' <;>
    simp [switch_entry, diagonalControl, branchAB, branchBA, sectorDensity] <;> ring

theorem control_weights_nonnegative (ρ : Density Qubit) :
    0 ≤ ρ.matrix 0 0 ∧ 0 ≤ ρ.matrix 1 1 :=
  ⟨ρ.positive.diag_nonneg, ρ.positive.diag_nonneg⟩

theorem control_weights_sum_one (ρ : Density Qubit) : ρ.matrix 0 0 + ρ.matrix 1 1 = 1 := by
  simpa [Matrix.trace, Fin.sum_univ_two] using ρ.trace_one

/-- Final-observer erasure leaves exactly the same diagonal mixture of combs. -/
theorem discarded_branch_mixture (ψ : Qubit → ℂ) (ρ : CMatrix Qubit Qubit) :
    discardFinal (switch ψ ρ) =
      ρ 0 0 • discardFinal (branchAB ψ) + ρ 1 1 • discardFinal (branchBA ψ) := by
  rw [branchAB_reduction, branchBA_reduction, discardFinal_switch]

end SixBirdsQGGR.Process
