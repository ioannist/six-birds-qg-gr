import SixBirdsQGGR.Operational.L0.FullSections

/-! Full-boundary qQ detects which flags are absent. This blocks an incorrect
extension of Cartesian preparation independence, while support-wise sections
remain valid mathematical reached-parent sections. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.History.FullParentSections
open Process Experiments Experiments.Physical Experiments.Physical.Nominal

theorem quantum_matrix_zero_iff (n : Carrier) (c : Qubit) :
    quantumMatrix n c = 0 ↔ geometry n c = 0 := by
  have hg : geometry n c = 0 ↔ (source n).control.matrix c c = 0 := by
    rw [← geometry_source]
    exact_mod_cast (Iff.rfl : geometry n c = 0 ↔ geometry n c = 0)
  rw [hg,quantumMatrix,← source_matrix,Preparation.seed,conditionalComb_switch _ (source n).normalized]
  by_cases h : (source n).control.matrix c c = 0
  · simp [h]
  · simp [h,branch_ne_zero _ (source n).normalized]

theorem quantum_controls_support (n m : Carrier) (h : quantum n = quantum m) (c : Qubit) :
    geometry n c = 0 ↔ geometry m c = 0 := by
  rw [← quantum_matrix_zero_iff,← quantum_matrix_zero_iff,congrFun ((quantum_eq_iff n m).mp h) c]

/-- Global Cartesian parent preparation is false at the boundary. This does
not affect the original strictly positive source-independent strict certificate. -/
theorem full_cartesian_parent_preparation_fails :
    ¬ (∀ n m : Carrier,∃ p : Carrier,quantum p = quantum n ∧ geometry p = geometry m) := by
  intro h
  obtain ⟨p,hq,hg⟩ := h (boundary 0) uniformBoundary.val
  have hp := (quantum_controls_support p (boundary 0) hq 1).mpr boundary_geometry_zero
  rw [hg] at hp
  exact uniformBoundary.property 1 hp

end SixBirdsQGGR.Operational.History.FullParentSections
