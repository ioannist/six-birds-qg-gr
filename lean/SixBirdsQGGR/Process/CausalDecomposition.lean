import SixBirdsQGGR.Process.Projectors

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process

/-- Full seven-projector ordered-process convex decomposition, with real weights.
Operational ancillary normalization is verified separately from this predicate. -/
def ProjectorCausalSeparable (W : CMatrix Wire Wire) : Prop :=
  ∃ p : ℝ, ∃ U V : CMatrix Wire Wire,
    0 ≤ p ∧ p ≤ 1 ∧ ProjectorValid U ∧ ProjectorValid V ∧
    OrderedAB U ∧ OrderedBA V ∧ W = p • U + (1-p) • V

theorem control_weight_real (ρ : Density Qubit) (c : Qubit) :
    ((ρ.matrix c c).re : ℂ) = ρ.matrix c c := by
  apply Complex.ext
  · rfl
  · simpa using (Complex.nonneg_iff.mp (ρ.positive.diag_nonneg (i:=c))).2

theorem control_weight_interval (ρ : Density Qubit) :
    0 ≤ (ρ.matrix 0 0).re ∧ (ρ.matrix 0 0).re ≤ 1 := by
  have h0 := (Complex.nonneg_iff.mp (ρ.positive.diag_nonneg (i:=0))).1
  have h1 := (Complex.nonneg_iff.mp (ρ.positive.diag_nonneg (i:=1))).1
  have hs := congrArg Complex.re (control_weights_sum_one ρ)
  simp only [Complex.add_re,Complex.one_re] at hs
  exact ⟨h0, by linarith⟩

theorem control_other_weight (ρ : Density Qubit) :
    ((1 - (ρ.matrix 0 0).re : ℝ) : ℂ) = ρ.matrix 1 1 := by
  have h0 := control_weight_real ρ 0
  have hs := control_weights_sum_one ρ
  push_cast
  linear_combination -hs -h0

theorem dephase_real_branch_mixture (ψ : Qubit → ℂ) (ρ : Density Qubit) :
    dephase (switch ψ ρ.matrix) =
      (ρ.matrix 0 0).re • branchAB ψ + (1-(ρ.matrix 0 0).re) • branchBA ψ := by
  rw [dephase_branch_decomposition]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,
    control_weight_real,control_other_weight,smul_eq_mul]

theorem dephase_causal_decomposition (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    ProjectorCausalSeparable (dephase (switch ψ ρ.matrix)) := by
  rcases control_weight_interval ρ with ⟨h0,h1⟩
  exact ⟨(ρ.matrix 0 0).re,branchAB ψ,branchBA ψ,h0,h1,
    branchAB_projector_valid ψ hψ,branchBA_projector_valid ψ hψ,
    branchAB_ordered ψ,branchBA_ordered ψ,dephase_real_branch_mixture ψ ρ⟩

end SixBirdsQGGR.Process
