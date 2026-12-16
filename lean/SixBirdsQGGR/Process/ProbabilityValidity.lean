import SixBirdsQGGR.Process.OutcomeProbability
import SixBirdsQGGR.Process.CausalDecomposition

/-! Universal finite ancillary/instrument probability validity, explicitly
separate from independent operational-cone recognition and continuation closure. -/
noncomputable section
open scoped BigOperators ComplexOrder
universe ua ub uc va vb vc
namespace SixBirdsQGGR.Process

/-- Validity quantifies over all finite shared ancillas, all finite local outcome
families, PSD outcome Choi/effects, their total TP/completeness laws and all shared
densities. It does not assume the desired outcome probabilities as input fields. -/
def ProbabilityValid (W : CMatrix Wire Wire) : Prop :=
  ∀ (α : Type ua) (β : Type ub) (γ : Type uc) (A : Type va) (B : Type vb) (C : Type vc)
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    [Fintype A] [Fintype B] [Fintype C]
    (σ : Density ((α × β) × γ)) (M : A → AncChoi α) (N : B → AncChoi β)
    (E : C → CMatrix (γ × Final) (γ × Final)),
    (∀ a, (M a).PosSemidef) → (∀ b, (N b).PosSemidef) → (∀ c, (E c).PosSemidef) →
    AncTP (∑ a, M a) → AncTP (∑ b, N b) → (∑ c, E c = 1) →
    (∑ a, ∑ b, ∑ c, outcomeProbability (M a) (N b) (E c) σ.matrix W) = 1 ∧
    ∀ a b c, 0 ≤ outcomeProbability (M a) (N b) (E c) σ.matrix W ∧
      outcomeProbability (M a) (N b) (E c) σ.matrix W ≤ 1

theorem switch_probability_valid (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    ProbabilityValid (switch ψ ρ.matrix) := by
  intro α β γ A B C _ _ _ _ _ _ _ σ M N E hpM hpN hpE hM hN hE
  exact joint_outcome_probability_law ψ hψ ρ σ M N E hpM hpN hpE hM hN hE

theorem dephase_probability_valid (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    ProbabilityValid (dephase (switch ψ ρ.matrix)) := by
  rw [dephase_switch]
  exact switch_probability_valid ψ hψ (diagonalDensity ρ)

theorem branchAB_probability_valid (ψ : Qubit → ℂ) (hψ : Normalized ψ) :
    ProbabilityValid (branchAB ψ) := switch_probability_valid ψ hψ _

theorem branchBA_probability_valid (ψ : Qubit → ℂ) (hψ : Normalized ψ) :
    ProbabilityValid (branchBA ψ) := switch_probability_valid ψ hψ _

/-- The represented nominal-family validity return: both seven-projector and
all-finite ancillary Born criteria, together with the actual ordered dephased
convex decomposition. No assertion of operational L0 or future closure. -/
theorem represented_switch_validity (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    ProjectorValid (switch ψ ρ.matrix) ∧ ProbabilityValid (switch ψ ρ.matrix) ∧
    ProjectorValid (dephase (switch ψ ρ.matrix)) ∧ ProbabilityValid (dephase (switch ψ ρ.matrix)) ∧
    ProjectorCausalSeparable (dephase (switch ψ ρ.matrix)) ∧
    ProbabilityValid (branchAB ψ) ∧ ProbabilityValid (branchBA ψ) :=
  ⟨switch_projector_valid ψ hψ ρ,switch_probability_valid ψ hψ ρ,
    dephase_projector_valid ψ hψ ρ,dephase_probability_valid ψ hψ ρ,
    dephase_causal_decomposition ψ hψ ρ,
    branchAB_probability_valid ψ hψ,branchBA_probability_valid ψ hψ⟩

end SixBirdsQGGR.Process
