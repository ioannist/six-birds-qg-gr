import SixBirdsQGGR.Process.CombMixtureOutput
import SixBirdsQGGR.Process.CombNativeNormalization

/-! All finite shared-ancilla probability laws for a setting-independent
finite selector over actual circuits with branch-dependent memory dimensions.
General probability-support selectors remain a distinct original obligation. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Comb
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]

theorem outcome_sum_process {J : Type*} [Fintype J] (W : J → CMatrix Wire Wire)
    (M : AncChoi α) (N : AncChoi β) (F : CMatrix (γ×Final) (γ×Final))
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    outcomeProbability M N F σ (∑ j, W j) = ∑ j, outcomeProbability M N F σ (W j) := by
  simp_rw [← tester_output_pairing]
  rw [tester_output_sum,Matrix.mul_sum,Matrix.trace_sum]

theorem outcome_smul_process (z : ℂ) (W : CMatrix Wire Wire)
    (M : AncChoi α) (N : AncChoi β) (F : CMatrix (γ×Final) (γ×Final))
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    outcomeProbability M N F σ (z • W) = z * outcomeProbability M N F σ W := by
  simp_rw [← tester_output_pairing]
  rw [tester_output_smul,Matrix.mul_smul,Matrix.trace_smul]
  rfl

theorem branch_identity_trace (b : Branch) (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) (hM : AncTP M) (hN : AncTP N) :
    outcomeProbability M N 1 σ b.matrix = Matrix.trace σ := by
  cases b with
  | ab _ _ _ _ _ c => exact outcome_identity_trace c M N σ hM hN
  | ba _ _ _ _ _ c => exact outcome_BA_identity_trace c M N σ hM hN

theorem branch_probability_valid (b : Branch) : ProbabilityValid b.matrix := by
  cases b with
  | ab _ _ _ _ _ c => exact circuit_probability_valid c
  | ba _ _ _ _ _ c => exact circuit_BA_probability_valid c

variable {J : Type*} [Fintype J]
theorem mixture_identity_trace (p : J → ℝ) (hs : ∑ j, p j = 1) (bs : J → Branch)
    (M : AncChoi α) (N : AncChoi β) (σ : CMatrix ((α×β)×γ) ((α×β)×γ))
    (hM : AncTP M) (hN : AncTP N) :
    outcomeProbability M N 1 σ (mixture p bs) = Matrix.trace σ := by
  simp only [mixture,outcome_sum_process,outcome_smul_process,
    branch_identity_trace _ _ _ _ hM hN,← Finset.sum_mul]
  have h : (∑ j, (p j : ℂ)) = 1 := by exact_mod_cast hs
  rw [h,one_mul]

theorem mixture_probability_valid (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hs : ∑ j, p j = 1) (bs : J → Branch) : ProbabilityValid (mixture p bs) := by
  have hW : (mixture p bs).PosSemidef := Matrix.posSemidef_sum _ (fun j _ =>
    (Comb.branch_positive (bs j)).smul (by exact_mod_cast hp j))
  intro α β γ A B F _ _ _ _ _ _ _ σ M N E hpM hpN hpE hM hN hE
  apply joint_law_of_identity _ hW σ M N E hpM hpN hpE hE
  rw [mixture_identity_trace p hs bs (∑ a, M a) (∑ b, N b) σ.matrix hM hN,σ.trace_one]

end SixBirdsQGGR.Process.Comb
