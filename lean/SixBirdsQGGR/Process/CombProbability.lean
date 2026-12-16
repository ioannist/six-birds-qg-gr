import SixBirdsQGGR.Process.CombNormalization
import SixBirdsQGGR.Process.CombExchangeOutput
import SixBirdsQGGR.Process.ProbabilityValidity

/-! Complete probability validity of the actual sequential circuit matrices.
All shared ancillary dimensions and complete PSD outcome families are covered;
no finite sampling or supplied process-validity field is used. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Comb

theorem joint_law_of_identity {α β γ A B F : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    [Fintype A] [Fintype B] [Fintype F]
    (W : CMatrix Wire Wire) (hW : W.PosSemidef)
    (σ : Density ((α×β)×γ)) (M : A → AncChoi α) (N : B → AncChoi β)
    (E : F → CMatrix (γ×Final) (γ×Final))
    (hpM : ∀ a, (M a).PosSemidef) (hpN : ∀ b, (N b).PosSemidef)
    (hpE : ∀ f, (E f).PosSemidef) (hE : ∑ f, E f = 1)
    (hi : outcomeProbability (∑ a, M a) (∑ b, N b) 1 σ.matrix W = 1) :
    (∑ a, ∑ b, ∑ f, outcomeProbability (M a) (N b) (E f) σ.matrix W) = 1 ∧
      ∀ a b f, 0 ≤ outcomeProbability (M a) (N b) (E f) σ.matrix W ∧
        outcomeProbability (M a) (N b) (E f) σ.matrix W ≤ 1 := by
  classical
  have hp (i : A×B×F) : 0 ≤ outcomeProbability (M i.1) (N i.2.1) (E i.2.2) σ.matrix W :=
    outcomeProbability_nonnegative _ _ _ _ _ (hpM _) (hpN _) (hpE _) σ.positive hW
  have hs : (∑ a, ∑ b, ∑ f, outcomeProbability (M a) (N b) (E f) σ.matrix W) = 1 := by
    simp_rw [← outcomeProbability_sum_final,← outcomeProbability_sum_right]
    rw [← outcomeProbability_sum_left,hE]
    exact hi
  refine ⟨hs,?_⟩
  intro a b f
  refine ⟨hp (a,b,f),?_⟩
  have h := Finset.single_le_sum (s:=Finset.univ) (fun i _ => hp i) (Finset.mem_univ (a,b,f))
  simpa only [Fintype.sum_prod_type,hs] using h

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem swap_ancillas_trace (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    Matrix.trace (swapAncillas σ) = Matrix.trace σ := by
  let e : ((β×α)×γ) ≃ ((α×β)×γ) :=
    ⟨swapInput,swapInput,fun _ => rfl,fun _ => rfl⟩
  simpa only [Matrix.trace,Matrix.diag_apply,swapAncillas,Matrix.submatrix_apply,e] using
    Equiv.sum_comp e (fun q => σ q q)

theorem outcome_exchange (W : CMatrix Wire Wire) (M : AncChoi α) (N : AncChoi β)
    (F : CMatrix (γ×Final) (γ×Final)) (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    outcomeProbability M N F σ (exchange W) = outcomeProbability N M F (swapAncillas σ) W := by
  classical
  rw [← tester_output_pairing,tester_exchange_output,tester_output_pairing]

variable {R E D U V : Type*} [Fintype R] [Fintype E] [Fintype D]
  [Fintype U] [Fintype V] [DecidableEq E] [DecidableEq D]
variable (C : Circuit R E D U V)

theorem outcome_BA_identity_trace [DecidableEq γ] (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) (hM : AncTP M) (hN : AncTP N) :
    outcomeProbability M N 1 σ (processBA C) = Matrix.trace σ := by
  rw [processBA,outcome_exchange,outcome_identity_trace C _ _ _ hN hM,swap_ancillas_trace]

theorem circuit_probability_valid : ProbabilityValid (process C) := by
  intro α β γ A B F _ _ _ _ _ _ _ σ M N E hpM hpN hpE hM hN hE
  apply joint_law_of_identity _ (process_positive C) σ M N E hpM hpN hpE hE
  rw [outcome_identity_trace C _ _ _ hM hN,σ.trace_one]

theorem circuit_BA_probability_valid : ProbabilityValid (processBA C) := by
  intro α β γ A B F _ _ _ _ _ _ _ σ M N E hpM hpN hpE hM hN hE
  apply joint_law_of_identity _ (processBA_positive C) σ M N E hpM hpN hpE hE
  rw [outcome_BA_identity_trace C _ _ _ hM hN,σ.trace_one]

end SixBirdsQGGR.Process.Comb
