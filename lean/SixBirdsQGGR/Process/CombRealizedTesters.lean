import SixBirdsQGGR.Process.ChoiRealization
import SixBirdsQGGR.Process.CombNativeNormalization

/-! Every PSD coupled-input tester is implemented by constructed finite Kraus
data and returned to the actual chronological circuit output. Report-dependent
spectral labels remain hidden; reported outcomes are retained separately. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Comb
variable {R E D U V α β γ : Type*} [Fintype R] [Fintype E] [Fintype D]
  [Fintype U] [Fintype V] [DecidableEq E] [DecidableEq D]
  [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
  [DecidableEq α] [DecidableEq β]
variable (C : Circuit R E D U V)


theorem realized_operators_complete (M : AncChoi α) (hM : M.PosSemidef) (htM : AncTP M) :
    (∑ r, (ChoiRealization.operators M hM r).conjTranspose*ChoiRealization.operators M hM r) = 1 := by
  apply ChoiRealization.operators_complete
  intro a b
  have h := htM a b
  by_cases hab : a=b <;> simpa [hab] using h

theorem realized_family_complete {O : Type*} [Fintype O]
    (M : O → AncChoi α) (hM : ∀ o, (M o).PosSemidef) (htM : AncTP (∑ o, M o)) :
    (∑ r, (ChoiRealization.family M hM r).conjTranspose*ChoiRealization.family M hM r) = 1 := by
  apply ChoiRealization.family_complete
  intro a b
  have h := htM a b
  by_cases hab : a=b <;> simpa [hab] using h

def realizedOutput (M : AncChoi α) (hM : M.PosSemidef) (N : AncChoi β) (hN : N.PosSemidef)
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) : CMatrix (γ×Final) (γ×Final) :=
  nativeOutput C (ChoiRealization.operators M hM) (ChoiRealization.operators N hN) σ

theorem realized_output_return (M : AncChoi α) (hM : M.PosSemidef)
    (N : AncChoi β) (hN : N.PosSemidef) (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    realizedOutput C M hM N hN σ = testerOutput (process C) M N σ := by
  rw [realizedOutput,native_output_return,ChoiRealization.choi_return,ChoiRealization.choi_return]

theorem realized_trace (M : AncChoi α) (hM : M.PosSemidef)
    (N : AncChoi β) (hN : N.PosSemidef) (σ : CMatrix ((α×β)×γ) ((α×β)×γ))
    (htM : AncTP M) (htN : AncTP N) :
    Matrix.trace (realizedOutput C M hM N hN σ) = Matrix.trace σ := by
  exact native_trace_preserved C _ _ (realized_operators_complete M hM htM)
    (realized_operators_complete N hN htN) σ

variable {A B F : Type*} [Fintype A] [Fintype B] [Fintype F]

theorem realized_joint_law (M : A → AncChoi α) (hpM : ∀ a, (M a).PosSemidef)
    (N : B → AncChoi β) (hpN : ∀ b, (N b).PosSemidef)
    (σ : Density ((α×β)×γ)) (E : F → CMatrix (γ×Final) (γ×Final))
    (hpE : ∀ f, (E f).PosSemidef) (htM : AncTP (∑ a, M a)) (htN : AncTP (∑ b, N b))
    (hE : ∑ f, E f = 1) :
    (∑ a, ∑ b, ∑ f, Matrix.trace (E f * realizedOutput C (M a) (hpM a) (N b) (hpN b) σ.matrix)) = 1 ∧
      ∀ a b f, 0 ≤ Matrix.trace (E f * realizedOutput C (M a) (hpM a) (N b) (hpN b) σ.matrix) ∧
        Matrix.trace (E f * realizedOutput C (M a) (hpM a) (N b) (hpN b) σ.matrix) ≤ 1 := by
  simp_rw [realized_output_return,tester_output_pairing]
  exact circuit_probability_valid C _ _ _ _ _ _ σ M N E hpM hpN hpE htM htN hE

theorem realized_forget (M : A → AncChoi α) (hpM : ∀ a, (M a).PosSemidef)
    (N : B → AncChoi β) (hpN : ∀ b, (N b).PosSemidef)
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    (∑ a, ∑ b, realizedOutput C (M a) (hpM a) (N b) (hpN b) σ) =
      nativeOutput C (ChoiRealization.family M hpM) (ChoiRealization.family N hpN) σ := by
  simp_rw [realized_output_return]
  rw [native_output_return,ChoiRealization.family_choi,ChoiRealization.family_choi,
    tester_output_sum_left]
  simp_rw [tester_output_sum_right]

end SixBirdsQGGR.Process.Comb
