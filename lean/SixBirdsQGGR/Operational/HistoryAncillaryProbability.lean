import SixBirdsQGGR.Operational.HistoryAncillaryTesters

/-! Probability laws for the native scalar tester. Quantifiers include every
finite shared A'B'F' carrier and coupled outcome family; only totals are TP.
Geometry positivity and normalized preparation are prior native theorems,
not assumed probability-validity fields. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.History.Ancillary
open Process
universe ua ub uc

theorem coefficient_positive (s : Data) (hs : Positive s) (ψ : Qubit → ℂ) :
    Matrix.PosSemidef (coefficient s ψ) := by
  rw [coefficient_return]
  exact ((positive_iff_matrix s).mp hs).mul_mul_conjTranspose_same _

theorem response_nonnegative {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (s : Data) (hs : Positive s) (ψ : Qubit → ℂ)
    (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ))
    (hM : M.PosSemidef) (hN : N.PosSemidef) (hE : E.PosSemidef) (hσ : σ.PosSemidef) :
    0 ≤ response s ψ M N E σ := by
  rw [response,evaluate_return]
  exact outcomeProbability_nonnegative M N E σ _ hM hN hE hσ (coefficient_positive s hs ψ)

theorem response_real {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (s : Data) (hs : Positive s) (ψ : Qubit → ℂ)
    (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ))
    (hM : M.PosSemidef) (hN : N.PosSemidef) (hE : E.PosSemidef) (hσ : σ.PosSemidef) :
    (response s ψ M N E σ).im = 0 :=
  (Complex.nonneg_iff.mp (response_nonnegative s hs ψ M N E σ hM hN hE hσ)).2.symm

theorem response_normalized {α β γ A B C : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ] [Fintype A] [Fintype B] [Fintype C]
    (s : Data) (hs : Positive s) (hn : History.Normalized s) (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ)
    (σ : Density ((α × β) × γ)) (M : A → AncChoi α) (N : B → AncChoi β)
    (E : C → CMatrix (γ × Final) (γ × Final))
    (hM : AncTP (∑ a, M a)) (hN : AncTP (∑ b, N b)) (hE : ∑ c, E c = 1) :
    (∑ a, ∑ b, ∑ c, response s ψ (M a) (N b) (E c) σ.matrix) = 1 := by
  simp_rw [response_return]
  exact joint_outcomes_normalized ψ hψ (recognizedDensity s hs hn) σ M N E hM hN hE

def probability {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (s : Data) (ψ : Qubit → ℂ) (M : AncChoi α) (N : AncChoi β)
    (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) : ℝ := (response s ψ M N E σ).re

theorem probability_return {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (s : Data) (hs : Positive s) (ψ : Qubit → ℂ)
    (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ))
    (hM : M.PosSemidef) (hN : N.PosSemidef) (hE : E.PosSemidef) (hσ : σ.PosSemidef) :
    (probability s ψ M N E σ : ℂ) = outcomeProbability M N E σ (switch ψ (matrix s)) := by
  rw [← response_return]
  exact Complex.ext rfl (by simp [probability,response_real s hs ψ M N E σ hM hN hE hσ])

theorem probability_law {α β γ A B C : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ] [Fintype A] [Fintype B] [Fintype C]
    (s : Data) (hs : Positive s) (hn : History.Normalized s) (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ)
    (σ : Density ((α × β) × γ)) (M : A → AncChoi α) (N : B → AncChoi β)
    (E : C → CMatrix (γ × Final) (γ × Final))
    (hpM : ∀ a, (M a).PosSemidef) (hpN : ∀ b, (N b).PosSemidef) (hpE : ∀ c, (E c).PosSemidef)
    (hM : AncTP (∑ a, M a)) (hN : AncTP (∑ b, N b)) (hE : ∑ c, E c = 1) :
    (∑ a, ∑ b, ∑ c, probability s ψ (M a) (N b) (E c) σ.matrix) = 1 ∧
    ∀ a b c, 0 ≤ probability s ψ (M a) (N b) (E c) σ.matrix ∧ probability s ψ (M a) (N b) (E c) σ.matrix ≤ 1 := by
  have h := joint_outcome_probability_law ψ hψ (recognizedDensity s hs hn) σ M N E hpM hpN hpE hM hN hE
  constructor
  · simp only [probability,← Complex.re_sum]
    rw [response_normalized s hs hn ψ hψ σ M N E hM hN hE]
    rfl
  · intro a b c
    simpa only [probability,response_return] using
      And.intro (Complex.nonneg_iff.mp (h.2 a b c).1).1 (Complex.le_def.mp (h.2 a b c).2).1

/-- The extended geometry tests retain every old declared word test and add
all coupled shared-ancilla outcomes. Neither conjunct is a matrix-image test. -/
def ExpandedPositive (s : Data) : Prop := Protocols.WordPositive s ∧
  ∀ (α : Type ua) (β : Type ub) (γ : Type uc) [Fintype α] [Fintype β] [Fintype γ]
    (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)),
    M.PosSemidef → N.PosSemidef → E.PosSemidef → σ.PosSemidef →
      0 ≤ response s WitnessModel.target M N E σ

theorem expanded_positive_iff (s : Data) : ExpandedPositive.{ua,ub,uc} s ↔ Positive s := by
  constructor
  · intro h
    exact (Protocols.word_positive_iff s).mp h.1
  · intro hs
    refine ⟨(Protocols.word_positive_iff s).mpr hs,?_⟩
    intro α β γ _ _ _ M N E σ hM hN hE hσ
    exact response_nonnegative s hs WitnessModel.target M N E σ hM hN hE hσ

theorem completed_preparation_expanded_range (s : Data) :
    (∃ p : CauchyPreparation, evaluateLimit p = s) ↔ ExpandedPositive.{ua,ub,uc} s ∧ History.Normalized s := by
  rw [canonical_preparation_exact_range,expanded_positive_iff,Protocols.word_positive_iff]

end SixBirdsQGGR.Operational.History.Ancillary
