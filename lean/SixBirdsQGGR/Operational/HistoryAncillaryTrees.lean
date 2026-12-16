import SixBirdsQGGR.Operational.HistoryAncillaryProbability

/-! Scalar coefficient updates and actual final adaptive trees with fully shared
ancillary testers. Only the complete tree sum is normalized. A selected leaf
keeps its actual mass and chronology; no selected process validity is assumed. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.History.Ancillary
open Process InstrumentTrees

def evolveKernel {δ : Type*} [Fintype δ] (L : δ → CMatrix Final Final) (K : Wire → Wire → ℂ) :
    Wire → Wire → ℂ := fun i j => ∑ r, ∑ f : Final, ∑ g : Final,
  L r (finalIndex i) f * K (attach (labIndex i) f) (attach (labIndex j) g) * star (L r (finalIndex j) g)

theorem evolve_kernel_return {δ : Type*} [Fintype δ] (L : δ → CMatrix Final Final) (K : CMatrix Wire Wire) :
    evolveKernel L K = FinalOperations.apply L K := by
  ext i j
  simp only [evolveKernel,FinalOperations.apply,krausMap,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,FinalOperations.block,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  exact Finset.sum_comm

def leafKernel (s : Data) (ψ : Qubit → ℂ) (T : Protocol) (l : Leaves T) :=
  evolveKernel (InstrumentTrees.operator T l) (coefficient s ψ)
def totalKernel (s : Data) (ψ : Qubit → ℂ) (T : Protocol) :=
  evolveKernel (InstrumentTrees.family T) (coefficient s ψ)

theorem leaf_kernel_return (s : Data) (ψ : Qubit → ℂ) (T : Protocol) (l : Leaves T) :
    leafKernel s ψ T l = InstrumentTrees.branch T l (switch ψ (matrix s)) := by
  rw [leafKernel,evolve_kernel_return,coefficient_return]
  rfl

theorem total_kernel_return (s : Data) (ψ : Qubit → ℂ) (T : Protocol) :
    totalKernel s ψ T = InstrumentTrees.total T (switch ψ (matrix s)) := by
  rw [totalKernel,evolve_kernel_return,coefficient_return]
  rfl

theorem kernel_forget (s : Data) (ψ : Qubit → ℂ) (T : Protocol) :
    (∑ l, leafKernel s ψ T l) = totalKernel s ψ T := by
  simp_rw [leaf_kernel_return,total_kernel_return]
  exact InstrumentTrees.forget T _

def leafResponse {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (s : Data) (ψ : Qubit → ℂ) (T : Protocol) (l : Leaves T)
    (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) : ℂ := evaluate (leafKernel s ψ T l) M N E σ

def totalResponse {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (s : Data) (ψ : Qubit → ℂ) (T : Protocol)
    (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) : ℂ := evaluate (totalKernel s ψ T) M N E σ

theorem leaf_response_return {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (s : Data) (ψ : Qubit → ℂ) (T : Protocol) (l : Leaves T)
    (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    leafResponse s ψ T l M N E σ = outcomeProbability M N E σ (InstrumentTrees.branch T l (switch ψ (matrix s))) := by
  rw [leafResponse,evaluate_return,leaf_kernel_return]

theorem total_response_return {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (s : Data) (ψ : Qubit → ℂ) (T : Protocol)
    (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    totalResponse s ψ T M N E σ = outcomeProbability M N E σ (InstrumentTrees.total T (switch ψ (matrix s))) := by
  rw [totalResponse,evaluate_return,total_kernel_return]

theorem response_forget {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (s : Data) (ψ : Qubit → ℂ) (T : Protocol)
    (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    (∑ l, leafResponse s ψ T l M N E σ) = totalResponse s ψ T M N E σ := by
  simp only [leafResponse,totalResponse,← evaluate_sum,kernel_forget]

theorem leaf_response_nonnegative {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (s : Data) (hs : Positive s) (ψ : Qubit → ℂ) (T : Protocol) (l : Leaves T)
    (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ))
    (hM : M.PosSemidef) (hN : N.PosSemidef) (hE : E.PosSemidef) (hσ : σ.PosSemidef) :
    0 ≤ leafResponse s ψ T l M N E σ := by
  rw [leafResponse,evaluate_return]
  apply outcomeProbability_nonnegative _ _ _ _ _ hM hN hE hσ
  rw [leaf_kernel_return,← coefficient_return]
  exact InstrumentTrees.branch_positive T l _ (coefficient_positive s hs ψ)

theorem tree_normalized {α β γ A B C : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ] [Fintype A] [Fintype B] [Fintype C]
    (s : Data) (hs : Positive s) (hn : History.Normalized s) (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ)
    (T : Protocol) (σ : Density ((α × β) × γ))
    (M : A → AncChoi α) (N : B → AncChoi β) (E : C → CMatrix (γ × Final) (γ × Final))
    (hpM : ∀ a, (M a).PosSemidef) (hpN : ∀ b, (N b).PosSemidef) (hpE : ∀ c, (E c).PosSemidef)
    (hM : AncTP (∑ a, M a)) (hN : AncTP (∑ b, N b)) (hE : ∑ c, E c = 1) :
    (∑ a, ∑ b, ∑ c, ∑ l : Leaves T, leafResponse s ψ T l (M a) (N b) (E c) σ.matrix) = 1 := by
  simp_rw [response_forget,total_response_return]
  exact (InstrumentTrees.total_probability_valid T _ (switch_positive ψ (recognizedDensity s hs hn))
    (switch_probability_valid ψ hψ (recognizedDensity s hs hn))
      α β γ A B C σ M N E hpM hpN hpE hM hN hE).1

theorem tree_probability_bounds {α β γ A B C : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ] [Fintype A] [Fintype B] [Fintype C]
    (s : Data) (hs : Positive s) (hn : History.Normalized s) (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ)
    (T : Protocol) (σ : Density ((α × β) × γ))
    (M : A → AncChoi α) (N : B → AncChoi β) (E : C → CMatrix (γ × Final) (γ × Final))
    (hpM : ∀ a, (M a).PosSemidef) (hpN : ∀ b, (N b).PosSemidef) (hpE : ∀ c, (E c).PosSemidef)
    (hM : AncTP (∑ a, M a)) (hN : AncTP (∑ b, N b)) (hE : ∑ c, E c = 1)
    (a : A) (b : B) (c : C) (l : Leaves T) :
    0 ≤ (leafResponse s ψ T l (M a) (N b) (E c) σ.matrix).re ∧
      (leafResponse s ψ T l (M a) (N b) (E c) σ.matrix).re ≤ 1 := by
  classical
  have hp (z : A × B × C × Leaves T) :
      0 ≤ (leafResponse s ψ T z.2.2.2 (M z.1) (N z.2.1) (E z.2.2.1) σ.matrix).re :=
    (Complex.nonneg_iff.mp (leaf_response_nonnegative s hs ψ T _ _ _ _ _ (hpM _) (hpN _) (hpE _) σ.positive)).1
  refine ⟨hp (a,b,c,l),?_⟩
  have ht := congrArg Complex.re (tree_normalized s hs hn ψ hψ T σ M N E hpM hpN hpE hM hN hE)
  simp only [Complex.re_sum,Complex.one_re] at ht
  have hle := Finset.single_le_sum (s := Finset.univ) (fun z _ => hp z) (Finset.mem_univ (a,b,c,l))
  simpa only [Fintype.sum_prod_type,ht] using hle

end SixBirdsQGGR.Operational.History.Ancillary
