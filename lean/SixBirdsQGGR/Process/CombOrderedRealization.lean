import SixBirdsQGGR.Process.CombPrefixExtraction

/-! Realization of every PSD, trace-four matrix satisfying the existing AB or
BA order equations. The hypothesis is the abstract order class, not membership
in an already constructed circuit image. All returns retain every matrix entry. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.Comb

theorem replaceB_exchange (M : CMatrix Lab Lab) :
    replaceB (exchangeReduced M)=exchangeReduced (replaceA M) := by
  ext i j
  simp [replaceA,replaceB,exchangeReduced,exchangeLab,Matrix.submatrix_apply]

theorem exchange_order_reverse (W : CMatrix Wire Wire) (h : OrderedBA W) :
    OrderedAB (exchange W) := by
  obtain ⟨h1,h2⟩ := (orderedBA_iff W).mp h
  apply (orderedAB_iff _).mpr
  simp only [ReducedOrderedAB,discard_exchange,replaceBO_exchange,
    replaceB_exchange,replaceAO_exchange,h1,h2,and_self]

namespace Abstract
variable (W : CMatrix Wire Wire) (hp : W.PosSemidef) (ho : OrderedAB W)
  (ht : Matrix.trace W=4)

theorem ordered_circuit_return : Comb.process (fromOrdered W hp ho ht).circuit=W :=
  (fromOrdered W hp ho ht).circuit_return

theorem ordered_branch_return : (fromOrdered W hp ho ht).branch.matrix=W :=
  (fromOrdered W hp ho ht).branch_return

theorem ordered_choi_network_return :
    (ChoiNetwork.ofCircuit (fromOrdered W hp ho ht).circuit).process=W :=
  (ChoiNetwork.of_circuit_return _).trans (ordered_circuit_return W hp ho ht)

def reverseData (W : CMatrix Wire Wire) (hp : W.PosSemidef) (ho : OrderedBA W)
    (ht : Matrix.trace W=4) : Data :=
  fromOrdered (exchange W) (exchange_positive W hp) (exchange_order_reverse W ho)
    ((exchange_trace W).trans ht)

def reverseBranch (W : CMatrix Wire Wire) (hp : W.PosSemidef) (ho : OrderedBA W)
    (ht : Matrix.trace W=4) : Branch := branchBA (reverseData W hp ho ht).circuit

theorem reverse_branch_return (W : CMatrix Wire Wire) (hp : W.PosSemidef) (ho : OrderedBA W)
    (ht : Matrix.trace W=4) : (reverseBranch W hp ho ht).matrix=W := by
  rw [reverseBranch,branchBA_return,processBA,(reverseData W hp ho ht).circuit_return]
  exact exchange_involution W

theorem ordered_branch_exists (W : CMatrix Wire Wire) (hp : W.PosSemidef)
    (ho : OrderedAB W ∨ OrderedBA W) (ht : Matrix.trace W=4) : ∃ b : Branch,b.matrix=W := by
  rcases ho with hab | hba
  · exact ⟨(fromOrdered W hp hab ht).branch,ordered_branch_return W hp hab ht⟩
  · exact ⟨reverseBranch W hp hba ht,reverse_branch_return W hp hba ht⟩

theorem branch_image_iff (W : CMatrix Wire Wire) :
    (∃ b : Branch,b.matrix=W) ↔ W.PosSemidef ∧ (OrderedAB W ∨ OrderedBA W) ∧ Matrix.trace W=4 := by
  constructor
  · rintro ⟨b,rfl⟩
    refine ⟨branch_positive b,?_,branch_trace b⟩
    cases b with
    | ab _ _ _ _ _ c => exact Or.inl (process_ordered c)
    | ba _ _ _ _ _ c => exact Or.inr (processBA_ordered c)
  · rintro ⟨hp,ho,ht⟩
    exact ordered_branch_exists W hp ho ht

def realizeBranch (W : CMatrix Wire Wire) (hp : W.PosSemidef)
    (ho : OrderedAB W ∨ OrderedBA W) (ht : Matrix.trace W=4) : Branch :=
  Classical.choose (ordered_branch_exists W hp ho ht)

theorem realize_branch_return (W : CMatrix Wire Wire) (hp : W.PosSemidef)
    (ho : OrderedAB W ∨ OrderedBA W) (ht : Matrix.trace W=4) :
    (realizeBranch W hp ho ht).matrix=W :=
  Classical.choose_spec (ordered_branch_exists W hp ho ht)

theorem ordered_probability_valid (W : CMatrix Wire Wire) (hp : W.PosSemidef)
    (ho : OrderedAB W ∨ OrderedBA W) (ht : Matrix.trace W=4) : ProbabilityValid W := by
  rw [← realize_branch_return W hp ho ht]
  exact branch_probability_valid _

theorem ordered_cone (W : CMatrix Wire Wire) (hp : W.PosSemidef)
    (ho : OrderedAB W ∨ OrderedBA W) (ht : Matrix.trace W=4) : CausalCone W := by
  obtain ⟨b,hb⟩ := ordered_branch_exists W hp ho ht
  obtain ⟨hl,hoL,hr,hoR⟩ := branch_parts b
  exact ⟨b.left,b.right,hl,hoL,hr,hoR,hb.symm.trans (branch_split b)⟩

variable {α β γ A B : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [Fintype A] [Fintype B] [DecidableEq γ]

theorem ordered_output_return (W : CMatrix Wire Wire) (hp : W.PosSemidef)
    (ho : OrderedAB W ∨ OrderedBA W) (ht : Matrix.trace W=4)
    (K : A → CMatrix Qubit (α×Qubit)) (L : B → CMatrix Qubit (β×Qubit))
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    branchOutput (realizeBranch W hp ho ht) K L σ=
      testerOutput W (sourceChoi K) (sourceChoi L) σ := by
  rw [branch_output_return,realize_branch_return]

end Abstract
end SixBirdsQGGR.Process.Comb
