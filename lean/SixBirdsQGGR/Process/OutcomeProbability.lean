import SixBirdsQGGR.Process.Ancillary
import SixBirdsQGGR.Process.TraceProbability

/-! Full tripartite Born probabilities with arbitrary finite shared A′B′F′
ancilla state and coupled local input operations. F has trivial output, so its
Choi operators are ordinary effects on its entire ancillary/target/control input. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process

abbrev Final := Qubit × Qubit
abbrev OutcomeCarrier (α β γ : Type*) := ((α × β) × Lab) × (γ × Final)

/-- The exact permutation joining each party to its own ancillary input. -/
def extendedProcess {α β γ : Type*}
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (W : CMatrix Wire Wire) :
    CMatrix (OutcomeCarrier α β γ) (OutcomeCarrier α β γ) :=
  (σ ⊗ₖ W).submatrix
    (fun p => ((p.1.1,p.2.1),attach p.1.2 p.2.2))
    (fun p => ((p.1.1,p.2.1),attach p.1.2 p.2.2))

def outcomeProbability {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (W : CMatrix Wire Wire) : ℂ :=
  Matrix.trace ((ancTest M N ⊗ₖ E) * extendedProcess σ W)

theorem extendedProcess_positive {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (W : CMatrix Wire Wire)
    (hσ : σ.PosSemidef) (hW : W.PosSemidef) : (extendedProcess σ W).PosSemidef :=
  (hσ.kronecker hW).submatrix _

theorem outcomeProbability_nonnegative {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (W : CMatrix Wire Wire)
    (hM : M.PosSemidef) (hN : N.PosSemidef) (hE : E.PosSemidef)
    (hσ : σ.PosSemidef) (hW : W.PosSemidef) : 0 ≤ outcomeProbability M N E σ W :=
  trace_psd_pairing _ _ ((ancTest_positive M N hM hN).kronecker hE)
    (extendedProcess_positive σ W hσ hW)

/-- Tracing the whole final input also traces its share of the entangled ancilla.
The remaining ancillary state need not be a product across A′ and B′. -/
theorem extendedProcess_final_trace {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (W : CMatrix Wire Wire) :
    partialTraceRight (extendedProcess σ W) = partialTraceRight σ ⊗ₖ discardFinal W := by
  ext ⟨u,i⟩ ⟨v,j⟩
  simp only [partialTraceRight,extendedProcess,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type,discardFinal,attach,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  exact Finset.sum_comm

theorem outcomeProbability_identity {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq γ] (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (W : CMatrix Wire Wire) :
    outcomeProbability M N 1 σ W = ancBornLab M N (partialTraceRight σ) (discardFinal W) := by
  rw [outcomeProbability,trace_tensor_identity,extendedProcess_final_trace]
  rfl

theorem outcomeProbability_switch_identity_normalized {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit)
    (σ : Density ((α × β) × γ)) (M : AncChoi α) (N : AncChoi β)
    (hM : AncTP M) (hN : AncTP N) :
    outcomeProbability M N 1 σ.matrix (switch ψ ρ.matrix) = 1 := by
  rw [outcomeProbability_identity]
  exact ancBornLab_switch_normalized ψ hψ ρ σ.marginalRight M N hM hN

theorem outcomeProbability_sum_left {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (M : δ → AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (W : CMatrix Wire Wire) :
    outcomeProbability (∑ a, M a) N E σ W = ∑ a, outcomeProbability (M a) N E σ W := by
  have ht : ancTest (∑ a, M a) N = ∑ a, ancTest (M a) N := by
    ext i j
    simp [ancTest,Matrix.sum_apply,Finset.mul_sum,Finset.sum_mul]
  have he : (ancTest (∑ a, M a) N) ⊗ₖ E = ∑ a, (ancTest (M a) N) ⊗ₖ E := by
    rw [ht]
    ext i j
    simp [Matrix.kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul]
  rw [outcomeProbability,he,Finset.sum_mul,Matrix.trace_sum]
  rfl

theorem outcomeProbability_sum_right {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (M : AncChoi α) (N : δ → AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (W : CMatrix Wire Wire) :
    outcomeProbability M (∑ a, N a) E σ W = ∑ a, outcomeProbability M (N a) E σ W := by
  have ht : ancTest M (∑ a, N a) = ∑ a, ancTest M (N a) := by
    ext i j
    simp [ancTest,Matrix.sum_apply,Finset.mul_sum,Finset.sum_mul]
  have he : (ancTest M (∑ a, N a)) ⊗ₖ E = ∑ a, (ancTest M (N a)) ⊗ₖ E := by
    rw [ht]
    ext i j
    simp [Matrix.kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul]
  rw [outcomeProbability,he,Finset.sum_mul,Matrix.trace_sum]
  rfl

theorem outcomeProbability_sum_final {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (M : AncChoi α) (N : AncChoi β) (E : δ → CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (W : CMatrix Wire Wire) :
    outcomeProbability M N (∑ a, E a) σ W = ∑ a, outcomeProbability M N (E a) σ W := by
  have he : ancTest M N ⊗ₖ (∑ a, E a) = ∑ a, ancTest M N ⊗ₖ E a := by
    ext i j
    simp [Matrix.kroneckerMap_apply,Matrix.sum_apply,Finset.mul_sum]
  rw [outcomeProbability,he,Finset.sum_mul,Matrix.trace_sum]
  rfl

/-- Complete A/B/F outcome normalization with fully shared finite ancillas. -/
theorem joint_outcomes_normalized {α β γ A B C : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    [Fintype A] [Fintype B] [Fintype C]
    (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit)
    (σ : Density ((α × β) × γ))
    (M : A → AncChoi α) (N : B → AncChoi β)
    (E : C → CMatrix (γ × Final) (γ × Final))
    (hM : AncTP (∑ a, M a)) (hN : AncTP (∑ b, N b)) (hE : ∑ c, E c = 1) :
    (∑ a, ∑ b, ∑ c, outcomeProbability (M a) (N b) (E c) σ.matrix (switch ψ ρ.matrix)) = 1 := by
  simp_rw [← outcomeProbability_sum_final,← outcomeProbability_sum_right]
  rw [← outcomeProbability_sum_left,hE]
  exact outcomeProbability_switch_identity_normalized ψ hψ ρ σ _ _ hM hN

theorem outcomeProbability_smul_final {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    (r : ℂ) (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (W : CMatrix Wire Wire) :
    outcomeProbability M N (r • E) σ W = r * outcomeProbability M N E σ W := by
  have he : ancTest M N ⊗ₖ (r • E) = r • (ancTest M N ⊗ₖ E) := by
    ext i j
    simp [Matrix.kroneckerMap_apply,mul_comm,mul_left_comm,mul_assoc]
  simp [outcomeProbability,he,Matrix.smul_mul,Matrix.trace_smul]

theorem joint_outcome_probability_law {α β γ A B C : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    [Fintype A] [Fintype B] [Fintype C]
    (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit)
    (σ : Density ((α × β) × γ)) (M : A → AncChoi α) (N : B → AncChoi β)
    (E : C → CMatrix (γ × Final) (γ × Final))
    (hpM : ∀ a, (M a).PosSemidef) (hpN : ∀ b, (N b).PosSemidef) (hpE : ∀ c, (E c).PosSemidef)
    (hM : AncTP (∑ a, M a)) (hN : AncTP (∑ b, N b)) (hE : ∑ c, E c = 1) :
    (∑ a, ∑ b, ∑ c, outcomeProbability (M a) (N b) (E c) σ.matrix (switch ψ ρ.matrix)) = 1 ∧
    ∀ a b c, 0 ≤ outcomeProbability (M a) (N b) (E c) σ.matrix (switch ψ ρ.matrix) ∧
      outcomeProbability (M a) (N b) (E c) σ.matrix (switch ψ ρ.matrix) ≤ 1 := by
  classical
  have hp (i : A × B × C) :
      0 ≤ outcomeProbability (M i.1) (N i.2.1) (E i.2.2) σ.matrix (switch ψ ρ.matrix) :=
    outcomeProbability_nonnegative _ _ _ _ _ (hpM _) (hpN _) (hpE _) σ.positive (switch_positive ψ ρ)
  have hs := joint_outcomes_normalized ψ hψ ρ σ M N E hM hN hE
  refine ⟨hs,?_⟩
  intro a b c
  refine ⟨hp (a,b,c),?_⟩
  have hle := Finset.single_le_sum (s:=Finset.univ) (fun i _ => hp i) (Finset.mem_univ (a,b,c))
  simpa only [Fintype.sum_prod_type,hs] using hle

/-- The process tensor really is reindexed by a bijection, not a repeated or
restricted submatrix. This fixes every ancillary and ordinary wire coordinate. -/
def ancillaryWireEquiv (α β γ : Type*) :
    OutcomeCarrier α β γ ≃ (((α × β) × γ) × Wire) where
  toFun p := ((p.1.1,p.2.1),attach p.1.2 p.2.2)
  invFun q := ((q.1.1,labIndex q.2),(q.1.2,finalIndex q.2))
  left_inv := by rintro ⟨⟨⟨a,b⟩,ai,ao,bi,bo⟩,c,t,f⟩; rfl
  right_inv := by rintro ⟨⟨⟨a,b⟩,c⟩,ai,ao,bi,bo,t,f⟩; rfl

def ancillaryMeasurementEquiv (α β γ : Type*) :
    OutcomeCarrier α β γ ≃
      (((α × Qubit) × Qubit) × (((β × Qubit) × Qubit) × (γ × Final))) where
  toFun p := (((p.1.1.1,p.1.2.1),p.1.2.2.1),
    (((p.1.1.2,p.1.2.2.2.1),p.1.2.2.2.2),p.2))
  invFun q := (((q.1.1.1,q.2.1.1.1),(q.1.1.2,q.1.2,q.2.1.1.2,q.2.1.2)),q.2.2)
  left_inv := by rintro ⟨⟨⟨a,b⟩,ai,ao,bi,bo⟩,c,t,f⟩; rfl
  right_inv := by rintro ⟨⟨⟨a,ai⟩,ao⟩,⟨⟨b,bi⟩,bo⟩,c,t,f⟩; rfl

theorem extendedProcess_reindex {α β γ : Type*}
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (W : CMatrix Wire Wire) :
    extendedProcess σ W = (σ ⊗ₖ W).submatrix (ancillaryWireEquiv α β γ) (ancillaryWireEquiv α β γ) := rfl

theorem ancillaryMeasurement_reindex {α β γ : Type*}
    (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final)) :
    ancTest M N ⊗ₖ E = (M ⊗ₖ (N ⊗ₖ E)).submatrix
      (ancillaryMeasurementEquiv α β γ) (ancillaryMeasurementEquiv α β γ) := by
  ext i j
  simp [ancTest,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,ancillaryMeasurementEquiv,mul_assoc]

end SixBirdsQGGR.Process
