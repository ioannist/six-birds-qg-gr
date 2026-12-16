import SixBirdsQGGR.Operational.L0.ExportedTotals

/-! Actual final-operation update square for exported laboratory memories.
Definitions use the already independent native scalar output. The represented
side contracts arbitrary complex W; no positivity or normalization is needed. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsQGGR.Operational.History.ExportedFuture
open Process History.ExportedMemory

variable {D R : Type*} [Fintype D] [Fintype R]

def rightAction (J : R → CMatrix Final Final) (X : CMatrix (D × Final) (D × Final)) :
    CMatrix (D × Final) (D × Final) := fun p q =>
  ∑ r, ∑ f : Final, ∑ g : Final,
    J r p.2 f * X (p.1,f) (q.1,g) * star (J r q.2 g)

theorem right_action_kraus [DecidableEq D] (J : R → CMatrix Final Final)
    (X : CMatrix (D × Final) (D × Final)) :
    rightAction J X = krausMap (fun r => (1 : CMatrix D D) ⊗ₖ J r) X := by
  ext p q
  simp [rightAction,krausMap,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,
    Fintype.sum_prod_type,Finset.sum_mul,ite_mul,mul_ite,apply_ite]
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem move_four_three {A B C E H F G : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype E]
    [Fintype H] [Fintype F] [Fintype G]
    (f : A → B → C → E → H → F → G → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ e, ∑ h, ∑ x, ∑ y, f a b c e h x y) =
      ∑ h, ∑ x, ∑ y, ∑ a, ∑ b, ∑ c, ∑ e, f a b c e h x y := by
  have h := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (p : A × B × C × E) (q : H × F × G) =>
      f p.1 p.2.1 p.2.2.1 p.2.2.2 q.1 q.2.1 q.2.2)
  simpa only [Fintype.sum_prod_type] using h

variable {α β α' β' γ : Type*}
  [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] [Fintype γ]

theorem process_output_update (W : CMatrix Wire Wire)
    (M : CMatrix ((α × Qubit) × (α' × Qubit)) ((α × Qubit) × (α' × Qubit)))
    (N : CMatrix ((β × Qubit) × (β' × Qubit)) ((β × Qubit) × (β' × Qubit)))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (J : R → CMatrix Final Final) :
    processOutput (FinalOperations.apply J W) M N σ = rightAction J (processOutput W M N σ) := by
  ext p q
  simp only [processOutput,FinalOperations.apply_entry,
    ← History.Output.evolve_return,History.Output.evolve,FinalOperations.block,
    rightAction,Finset.mul_sum,Finset.sum_mul]
  rw [move_four_three]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem process_output_update_kraus [DecidableEq α'] [DecidableEq β'] [DecidableEq γ]
    (W : CMatrix Wire Wire)
    (M : CMatrix ((α × Qubit) × (α' × Qubit)) ((α × Qubit) × (α' × Qubit)))
    (N : CMatrix ((β × Qubit) × (β' × Qubit)) ((β × Qubit) × (β' × Qubit)))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (J : R → CMatrix Final Final) :
    processOutput (FinalOperations.apply J W) M N σ =
      krausMap (fun r => (1 : CMatrix ((α' × β') × γ) ((α' × β') × γ)) ⊗ₖ J r)
        (processOutput W M N σ) := by
  rw [process_output_update,right_action_kraus]

end SixBirdsQGGR.Operational.History.ExportedFuture
