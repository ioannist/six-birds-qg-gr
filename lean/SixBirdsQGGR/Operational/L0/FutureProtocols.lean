import SixBirdsQGGR.Operational.L0.FutureSquare

/-! Actual complete/selected final protocols acting on the retained matrix.
No selected branch is promoted to a normalized process. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.Operational.History.ExportedFuture
open Process History.ExportedMemory InstrumentTrees
variable {D R : Type*} [Fintype D] [Fintype R]

theorem right_lift_complete [DecidableEq D] (J : R → CMatrix Final Final)
    (hJ : ∑ r, (J r).conjTranspose * J r = 1) :
    (∑ r, ((1 : CMatrix D D) ⊗ₖ J r).conjTranspose * ((1 : CMatrix D D) ⊗ₖ J r)) = 1 := by
  simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul]
  calc
    _ = (1 : CMatrix D D) ⊗ₖ (∑ r, (J r).conjTranspose * J r) := by
      ext p q
      simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.mul_sum]
    _ = 1 := by rw [hJ,Matrix.one_kronecker_one]

theorem right_action_positive (J : R → CMatrix Final Final)
    (X : CMatrix (D × Final) (D × Final)) (hX : X.PosSemidef) :
    (rightAction J X).PosSemidef := by
  classical
  rw [right_action_kraus]
  exact krausMap_positive _ _ hX

theorem right_action_trace (J : R → CMatrix Final Final)
    (hJ : ∑ r, (J r).conjTranspose * J r = 1)
    (X : CMatrix (D × Final) (D × Final)) :
    Matrix.trace (rightAction J X) = Matrix.trace X := by
  classical
  rw [right_action_kraus]
  exact trace_krausMap _ (right_lift_complete J hJ) X

theorem right_action_zero (J : R → CMatrix Final Final) :
    rightAction J (0 : CMatrix (D × Final) (D × Final)) = 0 := by
  ext p q
  simp [rightAction]

def wordAction (X : CMatrix (D × Final) (D × Final)) : List (KrausChannel Final) →
    CMatrix (D × Final) (D × Final)
  | [] => X
  | C :: u => wordAction (rightAction C.operator X) u

theorem word_trace (X : CMatrix (D × Final) (D × Final)) (u) :
    Matrix.trace (wordAction X u) = Matrix.trace X := by
  induction u generalizing X with
  | nil => rfl
  | cons C u ih => exact (ih _).trans (right_action_trace _ C.complete _)

theorem word_positive (X : CMatrix (D × Final) (D × Final)) (hX : X.PosSemidef) (u) :
    (wordAction X u).PosSemidef := by
  induction u generalizing X with
  | nil => exact hX
  | cons C u ih => exact ih _ (right_action_positive _ _ hX)

def treeLeaf (T : Protocol) (l : Leaves T) (X : CMatrix (D × Final) (D × Final)) :=
  rightAction (operator T l) X

def treeTotal (T : Protocol) (X : CMatrix (D × Final) (D × Final)) :=
  rightAction (family T) X

theorem tree_forget (T : Protocol) (X : CMatrix (D × Final) (D × Final)) :
    (∑ l, treeLeaf T l X) = treeTotal T X := by
  ext p q
  simp only [treeLeaf,treeTotal,rightAction,InstrumentTrees.family,Matrix.sum_apply,Fintype.sum_sigma]

theorem tree_total_trace (T : Protocol) (X : CMatrix (D × Final) (D × Final)) :
    Matrix.trace (treeTotal T X) = Matrix.trace X := right_action_trace _ (family_complete T) X

theorem tree_leaf_positive (T : Protocol) (l : Leaves T)
    (X : CMatrix (D × Final) (D × Final)) (hX : X.PosSemidef) :
    (treeLeaf T l X).PosSemidef := right_action_positive _ _ hX

variable {α β α' β' γ : Type*}
  [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] [Fintype γ]

theorem process_word_return (W : CMatrix Wire Wire)
    (M : CMatrix ((α × Qubit) × (α' × Qubit)) ((α × Qubit) × (α' × Qubit)))
    (N : CMatrix ((β × Qubit) × (β' × Qubit)) ((β × Qubit) × (β' × Qubit)))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (u) :
    processOutput (Continuation.run W u) M N σ = wordAction (processOutput W M N σ) u := by
  induction u generalizing W with
  | nil => rfl
  | cons C u ih =>
    change processOutput (Continuation.run (FinalOperations.apply C.operator W) u) M N σ = _
    rw [ih,process_output_update]
    rfl

theorem process_tree_leaf_return (W : CMatrix Wire Wire)
    (M : CMatrix ((α × Qubit) × (α' × Qubit)) ((α × Qubit) × (α' × Qubit)))
    (N : CMatrix ((β × Qubit) × (β' × Qubit)) ((β × Qubit) × (β' × Qubit)))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (T : Protocol) (l : Leaves T) :
    processOutput (branch T l W) M N σ = treeLeaf T l (processOutput W M N σ) :=
  process_output_update W M N σ (operator T l)

theorem process_tree_total_return (W : CMatrix Wire Wire)
    (M : CMatrix ((α × Qubit) × (α' × Qubit)) ((α × Qubit) × (α' × Qubit)))
    (N : CMatrix ((β × Qubit) × (β' × Qubit)) ((β × Qubit) × (β' × Qubit)))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (T : Protocol) :
    processOutput (total T W) M N σ = treeTotal T (processOutput W M N σ) :=
  process_output_update W M N σ (family T)

end SixBirdsQGGR.Operational.History.ExportedFuture
