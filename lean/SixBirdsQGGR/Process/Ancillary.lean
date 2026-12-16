import SixBirdsQGGR.Process.ScaledBorn

/-! Arbitrary finite coupled ancillary inputs and a genuinely shared ancillary
state. Each local Choi matrix acts on its ancilla and its qubit input together.
No product-state or block-diagonality assumption is imposed on that shared state. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process

abbrev AncChoi (α : Type*) := CMatrix ((α × Qubit) × Qubit) ((α × Qubit) × Qubit)

def AncTP {α : Type*} (M : AncChoi α) : Prop := by
  classical
  exact ∀ a b : α × Qubit, ∑ x : Qubit, M (a,x) (b,x) = if a = b then 1 else 0

def choiBlock {α : Type*} (M : AncChoi α) (a b : α) : Choi :=
  fun i j => M ((a,i.1),i.2) ((b,j.1),j.2)

def ancTest {α β : Type*} (M : AncChoi α) (N : AncChoi β) :
    CMatrix ((α × β) × Lab) ((α × β) × Lab) := fun i j =>
  M ((i.1.1,i.2.1),i.2.2.1) ((j.1.1,j.2.1),j.2.2.1) *
    N ((i.1.2,i.2.2.2.1),i.2.2.2.2) ((j.1.2,j.2.2.2.1),j.2.2.2.2)

def ancBornLab {α β : Type*} [Fintype α] [Fintype β]
    (M : AncChoi α) (N : AncChoi β) (σ : CMatrix (α × β) (α × β)) (L : CMatrix Lab Lab) : ℂ :=
  Matrix.trace (ancTest M N * (σ ⊗ₖ L))

/-- The arbitrary-matrix tensor-state pairing is the sum of its actual blocks. -/
theorem trace_tensor_blocks {α ι : Type*} [Fintype α] [Fintype ι]
    (T : CMatrix (α × ι) (α × ι)) (σ : CMatrix α α) (L : CMatrix ι ι) :
    Matrix.trace (T * (σ ⊗ₖ L)) =
      ∑ a, ∑ b, σ b a * Matrix.trace ((T.submatrix (fun i => (a,i)) (fun i => (b,i))) * L) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply,Matrix.submatrix_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem ancBornLab_blocks {α β : Type*} [Fintype α] [Fintype β]
    (M : AncChoi α) (N : AncChoi β) (σ : CMatrix (α × β) (α × β)) (L : CMatrix Lab Lab) :
    ancBornLab M N σ L = ∑ u, ∑ v, σ v u * bornLab (choiBlock M u.1 v.1) (choiBlock N u.2 v.2) L := by
  rw [ancBornLab,trace_tensor_blocks]
  rfl

theorem choiBlock_scaled {α : Type*} [DecidableEq α] (M : AncChoi α) (hM : AncTP M) (a b : α) :
    ScaledTP (if a = b then 1 else 0) (choiBlock M a b) := by
  classical
  intro i j
  change (∑ x : Qubit, M ((a,i),x) ((b,j),x)) = _
  rw [hM (a,i) (b,j)]
  by_cases ha : a = b <;> by_cases hi : i = j <;>
    simp [ha,hi,Prod.ext_iff]

/-- Actual coupled-input normalization for any shared density, including entangled
and rank-deficient states. The local Choi TP hypotheses are input-channel laws. -/
theorem ancBornLab_switch_normalized {α β : Type*} [Fintype α] [Fintype β]
    (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) (σ : Density (α × β))
    (M : AncChoi α) (N : AncChoi β) (hM : AncTP M) (hN : AncTP N) :
    ancBornLab M N σ.matrix (discardFinal (switch ψ ρ.matrix)) = 1 := by
  classical
  rw [ancBornLab_blocks]
  have he (u v : α × β) :
      bornLab (choiBlock M u.1 v.1) (choiBlock N u.2 v.2) (discardFinal (switch ψ ρ.matrix)) =
      if u = v then 1 else 0 := by
    rw [bornLab_switch_scaled ψ hψ ρ _ _ _ _ (choiBlock_scaled M hM _ _) (choiBlock_scaled N hN _ _)]
    rcases u with ⟨a,b⟩
    rcases v with ⟨c,d⟩
    by_cases hac : a = c <;> by_cases hbd : b = d <;> simp [hac,hbd,Prod.ext_iff]
  simp_rw [he]
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact σ.trace_one

theorem ancTest_positive {α β : Type*} [Fintype α] [Fintype β]
    (M : AncChoi α) (N : AncChoi β) (hM : M.PosSemidef) (hN : N.PosSemidef) :
    (ancTest M N).PosSemidef := by
  let f : ((α × β) × Lab) → (((α × Qubit) × Qubit) × ((β × Qubit) × Qubit)) :=
    fun i => (((i.1.1,i.2.1),i.2.2.1),((i.1.2,i.2.2.2.1),i.2.2.2.2))
  change ((M ⊗ₖ N).submatrix f f).PosSemidef
  exact (hM.kronecker hN).submatrix f

end SixBirdsQGGR.Process
