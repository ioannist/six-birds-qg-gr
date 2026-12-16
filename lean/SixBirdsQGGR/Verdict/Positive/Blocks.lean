import SixBirdsQGGR.Verdict.Positive.Native

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.Positive
open ConcreteSemantics Mediation Process

abbrev Addr := Fin 48
abbrev Tape := Fin 24
abbrev Joint (α : Type) := α × Addr

def layout : Addr ≃ Bit × Tape := Fintype.equivOfCardEq (by simp [Addr, Bit, Qubit, Tape])
def packTape : Stage × Pair ≃ Tape := Fintype.equivOfCardEq (by simp [Tape, Stage, Pair, Classification.Path])
def pack : Slot × Pair ≃ Addr :=
  ((Equiv.prodAssoc Bit Stage Pair).trans (Equiv.prodCongr (Equiv.refl _) packTape)).trans layout.symm

def idx (s : Slot) (i : Pair) : Addr := pack (s,i)

@[simp] theorem layout_idx (s : Slot) (i : Pair) :
    layout (idx s i) = (s.1, packTape (s.2,i)) := by
  simp [idx, pack]

theorem idx_injective {s t : Slot} {i j : Pair} :
    idx s i = idx t j ↔ s = t ∧ i = j := by
  simp [idx]

theorem idx_ex (k : Addr) : ∃ s i, k = idx s i := by
  obtain ⟨⟨s,i⟩,rfl⟩ := pack.surjective k
  exact ⟨s,i,rfl⟩

theorem sum_addr {β : Type} [AddCommMonoid β] (f : Addr → β) :
    ∑ i, f i = ∑ s, ∑ k, f (idx s k) := by
  rw [← Equiv.sum_comp pack f, Fintype.sum_prod_type]; rfl

variable {α : Type}

def joinIdx (s : Slot) (k : α × Pair) : Joint α := (k.1,idx s k.2)
def part (M : Mat (Joint α)) (s t : Slot) : Mat (α × Pair) :=
  M.submatrix (joinIdx s) (joinIdx t)

theorem part_ext {M N : Mat (Joint α)} (h : ∀ s t, part M s t = part N s t) : M = N := by
  ext ⟨a,i⟩ ⟨b,j⟩
  obtain ⟨s,k,rfl⟩ := idx_ex i
  obtain ⟨t,l,rfl⟩ := idx_ex j
  exact congrFun (congrFun (h s t) (a,k)) (b,l)

theorem part_mul [Fintype α] (M N : Mat (Joint α)) (s t : Slot) :
    part (M*N) s t = ∑ r, part M s r * part N r t := by
  ext i j
  simp only [part, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.mul_apply,
    joinIdx]
  rw [Fintype.sum_prod_type]
  simp only [sum_addr]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by rw [Fintype.sum_prod_type]

theorem part_adj (M : Mat (Joint α)) (s t : Slot) : part Mᴴ s t = (part M t s)ᴴ := rfl
theorem part_one [DecidableEq α] (s t : Slot) :
    part (1 : Mat (Joint α)) s t = if t = s then 1 else 0 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : t = s
  · subst t
    simp [part, joinIdx, Matrix.one_apply, idx_injective]
  · simp [part, joinIdx, idx_injective, h, Ne.symm h]

def blockOp (σ : Equiv.Perm Slot) (U : Slot → Mat (α × Pair)) : Mat (Joint α) :=
  Matrix.of fun i j =>
    let k := pack.symm i.2
    let l := pack.symm j.2
    if σ l.1 = k.1 then U l.1 (i.1,k.2) (j.1,l.2) else 0

@[simp] theorem part_blockOp (σ : Equiv.Perm Slot) (U : Slot → Mat (α × Pair)) (s t : Slot) :
    part (blockOp σ U) s t = if σ t = s then U t else 0 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : σ t = s <;> simp [part, blockOp, joinIdx, idx, h]

theorem blockOp_id [DecidableEq α] :
    blockOp (Equiv.refl _) (fun _ => (1 : Mat (α × Pair))) = 1 := by
  apply part_ext; intro s t; rw [part_blockOp,part_one]; rfl

theorem blockOp_mul [Fintype α] (σ τ : Equiv.Perm Slot)
    (U V : Slot → Mat (α × Pair)) :
    blockOp σ U * blockOp τ V = blockOp (τ.trans σ) (fun s => U (τ s) * V s) := by
  apply part_ext; intro s t
  rw [part_mul, Finset.sum_eq_single (τ t)]
  · simp only [part_blockOp, if_true, Equiv.trans_apply]
    split <;> simp
  · intro r _ h
    rw [part_blockOp τ, if_neg (Ne.symm h), Matrix.mul_zero]
  · simp

theorem blockOp_adj (σ : Equiv.Perm Slot) (U : Slot → Mat (α × Pair)) :
    (blockOp σ U)ᴴ = blockOp σ.symm (fun s => (U (σ.symm s))ᴴ) := by
  apply part_ext; intro s t
  rw [part_adj, part_blockOp, part_blockOp]
  by_cases he : σ s = t
  · subst t; simp
  · simp [he, Equiv.symm_apply_eq, Ne.symm he]

theorem part_act [Fintype α] (σ : Equiv.Perm Slot) (U : Slot → Mat (α × Pair))
    (M : Mat (Joint α)) (s t : Slot) :
    part (act (blockOp σ U) M) (σ s) (σ t) = U s * part M s t * (U t)ᴴ := by
  rw [act,part_mul,Finset.sum_eq_single t]
  · rw [part_adj, part_blockOp, if_pos rfl, part_mul, Finset.sum_eq_single s]
    · rw [part_blockOp, if_pos rfl]
    · intro r _ h
      rw [part_blockOp, if_neg (fun e => h (σ.injective e)), Matrix.zero_mul]
    · simp
  · intro r _ h
    rw [part_adj, part_blockOp, if_neg (fun e => h (σ.injective e)), Matrix.conjTranspose_zero,
      Matrix.mul_zero]
  · simp

def sub (X : Mat Addr) (s t : Slot) : Mat Pair := X.submatrix (idx s) (idx t)

theorem part_tensor (R : Mat α) (X : Mat Addr) (s t : Slot) :
    part (R ⊗ₖ X) s t = R ⊗ₖ sub X s t := rfl

