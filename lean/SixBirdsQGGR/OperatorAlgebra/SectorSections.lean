import SixBirdsQGGR.OperatorAlgebra.WedgeCenter

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.SectorExpectations

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (H : α → Type*) [∀ a, Fintype (H a)] [∀ a, DecidableEq (H a)]

abbrev Space := Σ a, H a
abbrev Blocks := ∀ a, CMatrix (H a) (H a)

def observe (M : CMatrix (Space H) (Space H)) : Blocks H :=
  fun a => M.submatrix (fun i : H a => ⟨a,i⟩) (fun i : H a => ⟨a,i⟩)

def lift (N : Blocks H) : CMatrix (Space H) (Space H) := Matrix.blockDiagonal' N

theorem block_section (N : Blocks H) : observe H (lift H N)=N := by
  funext a
  ext i j
  exact Matrix.blockDiagonal'_apply_eq N a i j

theorem lift_observe (M : CMatrix (Space H) (Space H)) :
    lift H (observe H M)=pinching Sigma.fst M := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a=b
  · subst b
    simp [lift,observe,pinching,Sbtq.recordPinch]
  · rw [lift, Matrix.blockDiagonal'_apply_ne _ _ _ h]
    simp [pinching,Sbtq.recordPinch,h]

def weights (M : CMatrix (Space H) (Space H)) : α → ℂ := fun a => Matrix.trace (observe H M a)

def centerLift (p : α → ℂ) : CMatrix (Space H) (Space H) :=
  lift H (fun a => (p a/(Fintype.card (H a) : ℂ)) • (1 : CMatrix (H a) (H a)))

def center (M : CMatrix (Space H) (Space H)) := centerLift H (weights H M)

theorem centerLift_diagonal (p : α → ℂ) :
    centerLift H p=Matrix.diagonal (fun i : Space H => p i.1/(Fintype.card (H i.1) : ℂ)) := by
  have hb (a : α) : (p a/(Fintype.card (H a) : ℂ)) • (1 : CMatrix (H a) (H a))=
      Matrix.diagonal (fun _ : H a => p a/(Fintype.card (H a) : ℂ)) := by
    ext i j
    by_cases h : i=j <;> simp [h]
  simp only [centerLift,lift,hb,Matrix.blockDiagonal'_diagonal]

theorem center_section [∀ a, Nonempty (H a)] (p : α → ℂ) :
    weights H (centerLift H p)=p := by
  funext a
  simp only [weights,centerLift,block_section,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul]
  exact div_mul_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero (α := H a))

theorem center_idempotent [∀ a, Nonempty (H a)] (M : CMatrix (Space H) (Space H)) :
    center H (center H M)=center H M := by
  simp only [center,center_section]

theorem weights_pinching (M : CMatrix (Space H) (Space H)) :
    weights H (pinching Sigma.fst M)=weights H M := by
  funext a
  simp [weights,observe,Matrix.trace,Matrix.submatrix_apply,pinching,Sbtq.recordPinch]

theorem center_pinching (M : CMatrix (Space H) (Space H)) :
    center H (pinching Sigma.fst M)=center H M := by
  simp only [center,weights_pinching]

theorem pinching_center (M : CMatrix (Space H) (Space H)) :
    pinching Sigma.fst (center H M)=center H M := by
  rw [← lift_observe]
  simp only [center,centerLift,block_section]

theorem centerLift_mem_center (p : α → ℂ) :
    centerLift H p ∈ NormalForm.ambientCenter
      (BlockCenter.blockAlgebra (Sigma.fst : Space H → α)) := by
  let f : Set.range (Sigma.fst : Space H → α) → ℂ :=
    fun a => p a.val/(Fintype.card (H a.val) : ℂ)
  have he : centerLift H p=BlockCenter.scalarMatrix Sigma.fst f := centerLift_diagonal H p
  rw [he]
  exact ⟨⟨_,BlockCenter.scalarMatrix_mem _ f⟩,BlockCenter.scalarMatrix_central _ f,rfl⟩

theorem center_fixed_of_central [∀ a, Nonempty (H a)]
    (M : CMatrix (Space H) (Space H))
    (hM : M ∈ NormalForm.ambientCenter (BlockCenter.blockAlgebra (Sigma.fst : Space H → α))) :
    center H M=M := by
  obtain ⟨Z,hZ,hval⟩ := hM
  change Z ∈ BlockCenter.Center Sigma.fst at hZ
  have hc := (BlockCenter.mem_center_iff Sigma.fst Z).mp hZ
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [center,centerLift_diagonal]
  by_cases hij : (⟨a,i⟩ : Space H)=⟨b,j⟩
  · cases hij
    rw [Matrix.diagonal_apply_eq]
    have ht : weights H M a=(Fintype.card (H a) : ℂ)*M ⟨a,i⟩ ⟨a,i⟩ := by
      change (∑ k : H a, M ⟨a,k⟩ ⟨a,k⟩)=_
      have hd (k : H a) : M ⟨a,k⟩ ⟨a,k⟩=M ⟨a,i⟩ ⟨a,i⟩ := by
        rw [← hval]
        exact hc.2 _ _ rfl
      simp only [hd,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [ht]
    field_simp
  · rw [Matrix.diagonal_apply_ne _ hij]
    rw [← hval]
    exact (hc.1 _ _ hij).symm

theorem center_fixed_iff [∀ a, Nonempty (H a)] (M : CMatrix (Space H) (Space H)) :
    center H M=M ↔ M ∈ NormalForm.ambientCenter
      (BlockCenter.blockAlgebra (Sigma.fst : Space H → α)) := by
  constructor
  · intro h
    rw [← h]
    exact centerLift_mem_center H (weights H M)
  · exact center_fixed_of_central H M

end SixBirdsQGGR.SectorExpectations
