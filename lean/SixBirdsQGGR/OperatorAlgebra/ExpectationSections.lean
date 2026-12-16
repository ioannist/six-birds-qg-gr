import SixBirdsQGGR.OperatorAlgebra.WedgeCenter
import SixBirdsQGGR.Join.WedgeReadouts

noncomputable section
open scoped BigOperators Kronecker Matrix ComplexOrder
namespace SixBirdsQGGR.Expectations

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (A B : α → Type*) [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]

abbrev Space := NormalForm.Carrier A B

def leftLift (O : ∀ a, CMatrix (A a) (A a)) : CMatrix (Space A B) (Space A B) :=
  NormalForm.leftHom A B (fun a => (Fintype.card (B a) : ℂ)⁻¹ • O a)

def rightLift (O : ∀ a, CMatrix (B a) (B a)) : CMatrix (Space A B) (Space A B) :=
  NormalForm.rightHom A B (fun a => (Fintype.card (A a) : ℂ)⁻¹ • O a)

def left (M : CMatrix (Space A B) (Space A B)) := leftLift A B (WedgeReadouts.leftMarginal A B M)
def right (M : CMatrix (Space A B) (Space A B)) := rightLift A B (WedgeReadouts.rightMarginal A B M)

theorem left_observe_hom (O : ∀ a, CMatrix (A a) (A a)) :
    WedgeReadouts.leftMarginal A B (NormalForm.leftHom A B O)=
      fun a => (Fintype.card (B a) : ℂ) • O a := by
  funext a
  ext i j
  simp [WedgeReadouts.leftMarginal, NormalForm.leftHom_entry]

theorem right_observe_hom (O : ∀ a, CMatrix (B a) (B a)) :
    WedgeReadouts.rightMarginal A B (NormalForm.rightHom A B O)=
      fun a => (Fintype.card (A a) : ℂ) • O a := by
  funext a
  ext i j
  simp [WedgeReadouts.rightMarginal, NormalForm.rightHom_entry]

theorem left_section [∀ a, Nonempty (B a)] (O : ∀ a, CMatrix (A a) (A a)) :
    WedgeReadouts.leftMarginal A B (leftLift A B O)=O := by
  rw [leftLift, left_observe_hom]
  funext a
  rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := B a)), one_smul]

theorem right_section [∀ a, Nonempty (A a)] (O : ∀ a, CMatrix (B a) (B a)) :
    WedgeReadouts.rightMarginal A B (rightLift A B O)=O := by
  rw [rightLift, right_observe_hom]
  funext a
  rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := A a)), one_smul]

theorem left_idempotent [∀ a, Nonempty (B a)] (M : CMatrix (Space A B) (Space A B)) :
    left A B (left A B M)=left A B M := by
  simp only [left, left_section]

theorem right_idempotent [∀ a, Nonempty (A a)] (M : CMatrix (Space A B) (Space A B)) :
    right A B (right A B M)=right A B M := by
  simp only [right, right_section]

theorem left_fixed_hom [∀ a, Nonempty (B a)] (O : ∀ a, CMatrix (A a) (A a)) :
    left A B (NormalForm.leftHom A B O)=NormalForm.leftHom A B O := by
  rw [left, left_observe_hom, leftLift]
  congr 1
  funext a
  rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := B a)), one_smul]

theorem right_fixed_hom [∀ a, Nonempty (A a)] (O : ∀ a, CMatrix (B a) (B a)) :
    right A B (NormalForm.rightHom A B O)=NormalForm.rightHom A B O := by
  rw [right, right_observe_hom, rightLift]
  congr 1
  funext a
  rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := A a)), one_smul]

theorem left_fixed_iff [∀ a, Nonempty (B a)] (M : CMatrix (Space A B) (Space A B)) :
    left A B M=M ↔ M ∈ NormalForm.leftAlgebra A B := by
  constructor
  · intro h
    rw [← h]
    exact ⟨_,rfl⟩
  · rintro ⟨O,rfl⟩
    exact left_fixed_hom A B O

theorem right_fixed_iff [∀ a, Nonempty (A a)] (M : CMatrix (Space A B) (Space A B)) :
    right A B M=M ↔ M ∈ NormalForm.rightAlgebra A B := by
  constructor
  · intro h
    rw [← h]
    exact ⟨_,rfl⟩
  · rintro ⟨O,rfl⟩
    exact right_fixed_hom A B O

end SixBirdsQGGR.Expectations
