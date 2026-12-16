import SixBirdsQGGR.OperatorAlgebra.Expectations

noncomputable section
open scoped BigOperators Kronecker Matrix ComplexOrder
namespace SixBirdsQGGR.Expectations

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (A B : α → Type*) [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]

theorem trace_leftMarginal (M : CMatrix (Space A B) (Space A B)) (a : α) :
    Matrix.trace (WedgeReadouts.leftMarginal A B M a)=
      SectorExpectations.weights (fun a => A a × B a) M a := by
  simp only [Matrix.trace,Matrix.diag_apply,WedgeReadouts.leftMarginal,SectorExpectations.weights,
    SectorExpectations.observe,Matrix.submatrix_apply,Fintype.sum_prod_type]

theorem trace_rightMarginal (M : CMatrix (Space A B) (Space A B)) (a : α) :
    Matrix.trace (WedgeReadouts.rightMarginal A B M a)=
      SectorExpectations.weights (fun a => A a × B a) M a := by
  simp only [Matrix.trace,Matrix.diag_apply,WedgeReadouts.rightMarginal,SectorExpectations.weights,
    SectorExpectations.observe,Matrix.submatrix_apply,Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem left_observe_rightHom (O : ∀ a, CMatrix (B a) (B a)) :
    WedgeReadouts.leftMarginal A B (NormalForm.rightHom A B O)=
      fun a => Matrix.trace (O a) • (1 : CMatrix (A a) (A a)) := by
  funext a
  ext x x'
  by_cases h : x=x' <;>
    simp [WedgeReadouts.leftMarginal,NormalForm.rightHom_entry,Matrix.trace,h]

theorem right_observe_leftHom (O : ∀ a, CMatrix (A a) (A a)) :
    WedgeReadouts.rightMarginal A B (NormalForm.leftHom A B O)=
      fun a => Matrix.trace (O a) • (1 : CMatrix (B a) (B a)) := by
  funext a
  ext y y'
  by_cases h : y=y' <;>
    simp [WedgeReadouts.rightMarginal,NormalForm.leftHom_entry,Matrix.trace,h]

theorem left_right (M : CMatrix (Space A B) (Space A B)) :
    left A B (right A B M)=SectorExpectations.center (fun a => A a × B a) M := by
  rw [left,right,rightLift,left_observe_rightHom,leftLift]
  rw [NormalForm.leftHom_apply,SectorExpectations.center,SectorExpectations.centerLift,SectorExpectations.lift]
  congr 1
  funext a
  simp only [Matrix.trace_smul,trace_rightMarginal,smul_smul,smul_eq_mul,
    Matrix.smul_kronecker,Matrix.one_kronecker_one,Fintype.card_prod,Nat.cast_mul,
    div_eq_mul_inv,mul_inv_rev]
  congr 1
  ring

theorem right_left (M : CMatrix (Space A B) (Space A B)) :
    right A B (left A B M)=SectorExpectations.center (fun a => A a × B a) M := by
  rw [right,left,leftLift,right_observe_leftHom,rightLift]
  rw [NormalForm.rightHom_apply,SectorExpectations.center,SectorExpectations.centerLift,SectorExpectations.lift]
  congr 1
  funext a
  simp only [Matrix.trace_smul,trace_leftMarginal,smul_smul,smul_eq_mul,
    Matrix.kronecker_smul,Matrix.one_kronecker_one,Fintype.card_prod,Nat.cast_mul,
    div_eq_mul_inv,mul_inv_rev]
  congr 1
  ring

theorem left_right_commute (M : CMatrix (Space A B) (Space A B)) :
    left A B (right A B M)=right A B (left A B M) := by rw [left_right,right_left]

theorem left_pinching (M : CMatrix (Space A B) (Space A B)) :
    left A B (pinching Sigma.fst M)=left A B M := by
  simp only [left,WedgeReadouts.left_pinching]

theorem right_pinching (M : CMatrix (Space A B) (Space A B)) :
    right A B (pinching Sigma.fst M)=right A B M := by
  simp only [right,WedgeReadouts.right_pinching]

variable [∀ a, Nonempty (A a)] [∀ a, Nonempty (B a)]

theorem center_fixed_iff_both (M : CMatrix (Space A B) (Space A B)) :
    SectorExpectations.center (fun a => A a × B a) M=M ↔
      left A B M=M ∧ right A B M=M := by
  rw [SectorExpectations.center_fixed_iff,left_fixed_iff,right_fixed_iff,
    ← NormalForm.left_center_eq_block_center A B,NormalForm.left_center_eq_intersection]
  rfl

theorem left_right_density (ρ : Density (Space A B)) :
    (leftChannel A B).apply ((rightChannel A B).apply ρ)=
      (SectorExpectations.centerChannel (fun a => A a × B a)).apply ρ := by
  apply density_eq_of_matrix_eq
  change krausMap (leftChannel A B).operator (krausMap (rightChannel A B).operator ρ.matrix)=
    krausMap (SectorExpectations.centerChannel (fun a => A a × B a)).operator ρ.matrix
  rw [leftChannel_formula,rightChannel_formula,SectorExpectations.centerChannel_formula,left_right]

theorem right_left_density (ρ : Density (Space A B)) :
    (rightChannel A B).apply ((leftChannel A B).apply ρ)=
      (SectorExpectations.centerChannel (fun a => A a × B a)).apply ρ := by
  apply density_eq_of_matrix_eq
  change krausMap (rightChannel A B).operator (krausMap (leftChannel A B).operator ρ.matrix)=
    krausMap (SectorExpectations.centerChannel (fun a => A a × B a)).operator ρ.matrix
  rw [rightChannel_formula,leftChannel_formula,SectorExpectations.centerChannel_formula,right_left]

end SixBirdsQGGR.Expectations

namespace SixBirdsQGGR.Hierarchy

/-- Global factorization of actual state readouts. For the idempotent state maps
below, the total density carrier itself supplies a canonical extension. -/
def Factors {X Y Z : Type*} (Q : X → Y) (R : X → Z) : Prop :=
  ∃ f : Y → Z, ∀ x, R x=f (Q x)

theorem factors_idempotent_iff {X Y : Type*} (Q : X → X) (R : X → Y)
    (hQ : ∀ x, Q (Q x)=Q x) : Factors Q R ↔ ∀ x, R (Q x)=R x := by
  constructor
  · rintro ⟨f,hf⟩ x
    rw [hf (Q x),hQ,← hf x]
  · intro hR
    exact ⟨R,fun x => (hR x).symm⟩

end SixBirdsQGGR.Hierarchy
