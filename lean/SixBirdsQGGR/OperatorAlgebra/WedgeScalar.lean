import SixBirdsQGGR.OperatorAlgebra.WedgeChannels

noncomputable section
open scoped BigOperators Kronecker Matrix ComplexOrder
namespace SixBirdsQGGR.Expectations

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (A B : α → Type*) [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]

theorem left_eq_pinching_of_unique [∀ a, Unique (B a)]
    (M : CMatrix (Space A B) (Space A B)) : left A B M=pinching Sigma.fst M := by
  rw [← leftOperators_formula,leftOperators,SectorExpectations.kraus_formula,
    ← SectorExpectations.lift_observe]
  congr 1
  funext a
  rw [MatrixUnitChannels.discardRight_formula _ (MatrixUnitChannels.coefficient_norm _)]
  ext ⟨x,y⟩ ⟨x',y'⟩
  have hy : y=(default : B a) := Subsingleton.elim _ _
  have hy' : y'=(default : B a) := Subsingleton.elim _ _
  subst y
  subst y'
  simp [partialTraceRight,Fintype.card_unique,Fintype.sum_unique]

theorem right_eq_pinching_of_unique [∀ a, Unique (A a)]
    (M : CMatrix (Space A B) (Space A B)) : right A B M=pinching Sigma.fst M := by
  rw [← rightOperators_formula,rightOperators,SectorExpectations.kraus_formula,
    ← SectorExpectations.lift_observe]
  congr 1
  funext a
  rw [MatrixUnitChannels.discardLeft_formula _ (MatrixUnitChannels.coefficient_norm _)]
  ext ⟨x,y⟩ ⟨x',y'⟩
  have hx : x=(default : A a) := Subsingleton.elim _ _
  have hx' : x'=(default : A a) := Subsingleton.elim _ _
  subst x
  subst x'
  simp [Fintype.card_unique,Fintype.sum_unique]

end SixBirdsQGGR.Expectations
