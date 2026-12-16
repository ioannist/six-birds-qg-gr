import SixBirdsQGGR.OperatorAlgebra.ExpectationSections
import SixBirdsQGGR.OperatorAlgebra.SectorChannels
import SixBirdsQGGR.OperatorAlgebra.MatrixUnitFormulas

noncomputable section
open scoped BigOperators Kronecker Matrix ComplexOrder
namespace SixBirdsQGGR.Expectations

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (A B : α → Type*) [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]

def leftOperators := SectorExpectations.operators (fun a => A a × B a) (fun a =>
  MatrixUnitChannels.discardRight (ι := A a) (κ := B a)
    (MatrixUnitChannels.coefficient (Fintype.card (B a))))

def rightOperators := SectorExpectations.operators (fun a => A a × B a) (fun a =>
  MatrixUnitChannels.discardLeft (ι := A a) (κ := B a)
    (MatrixUnitChannels.coefficient (Fintype.card (A a))))

theorem leftOperators_complete [∀ a, Nonempty (B a)] :
    ∑ r, (leftOperators A B r)ᴴ*leftOperators A B r=1 :=
  SectorExpectations.kraus_complete _ _ (fun a => MatrixUnitChannels.discardRight_complete _
    (MatrixUnitChannels.coefficient_norm (Fintype.card (B a))))

theorem rightOperators_complete [∀ a, Nonempty (A a)] :
    ∑ r, (rightOperators A B r)ᴴ*rightOperators A B r=1 :=
  SectorExpectations.kraus_complete _ _ (fun a => MatrixUnitChannels.discardLeft_complete _
    (MatrixUnitChannels.coefficient_norm (Fintype.card (A a))))

theorem leftOperators_formula (M : CMatrix (Space A B) (Space A B)) :
    krausMap (leftOperators A B) M=left A B M := by
  rw [leftOperators,SectorExpectations.kraus_formula]
  simp only [MatrixUnitChannels.discardRight_formula _ (MatrixUnitChannels.coefficient_norm _)]
  rfl

theorem rightOperators_formula (M : CMatrix (Space A B) (Space A B)) :
    krausMap (rightOperators A B) M=right A B M := by
  rw [rightOperators,SectorExpectations.kraus_formula]
  simp only [MatrixUnitChannels.discardLeft_formula _ (MatrixUnitChannels.coefficient_norm _)]
  rfl

def leftChannel [∀ a, Nonempty (B a)] : KrausChannel (Space A B) :=
  KrausChannel.ofFamily (leftOperators A B) (leftOperators_complete A B)

def rightChannel [∀ a, Nonempty (A a)] : KrausChannel (Space A B) :=
  KrausChannel.ofFamily (rightOperators A B) (rightOperators_complete A B)

theorem leftChannel_formula [∀ a, Nonempty (B a)] (M : CMatrix (Space A B) (Space A B)) :
    krausMap (leftChannel A B).operator M=left A B M := by
  rw [leftChannel,KrausChannel.ofFamily_krausMap,leftOperators_formula]

theorem rightChannel_formula [∀ a, Nonempty (A a)] (M : CMatrix (Space A B) (Space A B)) :
    krausMap (rightChannel A B).operator M=right A B M := by
  rw [rightChannel,KrausChannel.ofFamily_krausMap,rightOperators_formula]

theorem left_trace [∀ a, Nonempty (B a)] (M : CMatrix (Space A B) (Space A B)) :
    Matrix.trace (left A B M)=Matrix.trace M := by
  rw [← leftChannel_formula A B M]
  exact trace_krausMap _ (leftChannel A B).complete M

theorem right_trace [∀ a, Nonempty (A a)] (M : CMatrix (Space A B) (Space A B)) :
    Matrix.trace (right A B M)=Matrix.trace M := by
  rw [← rightChannel_formula A B M]
  exact trace_krausMap _ (rightChannel A B).complete M

theorem left_completely_positive [∀ a, Nonempty (B a)] {κ : Type*}
    [Fintype κ] [DecidableEq κ] (M : CMatrix (Space A B × κ) (Space A B × κ))
    (hM : M.PosSemidef) : (matrixAmplification (left A B) M).PosSemidef := by
  have he : left A B=krausMap (leftChannel A B).operator :=
    funext (fun M => (leftChannel_formula A B M).symm)
  rw [he]
  exact (leftChannel A B).completely_positive M hM

theorem right_completely_positive [∀ a, Nonempty (A a)] {κ : Type*}
    [Fintype κ] [DecidableEq κ] (M : CMatrix (Space A B × κ) (Space A B × κ))
    (hM : M.PosSemidef) : (matrixAmplification (right A B) M).PosSemidef := by
  have he : right A B=krausMap (rightChannel A B).operator :=
    funext (fun M => (rightChannel_formula A B M).symm)
  rw [he]
  exact (rightChannel A B).completely_positive M hM

end SixBirdsQGGR.Expectations
