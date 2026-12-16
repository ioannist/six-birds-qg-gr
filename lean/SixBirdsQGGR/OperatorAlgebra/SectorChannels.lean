import SixBirdsQGGR.OperatorAlgebra.SectorKraus
import SixBirdsQGGR.OperatorAlgebra.MatrixUnitChannels

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.SectorExpectations

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (H : α → Type*) [∀ a, Fintype (H a)] [∀ a, DecidableEq (H a)]

def centerOperators := operators H (fun a =>
  MatrixUnitChannels.operator (ι := H a) (MatrixUnitChannels.coefficient (Fintype.card (H a))))

theorem centerOperators_complete [∀ a, Nonempty (H a)] :
    ∑ r, (centerOperators H r)ᴴ*centerOperators H r=1 :=
  kraus_complete H _ (fun a => MatrixUnitChannels.complete _
    (MatrixUnitChannels.coefficient_norm (Fintype.card (H a))))

theorem centerOperators_formula (M : CMatrix (Space H) (Space H)) :
    krausMap (centerOperators H) M=center H M := by
  rw [centerOperators,kraus_formula]
  simp only [MatrixUnitChannels.formula _ (MatrixUnitChannels.coefficient_norm _)]
  simp only [center,centerLift,weights,smul_smul,smul_eq_mul,div_eq_mul_inv,mul_comm]

def centerChannel [∀ a, Nonempty (H a)] : KrausChannel (Space H) :=
  KrausChannel.ofFamily (centerOperators H) (centerOperators_complete H)

theorem centerChannel_formula [∀ a, Nonempty (H a)] (M : CMatrix (Space H) (Space H)) :
    krausMap (centerChannel H).operator M=center H M := by
  rw [centerChannel,KrausChannel.ofFamily_krausMap,centerOperators_formula]

def pinchingOperators := operators H (fun a (_ : Unit) => (1 : CMatrix (H a) (H a)))

theorem pinchingOperators_complete : ∑ r, (pinchingOperators H r)ᴴ*pinchingOperators H r=1 :=
  kraus_complete H _ (fun _ => by simp)

theorem pinchingOperators_formula (M : CMatrix (Space H) (Space H)) :
    krausMap (pinchingOperators H) M=pinching Sigma.fst M := by
  rw [pinchingOperators,kraus_formula]
  simpa only [krausMap,Fintype.sum_unique,Matrix.conjTranspose_one,Matrix.one_mul,
    Matrix.mul_one] using lift_observe H M

def pinchingChannel : KrausChannel (Space H) :=
  KrausChannel.ofFamily (pinchingOperators H) (pinchingOperators_complete H)

theorem pinchingChannel_formula (M : CMatrix (Space H) (Space H)) :
    krausMap (pinchingChannel H).operator M=pinching Sigma.fst M := by
  rw [pinchingChannel,KrausChannel.ofFamily_krausMap,pinchingOperators_formula]

theorem center_trace [∀ a, Nonempty (H a)] (M : CMatrix (Space H) (Space H)) :
    Matrix.trace (center H M)=Matrix.trace M := by
  rw [← centerChannel_formula H M]
  exact trace_krausMap _ (centerChannel H).complete M

theorem center_completely_positive [∀ a, Nonempty (H a)] {κ : Type*}
    [Fintype κ] [DecidableEq κ] (M : CMatrix (Space H × κ) (Space H × κ))
    (hM : M.PosSemidef) : (matrixAmplification (center H) M).PosSemidef := by
  have he : center H=krausMap (centerChannel H).operator := funext (fun M => (centerChannel_formula H M).symm)
  rw [he]
  exact (centerChannel H).completely_positive M hM

end SixBirdsQGGR.SectorExpectations
