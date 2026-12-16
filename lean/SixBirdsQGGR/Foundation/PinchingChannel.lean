import SixBirdsQGGR.Foundation.Pinching
import SixBirdsQGGR.Foundation.KrausAmplification

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.KrausChannel

variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq ι] [DecidableEq X]

theorem pinching_complete (labels : ι → X) :
    ∑ x, (Sbtq.recordProjector labels x)ᴴ*Sbtq.recordProjector labels x=1 := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [Sbtq.recordProjector,Matrix.conjTranspose_apply,Matrix.mul_apply,Matrix.sum_apply]
  · simp [Sbtq.recordProjector,Matrix.conjTranspose_apply,Matrix.mul_apply,Matrix.sum_apply,
      h,Ne.symm h,ite_mul,mul_ite,ite_and]

def ofPinching (labels : ι → X) : KrausChannel ι :=
  ofFamily (Sbtq.recordProjector labels) (pinching_complete labels)

theorem ofPinching_formula (labels : ι → X) (M : CMatrix ι ι) :
    krausMap (ofPinching labels).operator M=pinching labels M := by
  rw [ofPinching,ofFamily_krausMap]
  exact (Sbtq.recordPinch_eq_sum labels M).symm

end SixBirdsQGGR.KrausChannel
