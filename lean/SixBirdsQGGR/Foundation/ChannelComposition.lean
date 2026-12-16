import SixBirdsQGGR.Foundation.KrausAmplification

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.KrausChannel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def compositeOperators (C D : KrausChannel ι) (r : Fin C.count × Fin D.count) :=
  C.operator r.1*D.operator r.2

theorem compositeOperators_complete (C D : KrausChannel ι) :
    ∑ r, (compositeOperators C D r)ᴴ*compositeOperators C D r=1 := by
  simp only [compositeOperators,Fintype.sum_prod_type,Matrix.conjTranspose_mul]
  rw [Finset.sum_comm]
  have hs (b : Fin D.count) :
      (∑ a, (D.operator b)ᴴ*(C.operator a)ᴴ*(C.operator a*D.operator b))=
        (D.operator b)ᴴ*(∑ a, (C.operator a)ᴴ*C.operator a)*D.operator b := by
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
  simp only [hs,C.complete,Matrix.mul_one]
  exact D.complete

/-- First D, then C, with the actual product Kraus family. -/
def comp (C D : KrausChannel ι) : KrausChannel ι :=
  ofFamily (compositeOperators C D) (compositeOperators_complete C D)

theorem comp_formula (C D : KrausChannel ι) (M : CMatrix ι ι) :
    krausMap (comp C D).operator M=krausMap C.operator (krausMap D.operator M) := by
  rw [comp,ofFamily_krausMap]
  simp only [krausMap,compositeOperators,Fintype.sum_prod_type,Matrix.conjTranspose_mul,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]

end SixBirdsQGGR.KrausChannel
