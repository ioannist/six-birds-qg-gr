import SixBirdsQGGR.Foundation.States

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Density

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def basis (i : ι) : Density ι := pure (Pi.single i 1) (by simp [Pi.single_apply])

theorem basis_matrix (i : ι) : (basis i).matrix=Matrix.single i i 1 := by
  ext x y
  by_cases hx : x=i <;> by_cases hy : y=i <;>
    simp [basis,pure,Matrix.vecMulVec,Matrix.single_apply,Pi.single_apply,hx,hy,eq_comm] <;> aesop

end SixBirdsQGGR.Density
