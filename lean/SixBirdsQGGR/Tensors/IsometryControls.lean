import SixBirdsQGGR.Tensors.SupportTransport

noncomputable section
open scoped Matrix ComplexOrder
namespace SixBirdsQGGR.IsometricCut

def partialIsometryControl : CMatrix (Fin 2) (Fin 2) := Matrix.diagonal ![1,0]

theorem partialIsometryControl_projector :
    (partialIsometryControl*partialIsometryControlᴴ)*
      (partialIsometryControl*partialIsometryControlᴴ)=
        partialIsometryControl*partialIsometryControlᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [partialIsometryControl,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.conjTranspose_apply]

theorem partialIsometryControl_not_encoding : ¬IsEncoding partialIsometryControl := by
  intro h
  have hi := congrFun (congrFun h (1 : Fin 2)) (1 : Fin 2)
  norm_num [partialIsometryControl,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.conjTranspose_apply] at hi

end SixBirdsQGGR.IsometricCut
