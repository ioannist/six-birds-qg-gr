import SixBirdsQGGR.Process.Subsystems
import SixBirdsQGGR.Process.UnitaryContext
import Mathlib.Data.Matrix.PEquiv

noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.TimeDelocalized
open LocalOperation AssignedPorts
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def equivMatrix (e : I ≃ J) : CMatrix J I := e.symm.toPEquiv.toMatrix

theorem equiv_matrix_adjoint (e : I ≃ J) :
    (equivMatrix e).conjTranspose=equivMatrix e.symm := by
  ext i j
  simp [equivMatrix,Matrix.conjTranspose_apply,PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply,← e.apply_eq_iff_eq,eq_comm]

def equivFrame (e : I ≃ J) : UnitaryPorts.Frame I J where
  matrix := equivMatrix e
  left_inverse := by
    rw [equiv_matrix_adjoint]
    change e.toPEquiv.toMatrix * e.symm.toPEquiv.toMatrix=1
    rw [PEquiv.toMatrix_toPEquiv_mul]
    ext i j
    simp [PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,Matrix.one_apply]
  right_inverse := by
    rw [equiv_matrix_adjoint]
    change e.symm.toPEquiv.toMatrix * e.toPEquiv.toMatrix=1
    rw [PEquiv.toMatrix_toPEquiv_mul]
    ext i j
    simp [PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,Matrix.one_apply]

theorem equiv_frame_action (e : I ≃ J) (X : CMatrix I I) :
    (equivFrame e).action X=X.submatrix e.symm e.symm := by
  change equivMatrix e * X * (equivMatrix e).conjTranspose=_
  rw [equiv_matrix_adjoint]
  unfold equivMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
  rfl

variable {D : Type} [Fintype D] [DecidableEq D]

theorem lift_actual_frame_return (h : History D D) (X : CMatrix (Physical D) (Physical D)) :
    (equivFrame outputPort).action ((lift h).output X) =
      (withMemory (E:=Complement D) h).output ((equivFrame inputPort).action X) := by
  rw [equiv_frame_action,lift_output,equiv_frame_action]
  exact basis_inverse _ outputPort.symm

/-- The assigned-port and unitary-frame lifts are the same full CP action. -/
theorem lift_unitary_frame_output (h : History D D) (X : CMatrix (Physical D) (Physical D)) :
    (lift h).output X = (UnitaryPorts.physicalLift (equivFrame inputPort)
      (equivFrame outputPort) h).output X := by
  apply UnitaryPorts.action_injective (equivFrame outputPort)
  rw [lift_actual_frame_return,UnitaryPorts.lift_return]

/-- Eq16 in actual matrix multiplication, not just a basis permutation name. -/
theorem fragment_matrix_cswap (K : CMatrix D D) :
    fragment K = (equivMatrix (cSwap (D:=D))).conjTranspose * middle K * equivMatrix cSwap := by
  rw [equiv_matrix_adjoint]
  unfold equivMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
  simpa only [Equiv.symm_symm,Matrix.submatrix_submatrix,Function.comp_def,id_eq]
    using fragment_controlled_swap K

/-- The controlled swap is its own inverse and hence Hermitian. -/
theorem controlled_swap_hermitian :
    (equivMatrix (cSwap (D:=D))).conjTranspose=equivMatrix (cSwap (D:=D)) := by
  rw [equiv_matrix_adjoint]
  rfl

end SixBirdsQGGR.Process.TimeDelocalized
