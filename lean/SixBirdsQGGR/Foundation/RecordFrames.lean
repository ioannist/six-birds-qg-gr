import SixBirdsQGGR.Foundation.RecordMemory

/-! Explicit basis frames for moving an intact classical register into lab
memory. Both inverse equations are proved from the actual permutation. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.RecordMemory
open Process Process.LocalOperation Process.UnitaryPorts
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def basisMatrix (e : I ≃ J) : CMatrix J I := fun j i => if j=e i then 1 else 0

theorem basis_left (e : I ≃ J) : (basisMatrix e).conjTranspose*basisMatrix e=1 := by
  ext i j
  simp [basisMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
    ite_mul,mul_ite,eq_comm]

theorem basis_right (e : I ≃ J) : basisMatrix e*(basisMatrix e).conjTranspose=1 := by
  ext i j
  simp [basisMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
    ← e.symm_apply_eq,ite_mul,mul_ite,eq_comm]

def basisFrame (e : I ≃ J) : Frame I J := ⟨basisMatrix e,basis_left e,basis_right e⟩

theorem basis_action (e : I ≃ J) (X : CMatrix I I) :
    (basisFrame e).action X=X.submatrix e.symm e.symm := by
  ext i j
  simp [Frame.action,basisFrame,basisMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.submatrix_apply,← e.symm_apply_eq,ite_mul,mul_ite,eq_comm]

variable (E R : Type) [Fintype E] [Fintype R] [DecidableEq E] [DecidableEq R]

def recordFrame : Frame ((Qubit×E)×R) (Qubit×(E×R)) :=
  basisFrame (Equiv.prodAssoc Qubit E R)

theorem record_action_lift (h : History Qubit Qubit)
    (X : CMatrix ((Qubit×E)×R) ((Qubit×E)×R)) :
    (recordFrame E R).action ((lift (R:=R) (AssignedPorts.withMemory (E:=E) h)).output X)=
      (AssignedPorts.withMemory (E:=E×R) h).output ((recordFrame E R).action X) := by
  ext ⟨q,e,r⟩ ⟨s,f,t⟩
  simp only [recordFrame,basis_action,Matrix.submatrix_apply,Equiv.prodAssoc_symm_apply,
    lift,AssignedPorts.memory_output_entry]
  rfl

theorem recorded_slot_return (h : History Qubit Qubit) :
    (lift (R:=R) (AssignedPorts.withMemory (E:=E) h)).output=
      (physicalLift (recordFrame E R) (recordFrame E R) h).output := by
  funext X
  apply action_injective (recordFrame E R)
  rw [record_action_lift,lift_return]

theorem recorded_slot_trusted : DeclaredTrusted (recordFrame E R) (recordFrame E R)
    (fun h => lift (R:=R) (AssignedPorts.withMemory (E:=E) h)) :=
  fun _ _ => recorded_slot_return E R _

end SixBirdsQGGR.RecordMemory
