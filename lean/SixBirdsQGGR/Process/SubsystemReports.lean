import SixBirdsQGGR.Process.SubsystemAncillas

noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.TimeDelocalized
open LocalOperation AssignedPorts
variable {D A : Type} [Fintype D] [DecidableEq D] [DecidableEq A]

/-- Full quantum/public-outcome register, with every declared outcome present. -/
def register (h : Reported D D A) (X : CMatrix D D) : CMatrix (D×A) (D×A) :=
  fun p q => if p.2=q.2 then (h p.2).output X p.1 q.1 else 0

theorem full_report_register (h : Reported D D A)
    (X : CMatrix (Physical D) (Physical D)) (p q : Physical D) (a b : A) :
    register (liftReports h) X (p,a) (q,b) =
      if a=b then (h a).output (fun i j => X (inputPort.symm (i,(outputPort p).2))
        (inputPort.symm (j,(outputPort q).2))) (outputPort p).1 (outputPort q).1 else 0 := by
  simp only [register,liftReports,lift_entry]

/-- Rechunking does not dephase cross-control matrix elements. -/
theorem cross_control_coherence :
    (lift (ofFamily (fun _ : Unit => (1:CMatrix Qubit Qubit)))).output
      (fun p q => if p=(false,0,0) ∧ q=(true,0,0) then 1 else 0)
      (false,0,0) (true,0,0) = 1 := by
  rw [lift_entry,ofFamily_output]
  simp [krausMap,inputPort,outputPort]

/-- A pure time-local S→BI lift is not the actual CP device. -/
theorem bitflip_cp_not_time_local :
    (lift (ofFamily (fun _ : Unit => bitFlip))).output ≠
      (physicalLift inputLocal outputLocal (ofFamily (fun _ : Unit => bitFlip))).output := by
  intro he
  let X : CMatrix (Physical Qubit) (Physical Qubit) :=
    fun p q => if p=(true,0,0) ∧ q=(true,0,0) then 1 else 0
  have hh := congrFun (congrFun (congrFun he X) (true,1,0)) (true,1,0)
  rw [lift_entry,ofFamily_output] at hh
  have localReturn := change_basis_output
    (withMemory (E:=Complement Qubit) (ofFamily (fun _ : Unit => bitFlip)))
    inputLocal.symm outputLocal.symm (X.submatrix inputLocal.symm inputLocal.symm)
  simp only [Equiv.symm_symm,basis_inverse] at localReturn
  change _ = (changeBasis _ inputLocal.symm outputLocal.symm).output X _ _ at hh
  rw [localReturn] at hh
  change _ = (withMemory (E:=Complement Qubit) (ofFamily (fun _ : Unit => bitFlip))).output
    (X.submatrix inputLocal.symm inputLocal.symm) (0,(true,1)) (0,(true,1)) at hh
  rw [memory_output_entry,ofFamily_output] at hh
  norm_num [krausMap,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,
    inputPort,outputPort,inputLocal,X,block,bitFlip] at hh

/-- Concrete failure of trust on the original fixed-time subsystem assignment. -/
theorem lift_not_time_local_trusted :
    ¬ LabLocalTrusted (inputLocal (D:=Qubit)) outputLocal lift := by
  intro ht
  exact bitflip_cp_not_time_local (ht (ofFamily (fun _ : Unit => bitFlip)))

end SixBirdsQGGR.Process.TimeDelocalized
