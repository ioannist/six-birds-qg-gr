import SixBirdsQGGR.Process.SubsystemFrames

/-! Both acted-on local auxiliary ports and untouched external memories,
with full complex matrix returns. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.TimeDelocalized
open LocalOperation AssignedPorts
variable {D AI AO E : Type} [Fintype D] [DecidableEq D]
  [Fintype AI] [DecidableEq AI] [Fintype AO] [DecidableEq AO]
  [Fintype E] [DecidableEq E]

def coupledPort (A : Type) (port : Physical D ≃ D × Complement D) :
    A × Physical D ≃ (A × D) × Complement D where
  toFun p := ((p.1,(port p.2).1),(port p.2).2)
  invFun p := (p.1.1,port.symm (p.1.2,p.2))
  left_inv := by rintro ⟨a,p⟩; simp only [Prod.mk.eta,Equiv.symm_apply_apply]
  right_inv := by rintro ⟨⟨a,i⟩,e⟩; simp only [Equiv.apply_symm_apply]

def coupledLift (h : History (AI×D) (AO×D)) : History (AI×Physical D) (AO×Physical D) :=
  physicalLift (coupledPort AI inputPort) (coupledPort AO outputPort) h

theorem coupled_full_block (h : History (AI×D) (AO×D))
    (X : CMatrix (AI×Physical D) (AI×Physical D))
    (a b : AO×D) (e f : Complement D) :
    (coupledLift h).output X ((coupledPort AO outputPort).symm (a,e))
        ((coupledPort AO outputPort).symm (b,f)) =
      h.output (fun i j => X ((coupledPort AI inputPort).symm (i,e))
        ((coupledPort AI inputPort).symm (j,f))) a b := by
  have hh := change_basis_output (withMemory (E:=Complement D) h)
    (coupledPort AI inputPort).symm (coupledPort AO outputPort).symm
    (X.submatrix (coupledPort AI inputPort).symm (coupledPort AI inputPort).symm)
  simp only [Equiv.symm_symm,basis_inverse] at hh
  rw [coupledLift,physicalLift,hh]
  simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply]
  exact memory_output_entry h _ a b e f

theorem coupled_complete (h : History (AI×D) (AO×D)) (hh : h.complete) :
    (coupledLift h).complete := physical_complete _ _ h hh

theorem coupled_signature_congr (h k : History (AI×D) (AO×D)) (hk : h.signature=k.signature) :
    (coupledLift h).signature=(coupledLift k).signature := physical_signature_congr _ _ h k hk

/-- Cross-control, cross-other-wire and cross-external-memory coherences survive. -/
theorem external_memory_return (h : History D D)
    (X : CMatrix (Physical D×E) (Physical D×E)) (p q : Physical D) (e f : E) :
    (withMemory (E:=E) (lift h)).output X (p,e) (q,f) =
      h.output (fun i j => X (inputPort.symm (i,(outputPort p).2),e)
        (inputPort.symm (j,(outputPort q).2),f)) (outputPort p).1 (outputPort q).1 := by
  rw [memory_output_entry,lift_entry]
  rfl

end SixBirdsQGGR.Process.TimeDelocalized
