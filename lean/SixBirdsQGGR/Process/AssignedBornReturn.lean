import SixBirdsQGGR.Process.AssignedNativeReturn

/-! Actual physical readouts return to the declared qubit process experiment.
The device premise is trusted action on assigned physical subsystems, with
the separate exact F45-plus-calibration characterization proved earlier. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.AssignedPorts
open LocalOperation Comb

def unitChoi (M : Choi) : AncChoi Unit := fun p q => M (p.1.2,p.2) (q.1.2,q.2)
def unitEffect (E : CMatrix Final Final) : CMatrix (Unit×Final) (Unit×Final) :=
  E.submatrix Prod.snd Prod.snd

theorem unit_choi_return (h : History Qubit Qubit) :
    sourceChoi (fun i => unitOperator (h.operator i))=unitChoi h.signature.val := by
  ext ⟨⟨u,i⟩,x⟩ ⟨⟨v,j⟩,y⟩
  simp only [sourceChoi_entry,unitOperator,unitChoi,History.signature]

theorem unit_pairing (E : CMatrix Final Final) (X : CMatrix (Unit×Final) (Unit×Final)) :
    Matrix.trace (E*X.submatrix (fun f => ((),f)) (fun f => ((),f)))=
      Matrix.trace (unitEffect E*X) := by
  simp [unitEffect,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.submatrix_apply,
    Fintype.sum_prod_type]

def unitCarrier : OutcomeCarrier Unit Unit Unit ≃ Lab×Final :=
  ⟨fun p => (p.1.2,p.2.2),fun p => ((((),()),p.1),((),p.2)),
   by rintro ⟨⟨⟨⟨⟩,⟨⟩⟩,i⟩,⟨⟨⟩,f⟩⟩; rfl,fun _ => rfl⟩

theorem unit_probability (M N : Choi) (E : CMatrix Final Final) (W : CMatrix Wire Wire) :
    outcomeProbability (unitChoi M) (unitChoi N) (unitEffect E)
      (1:CMatrix ((Unit×Unit)×Unit) ((Unit×Unit)×Unit)) W=bornFinal M N E W := by
  have hp : extendedProcess (1:CMatrix ((Unit×Unit)×Unit) ((Unit×Unit)×Unit)) W=
      (W.submatrix splitWire.symm splitWire.symm).submatrix unitCarrier unitCarrier := by
    ext ⟨⟨⟨⟨⟩,⟨⟩⟩,i⟩,⟨⟨⟩,f⟩⟩ ⟨⟨⟨⟨⟩,⟨⟩⟩,j⟩,⟨⟨⟩,g⟩⟩
    simp [extendedProcess,Matrix.kroneckerMap_apply,Matrix.one_apply,unitCarrier,
      Matrix.submatrix_apply,splitWire,attach]
  have ht : (ancTest (unitChoi M) (unitChoi N) ⊗ₖ unitEffect E)=
      (labTest M N ⊗ₖ E).submatrix unitCarrier unitCarrier := by
    ext i j
    simp [ancTest,unitChoi,unitEffect,labTest,Matrix.kroneckerMap_apply,Matrix.submatrix_apply,unitCarrier]
  rw [outcomeProbability,hp,ht]
  exact trace_relabel_pair unitCarrier _ _

variable {R E D U V : Type} [Fintype R] [Fintype E] [Fintype D] [Fintype U] [Fintype V]
  [DecidableEq E] [DecidableEq D] (C : Circuit R E D U V)

theorem density_born_return (a b : History Qubit Qubit) (F : CMatrix Final Final) :
    Matrix.trace (F*densityOutput C a b)=bornFinal a.signature.val b.signature.val F (Comb.process C) := by
  rw [density_native_return,unit_pairing,Comb.native_born_return,
    unit_choi_return,unit_choi_return,unit_probability]

variable {A₀ A₁ B₀ B₁ F : Type}
  [Fintype A₀] [Fintype A₁] [Fintype B₀] [Fintype B₁] [Fintype F]
  [DecidableEq A₀] [DecidableEq A₁] [DecidableEq B₀] [DecidableEq B₁] [DecidableEq F]
  (P : Context A₀ A₁ B₀ B₁ F E D)

theorem pairing_change_basis (E X : CMatrix F F) (e : F ≃ Final) :
    Matrix.trace ((E.submatrix e.symm e.symm)*(X.submatrix e.symm e.symm))=Matrix.trace (E*X) := by
  rw [Matrix.submatrix_mul_equiv]
  exact e.symm.sum_comp (fun i => (E*X) i i)

theorem canonical_born_return (a b : History Qubit Qubit) (F : CMatrix Final Final) :
    Matrix.trace (F*canonicalOutput P a b)=
      bornFinal a.signature.val b.signature.val F (ControllerNetwork.matrix (compiled P)) := by
  rw [canonical_density_return,density_born_return,ControllerNetwork.circuit_return]

theorem physical_born_return (a b : History Qubit Qubit) (F : CMatrix F F) :
    Matrix.trace (F*physicalOutput P (physicalLift P.aIn P.aOut a) (physicalLift P.bIn P.bOut b))=
      bornFinal a.signature.val b.signature.val (F.submatrix P.finalPort.symm P.finalPort.symm)
        (ControllerNetwork.matrix (compiled P)) := by
  rw [← pairing_change_basis _ _ P.finalPort,physical_output_return,canonical_born_return]

theorem actual_device_born_return (da : History Qubit Qubit → History A₀ A₁)
    (db : History Qubit Qubit → History B₀ B₁)
    (ha : LabLocalTrusted P.aIn P.aOut da) (hb : LabLocalTrusted P.bIn P.bOut db)
    (a b : History Qubit Qubit) (F : CMatrix F F) :
    Matrix.trace (F*physicalOutput P (da a) (db b))=
      bornFinal a.signature.val b.signature.val (F.submatrix P.finalPort.symm P.finalPort.symm)
        (ControllerNetwork.matrix (compiled P)) := by
  rw [← pairing_change_basis _ _ P.finalPort,actual_device_return P da db ha hb,canonical_born_return]

end SixBirdsQGGR.Process.AssignedPorts
