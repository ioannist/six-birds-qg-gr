import SixBirdsQGGR.Process.AssignedBornReturn

/-! Calibration for the finite declared witness alphabet. The physical event
return needs only its two actual outcome actions. Full-CP F45 locality supplies
a sufficient realizer-calibration criterion, but no all-CP trusted extension is
required by the witness implication. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.AssignedPorts
open LocalOperation
open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Locality

variable {E PI PO : Type} [Fintype E] [Fintype PI] [Fintype PO]
  [DecidableEq E] [DecidableEq PI] [DecidableEq PO]
  (pin : PI ≃ Qubit×E) (pout : PO ≃ Qubit×E)
  (device : History Qubit Qubit → History PI PO)

def DeclaredTrusted : Prop := ∀ (r : LocalFrame.Setting) (a : Qubit),
  (device (frameReports r a)).output=(physicalLift pin pout (frameReports r a)).output

def DeclaredCalibratedRealizers : Prop := ∀ (r : LocalFrame.Setting) (a : Qubit),
  (device (realize (frameReports r a).signature)).output=
    (physicalLift pin pout (realize (frameReports r a).signature)).output

theorem full_trust_declared (ht : LabLocalTrusted pin pout device) :
    DeclaredTrusted pin pout device := fun r a => ht (frameReports r a)

theorem device_realizer_output (hl : LocalToDomain
    (History.signature (I:=Qubit) (O:=Qubit)) (fun h => (device h).output))
    (h : History Qubit Qubit) : (device h).output=(device (realize h.signature)).output := by
  obtain ⟨bar,hbar⟩ := hl
  have hh := congrFun hbar h
  have hr := congrFun hbar (realize h.signature)
  dsimp only [Function.comp_apply] at hh hr
  rw [realize_signature] at hr
  exact hh.symm.trans hr

theorem declared_trusted_iff_calibrated (hl : LocalToDomain
    (History.signature (I:=Qubit) (O:=Qubit)) (fun h => (device h).output)) :
    DeclaredTrusted pin pout device ↔ DeclaredCalibratedRealizers pin pout device := by
  have hphys (h : History Qubit Qubit) :
      (physicalLift pin pout (realize h.signature)).output=(physicalLift pin pout h).output := by
    funext X
    exact (signature_eq_iff_output _ _).mp
      (physical_signature_congr pin pout _ _ (realize_signature _)) X
  constructor
  · intro ht r a
    rw [← device_realizer_output device hl,ht r a,hphys]
  · intro hc r a
    rw [device_realizer_output device hl (frameReports r a),hc r a,hphys]

theorem declared_canonical_trusted : DeclaredTrusted pin pout (physicalLift pin pout) :=
  fun _ _ => rfl

variable {A₀ A₁ B₀ B₁ F D : Type}
  [Fintype A₀] [Fintype A₁] [Fintype B₀] [Fintype B₁] [Fintype F] [Fintype D]
  [DecidableEq A₀] [DecidableEq A₁] [DecidableEq B₀] [DecidableEq B₁] [DecidableEq F]
  [DecidableEq D] (P : Context A₀ A₁ B₀ B₁ F E D)

theorem event_device_born_return (da : History Qubit Qubit → History A₀ A₁)
    (db : History Qubit Qubit → History B₀ B₁) (a b : History Qubit Qubit)
    (ha : (da a).output=(physicalLift P.aIn P.aOut a).output)
    (hb : (db b).output=(physicalLift P.bIn P.bOut b).output) (G : CMatrix F F) :
    Matrix.trace (G*physicalOutput P (da a) (db b))=
      bornFinal a.signature.val b.signature.val (G.submatrix P.finalPort.symm P.finalPort.symm)
        (ControllerNetwork.matrix (compiled P)) := by
  unfold physicalOutput
  rw [ha,hb]
  exact physical_born_return P a b G

end SixBirdsQGGR.Process.AssignedPorts
