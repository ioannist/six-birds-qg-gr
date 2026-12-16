import SixBirdsQGGR.Process.AssignedPorts

/-! F45 locality is separate from trusted quantum calibration. On an actual
physical subsystem assignment, equality with the trusted tensor action is
equivalent to full-CP locality plus calibration on constructed realizers.
No process, cone, probability or desired reduction is a field. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.AssignedPorts
open LocalOperation
open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Locality
variable {I O E PI PO : Type} [Fintype I] [Fintype O] [Fintype E] [Fintype PI] [Fintype PO]
  [DecidableEq I] [DecidableEq O] [DecidableEq E] [DecidableEq PI] [DecidableEq PO]
  (pin : PI ≃ I×E) (pout : PO ≃ O×E)
  (device : History I O → History PI PO)

def LabLocalTrusted : Prop := ∀ h,(device h).output=(physicalLift pin pout h).output

def CalibratedRealizers : Prop := ∀ M : Signature (I:=I) (O:=O),
  (device (realize M)).output=(physicalLift pin pout (realize M)).output

theorem trusted_f45_locality (ht : LabLocalTrusted pin pout device) :
    LocalToDomain (History.signature (I:=I) (O:=O)) (fun h => (device h).output) := by
  refine ⟨fun M => (physicalLift pin pout (realize M)).output,?_⟩
  funext h X
  calc
    _ = (physicalLift pin pout h).output X :=
      (signature_eq_iff_output _ _).mp (physical_signature_congr pin pout _ _ (realize_signature _)) X
    _ = (device h).output X := congrFun (ht h).symm X

theorem trusted_no_obstruction (ht : LabLocalTrusted pin pout device) :
    LocalityObstructionEmpty (History.signature (I:=I) (O:=O)) (fun h => (device h).output) :=
  (locality_iff_no_obstruction _ _ signature_surjective).mp (trusted_f45_locality pin pout device ht)

theorem trusted_iff_local_and_calibrated : LabLocalTrusted pin pout device ↔
    LocalToDomain (History.signature (I:=I) (O:=O)) (fun h => (device h).output) ∧
      CalibratedRealizers pin pout device := by
  constructor
  · intro ht
    exact ⟨trusted_f45_locality pin pout device ht,fun M => ht (realize M)⟩
  · rintro ⟨⟨bar,hbar⟩,hc⟩ h
    have hh := congrFun hbar h
    have hr := congrFun hbar (realize h.signature)
    dsimp only [Function.comp_apply] at hh hr
    rw [realize_signature] at hr
    calc
      (device h).output = (device (realize h.signature)).output := hh.symm.trans hr
      _ = (physicalLift pin pout (realize h.signature)).output := hc h.signature
      _ = (physicalLift pin pout h).output := by
        funext X
        exact (signature_eq_iff_output _ _).mp
          (physical_signature_congr pin pout _ _ (realize_signature _)) X

theorem trusted_iff_no_obstruction_and_calibrated : LabLocalTrusted pin pout device ↔
    LocalityObstructionEmpty (History.signature (I:=I) (O:=O)) (fun h => (device h).output) ∧
      CalibratedRealizers pin pout device := by
  rw [trusted_iff_local_and_calibrated,locality_iff_no_obstruction _ _ signature_surjective]

theorem canonical_trusted : LabLocalTrusted pin pout (physicalLift pin pout) := fun _ => rfl

theorem trusted_physical_complete (ht : LabLocalTrusted pin pout device)
    (h : History I O) (hh : h.complete) : (device h).complete := by
  have hs : (device h).signature=(physicalLift pin pout h).signature :=
    (signature_eq_iff_output _ _).mpr (fun X => congrFun (ht h) X)
  apply (complete_iff_tp _).mpr
  rw [hs]
  exact (complete_iff_tp _).mp (physical_complete pin pout h hh)

end SixBirdsQGGR.Process.AssignedPorts
