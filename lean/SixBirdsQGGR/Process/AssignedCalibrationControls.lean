import SixBirdsQGGR.Process.AssignedContext

/-! A complete, gauge-invariant device with an extra output flip passes F45
but fails trusted calibration. Locality alone is not instrument trust. This
is an actual CP device preserving complete-channel normalization. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.AssignedPorts.CalibrationControls
open LocalOperation LocalOperation.Controls
open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Locality

def badDevice (h : History Qubit Qubit) : History (Qubit×Unit) (Qubit×Unit) :=
  withMemory (compose flipHistory h)

theorem bad_complete (h : History Qubit Qubit) (hc : h.complete) : (badDevice h).complete :=
  memory_complete _ (compose_complete _ _ flip_complete hc)

theorem bad_locality : LocalToDomain (History.signature (I:=Qubit) (O:=Qubit))
    (fun h => (badDevice h).output) := by
  refine ⟨fun M => (badDevice (realize M)).output,?_⟩
  funext h X
  exact (signature_eq_iff_output _ _).mp
    (memory_signature_congr _ _
      (compose_signature_congr flipHistory flipHistory _ _ rfl (realize_signature _))) X

theorem bad_no_obstruction : LocalityObstructionEmpty (History.signature (I:=Qubit) (O:=Qubit))
    (fun h => (badDevice h).output) :=
  (locality_iff_no_obstruction _ _ signature_surjective).mp bad_locality

def probe : CMatrix (Qubit×Unit) (Qubit×Unit) := zeroState ⊗ₖ (1:CMatrix Unit Unit)

theorem probe_block : block probe () ()=zeroState := by
  ext i j
  simp [block,probe,Matrix.kroneckerMap_apply]

theorem bad_zero : (badDevice identityHistory).output probe (0,()) (0,())=0 := by
  rw [badDevice,memory_output_entry,probe_block,compose_output]
  have hid : identityHistory.output zeroState=zeroState := by
    rw [identityHistory,ofFamily_output]
    simp [krausMap]
  rw [hid,flip_zero]

theorem canonical_zero :
    (physicalLift (Equiv.refl (Qubit×Unit)) (Equiv.refl (Qubit×Unit)) identityHistory).output probe (0,()) (0,())=1 := by
  have h := change_basis_output (withMemory (E:=Unit) identityHistory)
    (Equiv.refl (Qubit×Unit)) (Equiv.refl (Qubit×Unit)) probe
  simp only [Equiv.refl_symm,Equiv.coe_refl,Matrix.submatrix_id_id] at h
  change (changeBasis (withMemory identityHistory) (Equiv.refl _) (Equiv.refl _)).output probe (0,()) (0,())=1
  rw [h,memory_output_entry,probe_block,identity_zero]

theorem bad_not_trusted : ¬LabLocalTrusted (Equiv.refl (Qubit×Unit)) (Equiv.refl (Qubit×Unit)) badDevice := by
  intro h
  have hp := congrArg (fun f => f probe (0,()) (0,())) (h identityHistory)
  dsimp only at hp
  rw [bad_zero,canonical_zero] at hp
  norm_num at hp

theorem bad_not_calibrated : ¬CalibratedRealizers (Equiv.refl (Qubit×Unit)) (Equiv.refl (Qubit×Unit)) badDevice := by
  intro hc
  exact bad_not_trusted ((trusted_iff_local_and_calibrated _ _ _).mpr ⟨bad_locality,hc⟩)

end SixBirdsQGGR.Process.AssignedPorts.CalibrationControls
