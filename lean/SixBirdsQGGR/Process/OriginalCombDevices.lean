import SixBirdsQGGR.Process.OriginalCombProtocols

/-! Actual device meanings for the primitive original comb interpretation.
Per-operation calibration suffices for its event return. Full F45 plus realizer
calibration supplies the all-CP meaning when that stronger interface is used.
The process is constructed from primitive source/channels before the device
or tested operation is selected. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.OriginalClosedComb
open LocalOperation
open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Locality
variable {P₀ P₁ P₂ P₃ F E D : Type}
  [Fintype P₀] [Fintype P₁] [Fintype P₂] [Fintype P₃] [Fintype F]
  [Fintype E] [Fintype D]
  [DecidableEq P₀] [DecidableEq P₁] [DecidableEq P₂] [DecidableEq P₃]
  [DecidableEq F] [DecidableEq E] [DecidableEq D]
  (C:Data P₀ P₁ P₂ P₃ F E D)
  (firstDevice:History Qubit Qubit → History P₀ P₁)
  (secondDevice:History Qubit Qubit → History P₂ P₃)

def deviceChronology (a b:History Qubit Qubit) : CMatrix F F :=
  C.closing.output ((secondDevice b).output (C.between.output ((firstDevice a).output C.initial.matrix)))

def deviceOutput (reverse:Bool) (a b:History Qubit Qubit) : CMatrix Final Final :=
  C.finalCoordinates.action (if reverse then deviceChronology C firstDevice secondDevice b a
    else deviceChronology C firstDevice secondDevice a b)

theorem event_device_return (a b:History Qubit Qubit)
    (ha:(firstDevice a).output=(UnitaryPorts.physicalLift C.firstIn C.firstOut a).output)
    (hb:(secondDevice b).output=(UnitaryPorts.physicalLift C.secondIn C.secondOut b).output) :
    deviceChronology C firstDevice secondDevice a b=chronology C a b C.initial.matrix := by
  unfold deviceChronology chronology
  rw [ha,hb]

theorem trusted_device_return
    (hf:WitnessMeasurement.UnitaryTrusted C.firstIn C.firstOut firstDevice)
    (hs:WitnessMeasurement.UnitaryTrusted C.secondIn C.secondOut secondDevice)
    (reverse:Bool) (a b:History Qubit Qubit) :
    deviceOutput C firstDevice secondDevice reverse a b=output C reverse a b := by
  cases reverse <;>
    simp only [deviceOutput,output,native,if_true,if_false,
      event_device_return C firstDevice secondDevice _ _ (hf _) (hs _)]

theorem calibrated_device_return
    (hf:LocalToDomain (History.signature (I:=Qubit) (O:=Qubit)) (fun h => (firstDevice h).output))
    (hs:LocalToDomain (History.signature (I:=Qubit) (O:=Qubit)) (fun h => (secondDevice h).output))
    (hcf:WitnessMeasurement.UnitaryCalibrated C.firstIn C.firstOut firstDevice)
    (hcs:WitnessMeasurement.UnitaryCalibrated C.secondIn C.secondOut secondDevice)
    (reverse:Bool) (a b:History Qubit Qubit) :
    deviceOutput C firstDevice secondDevice reverse a b=
      Operational.History.Output.processOutput a.signature.val b.signature.val (matrix C reverse) := by
  rw [trusted_device_return C firstDevice secondDevice
    ((WitnessMeasurement.unitary_LL_equivalence _ _ _).mpr ⟨hf,hcf⟩)
    ((WitnessMeasurement.unitary_LL_equivalence _ _ _).mpr ⟨hs,hcs⟩),full_output_return]

/-- The same constructed process returns every trusted device experiment.
No RS/reproduction premise is needed to construct this process. -/
theorem prepared_comb_landing
    (hf:WitnessMeasurement.UnitaryTrusted C.firstIn C.firstOut firstDevice)
    (hs:WitnessMeasurement.UnitaryTrusted C.secondIn C.secondOut secondDevice) (reverse:Bool) :
    ∃ W:CMatrix Wire Wire,W.PosSemidef ∧ Matrix.trace W=4 ∧ CausalCone W ∧
      ∀ a b:History Qubit Qubit,
        deviceOutput C firstDevice secondDevice reverse a b=
          Operational.History.Output.processOutput a.signature.val b.signature.val W := by
  refine ⟨matrix C reverse,matrix_positive C reverse,matrix_trace C reverse,matrix_cone C reverse,?_⟩
  intro a b
  rw [trusted_device_return C firstDevice secondDevice hf hs,full_output_return]

end SixBirdsQGGR.Process.OriginalClosedComb
