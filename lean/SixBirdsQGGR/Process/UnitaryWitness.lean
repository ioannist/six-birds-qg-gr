import SixBirdsQGGR.Process.UnitaryContext

/-! The actual finite calibrated experiment in general unitary subsystem
frames. Locality and calibration are kept distinct, and no trusted all-CP
extension is required by the negative-reference exclusion. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.UnitaryPorts
open LocalOperation
open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Locality

variable {M PI PO : Type} [Fintype M] [Fintype PI] [Fintype PO]
  [DecidableEq M] [DecidableEq PI] [DecidableEq PO]
  (pin : Frame PI (Qubit×M)) (pout : Frame PO (Qubit×M))
  (device : History Qubit Qubit → History PI PO)

def DeclaredTrusted : Prop := ∀ (r : LocalFrame.Setting) (a : Qubit),
  (device (frameReports r a)).output=(physicalLift pin pout (frameReports r a)).output

def DeclaredCalibratedRealizers : Prop := ∀ (r : LocalFrame.Setting) (a : Qubit),
  (device (realize (frameReports r a).signature)).output=
    (physicalLift pin pout (realize (frameReports r a).signature)).output

theorem declared_canonical_trusted : DeclaredTrusted pin pout (physicalLift pin pout) := fun _ _ => rfl

theorem canonical_f45_locality : LocalToDomain (History.signature (I:=Qubit) (O:=Qubit))
    (fun h => (physicalLift pin pout h).output) := by
  refine ⟨fun S => (physicalLift pin pout (realize S)).output,?_⟩
  funext h X
  exact (signature_eq_iff_output _ _).mp
    (lift_signature_congr pin pout _ _ (realize_signature _)) X

theorem declared_trusted_iff_calibrated (hl : LocalToDomain
    (History.signature (I:=Qubit) (O:=Qubit)) (fun h => (device h).output)) :
    DeclaredTrusted pin pout device ↔ DeclaredCalibratedRealizers pin pout device := by
  have hp (h : History Qubit Qubit) :
      (physicalLift pin pout (realize h.signature)).output=(physicalLift pin pout h).output := by
    funext X
    exact (signature_eq_iff_output _ _).mp
      (lift_signature_congr pin pout _ _ (realize_signature _)) X
  constructor
  · intro ht r a
    rw [← AssignedPorts.device_realizer_output device hl,ht r a,hp]
  · intro hc r a
    rw [AssignedPorts.device_realizer_output device hl (frameReports r a),hc r a,hp]

variable {A₀ A₁ B₀ B₁ F E D : Type}
  [Fintype A₀] [Fintype A₁] [Fintype B₀] [Fintype B₁] [Fintype F] [Fintype E] [Fintype D]
  [DecidableEq A₀] [DecidableEq A₁] [DecidableEq B₀] [DecidableEq B₁] [DecidableEq F]
  [DecidableEq E] [DecidableEq D]
  (C : Context A₀ A₁ B₀ B₁ F E D)
  (da : History Qubit Qubit → History A₀ A₁) (db : History Qubit Qubit → History B₀ B₁)

def probability (r : ProductFrame.Settings) (a b f : Qubit) : ℂ :=
  Matrix.trace (C.finalPort.symm.action (LocalFrame.finalEffect r.2.2 f)*
    physicalOutput C (da (frameReports r.1 a)) (db (frameReports r.2.1 b)))

def measured : ℂ := ∑ r : ProductFrame.Settings,
  ((8*(ProductFrame.coefficient WitnessModel.witness r).re:ℝ):ℂ)*probability C da db r 0 0 0

theorem probability_return (ha : DeclaredTrusted C.aIn C.aOut da)
    (hb : DeclaredTrusted C.bIn C.bOut db) (r : ProductFrame.Settings) (a b f : Qubit) :
    probability C da db r a b f=MeasurementReturn.probability r a b f (matrix C) := by
  rw [probability,event_device_born_return C da db (frameReports r.1 a)
    (frameReports r.2.1 b) (ha r.1 a) (hb r.2.1 b),inverse_action]
  simp only [frame_signature,MeasurementReturn.probability]

theorem probability_nonnegative (ha : DeclaredTrusted C.aIn C.aOut da)
    (hb : DeclaredTrusted C.bIn C.bOut db) (r : ProductFrame.Settings) (a b f : Qubit) :
    0 ≤ probability C da db r a b f := by
  rw [probability_return C da db ha hb]
  exact MeasurementReturn.probability_nonnegative _ _ _ _ _ (matrix_positive C)

theorem measured_return (ha : DeclaredTrusted C.aIn C.aOut da)
    (hb : DeclaredTrusted C.bIn C.bOut db) : measured C da db=
      MeasurementReturn.measured WitnessModel.witness (matrix C) := by
  simp only [measured,MeasurementReturn.measured,probability_return C da db ha hb]

theorem measured_nonnegative (ha : DeclaredTrusted C.aIn C.aOut da)
    (hb : DeclaredTrusted C.bIn C.bOut db) : 0 ≤ measured C da db := by
  rw [measured_return C da db ha hb]
  exact MeasurementReturn.measured_cone_bound _ (matrix_cone C)

theorem no_reference_witness (ha : DeclaredTrusted C.aIn C.aOut da)
    (hb : DeclaredTrusted C.bIn C.bOut db) : measured C da db≠-(1/16:ℂ) := by
  intro he
  have hp := measured_nonnegative C da db ha hb
  rw [he] at hp
  have hr := (Complex.nonneg_iff.mp hp).1
  norm_num [Complex.div_re] at hr

theorem f45_calibrated_no_reference (ha : LocalToDomain
      (History.signature (I:=Qubit) (O:=Qubit)) (fun h => (da h).output))
    (hb : LocalToDomain (History.signature (I:=Qubit) (O:=Qubit)) (fun h => (db h).output))
    (hca : DeclaredCalibratedRealizers C.aIn C.aOut da)
    (hcb : DeclaredCalibratedRealizers C.bIn C.bOut db) : measured C da db≠-(1/16:ℂ) :=
  no_reference_witness C da db
    ((declared_trusted_iff_calibrated _ _ _ ha).mpr hca)
    ((declared_trusted_iff_calibrated _ _ _ hb).mpr hcb)

end SixBirdsQGGR.Process.UnitaryPorts
