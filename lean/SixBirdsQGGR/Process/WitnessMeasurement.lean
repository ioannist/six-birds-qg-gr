import SixBirdsQGGR.Process.MeasurementProbability
import SixBirdsQGGR.Process.OperationCalibration
import SixBirdsQGGR.Process.AssignedCalibration
import SixBirdsQGGR.Process.DeclaredCalibration
import SixBirdsQGGR.Process.UnitaryWitness
import SixBirdsQGGR.Operational.WitnessAssay

/-! Target-facing finite tripartite witness measurement. The reference is the
native canonical switch preparation; no definite-order Context is requested.
Full CP quotient descent and actual subsystem calibration are separate clauses.
The finite word syntax here consists of chronological CP history updates; this
is not recognition of every strategy or of the original global U* universe.
L0 recognition and the universal FO+LL cone reduction are separate obligations. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.WitnessMeasurement
open ProductFrame LocalOperation
open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Locality

/-- Real score, attached only to the public 000 event at each of 16^3 settings. -/
def weight (r : Settings) : ℝ := 8 * (coefficient WitnessModel.witness r).re
def selectedTest (r : Settings) : CMatrix Wire Wire :=
  test (LocalFrame.instrument r.1 0) (LocalFrame.instrument r.2.1 0)
    (LocalFrame.finalEffect r.2.2 0)
def outcomeWeight (r : Settings) (a b f : Qubit) : ℝ :=
  if (a,b,f) = (0,0,0) then weight r else 0

def residual : CMatrix Wire Wire := 0
def AnnihilatesValid (N : CMatrix Wire Wire) : Prop :=
  ∀ X : CMatrix Wire Wire, ProjectorValid X → Matrix.trace (N * X) = 0

theorem selected_test_scaled (r : Settings) :
    selectedTest r = (1/8 : ℂ) • primal r := by
  simp only [selectedTest,LocalFrame.instrument,LocalFrame.branch,LocalFrame.finalEffect,ite_true]
  rw [MeasurementReturn.test_scaled]
  norm_num [primal]

theorem weighted_test (r : Settings) :
    (weight r : ℂ) • selectedTest r = coefficient WitnessModel.witness r • primal r := by
  rw [selected_test_scaled,smul_smul]
  congr 1
  simp only [weight,Complex.ofReal_mul,Complex.ofReal_ofNat,
    coefficient_real _ MeasurementReturn.witness_hermitian]
  ring

/-- Exact matrix equality on all 64 complex wire coordinates. -/
theorem finite_tripartite_decomposition : WitnessModel.witness =
    ∑ r : Settings, (weight r : ℂ) • selectedTest r := by
  simp_rw [weighted_test]
  exact (expansion WitnessModel.witness).symm

theorem residual_annihilates : AnnihilatesValid residual := by
  intro X _
  simp [residual]

theorem decomposition_mod_annihilator :
    AnnihilatesValid residual ∧ WitnessModel.witness =
      residual + ∑ r : Settings, (weight r : ℂ) • selectedTest r := by
  exact ⟨residual_annihilates,by simpa [residual] using finite_tripartite_decomposition⟩

/-- Zero scores do not discard or renormalize the other seven public events. -/
def measured (X : CMatrix Wire Wire) : ℂ := ∑ r : Settings,
  ∑ a : Qubit, ∑ b : Qubit, ∑ f : Qubit,
    (outcomeWeight r a b f : ℂ) * MeasurementReturn.probability r a b f X

theorem measured_selected (X : CMatrix Wire Wire) :
    measured X = MeasurementReturn.measured WitnessModel.witness X := by
  simp [measured,outcomeWeight,MeasurementReturn.measured,weight,Fin.sum_univ_two]

theorem measured_trace (X : CMatrix Wire Wire) : measured X =
    Matrix.trace (WitnessModel.witness * X) := by
  rw [measured_selected,MeasurementReturn.measured_return _ MeasurementReturn.witness_hermitian]

theorem represented_values : measured WitnessModel.coherent = -(1/16 : ℂ) ∧
    measured WitnessModel.classical = 31/16 := by
  simp only [measured_selected]
  exact ⟨MeasurementReturn.measured_coherent,MeasurementReturn.measured_classical⟩

/-- The actual local operators have rational factors and retain hidden labels. -/
theorem local_kraus_formula (r : LocalFrame.Setting) (a : Qubit)
    (k : LocalFrame.Local × Qubit) (x i : Qubit) :
    LocalFrame.instrumentKraus r a k x i =
      (if a = 0 then LocalFrame.projector r else 1 - LocalFrame.projector r) k.1 (i,x) / 2 := rfl

theorem local_instrument_legal (r : LocalFrame.Setting) :
    (∀ a, sourceChoi (LocalFrame.instrumentKraus r a) = LocalFrame.instrument r a) ∧
    (∑ a : Qubit, ∑ k : LocalFrame.Local × Qubit,
      (LocalFrame.instrumentKraus r a k).conjTranspose * LocalFrame.instrumentKraus r a k) = 1 ∧
    ChoiTP (∑ a : Qubit, LocalFrame.instrument r a) :=
  ⟨LocalFrame.instrument_kraus_return r,LocalFrame.instrument_kraus_complete r,
    LocalFrame.instrument_total_tp r⟩

theorem local_ancilla_cp {κ : Type*} [Fintype κ] [DecidableEq κ]
    (r : LocalFrame.Setting) (a : Qubit) (X : CMatrix (Qubit × κ) (Qubit × κ))
    (hX : X.PosSemidef) : (matrixAmplification (LocalFrame.operation r a) X).PosSemidef :=
  LocalFrame.operation_completely_positive r a X hX

theorem local_total_trace (r : LocalFrame.Setting) (X : CMatrix Qubit Qubit) :
    Matrix.trace (∑ a : Qubit, LocalFrame.operation r a X) = Matrix.trace X :=
  LocalFrame.operation_total_trace r X

theorem final_instrument_legal (r : LocalFrame.Setting) :
    (∀ f, (∑ k : Fin 3, (FinalTomography.operator r f k).conjTranspose *
      FinalTomography.operator r f k) = LocalFrame.finalEffect r f) ∧
    (∑ f : Qubit, ∑ k : Fin 3, (FinalTomography.operator r f k).conjTranspose *
      FinalTomography.operator r f k) = 1 ∧
    (∑ f : Qubit, LocalFrame.finalEffect r f) = 1 :=
  ⟨FinalTomography.operator_effect r,FinalTomography.complete r,LocalFrame.final_complete r⟩

theorem final_ancilla_cp {κ : Type*} [Fintype κ] [DecidableEq κ]
    (r : LocalFrame.Setting) (f : Qubit) (X : CMatrix (Final × κ) (Final × κ))
    (hX : X.PosSemidef) :
    (matrixAmplification (krausMap (FinalTomography.operator r f)) X).PosSemidef :=
  FinalTomography.operation_completely_positive r f X hX

theorem final_mass (r : LocalFrame.Setting) (f : Qubit) (X : CMatrix Final Final) :
    Matrix.trace (krausMap (FinalTomography.operator r f) X) =
      Matrix.trace (LocalFrame.finalEffect r f * X) := FinalTomography.mass_return r f X

open Operational.Experiments.Physical

def reference : Nominal.Carrier :=
  Nominal.realize WitnessModel.target WitnessModel.target_normalized WitnessModel.control

theorem reference_matrix : matrix reference.val = WitnessModel.coherent :=
  Nominal.realize_matrix _ _ _

theorem native_event (r : Settings) (a b f : Qubit) :
    CalibratedWitness.calibration reference.val r a b f =
      observe (Operational.Experiments.Physical.initialPublic (Nominal.source reference))
        [.tomography r.1] [.tomography r.2.1] (a,()) (b,()) r.2.2 f :=
  CalibratedWitness.Assay.actual_prepared_event reference r a b f

theorem native_event_return (r : Settings) (a b f : Qubit) :
    CalibratedWitness.calibration reference.val r a b f =
      (MeasurementReturn.probability r a b f WitnessModel.coherent).re := by
  rw [CalibratedWitness.calibration_return,reference_matrix]

theorem native_score_return (r : Settings) (a b f : Qubit) :
    outcomeWeight r a b f = CalibratedWitness.Assay.score r (a,b,f) := rfl

theorem native_measured_return :
    CalibratedWitness.statistic reference.val = (measured WitnessModel.coherent).re := by
  rw [measured_trace,CalibratedWitness.statistic_return,reference_matrix]
  rfl

theorem native_outcome_law (r : Settings) :
    (∀ a b f : Qubit, 0 ≤ CalibratedWitness.calibration reference.val r a b f ∧
      CalibratedWitness.calibration reference.val r a b f ≤ 1) ∧
    (∑ a : Qubit, ∑ b : Qubit, ∑ f : Qubit,
      CalibratedWitness.calibration reference.val r a b f) = 1 :=
  ⟨fun a b f => CalibratedWitness.calibration_bounds _ _ a b f,
    CalibratedWitness.calibration_normalized reference r⟩

theorem native_statistic_trace : CalibratedWitness.statistic reference.val =
    (Matrix.trace (WitnessModel.witness * WitnessModel.coherent)).re := by
  rw [CalibratedWitness.statistic_return,reference_matrix]
  rfl

theorem native_statistic_value : CalibratedWitness.statistic reference.val = -(1/16 : ℝ) := by
  rw [CalibratedWitness.statistic_return,reference_matrix,WitnessModel.coherent_value]
  norm_num

theorem native_assay_value :
    (∑ r : Settings, CalibratedWitness.Assay.expectation reference r) = -(1/16 : ℝ) := by
  rw [CalibratedWitness.Assay.total_expectation,native_statistic_value]

section FullCP
variable {I O P A : Type} [Fintype I] [Fintype O] [Fintype P] [Fintype A]
  [DecidableEq I] [DecidableEq O] [DecidableEq P]

/-- The quotient is full PSD CP Choi data, faithful on every complex input. -/
theorem full_cp_signature : Function.Surjective (History.signature (I:=I) (O:=O)) ∧
    ∀ h k : History I O, h.signature = k.signature ↔ ∀ X, h.output X = k.output X :=
  ⟨signature_surjective,signature_eq_iff_output⟩

theorem operation_f45 :
    (LocalToDomain (History.signature (I:=I) (O:=O)) History.output ↔
      LocalityObstructionEmpty (History.signature (I:=I) (O:=O)) History.output) ∧
    LocalToDomain (History.signature (I:=I) (O:=O)) History.output :=
  ⟨locality_iff_no_obstruction _ _ signature_surjective,operation_locality⟩

theorem chronological_updates (g : History O P) (h : History I O) :
    (∀ X, (compose g h).output X = g.output (h.output X)) ∧
    (compose g h).signature = postSignature g h.signature ∧
    (compose g h).signature = preSignature h g.signature :=
  ⟨compose_output g h,post_square g h,pre_square g h⟩

/-- All finite chronological CP words, including selected non-TP histories. -/
theorem word_f45 (gs : List (History O O)) :
    (∀ h : History I O, (postWord gs h).signature = signatureWord gs h.signature) ∧
    (DynamicLocality (History.signature (I:=I) (O:=O)) (postWord gs) History.signature ↔
      DynamicLocalityObstructionEmpty (History.signature (I:=I) (O:=O))
        (postWord gs) History.signature) ∧
    DynamicLocality (History.signature (I:=I) (O:=O)) (postWord gs) History.signature :=
  ⟨word_square gs,dynamic_locality_iff_no_obstruction _ _ _ signature_surjective,
    word_dynamic_locality gs⟩

theorem complete_instrument_f45 :
    Function.Surjective (instrumentSignature (I:=I) (O:=O) (A:=A)) ∧
    (LocalToDomain (instrumentSignature (I:=I) (O:=O) (A:=A))
      (fun h a => (h.val a).output) ↔
      LocalityObstructionEmpty (instrumentSignature (I:=I) (O:=O) (A:=A))
        (fun h a => (h.val a).output)) ∧
    LocalToDomain (instrumentSignature (I:=I) (O:=O) (A:=A)) (fun h a => (h.val a).output) :=
  ⟨instrument_signature_surjective,locality_iff_no_obstruction _ _ instrument_signature_surjective,
    instrument_locality⟩
end FullCP

theorem declared_instrument_f45 (r : LocalFrame.Setting) :
    (forget (frameReports r)).complete ∧
    (∀ a, ((instrumentSignature (frameInstrument r)).val a).val = LocalFrame.instrument r a) ∧
    (∀ a X, (frameReports r a).output X = LocalFrame.operation r a X) :=
  ⟨frame_complete r,frame_instrument_return r,frame_output r⟩

section AssignedLL
variable {I O E PI PO : Type}
  [Fintype I] [Fintype O] [Fintype E] [Fintype PI] [Fintype PO]
  [DecidableEq I] [DecidableEq O] [DecidableEq E] [DecidableEq PI] [DecidableEq PO]
  (pin : PI ≃ I × E) (pout : PO ≃ O × E)
  (device : History I O → History PI PO)

/-- LL is actual tensor action on arbitrary memory, equivalent to F45 plus trust. -/
theorem assigned_LL_equivalence : AssignedPorts.LabLocalTrusted pin pout device ↔
    LocalToDomain (History.signature (I:=I) (O:=O)) (fun h => (device h).output) ∧
      AssignedPorts.CalibratedRealizers pin pout device :=
  AssignedPorts.trusted_iff_local_and_calibrated pin pout device

theorem assigned_canonical_LL :
    AssignedPorts.LabLocalTrusted pin pout (AssignedPorts.physicalLift pin pout) ∧
    LocalToDomain (History.signature (I:=I) (O:=O))
      (fun h => (AssignedPorts.physicalLift pin pout h).output) ∧
    AssignedPorts.CalibratedRealizers pin pout (AssignedPorts.physicalLift pin pout) := by
  have ht := AssignedPorts.canonical_trusted pin pout
  exact ⟨ht,(assigned_LL_equivalence pin pout _).mp ht⟩

theorem memory_blocks (h : History I O) (X : CMatrix (I × E) (I × E))
    (o p : O) (e f : E) :
    (AssignedPorts.withMemory h).output X (o,e) (p,f) =
      h.output (AssignedPorts.block X e f) o p := AssignedPorts.memory_output_entry h X o p e f
end AssignedLL

section DeclaredLL
variable {E PI PO : Type} [Fintype E] [Fintype PI] [Fintype PO]
  [DecidableEq E] [DecidableEq PI] [DecidableEq PO]
  (pin : PI ≃ Qubit × E) (pout : PO ≃ Qubit × E)
  (device : History Qubit Qubit → History PI PO)

theorem declared_LL_equivalence (hl : LocalToDomain
    (History.signature (I:=Qubit) (O:=Qubit)) (fun h => (device h).output)) :
    AssignedPorts.DeclaredTrusted pin pout device ↔
      AssignedPorts.DeclaredCalibratedRealizers pin pout device :=
  AssignedPorts.declared_trusted_iff_calibrated pin pout device hl
end DeclaredLL

section UnitaryLL
variable {I O E PI PO : Type}
  [Fintype I] [Fintype O] [Fintype E] [Fintype PI] [Fintype PO]
  [DecidableEq I] [DecidableEq O] [DecidableEq E] [DecidableEq PI] [DecidableEq PO]
  (pin : UnitaryPorts.Frame PI (I × E)) (pout : UnitaryPorts.Frame PO (O × E))
  (device : History I O → History PI PO)

def UnitaryTrusted : Prop := ∀ h,
  (device h).output = (UnitaryPorts.physicalLift pin pout h).output

def UnitaryCalibrated : Prop := ∀ M : Signature (I:=I) (O:=O),
  (device (realize M)).output = (UnitaryPorts.physicalLift pin pout (realize M)).output

/-- Arbitrary complex unitary frames, arbitrary finite memories and unknown CP slots. -/
theorem unitary_LL_equivalence : UnitaryTrusted pin pout device ↔
    LocalToDomain (History.signature (I:=I) (O:=O)) (fun h => (device h).output) ∧
      UnitaryCalibrated pin pout device := by
  have hp (h : History I O) :
      (UnitaryPorts.physicalLift pin pout (realize h.signature)).output =
        (UnitaryPorts.physicalLift pin pout h).output := by
    funext X
    exact (signature_eq_iff_output _ _).mp
      (UnitaryPorts.lift_signature_congr pin pout _ _ (realize_signature _)) X
  constructor
  · intro ht
    refine ⟨⟨fun M => (UnitaryPorts.physicalLift pin pout (realize M)).output,?_⟩,
      fun M => ht (realize M)⟩
    funext h X
    exact congrFun ((hp h).trans (ht h).symm) X
  · rintro ⟨hl,hc⟩ h
    obtain ⟨bar,hbar⟩ := hl
    have hh := congrFun hbar h
    have hr := congrFun hbar (realize h.signature)
    dsimp only [Function.comp_apply] at hh hr
    rw [realize_signature] at hr
    exact (hh.symm.trans hr).trans ((hc h.signature).trans (hp h))

theorem unitary_canonical_LL :
    UnitaryTrusted pin pout (UnitaryPorts.physicalLift pin pout) ∧
    LocalToDomain (History.signature (I:=I) (O:=O))
      (fun h => (UnitaryPorts.physicalLift pin pout h).output) ∧
    UnitaryCalibrated pin pout (UnitaryPorts.physicalLift pin pout) := by
  have ht : UnitaryTrusted pin pout (UnitaryPorts.physicalLift pin pout) := fun _ => rfl
  exact ⟨ht,(unitary_LL_equivalence pin pout _).mp ht⟩

theorem unitary_memory_return (h : History I O) (X : CMatrix PI PI) :
    pout.action ((UnitaryPorts.physicalLift pin pout h).output X) =
      (AssignedPorts.withMemory h).output (pin.action X) := UnitaryPorts.lift_return pin pout h X
end UnitaryLL

/-- Assembled measurement target: constructive decomposition, zero residual,
actual complete calibrated instruments, universal complex trace return and
an actual native reference assay. The LL theorems above quantify over every
finite complementary memory and full CP slot; no strategy/cone assumption is
used by this witness measurement. -/
theorem represented_trusted_measurement :
    ∃ (c : Settings → ℝ) (N : CMatrix Wire Wire),
      c = weight ∧ N = 0 ∧ AnnihilatesValid N ∧
      WitnessModel.witness = N + ∑ r : Settings, (c r : ℂ) • selectedTest r ∧
      (∀ X : CMatrix Wire Wire, measured X = Matrix.trace (WitnessModel.witness * X)) ∧
      (∀ r : LocalFrame.Setting,
        (forget (frameReports r)).complete ∧
        (∀ a, ((instrumentSignature (frameInstrument r)).val a).val = LocalFrame.instrument r a) ∧
        (∑ f : Qubit, ∑ k : Fin 3, (FinalTomography.operator r f k).conjTranspose *
          FinalTomography.operator r f k) = 1) ∧
      (∀ r : Settings,
        (∑ a : Qubit, ∑ b : Qubit, ∑ f : Qubit,
          CalibratedWitness.calibration reference.val r a b f) = 1) ∧
      (∑ r : Settings, CalibratedWitness.Assay.expectation reference r) = -(1/16 : ℝ) := by
  refine ⟨weight,residual,rfl,rfl,residual_annihilates,
    decomposition_mod_annihilator.2,measured_trace,?_,?_,native_assay_value⟩
  · intro r
    exact ⟨frame_complete r,frame_instrument_return r,FinalTomography.complete r⟩
  · intro r
    exact (native_outcome_law r).2


/-- The actual qubit instruments and full CP finite-word quotient, together
with constructed trusted implementations on arbitrary finite subsystem frames.
This companion assembles the LL typing clause of V2.L4.MEASUREMENT. -/
theorem trusted_quantum_LL_typing
    {E PI PO : Type} [Fintype E] [Fintype PI] [Fintype PO]
    [DecidableEq E] [DecidableEq PI] [DecidableEq PO]
    (pin : PI ≃ Qubit × E) (pout : PO ≃ Qubit × E)
    (uin : UnitaryPorts.Frame PI (Qubit × E))
    (uout : UnitaryPorts.Frame PO (Qubit × E)) :
    Function.Surjective (History.signature (I:=Qubit) (O:=Qubit)) ∧
    (∀ h k : History Qubit Qubit,
      h.signature = k.signature ↔ ∀ X, h.output X = k.output X) ∧
    (LocalToDomain (History.signature (I:=Qubit) (O:=Qubit)) History.output ↔
      LocalityObstructionEmpty (History.signature (I:=Qubit) (O:=Qubit)) History.output) ∧
    LocalToDomain (History.signature (I:=Qubit) (O:=Qubit)) History.output ∧
    (∀ gs : List (History Qubit Qubit),
      (∀ h : History Qubit Qubit, (postWord gs h).signature = signatureWord gs h.signature) ∧
      (DynamicLocality (History.signature (I:=Qubit) (O:=Qubit)) (postWord gs) History.signature ↔
        DynamicLocalityObstructionEmpty (History.signature (I:=Qubit) (O:=Qubit))
          (postWord gs) History.signature) ∧
      DynamicLocality (History.signature (I:=Qubit) (O:=Qubit)) (postWord gs) History.signature) ∧
    Function.Surjective (instrumentSignature (I:=Qubit) (O:=Qubit) (A:=Qubit)) ∧
    LocalToDomain (instrumentSignature (I:=Qubit) (O:=Qubit) (A:=Qubit))
      (fun h a => (h.val a).output) ∧
    (∀ r : LocalFrame.Setting,
      (forget (frameReports r)).complete ∧
      (∀ a, ((instrumentSignature (frameInstrument r)).val a).val = LocalFrame.instrument r a) ∧
      (∀ a X, (frameReports r a).output X = LocalFrame.operation r a X)) ∧
    (AssignedPorts.LabLocalTrusted pin pout (AssignedPorts.physicalLift pin pout) ∧
      LocalToDomain (History.signature (I:=Qubit) (O:=Qubit))
        (fun h => (AssignedPorts.physicalLift pin pout h).output) ∧
      AssignedPorts.CalibratedRealizers pin pout (AssignedPorts.physicalLift pin pout)) ∧
    (UnitaryTrusted uin uout (UnitaryPorts.physicalLift uin uout) ∧
      LocalToDomain (History.signature (I:=Qubit) (O:=Qubit))
        (fun h => (UnitaryPorts.physicalLift uin uout h).output) ∧
      UnitaryCalibrated uin uout (UnitaryPorts.physicalLift uin uout)) ∧
    AssignedPorts.DeclaredTrusted pin pout (AssignedPorts.physicalLift pin pout) ∧
    UnitaryPorts.DeclaredTrusted uin uout (UnitaryPorts.physicalLift uin uout) := by
  exact ⟨signature_surjective,signature_eq_iff_output,operation_f45.1,operation_f45.2,
    word_f45,instrument_signature_surjective,instrument_locality,declared_instrument_f45,
    assigned_canonical_LL pin pout,unitary_canonical_LL uin uout,
    AssignedPorts.declared_canonical_trusted pin pout,UnitaryPorts.declared_canonical_trusted uin uout⟩

/-- Under F45, only calibration of the declared finite witness instruments is
needed; this does not assume trust on all possible CP operations. -/
theorem unitary_declared_LL_equivalence
    {E PI PO : Type} [Fintype E] [Fintype PI] [Fintype PO]
    [DecidableEq E] [DecidableEq PI] [DecidableEq PO]
    (pin : UnitaryPorts.Frame PI (Qubit × E))
    (pout : UnitaryPorts.Frame PO (Qubit × E))
    (device : History Qubit Qubit → History PI PO)
    (hl : LocalToDomain (History.signature (I:=Qubit) (O:=Qubit))
      (fun h => (device h).output)) :
    UnitaryPorts.DeclaredTrusted pin pout device ↔
      UnitaryPorts.DeclaredCalibratedRealizers pin pout device :=
  UnitaryPorts.declared_trusted_iff_calibrated pin pout device hl

end SixBirdsQGGR.Process.WitnessMeasurement
