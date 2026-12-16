import SixBirdsQGGR.Completion.ExtFrameMaps
import SixBirdsQGGR.Completion.ExtCrossedReturn
import SixBirdsQGGR.Process.Chronological.FixedReturns
import SixBirdsQGGR.Process.Subsystems

/-! Route R4 (`ROUTE-EXT-OPERATIONAL-FRAME-TRANSFER`), Module 2 (Concrete Return A):
Actual process transfer on the single buffered R2 apparatus `crossedModel`:
- `OperationalFrame` for `crossedModel`, affine witness rescaling `w ↦ 2w + 3`
  (exact gap `2 → 4`), and comparison/schedule strictness transfer;
- Pullback through `OriginalTOPlusCore.JoinReturn.{nominalOf_process,
  actual_operational_assay_return}` to `OriginalStrictWitness.terminalProbe`;
- Actual chronological implementation via `Process.Chronological.Fixed.{
  all_original_words_return, witness_behavior_return, named_fS_factor}`, proving
  that R2's exact coherent/classical witness contrast (`-1/16` vs `31/16`, gap `2`)
  survives its chronological implementation;
- `Process.TimeDelocalized` subsystem locality/calibration returns paired with the
  explicit non-time-locality boundary (`input_not_time_local`, `output_not_time_local`). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Completion.Ext
open SixBirdsQGGR.Packages SixBirdsQGGR.Process SixBirdsQGGR.Mediation
open SixBirdsQGGR.Verdict SixBirdsQGGR.Verdict.ConcreteSemantics
open SixBirdsQGGR.Operational SixBirdsQGGR.Operational.Experiments.Physical
open SixBirdsQGGR.Completion

/-- Affine-rescaled readout `w ↦ 2 * w + 3` on `crossedModel`. -/
def crossedAffineReadout (j : State crossedModel) : ℝ :=
  2 * assayValue crossedModel crossedAssay j + 3

/-- Operational frame for the R2 single buffered crossed apparatus `crossedModel`. -/
abbrev crossedOperationalFrame : OperationalFrame where
  State := State crossedModel
  QVal := QValue
  GVal := GValue crossedModel
  WVal := ℝ
  Op := Unit
  q := quantum crossedModel
  g := geometry crossedModel
  w := assayValue crossedModel crossedAssay
  step _ := OriginalTOPlusCore.JoinReturn.action ()

/-- Affine-rescaled destination frame `w ↦ 2 * w + 3` on `crossedModel`. -/
abbrev crossedAffineFrame : OperationalFrame where
  State := State crossedModel
  QVal := QValue
  GVal := GValue crossedModel
  WVal := ℝ
  Op := Unit
  q := quantum crossedModel
  g := geometry crossedModel
  w := crossedAffineReadout
  step _ := OriginalTOPlusCore.JoinReturn.action ()

/-- Commuting frame map from `crossedOperationalFrame` to `crossedAffineFrame`. -/
def crossedAffineMap : FrameMap crossedOperationalFrame crossedAffineFrame where
  T := id
  τ := id
  R_Q := id
  R_G := id
  R_W w := 2 * w + 3
  comm_q _ := rfl
  comm_g _ := rfl
  comm_w _ := rfl
  comm_step _ _ := rfl

theorem crossedAffine_values_and_strict :
    crossedAffineReadout coherentPoint = (23/8 : ℝ) ∧
    crossedAffineReadout classicalPoint = (55/8 : ℝ) ∧
    crossedAffineReadout classicalPoint - crossedAffineReadout coherentPoint = 4 ∧
    StrictObservable (quantum crossedModel) (geometry crossedModel) crossedAffineReadout ∧
    ¬ FactorsOnImage (comparison crossedModel) crossedAffineReadout ∧
    ¬ FactorsOnImage (schedule crossedModel) crossedAffineReadout := by
  have hvals := crossedModel_strict_values
  have hcoh : crossedAffineReadout coherentPoint = (23/8 : ℝ) := by
    unfold crossedAffineReadout
    rw [hvals.1]; norm_num
  have hcls : crossedAffineReadout classicalPoint = (55/8 : ℝ) := by
    unfold crossedAffineReadout
    rw [hvals.2.1]; norm_num
  have hgap : crossedAffineReadout classicalPoint - crossedAffineReadout coherentPoint = 4 := by
    rw [hcoh, hcls]; norm_num
  have hcompSplit : SplitPair (comparison crossedModel) (assayValue crossedModel crossedAssay) := by
    refine ⟨coherentPoint, classicalPoint, ?_, ?_⟩
    · rw [crossedModel_comparison, crossedModel_comparison]
      exact OriginalTOPlusCore.JoinReturn.strict_same_comparison
    · rw [hvals.1, hvals.2.1]; norm_num
  have hschedSplit : SplitPair (schedule crossedModel) (assayValue crossedModel crossedAssay) := by
    refine ⟨coherentPoint, classicalPoint, crossed_apparatus.2.1.1.2.2.2, ?_⟩
    rw [hvals.1, hvals.2.1]; norm_num
  have htr := crossedAffineMap.strict_comparison_schedule_transfer
    (comparison crossedModel) (comparison crossedModel) id
    (schedule crossedModel) (schedule crossedModel) id
    (fun _ => rfl) (fun _ => rfl)
    crossedModel_strict_observable hcompSplit hschedSplit
    (affine_injective (a := 2) (b := 3) (by norm_num))
  exact ⟨hcoh, hcls, hgap, htr.1, htr.2.1, htr.2.2⟩

/-- Direct pullback of `crossedModel` onto `Nominal.PositiveCarrier` and
`OriginalStrictWitness.terminalProbe`. -/
theorem crossedModel_nominal_pullback :
    (∀ j : State crossedModel,
      (Nominal.positiveRepresent (OriginalTOPlusCore.JoinReturn.nominalOf j)).val = j.val.2) ∧
    (∀ j : State crossedModel,
      assayValue crossedModel crossedAssay j =
        OriginalStrictWitness.terminalProbe (OriginalTOPlusCore.JoinReturn.nominalOf j)) := by
  refine ⟨fun j => OriginalTOPlusCore.JoinReturn.nominalOf_process j, fun j => ?_⟩
  rw [crossedAssay_value]
  exact OriginalTOPlusCore.JoinReturn.actual_operational_assay_return j

/-- Dephased maximally mixed qubit control density `diagonalDensity WitnessModel.control`. -/
abbrev dephasedControl : Density Qubit :=
  WitnessModel.dephasedData.control

theorem switch_dephasedControl_eq_classical :
    switch WitnessModel.target dephasedControl.matrix = WitnessModel.classical := by
  change switch WitnessModel.target (diagonalControl WitnessModel.control.matrix) =
    dephase (switch WitnessModel.target WitnessModel.control.matrix)
  exact (dephase_switch WitnessModel.target WitnessModel.control.matrix).symm

/-- Exact chronological witness pullback on the R2 coherent/classical matched pair:
both the chronological `witnessFunctional ∘ witnessBehavior` values and their gap `2`
agree identically with `crossedModel`'s calibrated `crossedAssay`. -/
theorem chronological_witness_contrast_return :
    (Chronological.witnessFunctional
      (Chronological.Fixed.witnessBehavior WitnessModel.target WitnessModel.control.matrix)).re =
        assayValue crossedModel crossedAssay coherentPoint ∧
    (Chronological.witnessFunctional
      (Chronological.Fixed.witnessBehavior WitnessModel.target dephasedControl.matrix)).re =
        assayValue crossedModel crossedAssay classicalPoint ∧
    (Chronological.witnessFunctional
      (Chronological.Fixed.witnessBehavior WitnessModel.target WitnessModel.control.matrix)).re =
        -(1/16 : ℝ) ∧
    (Chronological.witnessFunctional
      (Chronological.Fixed.witnessBehavior WitnessModel.target dephasedControl.matrix)).re =
        31/16 ∧
    (Chronological.witnessFunctional
      (Chronological.Fixed.witnessBehavior WitnessModel.target dephasedControl.matrix)).re -
    (Chronological.witnessFunctional
      (Chronological.Fixed.witnessBehavior WitnessModel.target WitnessModel.control.matrix)).re = 2 := by
  have h1 : (Chronological.witnessFunctional
      (Chronological.Fixed.witnessBehavior WitnessModel.target WitnessModel.control.matrix)).re =
      -(1/16 : ℝ) := by
    rw [Chronological.Fixed.named_fS_factor WitnessModel.target WitnessModel.control]
    change (WitnessModel.readout WitnessModel.coherent).re = -(1/16 : ℝ)
    rw [WitnessModel.coherent_value]
    norm_num
  have h2 : (Chronological.witnessFunctional
      (Chronological.Fixed.witnessBehavior WitnessModel.target dephasedControl.matrix)).re =
      31/16 := by
    rw [Chronological.Fixed.named_fS_factor WitnessModel.target dephasedControl,
      switch_dephasedControl_eq_classical]
    change (WitnessModel.readout WitnessModel.classical).re = 31/16
    rw [WitnessModel.classical_value]
    norm_num
  have hvals := crossedModel_strict_values
  refine ⟨by rw [h1, hvals.1], by rw [h2, hvals.2.1], h1, h2, by rw [h1, h2]; norm_num⟩

/-- Positive-diagonal switch-preparation carrier for the chronological-to-crossed frame map. -/
abbrev SwitchPrep : Type :=
  { p : (Qubit → ℂ) × Density Qubit // Normalized p.1 ∧ ∀ c : Qubit, 0 < (p.2.matrix c c).re }

/-- Embedding of any positive-diagonal switch preparation into `State crossedModel`. -/
def switchToCrossed (p : SwitchPrep) : State crossedModel :=
  (sourcePlan crossedModel).prepare
    ⟨⟨Classification.productInput, trivial⟩, ⟨⟨p.val.1, p.property.1⟩, trivial⟩⟩
    ⟨p.val.2, ⟨trivial, trivial, fun _ c => by
      change 0 < ((FrozenCarrier.orderControl OriginalTOPlusCore.core
        {OriginalTOPlusCore.model.point with mediator := p.val.2}).matrix c c).re
      rw [OriginalTOPlusCore.control_matrix]
      exact p.property.2 c⟩⟩ ()

theorem switchToCrossed_process (p : SwitchPrep) :
    (switchToCrossed p).val.2 = switch p.val.1 p.val.2.matrix := by
  change switch p.val.1 (FrozenCarrier.orderControl OriginalTOPlusCore.core
    ⟨Classification.productInput, p.val.2, p.val.1, p.property.1⟩).matrix = _
  rw [OriginalTOPlusCore.control_matrix]

/-- Chronological witness readout on `SwitchPrep`. -/
def chronoWitnessReadout (p : SwitchPrep) : ℝ :=
  (Chronological.witnessFunctional
    (Chronological.Fixed.witnessBehavior p.val.1 p.val.2.matrix)).re

/-- Operational frame whose distinguishing readout is the actual chronological
`Chronological.witnessFunctional ∘ Chronological.Fixed.witnessBehavior`. -/
abbrev chronologicalFrame : OperationalFrame where
  State := SwitchPrep
  QVal := QValue
  GVal := GValue crossedModel
  WVal := ℝ
  Op := Unit
  q p := quantum crossedModel (switchToCrossed p)
  g p := geometry crossedModel (switchToCrossed p)
  w := chronoWitnessReadout
  step _ p := p

/-- Static-intervention view of `crossedOperationalFrame`. -/
abbrev crossedStaticFrame : OperationalFrame where
  State := State crossedModel
  QVal := QValue
  GVal := GValue crossedModel
  WVal := ℝ
  Op := Unit
  q := quantum crossedModel
  g := geometry crossedModel
  w := assayValue crossedModel crossedAssay
  step _ j := j

/-- Commuting frame map from `chronologicalFrame` into `crossedStaticFrame`. -/
def chronoToCrossedMap : FrameMap chronologicalFrame crossedStaticFrame where
  T := switchToCrossed
  τ := id
  R_Q := id
  R_G := id
  R_W := id
  comm_q _ := rfl
  comm_g _ := rfl
  comm_w p := by
    change assayValue crossedModel crossedAssay (switchToCrossed p) = chronoWitnessReadout p
    unfold chronoWitnessReadout
    rw [crossedAssay_value, OriginalTOPlusCore.assay_original_trace, switchToCrossed_process,
      Chronological.Fixed.named_fS_factor p.val.1 p.val.2]
    rfl
  comm_step _ _ := rfl

private theorem switchToCrossed_eq_of_data (d : Parents.Data)
    (hpos : ∀ c : Qubit, 0 < (d.control.matrix c c).re) :
    switchToCrossed ⟨(d.target, d.control), d.normalized, hpos⟩ =
      OriginalTOPlusCore.stateEquiv.symm
        (PositivePackage.Product.fromProduct (Classification.productInput, d.point)) := by
  apply Subtype.ext
  apply Prod.ext
  · change (FrozenCarrier.nativeOutput OriginalTOPlusCore.core
      ⟨Classification.productInput, d.control, d.target, d.normalized⟩).matrix =
      (PositivePackage.Product.fromProduct (Classification.productInput, d.point)).val.1
    rw [OriginalTOPlusCore.native_matrix, PositivePackage.Product.fromProduct_native,
      PositiveBusBridge.native_matrix]
    have hM : (Parents.sourceData d.point).control.matrix = d.control.matrix :=
      PositivePackage.Product.control_unique (Parents.sourceData d.point) d
        (Parents.sourceData_matrix d.point).symm
    rw [hM]
    rfl
  · change (switchToCrossed ⟨(d.target, d.control), d.normalized, hpos⟩).val.2 =
      (PositivePackage.Product.fromProduct (Classification.productInput, d.point)).val.2
    rw [switchToCrossed_process, PositivePackage.Product.fromProduct_process]
    rfl

/-- Strictness holds directly on `chronologicalFrame` and transfers forward along
`chronoToCrossedMap` into `crossedStaticFrame`. -/
theorem chronologicalFrame_strict_and_transfer :
    StrictObservable chronologicalFrame.q chronologicalFrame.g chronologicalFrame.w ∧
    StrictObservable crossedStaticFrame.q crossedStaticFrame.g crossedStaticFrame.w := by
  have hposCoh : ∀ c : Qubit, 0 < (WitnessModel.referenceData.control.matrix c c).re := by
    intro c
    change 0 < (WitnessModel.control.matrix c c).re
    rw [WitnessModel.control_entry]; norm_num
  have hposCls : ∀ c : Qubit, 0 < (WitnessModel.dephasedData.control.matrix c c).re := by
    intro c
    change 0 < (diagonalControl WitnessModel.control.matrix c c).re
    simp [diagonalControl, WitnessModel.control_entry]
  let pCoh : SwitchPrep :=
    ⟨(WitnessModel.referenceData.target, WitnessModel.referenceData.control),
      WitnessModel.referenceData.normalized, hposCoh⟩
  let pCls : SwitchPrep :=
    ⟨(WitnessModel.dephasedData.target, WitnessModel.dephasedData.control),
      WitnessModel.dephasedData.normalized, hposCls⟩
  have hEqCoh : switchToCrossed pCoh = coherentPoint :=
    switchToCrossed_eq_of_data WitnessModel.referenceData hposCoh
  have hEqCls : switchToCrossed pCls = classicalPoint :=
    switchToCrossed_eq_of_data WitnessModel.dephasedData hposCls
  have hChStrict : StrictObservable chronologicalFrame.q chronologicalFrame.g chronologicalFrame.w := by
    apply (strict_iff_pair_split _ _ _).mpr
    refine ⟨pCoh, pCls, ?_, ?_⟩
    · unfold pair
      change (quantum crossedModel (switchToCrossed pCoh),
              geometry crossedModel (switchToCrossed pCoh)) =
             (quantum crossedModel (switchToCrossed pCls),
              geometry crossedModel (switchToCrossed pCls))
      rw [hEqCoh, hEqCls]
      exact Prod.ext crossed_apparatus.2.1.1.1 crossed_apparatus.2.1.1.2.1
    · intro he
      have hw : assayValue crossedModel crossedAssay coherentPoint =
          assayValue crossedModel crossedAssay classicalPoint := by
        rw [← hEqCoh, ← hEqCls]
        exact (chronoToCrossedMap.comm_w pCoh).trans (he.trans (chronoToCrossedMap.comm_w pCls).symm)
      rw [crossedModel_strict_values.1, crossedModel_strict_values.2.1] at hw
      norm_num at hw
  exact ⟨hChStrict, chronoToCrossedMap.strict_transfer hChStrict Function.injective_id⟩

/-- Subsystem delivery from `Process.Subsystems` (`TimeDelocalized`): locality,
completeness, zero-report retention, and calibration equivalence, paired with the
honest non-time-locality boundary (`input_not_time_local`, `output_not_time_local`). -/
theorem subsystem_transfer_and_boundary :
    (∀ (h : LocalOperation.History Qubit Qubit), h.complete →
      (TimeDelocalized.lift h).complete) ∧
    (∀ (h : LocalOperation.History Qubit Qubit), (∀ X, h.output X = 0) →
      ∀ X, (TimeDelocalized.lift h).output X = 0) ∧
    SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Locality.LocalToDomain
      (LocalOperation.History.signature (I := Qubit) (O := Qubit))
      (fun h => (TimeDelocalized.lift h).output) ∧
    (∀ device : LocalOperation.History Qubit Qubit →
        LocalOperation.History (TimeDelocalized.Physical Qubit) (TimeDelocalized.Physical Qubit),
      AssignedPorts.LabLocalTrusted TimeDelocalized.inputPort TimeDelocalized.outputPort device ↔
        SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Locality.LocalToDomain
          (LocalOperation.History.signature (I := Qubit) (O := Qubit))
          (fun h => (device h).output) ∧
        AssignedPorts.CalibratedRealizers TimeDelocalized.inputPort TimeDelocalized.outputPort device) ∧
    TimeDelocalized.inputAlgebra TimeDelocalized.bitFlip ≠
      (TimeDelocalized.bitFlip ⊗ₖ
        (1 : CMatrix (TimeDelocalized.Complement Qubit) (TimeDelocalized.Complement Qubit))).submatrix
        TimeDelocalized.inputLocal TimeDelocalized.inputLocal ∧
    TimeDelocalized.outputAlgebra TimeDelocalized.bitFlip ≠
      (TimeDelocalized.bitFlip ⊗ₖ
        (1 : CMatrix (TimeDelocalized.Complement Qubit) (TimeDelocalized.Complement Qubit))).submatrix
        TimeDelocalized.outputLocal TimeDelocalized.outputLocal :=
  ⟨TimeDelocalized.lift_complete,
   TimeDelocalized.zero_report_retained,
   TimeDelocalized.lift_f45_locality,
   TimeDelocalized.trusted_iff_f45_calibrated,
   TimeDelocalized.input_not_time_local,
   TimeDelocalized.output_not_time_local⟩

end SixBirdsQGGR.Completion.Ext
