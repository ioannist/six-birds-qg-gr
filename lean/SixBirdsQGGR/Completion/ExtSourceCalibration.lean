import SixBirdsQGGR.Completion.CheckedPotentialContrast
import SixBirdsQGGR.Completion.CheckedPotentialPulse
import SixBirdsQGGR.Completion.TransportSource
import SixBirdsQGGR.Completion.ExtCrossedSource
import SixBirdsQGGR.Verdict.Records
import SixBirdsQGGR.Integration.Stage4Gate

/-! Route R5 (`ROUTE-EXT-CALIBRATED-EXCLUSION-REGIONS`), Module 1:
Shared Newtonian arm geometry and interaction energies from
`CheckedPotentialPulse`, independent two-radius force calibration from
`CheckedPotentialContrast.{contrast_voltage, calibrated}`, common source
identity coupling `b` and potential `Φ`, exchanged-source applicability
failure, and the synthetic-record-relabeled-physical realization fence. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Completion.Ext
open SixBirdsQGGR.Verdict SixBirdsQGGR.Verdict.ConcreteSemantics
open SixBirdsQGGR.Completion SixBirdsQGGR.Integration

/-- Scale a Newtonian force source uniformly by a common interaction multiplier `b`. -/
def scaledForceSource (s : ForceSource) (b : ℝ) : ForceSource :=
  { s with
    coupling := b * s.coupling
    potential := fun r => b * s.potential r }

/-- Replace a model's force source by its `b`-scaled version without altering
any other apparatus field. -/
def scaledModel (m : Model) (b : ℝ) : Model :=
  { m with force := scaledForceSource m.force b }

theorem scaledForceSource_newton {s : ForceSource} (hs : NewtonSourceLaw s)
    {b : ℝ} (hb : 0 ≤ b) : NewtonSourceLaw (scaledForceSource s b) := by
  obtain ⟨hc, ha, hm, hr, hu, hv⟩ := hs
  refine ⟨mul_nonneg hb hc, ha, hm, hr, hu, fun r hpos => ?_⟩
  change b * s.potential r = -(b * s.coupling) * s.massA * s.massB / r
  rw [hv r hpos]
  ring

theorem scaledModel_forceSignal (m : Model) (h : NewtonSourceLaw m.force)
    {b : ℝ} (hb : 0 ≤ b) :
    forceSignal (scaledModel m b) = b * forceSignal m := by
  have h1 := Assay.Potential.newton_deriv h
  have h2 := Assay.Potential.newton_deriv (scaledForceSource_newton h hb)
  obtain ⟨hc, ha, hm, hr, hu, _⟩ := h
  have hn1 : 0 ≤ m.force.coupling * m.force.massA * m.force.massB / m.force.separation ^ 2 := by
    positivity
  have hn2 : 0 ≤ (b * m.force.coupling) * m.force.massA * m.force.massB / m.force.separation ^ 2 := by
    positivity
  unfold forceSignal
  change |deriv (scaledForceSource m.force b).potential (scaledForceSource m.force b).separation| /
      m.force.forceUnit =
    b * (|deriv m.force.potential m.force.separation| / m.force.forceUnit)
  rw [h2, h1]
  change |(b * m.force.coupling) * m.force.massA * m.force.massB / m.force.separation ^ 2| /
      m.force.forceUnit =
    b * (|m.force.coupling * m.force.massA * m.force.massB / m.force.separation ^ 2| /
      m.force.forceUnit)
  rw [abs_of_nonneg hn2, abs_of_nonneg hn1]
  ring

theorem scaledCrossedModel_forceSignal {b : ℝ} (hb : 0 ≤ b) :
    forceSignal (scaledModel crossedModel b) = b := by
  rw [scaledModel_forceSignal crossedModel crossedModel_unitSource.1 hb,
    crossedModel_buffered_return.2.2.2.1, mul_one]

/-- Shared Newtonian arm geometry (`r = (300, 300, 300, 100)`) and exact
pair interaction energies (`-1/300, -1/300, -1/300, -1/100`) on `crossedModel.force`,
together with the exact energy contrast `-(E₁₁ - E₁₀ - E₀₁ + E₀₀) = 1/150`. -/
theorem shared_arm_geometry_and_energies :
    Gravity.distance (Gravity.firstArm false) (Gravity.secondArm false) = 300 ∧
    Gravity.distance (Gravity.firstArm false) (Gravity.secondArm true) = 300 ∧
    Gravity.distance (Gravity.firstArm true) (Gravity.secondArm false) = 300 ∧
    Gravity.distance (Gravity.firstArm true) (Gravity.secondArm true) = 100 ∧
    Gravity.energy crossedModel.force false false = (-1/300 : ℂ) ∧
    Gravity.energy crossedModel.force false true = (-1/300 : ℂ) ∧
    Gravity.energy crossedModel.force true false = (-1/300 : ℂ) ∧
    Gravity.energy crossedModel.force true true = (-1/100 : ℂ) ∧
    -(Gravity.energy crossedModel.force true true -
      Gravity.energy crossedModel.force true false -
      Gravity.energy crossedModel.force false true +
      Gravity.energy crossedModel.force false false) = (1/150 : ℂ) := by
  have hs : Gravity.UnitSource crossedModel.force := crossedModel_unitSource
  refine ⟨by simpa using Gravity.ranges false false,
    by simpa using Gravity.ranges false true,
    by simpa using Gravity.ranges true false,
    by simpa using Gravity.ranges true true,
    by simpa using Gravity.energy_law hs false false,
    by simpa using Gravity.energy_law hs false true,
    by simpa using Gravity.energy_law hs true false,
    by simpa using Gravity.energy_law hs true true, ?_⟩
  rw [Gravity.energy_law hs true true, Gravity.energy_law hs true false,
    Gravity.energy_law hs false true, Gravity.energy_law hs false false]
  norm_num

/-- Independent two-radius force calibration on `scaledModel crossedModel b`
via `CheckedPotentialContrast.{contrast_voltage, calibrated}`. -/
theorem two_radius_force_calibration {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    Assay.Potential.voltage (scaledForceSource crossedModel.force b)
      crossedModel.force.separation = b ∧
    Assay.Potential.voltage (scaledForceSource crossedModel.force b)
      (2 * crossedModel.force.separation) = b / 2 ∧
    (∀ ch : Bool, 0 ≤ Assay.Potential.click (scaledForceSource crossedModel.force b) ch ∧
      Assay.Potential.click (scaledForceSource crossedModel.force b) ch ≤ 1) ∧
    2 * (Assay.Potential.click (scaledForceSource crossedModel.force b) true -
      Assay.Potential.click (scaledForceSource crossedModel.force b) false) = b := by
  have hnewt : NewtonSourceLaw (scaledModel crossedModel b).force :=
    scaledForceSource_newton crossedModel_unitSource.1 hb0
  have hsig : forceSignal (scaledModel crossedModel b) = b :=
    scaledCrossedModel_forceSignal hb0
  have hcv := Assay.Potential.contrast_voltage (scaledModel crossedModel b) hnewt
  have hcal := Assay.Potential.calibrated (scaledModel crossedModel b) hnewt (by rw [hsig]; exact hb1)
  refine ⟨?_, ?_, hcal.1, ?_⟩
  · exact hcv.1.trans hsig
  · exact hcv.2.trans (by rw [hsig])
  · exact hcal.2.trans hsig

/-- Exact two-radius calibration on the unit-strength source `crossedModel.force` (`b = 1`). -/
theorem crossedModel_force_calibration :
    Assay.Potential.voltage crossedModel.force crossedModel.force.separation = 1 ∧
    Assay.Potential.voltage crossedModel.force (2 * crossedModel.force.separation) = 1 / 2 ∧
    2 * (Assay.Potential.click crossedModel.force true -
      Assay.Potential.click crossedModel.force false) = 1 := by
  have hcv := Assay.Potential.contrast_voltage crossedModel crossedModel_unitSource.1
  have hsig : forceSignal crossedModel = 1 := crossedModel_buffered_return.2.2.2.1
  have hcal := Assay.Potential.calibrated crossedModel crossedModel_unitSource.1 (by linarith)
  exact ⟨hcv.1.trans hsig, by rw [hcv.2, hsig], hcal.2.trans hsig⟩

/-- Common-source identity predicate tying the force/phase leg and clock/timing leg
to the exact same `ForceSource`, coupling multiplier `b`, and potential `Φ`. -/
def SameSourceIdentity (sPhase sClock : ForceSource) (bPhase bClock : ℝ) : Prop :=
  sPhase = sClock ∧ bPhase = bClock ∧
  (∀ r : ℝ, 0 < r → bPhase * sPhase.potential r = bClock * sClock.potential r)

theorem sameSourceIdentity_refl (s : ForceSource) (b : ℝ) :
    SameSourceIdentity s s b b := ⟨rfl, rfl, fun _ _ => rfl⟩

/-- Exchanged-source control: half-strength Newtonian source (`b = 1/2`),
strictly distinct from `crossedModel.force` (`b = 1`). -/
def exchangedSource : ForceSource := scaledForceSource crossedModel.force (1 / 2)
def exchangedModel : Model := scaledModel crossedModel (1 / 2)

theorem exchanged_source_applicability_failure :
    NewtonSourceLaw exchangedSource ∧
    exchangedSource.potential 100 = -1 / 200 ∧
    crossedModel.force.potential 100 = -1 / 100 ∧
    exchangedSource.potential 100 ≠ crossedModel.force.potential 100 ∧
    forceSignal exchangedModel = 1 / 2 ∧
    ¬ Gravity.UnitSource exchangedSource ∧
    ¬ SameSourceIdentity crossedModel.force exchangedSource 1 1 := by
  have hnewt : NewtonSourceLaw exchangedSource :=
    scaledForceSource_newton crossedModel_unitSource.1 (by norm_num)
  have hp1 : crossedModel.force.potential 100 = -1 / 100 :=
    Gravity.unit_potential crossedModel_unitSource (by norm_num)
  have hp2 : exchangedSource.potential 100 = -1 / 200 := by
    change (1 / 2 : ℝ) * crossedModel.force.potential 100 = -1 / 200
    rw [hp1]; norm_num
  have hne : exchangedSource.potential 100 ≠ crossedModel.force.potential 100 := by
    rw [hp1, hp2]; norm_num
  have hfs : forceSignal exchangedModel = 1 / 2 :=
    scaledCrossedModel_forceSignal (by norm_num)
  have hnotunit : ¬ Gravity.UnitSource exchangedSource := by
    intro hu
    have hpot := Gravity.unit_potential hu (by norm_num : (0 : ℝ) < 100)
    rw [hp2] at hpot
    norm_num at hpot
  have hnotid : ¬ SameSourceIdentity crossedModel.force exchangedSource 1 1 := by
    intro hid
    have h100 := hid.2.2 100 (by norm_num)
    rw [one_mul, one_mul] at h100
    exact hne h100.symm
  exact ⟨hnewt, hp2, hp1, hne, hfs, hnotunit, hnotid⟩

/-- Explicit physical realization audit separating normalized mathematical source
calibrations from empirical laboratory apparatus calibration. -/
structure PhysicalRealizationAudit where
  raw : Records.RawRecord
  normalizedModelOnly : Bool
  independentLabCalibration : Prop
  sourceIdentityVerified : Prop

def RealizationAdmissible (a : PhysicalRealizationAudit) : Prop :=
  a.raw.domain = .actualSource ∧
  a.normalizedModelOnly = false ∧
  a.independentLabCalibration ∧
  a.sourceIdentityVerified

/-- Synthetic record constructed on `crossedModel`, relabeled `.actualSource`
without an independent empirical apparatus calibration. -/
def relabelPhysical (d : Records.RawRecord) : Records.RawRecord :=
  { d with domain := .actualSource }

def syntheticForceRecord : Records.RawRecord where
  version := 1
  domain := .symbolicRow
  sourceIdentifier := "crossedModel-normalized-unit-source"
  protocolIdentifier := "R5-synthetic-force-control"
  failedProtocol := false
  confidenceFailure := 1 / 20
  errorModel := .simultaneous
  fieldFailure := fun _ => 1 / 140
  force := some ⟨1, 1⟩
  negativity := none
  branches := none
  spectrum := none
  mechanismEvidence := ⟨some false, some true, some true⟩
  comparator := .gpt
  trustedInstruments := true
  freeChoices := true
  localizedEvents := true
  sameMediator := true

def relabeledSyntheticAudit : PhysicalRealizationAudit where
  raw := relabelPhysical syntheticForceRecord
  normalizedModelOnly := true
  independentLabCalibration := False
  sourceIdentityVerified := SameSourceIdentity crossedModel.force exchangedSource 1 1

/-- Control 16: Relabeling any synthetic record as `.actualSource` leaves
`Records.classify` and `Records.Encloses` invariant, fails `RealizationAdmissible`,
fails force enclosure on the exchanged physical source (`forceSignal = 1/2`),
and leaves the baseline Stage-4 no-question-settlement theorem completely intact. -/
theorem synthetic_relabeled_physical_fails_realization :
    (∀ (d : Records.RawRecord) (m : Model),
      Records.classify (relabelPhysical d) = Records.classify d ∧
      (Records.Encloses (relabelPhysical d) m ↔ Records.Encloses d m)) ∧
    relabeledSyntheticAudit.raw.domain = .actualSource ∧
    ¬ RealizationAdmissible relabeledSyntheticAudit ∧
    Records.Encloses (relabelPhysical syntheticForceRecord) crossedModel ∧
    ¬ Records.Encloses (relabelPhysical syntheticForceRecord) exchangedModel ∧
    (∀ (i : Verdict.Adequacy.ProtocolId) (ω : (Verdict.Adequacy.protocolOf i).Outcome),
      ((Verdict.Adequacy.protocolOf i).raw ω).domain ≠ .actualSource) ∧
    (∀ (r : Row) (ell : Label), semantics.report r ≠ .conclusive ell) := by
  refine ⟨fun d m => ⟨rfl, Iff.rfl⟩, rfl, ?_, ?_, ?_,
    Stage4Gate.stage4_no_question_settlement_on_frozen_table.2.1,
    Stage4Gate.stage4_no_question_settlement_on_frozen_table.1⟩
  · intro hadm
    exact Bool.noConfusion hadm.2.1
  · refine ⟨?_, trivial, trivial, trivial⟩
    change ((1 : ℚ) : ℝ) ≤ forceSignal crossedModel ∧ forceSignal crossedModel ≤ ((1 : ℚ) : ℝ)
    rw [crossedModel_buffered_return.2.2.2.1]
    norm_num
  · intro henc
    have hf := henc.1
    change ((1 : ℚ) : ℝ) ≤ forceSignal exchangedModel ∧ forceSignal exchangedModel ≤ ((1 : ℚ) : ℝ) at hf
    rw [exchanged_source_applicability_failure.2.2.2.2.1] at hf
    norm_num at hf

end SixBirdsQGGR.Completion.Ext
