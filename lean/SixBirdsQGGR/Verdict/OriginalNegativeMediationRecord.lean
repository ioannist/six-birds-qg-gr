import SixBirdsQGGR.Verdict.OriginalWeakPhase
import SixBirdsQGGR.Verdict.Records

/-! The literal all-negative record for the original null and weak-phase models.
The rational enclosures are exact symbolic data. Reported audits and confidence
metadata do not establish experimental calibration. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped Classical

namespace SixBirdsQGGR.Verdict.OriginalNegativeMediationRecord
open ConcreteSemantics

def branchData : Records.Temporal := fun _ => ⟨⟨1/2, 1/2⟩, ⟨0, 0⟩⟩

def commonRecord (κ : Comparator) : Records.RawRecord where
  version := 1
  domain := .symbolicRow
  sourceIdentifier := "original null and weak phase"
  protocolIdentifier := "all-negative force, negativity, temporal and spectrum bounds"
  failedProtocol := false
  confidenceFailure := 1/20
  errorModel := .simultaneous
  fieldFailure := fun _ => 0
  force := some ⟨0, 1/50⟩
  negativity := some ⟨0, 1/200⟩
  branches := some branchData
  spectrum := some ⟨0, 0⟩
  mechanismEvidence := ⟨some false, some true, some true⟩
  comparator := κ
  trustedInstruments := true
  freeChoices := true
  localizedEvents := true
  sameMediator := true

private theorem common_valid_reason (κ : Comparator) :
    Records.invalidReason (commonRecord κ) = none := by
  have confidence : Records.confidenceWellFormed (commonRecord κ) := by
    norm_num [Records.confidenceWellFormed, commonRecord]
  have intervals : Records.intervalsWellFormed (commonRecord κ) := by
    norm_num [Records.intervalsWellFormed, commonRecord, branchData,
      Records.optionWellFormed, Records.Interval.WellFormed, Fin.forall_fin_two]
  have version : (commonRecord κ).version = 1 := rfl
  have failed : (commonRecord κ).failedProtocol = false := rfl
  simp [Records.invalidReason, version, failed, confidence, intervals]

theorem common_record_classifies (κ : Comparator) :
    Records.classify (commonRecord κ) = .valid (OriginalNullWitness.row κ) := by
  have ready_model : Records.ErrorModel.simultaneous ≠ Records.ErrorModel.unvalidated := by
    decide
  have row : Records.rowOf (commonRecord κ) = OriginalNullWitness.row κ := by
    norm_num [Records.rowOf, commonRecord, branchData, Records.ready, Records.temporalReady,
      ready_model, Records.mechanism, Records.scalar, Records.temporal, Records.temporalPositive,
      Records.temporalNegative, OriginalNullWitness.row, Fin.forall_fin_two, Fin.exists_fin_two]
  simp only [Records.classify, common_valid_reason, row]

theorem common_record_encloses_null (κ : Comparator) :
    Records.Encloses (commonRecord κ) OriginalNullWitness.model := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (⟨0, 1/50⟩ : Records.Interval).Covers (forceSignal OriginalNullWitness.model)
    rw [OriginalNullWitness.force_signal_zero]
    norm_num [Records.Interval.Covers]
  · change (⟨0, 1/200⟩ : Records.Interval).Covers (entanglementSignal OriginalNullWitness.model)
    rw [OriginalNullWitness.negativity_signal_zero]
    norm_num [Records.Interval.Covers]
  · change ∀ z, (branchData z).mass.Covers
      (bellMass OriginalNullWitness.model OriginalNullWitness.point z) ∧
      (branchData z).absCHSH.Covers |bellScore OriginalNullWitness.model OriginalNullWitness.point z|
    intro z
    rw [OriginalNullWitness.actual_bell_mass, OriginalNullWitness.actual_bell_score]
    norm_num [branchData, Records.Interval.Covers]
  · change (⟨0, 0⟩ : Records.Interval).Covers
      (predictedPSD OriginalNullWitness.spectral HybridSpectralTest.testedFrequency)
    rw [OriginalNullWitness.spectral_signal_zero]
    norm_num [Records.Interval.Covers]

theorem common_record_encloses_nonzero (κ : Comparator) :
    Records.Encloses (commonRecord κ) OriginalWeakPhase.model := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (⟨0, 1/50⟩ : Records.Interval).Covers (forceSignal OriginalWeakPhase.model)
    rw [OriginalWeakPhase.actual_force_signal]
    constructor
    · simpa only [Rat.cast_zero] using OriginalWeakPhase.coupling_pos.le
    · norm_num [OriginalWeakPhase.coupling]
      apply (div_le_iff₀ OriginalWeakPhase.root_pos).2
      linarith [OriginalWeakPhase.root_gt_100]
  · change (⟨0, 1/200⟩ : Records.Interval).Covers (entanglementSignal OriginalWeakPhase.model)
    constructor
    · simpa only [Rat.cast_zero] using OriginalWeakPhase.actual_weak_entanglement.le
    · rw [OriginalWeakPhase.actual_negativity]
      change (1 : ℝ) / (2 * OriginalWeakPhase.root) ≤ ((1/200 : ℚ) : ℝ)
      have upper_cast : ((1/200 : ℚ) : ℝ) = 1/200 := by norm_num
      rw [upper_cast]
      have denominator : 0 < 2 * OriginalWeakPhase.root :=
        mul_pos (by norm_num) OriginalWeakPhase.root_pos
      apply (div_le_iff₀ denominator).2
      linarith [OriginalWeakPhase.root_gt_100]
  · change ∀ z, (branchData z).mass.Covers
      (bellMass OriginalWeakPhase.model OriginalWeakPhase.point z) ∧
      (branchData z).absCHSH.Covers |bellScore OriginalWeakPhase.model OriginalWeakPhase.point z|
    intro z
    rw [OriginalWeakPhase.actual_bell_mass, OriginalWeakPhase.actual_bell_score]
    norm_num [branchData, Records.Interval.Covers]
  · change (⟨0, 0⟩ : Records.Interval).Covers
      (predictedPSD OriginalNullWitness.spectral HybridSpectralTest.testedFrequency)
    rw [OriginalNullWitness.spectral_signal_zero]
    norm_num [Records.Interval.Covers]

theorem common_record_observations (κ : Comparator) :
    ObsCompatible OriginalNullWitness.model (OriginalNullWitness.row κ) ∧
    ObsCompatible OriginalWeakPhase.model (OriginalNullWitness.row κ) :=
  ⟨Records.classified_observation_return _ _ _ (common_record_classifies κ)
      (common_record_encloses_null κ),
    Records.classified_observation_return _ _ _ (common_record_classifies κ)
      (common_record_encloses_nonzero κ)⟩

theorem common_record_coupling_split (κ : Comparator) :
    ∃ nullModel weakModel : Model,
      Records.Encloses (commonRecord κ) nullModel ∧ Records.Encloses (commonRecord κ) weakModel ∧
      nullModel ∈ B (OriginalNullWitness.row κ) ∧ weakModel ∈ B (OriginalNullWitness.row κ) ∧
      nullModel.force.coupling = 0 ∧ 0 < weakModel.force.coupling :=
  ⟨OriginalNullWitness.model, OriginalWeakPhase.model, common_record_encloses_null κ,
    common_record_encloses_nonzero κ, OriginalNullWitness.compatible_all_negative κ,
    OriginalWeakPhase.actual_compatible κ, OriginalNullWitness.actual_null_description.1,
    OriginalWeakPhase.coupling_pos⟩

theorem common_record_report_with_nonzero (κ : Comparator) :
    Records.classify (commonRecord κ) = .valid (OriginalNullWitness.row κ) ∧
    semantics.report (OriginalNullWitness.row κ) = .undetermined .noContact ∧
    Records.Encloses (commonRecord κ) OriginalWeakPhase.model ∧
    OriginalWeakPhase.model ∈ B (OriginalNullWitness.row κ) ∧
    OriginalWeakPhase.model.force.coupling ≠ 0 :=
  ⟨common_record_classifies κ, OriginalNullWitness.original_report_noContact κ,
    common_record_encloses_nonzero κ, OriginalWeakPhase.actual_compatible κ,
    OriginalWeakPhase.actual_nonzero_coupling⟩

end SixBirdsQGGR.Verdict.OriginalNegativeMediationRecord
