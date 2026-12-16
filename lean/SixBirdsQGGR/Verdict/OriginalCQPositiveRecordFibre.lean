import SixBirdsQGGR.Verdict.ActualObservationCertificateReturn
import SixBirdsQGGR.Verdict.OriginalNoiseCoverage
import SixBirdsQGGR.Verdict.OriginalZeroResponse

/-! On the original positive-force, negative GIE, negative order,
positive tested-spectrum row, the raw observation map does not distinguish
the lawful classical model from the lawful nonclassical model. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

namespace SixBirdsQGGR.Verdict.OriginalCQPositiveRecordFibre
open ConcreteSemantics

/-- The two representatives agree on every raw numerical enclosure and
mechanism audit, even before thresholding or masking. -/
theorem raw_evidence_equiv (d : Records.RawRecord) :
    (Records.Encloses d OriginalNoiseAlternative.model ↔
      Records.Encloses d OriginalZeroResponse.model) ∧
    (Records.MechanismCovers d.mechanismEvidence OriginalNoiseAlternative.model ↔
      Records.MechanismCovers d.mechanismEvidence OriginalZeroResponse.model) := by
  have mass (z : Process.Qubit) :
      bellMass OriginalNoiseAlternative.model OriginalNoiseAlternative.model.point z = 1/2 :=
    OriginalClassicalMediator.actual_bell_mass z
  have score (z : Process.Qubit) :
      bellScore OriginalNoiseAlternative.model OriginalNoiseAlternative.model.point z = 0 :=
    OriginalClassicalMediator.actual_bell_score z
  have zeroMass (z : Process.Qubit) :
      bellMass OriginalZeroResponse.model OriginalZeroResponse.model.point z = 1/2 :=
    OriginalZeroResponse.actual_bell_mass z
  have zeroScore (z : Process.Qubit) :
      bellScore OriginalZeroResponse.model OriginalZeroResponse.model.point z = 0 :=
    OriginalZeroResponse.actual_bell_score z
  have temporal :
      Records.temporalCovers d.branches OriginalNoiseAlternative.model ↔
        Records.temporalCovers d.branches OriginalZeroResponse.model := by
    unfold Records.temporalCovers
    cases d.branches <;> simp only [mass, score, zeroMass, zeroScore]
  have spectral : OriginalNoiseAlternative.model.spectral = OriginalZeroResponse.model.spectral :=
    rfl
  constructor
  · unfold Records.Encloses
    rw [OriginalNoiseAlternative.actual_force, OriginalZeroResponse.actual_force,
      OriginalNoiseAlternative.actual_GIE, OriginalZeroResponse.actual_GIE, temporal, spectral]
  · have classicalDirect : OriginalNoiseAlternative.model.core.direct = none := rfl
    have quantumDirect : OriginalZeroResponse.model.core.direct = none := rfl
    have classicalSeparated : Mediation.Classification.SeparableMatrix
        OriginalNoiseAlternative.model.point.matter.matrix :=
      Mediation.Classification.productInput_separable
    have quantumSeparated : Mediation.Classification.SeparableMatrix
        OriginalZeroResponse.model.point.matter.matrix := OriginalNullWitness.actual_point_separable
    unfold Records.MechanismCovers
    cases h : d.mechanismEvidence.directEdge with
    | none => simp [classicalSeparated, quantumSeparated]
    | some edge =>
      cases edge <;> simp [classicalDirect, quantumDirect, classicalSeparated, quantumSeparated]

/-- In the very same audited record, the opposite GPT status persists against
the independently lawful classical witness. An actual uncovered model also
survives, as does the original ordered unclassified report. -/
theorem classified_record_collision (d : Records.RawRecord) (kappa : Comparator)
    (classified : Records.classify d = .valid (OriginalNoiseAlternative.row kappa))
    (encloses : Records.Encloses d OriginalNoiseAlternative.model)
    (mechanism : Records.MechanismCovers d.mechanismEvidence OriginalNoiseAlternative.model) :
    Records.classify d = .valid (OriginalNoiseAlternative.row kappa) ∧
    (classicality .gpt OriginalNoiseAlternative.model ∧
      LawfulCompatible (OriginalNoiseAlternative.row kappa) OriginalNoiseAlternative.model ∧
      GuardLaw (OriginalNoiseAlternative.row kappa) OriginalNoiseAlternative.model) ∧
    (Records.Encloses d OriginalZeroResponse.model ∧
      Records.MechanismCovers d.mechanismEvidence OriginalZeroResponse.model ∧
      LawfulCompatible (OriginalNoiseAlternative.row kappa) OriginalZeroResponse.model ∧
      GuardLaw (OriginalNoiseAlternative.row kappa) OriginalZeroResponse.model ∧
      ¬classicality .gpt OriginalZeroResponse.model) ∧
    (Records.Encloses d OriginalNoiseCoverage.unclassifiedModel ∧
      Records.MechanismCovers d.mechanismEvidence OriginalNoiseCoverage.unclassifiedModel ∧
      OriginalNoiseCoverage.unclassifiedModel ∈ B (OriginalNoiseAlternative.row kappa) ∧
      ∀ label, ¬certificate (OriginalNoiseAlternative.row kappa) label
        OriginalNoiseCoverage.unclassifiedModel) ∧
    semantics.report (OriginalNoiseAlternative.row kappa) = .undetermined .unclassifiedModel := by
  have same := raw_evidence_equiv d
  have erased :=
    ActualObservationCertificateReturn.erasure_preserves_raw_evidence d OriginalNoiseAlternative.model
  exact ⟨classified,
    ⟨OriginalNoiseAlternative.actual_classicality, OriginalNoiseCoverage.actual_lawful_compatible kappa,
      OriginalNoiseAlternative.actual_guard kappa⟩,
    ⟨same.1.mp encloses, same.2.mp mechanism, OriginalZeroResponse.actual_lawful_compatible kappa,
      OriginalZeroResponse.actual_guard kappa, OriginalZeroResponse.actual_not_GPT⟩,
    ⟨erased.1.mpr encloses, erased.2.mpr mechanism, OriginalNoiseCoverage.actual_unclassified kappa⟩,
    OriginalNoiseCoverage.actual_report_unclassified kappa⟩

/-- Restricting the candidate family to one raw record and its intervention
audit does not recover a positive separating gap. -/
theorem raw_record_no_uniform_gap (d : Records.RawRecord) (kappa : Comparator)
    (encloses : Records.Encloses d OriginalNoiseAlternative.model)
    (mechanism : Records.MechanismCovers d.mechanismEvidence OriginalNoiseAlternative.model)
    (upper : ℝ) (nonnegative : 0 ≤ upper) :
    ¬∃ gap : ℝ, 0 < gap ∧ ∀ m : Model,
      refinementFamily.Within m → LawfulCompatible (OriginalNoiseAlternative.row kappa) m →
      ¬classicality .gpt m → Records.Encloses d m →
      Records.MechanismCovers d.mechanismEvidence m → upper + gap ≤ entanglementSignal m := by
  rintro ⟨gap, positive, separates⟩
  have same := raw_evidence_equiv d
  have impossible := separates OriginalZeroResponse.model
    OriginalZeroResponse.actual_within_original_family
    (OriginalZeroResponse.actual_lawful_compatible kappa) OriginalZeroResponse.actual_not_GPT
    (same.1.mp encloses) (same.2.mp mechanism)
  rw [OriginalZeroResponse.actual_GIE] at impossible
  linarith

/-- An exact raw record for the witness pair, with symbolic provenance. -/
def symbolicRecord (kappa : Comparator) : Records.RawRecord where
  version := 1
  domain := .symbolicRow
  sourceIdentifier := "original CQ-positive other-noise control"
  protocolIdentifier := "force, negativity, two CHSH branches and tested spectrum"
  failedProtocol := false
  confidenceFailure := 1/20
  errorModel := .simultaneous
  fieldFailure := fun _ => 0
  force := some ⟨1,1⟩
  negativity := some ⟨0,0⟩
  branches := some (fun _ => ⟨⟨1/2,1/2⟩,⟨0,0⟩⟩)
  spectrum := some ⟨3/100000000,3/100000000⟩
  mechanismEvidence := ⟨some false, some true, some true⟩
  comparator := kappa
  trustedInstruments := true
  freeChoices := true
  localizedEvents := true
  sameMediator := true

theorem symbolic_record_witness (kappa : Comparator) :
    Records.classify (symbolicRecord kappa) = .valid (OriginalNoiseAlternative.row kappa) ∧
    Records.Encloses (symbolicRecord kappa) OriginalNoiseAlternative.model ∧
    Records.MechanismCovers (symbolicRecord kappa).mechanismEvidence OriginalNoiseAlternative.model := by
  have confidence : Records.confidenceWellFormed (symbolicRecord kappa) := by
    norm_num [Records.confidenceWellFormed, symbolicRecord]
  have intervals : Records.intervalsWellFormed (symbolicRecord kappa) := by
    norm_num [Records.intervalsWellFormed, symbolicRecord, Records.optionWellFormed,
      Records.Interval.WellFormed, Fin.forall_fin_two]
  have valid : Records.invalidReason (symbolicRecord kappa) = none := by
    have version : (symbolicRecord kappa).version = 1 := rfl
    have failed : (symbolicRecord kappa).failedProtocol = false := rfl
    simp [Records.invalidReason, version, failed, confidence, intervals]
  have readyModel : Records.ErrorModel.simultaneous ≠ Records.ErrorModel.unvalidated := by decide
  have row : Records.rowOf (symbolicRecord kappa) = OriginalNoiseAlternative.row kappa := by
    norm_num [Records.rowOf, symbolicRecord, Records.ready, Records.temporalReady, readyModel,
      Records.mechanism, Records.scalar, Records.temporal, Records.temporalPositive,
      Records.temporalNegative, OriginalNoiseAlternative.row, Fin.forall_fin_two, Fin.exists_fin_two]
  refine ⟨by simp only [Records.classify, valid, row], ⟨?_, ?_, ?_, ?_⟩,
    ⟨rfl, fun _ => Mediation.Classification.productInput_separable⟩⟩
  · change (⟨1,1⟩ : Records.Interval).Covers (forceSignal OriginalNoiseAlternative.model)
    rw [OriginalNoiseAlternative.actual_force]
    norm_num [Records.Interval.Covers]
  · change (⟨0,0⟩ : Records.Interval).Covers (entanglementSignal OriginalNoiseAlternative.model)
    rw [OriginalNoiseAlternative.actual_GIE]
    norm_num [Records.Interval.Covers]
  · intro z
    change (⟨1/2,1/2⟩ : Records.Interval).Covers
        (bellMass OriginalClassicalMediator.model OriginalClassicalMediator.point z) ∧
      (⟨0,0⟩ : Records.Interval).Covers
        |bellScore OriginalClassicalMediator.model OriginalClassicalMediator.point z|
    rw [OriginalClassicalMediator.actual_bell_mass, OriginalClassicalMediator.actual_bell_score]
    norm_num [Records.Interval.Covers]
  · change (⟨3/100000000,3/100000000⟩ : Records.Interval).Covers
      (predictedPSD OriginalNoiseAlternative.Noise.spectral HybridSpectralTest.testedFrequency)
    rw [OriginalNoiseAlternative.Noise.tested_signal]
    norm_num [Records.Interval.Covers]

#print axioms raw_evidence_equiv
#print axioms classified_record_collision
#print axioms raw_record_no_uniform_gap
#print axioms symbolic_record_witness

end SixBirdsQGGR.Verdict.OriginalCQPositiveRecordFibre
end
