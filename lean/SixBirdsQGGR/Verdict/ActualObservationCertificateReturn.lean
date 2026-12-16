import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.Records
import SixBirdsQGGR.Verdict.SemanticsClosure

/-! The original raw-record interface returns compatibility from the
independently audited source laws. On a conclusive row it returns the actual
certificate at every enclosed compatible model. The positive control uses
one common symbolic record for a JOIN and an uncovered alternative. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped Classical

namespace SixBirdsQGGR.Verdict.ActualObservationCertificateReturn
open ConcreteSemantics

/-- The numeric enclosure and mechanism audit both enter the original
compatible-model test. The remaining source and intervention laws are explicit. -/
theorem compatibility_of_classified_record (d : Records.RawRecord) (r : Row) (m : Model)
    (classified : Records.classify d = .valid r) (encloses : Records.Encloses d m)
    (mechanism : Records.MechanismCovers d.mechanismEvidence m) (admission : admitted r m)
    (newton : NewtonSourceLaw m.force) (generator : GeneratorLaw m)
    (timeLaw : temporalKnown r → ZychPrimitiveLaw m.temporal ∧ TemporalAttachmentLaw m ∧
      Mediation.Classification.SeparableMatrix m.point.matter.matrix)
    (spectralLaw : hybridKnown r → SpectralLaw m.spectral ∧ HybridCouplingLaw m) :
    m ∈ B r := by
  have decoded : Records.rowOf d = r := by
    unfold Records.classify at classified
    cases reason : Records.invalidReason d with
    | some reason => simp [reason] at classified
    | none => exact Records.Result.valid.inj (by simpa only [reason] using classified)
  have structureLaw : FrozenCarrier.structuralHypotheses r ⟨m.core, m.point⟩ := by
    rw [← decoded]
    exact Records.mechanism_return d.mechanismEvidence m mechanism
  exact ⟨admission, ⟨structureLaw, newton, generator, timeLaw, spectralLaw⟩,
    Records.classified_observation_return d m r classified encloses⟩

/-- With the original report's coverage, uniqueness and guards, the certificate
is earned for the particular enclosed model, not only for some model in the row. -/
theorem conclusive_certificate_of_classified_record (d : Records.RawRecord) (r : Row)
    (m : Model) (label : Label)
    (classified : Records.classify d = .valid r) (encloses : Records.Encloses d m)
    (mechanism : Records.MechanismCovers d.mechanismEvidence m) (admission : admitted r m)
    (newton : NewtonSourceLaw m.force) (generator : GeneratorLaw m)
    (timeLaw : temporalKnown r → ZychPrimitiveLaw m.temporal ∧ TemporalAttachmentLaw m ∧
      Mediation.Classification.SeparableMatrix m.point.matter.matrix)
    (spectralLaw : hybridKnown r → SpectralLaw m.spectral ∧ HybridCouplingLaw m)
    (reported : semantics.report r = .conclusive label) : certificate r label m ∧ GuardLaw r m := by
  have compatible := compatibility_of_classified_record d r m classified encloses mechanism
    admission newton generator timeLaw spectralLaw
  obtain ⟨_, _, covers, unique, _, checked⟩ := (semantics.report_eq_iff r _).mp reported
  obtain ⟨candidate, cert⟩ := covers m compatible
  have same := (unique candidate).mp ((existential_return r candidate).mpr ⟨m, compatible, cert⟩)
  refine ⟨same ▸ cert, ?_⟩
  by_contra absent
  exact checked (Or.inr ⟨m, compatible, absent⟩)

theorem erasure_preserves_raw_evidence (d : Records.RawRecord) (m : Model) :
    (Records.Encloses d (Closure.eraseMenu m) ↔ Records.Encloses d m) ∧
    (Records.MechanismCovers d.mechanismEvidence (Closure.eraseMenu m) ↔
      Records.MechanismCovers d.mechanismEvidence m) := by
  constructor
  · unfold Records.Encloses Records.temporalCovers
    cases d.branches <;> rfl
  · unfold Records.MechanismCovers
    cases d.mechanismEvidence.directEdge <;> rfl

/-- One exact symbolic record of the actual model values. Domain metadata is
symbolic. The physical enclosures and mechanism premises are checked below. -/
def symbolicPositiveRecord : Records.RawRecord where
  version := 1
  domain := .symbolicRow
  sourceIdentifier := "original positive TO-minus native bus"
  protocolIdentifier := "force, negativity, two CHSH branches and tested spectrum"
  failedProtocol := false
  confidenceFailure := 1/20
  errorModel := .simultaneous
  fieldFailure := fun _ => 0
  force := some ⟨1,1⟩
  negativity := some ⟨1/2,1/2⟩
  branches := some (fun z => ⟨if z = 0 then ⟨1,1⟩ else ⟨0,0⟩, ⟨0,0⟩⟩)
  spectrum := some ⟨0,0⟩
  mechanismEvidence := ⟨some false, some true, some true⟩
  comparator := .gpt
  trustedInstruments := true
  freeChoices := true
  localizedEvents := true
  sameMediator := true

theorem symbolic_record_classifies :
    Records.classify symbolicPositiveRecord = .valid PositivePackage.Physics.row := by
  have confidence : Records.confidenceWellFormed symbolicPositiveRecord := by
    norm_num [Records.confidenceWellFormed, symbolicPositiveRecord]
  have intervals : Records.intervalsWellFormed symbolicPositiveRecord := by
    norm_num [Records.intervalsWellFormed, symbolicPositiveRecord, Records.optionWellFormed,
      Records.Interval.WellFormed, Fin.forall_fin_two]
  have version : symbolicPositiveRecord.version = 1 := rfl
  have failed : symbolicPositiveRecord.failedProtocol = false := rfl
  have valid : Records.invalidReason symbolicPositiveRecord = none := by
    simp [Records.invalidReason, version, failed, confidence, intervals]
  have readyModel : Records.ErrorModel.simultaneous ≠ Records.ErrorModel.unvalidated := by
    decide
  have row : Records.rowOf symbolicPositiveRecord = PositivePackage.Physics.row := by
    norm_num [Records.rowOf, symbolicPositiveRecord, Records.ready, Records.temporalReady,
      readyModel, Records.mechanism, Records.scalar, Records.temporal, Records.temporalPositive,
      Records.temporalNegative, PositivePackage.Physics.row, Fin.forall_fin_two, Fin.exists_fin_two]
  simp only [Records.classify, valid, row]

theorem symbolic_record_encloses_join :
    Records.Encloses symbolicPositiveRecord PositivePackage.Frame.model := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (⟨1,1⟩ : Records.Interval).Covers (forceSignal PositivePackage.Physics.model)
    rw [PositivePackage.Physics.actual_force_signal]
    norm_num [Records.Interval.Covers]
  · change (⟨1/2,1/2⟩ : Records.Interval).Covers (entanglementSignal PositivePackage.Physics.model)
    rw [PositivePackage.Physics.actual_negativity]
    norm_num [Records.Interval.Covers]
  · intro z
    change ((if z = 0 then (⟨1,1⟩ : Records.Interval) else ⟨0,0⟩).Covers
      (bellMass PositivePackage.Physics.model PositivePackage.Physics.model.point z)) ∧
      (⟨0,0⟩ : Records.Interval).Covers
        |bellScore PositivePackage.Physics.model PositivePackage.Physics.model.point z|
    rw [PositivePackage.Physics.actual_bell_mass, PositivePackage.Physics.actual_bell_score]
    fin_cases z <;> norm_num [Records.Interval.Covers]
  · change (⟨0,0⟩ : Records.Interval).Covers (predictedPSD OriginalNullWitness.spectral 100)
    rw [OriginalNullWitness.spectral_signal_zero]
    norm_num [Records.Interval.Covers]

/-- The same complete record, with the original mechanism enclosure, reaches an
actual strict JOIN and an actual compatible model carrying no label. -/
theorem symbolic_record_does_not_decide_join :
    Records.classify symbolicPositiveRecord = .valid PositivePackage.Physics.row ∧
    (Records.Encloses symbolicPositiveRecord PositivePackage.Frame.model ∧
      Records.MechanismCovers symbolicPositiveRecord.mechanismEvidence PositivePackage.Frame.model ∧
      PositivePackage.Frame.model ∈ B PositivePackage.Physics.row ∧
      JoinPredicate PositivePackage.Frame.model) ∧
    (Records.Encloses symbolicPositiveRecord Closure.positiveUnclassified ∧
      Records.MechanismCovers symbolicPositiveRecord.mechanismEvidence Closure.positiveUnclassified ∧
      Closure.positiveUnclassified ∈ B PositivePackage.Physics.row ∧
      ∀ label, ¬ certificate PositivePackage.Physics.row label Closure.positiveUnclassified) := by
  have mechanism : Records.MechanismCovers symbolicPositiveRecord.mechanismEvidence
      PositivePackage.Frame.model := ⟨rfl, fun _ => Mediation.Classification.productInput_separable⟩
  have erased := erasure_preserves_raw_evidence symbolicPositiveRecord PositivePackage.Frame.model
  exact ⟨symbolic_record_classifies, ⟨symbolic_record_encloses_join, mechanism,
    PositivePackage.Core.actual_compatible, PositivePackage.Core.actual_JoinPredicate⟩,
    ⟨erased.1.mpr symbolic_record_encloses_join, erased.2.mpr mechanism,
      Closure.actual_compatible, Closure.actual_all_labels_fail⟩⟩

end SixBirdsQGGR.Verdict.ActualObservationCertificateReturn
end

#print axioms SixBirdsQGGR.Verdict.ActualObservationCertificateReturn.compatibility_of_classified_record
#print axioms SixBirdsQGGR.Verdict.ActualObservationCertificateReturn.conclusive_certificate_of_classified_record
#print axioms SixBirdsQGGR.Verdict.ActualObservationCertificateReturn.erasure_preserves_raw_evidence
#print axioms SixBirdsQGGR.Verdict.ActualObservationCertificateReturn.symbolic_record_classifies
#print axioms SixBirdsQGGR.Verdict.ActualObservationCertificateReturn.symbolic_record_encloses_join
#print axioms SixBirdsQGGR.Verdict.ActualObservationCertificateReturn.symbolic_record_does_not_decide_join
