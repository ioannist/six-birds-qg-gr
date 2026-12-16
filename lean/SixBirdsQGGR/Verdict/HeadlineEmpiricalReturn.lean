import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.Records
import SixBirdsQGGR.Verdict.OriginalDisjointCoverage

/-! SOURCE DELIVERY ONLY: ROOT owns compilation and axiom qualification.
Original V2.V.ADEQUACY, proposal 6.1--6.4. One literal symbolic record
encloses the accepted SAME-M TO+ JOIN and the actual disjoint-order uncovered
alternative. A required temporal audit is erased on IDENTICAL branch data.
No confidence metadata or reported audit bit is interpreted as calibration.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped Classical

namespace SixBirdsQGGR.Verdict.HeadlineEmpiricalReturn
open ConcreteSemantics

abbrev headlineRow : Row := OriginalDisjointControl.row .gpt
def erasedRow : Row := ⟨.pos, .seqAGBG, .pos, .unknown, .unknown, .gpt⟩

/-- Rational enclosure of the actual two branch values, including the
irrational CHSH value. The second branch is measured, not discarded. -/
def branchData : Records.Temporal := fun z =>
  ⟨⟨1/2, 1/2⟩, if z = 0 then ⟨14/5, 3⟩ else ⟨0, 0⟩⟩

/-- Symbolic reference data only. `sameMediator = true` is a reported audit
flag used by the decoder; its truth as a physical identification is not a
consequence of enclosure, decoding, or the observed Bell violation. -/
def commonRecord : Records.RawRecord where
  version := 1
  domain := .symbolicRow
  sourceIdentifier := "accepted same-M TO+ and disjoint-order control"
  protocolIdentifier := "force, negativity and both temporal CHSH branches"
  failedProtocol := false
  confidenceFailure := 1/20
  errorModel := .simultaneous
  fieldFailure := fun _ => 0
  force := some ⟨1, 1⟩
  negativity := some ⟨1/2, 1/2⟩
  branches := some branchData
  spectrum := none
  mechanismEvidence := ⟨some false, some true, some true⟩
  comparator := .gpt
  trustedInstruments := true
  freeChoices := true
  localizedEvents := true
  sameMediator := true

def erasedRecord : Records.RawRecord := {commonRecord with sameMediator := false}

private theorem common_valid_reason : Records.invalidReason commonRecord = none := by
  have confidence : Records.confidenceWellFormed commonRecord := by
    norm_num [Records.confidenceWellFormed, commonRecord]
  have intervals : Records.intervalsWellFormed commonRecord := by
    norm_num [Records.intervalsWellFormed, commonRecord, branchData, Records.optionWellFormed,
      Records.Interval.WellFormed, Fin.forall_fin_two]
  have version : commonRecord.version = 1 := rfl
  have failed : commonRecord.failedProtocol = false := rfl
  simp [Records.invalidReason, version, failed, confidence, intervals]

private theorem ready_model : Records.ErrorModel.simultaneous ≠ Records.ErrorModel.unvalidated := by
  decide

theorem common_record_classifies :
    Records.classify commonRecord = .valid headlineRow := by
  have row : Records.rowOf commonRecord = headlineRow := by
    norm_num [Records.rowOf, commonRecord, branchData, Records.ready, Records.temporalReady,
      ready_model, Records.mechanism, Records.scalar, Records.temporal, Records.temporalPositive,
      Records.temporalNegative, OriginalDisjointControl.row, Fin.forall_fin_two, Fin.exists_fin_two]
  simp only [Records.classify, common_valid_reason, row]

theorem erased_record_classifies :
    Records.classify erasedRecord = .valid erasedRow := by
  have valid : Records.invalidReason erasedRecord = none := common_valid_reason
  have row : Records.rowOf erasedRecord = erasedRow := by
    norm_num [Records.rowOf, erasedRecord, commonRecord, Records.ready, Records.temporalReady,
      ready_model, Records.mechanism, Records.scalar, Records.temporal, erasedRow]
  simp only [Records.classify, valid, row]

theorem audit_erasure_preserves_numerical_data :
    erasedRecord.force = commonRecord.force ∧
    erasedRecord.negativity = commonRecord.negativity ∧
    erasedRecord.branches = commonRecord.branches ∧
    erasedRecord.spectrum = commonRecord.spectrum ∧
    erasedRecord.mechanismEvidence = commonRecord.mechanismEvidence ∧
    erasedRecord.sameMediator = false ∧ commonRecord.sameMediator = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rational_branch_enclosure (z : Fin 2) :
    (branchData z).mass.Covers (1/2) ∧
    (branchData z).absCHSH.Covers |if z = 0 then -2*Real.sqrt 2 else 0| := by
  constructor
  · norm_num [branchData, Records.Interval.Covers]
  · fin_cases z
    · change (⟨14/5,3⟩ : Records.Interval).Covers |-2*Real.sqrt 2|
      have hs : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
      have hp := Real.sqrt_nonneg (2 : ℝ)
      have hn : -2*Real.sqrt 2 ≤ 0 := by linarith
      have hlo : (14/5 : ℝ) ≤ 2*Real.sqrt 2 := by
        by_contra! h
        have hprod : 0 < ((14/5 : ℝ) - 2*Real.sqrt 2)*((14/5 : ℝ) + 2*Real.sqrt 2) :=
          mul_pos (by linarith) (by linarith)
        nlinarith only [hs,hprod]
      have hhi : 2*Real.sqrt 2 ≤ 3 := by
        by_contra! h
        have hprod : 0 < (2*Real.sqrt 2-3)*(2*Real.sqrt 2+3) :=
          mul_pos (by linarith) (by linarith)
        nlinarith only [hs,hprod]
      simpa [Records.Interval.Covers, abs_of_nonpos hn, abs_of_nonneg hp, Rat.cast_div]
        using And.intro hlo hhi
    · norm_num [branchData, Records.Interval.Covers]

theorem common_record_encloses_join :
    Records.Encloses commonRecord OriginalTOPlusCore.model := by
  refine ⟨?_, ?_, ?_, trivial⟩
  · change (⟨1,1⟩ : Records.Interval).Covers (forceSignal OriginalTOPlusCore.model)
    rw [OriginalTOPlusCore.force_signal]
    norm_num [Records.Interval.Covers]
  · change (⟨1/2,1/2⟩ : Records.Interval).Covers (entanglementSignal OriginalTOPlusCore.model)
    rw [OriginalTOPlusCore.entanglement_signal]
    norm_num [Records.Interval.Covers]
  · change ∀ z, (branchData z).mass.Covers
      (bellMass OriginalTOPlusCore.model OriginalTOPlusCore.model.point z) ∧
      (branchData z).absCHSH.Covers
        |bellScore OriginalTOPlusCore.model OriginalTOPlusCore.model.point z|
    intro z
    rw [OriginalTOPlusCore.actual_bell_mass, OriginalTOPlusCore.actual_bell_score]
    exact rational_branch_enclosure z

theorem common_record_encloses_disjoint :
    Records.Encloses commonRecord OriginalDisjointControl.model := by
  refine ⟨?_, ?_, ?_, trivial⟩
  · change (⟨1,1⟩ : Records.Interval).Covers (forceSignal OriginalDisjointControl.model)
    rw [OriginalDisjointControl.actual_force]
    norm_num [Records.Interval.Covers]
  · change (⟨1/2,1/2⟩ : Records.Interval).Covers (entanglementSignal OriginalDisjointControl.model)
    rw [OriginalDisjointControl.actual_GIE]
    norm_num [Records.Interval.Covers]
  · change ∀ z, (branchData z).mass.Covers
      (bellMass OriginalDisjointControl.model OriginalDisjointControl.model.point z) ∧
      (branchData z).absCHSH.Covers
        |bellScore OriginalDisjointControl.model OriginalDisjointControl.model.point z|
    intro z
    change (branchData z).mass.Covers
      (bellMass OriginalDisjointControl.model OriginalDisjointControl.point z) ∧
      (branchData z).absCHSH.Covers
        |bellScore OriginalDisjointControl.model OriginalDisjointControl.point z|
    rw [OriginalDisjointControl.actual_bell_mass, OriginalDisjointControl.actual_bell_score]
    exact rational_branch_enclosure z

theorem common_record_mechanism_join :
    Records.MechanismCovers commonRecord.mechanismEvidence OriginalTOPlusCore.model := by
  exact ⟨rfl, fun _ => Mediation.Classification.productInput_separable⟩

theorem common_record_mechanism_disjoint :
    Records.MechanismCovers commonRecord.mechanismEvidence OriginalDisjointControl.model := by
  exact ⟨rfl, fun _ => Mediation.Classification.productInput_separable⟩

theorem classified_headline_observations :
    ObsCompatible OriginalTOPlusCore.model headlineRow ∧
    ObsCompatible OriginalDisjointControl.model headlineRow := by
  exact ⟨Records.classified_observation_return commonRecord _ _ common_record_classifies
      common_record_encloses_join,
    Records.classified_observation_return commonRecord _ _ common_record_classifies
      common_record_encloses_disjoint⟩

/-- Existing source/mechanism/admission proofs and original row report are
consumed unchanged; decoded observations do not manufacture a JOIN bridge. -/
theorem actual_headline_record_return :
    Records.classify commonRecord = .valid headlineRow ∧
    (Records.Encloses commonRecord OriginalTOPlusCore.model ∧
      Records.MechanismCovers commonRecord.mechanismEvidence OriginalTOPlusCore.model ∧
      OriginalTOPlusCore.model ∈ B headlineRow ∧
      certificate headlineRow .join OriginalTOPlusCore.model) ∧
    (Records.Encloses commonRecord OriginalDisjointControl.model ∧
      Records.MechanismCovers commonRecord.mechanismEvidence OriginalDisjointControl.model ∧
      OriginalDisjointControl.model ∈ B headlineRow ∧
      ∀ ell, ¬ certificate headlineRow ell OriginalDisjointControl.model) ∧
    semantics.report headlineRow = .undetermined .unclassifiedModel := by
  exact ⟨common_record_classifies,
    ⟨common_record_encloses_join, common_record_mechanism_join,
      OriginalTOPlusCore.actual_compatible, OriginalTOPlusCore.JoinReturn.actual_JoinPredicate⟩,
    ⟨common_record_encloses_disjoint, common_record_mechanism_disjoint,
      OriginalDisjointControl.actual_compatible .gpt,
      OriginalDisjointCoverage.all_labels_fail .gpt⟩,
    OriginalDisjointCoverage.actual_report_unclassified .gpt⟩

/-- The IDENTICAL literal record and compatible source laws do not establish
the maintained physical identification of the order control with native M. -/
theorem reported_temporal_audit_does_not_prove_same_system :
    commonRecord.sameMediator = true ∧
    Records.Encloses commonRecord OriginalDisjointControl.model ∧
    Records.MechanismCovers commonRecord.mechanismEvidence OriginalDisjointControl.model ∧
    OriginalDisjointControl.model ∈ B headlineRow ∧
    ¬ SharedWordLaw OriginalDisjointControl.model :=
  ⟨rfl, common_record_encloses_disjoint, common_record_mechanism_disjoint,
    OriginalDisjointControl.actual_compatible .gpt,
    OriginalDisjointControl.no_frozen_same_system_adapter⟩

theorem audit_erasure_preserves_enclosure (m : Model) :
    (Records.Encloses erasedRecord m ↔ Records.Encloses commonRecord m) ∧
    (Records.MechanismCovers erasedRecord.mechanismEvidence m ↔
      Records.MechanismCovers commonRecord.mechanismEvidence m) :=
  ⟨Iff.rfl, Iff.rfl⟩

theorem erased_record_observations :
    ObsCompatible OriginalTOPlusCore.model erasedRow ∧
    ObsCompatible OriginalDisjointControl.model erasedRow := by
  exact ⟨Records.classified_observation_return erasedRecord _ _ erased_record_classifies
      ((audit_erasure_preserves_enclosure _).1.mpr common_record_encloses_join),
    Records.classified_observation_return erasedRecord _ _ erased_record_classifies
      ((audit_erasure_preserves_enclosure _).1.mpr common_record_encloses_disjoint)⟩

/-- Only the known temporal coordinate is forgotten. The original carrier,
mechanism, admission, Newton law, generators and all scalar observations stay. -/
theorem erase_temporal_compatibility (m : Model) (h : m ∈ B headlineRow) :
    m ∈ B erasedRow := by
  rcases h with ⟨hadmit, hsource, hobs⟩
  refine ⟨hadmit, ?_, hobs.1, hobs.2.1, trivial, hobs.2.2.2⟩
  exact ⟨hsource.1, hsource.2.1, hsource.2.2.1,
    fun h => (h rfl).elim, hsource.2.2.2.2⟩

theorem erased_missing_relevant : MissingRelevant erasedRow := by
  exact Or.inr (Or.inr (Or.inl ⟨⟨rfl, rfl⟩, rfl⟩))

/-- Missingness alone blocks all conclusive labels: NO coverage premise. -/
theorem erased_no_conclusive (ell : Label) :
    semantics.report erasedRow ≠ .conclusive ell := by
  intro h
  have hp := (semantics.report_eq_iff erasedRow _).mp h
  exact hp.2.2.2.2.1 erased_missing_relevant

theorem erased_no_foreclosure : ¬ ForeclosurePredicate erasedRow := by
  intro h
  exact refinementFamily.lawful_witness_refutes_obstruction OriginalTOPlusCore.model
    OriginalTOPlusCore.actual_within_original_family
    ⟨erase_temporal_compatibility _ OriginalTOPlusCore.actual_compatible,
      OriginalTOPlusCore.JoinReturn.package, OriginalTOPlusCore.JoinReturn.actual_BaseLawful⟩ h.1

theorem erased_disjoint_all_labels_fail (ell : Label) :
    ¬ certificate erasedRow ell OriginalDisjointControl.model := by
  cases ell with
  | shadowQ => exact OriginalDisjointCoverage.no_ShadowQ
  | shadowG => exact OriginalDisjointCoverage.no_ShadowG
  | join => exact OriginalDisjointControl.actual_not_JOIN
  | foreclosure => exact erased_no_foreclosure

theorem erased_not_covered : ¬ semantics.Covered erasedRow := by
  intro h
  obtain ⟨ell, hell⟩ := h OriginalDisjointControl.model
    (erase_temporal_compatibility _ (OriginalDisjointControl.actual_compatible .gpt))
  exact erased_disjoint_all_labels_fail ell hell

theorem erased_no_null_compatible : ¬ semantics.NullCompatible erasedRow := by
  rintro ⟨_, m, hm, hnull⟩
  have hn : NewtonSourceLaw m.force := hm.2.1.2.1
  have hf : (1/40 : ℝ)+1/1000 < forceSignal m := hm.2.2.1
  rw [OriginalDisjointCoverage.zero_coupling_force m hn hnull.1] at hf
  norm_num at hf

/-- Actual priority: coverage fails BEFORE missingObservation. The temporal
erasure is still a true secondary diagnostic on this SAME numerical record. -/
theorem erased_actual_report_and_secondary :
    semantics.report erasedRow = .undetermined .unclassifiedModel ∧
    semantics.SecondaryFlag erasedRow .missingObservation := by
  constructor
  · apply (semantics.report_eq_iff erasedRow _).mpr
    exact ⟨⟨OriginalDisjointControl.model,
      erase_temporal_compatibility _ (OriginalDisjointControl.actual_compatible .gpt)⟩,
      erased_no_null_compatible, erased_not_covered⟩
  · exact erased_missing_relevant

end SixBirdsQGGR.Verdict.HeadlineEmpiricalReturn
end

#print axioms SixBirdsQGGR.Verdict.HeadlineEmpiricalReturn.common_record_classifies
#print axioms SixBirdsQGGR.Verdict.HeadlineEmpiricalReturn.erased_record_classifies
#print axioms SixBirdsQGGR.Verdict.HeadlineEmpiricalReturn.rational_branch_enclosure
#print axioms SixBirdsQGGR.Verdict.HeadlineEmpiricalReturn.actual_headline_record_return
#print axioms SixBirdsQGGR.Verdict.HeadlineEmpiricalReturn.reported_temporal_audit_does_not_prove_same_system
#print axioms SixBirdsQGGR.Verdict.HeadlineEmpiricalReturn.erased_record_observations
#print axioms SixBirdsQGGR.Verdict.HeadlineEmpiricalReturn.erased_no_conclusive
#print axioms SixBirdsQGGR.Verdict.HeadlineEmpiricalReturn.erased_actual_report_and_secondary
