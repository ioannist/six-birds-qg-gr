import SixBirdsQGGR.Verdict.SharedShadowQHeadline
import SixBirdsQGGR.Verdict.HeadlineEmpiricalReturn
import SixBirdsQGGR.Verdict.OriginalCoverage

/-! One original symbolic raw record admits the two verified same-source
certificates and an unclassified alternative. Both Bell branches are retained. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace SixBirdsQGGR.Verdict.SharedShadowQRecord
open ConcreteSemantics Process
open SharedShadowQNative (model)

def branchData : Records.Temporal := fun z =>
  ⟨⟨1/2, 1/2⟩, if z = 0 then ⟨14/5, 3⟩ else ⟨0, 1/500⟩⟩

def commonRecord : Records.RawRecord := { HeadlineEmpiricalReturn.commonRecord with
  sourceIdentifier := "same-system headline JOIN and quantum shadow"
  negativity := some ⟨41/1682, 1/2⟩
  branches := some branchData }

theorem record_classifies : Records.classify commonRecord = .valid HeadlineEmpiricalReturn.headlineRow := by
  have confidence : Records.confidenceWellFormed commonRecord := by
    norm_num [Records.confidenceWellFormed, commonRecord, HeadlineEmpiricalReturn.commonRecord]
  have intervals : Records.intervalsWellFormed commonRecord := by
    norm_num [Records.intervalsWellFormed, commonRecord, HeadlineEmpiricalReturn.commonRecord,
      branchData, Records.optionWellFormed, Records.Interval.WellFormed, Fin.forall_fin_two]
  have version : commonRecord.version = 1 := rfl
  have failed : commonRecord.failedProtocol = false := rfl
  have valid : Records.invalidReason commonRecord = none := by
    simp [Records.invalidReason, version, failed, confidence, intervals]
  have ready : Records.ErrorModel.simultaneous ≠ Records.ErrorModel.unvalidated := by decide
  have row : Records.rowOf commonRecord = HeadlineEmpiricalReturn.headlineRow := by
    norm_num [Records.rowOf, commonRecord, HeadlineEmpiricalReturn.commonRecord, branchData,
      Records.ready, Records.temporalReady, ready, Records.mechanism, Records.scalar, Records.temporal,
      Records.temporalPositive, Records.temporalNegative, OriginalDisjointControl.row,
      Fin.forall_fin_two, Fin.exists_fin_two]
  simp only [Records.classify, valid, row]

theorem record_encloses_join : Records.Encloses commonRecord OriginalTOPlusCore.model := by
  have old := HeadlineEmpiricalReturn.common_record_encloses_join
  refine ⟨old.1, ?_, ?_, trivial⟩
  · change (⟨41/1682, 1/2⟩ : Records.Interval).Covers (entanglementSignal OriginalTOPlusCore.model)
    rw [OriginalTOPlusCore.entanglement_signal]
    norm_num [Records.Interval.Covers]
  · change ∀ z, (branchData z).mass.Covers (bellMass OriginalTOPlusCore.model OriginalTOPlusCore.model.point z) ∧
      (branchData z).absCHSH.Covers |bellScore OriginalTOPlusCore.model OriginalTOPlusCore.model.point z|
    intro z
    rw [OriginalTOPlusCore.actual_bell_mass, OriginalTOPlusCore.actual_bell_score]
    fin_cases z
    · exact HeadlineEmpiricalReturn.rational_branch_enclosure 0
    · norm_num [branchData, Records.Interval.Covers]

theorem record_encloses_shadow : Records.Encloses commonRecord model := by
  refine ⟨?_, ?_, ?_, trivial⟩
  · change (⟨1,1⟩ : Records.Interval).Covers (forceSignal model)
    rw [SharedShadowQSignals.actual_force_signal]
    norm_num [Records.Interval.Covers]
  · change (⟨41/1682,1/2⟩ : Records.Interval).Covers (entanglementSignal model)
    rw [SharedShadowQSignals.actual_entanglement_signal]
    norm_num [Records.Interval.Covers]
  · change ∀ z, (branchData z).mass.Covers (bellMass model model.point z) ∧
      (branchData z).absCHSH.Covers |bellScore model model.point z|
    intro z
    rw [SharedShadowQSignals.actual_bell_mass, SharedShadowQSignals.actual_bell_score]
    have hp := Real.sqrt_nonneg (2 : ℝ)
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hlo : (141/100 : ℝ) ≤ Real.sqrt 2 := by
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ (141/100 : ℝ) + Real.sqrt 2 by positivity)]
    have hhi : Real.sqrt 2 ≤ (3/2 : ℝ) := by
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ Real.sqrt 2 + (3/2 : ℝ) by positivity)]
    fin_cases z
    · change (⟨1/2, 1/2⟩ : Records.Interval).Covers (1/2) ∧
        (⟨14/5,3⟩ : Records.Interval).Covers |-1681 * Real.sqrt 2 / 841|
      rw [abs_of_nonpos (by linarith : -1681 * Real.sqrt 2 / 841 ≤ 0)]
      norm_num [Records.Interval.Covers]
      constructor <;> linarith
    · change (⟨1/2, 1/2⟩ : Records.Interval).Covers (1/2) ∧
        (⟨0,1/500⟩ : Records.Interval).Covers |-(Real.sqrt 2) / 841|
      rw [abs_of_nonpos (by linarith : -(Real.sqrt 2) / 841 ≤ 0)]
      norm_num [Records.Interval.Covers]
      constructor <;> linarith

theorem record_mechanism_shadow : Records.MechanismCovers commonRecord.mechanismEvidence model := by
  have h := (SharedShadowQHeadline.actual_source_hypotheses .gpt).1
  exact ⟨h.1, fun _ => h.2 rfl⟩

theorem record_admits_both_certificates :
    Records.classify commonRecord = .valid HeadlineEmpiricalReturn.headlineRow ∧
    (∃ m ∈ B HeadlineEmpiricalReturn.headlineRow,
      Records.Encloses commonRecord m ∧ Records.MechanismCovers commonRecord.mechanismEvidence m ∧
      SharedWordLaw m ∧ JoinPredicate m) ∧
    (∃ m ∈ B HeadlineEmpiricalReturn.headlineRow,
      Records.Encloses commonRecord m ∧ Records.MechanismCovers commonRecord.mechanismEvidence m ∧
      SharedWordLaw m ∧ ShadowQPredicate m) :=
  ⟨record_classifies,
    ⟨OriginalTOPlusCore.model, OriginalTOPlusCore.actual_compatible, record_encloses_join,
      HeadlineEmpiricalReturn.common_record_mechanism_join, OriginalTOPlusCore.actual_shared_temporal,
      OriginalTOPlusCore.JoinReturn.actual_JoinPredicate⟩,
    ⟨model, SharedShadowQHeadline.actual_compatible .gpt, record_encloses_shadow,
      record_mechanism_shadow, SharedShadowQNative.actual_shared_word, SharedShadowQCertificate.actual_shadowQ⟩⟩

theorem record_admits_unclassified : ∃ m ∈ B HeadlineEmpiricalReturn.headlineRow,
    Records.Encloses commonRecord m ∧ Records.MechanismCovers commonRecord.mechanismEvidence m ∧
    ∀ ell, ¬ certificate HeadlineEmpiricalReturn.headlineRow ell m :=
  OriginalCoverage.same_record_has_unclassified commonRecord _ model
    (SharedShadowQHeadline.actual_compatible .gpt) (OriginalDisjointCoverage.no_foreclosure .gpt)
    record_encloses_shadow record_mechanism_shadow

end SixBirdsQGGR.Verdict.SharedShadowQRecord
