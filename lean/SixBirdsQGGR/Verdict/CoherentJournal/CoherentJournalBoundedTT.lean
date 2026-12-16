import SixBirdsQGGR.Verdict.CoherentJournal.CoherentJournalAcquisitionCut

/-! The fixed, positive environmental parameter selection used by the
bounded TT source, applied to the same represented journal and row. -/
noncomputable section
set_option autoImplicit false

namespace SixBirdsQGGR.Verdict.CoherentJournal
open Process ConcreteSemantics

def positivePSDMargin : ℝ :=
  HybridSpectralTest.psdThreshold + HybridSpectralTest.relativeMargin * HybridSpectralTest.psdThreshold

private theorem positivePSDMargin_pos : 0 < positivePSDMargin := by
  norm_num [positivePSDMargin, HybridSpectralTest.psdThreshold,
    HybridSpectralTest.strainSensitivity, HybridSpectralTest.relativeMargin]

private def unitEnvironment : HybridSpectralTest.EnvironmentalParameters :=
  ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one⟩

/-- The direct component's coefficient at the fixed receiver frequency
for cutoff parameter one. The Planck parameter does not enter this term. -/
def directCoefficient100 : ℝ :=
  HybridSpectralTest.decoherencePSD unitEnvironment HybridSpectralTest.testedFrequency

private theorem directCoefficient100_pos : 0 < directCoefficient100 := by
  unfold directCoefficient100 HybridSpectralTest.decoherencePSD
    HybridSpectralTest.thresholdPower HybridSpectralTest.testedFrequency
  norm_num [unitEnvironment]
  positivity

/-- This is the choice in the existing screened receiver schedule, with
the original Newton coupling encoded by the positive Planck parameter. -/
def boundedTTParameters (mp : ℝ) (hmp : 0 < mp) : HybridSpectralTest.EnvironmentalParameters :=
  ⟨2 * positivePSDMargin / directCoefficient100, mp, 1,
    div_pos (mul_pos (by norm_num) positivePSDMargin_pos) directCoefficient100_pos,
    hmp, zero_lt_one⟩

def boundedTTSource (mp : ℝ) (hmp : 0 < mp) (mass length : ℝ)
    (forceD forceN : ℝ → ℝ → ℝ) (deviation : ℝ → ℝ → ℝ → ℝ) : SpectralSource :=
  ⟨.environmental (boundedTTParameters mp hmp), mass, length, 1, forceD, forceN, deviation⟩

private def symbolicRecord (force : Records.Interval) (psdUpper : ℚ) : Records.RawRecord where
  version := 1
  domain := .symbolicRow
  sourceIdentifier := "bounded TT environmental journal"
  protocolIdentifier := "fixed force, native negativity, and tested spectrum"
  failedProtocol := false
  confidenceFailure := 1/20
  errorModel := .simultaneous
  fieldFailure := fun _ => 0
  force := some force
  negativity := some ⟨0,0⟩
  branches := none
  spectrum := some ⟨2 * (1/(10:ℚ)^46 + 1/(10:ℚ)^48), psdUpper⟩
  mechanismEvidence := ⟨some false, none, none⟩
  comparator := .gpt
  trustedInstruments := false
  freeChoices := false
  localizedEvents := false
  sameMediator := false

private theorem direct_component (mp : ℝ) (hmp : 0 < mp) :
    HybridSpectralTest.decoherencePSD (boundedTTParameters mp hmp)
      HybridSpectralTest.testedFrequency = 2 * positivePSDMargin := by
  let p := boundedTTParameters mp hmp
  have hlinear : HybridSpectralTest.decoherencePSD p HybridSpectralTest.testedFrequency =
      p.d0 * directCoefficient100 := by
    unfold directCoefficient100 HybridSpectralTest.decoherencePSD
      HybridSpectralTest.thresholdPower HybridSpectralTest.testedFrequency
    have hp : p.mu = 1 := rfl
    rw [hp]
    norm_num [unitEnvironment]
    ring
  rw [hlinear]
  change (2 * positivePSDMargin / directCoefficient100) * directCoefficient100 =
    2 * positivePSDMargin
  exact div_mul_cancel₀ _ directCoefficient100_pos.ne'

section FixedSource
variable (mp : ℝ) (hmp : 0 < mp) (mass length : ℝ)
  (forceD forceN : ℝ → ℝ → ℝ) (deviation : ℝ → ℝ → ℝ → ℝ)

local notation "S" => boundedTTSource mp hmp mass length forceD forceN deviation
local notation "P" => boundedTTParameters mp hmp
local notation "omega" => HybridSpectralTest.testedFrequency

/-- The positive guard follows from the independently fixed direct term
and nonnegative named noise on the consumed band. -/
theorem boundedTT_named_margin (hs : SpectralLaw S) :
    2 * positivePSDMargin ≤ namedPSD S omega := by
  have hband : omega ∈ Set.Icc (90 : ℝ) 110 := by
    norm_num [HybridSpectralTest.testedFrequency]
  have hN := (hs.2.2.2.2.2.2 _ hband).2.2.2.2.2.2.2.2.1
  have hD : namedDecoherencePSD S omega = 2 * positivePSDMargin := direct_component mp hmp
  rw [namedPSD, hD]
  exact le_add_of_nonneg_right hN

variable (target : {v : Qubit → ℂ // Normalized v}) (temporal : TemporalSource)
  (sourceMass : ℝ)

local notation "M" => hybridModel target S temporal P sourceMass

/-- Compatibility, refinement membership, dual shadow support and the
ordered primary report for this source instance of the fixed journal. The
same model still witnesses zero intrinsic response outside GPT classicality. -/
theorem boundedTT_named_row (hmB : 0 < sourceMass) (hs : SpectralLaw S) :
    LawfulCompatible hybridRow M ∧ refinementFamily.Within M ∧
      Label.shadowG ∈ V hybridRow ∧ Label.shadowQ ∈ V hybridRow ∧
      semantics.report hybridRow = .undetermined .unclassifiedModel ∧
      ¬ classicality .gpt M ∧ entanglementSignal M = 0 := by
  have hPSD : positivePSDMargin < namedPSD S omega :=
    lt_of_lt_of_le (by linarith [positivePSDMargin_pos])
      (boundedTT_named_margin mp hmp mass length forceD forceN deviation hs)
  have hLaw := named_hybrid_lawful_compatible target S temporal P sourceMass
    rfl hmp hmB hs hPSD
  have hBoth := conditional_hybrid_supports_both_shadows target S temporal P sourceMass
    rfl hmp hmB hs hPSD
  have hReport := conditional_named_hybrid_report_unclassified target S temporal P sourceMass
    rfl hmp hmB hs hPSD
  exact ⟨hLaw, journal_within_refinement _ _ _ _ _, hBoth.1, hBoth.2, hReport,
    named_hybrid_not_GPT target S temporal P sourceMass,
    journal_point_negativity Mediation.Classification.mixedEnvironment target (M).force S temporal⟩

/-- Exact symbolic raw-record witness. The mechanism remains unresolved with
no direct edge and no asserted temporal audit. The intervals are analytic
enclosures of this model's tested signals. -/
theorem boundedTT_named_symbolic_record (hmB : 0 < sourceMass) (hs : SpectralLaw S) :
    ∃ d : Records.RawRecord, d.domain = .symbolicRow ∧
      Records.classify d = .valid hybridRow ∧ Records.Encloses d M ∧
      Records.MechanismCovers d.mechanismEvidence M := by
  have hw := boundedTT_named_row mp hmp mass length forceD forceN deviation
    target temporal sourceMass hmB hs
  have hf : (((1/40 : ℚ) + 1/1000 : ℚ) : ℝ) < forceSignal M := by
    push_cast
    exact hw.1.1.2.2.1
  obtain ⟨flo, hlo, hfl⟩ := exists_rat_btwn hf
  obtain ⟨fhi, hfh⟩ := exists_rat_gt (forceSignal M)
  have hband : omega ∈ Set.Icc (90 : ℝ) 110 := by
    norm_num [HybridSpectralTest.testedFrequency]
  have heq := (hs.2.2.2.2.2.2 _ hband).2.2.2.2.2.2.1
  have hPSD : 2 * positivePSDMargin ≤ predictedPSD S omega := by
    rw [heq]
    exact boundedTT_named_margin mp hmp mass length forceD forceN deviation hs
  let plo : ℚ := 2 * (1/(10:ℚ)^46 + 1/(10:ℚ)^48)
  have hplo : (plo : ℝ) ≤ predictedPSD S omega := by
    convert hPSD using 1
    norm_num [plo, positivePSDMargin,
      HybridSpectralTest.psdThreshold, HybridSpectralTest.strainSensitivity,
      HybridSpectralTest.relativeMargin]
  obtain ⟨phi, hph⟩ := exists_rat_gt (predictedPSD S omega)
  let d := symbolicRecord ⟨flo, fhi⟩ phi
  have lf : (1/40 : ℚ) + 1/1000 < flo := by exact_mod_cast hlo
  have wf : flo ≤ fhi := by exact_mod_cast hfl.le.trans hfh.le
  have wp : plo ≤ phi := by exact_mod_cast hplo.trans hph.le
  have confidence : Records.confidenceWellFormed d := by
    norm_num [Records.confidenceWellFormed, d, symbolicRecord]
  have intervals : Records.intervalsWellFormed d := by
    change flo ≤ fhi ∧ (0 : ℚ) ≤ 0 ∧ plo ≤ phi ∧ True
    exact ⟨wf, le_rfl, wp, trivial⟩
  have valid : Records.invalidReason d = none := by
    have version : d.version = 1 := rfl
    have failed : d.failedProtocol = false := rfl
    simp [Records.invalidReason, version, failed, confidence, intervals]
  have row : Records.rowOf d = hybridRow := by
    have readyModel : Records.ErrorModel.simultaneous ≠ Records.ErrorModel.unvalidated := by decide
    norm_num at lf
    norm_num [Records.rowOf, d, symbolicRecord, Records.ready, Records.temporalReady,
      readyModel, Records.mechanism, Records.scalar, Records.temporal, hybridRow, lf]
  refine ⟨d, rfl, by simp only [Records.classify, valid, row],
    ⟨⟨hfl.le,hfh.le⟩,?_,trivial,⟨hplo,hph.le⟩⟩, ⟨rfl, by simp [d, symbolicRecord]⟩⟩
  change (⟨0,0⟩ : Records.Interval).Covers (entanglementSignal M)
  rw [hw.2.2.2.2.2.2]
  norm_num [Records.Interval.Covers]

end FixedSource

#print axioms boundedTT_named_margin
#print axioms boundedTT_named_row
#print axioms boundedTT_named_symbolic_record
end SixBirdsQGGR.Verdict.CoherentJournal
