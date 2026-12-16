import SixBirdsQGGR.Verdict.Records
import SixBirdsQGGR.Verdict.OriginalNoiseAlternative

/-! The original raw-record control for irrelevant missing observations.
Erasing a measurement preserves guards at its declared irrelevance, while
the compatibility and coverage checks still use the enlarged model class. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open scoped Topology

namespace SixBirdsQGGR.Verdict.IrrelevantObservationReturn
open ConcreteSemantics

inductive Field where
  | order
  | hybrid

def eraseRow (field : Field) (r : Row) : Row :=
  match field with
  | .order => {r with order := .unknown}
  | .hybrid => {r with hybrid := .unknown}

def eraseRecord (field : Field) (d : Records.RawRecord) : Records.RawRecord :=
  match field with
  | .order => {d with branches := none}
  | .hybrid => {d with spectrum := none}

def Irrelevant (field : Field) (r : Row) : Prop :=
  match field with
  | .order => ¬ relevantOrder r
  | .hybrid => ¬ relevantHybrid r

private theorem valid_parts (d : Records.RawRecord) (h : Records.invalidReason d = none) :
    d.version = 1 ∧ d.failedProtocol = false ∧ Records.confidenceWellFormed d ∧
      Records.intervalsWellFormed d := by
  have version : d.version = 1 := by
    by_contra! bad
    simp [Records.invalidReason, bad] at h
  have failed : d.failedProtocol = false := by
    cases test : d.failedProtocol
    · rfl
    · simp [Records.invalidReason, version, test] at h
  have confidence : Records.confidenceWellFormed d := by
    by_contra! bad
    simp [Records.invalidReason, version, failed, bad] at h
  have intervals : Records.intervalsWellFormed d := by
    by_contra! bad
    simp [Records.invalidReason, version, failed, confidence, bad] at h
  exact ⟨version, failed, confidence, intervals⟩

private theorem erased_valid (field : Field) (d : Records.RawRecord)
    (h : Records.invalidReason d = none) : Records.invalidReason (eraseRecord field d) = none := by
  obtain ⟨version, failed, confidence, intervals⟩ := valid_parts d h
  have version' : (eraseRecord field d).version = 1 := by cases field <;> exact version
  have failed' : (eraseRecord field d).failedProtocol = false := by cases field <;> exact failed
  have confidence' : Records.confidenceWellFormed (eraseRecord field d) := by
    cases field <;> exact confidence
  have intervals' : Records.intervalsWellFormed (eraseRecord field d) := by
    cases field
    · exact ⟨intervals.1, intervals.2.1, intervals.2.2.1, trivial⟩
    · exact ⟨intervals.1, intervals.2.1, trivial, intervals.2.2.2⟩
  simp [Records.invalidReason, version', failed', confidence', intervals']

theorem erased_classifier (field : Field) (d : Records.RawRecord) (r : Row)
    (h : Records.classify d = .valid r) :
    Records.classify (eraseRecord field d) = .valid (eraseRow field r) := by
  have valid : Records.invalidReason d = none := by
    unfold Records.classify at h
    cases status : Records.invalidReason d with
    | some invalid => simp [status] at h
    | none => rfl
  have decoded : Records.rowOf d = r := Records.Result.valid.inj (by
    simpa only [Records.classify, valid] using h)
  have mapped : Records.rowOf (eraseRecord field d) = eraseRow field (Records.rowOf d) := by
    cases field
    · have dropped : Records.temporal (Records.temporalReady d) none = .unknown := by
        cases Records.temporalReady d <;> rfl
      exact congrArg (fun observation => {Records.rowOf d with order := observation}) dropped
    · have dropped :
          Records.scalar (if Records.ready d then (none : Option Records.Interval) else none)
            (1/(10:ℚ)^46) (1/(10:ℚ)^48) = .unknown := by
        cases Records.ready d <;> rfl
      exact congrArg (fun observation => {Records.rowOf d with hybrid := observation}) dropped
  simp only [Records.classify, erased_valid field d valid, mapped, decoded]

theorem erased_enclosure (field : Field) (d : Records.RawRecord) (m : Model)
    (h : Records.Encloses d m) : Records.Encloses (eraseRecord field d) m := by
  cases field
  · exact ⟨h.1, h.2.1, trivial, h.2.2.2⟩
  · exact ⟨h.1, h.2.1, h.2.2.1, trivial⟩

/-- The removed compatibility clauses, including the maintained law when
the removed observation had been informative. -/
def Restores (field : Field) (r : Row) (m : Model) : Prop :=
  match field with
  | .order => (temporalKnown r → ZychPrimitiveLaw m.temporal ∧ TemporalAttachmentLaw m ∧
      Mediation.Classification.SeparableMatrix m.point.matter.matrix) ∧
      temporalCompatible r.order m
  | .hybrid => (hybridKnown r → SpectralLaw m.spectral ∧ HybridCouplingLaw m) ∧
      thresholdCompatible r.hybrid (predictedPSD m.spectral HybridSpectralTest.testedFrequency)
        HybridSpectralTest.psdThreshold (HybridSpectralTest.relativeMargin*HybridSpectralTest.psdThreshold)

theorem erased_compatibility (field : Field) (r : Row) (m : Model) :
    m ∈ B r ↔ m ∈ B (eraseRow field r) ∧ Restores field r m := by
  simp only [compatible_return]
  cases field
  · constructor
    · rintro ⟨admission, ⟨structureLaw, newton, generator, timeLaw, spectralLaw⟩,
        ⟨force, entanglement, order, hybrid⟩⟩
      exact ⟨⟨admission, ⟨structureLaw, newton, generator,
        fun known => (known rfl).elim, spectralLaw⟩, ⟨force, entanglement, trivial, hybrid⟩⟩,
        timeLaw, order⟩
    · rintro ⟨⟨admission, ⟨structureLaw, newton, generator, _, spectralLaw⟩,
        ⟨force, entanglement, _, hybrid⟩⟩, timeLaw, order⟩
      exact ⟨admission, ⟨structureLaw, newton, generator, timeLaw, spectralLaw⟩,
        force, entanglement, order, hybrid⟩
  · constructor
    · rintro ⟨admission, ⟨structureLaw, newton, generator, timeLaw, spectralLaw⟩,
        ⟨force, entanglement, order, hybrid⟩⟩
      exact ⟨⟨admission, ⟨structureLaw, newton, generator, timeLaw,
        fun known => (known rfl).elim⟩, ⟨force, entanglement, order, trivial⟩⟩,
        spectralLaw, hybrid⟩
    · rintro ⟨⟨admission, ⟨structureLaw, newton, generator, timeLaw, _⟩,
        ⟨force, entanglement, order, _⟩⟩, spectralLaw, hybrid⟩
      exact ⟨admission, ⟨structureLaw, newton, generator, timeLaw, spectralLaw⟩,
        force, entanglement, order, hybrid⟩

theorem irrelevant_erasure_keeps_observation_guard (field : Field) (r : Row)
    (irrelevant : Irrelevant field r) (known : ¬ MissingRelevant r) :
    ¬ MissingRelevant (eraseRow field r) := by
  cases field
  · change ¬ relevantOrder r at irrelevant
    rintro (force | entanglement | ⟨order, _⟩ | ⟨hybrid, _⟩)
    · exact known (Or.inl force)
    · exact known (Or.inr (Or.inl entanglement))
    · exact irrelevant order
    · have impossible : Tri.unknown = Tri.neg := hybrid.2
      cases impossible
  · change ¬ relevantHybrid r at irrelevant
    rintro (force | entanglement | ⟨order, unknown⟩ | ⟨hybrid, _⟩)
    · exact known (Or.inl force)
    · exact known (Or.inr (Or.inl entanglement))
    · exact known (Or.inr (Or.inr (Or.inl ⟨order, unknown⟩)))
    · exact irrelevant hybrid

private theorem newton_differentiable (s : ForceSource) (h : NewtonSourceLaw s) :
    ∃ d, HasDerivAt s.potential d s.separation := by
  let c : ℝ := -s.coupling*s.massA*s.massB
  have same : ∀ᶠ r in 𝓝 s.separation, s.potential r = c/r := by
    filter_upwards [Ioi_mem_nhds h.2.2.2.1] with r hr
    exact h.2.2.2.2.2 r hr
  exact ⟨_, ((hasDerivAt_const s.separation c).div (hasDerivAt_id s.separation)
    (ne_of_gt h.2.2.2.1)).congr_of_eventuallyEq same⟩

/-- The maintained laws produce the guard for each actual compatible model
when each relevant observation is present. -/
theorem compatible_guards (r : Row) (m : Model) (known : ¬ MissingRelevant r)
    (hm : m ∈ B r) : GuardLaw r m := by
  obtain ⟨_, ⟨_, newton, _, timeLaw, spectralLaw⟩, _⟩ := (compatible_return r m).mp hm
  refine ⟨newton_differentiable m.force newton, ?_, ?_, (OriginalNullWitness.actual_guard .gpt).2.2.2⟩
  · intro relevance
    have measured : temporalKnown r := fun zero => known (Or.inr (Or.inr (Or.inl ⟨relevance, zero⟩)))
    exact ⟨(timeLaw measured).1, (timeLaw measured).2.1⟩
  · intro relevance
    have measured : hybridKnown r := fun zero => known (Or.inr (Or.inr (Or.inr ⟨relevance, zero⟩)))
    exact spectralLaw measured

theorem checked_of_known (r : Row) (known : ¬ MissingRelevant r)
    (resolved : r.mechanism ≠ .unresolved) : ¬ Unchecked r := by
  rintro (unresolved | ⟨m, hm, failure⟩)
  · exact resolved unresolved
  · exact failure (compatible_guards r m known ((compatible_return r m).mpr hm))

/-- The report requires the usual coverage and uniqueness on the erased
compatible class. Guard loss supplies no extra obstruction. -/
theorem report_after_irrelevant_erasure (field : Field) (r : Row) (label : Label)
    (irrelevant : Irrelevant field r) (known : ¬ MissingRelevant r)
    (resolved : r.mechanism ≠ .unresolved) :
    semantics.report (eraseRow field r) = .conclusive label ↔
      semantics.RowNonempty (eraseRow field r) ∧ ¬ semantics.NullCompatible (eraseRow field r) ∧
        semantics.Covered (eraseRow field r) ∧ semantics.UniqueLabel (eraseRow field r) label := by
  rw [semantics.report_eq_iff]
  have known' := irrelevant_erasure_keeps_observation_guard field r irrelevant known
  have resolved' : (eraseRow field r).mechanism ≠ .unresolved := by cases field <;> exact resolved
  have checked' := checked_of_known (eraseRow field r) known' resolved'
  constructor
  · rintro ⟨nonempty, noNull, coverage, unique, _, _⟩
    exact ⟨nonempty, noNull, coverage, unique⟩
  · rintro ⟨nonempty, noNull, coverage, unique⟩
    exact ⟨nonempty, noNull, coverage, unique, known', checked'⟩

theorem erased_conclusive_certificate (field : Field) (d : Records.RawRecord) (r : Row)
    (m : Model) (label : Label) (decoded : Records.classify d = .valid r)
    (enclosed : Records.Encloses d m) (hm : m ∈ B r)
    (irrelevant : Irrelevant field r) (known : ¬ MissingRelevant r)
    (resolved : r.mechanism ≠ .unresolved)
    (noNull : ¬ semantics.NullCompatible (eraseRow field r))
    (coverage : semantics.Covered (eraseRow field r))
    (unique : semantics.UniqueLabel (eraseRow field r) label) :
    Records.classify (eraseRecord field d) = .valid (eraseRow field r) ∧
      Records.Encloses (eraseRecord field d) m ∧
      semantics.report (eraseRow field r) = .conclusive label ∧
      certificate (eraseRow field r) label m ∧ GuardLaw (eraseRow field r) m := by
  have kept := ((erased_compatibility field r m).mp hm).1
  obtain ⟨witness, cert⟩ := coverage m kept
  have chosen := (unique witness).mp ((existential_return (eraseRow field r) witness).mpr ⟨m, kept, cert⟩)
  exact ⟨erased_classifier field d r decoded, erased_enclosure field d m enclosed,
    (report_after_irrelevant_erasure field r label irrelevant known resolved).mpr
      ⟨⟨m, kept⟩, noNull, coverage, unique⟩, chosen ▸ cert,
    compatible_guards (eraseRow field r) m
      (irrelevant_erasure_keeps_observation_guard field r irrelevant known) kept⟩

def spectrumMeasuredRow (κ : Comparator) : Row :=
  eraseRow .order (OriginalClassicalMediator.row κ)

def spectrumMeasuredRecord (κ : Comparator) : Records.RawRecord where
  version := 1
  domain := .symbolicRow
  sourceIdentifier := "original classical mediator with or without original noise"
  protocolIdentifier := "force, negativity and spectrum with no temporal measurement"
  failedProtocol := false
  confidenceFailure := 1/20
  errorModel := .simultaneous
  fieldFailure := fun _ => 0
  force := some ⟨1, 1⟩
  negativity := some ⟨0, 0⟩
  branches := none
  spectrum := some ⟨0, 0⟩
  mechanismEvidence := ⟨some false, some true, some true⟩
  comparator := κ
  trustedInstruments := true
  freeChoices := true
  localizedEvents := true
  sameMediator := true

theorem measured_example_decodes (κ : Comparator) :
    Records.classify (spectrumMeasuredRecord κ) = .valid (spectrumMeasuredRow κ) := by
  have confidence : Records.confidenceWellFormed (spectrumMeasuredRecord κ) := by
    norm_num [Records.confidenceWellFormed, spectrumMeasuredRecord]
  have intervals : Records.intervalsWellFormed (spectrumMeasuredRecord κ) := by
    norm_num [Records.intervalsWellFormed, spectrumMeasuredRecord, Records.optionWellFormed,
      Records.Interval.WellFormed]
  have version : (spectrumMeasuredRecord κ).version = 1 := rfl
  have failed : (spectrumMeasuredRecord κ).failedProtocol = false := rfl
  have valid : Records.invalidReason (spectrumMeasuredRecord κ) = none := by
    simp [Records.invalidReason, version, failed, confidence, intervals]
  have ready_model : Records.ErrorModel.simultaneous ≠ Records.ErrorModel.unvalidated := by decide
  have row : Records.rowOf (spectrumMeasuredRecord κ) = spectrumMeasuredRow κ := by
    norm_num [Records.rowOf, spectrumMeasuredRecord, spectrumMeasuredRow, eraseRow,
      OriginalClassicalMediator.row, Records.ready, Records.temporalReady, ready_model,
      Records.mechanism, Records.temporal, Records.scalar]
  simp only [Records.classify, valid, row]

theorem measured_example_encloses (κ : Comparator) :
    Records.Encloses (spectrumMeasuredRecord κ) OriginalClassicalMediator.model := by
  refine ⟨?_, ?_, trivial, ?_⟩
  · change (⟨1,1⟩ : Records.Interval).Covers (forceSignal OriginalClassicalMediator.model)
    rw [OriginalClassicalMediator.actual_force_signal]
    norm_num [Records.Interval.Covers]
  · change (⟨0,0⟩ : Records.Interval).Covers (entanglementSignal OriginalClassicalMediator.model)
    rw [OriginalClassicalMediator.actual_negativity]
    norm_num [Records.Interval.Covers]
  · change (⟨0,0⟩ : Records.Interval).Covers
      (predictedPSD OriginalNullWitness.spectral HybridSpectralTest.testedFrequency)
    rw [OriginalNullWitness.spectral_signal_zero]
    norm_num [Records.Interval.Covers]

theorem erased_example_encloses_noise (κ : Comparator) :
    Records.Encloses (eraseRecord .hybrid (spectrumMeasuredRecord κ)) OriginalNoiseAlternative.model := by
  refine ⟨?_, ?_, trivial, trivial⟩
  · change (⟨1,1⟩ : Records.Interval).Covers (forceSignal OriginalNoiseAlternative.model)
    rw [OriginalNoiseAlternative.actual_force]
    norm_num [Records.Interval.Covers]
  · change (⟨0,0⟩ : Records.Interval).Covers (entanglementSignal OriginalNoiseAlternative.model)
    rw [OriginalNoiseAlternative.actual_GIE]
    norm_num [Records.Interval.Covers]

/-- The exercised erasure keeps the guard clear while the actual original
noise mechanism enters the compatible class. -/
theorem actual_erasure_changes_compatibility (κ : Comparator) :
    Irrelevant .hybrid (spectrumMeasuredRow κ) ∧
    Records.classify (eraseRecord .hybrid (spectrumMeasuredRecord κ)) =
      .valid (eraseRow .hybrid (spectrumMeasuredRow κ)) ∧
    ¬ MissingRelevant (eraseRow .hybrid (spectrumMeasuredRow κ)) ∧
    ¬ Unchecked (eraseRow .hybrid (spectrumMeasuredRow κ)) ∧
    OriginalClassicalMediator.model ∈ B (spectrumMeasuredRow κ) ∧
    OriginalClassicalMediator.model ∈ B (eraseRow .hybrid (spectrumMeasuredRow κ)) ∧
    OriginalNoiseAlternative.model ∈ B (eraseRow .hybrid (spectrumMeasuredRow κ)) ∧
    OriginalNoiseAlternative.model ∉ B (spectrumMeasuredRow κ) := by
  have irrelevant : Irrelevant .hybrid (spectrumMeasuredRow κ) := by
    simp [Irrelevant, spectrumMeasuredRow, eraseRow, relevantHybrid, OriginalClassicalMediator.row]
  have known : ¬ MissingRelevant (spectrumMeasuredRow κ) := by
    simp [MissingRelevant, relevantOrder, relevantHybrid, spectrumMeasuredRow, eraseRow,
      OriginalClassicalMediator.row]
  have known' := irrelevant_erasure_keeps_observation_guard .hybrid (spectrumMeasuredRow κ) irrelevant known
  have resolved : (eraseRow .hybrid (spectrumMeasuredRow κ)).mechanism ≠ .unresolved := by
    change Mechanism.seqAGBG ≠ Mechanism.unresolved
    decide
  have checked := checked_of_known (eraseRow .hybrid (spectrumMeasuredRow κ)) known' resolved
  have classical : OriginalClassicalMediator.model ∈ B (spectrumMeasuredRow κ) :=
    ((erased_compatibility .order _ _).mp (OriginalClassicalMediator.actual_compatible κ)).1
  have noise : OriginalNoiseAlternative.model ∈ B (eraseRow .order (OriginalNoiseAlternative.row κ)) :=
    ((erased_compatibility .order _ _).mp (OriginalNoiseAlternative.actual_compatible κ)).1
  have noiseAfter : OriginalNoiseAlternative.model ∈ B (eraseRow .hybrid (spectrumMeasuredRow κ)) :=
    ((erased_compatibility .hybrid _ _).mp noise).1
  refine ⟨irrelevant, erased_classifier .hybrid _ _ (measured_example_decodes κ), known', checked,
    classical, ((erased_compatibility .hybrid _ _).mp classical).1, noiseAfter, ?_⟩
  intro original
  have negative := ((compatible_return _ _).mp original).2.2.2.2.2
  have positive := OriginalNoiseAlternative.Noise.actual_CQ_positive
  change predictedPSD OriginalNoiseAlternative.Noise.spectral HybridSpectralTest.testedFrequency +
      HybridSpectralTest.relativeMargin * HybridSpectralTest.psdThreshold ≤
        HybridSpectralTest.psdThreshold at negative
  change HybridSpectralTest.psdThreshold +
      HybridSpectralTest.relativeMargin * HybridSpectralTest.psdThreshold <
        predictedPSD OriginalNoiseAlternative.Noise.spectral HybridSpectralTest.testedFrequency at positive
  have margin : 0 ≤ HybridSpectralTest.relativeMargin * HybridSpectralTest.psdThreshold := by
    unfold HybridSpectralTest.relativeMargin HybridSpectralTest.psdThreshold
    positivity
  linarith

end SixBirdsQGGR.Verdict.IrrelevantObservationReturn
