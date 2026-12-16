import SixBirdsQGGR.Verdict.ActualObservationCertificateReturn
import SixBirdsQGGR.Verdict.Coverage
import SixBirdsQGGR.Integration.Stage3Permission
import SixBirdsQGGR.Literature.OriginalLiteraturePositionReturn

/-! Conditional Stage 4 argument delivery on the original verdict semantics.
The open ROWS and ADEQUACY inputs contain compatible witnesses or exclusions
and independently audited laws for one exact raw-record, row and model.
The construction uses the concrete predecessors; empirical identification of
the represented protocols and their original coverage remain separate duties. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace SixBirdsQGGR.Integration.Stage4Argument

open Verdict Verdict.ConcreteSemantics
open Literature.OriginalLiteraturePositionReturn

universe u uSource uIntervention

/-- A row record must provide an actual compatible model or an exclusion of
every model in the frozen universe. -/
inductive Inhabitation (r : Row) where
  | empty (exclude : ∀ m : Model, m ∉ B r)
  | inhabited (m : Model) (compatible : m ∈ B r)

/-- Model coverage requires either a label on every compatible model or an
actual residual counterexample. -/
inductive ModelCoverage (r : Row) where
  | covered (cover : ∀ m ∈ B r, ∃ ell, certificate r ell m)
  | residual (m : Model) (compatible : m ∈ B r)
      (exclude : ∀ ell, ¬ certificate r ell m)

/-- Each supported label retains its compatible witness. Each exclusion
quantifies over every compatible model in this very row. -/
inductive Membership (r : Row) (ell : Label) where
  | supported (m : Model) (compatible : m ∈ B r) (proof : certificate r ell m)
  | excluded (exclude : ∀ m ∈ B r, ¬ certificate r ell m)

structure RowEvidence (r : Row) where
  inhabitation : Inhabitation r
  modelCoverage : ModelCoverage r
  membership : (ell : Label) → Membership r ell

def RowEvidence.nonempty {r : Row} (e : RowEvidence r) : Bool :=
  match e.inhabitation with
  | .empty _ => false
  | .inhabited _ _ => true

def RowEvidence.covered {r : Row} (e : RowEvidence r) : Bool :=
  match e.modelCoverage with
  | .covered _ => true
  | .residual _ _ _ => false

def RowEvidence.labels {r : Row} (e : RowEvidence r) : Set Label :=
  {ell | match e.membership ell with
    | .supported _ _ _ => True
    | .excluded _ => False}

theorem RowEvidence.nonempty_iff {r : Row} (e : RowEvidence r) :
    e.nonempty = true ↔ semantics.RowNonempty r := by
  cases h : e.inhabitation with
  | empty exclude =>
    simp only [RowEvidence.nonempty, h, Bool.false_eq_true, false_iff]
    rintro ⟨m, hm⟩
    exact exclude m hm
  | inhabited m hm =>
    exact ⟨fun _ => ⟨m, hm⟩, fun _ => by simp [RowEvidence.nonempty, h]⟩

theorem RowEvidence.covered_iff {r : Row} (e : RowEvidence r) :
    e.covered = true ↔ semantics.Covered r := by
  cases h : e.modelCoverage with
  | covered cover =>
    exact ⟨fun _ => cover, fun _ => by simp [RowEvidence.covered, h]⟩
  | residual m hm exclude =>
    simp only [RowEvidence.covered, h, Bool.false_eq_true, false_iff]
    exact Coverage.residual_model_rejects_coverage semantics r m hm exclude

theorem RowEvidence.labels_exact {r : Row} (e : RowEvidence r) : e.labels = V r := by
  ext ell
  change (match e.membership ell with
    | .supported _ _ _ => True
    | .excluded _ => False) ↔ ell ∈ V r
  rw [existential_return]
  cases h : e.membership ell with
  | supported m hm hc =>
    exact ⟨fun _ => ⟨m, hm, hc⟩, fun _ => trivial⟩
  | excluded exclude =>
    simp only [false_iff]
    rintro ⟨m, hm, hc⟩
    exact exclude m hm hc

theorem RowEvidence.report_return {r : Row} (e : RowEvidence r) :
    (semantics.report r = .undetermined .inconsistentRow → e.nonempty = false) ∧
    (semantics.report r = .undetermined .unclassifiedModel → e.covered = false) ∧
    ∀ ell, semantics.report r = .conclusive ell →
      e.nonempty = true ∧ e.covered = true ∧ e.labels = {ell} := by
  refine ⟨?_, ?_, ?_⟩
  · intro reported
    have empty : ¬ semantics.RowNonempty r := (semantics.report_eq_iff r _).mp reported
    cases h : e.nonempty with
    | false => rfl
    | true => exact (empty (e.nonempty_iff.mp h)).elim
  · intro reported
    have uncovered : ¬ semantics.Covered r := ((semantics.report_eq_iff r _).mp reported).2.2
    cases h : e.covered with
    | false => rfl
    | true => exact (uncovered (e.covered_iff.mp h)).elim
  · intro ell reported
    obtain ⟨hne, _, cover, unique, _, _⟩ := (semantics.report_eq_iff r _).mp reported
    refine ⟨e.nonempty_iff.mpr hne, e.covered_iff.mpr cover, ?_⟩
    rw [e.labels_exact]
    exact Set.ext fun candidate => unique candidate

/-- Original maintained source laws on the model that produced this record.
The temporal audit checks the Zych event and free-choice law and, where a
known temporal outcome consumes reported shared mediation, the independent
same-system word law. The latter is stronger than attachment for a model
with disjoint controls. -/
structure MaintainedAudit (d : Records.RawRecord) (r : Row) (m : Model) : Prop where
  mechanism : Records.MechanismCovers d.mechanismEvidence m
  admission : admitted r m
  newton : NewtonSourceLaw m.force
  generator : GeneratorLaw m
  temporal : temporalKnown r → ZychPrimitiveLaw m.temporal ∧ TemporalAttachmentLaw m ∧
      Mediation.Classification.SeparableMatrix m.point.matter.matrix
  spectral : hybridKnown r → SpectralLaw m.spectral ∧ HybridCouplingLaw m
  sameSystem : d.sameMediator = true → temporalKnown r → SharedWordLaw m

/-- The labels name the precise semantic bridge used on the same model.
Foreclosure consumes exclusion over the original admitted family and horizon. -/
def ConsumedCertificate (r : Row) (ell : Label) (m : Model) : Prop :=
  match ell with
  | .join => SharedWordLaw m
  | .shadowQ => Packages.FactorsOnImage (quantum m) (geometry m)
  | .shadowG => Packages.FactorsOnImage (geometry m) (quantum m)
  | .foreclosure => ∀ c, refinementFamily.Within c → ¬ LawfulCompatible r c

theorem consumed_certificate (r : Row) (ell : Label) (m : Model)
    (h : certificate r ell m) : ConsumedCertificate r ell m := by
  cases ell with
  | join => exact join_has_same_system r m h
  | shadowQ => exact shadowQ_has_actual_factor r m h
  | shadowG => exact shadowG_has_actual_factor r m h
  | foreclosure => exact foreclosure_has_full_family r m h

theorem compatibility_of_audited_record (d : Records.RawRecord) (r : Row) (m : Model)
    (decoded : Records.classify d = .valid r) (enclosed : Records.Encloses d m)
    (audit : MaintainedAudit d r m) : m ∈ B r :=
  ActualObservationCertificateReturn.compatibility_of_classified_record d r m
    decoded enclosed audit.mechanism audit.admission audit.newton audit.generator
    audit.temporal audit.spectral

theorem conclusive_of_audited_record (d : Records.RawRecord) (r : Row) (m : Model)
    (ell : Label) (decoded : Records.classify d = .valid r) (enclosed : Records.Encloses d m)
    (audit : MaintainedAudit d r m) (reported : semantics.report r = .conclusive ell) :
    certificate r ell m ∧ GuardLaw r m ∧ ConsumedCertificate r ell m :=
  let h := ActualObservationCertificateReturn.conclusive_certificate_of_classified_record
    d r m ell decoded enclosed audit.mechanism audit.admission audit.newton audit.generator
    audit.temporal audit.spectral reported
  ⟨h.1, h.2, consumed_certificate r ell m h.1⟩

/-- The frozen experiment boundary for a named protocol. `raw` holds every
outcome, including invalid-protocol records. Calibration and source laws
are constructed by the protocol owner on this exact model and raw map. -/
structure Protocol where
  Outcome : Type u
  measurable : MeasurableSpace Outcome
  law : @Measure Outcome measurable
  raw : Outcome → Records.RawRecord
  model : Model
  comparator : Comparator
  intendedRows : Set Row
  alpha : ℚ

/-- The five original §6.2 target families. Unspecified coordinates stay
free here, and the fourth and fifth families keep every comparator. -/
inductive TargetFamily where
  | sharedPositive | undetectedOrder | positiveHybrid | lawfulWeak | upperBound

def TargetFamily.Contains (family : TargetFamily) (r : Row) : Prop :=
  match family with
  | .sharedPositive =>
      r.med = .pos ∧ r.mechanism = .seqAGBG ∧ r.gie = .pos ∧
      r.order = .pos ∧ r.comparator = .gpt
  | .undetectedOrder =>
      r.med = .pos ∧ r.mechanism = .seqAGBG ∧ r.gie = .pos ∧
      r.order = .neg ∧ r.hybrid = .neg ∧ r.comparator = .gpt
  | .positiveHybrid =>
      r.med = .pos ∧ r.gie = .neg ∧ r.hybrid = .pos ∧ r.comparator = .gpt
  | .lawfulWeak =>
      r.med = .pos ∧ r.gie = .neg ∧ r.order = .neg ∧ r.hybrid = .neg
  | .upperBound =>
      r.med = .neg ∧ r.gie = .neg ∧ r.order = .neg ∧ r.hybrid = .neg

/-- Incidence with a predeclared inference row. This binds the registration
to the actual model and comparator. It places no requirement on the
existence of an observed valid outcome or on which row an outcome decodes to. -/
def Protocol.RegisteredFor (p : Protocol.{u}) (r : Row) : Prop :=
  r ∈ p.intendedRows ∧ r.comparator = p.comparator ∧ admitted r p.model

/-- Sufficient registration coverage. For each original target row, either
the full frozen compatibility class is empty or the argument has a registered
protocol for that inference scope. Pre-registration requires neither a
successful outcome nor the realization of the row. This interface keeps the
original scientific registration and calibration as open ADEQUACY inputs. -/
def OriginalProtocolCoverage {I : Type u} (protocols : I → Protocol.{u}) : Prop :=
  ∀ (family : TargetFamily) (r : Row), family.Contains r →
    (∀ m : Model, m ∉ B r) ∨ ∃ i, (protocols i).RegisteredFor r

/-- Failure here means an enclosure failure of the actual reported intervals.
Invalid protocol outcomes stay in the probability space and in the classifier's
invalid branch. The independently proved bound uses the declared confidence
level, including joint correlations in the enclosure event. -/
def Protocol.EnclosureFailure (p : Protocol.{u}) : Set p.Outcome :=
  {ω | ¬ Records.Encloses (p.raw ω) p.model}

structure ProtocolEvidence (p : Protocol.{u}) : Prop where
  probability : IsProbabilityMeasure p.law
  level : 0 < p.alpha ∧ p.alpha < 1
  confidenceHeader : ∀ ω r, Records.classify (p.raw ω) = .valid r →
    (p.raw ω).confidenceFailure = p.alpha
  comparatorHeader : ∀ ω r, Records.classify (p.raw ω) = .valid r →
    (p.raw ω).comparator = p.comparator
  measurableFailure : @MeasurableSet p.Outcome p.measurable p.EnclosureFailure
  calibration : p.law p.EnclosureFailure ≤ ENNReal.ofReal p.alpha
  audit : ∀ ω r, Records.classify (p.raw ω) = .valid r → Records.Encloses (p.raw ω) p.model →
    MaintainedAudit (p.raw ω) r p.model

/-- A calibrated experiment returns compatibility and the specific
certificate when the fixed report is conclusive. The evidence and the
conclusion use the original protocol's model, outcome and record throughout. -/
theorem protocol_return (p : Protocol.{u}) (h : ProtocolEvidence p) :
    p.law p.EnclosureFailure ≤ ENNReal.ofReal p.alpha ∧
    ∀ ω r, Records.classify (p.raw ω) = .valid r → ω ∉ p.EnclosureFailure →
      p.model ∈ B r ∧
      MaintainedAudit (p.raw ω) r p.model ∧
      ∀ ell, semantics.report r = .conclusive ell →
        certificate r ell p.model ∧ GuardLaw r p.model ∧ ConsumedCertificate r ell p.model := by
  refine ⟨h.calibration, ?_⟩
  intro ω r decoded good
  have enclosed : Records.Encloses (p.raw ω) p.model := Classical.not_not.mp good
  have audited := h.audit ω r decoded enclosed
  exact ⟨compatibility_of_audited_record _ _ _ decoded enclosed audited, audited,
    fun ell reported => conclusive_of_audited_record _ _ _ ell decoded enclosed audited reported⟩

theorem protocol_row_return (rows : (r : Row) → RowEvidence r)
    (p : Protocol.{u}) (h : ProtocolEvidence p) :
    p.law p.EnclosureFailure ≤ ENNReal.ofReal p.alpha ∧
    ∀ ω r, Records.classify (p.raw ω) = .valid r → ω ∉ p.EnclosureFailure →
      (r, semantics.report r) ∈ Coverage.table semantics ∧
      p.model ∈ B r ∧ MaintainedAudit (p.raw ω) r p.model ∧
      ∀ ell, semantics.report r = .conclusive ell →
        (rows r).labels = {ell} ∧ certificate r ell p.model ∧
        GuardLaw r p.model ∧ ConsumedCertificate r ell p.model := by
  have protocolProof := protocol_return p h
  refine ⟨protocolProof.1, ?_⟩
  intro ω r decoded enclosed
  obtain ⟨compatible, maintained, conclusive⟩ := protocolProof.2 ω r decoded enclosed
  refine ⟨(Coverage.original_table_coverage semantics r).1, compatible, maintained, ?_⟩
  intro ell reported
  exact ⟨((rows r).report_return.2.2 ell reported).2.2, conclusive ell reported⟩

/-- Conditional argument constructor. The tally records every original row
from supplied model and label witnesses, exclusions and residuals. The protocol
family and its actual adequacy proofs remain explicit parameters. A concrete
row estimate, announced outcome, or literature classification cannot replace
those parameters. -/
def argument_delivery
    (rows : (r : Row) → RowEvidence r)
    {I : Type u} (protocols : I → Protocol.{u})
    (originalProtocols : OriginalProtocolCoverage protocols)
    (audits : ∀ i, ProtocolEvidence (protocols i)) :=
  And.intro (@Stage3Permission.stage3_permission_delivery) <|
  And.intro (@compatible_return) <|
  And.intro (@existential_return) <|
  And.intro (Coverage.table_length semantics) <|
  And.intro (Coverage.original_table_coverage semantics) <|
  And.intro (Coverage.original_table_exclusive semantics) <|
  And.intro (@Semantics.primary_undetermined_iff Row Model semantics) <|
  And.intro (@Semantics.conclusive_iff_guards Row Model semantics) <|
  And.intro (@Semantics.primary_reason_flagged Row Model semantics) <|
  And.intro (fun r => (rows r).nonempty_iff) <|
  And.intro (fun r => (rows r).covered_iff) <|
  And.intro (fun r => (rows r).labels_exact) <|
  And.intro (fun r => (rows r).report_return) <|
  And.intro (@original_five_position_return.{uSource,uIntervention}) <|
  And.intro (@Records.classifier_total) <|
  And.intro (@Records.classifier_disjoint) <|
  And.intro (@Records.row_separator_condition) <|
  And.intro (@Records.row_erasure_decoder_return) <|
  And.intro (@Records.row_corruption_decoder_return) <|
  And.intro (@Records.raw_noisy_classifier_return) <|
  And.intro originalProtocols
    (fun i => protocol_row_return rows (protocols i) (audits i))

/-- Question return needs a reported, nonfailure outcome of the same calibrated
physical protocol, in the actual-source domain, and a conclusive report. The
actual execution of that protocol is the empirical interpretation of its
supplied trace; the domain tag is part of record typing. -/
theorem question_return (p : Protocol.{u}) (h : ProtocolEvidence p) (ω : p.Outcome)
    (actualDomain : (p.raw ω).domain = .actualSource) (hgood : ω ∉ p.EnclosureFailure)
    (r : Row) (ell : Label) (decoded : Records.classify (p.raw ω) = .valid r)
    (reported : semantics.report r = .conclusive ell) :
    (p.raw ω).domain = .actualSource ∧ p.model ∈ B r ∧
      MaintainedAudit (p.raw ω) r p.model ∧ certificate r ell p.model ∧ GuardLaw r p.model ∧
      ConsumedCertificate r ell p.model :=
  let hrow := (protocol_return p h).2 ω r decoded hgood
  ⟨actualDomain, hrow.1, hrow.2.1, hrow.2.2 ell reported⟩

/-- The full conditional question delivery adds one qualifying outcome of a
protocol already used by the argument. It retains all argument premises. -/
def question_delivery
    (rows : (r : Row) → RowEvidence r)
    {I : Type u} (protocols : I → Protocol.{u})
    (originalProtocols : OriginalProtocolCoverage protocols)
    (audits : ∀ i, ProtocolEvidence (protocols i))
    (i : I) (ω : (protocols i).Outcome)
    (actualDomain : ((protocols i).raw ω).domain = .actualSource)
    (hgood : ω ∉ (protocols i).EnclosureFailure)
    (r : Row) (ell : Label) (decoded : Records.classify ((protocols i).raw ω) = .valid r)
    (reported : semantics.report r = .conclusive ell) :=
  And.intro (argument_delivery rows protocols originalProtocols audits)
    (question_return (protocols i) (audits i) ω actualDomain hgood r ell decoded reported)

end SixBirdsQGGR.Integration.Stage4Argument
end

#print axioms SixBirdsQGGR.Integration.Stage4Argument.RowEvidence.nonempty_iff
#print axioms SixBirdsQGGR.Integration.Stage4Argument.RowEvidence.covered_iff
#print axioms SixBirdsQGGR.Integration.Stage4Argument.RowEvidence.labels_exact
#print axioms SixBirdsQGGR.Integration.Stage4Argument.RowEvidence.report_return
#print axioms SixBirdsQGGR.Integration.Stage4Argument.consumed_certificate
#print axioms SixBirdsQGGR.Integration.Stage4Argument.compatibility_of_audited_record
#print axioms SixBirdsQGGR.Integration.Stage4Argument.conclusive_of_audited_record
#print axioms SixBirdsQGGR.Integration.Stage4Argument.protocol_return
#print axioms SixBirdsQGGR.Integration.Stage4Argument.protocol_row_return
#print axioms SixBirdsQGGR.Integration.Stage4Argument.argument_delivery
#print axioms SixBirdsQGGR.Integration.Stage4Argument.question_return
#print axioms SixBirdsQGGR.Integration.Stage4Argument.question_delivery
