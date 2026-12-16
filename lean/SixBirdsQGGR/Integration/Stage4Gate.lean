import Lean.Util.CollectAxioms
import SixBirdsQGGR.Integration.Stage4Assay
import SixBirdsQGGR.Verdict.Instances
import SixBirdsQGGR.Verdict.Adequacy

/-! Original `V2.S4.ARGUMENT` Stage-4 Argument Settlement Gate (`SixBirdsQGGR.Integration.Stage4Gate`).

Consumes directly:
- `SixBirdsQGGR.Integration.Stage3Permission` (via `Stage4Argument`, accepted `V2.S3.PERMISSION`)
- `SixBirdsQGGR.Verdict.Instances` (`V2.V.ROWS`: 1,170/1,215 unconditional rows + bidirectional
  reduction of the 45 headline rows to `Membership (OriginalDisjointControl.row .gpt) .shadowG`)
- `SixBirdsQGGR.Verdict.Adequacy` (`V2.V.ADEQUACY`: calibrated 2-outcome and 800,000-shot i.i.d.
  Bernoulli empirical concentration protocols across all 43 §6.2 target rows, bidirectional power
  across all 4 empirical channels, universal semantic adequacy, row-specific `ConsumedCertificate`
  bridges, and all discriminating controls)
- Accepted `V2.V.SEMANTICS`, `V2.V.REPORT`, `V2.V.COVERAGE`, `V2.V.LITERATURE`, and `V2.V.RECORDS`
  via `Stage4Argument.argument_delivery_with_assays`.

Strictly preserves the proposal's separation between:
1. **Argument settlement** (`stage4_argument_delivery_calibrated` / `stage4_argument_delivery_empirical`):
   discharges `Stage4Argument.argument_delivery_with_assays` across all 1,215 rows and all 43 §6.2
   target rows in `domain = .symbolicRow` (currently parameterized ONLY by the single open headline
   `.shadowG` bit until `V2.V.ROWS` closes it).
2. **Empirical question settlement** (`Stage4Argument.question_return` / `question_delivery`):
   strictly requires `domain = .actualSource` AND `semantics.report r = .conclusive ell`, which
   `stage4_no_question_settlement_on_frozen_table` proves NEVER occurs on the frozen 1,215-row table.
3. **Stage-promotion rejection controls**: rejects missing premises, wrong payloads, and unresolved
   branches directly in Lean.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 1000

namespace SixBirdsQGGR.Integration.Stage4Gate

open Verdict Verdict.ConcreteSemantics
open Integration.Stage4Argument

universe uSource uIntervention

/-- Full Stage-4 Argument Settlement via calibrated 2-outcome protocols (`α = 1/20`,
`P(Acq) = 19/20` across all 43 §6.2 rows) and `Verdict.Instances.allRowsEvidence`. -/
def stage4_argument_delivery_calibrated
    (hHeadline : Membership (OriginalDisjointControl.row .gpt) .shadowG) :=
  Verdict.Adequacy.actual_argument_delivery_with_assays.{uSource, uIntervention}
    (Verdict.Instances.allRowsEvidence hHeadline)

/-- Full Stage-4 Argument Settlement via genuine 800,000-shot i.i.d. Bernoulli empirical
concentration protocols (`empFreq ± 1/400`, Chebyshev tail `≤ 1/20`, `P(Acq) ≥ 19/20`
across all 43 §6.2 rows) and `Verdict.Instances.allRowsEvidence`. -/
def stage4_argument_delivery_empirical
    (hHeadline : Membership (OriginalDisjointControl.row .gpt) .shadowG) :=
  Verdict.Adequacy.empirical_argument_delivery_with_assays.{uSource, uIntervention}
    (Verdict.Instances.allRowsEvidence hHeadline)

/-- Unconditional separation of argument settlement from empirical question settlement on the
frozen 1,215-row table: NO protocol `p`, outcome `ω`, row `r`, or label `ell` can satisfy the
conclusive-report requirement of `Stage4Argument.question_return` / `question_delivery` on the
frozen semantics, and every `Verdict.Adequacy` protocol stays strictly in `.symbolicRow`. -/
theorem stage4_no_question_settlement_on_frozen_table :
    (∀ (r : Row) (ell : Label), semantics.report r ≠ .conclusive ell) ∧
    (∀ (i : Verdict.Adequacy.ProtocolId) (ω : (Verdict.Adequacy.protocolOf i).Outcome),
      ((Verdict.Adequacy.protocolOf i).raw ω).domain ≠ .actualSource) ∧
    (∀ (i : Verdict.Adequacy.ProtocolId) (ω : (Verdict.Adequacy.empiricalProtocol i).Outcome),
      ((Verdict.Adequacy.empiricalProtocol i).raw ω).domain ≠ .actualSource) := by
  refine ⟨Verdict.Instances.no_row_conclusive, ?_, ?_⟩
  · exact Verdict.Adequacy.argument_vs_question_separation.2.1
  · intro i ω
    have hdom : ((Verdict.Adequacy.empiricalProtocol i).raw ω).domain =
        ((Verdict.Adequacy.protocolOf i).raw true).domain := by
      simp [Verdict.Adequacy.empiricalProtocol, Verdict.Adequacy.mkEmpiricalProtocol,
        Verdict.Adequacy.empiricalRecord, Verdict.Adequacy.protocolOf, Verdict.Adequacy.mkProtocol]
    rw [hdom]
    exact Verdict.Adequacy.argument_vs_question_separation.2.1 i true

/-- Stage-promotion control 1 (missing premise): a protocol with empty acquisition cannot
supply `AssayEvidence` for any target row. -/
theorem reject_missing_premise_empty_acquisition (i : Verdict.Adequacy.ProtocolId) :
    ¬ AssayEvidence (Verdict.Adequacy.failOnlyProtocol i) i.row
        (Verdict.Adequacy.declaredWidths i i.row) :=
  Verdict.Adequacy.control_empty_acquisition_rejected i

/-- Stage-promotion control 2 (wrong payload): symbolic argument-settlement protocols
(`protocolOf` and `empiricalProtocol`) never carry `.actualSource` question-settlement records,
nor can any conclusive row be exhibited on the frozen table. -/
theorem reject_wrong_payload_symbolic_not_actual
    (i : Verdict.Adequacy.ProtocolId) :
    (∀ ω, ((Verdict.Adequacy.protocolOf i).raw ω).domain ≠ .actualSource) ∧
    (∀ ω, ((Verdict.Adequacy.empiricalProtocol i).raw ω).domain ≠ .actualSource) ∧
    (∀ ell : Label, semantics.report i.row ≠ .conclusive ell) :=
  ⟨stage4_no_question_settlement_on_frozen_table.2.1 i,
   stage4_no_question_settlement_on_frozen_table.2.2 i,
   Verdict.Instances.no_row_conclusive i.row⟩

/-- Stage-promotion control 3 (unresolved branch):
(a) `TO+` maintained assumptions cannot be inferred from a disjoint-control switch witness alone;
(b) no non-direct row is covered or foreclosed on the frozen semantics;
(c) 1,170 / 1,215 rows (including all of Target Families 2–5) are already unconditionally certified
    while the 45 headline rows remain explicitly tracked through their exact `.shadowG` decision bit. -/
theorem reject_unresolved_branch_controls :
    (∃ d r m,
      Records.classify d = .valid r ∧
      r.order = .pos ∧
      Records.Encloses d m ∧
      m ∈ B r ∧
      d.sameMediator = true ∧
      ¬ MaintainedAudit d r m) ∧
    (∀ r : Row, r.mechanism ≠ .direct → ¬ semantics.Covered r ∧ ¬ ForeclosurePredicate r) ∧
    (∀ (family : TargetFamily) (r : Row), family ≠ .sharedPositive → family.Contains r →
      ¬ (r.mechanism = .seqAGBG ∧ r.gie = .pos ∧ r.order = .pos)) := by
  refine ⟨?_, ?_, Verdict.Instances.target_families_2_to_5_unconditional⟩
  · have h := Verdict.Adequacy.control_TO_plus_audit_not_inferred
    exact ⟨HeadlineEmpiricalReturn.commonRecord, HeadlineEmpiricalReturn.headlineRow,
      OriginalDisjointControl.model, h.2.1, rfl, h.2.2.1, h.2.2.2.2.1, h.1, h.2.2.2.2.2.2.1⟩
  intro r hne
  exact ⟨fun hc => hne ((Verdict.Instances.covered_iff_direct r).mp hc),
         fun hf => hne ((Verdict.Instances.foreclosure_iff_direct r).mp hf)⟩

/-- Combined Stage-4 Gate delivery (argument settlement + empirical concentration + all
controls + strict argument-vs-question separation), parameterized solely by the single
open headline `.shadowG` decision bit. -/
def stage4_gate_delivery
    (hHeadline : Membership (OriginalDisjointControl.row .gpt) .shadowG) :=
  And.intro (stage4_argument_delivery_calibrated.{uSource, uIntervention} hHeadline) <|
  And.intro (stage4_argument_delivery_empirical.{uSource, uIntervention} hHeadline) <|
  And.intro Verdict.Instances.verdict_instances_delivery <|
  And.intro Verdict.Adequacy.adequacy_full_delivery <|
  And.intro stage4_no_question_settlement_on_frozen_table <|
  And.intro reject_missing_premise_empty_acquisition <|
  And.intro reject_wrong_payload_symbolic_not_actual
    reject_unresolved_branch_controls

end SixBirdsQGGR.Integration.Stage4Gate
end

#print axioms SixBirdsQGGR.Integration.Stage4Gate.stage4_argument_delivery_calibrated
#print axioms SixBirdsQGGR.Integration.Stage4Gate.stage4_argument_delivery_empirical
#print axioms SixBirdsQGGR.Integration.Stage4Gate.stage4_no_question_settlement_on_frozen_table
#print axioms SixBirdsQGGR.Integration.Stage4Gate.reject_missing_premise_empty_acquisition
#print axioms SixBirdsQGGR.Integration.Stage4Gate.reject_wrong_payload_symbolic_not_actual
#print axioms SixBirdsQGGR.Integration.Stage4Gate.reject_unresolved_branch_controls
#print axioms SixBirdsQGGR.Integration.Stage4Gate.stage4_gate_delivery
