import SixBirdsQGGR.Completion.Stage4BufferedWitness
import SixBirdsQGGR.Integration.Stage4Gate
import SixBirdsQGGR.Completion.OrderPairedReturn
import SixBirdsQGGR.Completion.CheckedFieldControl

/-! Downstream Stage 4 integration return for `ROUTE-STAGE4-BUFFERED-ASSAY-RETURN`.

Directly consumes BOTH:
1. `SixBirdsQGGR.Integration.Stage4Argument.argument_delivery_with_assays` (on the
   buffered all-rows evidence `bufferedAllRowsEvidence` and the registered assay
   family `Assay.registered`, selecting the exact transported buffered witness
   `headlineWitness r` on every headline / `.sharedPositive` target row), and
2. `SixBirdsQGGR.Integration.Stage4Gate.stage4_gate_delivery` (on
   `bufferedHeadlineShadowG`),

alongside `Earned.full_row_return`, `Reasons.ordered_census`,
`Assay.Capability.same_record` (F04 preparation non-descent split), and
`CheckedField.qft_control` (separate F07 §6.2(v) QFT comparator control).
Continuum Stage 3 companions (F16/F18) are intentionally kept separate. -/
noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
open MeasureTheory

namespace SixBirdsQGGR.Completion.Stage4
open Verdict Verdict.ConcreteSemantics Integration.Stage4Argument Integration.Stage4Gate

/-- Preserve the exact proposition proved by a closed delivery term. -/
def statementOf {p : Prop} (_h : p) : Prop := p

/-- Registered assay coverage over all 5 §6.2 target families that explicitly
selects the transported buffered headline witness `headlineWitness r` on every
headline row (including all 3 rows of `TargetFamily.sharedPositive`). -/
theorem buffered_coverage :
    AdequacyProtocolCoverage Assay.registered (fun _ _ => Adequacy.uniformResolution) := by
  intro family r hr
  by_cases h : Headline r
  · exact Or.inr ⟨⟨(r, headlineWitness r), headlineWitness_eligible r h⟩,
      (headlineWitness_sharp_acquisition r h).2.1⟩
  · exact Assay.coverage family r hr

theorem buffered_audits (i : Assay.Experiment) :
    ProtocolEvidence (Assay.registered i) :=
  (Assay.acquisition i.val.1 i.val.2 i.property).1

/-- Primary frozen consumer `argument_delivery_with_assays` instantiated at closed
universe level 0 on `bufferedAllRowsEvidence` and `Assay.registered` with
`buffered_coverage`. -/
def bufferedAssayDelivery :=
  argument_delivery_with_assays.{0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0}
    bufferedAllRowsEvidence Assay.registered (fun _ _ => Adequacy.uniformResolution)
    buffered_coverage buffered_audits

/-- Frozen `stage4_gate_delivery` instantiated at closed universe level 0 on
`bufferedHeadlineShadowG`. -/
def bufferedGateDelivery :=
  stage4_gate_delivery.{0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0}
    bufferedHeadlineShadowG

/-- Integrated argument-vs-question separation across BOTH reporting rules and ALL
THREE protocol families (calibrated, empirical, and `Assay.registered`). -/
def NoQuestionSettlementIntegrated : Prop :=
  (∀ (r : Row) (ell : Label), semantics.report r ≠ .conclusive ell) ∧
  (∀ (r : Row) (ell : Label), Earned.audited.report r ≠ .conclusive ell) ∧
  (∀ (i : Verdict.Adequacy.ProtocolId) (ω : (Verdict.Adequacy.protocolOf i).Outcome),
    ((Verdict.Adequacy.protocolOf i).raw ω).domain ≠ .actualSource) ∧
  (∀ (i : Verdict.Adequacy.ProtocolId) (ω : (Verdict.Adequacy.empiricalProtocol i).Outcome),
    ((Verdict.Adequacy.empiricalProtocol i).raw ω).domain ≠ .actualSource) ∧
  (∀ (i : Assay.Experiment) (ω : (Assay.registered i).Outcome),
    ((Assay.registered i).raw ω).domain ≠ .actualSource)

theorem stage4_no_question_settlement_integrated : NoQuestionSettlementIntegrated := by
  refine ⟨stage4_no_question_settlement_on_frozen_table.1,
    fun r => (Earned.full_row_return r).2.2.2,
    stage4_no_question_settlement_on_frozen_table.2.1,
    stage4_no_question_settlement_on_frozen_table.2.2, ?_⟩
  intro i ω hdom
  cases hdom

/-- Closed Stage 4 integration return theorem combining:
- `argument_delivery_with_assays` on `bufferedAllRowsEvidence` and `Assay.registered`,
- `stage4_gate_delivery` on `bufferedHeadlineShadowG`,
- the uniform 45-row same-model buffered headline assay theorem (`buffered_headline_assay_acquisition`),
- the explicit `.sharedPositive` same-model buffered assay binding,
- the full strengthened `Earned.audited` row return (`Earned.full_row_return`),
- the dual-domain primary-reason census (`Reasons.ordered_census`),
- the F04 preparation non-descent split (`Assay.Capability.same_record`),
- the separate F07 §6.2(v) QFT comparator control (`CheckedField.qft_control`), and
- integrated argument-vs-question separation across all three protocol families. -/
theorem stage4_buffered_return :
    statementOf bufferedAssayDelivery ∧
    statementOf bufferedGateDelivery ∧
    statementOf buffered_headline_assay ∧
    (∀ r : Row, TargetFamily.sharedPositive.Contains r →
      Headline r ∧
      Assay.Eligible r (headlineWitness r) ∧
      AssayEvidence (Assay.protocol r (headlineWitness r)) r Adequacy.uniformResolution) ∧
    statementOf Earned.full_row_return ∧
    statementOf Reasons.ordered_census ∧
    statementOf Assay.Capability.same_record ∧
    CheckedField.Control ∧
    NoQuestionSettlementIntegrated := by
  refine ⟨bufferedAssayDelivery, bufferedGateDelivery, buffered_headline_assay,
    ?_, Earned.full_row_return, Reasons.ordered_census, Assay.Capability.same_record,
    CheckedField.qft_control, stage4_no_question_settlement_integrated⟩
  intro r hr
  have hh : Headline r := ⟨hr.2.1, hr.2.2.1, hr.2.2.2.1⟩
  have hrow := buffered_headline_assay.2 r hh
  exact ⟨hh, hrow.2.2.2.2.2.2.1, hrow.2.2.2.2.2.2.2.2.1⟩

#print axioms buffered_coverage
#print axioms stage4_no_question_settlement_integrated
#print axioms stage4_buffered_return

end SixBirdsQGGR.Completion.Stage4
