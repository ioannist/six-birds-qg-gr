import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.OriginalClassicalMediator
import SixBirdsQGGR.Verdict.SemanticsClosure
import SixBirdsQGGR.Verdict.OriginalDisjointCoverage

/-! The ordered report of the original positive-force classical-mediator row.
Keep every comparator and the declared compatible-model class. The original
classical mediator supports ShadowQ, and its menu-erased version is an uncovered
compatible model. Positive measured force excludes the earlier null branch. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

namespace SixBirdsQGGR.Verdict.OriginalFourthRowReport
open ConcreteSemantics
open OriginalClassicalMediator (model row)

/-- A concrete compatible residual is obtained from the original mediator
by erasing the recognition menu while preserving its observed data. -/
theorem actual_unclassified (comparator : Comparator) :
    Closure.eraseMenu model ∈ B (row comparator) ∧
    ∀ label, ¬ certificate (row comparator) label (Closure.eraseMenu model) := by
  obtain ⟨first, second, _, distinct⟩ := OriginalClassicalMediator.actual_geometry_fibre_split
  exact Closure.unclassified_of_nondegenerate (row comparator) model
    (OriginalClassicalMediator.actual_compatible comparator) ⟨first, second, distinct⟩
    (OriginalClassicalMediator.original_foreclosure_refuted comparator)

theorem actual_not_covered (comparator : Comparator) :
    ¬ semantics.Covered (row comparator) := by
  intro covered
  obtain ⟨compatible, noCertificate⟩ := actual_unclassified comparator
  obtain ⟨label, proof⟩ := covered (Closure.eraseMenu model) compatible
  exact noCertificate label proof

theorem actual_no_null_compatible (comparator : Comparator) :
    ¬ semantics.NullCompatible (row comparator) := by
  rintro ⟨_, candidate, compatible, null⟩
  have law : NewtonSourceLaw candidate.force := compatible.2.1.2.1
  have forcePos : (1 / 40 : ℝ) + 1 / 1000 < forceSignal candidate := compatible.2.2.1
  rw [OriginalDisjointCoverage.zero_coupling_force candidate law null.1] at forcePos
  norm_num at forcePos

theorem actual_primary_unclassified (comparator : Comparator) :
    semantics.Primary (row comparator) (.undetermined .unclassifiedModel) :=
  ⟨⟨model, OriginalClassicalMediator.actual_compatible comparator⟩,
    actual_no_null_compatible comparator, actual_not_covered comparator⟩

/-- Original fourth-row result for every comparator, including the known
supported label and the model that prevents a conclusive verdict. -/
theorem original_fourth_row_report (comparator : Comparator) :
    Label.shadowQ ∈ V (row comparator) ∧
    (Closure.eraseMenu model ∈ B (row comparator) ∧
      ∀ label, ¬ certificate (row comparator) label (Closure.eraseMenu model)) ∧
    ¬ semantics.NullCompatible (row comparator) ∧
    semantics.report (row comparator) = .undetermined .unclassifiedModel :=
  ⟨OriginalClassicalMediator.original_shadowQ_member comparator, actual_unclassified comparator,
    actual_no_null_compatible comparator,
    (semantics.report_eq_iff _ _).mpr (actual_primary_unclassified comparator)⟩

end SixBirdsQGGR.Verdict.OriginalFourthRowReport
end

#print axioms SixBirdsQGGR.Verdict.OriginalFourthRowReport.actual_unclassified
#print axioms SixBirdsQGGR.Verdict.OriginalFourthRowReport.actual_not_covered
#print axioms SixBirdsQGGR.Verdict.OriginalFourthRowReport.actual_no_null_compatible
#print axioms SixBirdsQGGR.Verdict.OriginalFourthRowReport.actual_primary_unclassified
#print axioms SixBirdsQGGR.Verdict.OriginalFourthRowReport.original_fourth_row_report
