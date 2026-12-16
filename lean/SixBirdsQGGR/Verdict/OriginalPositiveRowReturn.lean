import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.OriginalShadowQWitness
import SixBirdsQGGR.Verdict.OriginalShadowGControl
import SixBirdsQGGR.Verdict.SemanticsClosure
import SixBirdsQGGR.Verdict.OriginalDisjointCoverage

/-! Exact original positive TO-minus row return. The three lower witnesses,
the lawful non-foreclosure witness and the uncovered actual model are existing
original-domain constructions. Only their finite supported-set return and the
ordered primary report are assembled here. In particular, the proposed
two-label equality stays refuted; the row and model universe are unchanged. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped Classical

namespace SixBirdsQGGR.Verdict.OriginalPositiveRowReturn
open ConcreteSemantics

/-- Exact existential support in the unchanged MED+/seqAGBG/GIE+/TO-minus/CQ-minus/GPT
row. Labels need not be exclusive on models; the upper bound only excludes
the fourth constructor, using the accepted lawful original member. -/
theorem actual_supported_exact :
    V PositivePackage.Physics.row = {Label.join,Label.shadowQ,Label.shadowG} := by
  apply Set.ext
  intro ell
  constructor
  · intro hell
    cases ell with
    | join => simp
    | shadowQ => simp
    | shadowG => simp
    | foreclosure =>
      obtain ⟨m,_,hcert⟩ :=
        (existential_return PositivePackage.Physics.row Label.foreclosure).mp hell
      exact False.elim (Closure.actual_not_foreclosure hcert)
  · intro hell
    cases ell with
    | join => exact PositivePackage.Core.original_positive_strict_row.2.2
    | shadowQ => exact OriginalShadowQ.original_shadowQ_membership.2.2
    | shadowG => exact OriginalShadowGControl.original_shadowG_membership.2.2
    | foreclosure => simp at hell

/-- Every compatible original model has positive measured force. Its admitted
Newton source law makes zero coupling force-free, so no null description can
take priority over the actual failure of model coverage. -/
theorem actual_no_null_compatible :
    ¬ semantics.NullCompatible PositivePackage.Physics.row := by
  rintro ⟨_,m,hm,hnull⟩
  have hn : NewtonSourceLaw m.force := hm.2.1.2.1
  have hf : (1/40 : ℝ)+1/1000 < forceSignal m := hm.2.2.1
  rw [OriginalDisjointCoverage.zero_coupling_force m hn hnull.1] at hf
  norm_num at hf

/-- Actual nonemptiness and no-null are established before applying the
accepted actual coverage obstruction. This is the ordered primary branch,
which precedes the multiple-supported-label branch. -/
theorem actual_primary_unclassified :
    semantics.Primary PositivePackage.Physics.row (.undetermined .unclassifiedModel) :=
  ⟨⟨PositivePackage.Frame.model,PositivePackage.Core.actual_compatible⟩,
    actual_no_null_compatible,Closure.actual_not_covered⟩

theorem actual_report_unclassified :
    semantics.report PositivePackage.Physics.row = .undetermined .unclassifiedModel :=
  (semantics.report_eq_iff _ _).mpr actual_primary_unclassified

/-- One original-row delivery: exact existential support and ordered report,
with the actual lawful/non-foreclosure and uncovered-model controls. The
accepted ShadowG countermodel continues to refute the proposed two-label
equality and continues to fail GPT classicality. This does not assert whole
V2.V.ROWS coverage or realize its separate named physical hybrid family. -/
theorem original_positive_row_delivery :
    V PositivePackage.Physics.row = {Label.join,Label.shadowQ,Label.shadowG} ∧
    V PositivePackage.Physics.row ≠ {Label.shadowQ,Label.join} ∧
    LawfulCompatible PositivePackage.Physics.row PositivePackage.Frame.model ∧
    ¬ ForeclosurePredicate PositivePackage.Physics.row ∧
    (Closure.positiveUnclassified ∈ B PositivePackage.Physics.row ∧
      ∀ ell, ¬ certificate PositivePackage.Physics.row ell Closure.positiveUnclassified) ∧
    (OriginalShadowGControl.model ∈ B PositivePackage.Physics.row ∧
      ShadowGPredicate OriginalShadowGControl.model ∧
      ¬ classicality .gpt OriginalShadowGControl.model) ∧
    ¬ semantics.NullCompatible PositivePackage.Physics.row ∧
    ¬ semantics.Covered PositivePackage.Physics.row ∧
    semantics.Primary PositivePackage.Physics.row (.undetermined .unclassifiedModel) ∧
    semantics.report PositivePackage.Physics.row = .undetermined .unclassifiedModel :=
  ⟨actual_supported_exact,OriginalShadowGControl.proposed_supported_equality_false,
    Closure.actual_original_lawful_member,Closure.actual_not_foreclosure,
    ⟨Closure.actual_compatible,Closure.actual_all_labels_fail⟩,
    ⟨OriginalShadowGControl.actual_compatible,OriginalShadowGControl.actual_shadowG,
      OriginalShadowGControl.not_gpt_classical⟩,
    actual_no_null_compatible,Closure.actual_not_covered,
    actual_primary_unclassified,actual_report_unclassified⟩

end SixBirdsQGGR.Verdict.OriginalPositiveRowReturn
end

#print axioms SixBirdsQGGR.Verdict.OriginalPositiveRowReturn.actual_supported_exact
#print axioms SixBirdsQGGR.Verdict.OriginalPositiveRowReturn.actual_no_null_compatible
#print axioms SixBirdsQGGR.Verdict.OriginalPositiveRowReturn.actual_primary_unclassified
#print axioms SixBirdsQGGR.Verdict.OriginalPositiveRowReturn.actual_report_unclassified
#print axioms SixBirdsQGGR.Verdict.OriginalPositiveRowReturn.original_positive_row_delivery
