import SixBirdsQGGR.Integration.Stage4Argument
import SixBirdsQGGR.Verdict.SharedShadowQHeadline

/-! Fill the decided fields of the original headline consumer with the
checked witnesses. The geometry-shadow classification is the remaining
input for this row at each comparator. -/

noncomputable section
set_option autoImplicit false

namespace SixBirdsQGGR.Integration.Stage4HeadlineRows

open Verdict Verdict.ConcreteSemantics Stage4Argument

/-- Original positive headline evidence, with the last membership supplied
as a proof at the original unrestricted row. -/
def rowEvidence (comparator : Comparator)
    (geometryShadow : Membership (OriginalDisjointControl.row comparator) .shadowG) :
    RowEvidence (OriginalDisjointControl.row comparator) where
  inhabitation := .inhabited OriginalTOPlusCore.model OriginalTOPlusCore.actual_compatible
  modelCoverage := .residual OriginalDisjointControl.model
    (OriginalDisjointControl.actual_compatible comparator)
    (OriginalDisjointCoverage.all_labels_fail comparator)
  membership
    | .join => .supported OriginalTOPlusCore.model OriginalTOPlusCore.actual_compatible
        OriginalTOPlusCore.JoinReturn.actual_JoinPredicate
    | .shadowQ => .supported SharedShadowQNative.model
        (SharedShadowQHeadline.actual_compatible comparator) SharedShadowQCertificate.actual_shadowQ
    | .shadowG => geometryShadow
    | .foreclosure => .excluded fun _ _ certificate =>
        OriginalDisjointCoverage.no_foreclosure comparator certificate

end SixBirdsQGGR.Integration.Stage4HeadlineRows

#print axioms SixBirdsQGGR.Integration.Stage4HeadlineRows.rowEvidence
