import SixBirdsQGGR.Verdict.Completion.D2Row
import SixBirdsQGGR.Verdict.Positive.Settlement

/-! The two existing argument deliveries with the same actual D2 comparator
    control made explicit. This does not upgrade the scope of the assays. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
namespace SixBirdsQGGR.Verdict.Completion.D2
universe uSource uIntervention

def with_calibrated :=
  And.intro Positive.calibrated_return.{uSource, uIntervention} dispute_control

def with_empirical :=
  And.intro Positive.empirical_return.{uSource, uIntervention} dispute_control

def with_gate :=
  And.intro Positive.stage4_return.{uSource, uIntervention}
    (And.intro dispute_control Mediation.D2ActualAdapters.QFT.valid_dilation_counterinstance)

end SixBirdsQGGR.Verdict.Completion.D2

#print axioms SixBirdsQGGR.Verdict.Completion.D2.number
#print axioms SixBirdsQGGR.Verdict.Completion.D2.letter
#print axioms SixBirdsQGGR.Verdict.Completion.D2.decode
#print axioms SixBirdsQGGR.Verdict.Completion.D2.encode
#print axioms SixBirdsQGGR.Verdict.Completion.D2.alphabet7
#print axioms SixBirdsQGGR.Verdict.Completion.D2.transport
#print axioms SixBirdsQGGR.Verdict.Completion.D2.state_transport
#print axioms SixBirdsQGGR.Verdict.Completion.D2.Local
#print axioms SixBirdsQGGR.Verdict.Completion.D2.Mat
#print axioms SixBirdsQGGR.Verdict.Completion.D2.xProj
#print axioms SixBirdsQGGR.Verdict.Completion.D2.reverseProj
#print axioms SixBirdsQGGR.Verdict.Completion.D2.zProj
#print axioms SixBirdsQGGR.Verdict.Completion.D2.P
#print axioms SixBirdsQGGR.Verdict.Completion.D2.angle
#print axioms SixBirdsQGGR.Verdict.Completion.D2.root
#print axioms SixBirdsQGGR.Verdict.Completion.D2.projector
#print axioms SixBirdsQGGR.Verdict.Completion.D2.operation
#print axioms SixBirdsQGGR.Verdict.Completion.D2.exp_angle
#print axioms SixBirdsQGGR.Verdict.Completion.D2.H
#print axioms SixBirdsQGGR.Verdict.Completion.D2.hermitian
#print axioms SixBirdsQGGR.Verdict.Completion.D2.propagate
#print axioms SixBirdsQGGR.Verdict.Completion.D2.core
#print axioms SixBirdsQGGR.Verdict.Completion.D2.point
#print axioms SixBirdsQGGR.Verdict.Completion.D2.model
#print axioms SixBirdsQGGR.Verdict.Completion.D2.row
#print axioms SixBirdsQGGR.Verdict.Completion.D2.lengths
#print axioms SixBirdsQGGR.Verdict.Completion.D2.generations
#print axioms SixBirdsQGGR.Verdict.Completion.D2.all_allowed
#print axioms SixBirdsQGGR.Verdict.Completion.D2.initial_return
#print axioms SixBirdsQGGR.Verdict.Completion.D2.native_return
#print axioms SixBirdsQGGR.Verdict.Completion.D2.physical_return
#print axioms SixBirdsQGGR.Verdict.Completion.D2.detector
#print axioms SixBirdsQGGR.Verdict.Completion.D2.opposite
#print axioms SixBirdsQGGR.Verdict.Completion.D2.compatible
#print axioms SixBirdsQGGR.Verdict.Completion.D2.dispute_control
#print axioms SixBirdsQGGR.Verdict.Completion.D2.with_calibrated
#print axioms SixBirdsQGGR.Verdict.Completion.D2.with_empirical
#print axioms SixBirdsQGGR.Verdict.Completion.D2.with_gate
