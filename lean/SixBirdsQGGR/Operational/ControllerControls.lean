import SixBirdsQGGR.Operational.ControllerUpdates
import SixBirdsQGGR.Process.ReportedFeedbackFinal

/-! Concrete report-sensitive and retained-wire controls for the generic
compiler. The trusted A operations here are constants in a diagnostic program,
not undeclared extra calls to an unknown laboratory slot. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.Controller.Controls
open Process Process.LocalOperation Process.ReportedFeedback

def feedback (r : LocalFrame.Setting) : Program Qubit Qubit :=
  .step (frameReports r) (frame_complete r) (fun a => .halt (reset a) (reset_complete a))

def retained (r : LocalFrame.Setting) : Program Qubit (Qubit×Qubit) :=
  .halt (forget (recordedFrame r)) (recorded_frame_complete r)

theorem feedback_output (r : LocalFrame.Setting) (X : CMatrix Qubit Qubit) :
    evaluate (feedback r) X=controller.output ((forget (recordedFrame r)).output X) := by
  simp only [feedback,evaluate,forget_output,PublicRecord.output_sum,controller_output_return,frame_output]

theorem retained_post_return (r : LocalFrame.Setting) (X : CMatrix Qubit Qubit) :
    evaluate (post (retained r) controller controller_complete) X=evaluate (feedback r) X := by
  rw [post_output,feedback_output]
  rfl

theorem feedback_marginal (r : LocalFrame.Setting) :
    Matrix.trace (LocalFrame.operation 0 0 (evaluate (feedback r) LocalOperation.Controls.zeroState))=marginal r := by
  rw [feedback_output]
  exact feedback_marginal_return r

theorem feedback_zero :
    Matrix.trace (LocalFrame.operation 0 0 (evaluate (feedback 0) LocalOperation.Controls.zeroState))=1/4 :=
  (feedback_marginal 0).trans marginal_zero

theorem feedback_two :
    Matrix.trace (LocalFrame.operation 0 0 (evaluate (feedback 2) LocalOperation.Controls.zeroState))=0 :=
  (feedback_marginal 2).trans marginal_two

theorem compiled_feedback_distinct : (total (feedback 0)).signature≠(total (feedback 2)).signature := by
  intro he
  have ho := total_no_obstruction _ _ he LocalOperation.Controls.zeroState
  have hs := congrArg (fun Y => Matrix.trace (LocalFrame.operation 0 0 Y)) ho
  dsimp only at hs
  rw [feedback_zero,feedback_two] at hs
  norm_num at hs

theorem retained_erasure_equal (X : CMatrix Qubit Qubit) :
    (PublicRecord.erase (O:=Qubit) (A:=Qubit)).output (evaluate (retained 0) X)=
      (PublicRecord.erase (O:=Qubit) (A:=Qubit)).output (evaluate (retained 2) X) := by
  simpa only [retained,evaluate,compose_output] using
    (signature_eq_iff_output _ _).mp (erased_total_signature_same 0 2) X

theorem retained_after_controller_distinct :
    (total (post (retained 0) controller controller_complete)).signature≠
      (total (post (retained 2) controller controller_complete)).signature := by
  intro he
  apply compiled_feedback_distinct
  apply (signature_eq_iff_output _ _).mpr
  intro X
  rw [output_return,output_return]
  rw [← retained_post_return,← retained_post_return]
  exact total_no_obstruction _ _ he X

end SixBirdsQGGR.Operational.Controller.Controls
