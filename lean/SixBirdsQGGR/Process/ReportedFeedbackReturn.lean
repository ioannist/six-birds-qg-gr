import SixBirdsQGGR.Process.ReportedFeedback

/-! The same feedback experiment has an actual fixed complete controller once
the public classical output is retained as a declared wire. Erasing that wire
recovers the old qubit instruments but cannot preserve all controller outputs. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.ReportedFeedback
open LocalOperation PublicRecord
open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Locality

def recordedFrame (r : LocalFrame.Setting) : Reported Qubit (Qubit×Qubit) Qubit :=
  PublicRecord.recorded (frameReports r)

def controller : History (Qubit×Qubit) Qubit := PublicRecord.controlled reset

theorem controller_complete : controller.complete := PublicRecord.controlled_complete reset reset_complete

theorem recorded_frame_complete (r : LocalFrame.Setting) : (forget (recordedFrame r)).complete :=
  PublicRecord.recorded_complete _ (frame_complete r)

theorem erased_frame_return (r : LocalFrame.Setting) (a : Qubit) (X : CMatrix Qubit Qubit) :
    (PublicRecord.erase (O:=Qubit) (A:=Qubit)).output ((recordedFrame r a).output X)=
      LocalFrame.operation r a X := by
  rw [recordedFrame,PublicRecord.erase_recorded,frame_output]

theorem controller_output_return (r : LocalFrame.Setting) (a : Qubit) (X : CMatrix Qubit Qubit) :
    controller.output ((recordedFrame r a).output X)=(reset a).output (LocalFrame.operation r a X) := by
  rw [controller,recordedFrame,PublicRecord.controlled_recorded,frame_output]

theorem full_feedback_return (r s : LocalFrame.Setting) (a b : Qubit) (X : CMatrix Qubit Qubit) :
    LocalFrame.operation s b (controller.output ((recordedFrame r a).output X))=output r s a b X := by
  rw [controller_output_return]
  rfl

theorem recorded_feedback_complete (r : LocalFrame.Setting) :
    (forget (fun a => compose controller (recordedFrame r a))).complete := by
  change (forget (fun a => compose controller (recordedFrame r a))).effect=1
  rw [forget_effect]
  simp only [compose_effect _ _ controller_complete]
  rw [← forget_effect]
  exact recorded_frame_complete r

/-- Same nonselective quantum operation after erasing the public register. -/
theorem erased_total_signature_same (r t : LocalFrame.Setting) :
    (compose (PublicRecord.erase (O:=Qubit) (A:=Qubit)) (forget (recordedFrame r))).signature=
    (compose (PublicRecord.erase (O:=Qubit) (A:=Qubit)) (forget (recordedFrame t))).signature := by
  apply (signature_eq_iff_output _ _).mpr
  intro X
  simp only [compose_output,recordedFrame,PublicRecord.erase_forget_recorded]
  apply (signature_eq_iff_output (forget (frameReports r)) (forget (frameReports t))).mp
    (by apply Subtype.ext; simp only [forget_signature,frame_signature,LocalFrame.instrument_total])

/-- F45 locality holds for the full report-retaining CP operation. -/
theorem retained_controller_locality :
    LocalToDomain (History.signature (I:=Qubit) (O:=Qubit×Qubit))
      (fun h => (compose controller h).output) := by
  refine ⟨fun M => (compose controller (realize M)).output,?_⟩
  funext h X
  exact ((signature_eq_iff_output _ _).mp
    (compose_signature_congr controller controller (realize h.signature) h rfl (realize_signature _)) X)

end SixBirdsQGGR.Process.ReportedFeedback
