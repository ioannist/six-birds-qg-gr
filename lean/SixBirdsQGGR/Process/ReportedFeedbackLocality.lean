import SixBirdsQGGR.Process.ReportedFeedbackReturn

/-! Actual F45 split and repair for an erased report register. The pair uses
trusted LocalFrame instruments and a fixed complete controller; the report
wire changes the operation interface, not the number of laboratory calls. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.ReportedFeedback
open LocalOperation PublicRecord
open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Locality

def fullHistory (r : LocalFrame.Setting) : History Qubit (Qubit×Qubit) := forget (recordedFrame r)

def erasedInterface (h : History Qubit (Qubit×Qubit)) : Signature (I:=Qubit) (O:=Qubit) :=
  (compose (PublicRecord.erase (O:=Qubit) (A:=Qubit)) h).signature

def continuedOutput (h : History Qubit (Qubit×Qubit)) : CMatrix Qubit Qubit → CMatrix Qubit Qubit :=
  (compose controller h).output

theorem erased_interface_surjective : Function.Surjective erasedInterface := by
  intro M
  refine ⟨compose (PublicRecord.tagged (O:=Qubit) (0:Qubit)) (realize M),?_⟩
  have hs : (compose (PublicRecord.erase (O:=Qubit) (A:=Qubit))
      (compose (PublicRecord.tagged (O:=Qubit) (0:Qubit)) (realize M))).signature=(realize M).signature := by
    apply (signature_eq_iff_output _ _).mpr
    intro X
    rw [compose_output,compose_output,PublicRecord.tagged_output,PublicRecord.erase_tagged]
  exact hs.trans (realize_signature M)

theorem same_erased_interface : erasedInterface (fullHistory 0)=erasedInterface (fullHistory 2) :=
  erased_total_signature_same 0 2

theorem feedback_marginal_return (r : LocalFrame.Setting) :
    Matrix.trace (LocalFrame.operation 0 0 (controller.output ((fullHistory r).output LocalOperation.Controls.zeroState)))=
      marginal r := by
  have hB (Y : CMatrix Qubit Qubit) : LocalFrame.operation 0 0 Y=(frameReports 0 0).output Y :=
    (frame_output 0 0 Y).symm
  rw [hB]
  simp only [fullHistory,forget_output,PublicRecord.output_sum]
  rw [Matrix.trace_sum]
  simp only [frame_output,controller_output_return]
  rfl

theorem continued_outputs_differ : continuedOutput (fullHistory 0)≠continuedOutput (fullHistory 2) := by
  intro he
  have hf := congrFun he LocalOperation.Controls.zeroState
  change (compose controller (fullHistory 0)).output _=(compose controller (fullHistory 2)).output _ at hf
  simp only [compose_output] at hf
  have hp := congrArg (fun Y => Matrix.trace (LocalFrame.operation 0 0 Y)) hf
  dsimp only at hp
  rw [feedback_marginal_return,feedback_marginal_return] at hp
  exact marginals_differ hp

theorem erased_feedback_obstruction :
    LocalityObstruction erasedInterface continuedOutput (fullHistory 0,fullHistory 2) :=
  ⟨same_erased_interface,continued_outputs_differ⟩

theorem erased_feedback_not_local : ¬LocalToDomain erasedInterface continuedOutput := by
  rintro ⟨bar,hbar⟩
  have h0 := congrFun hbar (fullHistory 0)
  have h2 := congrFun hbar (fullHistory 2)
  exact continued_outputs_differ (h0.symm.trans ((congrArg bar same_erased_interface).trans h2))

theorem erased_feedback_obstruction_nonempty : ¬LocalityObstructionEmpty erasedInterface continuedOutput := by
  intro h
  exact erased_feedback_not_local ((locality_iff_no_obstruction _ _ erased_interface_surjective).mpr h)

theorem retained_feedback_no_obstruction :
    LocalityObstructionEmpty (History.signature (I:=Qubit) (O:=Qubit×Qubit))
      (fun h => (compose controller h).output) :=
  (locality_iff_no_obstruction _ _ signature_surjective).mp retained_controller_locality

theorem frame_total_signature_same (r t : LocalFrame.Setting) :
    (forget (frameReports r)).signature=(forget (frameReports t)).signature := by
  apply Subtype.ext
  simp only [forget_signature,frame_signature,LocalFrame.instrument_total]

/-- A fixed channel acting only on the bare quantum output retains equality. -/
theorem terminal_report_control (r t : LocalFrame.Setting) (g : History Qubit Qubit)
    (X : CMatrix Qubit Qubit) :
    (compose g (forget (frameReports r))).output X=(compose g (forget (frameReports t))).output X :=
  (signature_eq_iff_output _ _).mp
    (compose_signature_congr g g _ _ rfl (frame_total_signature_same r t)) X

end SixBirdsQGGR.Process.ReportedFeedback
