import SixBirdsQGGR.Process.OperationContexts
import SixBirdsQGGR.Process.LocalInstrument

/-! The actual sixteen calibrated local instruments inhabit the complete
history domain used in F45. Their public outcomes, hidden row copies and
chronological words return the existing trusted CP maps exactly. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.LocalOperation

def frameReports (r : LocalFrame.Setting) : Reported Qubit Qubit Qubit :=
  fun o => ofFamily (LocalFrame.instrumentKraus r o)

theorem frame_signature (r : LocalFrame.Setting) (o : Qubit) :
    (frameReports r o).signature.val=LocalFrame.instrument r o := by
  rw [frameReports,ofFamily_choi,LocalFrame.instrument_kraus_return]

theorem frame_output (r : LocalFrame.Setting) (o : Qubit) (X : CMatrix Qubit Qubit) :
    (frameReports r o).output X=LocalFrame.operation r o X :=
  ofFamily_output (LocalFrame.instrumentKraus r o) X

theorem frame_complete (r : LocalFrame.Setting) : (forget (frameReports r)).complete := by
  change (forget (frameReports r)).effect=1
  rw [forget_effect]
  simp only [frameReports,ofFamily_effect]
  exact LocalFrame.instrument_kraus_complete r

def frameInstrument (r : LocalFrame.Setting) :
    CompleteReports (I:=Qubit) (O:=Qubit) (A:=Qubit) := ⟨frameReports r,frame_complete r⟩

theorem frame_instrument_return (r : LocalFrame.Setting) (o : Qubit) :
    ((instrumentSignature (frameInstrument r)).val o).val=LocalFrame.instrument r o := frame_signature r o

theorem frame_forget_output (r : LocalFrame.Setting) (X : CMatrix Qubit Qubit) :
    (forget (frameReports r)).output X=∑ o, LocalFrame.operation r o X := by
  rw [forget_output]
  simp only [frame_output]

theorem frame_report_word_complete (gs : Qubit → List (History Qubit Qubit))
    (hg : ∀ o g, g∈gs o → g.complete) (r : LocalFrame.Setting) :
    (forget (reportWords gs (frameReports r))).complete :=
  report_words_complete gs _ hg (frame_complete r)

end SixBirdsQGGR.Process.LocalOperation
