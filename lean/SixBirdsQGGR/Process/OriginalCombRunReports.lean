import SixBirdsQGGR.Process.OriginalCombProtocols

/-! Complete laboratory/final-program reports for one prepared invocation.
The final program may depend on the earlier declared lab reports. This is
observation after the closed comb, not an undeclared report input to its link.
The full classical record survives arbitrary later CP readouts. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.OriginalClosedComb
open LocalOperation Operational

abbrev RunReports (A B:Controller.Program Qubit Qubit)
    (T:Controller.Reports A → Controller.Reports B → Controller.Program Final Final) :=
  (a:Controller.Reports A) × (b:Controller.Reports B) × Controller.Reports (T a b)

instance runReportsFintype (A B:Controller.Program Qubit Qubit)
    (T:Controller.Reports A → Controller.Reports B → Controller.Program Final Final) :
    Fintype (RunReports A B T) := inferInstanceAs
      (Fintype ((a:Controller.Reports A) × (b:Controller.Reports B) × Controller.Reports (T a b)))
instance runReportsDecidableEq (A B:Controller.Program Qubit Qubit)
    (T:Controller.Reports A → Controller.Reports B → Controller.Program Final Final) :
    DecidableEq (RunReports A B T) := Classical.decEq _

variable {P₀ P₁ P₂ P₃ F E D : Type}
  [Fintype P₀] [Fintype P₁] [Fintype P₂] [Fintype P₃] [Fintype F]
  [Fintype E] [Fintype D]
  [DecidableEq P₀] [DecidableEq P₁] [DecidableEq P₂] [DecidableEq P₃]
  [DecidableEq F] [DecidableEq E] [DecidableEq D]
  (C:Data P₀ P₁ P₂ P₃ F E D) (reverse:Bool)
  (A B:Controller.Program Qubit Qubit)
  (T:Controller.Reports A → Controller.Reports B → Controller.Program Final Final)

def nativePath (p:RunReports A B T) : CMatrix Final Final :=
  (Controller.leaf (T p.1 p.2.1) p.2.2).output (programOutput C reverse A B p.1 p.2.1)

def processPath (W:CMatrix Wire Wire) (p:RunReports A B T) : CMatrix Final Final :=
  (Controller.leaf (T p.1 p.2.1) p.2.2).output (Operational.History.Output.processOutput
    (Controller.leaf A p.1).signature.val (Controller.leaf B p.2.1).signature.val W)

theorem path_return (p:RunReports A B T) :
    nativePath C reverse A B T p=processPath A B T (matrix C reverse) p :=
  program_return C reverse A B p.1 p.2.1 (T p.1 p.2.1) p.2.2

def recordedNative : CMatrix (Final×RunReports A B T) (Final×RunReports A B T) :=
  ∑ p:RunReports A B T,PublicRecord.tag (O:=Final) p*nativePath C reverse A B T p*
    (PublicRecord.tag (O:=Final) p).conjTranspose

def recordedProcess (W:CMatrix Wire Wire) :
    CMatrix (Final×RunReports A B T) (Final×RunReports A B T) :=
  ∑ p:RunReports A B T,PublicRecord.tag (O:=Final) p*processPath A B T W p*
    (PublicRecord.tag (O:=Final) p).conjTranspose

theorem recorded_return : recordedNative C reverse A B T=recordedProcess A B T (matrix C reverse) := by
  simp only [recordedNative,recordedProcess,path_return]

theorem recorded_future_return {O:Type} [Fintype O] [DecidableEq O]
    (g:History (Final×RunReports A B T) O) :
    g.output (recordedNative C reverse A B T)=g.output (recordedProcess A B T (matrix C reverse)) := by
  rw [recorded_return]

theorem all_readouts_return {V:Type*} [AddCommMonoid V]
    (readout:RunReports A B T → CMatrix Final Final → V) :
    (∑ p:RunReports A B T,readout p (nativePath C reverse A B T p))=
      ∑ p:RunReports A B T,readout p (processPath A B T (matrix C reverse) p) := by
  simp only [path_return]

theorem recorded_erasure : (PublicRecord.erase (O:=Final) (A:=RunReports A B T)).output
    (recordedNative C reverse A B T)=∑ p:RunReports A B T,nativePath C reverse A B T p := by
  classical
  simp only [recordedNative,PublicRecord.output_sum,PublicRecord.erase_tagged]

theorem complete_output_trace (a b:History Qubit Qubit) (ha:a.complete) (hb:b.complete) :
    Matrix.trace (output C reverse a b)=1 := by
  rw [output,UnitaryPorts.action_trace]
  cases reverse <;> dsimp [native,chronology,History.output]
  · rw [trace_krausMap _ C.closing_complete,
      trace_krausMap _ (UnitaryPorts.lift_complete C.secondIn C.secondOut b hb),
      trace_krausMap _ C.between_complete,
      trace_krausMap _ (UnitaryPorts.lift_complete C.firstIn C.firstOut a ha)]
    exact C.initial.trace_one
  · rw [trace_krausMap _ C.closing_complete,
      trace_krausMap _ (UnitaryPorts.lift_complete C.secondIn C.secondOut a ha),
      trace_krausMap _ C.between_complete,
      trace_krausMap _ (UnitaryPorts.lift_complete C.firstIn C.firstOut b hb)]
    exact C.initial.trace_one

theorem laboratory_reports_normalized :
    (∑ a:Controller.Reports A,∑ b:Controller.Reports B,
      Matrix.trace (programOutput C reverse A B a b))=1 := by
  have hp (a b:History Qubit Qubit) : Matrix.trace (output C reverse a b)=
      bornFinal a.signature.val b.signature.val 1 (matrix C reverse) := by
    simpa only [Matrix.one_mul] using native_pairing C reverse a b 1
  simp only [programOutput,hp]
  simp_rw [← MeasurementReturn.born_sum_right]
  rw [← MeasurementReturn.born_sum_left]
  change bornFinal (∑ a,(Controller.leaf A a).signature.val)
    (∑ b,(Controller.leaf B b).signature.val) 1 (matrix C reverse)=1
  rw [← forget_signature,← forget_signature]
  change bornFinal (Controller.total A).signature.val
    (Controller.total B).signature.val 1 (matrix C reverse)=1
  rw [← hp (Controller.total A) (Controller.total B)]
  exact complete_output_trace C reverse (Controller.total A) (Controller.total B)
    (Controller.total_complete A) (Controller.total_complete B)

theorem all_reports_normalized :
    (∑ p:RunReports A B T,Matrix.trace (nativePath C reverse A B T p))=1 := by
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_sigma,nativePath]
  have ht (a:Controller.Reports A) (b:Controller.Reports B) :
      (∑ t:Controller.Reports (T a b),Matrix.trace ((Controller.leaf (T a b) t).output
        (programOutput C reverse A B a b)))=Matrix.trace (programOutput C reverse A B a b) := by
    rw [← Matrix.trace_sum,Controller.report_forget,Controller.evaluate_trace]
  simp only [ht]
  exact laboratory_reports_normalized C reverse A B

end SixBirdsQGGR.Process.OriginalClosedComb
