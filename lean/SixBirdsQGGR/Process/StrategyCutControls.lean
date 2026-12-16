import SixBirdsQGGR.Process.StrategyCutWitness

/-! A report copied before a slot must survive even when that slot resets the
quantum system. Both complete continuations and their erasure are constructed. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.StrategyCut.Controls
open LocalOperation

def recordSource (a : Qubit) : CMatrix (Qubit×Qubit) (Qubit×Qubit) :=
  PublicRecord.tag (O:=Qubit) a*LocalOperation.Controls.zeroState*
    (PublicRecord.tag (O:=Qubit) a).conjTranspose

def afterReset (a : Qubit) : CMatrix (Qubit×Qubit) (Qubit×Qubit) :=
  (RecordMemory.lift (R:=Qubit) (ReportedFeedback.reset 0)).output (recordSource a)

theorem reset_retains_record (a : Qubit) : afterReset a=recordSource a := by
  rw [afterReset,recordSource,RecordMemory.lift_tagged,ReportedFeedback.reset_output]
  simp only [LocalOperation.Controls.zero_trace,one_smul]
  rfl

theorem erased_equal (a : Qubit) :
    (PublicRecord.erase (O:=Qubit) (A:=Qubit)).output (afterReset a)=LocalOperation.Controls.zeroState := by
  rw [reset_retains_record,recordSource,PublicRecord.erase_tagged]

def future := PublicRecord.controlled (fun a : Qubit => ReportedFeedback.reset a)

theorem future_return (a : Qubit) : future.output (afterReset a)=ReportedFeedback.basis a := by
  rw [reset_retains_record,future,recordSource,PublicRecord.controlled_tagged,ReportedFeedback.reset_output]
  simp [LocalOperation.Controls.zero_trace]

theorem future_distinct : future.output (afterReset 0)≠future.output (afterReset 1) := by
  rw [future_return,future_return]
  intro he
  have h := congrArg (fun X : CMatrix Qubit Qubit => X 0 0) he
  norm_num [ReportedFeedback.basis,Matrix.single_apply] at h

theorem no_erased_future : ¬∃ f : CMatrix Qubit Qubit → CMatrix Qubit Qubit,
    ∀ a : Qubit,f ((PublicRecord.erase (O:=Qubit) (A:=Qubit)).output (afterReset a))=
      future.output (afterReset a) := by
  rintro ⟨f,h⟩
  apply future_distinct
  rw [← h 0,← h 1,erased_equal,erased_equal]

end SixBirdsQGGR.Process.StrategyCut.Controls
