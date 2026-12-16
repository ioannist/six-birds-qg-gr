import SixBirdsQGGR.Process.OperationUpdates

/-! Public outcomes remain separate from hidden Kraus labels. Grouping,
forgetting and report-dependent finite updates preserve the full CP quotient.
Every PSD outcome family with a TP total has an actual complete realization. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.LocalOperation
variable {I O A : Type*} [Fintype I] [Fintype O] [Fintype A]
  [DecidableEq I] [DecidableEq O]

abbrev Reported (I O A : Type*) := A → History I O
abbrev ReportedSignature := A → Signature (I:=I) (O:=O)

def reportSignature (h : Reported I O A) : ReportedSignature (I:=I) (O:=O) (A:=A) :=
  fun a => (h a).signature

def realizeReports (M : ReportedSignature (I:=I) (O:=O) (A:=A)) : Reported I O A :=
  fun a => realize (M a)

theorem realize_reports_signature (M : ReportedSignature (I:=I) (O:=O) (A:=A)) :
    reportSignature (realizeReports M)=M := by
  funext a
  exact realize_signature (M a)

theorem report_signature_surjective :
    Function.Surjective (reportSignature (I:=I) (O:=O) (A:=A)) :=
  fun M => ⟨realizeReports M,realize_reports_signature M⟩

def forget (h : Reported I O A) : History I O :=
  ofFamily (fun r : (a : A) × Fin (h a).count => (h r.1).operator r.2)

theorem forget_signature (h : Reported I O A) :
    (forget h).signature.val=∑ a, (h a).signature.val := by
  rw [forget,ofFamily_choi]
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [History.signature,sourceChoi_entry,Fintype.sum_sigma,Matrix.sum_apply]

theorem forget_effect (h : Reported I O A) : (forget h).effect=∑ a, (h a).effect := by
  rw [forget,ofFamily_effect]
  simp only [History.effect,Fintype.sum_sigma]

theorem forget_output (h : Reported I O A) (X : CMatrix I I) :
    (forget h).output X=∑ a, (h a).output X := by
  rw [forget,ofFamily_output]
  simp only [History.output,krausMap,Fintype.sum_sigma]

def group {B : Type*} [DecidableEq B] (f : A → B) (h : Reported I O A) (b : B) : History I O :=
  ofFamily (fun r : (a : A) × Fin (h a).count => if f r.1=b then (h r.1).operator r.2 else 0)

theorem group_signature {B : Type*} [DecidableEq B] (f : A → B) (h : Reported I O A) (b : B) :
    (group f h b).signature.val=∑ a, if f a=b then (h a).signature.val else 0 := by
  rw [group,ofFamily_choi]
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [sourceChoi_entry,Fintype.sum_sigma,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  by_cases he : f a=b <;> simp [he,History.signature,sourceChoi_entry]

theorem group_forget_signature {B : Type*} [Fintype B] [DecidableEq B]
    (f : A → B) (h : Reported I O A) :
    (forget (group f h)).signature=(forget h).signature := by
  apply Subtype.ext
  simp only [forget_signature,group_signature]
  rw [Finset.sum_comm]
  simp

def reportsTP (M : ReportedSignature (I:=I) (O:=O) (A:=A)) : Prop :=
  ∀ i j, (∑ x, (∑ a, (M a).val) (i,x) (j,x))=if i=j then 1 else 0

theorem reports_complete_iff (h : Reported I O A) :
    (forget h).complete ↔ reportsTP (reportSignature h) := by
  rw [complete_iff_tp,forget_signature]
  rfl

def CompleteReports := {h : Reported I O A // (forget h).complete}
def InstrumentSignature := {M : ReportedSignature (I:=I) (O:=O) (A:=A) // reportsTP M}

def instrumentSignature (h : CompleteReports (I:=I) (O:=O) (A:=A)) :
    InstrumentSignature (I:=I) (O:=O) (A:=A) :=
  ⟨reportSignature h.val,(reports_complete_iff h.val).mp h.property⟩

def realizeInstrument (M : InstrumentSignature (I:=I) (O:=O) (A:=A)) :
    CompleteReports (I:=I) (O:=O) (A:=A) := by
  refine ⟨realizeReports M.val,(reports_complete_iff _).mpr ?_⟩
  rw [realize_reports_signature]
  exact M.property

theorem realize_instrument_signature (M : InstrumentSignature (I:=I) (O:=O) (A:=A)) :
    instrumentSignature (realizeInstrument M)=M := by
  apply Subtype.ext
  exact realize_reports_signature M.val

theorem instrument_signature_surjective :
    Function.Surjective (instrumentSignature (I:=I) (O:=O) (A:=A)) :=
  fun M => ⟨realizeInstrument M,realize_instrument_signature M⟩

def reportWords (gs : A → List (History O O)) (h : Reported I O A) : Reported I O A :=
  fun a => postWord (gs a) (h a)

theorem report_words_square (gs : A → List (History O O)) (h : Reported I O A) :
    reportSignature (reportWords gs h)=fun a => signatureWord (gs a) ((h a).signature) := by
  funext a
  exact word_square (gs a) (h a)

theorem report_words_complete (gs : A → List (History O O)) (h : Reported I O A)
    (hg : ∀ a g, g∈gs a → g.complete) (hh : (forget h).complete) :
    (forget (reportWords gs h)).complete := by
  change (forget (reportWords gs h)).effect=1
  rw [forget_effect]
  simp only [reportWords]
  simp_rw [word_effect _ _ (hg _)]
  rw [← forget_effect]
  exact hh

open Operational.LocalMemory in
def programReports {X : Alphabet} {i : Fin X.states} (T : Program X i) :
    Reported (Space X i) Qubit (Leaves T) := fun l => ofFamily (operator T l)

open Operational.LocalMemory in
theorem program_reports_return {X : Alphabet} {i : Fin X.states} (T : Program X i) (l : Leaves T) :
    (programReports T l).signature.val=choi T l := ofFamily_choi (operator T l)

open Operational.LocalMemory in
theorem program_reports_complete {X : Alphabet} {i : Fin X.states} (T : Program X i) :
    (forget (programReports T)).complete := by
  apply (reports_complete_iff _).mpr
  intro a b
  simp only [reportsTP,reportSignature,program_reports_return]
  have h := total_tp T a b
  by_cases he : a=b <;> simpa [he] using h

end SixBirdsQGGR.Process.LocalOperation
