import SixBirdsQGGR.Process.Chronological.Controlled

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Chronological.Padding
open LocalOperation
variable {X A D : Type} [Fintype X] [Fintype A] [Fintype D]
 [DecidableEq X] [DecidableEq A] [DecidableEq D]

/-- Allocated from the whole family before any setting is tested. -/
abbrev Labels (h : X→Reported D D A) := (x:X)×(a:A)×Fin (h x a).count

def operator (h : X→Reported D D A) (x:X) (r:Labels h) : CMatrix D D :=
 if r.1=x then (h r.1 r.2.1).operator r.2.2 else 0

def selected (h : X→Reported D D A) (x:X) (a:A) (r:Labels h) : CMatrix D D :=
 if r.2.1=a then operator h x r else 0

theorem operator_entry (h:X→Reported D D A) (x:X) (r:Labels h) (o i:D) :
 operator h x r o i = if r.1=x then (h r.1 r.2.1).operator r.2.2 o i else 0 := by
 by_cases hx:r.1=x <;> simp [operator,hx]

theorem selected_entry (h:X→Reported D D A) (x:X) (a:A) (r:Labels h) (o i:D) :
 selected h x a r o i = if r.1=x then if r.2.1=a then
  (h r.1 r.2.1).operator r.2.2 o i else 0 else 0 := by
 by_cases hx:r.1=x <;> by_cases ha:r.2.1=a <;> simp [selected,operator,hx,ha]

theorem selected_choi (h : X→Reported D D A) (x:X) (a:A) :
 sourceChoi (selected h x a)=(h x a).signature.val := by
 ext ⟨i,o⟩ ⟨j,p⟩
 simp [sourceChoi_entry,selected_entry,History.signature,Fintype.sum_sigma,ite_mul,mul_ite]

theorem total_choi (h : X→Reported D D A) (x:X) :
 sourceChoi (operator h x)=(forget (h x)).signature.val := by
 rw [forget_signature]
 ext ⟨i,o⟩ ⟨j,p⟩
 simp [sourceChoi_entry,operator_entry,History.signature,Fintype.sum_sigma,Matrix.sum_apply,ite_mul,mul_ite]

theorem complete (h : X→Reported D D A) (hh:∀x,(forget (h x)).complete) (x:X) :
 (∑r,(operator h x r).conjTranspose*operator h x r)=1 := by
 apply ChoiRealization.complete_of_tp
 rw [total_choi]
 exact (complete_iff_tp _).mp (hh x)

end SixBirdsQGGR.Process.Chronological.Padding
