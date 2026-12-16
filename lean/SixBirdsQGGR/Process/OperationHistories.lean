import SixBirdsQGGR.Process.CombChoiCoverage

/-! Finite rectangular CP operation histories and their full Choi quotient.
Hidden labels are data, with no normalization or channel-equality conclusion
stored as a field. Every PSD Choi signature has an actual finite realization. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.LocalOperation
variable (I O : Type*)

structure History where
  count : ℕ
  operator : Fin count → CMatrix O I

variable {I O} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
abbrev Signature := {M : CMatrix (I×O) (I×O) // M.PosSemidef}

def History.signature (h : History I O) : Signature (I:=I) (O:=O) :=
  ⟨sourceChoi h.operator,sourceChoi_positive h.operator⟩

def History.output (h : History I O) (X : CMatrix I I) : CMatrix O O := krausMap h.operator X

def ofFamily {S : Type*} [Fintype S] (K : S → CMatrix O I) : History I O where
  count := Fintype.card S
  operator r := K ((Fintype.equivFin S).symm r)

theorem ofFamily_choi {S : Type*} [Fintype S] (K : S → CMatrix O I) :
    (ofFamily K).signature.val=sourceChoi K := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [History.signature,sourceChoi_entry,ofFamily]
  exact (Fintype.equivFin S).symm.sum_comp (fun s => star (K s x i)*K s y j)

theorem ofFamily_output {S : Type*} [Fintype S] (K : S → CMatrix O I) (X : CMatrix I I) :
    (ofFamily K).output X=krausMap K X :=
  (Fintype.equivFin S).symm.sum_comp (fun s => K s*X*(K s).conjTranspose)

def realize (M : Signature (I:=I) (O:=O)) : History I O :=
  ofFamily (ChoiRealization.operators M.val M.property)

theorem realize_signature (M : Signature (I:=I) (O:=O)) : (realize M).signature=M := by
  apply Subtype.ext
  rw [realize,ofFamily_choi,ChoiRealization.choi_return]

theorem signature_surjective : Function.Surjective (History.signature (I:=I) (O:=O)) :=
  fun M => ⟨realize M,realize_signature M⟩

/-- Full matrix action reconstructed from the source-convention Choi matrix.
The reversed Choi indices retain the transpose convention. -/
def action (M : CMatrix (I×O) (I×O)) (X : CMatrix I I) : CMatrix O O :=
  fun x y => ∑ i, ∑ j, M (j,y) (i,x)*X i j

theorem action_return {S : Type*} [Fintype S] (K : S → CMatrix O I) (X : CMatrix I I) :
    action (sourceChoi K) X=krausMap K X := by
  ext x y
  simp only [action,sourceChoi_entry,krausMap,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Finset.sum_mul]
  rw [Comb.sum_three_reverse]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem output_return (h : History I O) (X : CMatrix I I) :
    h.output X=action h.signature.val X := (action_return h.operator X).symm

theorem signature_eq_iff_output (h k : History I O) :
    h.signature=k.signature ↔ ∀ X, h.output X=k.output X := by
  constructor
  · intro he X
    rw [output_return,output_return,he]
  · intro he
    apply Subtype.ext
    change sourceChoi h.operator=sourceChoi k.operator
    rw [sourceChoi_krausMap,sourceChoi_krausMap]
    congr 1
    funext X
    exact he X

def History.effect (h : History I O) : CMatrix I I := ∑ r, (h.operator r).conjTranspose*h.operator r
def History.complete (h : History I O) : Prop := h.effect=1

theorem ofFamily_effect {S : Type*} [Fintype S] (K : S → CMatrix O I) :
    (ofFamily K).effect=∑ s, (K s).conjTranspose*K s :=
  (Fintype.equivFin S).symm.sum_comp (fun s => (K s).conjTranspose*K s)

theorem complete_iff_tp (h : History I O) : h.complete ↔
    ∀ i j, (∑ x, h.signature.val (i,x) (j,x))=if i=j then 1 else 0 := by
  constructor
  · exact sourceChoi_tp h.operator
  · exact ChoiRealization.complete_of_tp h.operator

end SixBirdsQGGR.Process.LocalOperation
