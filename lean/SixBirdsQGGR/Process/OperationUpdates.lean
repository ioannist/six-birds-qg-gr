import SixBirdsQGGR.Process.OperationHistories
import SixBirdsQGGR.Foundation.RectangularKraus

/-! Actual rectangular chronological updates descend through full CP Choi
signatures. All finite words are covered; selected maps retain their actual
mass and are not asserted TP. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.LocalOperation
variable {I O P : Type*} [Fintype I] [Fintype O] [Fintype P]
  [DecidableEq I] [DecidableEq O] [DecidableEq P]

def compose (g : History O P) (h : History I O) : History I P :=
  ofFamily (RectangularKraus.compose h.operator g.operator)

theorem compose_output (g : History O P) (h : History I O) (X : CMatrix I I) :
    (compose g h).output X=g.output (h.output X) := by
  rw [compose,ofFamily_output,RectangularKraus.compose_map]
  rfl

theorem compose_signature_congr (g g' : History O P) (h h' : History I O)
    (hg : g.signature=g'.signature) (hh : h.signature=h'.signature) :
    (compose g h).signature=(compose g' h').signature := by
  apply (signature_eq_iff_output _ _).mpr
  intro X
  rw [compose_output,compose_output,(signature_eq_iff_output h h').mp hh,
    (signature_eq_iff_output g g').mp hg]

theorem compose_complete (g : History O P) (h : History I O)
    (hg : g.complete) (hh : h.complete) : (compose g h).complete := by
  apply (complete_iff_tp _).mpr
  rw [compose,ofFamily_choi]
  exact sourceChoi_tp _ (RectangularKraus.compose_complete _ _ hh hg)

/-- A complete later operation preserves the effect of any selected history. -/
theorem compose_effect (g : History O P) (h : History I O) (hg : g.complete) :
    (compose g h).effect=h.effect := by
  rw [compose,ofFamily_effect]
  simp only [RectangularKraus.compose,Fintype.sum_prod_type,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  calc
    _ = ∑ a, (h.operator a).conjTranspose * (∑ b, (g.operator b).conjTranspose*g.operator b) *
        h.operator a := by simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
    _ = h.effect := by
      change (∑ a, (h.operator a).conjTranspose*g.effect*h.operator a)=h.effect
      rw [hg]
      simp only [Matrix.mul_one,History.effect]

def postSignature (g : History O P) (M : Signature (I:=I) (O:=O)) : Signature (I:=I) (O:=P) :=
  (compose g (realize M)).signature

theorem post_square (g : History O P) (h : History I O) :
    (compose g h).signature=postSignature g h.signature := by
  exact compose_signature_congr g g h (realize h.signature) rfl (realize_signature _).symm

def preSignature (g : History I O) (M : Signature (I:=O) (O:=P)) : Signature (I:=I) (O:=P) :=
  (compose (realize M) g).signature

theorem pre_square (h : History O P) (g : History I O) :
    (compose h g).signature=preSignature g h.signature :=
  compose_signature_congr h (realize h.signature) g g
    (realize_signature _).symm rfl

/-- The first listed update acts first; only public/declared choices select it. -/
def postWord : List (History O O) → History I O → History I O
  | [], h => h
  | g::gs, h => postWord gs (compose g h)

def signatureWord : List (History O O) → Signature (I:=I) (O:=O) → Signature (I:=I) (O:=O)
  | [], M => M
  | g::gs, M => signatureWord gs (postSignature g M)

theorem word_square (gs : List (History O O)) (h : History I O) :
    (postWord gs h).signature=signatureWord gs h.signature := by
  induction gs generalizing h with
  | nil => rfl
  | cons g gs ih => rw [postWord,signatureWord,ih,post_square]

theorem word_signature_congr (gs : List (History O O)) (h k : History I O)
    (he : h.signature=k.signature) : (postWord gs h).signature=(postWord gs k).signature := by
  rw [word_square,word_square,he]

theorem word_complete (gs : List (History O O)) (h : History I O)
    (hg : ∀ g∈gs, g.complete) (hh : h.complete) : (postWord gs h).complete := by
  induction gs generalizing h with
  | nil => exact hh
  | cons g gs ih =>
    exact ih (compose g h) (fun k hk => hg k (List.mem_cons_of_mem g hk))
      (compose_complete g h (hg g (List.mem_cons_self)) hh)

theorem word_effect (gs : List (History O O)) (h : History I O)
    (hg : ∀ g∈gs, g.complete) : (postWord gs h).effect=h.effect := by
  induction gs generalizing h with
  | nil => rfl
  | cons g gs ih =>
    rw [postWord,ih (compose g h) (fun k hk => hg k (List.mem_cons_of_mem g hk))]
    exact compose_effect g h (hg g List.mem_cons_self)

end SixBirdsQGGR.Process.LocalOperation
