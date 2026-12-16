import SixBirdsQGGR.Foundation.PublicRecord

/-! Finite typed controller trees. Each primitive is an actual rectangular
quantum channel or complete reported instrument. Public reports choose later
programs; hidden Kraus indices do not. Intermediate carriers may change.
Every public path remains a separate compiled outcome. Unknown laboratory
slots are not primitives of this controller language. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.Controller
open Process Process.LocalOperation

inductive Program : (I O : Type) → [Fintype I] → [Fintype O] →
    [DecidableEq I] → [DecidableEq O] → Type 1 where
  | halt {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
      (h : History I O) (hc : h.complete) : Program I O
  | step {I J O : Type} [Fintype I] [Fintype J] [Fintype O]
      [DecidableEq I] [DecidableEq J] [DecidableEq O] {n : ℕ}
      (h : Reported I J (Fin n)) (hc : (forget h).complete)
      (next : Fin n → Program J O) : Program I O

variable {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

def Reports : {I O : Type} → [Fintype I] → [Fintype O] →
    [DecidableEq I] → [DecidableEq O] → Program I O → Type
  | _,_,_,_,_,_, @Program.halt _ _ _ _ _ _ _ _ => Unit
  | _,_,_,_,_,_, @Program.step _ J O _ fj fo _ dj dO n _ _ next =>
      (a : Fin n) × @Reports J O fj fo dj dO (next a)

instance reportsFintype (T : Program I O) : Fintype (Reports T) := by
  induction T with
  | halt => exact inferInstanceAs (Fintype Unit)
  | step h hc next ih =>
    letI (a : _) : Fintype (Reports (next a)) := ih a
    exact inferInstanceAs (Fintype ((a : _) × Reports (next a)))

instance reportsDecidableEq (T : Program I O) : DecidableEq (Reports T) := Classical.decEq _

def leaf : {I O : Type} → [Fintype I] → [Fintype O] → [DecidableEq I] → [DecidableEq O] →
    (T : Program I O) → Reports T → History I O
  | _,_,_,_,_,_, @Program.halt _ _ _ _ _ _ h _ => fun _ => h
  | _,_,_,_,_,_, @Program.step _ J O _ fj fo _ dj dO _ h _ next =>
      fun p => compose (@leaf J O fj fo dj dO (next p.1) p.2) (h p.1)

def total (T : Program I O) : History I O := forget (leaf T)

/-- Direct chronological interpretation before the finite-history compiler. -/
def evaluate : {I O : Type} → [Fintype I] → [Fintype O] → [DecidableEq I] → [DecidableEq O] →
    Program I O → CMatrix I I → CMatrix O O
  | _,_,_,_,_,_, @Program.halt _ _ _ _ _ _ h _, X => h.output X
  | _,_,_,_,_,_, @Program.step _ J O _ fj fo _ dj dO _ h _ next, X =>
      ∑ a, @evaluate J O fj fo dj dO (next a) ((h a).output X)

theorem leaf_halt (h : History I O) (hc : h.complete) (u : Unit) :
    leaf (.halt h hc) u=h := rfl

theorem leaf_step {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
    (h : Reported I J (Fin n)) (hc : (forget h).complete) (next : Fin n → Program J O)
    (a : Fin n) (l : Reports (next a)) :
    leaf (.step h hc next) ⟨a,l⟩=compose (leaf (next a) l) (h a) := rfl

theorem total_complete (T : Program I O) : (total T).complete := by
  induction T with
  | halt h hc =>
    change (forget (fun _ : Unit => h)).effect=1
    simpa only [forget_effect,Fintype.sum_unique] using hc
  | step h hc next ih =>
    change (forget (leaf (.step h hc next))).effect=1
    rw [forget_effect]
    change (∑ p : (a : _) × Reports (next a),
      (compose (leaf (next p.1) p.2) (h p.1)).effect)=1
    rw [Fintype.sum_sigma]
    have he (a : _) :
        (∑ l : Reports (next a), (compose (leaf (next a) l) (h a)).effect)=(h a).effect := by
      simp only [compose,ofFamily_effect,RectangularKraus.compose,Fintype.sum_prod_type,
        Matrix.conjTranspose_mul,Matrix.mul_assoc]
      rw [Finset.sum_comm]
      calc
        _ = ∑ r, ((h a).operator r).conjTranspose*
            (∑ l : Reports (next a), (leaf (next a) l).effect)*(h a).operator r := by
              simp only [History.effect,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
        _ = (h a).effect := by
          rw [← forget_effect]
          have ht : (forget (leaf (next a))).effect=1 := ih a
          rw [ht]
          simp only [Matrix.mul_one,History.effect]
    simp_rw [he]
    rw [← forget_effect]
    exact hc

theorem output_return (T : Program I O) (X : CMatrix I I) :
    (total T).output X=evaluate T X := by
  induction T with
  | halt h hc =>
    rw [total,forget_output]
    change (∑ _ : Unit,h.output X)=h.output X
    exact Fintype.sum_unique _
  | step h hc next ih =>
    rw [total,forget_output]
    change (∑ p : (a : _) × Reports (next a),
      (compose (leaf (next p.1) p.2) (h p.1)).output X)=_
    rw [Fintype.sum_sigma]
    simp only [compose_output]
    change _ = ∑ a, evaluate (next a) ((h a).output X)
    apply Finset.sum_congr rfl
    intro a _
    exact (forget_output _ _).symm.trans (ih a _)

theorem leaf_positive (T : Program I O) (l : Reports T) (X : CMatrix I I)
    (hX : X.PosSemidef) : ((leaf T l).output X).PosSemidef :=
  krausMap_positive _ _ hX

theorem evaluate_positive (T : Program I O) (X : CMatrix I I) (hX : X.PosSemidef) :
    (evaluate T X).PosSemidef := by
  rw [← output_return]
  exact krausMap_positive _ _ hX

theorem evaluate_trace (T : Program I O) (X : CMatrix I I) :
    Matrix.trace (evaluate T X)=Matrix.trace X := by
  rw [← output_return]
  exact trace_krausMap _ (total_complete T) X

theorem report_forget (T : Program I O) (X : CMatrix I I) :
    (∑ l : Reports T,(leaf T l).output X)=evaluate T X := by
  rw [← forget_output]
  exact output_return T X

theorem full_signature_return (T : Program I O) (X : CMatrix I I) :
    action (total T).signature.val X=evaluate T X :=
  (Process.LocalOperation.output_return (total T) X).symm.trans (output_return T X)

theorem history_coverage (h : History I O) (hc : h.complete) :
    ∃ T : Program I O, ∀ X, evaluate T X=h.output X :=
  ⟨.halt h hc,fun _ => rfl⟩

end SixBirdsQGGR.Operational.Controller
