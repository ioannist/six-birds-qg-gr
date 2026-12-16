import SixBirdsQGGR.Certificates.ExactScalar
import Lean.Data.Json.Basic

/-! Decoding the actual JSON AST scalar grammar.  Rational strings retain the
complete P35 grammar.  JSON byte parsing and Python runtime are separate. -/
namespace SixBirdsQGGR.Certificate
open Lean

def natural? : Json → Option ℕ
  | .num ⟨.ofNat n,0⟩ => some n
  | _ => none

theorem natural_iff (raw : Json) (n : ℕ) :
    natural? raw=some n ↔ raw=.num ⟨.ofNat n,0⟩ := by
  cases raw <;> simp only [natural?,reduceCtorEq]
  rename_i number
  rcases number with ⟨i,e⟩
  cases i <;> cases e <;> simp [natural?]

def scalar? : Json → Option ExactScalar
  | .arr xs =>
      match xs.toList with
      | [.str a,.str b,.str c,.str d] => do
          let qa ← RationalText.parseText a
          let qb ← RationalText.parseText b
          let qc ← RationalText.parseText c
          let qd ← RationalText.parseText d
          pure ⟨qa,qb,qc,qd⟩
      | _ => none
  | _ => none

/-- Independent scalar form and denotation, using positional text semantics. -/
def ScalarDenotes (raw : Json) (q : ExactScalar) : Prop :=
  match raw with
  | .arr xs => ∃ a b c d, xs.toList=[.str a,.str b,.str c,.str d] ∧
      RationalText.Denotes a q.a ∧ RationalText.Denotes b q.b ∧
      RationalText.Denotes c q.c ∧ RationalText.Denotes d q.d
  | _ => False

theorem scalar_sound {raw : Json} {q : ExactScalar} (h : scalar? raw=some q) : ScalarDenotes raw q := by
  unfold scalar? at h
  split at h
  · rename_i xs
    split at h
    · rename_i a b c d he
      cases ha : RationalText.parseText a with
      | none => simp [ha] at h
      | some qa =>
        cases hb : RationalText.parseText b with
        | none => simp [ha,hb] at h
        | some qb =>
          cases hc : RationalText.parseText c with
          | none => simp [ha,hb,hc] at h
          | some qc =>
            cases hd : RationalText.parseText d with
            | none => simp [ha,hb,hc,hd] at h
            | some qd =>
              simp [ha,hb,hc,hd] at h
              subst q
              exact ⟨a,b,c,d,he,RationalText.parseText_sound ha,RationalText.parseText_sound hb,
                RationalText.parseText_sound hc,RationalText.parseText_sound hd⟩
    · contradiction
  · contradiction

theorem scalar_complete {raw : Json} {q : ExactScalar} (h : ScalarDenotes raw q) : scalar? raw=some q := by
  cases raw <;> try contradiction
  obtain ⟨a,b,c,d,he,ha,hb,hc,hd⟩ := h
  simp [scalar?,he,RationalText.parseText_complete ha,RationalText.parseText_complete hb,
    RationalText.parseText_complete hc,RationalText.parseText_complete hd]

theorem scalar_iff (raw : Json) (q : ExactScalar) : scalar? raw=some q ↔ ScalarDenotes raw q :=
  ⟨scalar_sound,scalar_complete⟩

def decodeList {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x::xs => do
      let y ← f x
      let ys ← decodeList f xs
      pure (y::ys)

theorem decodeList_iff {α β : Type} (f : α → Option β) (xs : List α) (ys : List β) :
    decodeList f xs=some ys ↔ List.Forall₂ (fun x y => f x=some y) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [decodeList,List.forall₂_nil_left_iff]
  | cons x xs ih =>
      cases hx : f x with
      | none => cases ys <;> simp [decodeList,hx]
      | some y =>
          cases ht : decodeList f xs with
          | none =>
              cases ys <;> simp [decodeList,hx,ht,← ih]
          | some zs =>
              cases ys <;> simp [decodeList,hx,ht,← ih]

end SixBirdsQGGR.Certificate
