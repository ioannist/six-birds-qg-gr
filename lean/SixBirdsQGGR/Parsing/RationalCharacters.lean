import SixBirdsQGGR.Parsing.RationalDigits
import SixBirdsQGGR.Parsing.FractionUnicodeData

/-! Unicode character classification against an explicit, versioned table.
Theorems below concern that table and its independent encoding relation.
The exhaustive comparison with CPython is external execution evidence. -/
namespace SixBirdsQGGR.RationalText

def digitAt (code : ℕ) : List ℕ → Option Digit
  | [] => none
  | start :: starts =>
      if h : start ≤ code ∧ code < start + 10 then some ⟨code - start, by omega⟩
      else digitAt code starts

theorem digitAt_sound {code : ℕ} {starts : List ℕ} {d : Digit}
    (h : digitAt code starts = some d) : ∃ start ∈ starts, code = start + d.val := by
  induction starts with
  | nil => simp [digitAt] at h
  | cons a starts ih =>
      simp only [digitAt] at h
      split_ifs at h with hc
      · have hd := congrArg Fin.val (Option.some.inj h)
        exact ⟨a, by simp, by dsimp only at hd; omega⟩
      · obtain ⟨b, hb, he⟩ := ih h
        exact ⟨b, by simp [hb], he⟩

def BlocksDisjoint (starts : List ℕ) : Prop :=
  starts.Pairwise (fun a b => a + 10 ≤ b ∨ b + 10 ≤ a)

theorem digitAt_complete {code : ℕ} {starts : List ℕ} {d : Digit}
    (hp : BlocksDisjoint starts) (h : ∃ start ∈ starts, code = start + d.val) :
    digitAt code starts = some d := by
  induction starts with
  | nil => simp at h
  | cons a starts ih =>
      have hp' := List.pairwise_cons.mp hp
      obtain ⟨b, hb, he⟩ := h
      have hd := d.isLt
      simp only [List.mem_cons] at hb
      simp only [digitAt]
      split_ifs with hc
      · congr 1
        apply Fin.ext
        dsimp only
        rcases hb with rfl | hb
        · omega
        · have hs := hp'.1 b hb
          omega
      · apply ih hp'.2
        rcases hb with rfl | hb
        · omega
        · exact ⟨b, hb, he⟩

set_option maxRecDepth 4096 in
theorem decimalZeros_disjoint : BlocksDisjoint decimalZeros := by unfold BlocksDisjoint; decide

def DigitEncoding (code : ℕ) (d : Digit) : Prop :=
  ∃ start ∈ decimalZeros, code = start + d.val

theorem digitAt_decimal_iff (code : ℕ) (d : Digit) :
    digitAt code decimalZeros = some d ↔ DigitEncoding code d :=
  ⟨digitAt_sound, digitAt_complete decimalZeros_disjoint⟩

set_option maxRecDepth 4096 in
theorem whitespace_no_digit :
    ∀ code ∈ whitespaceCodes, digitAt code decimalZeros = none := by decide

def Encoding (c : Char) : Symbol → Prop
  | .digit d => DigitEncoding c.toNat d
  | .blank => c.toNat ∈ whitespaceCodes
  | .plus => c = '+'
  | .minus => c = '-'
  | .point => c = '.'
  | .slash => c = '/'
  | .exponent => c = 'E' ∨ c = 'e'
  | .separator => c = '_'

def classify (c : Char) : Option Symbol :=
  match digitAt c.toNat decimalZeros with
  | some d => some (.digit d)
  | none =>
      if c.toNat ∈ whitespaceCodes then some .blank
      else if c = '+' then some .plus
      else if c = '-' then some .minus
      else if c = '.' then some .point
      else if c = '/' then some .slash
      else if c = 'E' ∨ c = 'e' then some .exponent
      else if c = '_' then some .separator
      else none

theorem classify_sound {c : Char} {s : Symbol} (h : classify c = some s) : Encoding c s := by
  unfold classify at h
  cases hd : digitAt c.toNat decimalZeros with
  | some d =>
      simp only [hd, Option.some.injEq] at h
      subst s
      exact digitAt_sound hd
  | none =>
      simp only [hd] at h
      split_ifs at h <;> simp only [Option.some.injEq] at h
      all_goals subst s; assumption

theorem classify_complete {c : Char} {s : Symbol} (h : Encoding c s) : classify c = some s := by
  cases s with
  | digit d => simp [classify, (digitAt_decimal_iff c.toNat d).mpr h]
  | blank =>
      change c.toNat ∈ whitespaceCodes at h
      simp [classify, whitespace_no_digit c.toNat h, h]
  | plus => have hc : c = '+' := h; subst c; decide
  | minus => have hc : c = '-' := h; subst c; decide
  | point => have hc : c = '.' := h; subst c; decide
  | slash => have hc : c = '/' := h; subst c; decide
  | separator => have hc : c = '_' := h; subst c; decide
  | exponent => rcases h with rfl | rfl <;> decide

def lex : List Char → Option (List Symbol)
  | [] => some []
  | c :: cs => do
      let s ← classify c
      let ss ← lex cs
      pure (s :: ss)

theorem lex_sound {cs : List Char} {ss : List Symbol} (h : lex cs = some ss) :
    List.Forall₂ Encoding cs ss := by
  induction cs generalizing ss with
  | nil => simp only [lex, Option.some.injEq] at h; subst ss; exact .nil
  | cons c cs ih =>
      cases hc : classify c with
      | none => simp [lex, hc] at h
      | some s =>
          cases hs : lex cs with
          | none => simp [lex, hc, hs] at h
          | some rest =>
              simp [lex, hc, hs] at h
              subst ss
              exact .cons (classify_sound hc) (ih hs)

theorem lex_complete {cs : List Char} {ss : List Symbol} (h : List.Forall₂ Encoding cs ss) :
    lex cs = some ss := by
  induction h with
  | nil => rfl
  | cons h hs ih => simp [lex, classify_complete h, ih]

theorem lex_eq_some_iff (cs : List Char) (ss : List Symbol) :
    lex cs = some ss ↔ List.Forall₂ Encoding cs ss := ⟨lex_sound, lex_complete⟩

end SixBirdsQGGR.RationalText
