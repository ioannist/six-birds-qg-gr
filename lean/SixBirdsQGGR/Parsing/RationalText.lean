import SixBirdsQGGR.Parsing.RationalCharacters
import SixBirdsQGGR.Parsing.RationalParserComplete

/-! Complete character-to-rational return for the independently stated literal
grammar and explicit Unicode 15 table.  Runtime digit limits, resource failures,
CPython regex execution and JSON decoding are separate obligations. -/
namespace SixBirdsQGGR.RationalText

def Denotes (text : String) (q : ℚ) : Prop :=
  ∃ symbols negative magnitude,
    List.Forall₂ Encoding text.toList symbols ∧
    LiteralWord symbols negative magnitude ∧ magnitude.Valid ∧
    q = signedValue negative magnitude.denote

def parseText (text : String) : Option ℚ := do
  let symbols ← lex text.toList
  parseSymbols symbols

theorem parseText_sound {text : String} {q : ℚ} (h : parseText text = some q) : Denotes text q := by
  unfold parseText at h
  cases hl : lex text.toList with
  | none => simp [hl] at h
  | some symbols =>
      simp only [hl] at h
      obtain ⟨negative, m, hw, hv, he⟩ := parseSymbols_sound h
      exact ⟨symbols, negative, m, lex_sound hl, hw, hv, he⟩

theorem parseText_complete {text : String} {q : ℚ} (h : Denotes text q) :
    parseText text = some q := by
  obtain ⟨symbols, negative, m, hl, hw, hv, rfl⟩ := h
  simp [parseText, lex_complete hl, parseSymbols_complete hw hv]

theorem parseText_eq_some_iff (text : String) (q : ℚ) :
    parseText text = some q ↔ Denotes text q := ⟨parseText_sound, parseText_complete⟩

theorem Denotes.unique {text : String} {q r : ℚ} (hq : Denotes text q) (hr : Denotes text r) :
    q = r := Option.some.inj ((parseText_complete hq).symm.trans (parseText_complete hr))

theorem parseText_none_iff (text : String) : parseText text = none ↔ ¬∃ q, Denotes text q := by
  constructor
  · intro h ⟨q, hq⟩
    rw [parseText_complete hq] at h
    contradiction
  · intro h
    cases hp : parseText text with
    | none => rfl
    | some q => exact False.elim (h ⟨q, parseText_sound hp⟩)

end SixBirdsQGGR.RationalText
