import SixBirdsQGGR.Parsing.RationalDigits

/-! An independent grammar and positional denotation for Fraction strings,
after Unicode characters have been classified as symbols.  Slash, decimal,
exponent, signs, blanks and digit separators retain distinct productions. -/
namespace SixBirdsQGGR.RationalText

def BlankWord (word : List Symbol) : Prop := ∀ s ∈ word, s = .blank

inductive OptionalDigits : List Symbol → List Digit → Prop where
  | empty : OptionalDigits [] []
  | nonempty {word digits} (h : DigitWord word digits) : OptionalDigits word digits

inductive SignWord : List Symbol → Bool → Prop where
  | absent : SignWord [] false
  | plus : SignWord [.plus] false
  | minus : SignWord [.minus] true

inductive ExponentWord : List Symbol → Bool → List Digit → Prop where
  | absent : ExponentWord [] false []
  | present {signWord word negative digits}
      (hs : SignWord signWord negative) (hd : DigitWord word digits) :
      ExponentWord (.exponent :: signWord ++ word) negative digits

inductive Magnitude where
  | ratio (numerator denominator : List Digit)
  | decimal (whole fraction : List Digit) (negativeExponent : Bool) (exponentDigits : List Digit)
  deriving DecidableEq, Repr

inductive MagnitudeWord : List Symbol → Magnitude → Prop where
  | ratio {numWord denWord before after numerator denominator}
      (hn : DigitWord numWord numerator) (hb : BlankWord before)
      (ha : BlankWord after) (hd : DigitWord denWord denominator) :
      MagnitudeWord (numWord ++ before ++ .slash :: after ++ denWord)
        (.ratio numerator denominator)
  | integer {word expWord whole negative exponentDigits}
      (hw : DigitWord word whole) (he : ExponentWord expWord negative exponentDigits) :
      MagnitudeWord (word ++ expWord) (.decimal whole [] negative exponentDigits)
  | decimal {wholeWord fractionWord expWord whole fraction negative exponentDigits}
      (hw : OptionalDigits wholeWord whole) (hf : OptionalDigits fractionWord fraction)
      (hne : whole ≠ [] ∨ fraction ≠ []) (he : ExponentWord expWord negative exponentDigits) :
      MagnitudeWord (wholeWord ++ .point :: fractionWord ++ expWord)
        (.decimal whole fraction negative exponentDigits)

inductive LiteralWord : List Symbol → Bool → Magnitude → Prop where
  | surround {before after signWord word negative magnitude}
      (hb : BlankWord before) (hs : SignWord signWord negative)
      (hw : MagnitudeWord word magnitude) (ha : BlankWord after) :
      LiteralWord (before ++ signWord ++ word ++ after) negative magnitude

/-- Positional mathematical semantics, without scanner/fold operations. -/
def Magnitude.denote : Magnitude → ℚ
  | .ratio n d => (placeValue n : ℚ) / (placeValue d : ℚ)
  | .decimal whole fraction negative exponentDigits =>
      ((placeValue whole : ℚ) + (placeValue fraction : ℚ) / 10 ^ fraction.length) *
        (10 : ℚ) ^ (if negative then -(placeValue exponentDigits : ℤ) else (placeValue exponentDigits : ℤ))

def Magnitude.Valid : Magnitude → Prop
  | .ratio _ d => placeValue d ≠ 0
  | .decimal .. => True

instance (m : Magnitude) : Decidable m.Valid := by cases m <;> unfold Magnitude.Valid <;> infer_instance

/-- Executable fold/scale arithmetic, following fractions.py's captures. -/
def Magnitude.value : Magnitude → ℚ
  | .ratio n d => (digitFold n : ℚ) / (digitFold d : ℚ)
  | .decimal whole fraction negative exponentDigits =>
      let scale : ℚ := 10 ^ fraction.length
      let mantissa := ((digitFold whole : ℚ) * scale + (digitFold fraction : ℚ)) / scale
      if negative then mantissa / 10 ^ digitFold exponentDigits
      else mantissa * 10 ^ digitFold exponentDigits

theorem Magnitude.value_eq_denote (m : Magnitude) : m.value = m.denote := by
  cases m with
  | ratio n d => simp [Magnitude.value, Magnitude.denote, digitFold_zero]
  | decimal whole fraction negative exponentDigits =>
      have hp : (10 : ℚ) ^ fraction.length ≠ 0 := by positivity
      cases negative <;>
        simp [Magnitude.value, Magnitude.denote, digitFold_zero, zpow_natCast, zpow_neg] <;>
        field_simp

def signedValue (negative : Bool) (q : ℚ) : ℚ := if negative then -q else q

def skipBlanks : List Symbol → List Symbol
  | .blank :: xs => skipBlanks xs
  | xs => xs

theorem skipBlanks_sound (xs : List Symbol) :
    ∃ word, BlankWord word ∧ xs = word ++ skipBlanks xs := by
  fun_induction skipBlanks xs with
  | case1 xs ih =>
      obtain ⟨word, hw, he⟩ := ih
      refine ⟨.blank :: word, ?_, ?_⟩
      · simpa [BlankWord] using hw
      · simpa [skipBlanks] using congrArg (Symbol.blank :: ·) he
  | case2 xs _ => exact ⟨[], by simp [BlankWord], by simp⟩

theorem skipBlanks_complete {word rest : List Symbol} (hw : BlankWord word)
    (hr : ∀ xs, rest ≠ .blank :: xs) : skipBlanks (word ++ rest) = rest := by
  induction word with
  | nil => cases rest with
    | nil => rfl
    | cons s xs => cases s <;> simp_all [skipBlanks]
  | cons s word ih =>
      have hs : s = .blank := hw s (by simp)
      subst s
      simp only [List.cons_append, skipBlanks]
      exact ih (fun t ht => hw t (by simp [ht]))

def scanSign : List Symbol → Bool × List Symbol
  | .plus :: xs => (false, xs)
  | .minus :: xs => (true, xs)
  | xs => (false, xs)

theorem scanSign_sound (xs : List Symbol) :
    ∃ word, SignWord word (scanSign xs).1 ∧ xs = word ++ (scanSign xs).2 := by
  cases xs with
  | nil => exact ⟨[], .absent, rfl⟩
  | cons s xs =>
      cases s <;> first
      | exact ⟨[], .absent, rfl⟩
      | exact ⟨[.plus], .plus, rfl⟩
      | exact ⟨[.minus], .minus, rfl⟩

def scanOptionalDigits (xs : List Symbol) : List Digit × List Symbol :=
  match scanDigits xs with
  | some p => p
  | none => ([], xs)

theorem scanOptionalDigits_sound (xs : List Symbol) :
    ∃ word, OptionalDigits word (scanOptionalDigits xs).1 ∧
      xs = word ++ (scanOptionalDigits xs).2 := by
  cases h : scanDigits xs with
  | none => exact ⟨[], by simpa [scanOptionalDigits, h] using OptionalDigits.empty,
      by simp [scanOptionalDigits, h]⟩
  | some p =>
      obtain ⟨word, hw, he, _⟩ := scanDigits_sound h
      exact ⟨word, by simpa [scanOptionalDigits, h] using OptionalDigits.nonempty hw,
        by simpa [scanOptionalDigits, h] using he⟩

theorem OptionalDigits.nonempty_word {word digits} (h : OptionalDigits word digits)
    (hn : digits ≠ []) : DigitWord word digits := by
  cases h with
  | empty => exact False.elim (hn rfl)
  | nonempty h => exact h

end SixBirdsQGGR.RationalText
