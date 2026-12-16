import SixBirdsQGGR.Parsing.RationalParser

/-! Completeness against the independent symbol grammar, including every
spelling admitted by its productions rather than only canonical fractions. -/
namespace SixBirdsQGGR.RationalText

def NotHead (s : Symbol) (xs : List Symbol) : Prop := ∀ ys, xs ≠ s :: ys

theorem BlankWord.boundary {word rest : List Symbol} (h : BlankWord word)
    (hb : DigitBoundary rest) : DigitBoundary (word ++ rest) := by
  cases word with
  | nil => exact hb
  | cons s word =>
      have hs := h s (by simp)
      subst s
      trivial

theorem BlankWord.skip {word : List Symbol} (h : BlankWord word) : skipBlanks word = [] := by
  simpa using skipBlanks_complete (rest := []) h (by simp)

theorem BlankWord.notHead {word rest : List Symbol} {s : Symbol} (h : BlankWord word)
    (hs : s ≠ .blank) (hr : NotHead s rest) : NotHead s (word ++ rest) := by
  cases word with
  | nil => exact hr
  | cons t word =>
      have ht := h t (by simp)
      subst t
      intro ys he
      cases he
      exact hs rfl

theorem scanOptionalDigits_at_boundary {xs : List Symbol} (hb : DigitBoundary xs) :
    scanOptionalDigits xs = ([], xs) := by
  cases xs with
  | nil => rfl
  | cons s xs => cases s <;> simp_all [DigitBoundary, scanOptionalDigits, scanDigits]

theorem OptionalDigits.scan {word : List Symbol} {digits : List Digit}
    (h : OptionalDigits word digits) {rest : List Symbol} (hb : DigitBoundary rest) :
    scanOptionalDigits (word ++ rest) = (digits, rest) := by
  cases h with
  | empty => exact scanOptionalDigits_at_boundary hb
  | nonempty h => simp [scanOptionalDigits, h.scan hb]

theorem DigitWord.notHead {word digits} (h : DigitWord word digits) (s : Symbol)
    (hs : ∀ d, s ≠ .digit d) (rest : List Symbol) : NotHead s (word ++ rest) := by
  cases h
  intro ys he
  exact hs _ (List.cons.inj he).1.symm

theorem SignWord.scan {word : List Symbol} {negative : Bool} (h : SignWord word negative)
    {rest : List Symbol} (hp : NotHead .plus rest) (hm : NotHead .minus rest) :
    scanSign (word ++ rest) = (negative, rest) := by
  cases h with
  | absent =>
      cases rest with
      | nil => rfl
      | cons s rest => cases s <;> simp_all [scanSign, NotHead]
  | plus => rfl
  | minus => rfl

theorem ExponentWord.boundary {word : List Symbol} {negative digits}
    (h : ExponentWord word negative digits) {rest : List Symbol} (ht : BlankWord rest) :
    DigitBoundary (word ++ rest) := by
  cases h with
  | absent => simpa using ht.boundary (rest := []) (by trivial)
  | present => trivial

theorem ExponentWord.notPoint {word : List Symbol} {negative digits}
    (h : ExponentWord word negative digits) {rest : List Symbol} (ht : BlankWord rest) :
    NotHead .point (word ++ rest) := by
  cases h with
  | absent => simpa using ht.notHead (rest := []) (by decide : Symbol.point ≠ .blank) (by simp [NotHead])
  | present => simp [NotHead]

theorem ExponentWord.scan {word : List Symbol} {negative digits}
    (h : ExponentWord word negative digits) {rest : List Symbol} (ht : BlankWord rest) :
    scanExponent (word ++ rest) = some ((negative, digits), rest) := by
  cases h with
  | absent =>
      cases rest with
      | nil => rfl
      | cons s rest =>
          have hs := ht s (by simp)
          subst s
          rfl
  | @present signWord word negative digits hs hd =>
      have hb : DigitBoundary rest := by simpa using ht.boundary (rest := []) (by trivial)
      have hsign := hs.scan (hd.notHead .plus (by intro d; simp) rest)
        (hd.notHead .minus (by intro d; simp) rest)
      simp only [List.cons_append, List.append_assoc, scanExponent]
      rw [hsign]
      simp only [hd.scan hb, Option.map_some]

theorem scanAfterMantissa_complete {word : List Symbol} {negative digits}
    (h : ExponentWord word negative digits) {rest : List Symbol} (ht : BlankWord rest)
    (whole fraction : List Digit) :
    scanAfterMantissa whole fraction (word ++ rest) =
      some (.decimal whole fraction negative digits, rest) := by
  simp [scanAfterMantissa, h.scan ht]

theorem scanDecimal_complete {wholeWord fractionWord expWord : List Symbol}
    {whole fraction : List Digit} {negative digits}
    (_hw : OptionalDigits wholeWord whole) (hf : OptionalDigits fractionWord fraction)
    (hne : whole ≠ [] ∨ fraction ≠ []) (he : ExponentWord expWord negative digits)
    {rest : List Symbol} (ht : BlankWord rest) :
    scanDecimal whole (fractionWord ++ expWord ++ rest) =
      some (.decimal whole fraction negative digits, rest) := by
  have hscan := hf.scan (he.boundary ht)
  have hn : ¬(whole = [] ∧ fraction = []) := by tauto
  simp only [List.append_assoc] at *
  simp only [scanDecimal, hscan, hn, ↓reduceIte]
  exact scanAfterMantissa_complete he ht whole fraction

theorem scanMagnitude_of_scanned {xs : List Symbol} {whole : List Digit} {rest : List Symbol}
    (h : scanOptionalDigits xs = (whole, rest)) (hp : NotHead .point rest) (hn : whole ≠ []) :
    scanMagnitude xs = scanNonDecimal whole rest := by
  unfold scanMagnitude
  rw [h]
  dsimp only
  cases rest with
  | nil => simp [hn]
  | cons s rest => cases s <;> simp_all [NotHead]

theorem scanNonDecimal_exponent {word : List Symbol} {negative digits}
    (he : ExponentWord word negative digits) {rest : List Symbol} (ht : BlankWord rest)
    (whole : List Digit) :
    scanNonDecimal whole (word ++ rest) = some (.decimal whole [] negative digits, rest) := by
  have hn : NotHead .slash (skipBlanks (word ++ rest)) := by
    cases he with
    | absent => simp [ht.skip, NotHead]
    | present => simp [skipBlanks, NotHead]
  unfold scanNonDecimal
  split
  · rename_i ys hy
    exact False.elim (hn ys hy)
  · exact scanAfterMantissa_complete he ht whole []

theorem MagnitudeWord.scan {word : List Symbol} {m : Magnitude}
    (h : MagnitudeWord word m) {rest : List Symbol} (ht : BlankWord rest) :
    scanMagnitude (word ++ rest) = some (m, rest) := by
  cases h with
  | @ratio numWord denWord before after numerator denominator hn hb ha hd =>
      have hbound : DigitBoundary (before ++ (.slash :: (after ++ (denWord ++ rest)))) :=
        hb.boundary (by trivial)
      have hnotpoint : NotHead .point (before ++ (.slash :: (after ++ (denWord ++ rest)))) :=
        hb.notHead (s := .point) (by decide) (by simp [NotHead])
      have hscan := (OptionalDigits.nonempty hn).scan hbound
      simp only [List.append_assoc] at *
      trans scanNonDecimal numerator (before ++ (.slash :: (after ++ (denWord ++ rest))))
      · exact scanMagnitude_of_scanned hscan hnotpoint hn.nonempty
      have hs1 : skipBlanks (before ++ .slash :: (after ++ (denWord ++ rest))) =
          .slash :: (after ++ (denWord ++ rest)) := skipBlanks_complete hb (by simp)
      have hs2 : skipBlanks (after ++ (denWord ++ rest)) = denWord ++ rest :=
        skipBlanks_complete ha (hd.notHead .blank (by intro d; simp) rest)
      have hrb : DigitBoundary rest := by simpa using ht.boundary (rest := []) (by trivial)
      simp [scanNonDecimal, hs1, hs2, hd.scan hrb]
  | @integer word expWord whole negative digits hw he =>
      have hs := (OptionalDigits.nonempty hw).scan (he.boundary ht)
      simp only [List.append_assoc] at *
      rw [scanMagnitude_of_scanned hs (he.notPoint ht) hw.nonempty]
      exact scanNonDecimal_exponent he ht whole
  | @decimal wholeWord fractionWord expWord whole fraction negative digits hw hf hne he =>
      have hb : DigitBoundary (.point :: (fractionWord ++ expWord ++ rest)) := by trivial
      have hs := hw.scan hb
      simp only [List.cons_append, List.append_assoc] at *
      simp only [scanMagnitude, hs]
      simpa only [List.append_assoc] using scanDecimal_complete hw hf hne he ht

theorem MagnitudeWord.notHead {word : List Symbol} {m : Magnitude} (h : MagnitudeWord word m)
    (s : Symbol) (hd : ∀ d, s ≠ .digit d) (hp : s ≠ .point) (rest : List Symbol) :
    NotHead s (word ++ rest) := by
  cases h with
  | ratio hn hb ha hden => simpa only [List.append_assoc] using hn.notHead s hd _
  | integer hw he => simpa only [List.append_assoc] using hw.notHead s hd _
  | decimal hw hf hne he =>
      cases hw with
      | empty =>
          intro ys hy
          exact hp (List.cons.inj hy).1.symm
      | nonempty hw => simpa only [List.append_assoc] using hw.notHead s hd _

theorem SignWord.notHead {word : List Symbol} {negative : Bool} (h : SignWord word negative)
    (s : Symbol) (hp : s ≠ .plus) (hm : s ≠ .minus) {rest : List Symbol}
    (hr : NotHead s rest) : NotHead s (word ++ rest) := by
  cases h <;> simp_all [NotHead, ne_comm]

theorem LiteralWord.capture_return {xs : List Symbol} {negative : Bool} {m : Magnitude}
    (h : LiteralWord xs negative m) : parseCapture xs = some (negative, m) := by
  cases h with
  | @surround before after signWord word negative m hb hs hw ha =>
      have hsign := hs.scan (hw.notHead .plus (by intro d; simp) (by decide) after)
        (hw.notHead .minus (by intro d; simp) (by decide) after)
      have hblank := hs.notHead .blank (by decide) (by decide)
        (hw.notHead .blank (by intro d; simp) (by decide) after)
      have hskip := skipBlanks_complete hb hblank
      simp only [List.append_assoc] at *
      unfold parseCapture
      rw [hskip, hsign]
      simp only [hw.scan ha, ha.skip, ↓reduceIte]

theorem LiteralWord.unique {xs : List Symbol} {n n' : Bool} {m m' : Magnitude}
    (h : LiteralWord xs n m) (h' : LiteralWord xs n' m') : n = n' ∧ m = m' := by
  exact Prod.mk.inj (Option.some.inj (h.capture_return.symm.trans h'.capture_return))

theorem parseSymbols_complete {xs : List Symbol} {negative : Bool} {m : Magnitude}
    (h : LiteralWord xs negative m) (hv : m.Valid) :
    parseSymbols xs = some (signedValue negative m.denote) := by
  simp [parseSymbols, h.capture_return, hv, Magnitude.value_eq_denote]

theorem parseSymbols_eq_some_iff (xs : List Symbol) (q : ℚ) :
    parseSymbols xs = some q ↔
      ∃ negative magnitude, LiteralWord xs negative magnitude ∧ magnitude.Valid ∧
        q = signedValue negative magnitude.denote := by
  constructor
  · exact parseSymbols_sound
  · rintro ⟨negative, m, h, hv, rfl⟩
    exact parseSymbols_complete h hv

end SixBirdsQGGR.RationalText
