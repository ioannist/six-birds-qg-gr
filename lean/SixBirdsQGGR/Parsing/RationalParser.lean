import SixBirdsQGGR.Parsing.RationalSyntax

/-! A total parser for the broad Fraction literal grammar on classified symbols.
It retains slash whitespace, optional signs, empty decimal tails, exponents,
and underscores.  Invalid literals and zero denominators return none.
This is not a theorem about the CPython interpreter or JSON byte decoding. -/
namespace SixBirdsQGGR.RationalText

def scanExponent : List Symbol → Option ((Bool × List Digit) × List Symbol)
  | .exponent :: xs =>
      let sign := scanSign xs
      (scanDigits sign.2).map (fun p => ((sign.1, p.1), p.2))
  | xs => some ((false, []), xs)

theorem scanExponent_sound {xs : List Symbol} {p : (Bool × List Digit) × List Symbol}
    (h : scanExponent xs = some p) :
    ∃ word, ExponentWord word p.1.1 p.1.2 ∧ xs = word ++ p.2 := by
  cases xs with
  | nil => simp only [scanExponent, Option.some.injEq] at h; subst p; exact ⟨[], .absent, rfl⟩
  | cons s xs =>
      cases s with
      | exponent =>
          simp only [scanExponent] at h
          cases hd : scanDigits (scanSign xs).2 with
          | none => simp [hd] at h
          | some d =>
              simp only [hd, Option.map_some, Option.some.injEq] at h
              subst p
              obtain ⟨sw, hs, he⟩ := scanSign_sound xs
              obtain ⟨dw, hdw, hed, _⟩ := scanDigits_sound hd
              refine ⟨.exponent :: sw ++ dw, ExponentWord.present hs hdw, ?_⟩
              calc
                .exponent :: xs = .exponent :: (sw ++ (scanSign xs).2) := congrArg (Symbol.exponent :: ·) he
                _ = .exponent :: (sw ++ (dw ++ d.2)) := congrArg (fun ys => Symbol.exponent :: (sw ++ ys)) hed
                _ = _ := by simp [List.append_assoc]
      | _ =>
          simp only [scanExponent, Option.some.injEq] at h
          subst p
          exact ⟨[], .absent, rfl⟩

def scanAfterMantissa (whole fraction : List Digit) (xs : List Symbol) :
    Option (Magnitude × List Symbol) :=
  (scanExponent xs).map (fun p => (.decimal whole fraction p.1.1 p.1.2, p.2))

theorem scanAfterMantissa_sound {whole fraction : List Digit} {xs : List Symbol}
    {p : Magnitude × List Symbol} (h : scanAfterMantissa whole fraction xs = some p) :
    ∃ word negative exponentDigits,
      ExponentWord word negative exponentDigits ∧
      p.1 = .decimal whole fraction negative exponentDigits ∧ xs = word ++ p.2 := by
  unfold scanAfterMantissa at h
  cases he : scanExponent xs with
  | none => simp [he] at h
  | some e =>
      simp only [he, Option.map_some, Option.some.injEq] at h
      subst p
      obtain ⟨word, hw, hed⟩ := scanExponent_sound he
      exact ⟨word, e.1.1, e.1.2, hw, rfl, hed⟩

def scanDecimal (whole : List Digit) (xs : List Symbol) : Option (Magnitude × List Symbol) :=
  let fraction := scanOptionalDigits xs
  if whole = [] ∧ fraction.1 = [] then none
  else scanAfterMantissa whole fraction.1 fraction.2

theorem scanDecimal_sound {whole : List Digit} {wholeWord xs : List Symbol}
    (hw : OptionalDigits wholeWord whole) {p : Magnitude × List Symbol}
    (h : scanDecimal whole xs = some p) :
    ∃ word, MagnitudeWord (wholeWord ++ .point :: word) p.1 ∧ xs = word ++ p.2 := by
  unfold scanDecimal at h
  dsimp only at h
  split_ifs at h with hn
  obtain ⟨fw, hf, hef⟩ := scanOptionalDigits_sound xs
  obtain ⟨ew, negative, exponentDigits, he, hp, hed⟩ := scanAfterMantissa_sound h
  have hne : whole ≠ [] ∨ (scanOptionalDigits xs).1 ≠ [] := by tauto
  refine ⟨fw ++ ew, ?_, ?_⟩
  · rw [hp]
    simpa [List.append_assoc] using MagnitudeWord.decimal hw hf hne he
  · calc
      xs = fw ++ (scanOptionalDigits xs).2 := hef
      _ = fw ++ (ew ++ p.2) := congrArg (fw ++ ·) hed
      _ = _ := by simp [List.append_assoc]

def scanNonDecimal (whole : List Digit) (xs : List Symbol) : Option (Magnitude × List Symbol) :=
  match skipBlanks xs with
  | .slash :: ys =>
      (scanDigits (skipBlanks ys)).map (fun p => (.ratio whole p.1, p.2))
  | _ => scanAfterMantissa whole [] xs

theorem scanNonDecimal_sound {whole : List Digit} {wholeWord xs : List Symbol}
    (hw : DigitWord wholeWord whole) {p : Magnitude × List Symbol}
    (h : scanNonDecimal whole xs = some p) :
    ∃ word, MagnitudeWord (wholeWord ++ word) p.1 ∧ xs = word ++ p.2 := by
  unfold scanNonDecimal at h
  split at h
  · rename_i ys hy
    cases hd : scanDigits (skipBlanks ys) with
    | none => simp [hd] at h
    | some d =>
        simp only [hd, Option.map_some, Option.some.injEq] at h
        subst p
        obtain ⟨before, hb, heb⟩ := skipBlanks_sound xs
        obtain ⟨after, ha, hea⟩ := skipBlanks_sound ys
        obtain ⟨dw, hdw, hed, _⟩ := scanDigits_sound hd
        refine ⟨before ++ .slash :: after ++ dw, ?_, ?_⟩
        · simpa [List.append_assoc] using MagnitudeWord.ratio hw hb ha hdw
        · calc
            xs = before ++ skipBlanks xs := heb
            _ = before ++ .slash :: ys := congrArg (before ++ ·) hy
            _ = before ++ .slash :: (after ++ skipBlanks ys) :=
              congrArg (fun zs => before ++ Symbol.slash :: zs) hea
            _ = before ++ .slash :: (after ++ (dw ++ d.2)) :=
              congrArg (fun zs => before ++ Symbol.slash :: (after ++ zs)) hed
            _ = _ := by simp [List.append_assoc]
  · obtain ⟨ew, negative, exponentDigits, he, hp, hed⟩ := scanAfterMantissa_sound h
    refine ⟨ew, ?_, hed⟩
    rw [hp]
    exact MagnitudeWord.integer hw he

def scanMagnitude (xs : List Symbol) : Option (Magnitude × List Symbol) :=
  let whole := scanOptionalDigits xs
  match whole.2 with
  | .point :: ys => scanDecimal whole.1 ys
  | _ => if whole.1 = [] then none else scanNonDecimal whole.1 whole.2

theorem scanMagnitude_sound {xs : List Symbol} {p : Magnitude × List Symbol}
    (h : scanMagnitude xs = some p) :
    ∃ word, MagnitudeWord word p.1 ∧ xs = word ++ p.2 := by
  obtain ⟨wholeWord, hw, hew⟩ := scanOptionalDigits_sound xs
  unfold scanMagnitude at h
  dsimp only at h
  split at h
  · rename_i ys hy
    obtain ⟨word, hw', he⟩ := scanDecimal_sound hw h
    refine ⟨wholeWord ++ .point :: word, hw', ?_⟩
    calc
      xs = wholeWord ++ (scanOptionalDigits xs).2 := hew
      _ = wholeWord ++ .point :: ys := congrArg (wholeWord ++ ·) hy
      _ = wholeWord ++ .point :: (word ++ p.2) := congrArg (fun zs => wholeWord ++ Symbol.point :: zs) he
      _ = _ := by simp [List.append_assoc]
  · split_ifs at h with hn
    obtain ⟨word, hw', he⟩ := scanNonDecimal_sound (hw.nonempty_word hn) h
    refine ⟨wholeWord ++ word, hw', ?_⟩
    calc
      xs = wholeWord ++ (scanOptionalDigits xs).2 := hew
      _ = wholeWord ++ (word ++ p.2) := congrArg (wholeWord ++ ·) he
      _ = _ := by simp [List.append_assoc]

def parseCapture (xs : List Symbol) : Option (Bool × Magnitude) :=
  let sign := scanSign (skipBlanks xs)
  match scanMagnitude sign.2 with
  | none => none
  | some p => if skipBlanks p.2 = [] then some (sign.1, p.1) else none

theorem parseCapture_sound {xs : List Symbol} {p : Bool × Magnitude}
    (h : parseCapture xs = some p) : LiteralWord xs p.1 p.2 := by
  unfold parseCapture at h
  cases hm : scanMagnitude (scanSign (skipBlanks xs)).2 with
  | none => simp [hm] at h
  | some m =>
      simp only [hm] at h
      split_ifs at h with ht
      · simp only [Option.some.injEq] at h
        subst p
        obtain ⟨before, hb, heb⟩ := skipBlanks_sound xs
        obtain ⟨sw, hs, hes⟩ := scanSign_sound (skipBlanks xs)
        obtain ⟨mw, hw, hem⟩ := scanMagnitude_sound hm
        obtain ⟨after, ha, hea⟩ := skipBlanks_sound m.2
        have he : xs = before ++ sw ++ mw ++ after := by
          rw [ht, List.append_nil] at hea
          rw [heb, hes, hem, hea]
          simp [List.append_assoc]
        exact (congrArg (fun ys => LiteralWord ys (scanSign (skipBlanks xs)).1 m.1) he).mpr
          (LiteralWord.surround hb hs hw ha)

def parseSymbols (xs : List Symbol) : Option ℚ :=
  match parseCapture xs with
  | none => none
  | some p => if p.2.Valid then some (signedValue p.1 p.2.value) else none

theorem parseSymbols_sound {xs : List Symbol} {q : ℚ} (h : parseSymbols xs = some q) :
    ∃ negative magnitude, LiteralWord xs negative magnitude ∧ magnitude.Valid ∧
      q = signedValue negative magnitude.denote := by
  unfold parseSymbols at h
  cases hp : parseCapture xs with
  | none => simp [hp] at h
  | some p =>
      simp only [hp] at h
      split_ifs at h with hv
      · simp only [Option.some.injEq] at h
        exact ⟨p.1, p.2, parseCapture_sound hp, hv, h ▸ by rw [Magnitude.value_eq_denote]⟩

end SixBirdsQGGR.RationalText
