import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-! Decimal digit words for the Fraction-string bridge.  The grammar is
independent of the scanner: underscores may occur singly between digits.
Digits already carry their numeric range; Unicode classification is separate. -/
namespace SixBirdsQGGR.RationalText

abbrev Digit := Fin 10

inductive Symbol where
  | digit (value : Digit)
  | blank | plus | minus | point | slash | exponent | separator
  deriving DecidableEq, Repr

inductive TailWord : List Symbol → List Digit → Prop where
  | nil : TailWord [] []
  | digit (d : Digit) {word digits} (h : TailWord word digits) :
      TailWord (.digit d :: word) (d :: digits)
  | separated (d : Digit) {word digits} (h : TailWord word digits) :
      TailWord (.separator :: .digit d :: word) (d :: digits)

inductive DigitWord : List Symbol → List Digit → Prop where
  | head (d : Digit) {word digits} (h : TailWord word digits) :
      DigitWord (.digit d :: word) (d :: digits)

def scanMore : List Symbol → List Digit × List Symbol
  | .digit d :: xs => let p := scanMore xs; (d :: p.1, p.2)
  | .separator :: .digit d :: xs => let p := scanMore xs; (d :: p.1, p.2)
  | xs => ([], xs)

def scanDigits : List Symbol → Option (List Digit × List Symbol)
  | .digit d :: xs => let p := scanMore xs; some (d :: p.1, p.2)
  | _ => none

/-- A suffix at which a complete digit word must end. -/
def DigitBoundary : List Symbol → Prop
  | .digit _ :: _ => False
  | .separator :: .digit _ :: _ => False
  | _ => True

theorem scanMore_sound (xs : List Symbol) :
    ∃ word, TailWord word (scanMore xs).1 ∧ xs = word ++ (scanMore xs).2 := by
  fun_induction scanMore xs with
  | case1 d xs p ih =>
      obtain ⟨word, hw, he⟩ := ih
      exact ⟨.digit d :: word, TailWord.digit d hw, by simpa [scanMore] using congrArg (Symbol.digit d :: ·) he⟩
  | case2 d xs p ih =>
      obtain ⟨word, hw, he⟩ := ih
      exact ⟨.separator :: .digit d :: word, TailWord.separated d hw,
        by simpa [scanMore] using congrArg (fun ys => Symbol.separator :: .digit d :: ys) he⟩
  | case3 xs _ _ => exact ⟨[], TailWord.nil, by simp_all⟩

theorem scanMore_boundary (xs : List Symbol) : DigitBoundary (scanMore xs).2 := by
  fun_induction scanMore xs with
  | case1 d xs p ih => exact ih
  | case2 d xs p ih => exact ih
  | case3 xs _ _ => simp_all [DigitBoundary]

theorem scanMore_at_boundary {xs : List Symbol} (h : DigitBoundary xs) :
    scanMore xs = ([], xs) := by
  cases xs with
  | nil => rfl
  | cons s xs =>
      cases s <;> try rfl
      · simp [DigitBoundary] at h
      · cases xs with
        | nil => rfl
        | cons s xs => cases s <;> simp_all [scanMore, DigitBoundary]

theorem TailWord.scan {word : List Symbol} {digits : List Digit}
    (h : TailWord word digits) {rest : List Symbol} (hb : DigitBoundary rest) :
    scanMore (word ++ rest) = (digits, rest) := by
  induction h with
  | nil => exact scanMore_at_boundary hb
  | digit d h ih => simpa [scanMore] using congrArg (fun p : List Digit × List Symbol => (d :: p.1,p.2)) ih
  | separated d h ih => simpa [scanMore] using congrArg (fun p : List Digit × List Symbol => (d :: p.1,p.2)) ih

theorem DigitWord.scan {word : List Symbol} {digits : List Digit}
    (h : DigitWord word digits) {rest : List Symbol} (hb : DigitBoundary rest) :
    scanDigits (word ++ rest) = some (digits, rest) := by
  cases h with
  | head d h => simp [scanDigits, h.scan hb]

theorem scanDigits_sound {xs : List Symbol} {digits : List Digit} {rest : List Symbol}
    (h : scanDigits xs = some (digits, rest)) :
    ∃ word, DigitWord word digits ∧ xs = word ++ rest ∧ DigitBoundary rest := by
  cases xs with
  | nil => simp [scanDigits] at h
  | cons s xs =>
      cases s with
      | digit d =>
          simp only [scanDigits, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨word, hw, he⟩ := scanMore_sound xs
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨.digit d :: word, DigitWord.head d hw,
            by simpa using congrArg (Symbol.digit d :: ·) he, scanMore_boundary xs⟩
      | _ => simp [scanDigits] at h

theorem DigitWord.nonempty {word digits} (h : DigitWord word digits) : digits ≠ [] := by
  cases h
  simp

/-- Ordinary positional notation, independent of the scanner and fold. -/
def placeValue : List Digit → ℕ
  | [] => 0
  | d :: ds => d.val * 10 ^ ds.length + placeValue ds

def digitFold (ds : List Digit) (acc : ℕ := 0) : ℕ :=
  ds.foldl (fun n d => n * 10 + d.val) acc

theorem digitFold_eq (ds : List Digit) (acc : ℕ) :
    digitFold ds acc = acc * 10 ^ ds.length + placeValue ds := by
  induction ds generalizing acc with
  | nil => simp [digitFold, placeValue]
  | cons d ds ih =>
      simp only [digitFold, List.foldl_cons]
      change digitFold ds (acc*10+d.val) = _
      rw [ih]
      simp only [List.length_cons, placeValue, pow_succ]
      ring

theorem digitFold_zero (ds : List Digit) : digitFold ds 0 = placeValue ds := by
  simp [digitFold_eq]

theorem placeValue_append (xs ys : List Digit) :
    placeValue (xs ++ ys) = placeValue xs * 10 ^ ys.length + placeValue ys := by
  induction xs with
  | nil => simp [placeValue]
  | cons d xs ih =>
      simp only [placeValue, List.cons_append, List.length_append, pow_add, ih]
      ring

theorem placeValue_lt (ds : List Digit) : placeValue ds < 10 ^ ds.length := by
  induction ds with
  | nil => simp [placeValue]
  | cons d ds ih =>
      have hd := d.isLt
      have hp : 0 < 10 ^ ds.length := by positivity
      simp only [placeValue, List.length_cons, pow_succ]
      nlinarith

end SixBirdsQGGR.RationalText
