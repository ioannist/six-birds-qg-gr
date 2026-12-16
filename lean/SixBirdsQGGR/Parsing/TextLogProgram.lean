import SixBirdsQGGR.Parsing.RationalText
import SixBirdsQGGR.Entropy.RationalLogListProgram

/-! Return from accepted scientific literal text to actual real logarithm
enclosures.  The textual denotation is the independent grammar, not a supplied
parser result or a rounded rational substitute for the logarithm. -/
namespace SixBirdsQGGR.RationalText

def textLogBoundsProgram (text : String) (terms : ℕ := 24) : Option (ℚ × ℚ) := do
  let q ← parseText text
  LogCertificate.logBoundsProgram q terms

theorem textLogBoundsProgram_sound {text : String} {terms : ℕ} {bounds : ℚ × ℚ}
    (h : textLogBoundsProgram text terms = some bounds) :
    ∃ q, Denotes text q ∧ 0 < q ∧ 0 < terms ∧
      (bounds.1 : ℝ) ≤ Real.log (q : ℝ) ∧ Real.log (q : ℝ) ≤ (bounds.2 : ℝ) := by
  unfold textLogBoundsProgram at h
  cases hp : parseText text with
  | none => simp [hp] at h
  | some q =>
      simp only [hp] at h
      exact ⟨q, parseText_sound hp, LogCertificate.logBoundsProgram_sound h⟩

theorem textLogBoundsProgram_return {text : String} {q : ℚ} (h : Denotes text q) (terms : ℕ) :
    textLogBoundsProgram text terms = LogCertificate.logBoundsProgram q terms := by
  simp [textLogBoundsProgram, parseText_complete h]

theorem textLogBoundsProgram_complete {text : String} {q : ℚ} (h : Denotes text q)
    (hq : 0 < q) {terms : ℕ} (ht : 0 < terms) :
    ∃ bounds, textLogBoundsProgram text terms = some bounds := by
  rw [textLogBoundsProgram_return h]
  exact LogCertificate.logBoundsProgram_complete q hq terms ht

def roundedTextLogBoundsProgram (text : String) (terms scale : ℕ) : Option (ℚ × ℚ) := do
  let q ← parseText text
  LogCertificate.roundedLogBoundsProgram q terms scale

theorem roundedTextLogBoundsProgram_return {text : String} {q : ℚ}
    (h : Denotes text q) (terms scale : ℕ) :
    roundedTextLogBoundsProgram text terms scale =
      LogCertificate.roundedLogBoundsProgram q terms scale := by
  simp [roundedTextLogBoundsProgram, parseText_complete h]

theorem roundedTextLogBoundsProgram_sound {text : String} {terms scale : ℕ} {bounds : ℚ × ℚ}
    (h : roundedTextLogBoundsProgram text terms scale = some bounds) :
    ∃ q, Denotes text q ∧ 0 < scale ∧
      (bounds.1 : ℝ) ≤ Real.log (q : ℝ) ∧ Real.log (q : ℝ) ≤ (bounds.2 : ℝ) := by
  unfold roundedTextLogBoundsProgram at h
  cases hp : parseText text with
  | none => simp [hp] at h
  | some q =>
      simp only [hp] at h
      exact ⟨q, parseText_sound hp, LogCertificate.roundedLogBoundsProgram_scale_positive h,
        LogCertificate.roundedLogBoundsProgram_sound h⟩

end SixBirdsQGGR.RationalText
