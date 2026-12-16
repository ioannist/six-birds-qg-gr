import SixBirdsQGGR.Operational.TrustedFilterEvents
import SixBirdsQGGR.Process.SelectiveFilterCone

/-! Actual selected-word ratios and their positive quadratic-form scaling.
The words retain all complementary outcomes in the earlier complete protocol.
No event probability is used as a denominator. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix
namespace SixBirdsQGGR.Operational.TrustedFilter
open Process Process.SelectiveFilter

def selectedAmplitude (P : List Symbol) : Amplitudes := wordAmplitude P (selected P)

theorem amplitude_nonzero (s : Symbol) (i : Qubit) : amplitude s i ≠ 0 := by
  cases s <;> dsimp [amplitude,damping,phase] <;> split_ifs <;> simp

theorem selected_nonzero (P : List Symbol) (i : Qubit) : selectedAmplitude P i ≠ 0 := by
  induction P with
  | nil => simp [selectedAmplitude,wordAmplitude]
  | cons s P ih =>
    change selectedAmplitude P i * amplitude s i ≠ 0
    exact mul_ne_zero ih (amplitude_nonzero s i)

theorem selected_singleton (s : Symbol) (i : Qubit) : selectedAmplitude [s] i = amplitude s i := by
  simp [selectedAmplitude,wordAmplitude,selected,branchAmplitude]

theorem selected_append (P Q : List Symbol) (i : Qubit) :
    selectedAmplitude (P ++ Q) i = selectedAmplitude Q i * selectedAmplitude P i := by
  induction P with
  | nil => simp [selectedAmplitude,wordAmplitude]
  | cons s P ih =>
    change selectedAmplitude (P ++ Q) i * amplitude s i =
      selectedAmplitude Q i * (selectedAmplitude P i * amplitude s i)
    rw [ih,mul_assoc]

theorem selected_replicate (s : Symbol) (n : ℕ) (i : Qubit) :
    selectedAmplitude (List.replicate n s) i = amplitude s i ^ n := by
  induction n with
  | zero => simp [selectedAmplitude,wordAmplitude,selected]
  | succ n ih =>
    change selectedAmplitude (List.replicate n s) i * amplitude s i = _
    rw [ih,pow_succ]

def ratio (P : List Symbol) : ℂ := selectedAmplitude P 0 / selectedAmplitude P 1

theorem ratio_append (P Q : List Symbol) : ratio (P ++ Q) = ratio Q * ratio P := by
  simp only [ratio,selected_append,div_eq_mul_inv,mul_inv_rev]
  ring

theorem ratio_replicate (s : Symbol) (n : ℕ) : ratio (List.replicate n s) = ratio [s] ^ n := by
  simp only [ratio,selected_replicate,selected_singleton,div_pow]

def exponent : Symbol → ℂ
  | .leftOne => -1
  | .rightOne => 1
  | .leftSqrt => -(Real.sqrt 2 : ℂ)
  | .rightSqrt => (Real.sqrt 2 : ℂ)
  | .phase => -((angle : ℂ) * Complex.I)
  | .inversePhase => (angle : ℂ) * Complex.I

theorem ratio_singleton (s : Symbol) : ratio [s] = Complex.exp (exponent s) := by
  cases s <;> simp [ratio,selected_singleton,amplitude,damping,phase,exponent,
    Complex.exp_neg,neg_mul]

def signedWord (pos neg : Symbol) : ℤ → List Symbol
  | .ofNat n => List.replicate n pos
  | .negSucc n => List.replicate (n+1) neg

theorem ratio_signed (pos neg : Symbol) (c : ℂ) (hp : exponent pos = c)
    (hn : exponent neg = -c) (z : ℤ) :
    ratio (signedWord pos neg z) = Complex.exp ((z : ℂ) * c) := by
  cases z with
  | ofNat n =>
    simpa [signedWord,ratio_replicate,ratio_singleton,hp] using (Complex.exp_nat_mul c n).symm
  | negSucc n =>
    rw [signedWord,ratio_replicate,ratio_singleton,hn,← Complex.exp_nat_mul]
    congr 1
    simp only [Int.cast_negSucc,Nat.cast_add,Nat.cast_one]
    ring

def integerWord (m n k : ℤ) : List Symbol :=
  (signedWord .rightOne .leftOne m ++ signedWord .rightSqrt .leftSqrt n) ++
    signedWord .inversePhase .phase k

theorem integer_word_ratio (m n k : ℤ) :
    ratio (integerWord m n k) =
      Complex.exp ((m : ℂ) + (n : ℂ) * (Real.sqrt 2 : ℂ) + (k : ℂ) * (angle : ℂ) * Complex.I) := by
  rw [integerWord,ratio_append,ratio_append]
  rw [ratio_signed .rightOne .leftOne 1 rfl rfl,
    ratio_signed .rightSqrt .leftSqrt (Real.sqrt 2 : ℂ) rfl rfl,
    ratio_signed .inversePhase .phase ((angle : ℂ) * Complex.I) rfl rfl]
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  ring

def wordScale (P : List Symbol) : ℝ := Complex.normSq (selectedAmplitude P 1) / 2

theorem word_scale_pos (P : List Symbol) : 0 < wordScale P :=
  div_pos (Complex.normSq_pos.mpr (selected_nonzero P 1)) (by norm_num)

theorem selected_event_ratio (P : List Symbol) (R : CMatrix Qubit Qubit) :
    wordProbability P (selected P) 0 (switch WitnessModel.target R) =
      (wordScale P : ℂ) * quadratic R (fun i => if i=0 then star (ratio P) else 1) := by
  have ha := selected_nonzero P 1
  have he : star (selectedAmplitude P) = fun i =>
      star (selectedAmplitude P 1) * (if i=0 then star (ratio P) else 1) := by
    funext i
    fin_cases i
    · norm_num [Pi.star_apply,ratio,star_div₀]
      have hs : (starRingEnd ℂ) (selectedAmplitude P 1) ≠ 0 := by exact star_ne_zero.mpr ha
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ hs]
    · norm_num [Pi.star_apply]
  have hn : star (star (selectedAmplitude P 1)) * star (selectedAmplitude P 1) =
      (Complex.normSq (selectedAmplitude P 1) : ℂ) := by
    rw [star_star]
    simpa only [Complex.star_def] using Complex.mul_conj (selectedAmplitude P 1)
  rw [word_event_return]
  change (1/2 : ℂ) * quadratic R (star (selectedAmplitude P)) = _
  rw [he,quadratic_smul,hn]
  simp only [wordScale,Complex.ofReal_div,Complex.ofReal_ofNat]
  ring

end SixBirdsQGGR.Operational.TrustedFilter
