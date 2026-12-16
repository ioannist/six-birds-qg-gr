import SixBirdsQGGR.Certificates.Q5EntropyIntervalData
import SixBirdsQGGR.Tensors.Q5ReadoutLogForms

/-! Exact real entropy and actual tangent enclosures in the original
twelve-decimal outward intervals. Positive factor identities are checked
independently of the factorization algorithm used to find the certificate. -/
noncomputable section
open scoped BigOperators
open SixBirdsQGGR.Certificates SixBirdsQGGR.LogCertificate
namespace SixBirdsQGGR.Q5

theorem q5Factor_real_log_bounds (p : Q5LogFactor) :
    (q5FactorLogLower p:ℝ) ≤ Real.log (q5LogFactor p:ℝ) ∧
      Real.log (q5LogFactor p:ℝ) ≤ (q5FactorLogUpper p:ℝ) := by
  have h := (q5FactorLogWitness p).check_sound _ _ (q5FactorLog_checks p)
  simpa only [q5FactorLogWitness_argument,Rat.cast_natCast] using h

theorem q5_factor_linear_form_bounds (c : Q5LogFactor → ℚ) :
    ((∑ p,signedLower (c p) (q5FactorLogLower p) (q5FactorLogUpper p):ℚ):ℝ) ≤
        ∑ p,(c p:ℝ)*Real.log (q5LogFactor p:ℝ) ∧
      (∑ p,(c p:ℝ)*Real.log (q5LogFactor p:ℝ)) ≤
        ((∑ p,signedUpper (c p) (q5FactorLogLower p) (q5FactorLogUpper p):ℚ):ℝ) := by
  simpa only [Rat.cast_sum,signedLower_cast,signedUpper_cast] using
    signed_sum_bounds Finset.univ (fun p => (c p:ℝ))
      (fun p => (q5FactorLogLower p:ℝ)) (fun p => (q5FactorLogUpper p:ℝ))
      (fun p => Real.log (q5LogFactor p:ℝ)) (fun p _ => q5Factor_real_log_bounds p)

theorem readoutEntropy_zero_interval (c : Fin 19) :
    (q5ClassEntropyLower c:ℝ) ≤ readoutEntropy c 0 ∧
      readoutEntropy c 0 ≤ (q5ClassEntropyUpper c:ℝ) := by
  have hb := q5_factor_linear_form_bounds (q5ClassEntropyCoefficient c)
  have he : (∑ p,(q5ClassEntropyCoefficient c p:ℝ)*Real.log (q5LogFactor p:ℝ))=
      readoutEntropy c 0 := by
    rw [readoutEntropy_prime_form]
    simp only [q5ClassEntropyCoefficient,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
  rw [he] at hb
  have hl : (q5ClassEntropyLower c:ℝ) ≤ (q5ClassEntropySignedLower c:ℝ) := by
    exact_mod_cast (q5ClassEntropy_checked c).1
  have hu : (q5ClassEntropySignedUpper c:ℝ) ≤ (q5ClassEntropyUpper c:ℝ) := by
    exact_mod_cast (q5ClassEntropy_checked c).2
  exact ⟨hl.trans hb.1,hb.2.trans hu⟩

theorem readoutEntropySlope_zero_interval (c : Fin 19) :
    (q5ClassSlopeLower c:ℝ) ≤ readoutEntropySlope c 0 ∧
      readoutEntropySlope c 0 ≤ (q5ClassSlopeUpper c:ℝ) := by
  have hb := q5_factor_linear_form_bounds (q5ClassSlopeCoefficient c)
  have he : (∑ p,(q5ClassSlopeCoefficient c p:ℝ)*Real.log (q5LogFactor p:ℝ))=
      readoutEntropySlope c 0 := by
    rw [readoutEntropySlope_prime_form]
    simp only [q5ClassSlopeCoefficient,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
  rw [he] at hb
  have hl : (q5ClassSlopeLower c:ℝ) ≤ (q5ClassSlopeSignedLower c:ℝ) := by
    exact_mod_cast (q5ClassSlope_checked c).1
  have hu : (q5ClassSlopeSignedUpper c:ℝ) ≤ (q5ClassSlopeUpper c:ℝ) := by
    exact_mod_cast (q5ClassSlope_checked c).2
  exact ⟨hl.trans hb.1,hb.2.trans hu⟩

theorem readoutEntropySlope_zero_ne_zero (c : Fin 19) (hc : c≠0) :
    readoutEntropySlope c 0≠0 := by
  have hb := readoutEntropySlope_zero_interval c
  rcases q5ClassSlope_excludes_zero c hc with hp | hn
  · have hpR : (0:ℝ)<(q5ClassSlopeLower c:ℝ) := by exact_mod_cast hp
    exact ne_of_gt (hpR.trans_le hb.1)
  · have hnR : (q5ClassSlopeUpper c:ℝ)<(0:ℝ) := by exact_mod_cast hn
    exact ne_of_lt (hb.2.trans_lt hnR)

end SixBirdsQGGR.Q5
