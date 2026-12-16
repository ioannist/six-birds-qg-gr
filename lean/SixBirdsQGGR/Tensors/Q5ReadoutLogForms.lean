import SixBirdsQGGR.Certificates.Q5ReadoutFactors
import SixBirdsQGGR.Entropy.LogFactorization

/-! Exact real-log linear forms for the original scalar readouts at zero.
Each integer source/fiber sum and positive-factor identity is kernel checked.
Only zero-valued unused labels are padded; original density/derivative returns
are supplied separately by the physical mask theorems. -/
noncomputable section
open scoped BigOperators
open SixBirdsQGGR.Certificates SixBirdsQGGR.LogCertificate
namespace SixBirdsQGGR.Q5
set_option maxRecDepth 20000

theorem readoutProbability_zero_data (c : Fin 19) (a : Fin 81) :
    readoutProbability c 0 (formFlat.symm a)=(q5ReadoutMassData c a:ℝ)/(sourceDenominator:ℝ) := by
  rw [readoutProbability_zero_rational,(q5ReadoutData_return c a).1]

theorem readoutProbabilityDot_zero_data (c : Fin 19) (a : Fin 81) :
    readoutProbabilityDot c 0 (formFlat.symm a)=
      (q5ReadoutTangentData c a:ℝ)/(sourceTangentDenominator:ℝ) := by
  rw [readoutProbabilityDot_zero_rational,(q5ReadoutData_return c a).2]

theorem readout_log_factor_return (c : Fin 19) (a : Fin 81) :
    Real.log ((q5ReadoutMassData c a:ℝ)/(sourceDenominator:ℝ))=
      ∑ p,(q5ReadoutExponent c a p:ℝ)*Real.log (q5LogFactor p:ℝ) := by
  have hd : (∏ p,q5LogFactor p^(q5FactorExponents q5DenominatorFactorCode p))=sourceDenominator :=
    (q5FactorValue_return _).trans q5DenominatorFactorCode_return
  have hh := log_quotient_factorization q5LogFactor
    (q5FactorExponents (q5ReadoutFactorCode c a)) (q5FactorExponents q5DenominatorFactorCode)
    q5LogFactor_pos _ sourceDenominator (q5FactorValue_return _) hd
  rw [q5ReadoutFactorCode_return] at hh
  by_cases hz : q5ReadoutMassData c a=0
  · have he : Real.log ((sourceDenominator:ℝ)/(sourceDenominator:ℝ))=
        Real.log ((q5ReadoutMassData c a:ℝ)/(sourceDenominator:ℝ)) := by
      rw [hz]
      norm_num [sourceDenominator]
    simpa only [if_pos hz,he,q5ReadoutExponent] using hh
  · simpa only [if_neg hz,q5ReadoutExponent] using hh

theorem readoutEntropy_zero_table (c : Fin 19) :
    readoutEntropy c 0= -∑ a : Fin 81,
      (q5ReadoutMassData c a:ℝ)/(sourceDenominator:ℝ)*
        Real.log ((q5ReadoutMassData c a:ℝ)/(sourceDenominator:ℝ)) := by
  calc
    _ = ∑ a : Fin 81,Real.negMulLog (readoutProbability c 0 (formFlat.symm a)) :=
      (Equiv.sum_comp formFlat.symm (fun a => Real.negMulLog (readoutProbability c 0 a))).symm
    _ = _ := by simp only [readoutProbability_zero_data,Real.negMulLog,neg_mul,Finset.sum_neg_distrib]

theorem readoutEntropySlope_zero_table (c : Fin 19) :
    readoutEntropySlope c 0= -∑ a : Fin 81,
      (q5ReadoutTangentData c a:ℝ)/(sourceTangentDenominator:ℝ)*
        Real.log ((q5ReadoutMassData c a:ℝ)/(sourceDenominator:ℝ)) := by
  unfold readoutEntropySlope
  congr 1
  calc
    _ = ∑ a : Fin 81,readoutProbabilityDot c 0 (formFlat.symm a)*
        Real.log (readoutProbability c 0 (formFlat.symm a)) :=
      (Equiv.sum_comp formFlat.symm
        (fun a => readoutProbabilityDot c 0 a*Real.log (readoutProbability c 0 a))).symm
    _ = _ := by simp only [readoutProbability_zero_data,readoutProbabilityDot_zero_data]

theorem readoutEntropy_prime_form (c : Fin 19) :
    readoutEntropy c 0=∑ p,(q5ReadoutEntropyNumerator c p:ℝ)/(sourceDenominator:ℝ)*
      Real.log (q5LogFactor p:ℝ) := by
  rw [readoutEntropy_zero_table]
  simp_rw [readout_log_factor_return]
  calc
    _ = ∑ p,((((-∑ a,(q5ReadoutMassData c a:ℤ)*q5ReadoutExponent c a p):ℤ):ℝ)/
          (sourceDenominator:ℝ))*Real.log (q5LogFactor p:ℝ) := by
      simpa only [Int.cast_natCast] using weighted_integer_log_form
        (fun a => (q5ReadoutMassData c a:ℤ)) (q5ReadoutExponent c)
        (fun p => Real.log (q5LogFactor p:ℝ)) (sourceDenominator:ℝ)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← (q5ReadoutCoefficients_return c p).1]

theorem readoutEntropySlope_prime_form (c : Fin 19) :
    readoutEntropySlope c 0=∑ p,(q5ReadoutSlopeNumerator c p:ℝ)/(sourceTangentDenominator:ℝ)*
      Real.log (q5LogFactor p:ℝ) := by
  rw [readoutEntropySlope_zero_table]
  simp_rw [readout_log_factor_return]
  calc
    _ = ∑ p,((((-∑ a,q5ReadoutTangentData c a*q5ReadoutExponent c a p):ℤ):ℝ)/
          (sourceTangentDenominator:ℝ))*Real.log (q5LogFactor p:ℝ) :=
      weighted_integer_log_form (q5ReadoutTangentData c) (q5ReadoutExponent c)
        (fun p => Real.log (q5LogFactor p:ℝ)) (sourceTangentDenominator:ℝ)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← (q5ReadoutCoefficients_return c p).2]

end SixBirdsQGGR.Q5
