import SixBirdsQGGR.Entropy.RationalLogBounds

/-! Discriminating kernel controls for the actual rational checker: negative
normalization exponents, omitted/shrunken tails, signed coefficients and exact
negative rounding boundaries. Rejections exercise the same acceptance formula.
-/
noncomputable section
namespace SixBirdsQGGR.LogCertificate
set_option maxRecDepth 20000

def halfWitness : Witness := ⟨1/2,1,-1,4⟩
def twoWitness : Witness := ⟨2,1,1,1⟩
def oneWitness : Witness := ⟨1,1,0,1⟩

theorem negative_exponent_acceptance : halfWitness.check (-7/10) (-69/100)=true := by
  decide +kernel

theorem negative_exponent_actual_log :
    (-7/10 : ℝ) ≤ Real.log (1/2) ∧ Real.log (1/2) ≤ (-69/100 : ℝ) := by
  simpa [halfWitness] using halfWitness.check_sound _ _ negative_exponent_acceptance

theorem wrong_normalization_rejected :
    (Witness.mk (1/2) 1 1 4).check (-7/10) (-69/100)=false := by decide +kernel

theorem negative_endpoint_reversal_rejected :
    halfWitness.check (rawLowerRat 1 4-rawLowerRat 2 4)
      (rawUpperRat 1 4-rawUpperRat 2 4)=false := by decide +kernel

theorem original_tail_accepted : twoWitness.check (2/3) (25/36)=true := by decide +kernel

theorem half_tail_rejected : twoWitness.check (2/3) (49/72)=false := by decide +kernel

theorem zero_tail_rejected : twoWitness.check (2/3) (2/3)=false := by decide +kernel

theorem one_exact_boundary : oneWitness.check 0 0=true := by decide +kernel

theorem zero_terms_rejected : (Witness.mk 1 1 0 0).check 0 0=false := by decide +kernel

theorem out_of_range_rejected : (Witness.mk 2 2 0 1).check 0 1=false := by decide +kernel

theorem nonpositive_argument_rejected :
    (Witness.mk 0 1 0 1).check 0 0=false ∧
      (Witness.mk (-1) 1 0 1).check 0 0=false := by decide +kernel

theorem signed_endpoint_control :
    signedLower (-2 : ℚ) 1 2 = -4 ∧ signedUpper (-2 : ℚ) 1 2 = -2 ∧
      signedLower (0 : ℚ) 1 2=0 ∧ signedUpper (0 : ℚ) 1 2=0 := by decide +kernel

theorem negative_rounding_control :
    outwardLower (-1/3) 10 = -2/5 ∧ outwardUpper (-1/3) 10 = -3/10 ∧
      outwardLower (-7/10) 10 = -7/10 ∧ outwardUpper (-7/10) 10 = -7/10 := by decide +kernel

theorem missing_positive_scale_fails :
    ¬((1 : ℚ) ≤ outwardUpper 1 0) := by decide +kernel

end SixBirdsQGGR.LogCertificate
