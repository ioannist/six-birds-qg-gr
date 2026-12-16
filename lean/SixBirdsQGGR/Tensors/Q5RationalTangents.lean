import SixBirdsQGGR.Tensors.Q5FormReadouts

/-! Exact initial source and form-fiber tangents, derived from the original
rational probability curves. The tangent denominator is fifty times the
original product probability denominator; no independently entered spectral
derivative is assumed. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Q5

def bondTangentNumerator : Fin 3 → Fin 3 → ℤ :=
  ![![-2592,2592,0],![3456,-3456,0],![-16875,16875,0]]

def sourceTangentNumerator (u : Bridge) : ℤ :=
  bondTangentNumerator 0 (u 0)*(initialProbabilityNumerator 1 (u 1):ℤ)*(initialProbabilityNumerator 2 (u 2):ℤ)+
  (initialProbabilityNumerator 0 (u 0):ℤ)*bondTangentNumerator 1 (u 1)*(initialProbabilityNumerator 2 (u 2):ℤ)+
  (initialProbabilityNumerator 0 (u 0):ℤ)*(initialProbabilityNumerator 1 (u 1):ℤ)*bondTangentNumerator 2 (u 2)

def sourceTangentDenominator : ℕ := 50*sourceDenominator

theorem probabilityDot_zero_rational (e i : Fin 3) :
    Curve.probabilityDot e i=(bondTangentNumerator e i:ℝ)/(50*(bondProbabilityDenominator e:ℝ)) := by
  fin_cases e <;> fin_cases i <;>
    norm_num [Curve.probabilityDot,Curve.amplitudeDot,Curve.initial,Curve.rate,
      bondTangentNumerator,bondProbabilityDenominator,Matrix.cons_val_two]

theorem productProbabilityDot_zero_rational (u : Bridge) :
    productProbabilityDot 0 u=(sourceTangentNumerator u:ℝ)/(sourceTangentDenominator:ℝ) := by
  have hd := ((Curve.probability_hasDerivAt_zero 0 (u 0)).mul
    (Curve.probability_hasDerivAt_zero 1 (u 1))).mul (Curve.probability_hasDerivAt_zero 2 (u 2))
  have hd' : HasDerivAt (fun t => productProbability t u)
      ((Curve.probabilityDot 0 (u 0)*Curve.probability 1 0 (u 1)+
        Curve.probability 0 0 (u 0)*Curve.probabilityDot 1 (u 1))*Curve.probability 2 0 (u 2)+
        Curve.probability 0 0 (u 0)*Curve.probability 1 0 (u 1)*Curve.probabilityDot 2 (u 2)) 0 := by
    simpa [productProbability,Fin.prod_univ_succ,mul_assoc] using hd
  have he := (productProbability_hasDerivAt 0 u).unique hd'
  rw [he]
  simp_rw [probability_zero_rational,probabilityDot_zero_rational]
  unfold sourceTangentNumerator
  push_cast
  norm_num [bondProbabilityDenominator,sourceTangentDenominator,sourceDenominator,Matrix.cons_val_two]
  ring

def formMassNumerator (T : Finset (Fin 4)) (a : FormCoordinates) : ℕ :=
  ∑ u : Bridge,if formProjection T u=a then sourceWeight u else 0
def formTangentNumerator (T : Finset (Fin 4)) (a : FormCoordinates) : ℤ :=
  ∑ u : Bridge,if formProjection T u=a then sourceTangentNumerator u else 0

theorem formProbability_zero_rational (T : Finset (Fin 4)) (a : FormCoordinates) :
    formProbability T 0 a=(formMassNumerator T a:ℝ)/(sourceDenominator:ℝ) := by
  have hn : (formMassNumerator T a:ℝ)=
      ∑ u : Bridge,if formProjection T u=a then (sourceWeight u:ℝ) else 0 := by
    simp only [formMassNumerator,Nat.cast_sum,apply_ite,Nat.cast_zero]
  rw [hn,Finset.sum_div]
  simp only [formProbability,fiberSum,productProbability_zero_rational,ite_div,zero_div]

theorem formProbabilityDot_zero_rational (T : Finset (Fin 4)) (a : FormCoordinates) :
    formProbabilityDot T 0 a=(formTangentNumerator T a:ℝ)/(sourceTangentDenominator:ℝ) := by
  have hn : (formTangentNumerator T a:ℝ)=
      ∑ u : Bridge,if formProjection T u=a then (sourceTangentNumerator u:ℝ) else 0 := by
    simp only [formTangentNumerator,Int.cast_sum,apply_ite,Int.cast_zero]
  rw [hn,Finset.sum_div]
  simp only [formProbabilityDot,fiberSum,productProbabilityDot_zero_rational,ite_div,zero_div]

end SixBirdsQGGR.Q5
