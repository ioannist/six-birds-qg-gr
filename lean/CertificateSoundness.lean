import CoefficientReturn
import FormalRatio

/-! P223 SOURCE ONLY: certificate data contain integers, not mathematical
conclusions. Successful verification returns to the actual formal fraction field. -/
namespace SixBirdsQGGR.CutPartition.Codes

structure CoefficientCertificate where
  exponent : ℕ
  leftCoefficient : ℕ
  rightCoefficient : ℕ
  deriving DecidableEq, Repr

/-- The claimed signed difference is derived from the two claimed counts. -/
def CoefficientCertificate.difference (c : CoefficientCertificate) : ℤ :=
  (c.leftCoefficient : ℤ) - (c.rightCoefficient : ℤ)

def checkRaw {t i e : ℕ} (G : GraphCode t i e) (left right : Vector ℕ e)
    (mask : Fin t → Bool) (c : CoefficientCertificate) : Bool :=
  decide (coefficientCount G left mask c.exponent = c.leftCoefficient ∧
    coefficientCount G right mask c.exponent = c.rightCoefficient ∧
    c.leftCoefficient ≠ c.rightCoefficient)

def checkNormalized {t i e : ℕ} (G : GraphCode t i e) (left right : Vector ℕ e)
    (mask : Fin t → Bool) (c : CoefficientCertificate) : Bool :=
  decide (crossCount G left right mask c.exponent = c.leftCoefficient ∧
    crossCount G right left mask c.exponent = c.rightCoefficient ∧
    c.leftCoefficient ≠ c.rightCoefficient)

theorem checkRaw_sound {t i e : ℕ} (G : GraphCode t i e)
    (left right : Vector ℕ e) (mask : Fin t → Bool) (c : CoefficientCertificate)
    (hc : checkRaw G left right mask c = true) :
    polynomial G.graph (terminals t i) (region mask) left.get ≠
      polynomial G.graph (terminals t i) (region mask) right.get := by
  have h : coefficientCount G left mask c.exponent = c.leftCoefficient ∧
      coefficientCount G right mask c.exponent = c.rightCoefficient ∧
      c.leftCoefficient ≠ c.rightCoefficient := of_decide_eq_true hc
  intro he
  have hk := congrArg (fun P : Polynomial ℕ => P.coeff c.exponent) he
  dsimp only at hk
  rw [← coefficientCount_return, ← coefficientCount_return] at hk
  exact h.2.2 (h.1.symm.trans (hk.trans h.2.1))

theorem checkNormalized_sound {t i e : ℕ} (G : GraphCode t i e)
    (left right : Vector ℕ e) (mask : Fin t → Bool) (c : CoefficientCertificate)
    (hc : checkNormalized G left right mask c = true) :
    Ratio.normalized G.graph (terminals t i) (region mask) left.get ≠
      Ratio.normalized G.graph (terminals t i) (region mask) right.get := by
  have h : crossCount G left right mask c.exponent = c.leftCoefficient ∧
      crossCount G right left mask c.exponent = c.rightCoefficient ∧
      c.leftCoefficient ≠ c.rightCoefficient := of_decide_eq_true hc
  apply Ratio.normalized_ne_of_cross_coefficient _ _ _ _ _ c.exponent
  rw [← crossCount_return, ← crossCount_return]
  exact fun he => h.2.2 (h.1.symm.trans (he.trans h.2.1))

/-- Equal endpoints cannot pass the normalized split checker. -/
theorem checkNormalized_same_reject {t i e : ℕ} (G : GraphCode t i e)
    (weights : Vector ℕ e) (mask : Fin t → Bool) (c : CoefficientCertificate) :
    checkNormalized G weights weights mask c = false := by
  simp only [checkNormalized, decide_eq_false_iff_not]
  rintro ⟨hl, hr, hn⟩
  exact hn (hl.symm.trans hr)

/-- The empty region has identical cross products even at distinct endpoints. -/
theorem checkNormalized_empty_reject {t i e : ℕ} (G : GraphCode t i e)
    (left right : Vector ℕ e) (c : CoefficientCertificate) :
    checkNormalized G left right (fun _ => false) c = false := by
  have he : crossCount G left right (fun _ : Fin t => false) c.exponent =
      crossCount G right left (fun _ : Fin t => false) c.exponent := by
    rw [crossCount_return, crossCount_return, region_false, mul_comm]
  simp only [checkNormalized, decide_eq_false_iff_not]
  rintro ⟨hl, hr, hn⟩
  exact hn (hl.symm.trans (he.trans hr))

end SixBirdsQGGR.CutPartition.Codes
