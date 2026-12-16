import SixBirdsQGGR.Tensors.Q5IntervalCapacities

/-! Explicit decimal-grid values of the proved exact capacity enclosures.
Kernel arithmetic checks their floor/ceiling return. These rounded boxes are
displays of the exact boxes; the quantitative cut-gap computation must retain
the unrounded boxes to recover its original twelve-decimal fields. -/
noncomputable section
open SixBirdsQGGR.LogCertificate SixBirdsQGGR.Q5.Curve
namespace SixBirdsQGGR.Certificates
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def q5CapacityDecimalLo : Fin 3 → ℚ :=
  ![1007694111219/1000000000000,154980668977/200000000000,1086897858229/1000000000000]
def q5CapacityDecimalHi : Fin 3 → ℚ :=
  ![100944053771/100000000000,776216336179/1000000000000,544144916053/500000000000]

theorem q5FlatDecimal_return :
    outwardLower q5LogFlatWitness.lower (10^12)=274653072167/250000000000 ∧
    outwardUpper q5LogFlatWitness.upper (10^12)=1098612288669/1000000000000 := by
  decide +kernel

theorem q5CapacityDecimal_return (e : Fin 3) :
    outwardLower (intervalEntropyLower e) (10^12)=q5CapacityDecimalLo e ∧
    outwardUpper (intervalEntropyUpper e) (10^12)=q5CapacityDecimalHi e := by
  have hc : ∀ e : Fin 3,
    outwardLower (intervalEntropyLower e) (10^12)=q5CapacityDecimalLo e ∧
    outwardUpper (intervalEntropyUpper e) (10^12)=q5CapacityDecimalHi e := by decide +kernel
  exact hc e

theorem q5Original_capacity_decimal_box (e : Fin 3) (t : ℝ)
    (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) :
    (q5CapacityDecimalLo e : ℝ) ≤ vonNeumannEntropy (Q5.Curve.state t e).matrix ∧
      vonNeumannEntropy (Q5.Curve.state t e).matrix ≤ (q5CapacityDecimalHi e : ℝ) := by
  have hb := outward_bounds _ _ _ (entropy_capacity_bernstein_box e t ht) (10^12) (by norm_num)
  rw [(q5CapacityDecimal_return e).1,(q5CapacityDecimal_return e).2] at hb
  exact hb

theorem q5Original_flat_decimal_box :
    (274653072167/250000000000 : ℝ) ≤ Real.log 3 ∧
      Real.log 3 ≤ (1098612288669/1000000000000 : ℝ) := by
  have hb := outward_bounds _ _ _ flat_capacity_log_box (10^12) (by norm_num)
  rw [q5FlatDecimal_return.1,q5FlatDecimal_return.2] at hb
  norm_num at hb ⊢
  exact hb

end SixBirdsQGGR.Certificates
