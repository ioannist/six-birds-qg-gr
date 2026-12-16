import SixBirdsQGGR.Entropy.RationalLogBounds
import Mathlib.Data.Int.Log

/-! Exact dyadic index arithmetic for the two original rational-log loops.
The index is a termination measure, not a replacement normalization algorithm. -/
namespace SixBirdsQGGR.LogCertificate

def dyadicIndex (x : ℚ) : ℤ := Int.log 2 x

theorem dyadic_bounds (x : ℚ) (hx : 0<x) :
    (2:ℚ)^dyadicIndex x≤x ∧ x<(2:ℚ)^(dyadicIndex x+1) :=
  ⟨Int.zpow_log_le_self (by norm_num) hx,Int.lt_zpow_succ_log_self (by norm_num) x⟩

theorem dyadicIndex_of_bounds (x : ℚ) (hx : 0<x) (k : ℤ)
    (hl : (2:ℚ)^k≤x) (hu : x<(2:ℚ)^(k+1)) : dyadicIndex x=k := by
  have h₁ := (Int.zpow_le_iff_le_log (by norm_num : 1<(2:ℕ)) hx).mp hl
  have h₂ := (Int.lt_zpow_iff_log_lt (by norm_num : 1<(2:ℕ)) hx).mp hu
  unfold dyadicIndex
  omega

theorem dyadicIndex_mul_two (x : ℚ) (hx : 0<x) : dyadicIndex (2*x)=dyadicIndex x+1 := by
  apply dyadicIndex_of_bounds _ (by positivity)
  · rw [zpow_add₀ (by norm_num : (2:ℚ)≠0),zpow_one]
    linarith [(dyadic_bounds x hx).1]
  · rw [zpow_add₀ (by norm_num : (2:ℚ)≠0),zpow_one]
    linarith [(dyadic_bounds x hx).2]

theorem dyadicIndex_div_two (x : ℚ) (hx : 0<x) : dyadicIndex (x/2)=dyadicIndex x-1 := by
  have h := dyadicIndex_mul_two (x/2) (by positivity)
  have he : (2:ℚ)*(x/2)=x := by ring
  rw [he] at h
  omega

theorem dyadicIndex_neg_iff (x : ℚ) (hx : 0<x) : dyadicIndex x<0 ↔ x<1 := by
  simpa only [dyadicIndex,zpow_zero] using
    (Int.lt_zpow_iff_log_lt (b := 2) (x := 0) (by norm_num) hx).symm

theorem dyadicIndex_pos_iff (x : ℚ) (hx : 0<x) : 0<dyadicIndex x ↔ 2≤x := by
  have h := (Int.zpow_le_iff_le_log (b := 2) (x := 1) (by norm_num) hx)
  norm_num only [Nat.cast_ofNat,zpow_one] at h
  unfold dyadicIndex
  constructor
  · intro hp
    exact h.mpr (by omega)
  · intro hx'
    have hh := h.mp hx'
    omega

theorem dyadicIndex_zero_iff (x : ℚ) (hx : 0<x) : dyadicIndex x=0 ↔ 1≤x ∧ x<2 := by
  have hn := dyadicIndex_neg_iff x hx
  have hp := dyadicIndex_pos_iff x hx
  constructor
  · intro h
    constructor <;> by_contra hc
    · have : x<1 := lt_of_not_ge hc
      have := hn.mpr this
      omega
    · have : 2≤x := le_of_not_gt hc
      have := hp.mpr this
      omega
  · intro h
    have h₁ : ¬dyadicIndex x<0 := fun hn' => not_lt_of_ge h.1 (hn.mp hn')
    have h₂ : ¬0<dyadicIndex x := fun hp' => not_le_of_gt h.2 (hp.mp hp')
    omega

theorem low_step_measure (x : ℚ) (hx : 0<x) (hl : x<1) :
    (dyadicIndex (2*x)).natAbs<(dyadicIndex x).natAbs := by
  rw [dyadicIndex_mul_two x hx]
  have h := (dyadicIndex_neg_iff x hx).mpr hl
  omega

theorem high_step_measure (x : ℚ) (hx : 0<x) (hh : 2≤x) :
    (dyadicIndex (x/2)).natAbs<(dyadicIndex x).natAbs := by
  rw [dyadicIndex_div_two x hx]
  have h := (dyadicIndex_pos_iff x hx).mpr hh
  omega

theorem canonical_reduced_range (x : ℚ) (hx : 0<x) :
    1≤x/(2:ℚ)^dyadicIndex x ∧ x/(2:ℚ)^dyadicIndex x<2 := by
  have hp : 0<(2:ℚ)^dyadicIndex x := zpow_pos (by norm_num) _
  constructor
  · exact (le_div_iff₀ hp).mpr (by simpa using (dyadic_bounds x hx).1)
  · apply (div_lt_iff₀ hp).mpr
    have h := (dyadic_bounds x hx).2
    rw [zpow_add₀ (by norm_num : (2:ℚ)≠0),zpow_one] at h
    linarith

end SixBirdsQGGR.LogCertificate
