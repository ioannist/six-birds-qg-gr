import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The sharp positive odd-power tail used by the exact logarithm checker.
The factor `2*n+1` is retained. The proof compares derivatives of the actual
half-log residual and its polynomial/geometric-tail majorant. -/
noncomputable section
open scoped BigOperators
open Set
namespace SixBirdsQGGR.LogCertificate

def seriesPartial (z : ℝ) (n : ℕ) : ℝ :=
  2*∑ j∈Finset.range n,z^(2*j+1)/((2*j+1 : ℕ) : ℝ)

def seriesTail (z : ℝ) (n : ℕ) : ℝ :=
  2*z^(2*n+1)/(((2*n+1 : ℕ) : ℝ)*(1-z^2))

theorem half_log_sharp_upper (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) (n : ℕ) :
    (1/2 : ℝ)*Real.log ((1+z)/(1-z))-
      ∑ j∈Finset.range n,z^(2*j+1)/((2*j+1 : ℕ) : ℝ) ≤
        z^(2*n+1)/(((2*n+1 : ℕ) : ℝ)*(1-z^2)) := by
  let R (y : ℝ) := y^(2*n+1)/(((2*n+1 : ℕ) : ℝ)*(1-z^2))
  let F (y : ℝ) := (1/2 : ℝ)*Real.log ((1+y)/(1-y))-
    ∑ j∈Finset.range n,y^(2*j+1)/((2*j+1 : ℕ) : ℝ)
  let G (y : ℝ) := R y-F y
  have hzsq : z^2 < 1 := by nlinarith
  have hden : 0 < 1-z^2 := by linarith
  have hn : (0 : ℝ) < ((2*n+1 : ℕ) : ℝ) := by positivity
  have hR (y : ℝ) : HasDerivAt R ((y^2)^n/(1-z^2)) y := by
    convert (hasDerivAt_pow (2*n+1) y).div_const (((2*n+1 : ℕ) : ℝ)*(1-z^2)) using 1
    simp only [Nat.add_sub_cancel,← pow_mul]
    field_simp
  have hG (y : ℝ) (hy : y∈Icc 0 z) :
      HasDerivAt G ((y^2)^n/(1-z^2)-(y^2)^n/(1-y^2)) y := by
    have hF := Real.hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range n
      (show -1 < y by linarith [hy.1]) (show y < 1 from hy.2.trans_lt hz1)
    exact (hR y).sub (by simpa [F] using hF)
  have hm : MonotoneOn G (Icc 0 z) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z)
      (fun y hy => (hG y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hG y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    have hy' : y∈Icc 0 z := interior_subset hy
    have hysq : y^2 ≤ z^2 := pow_le_pow_left₀ hy'.1 hy'.2 2
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (pow_nonneg (sq_nonneg y) n) hden
      (sub_le_sub_left hysq 1))
  have hzero : G 0=0 := by simp [G,R,F,pow_succ]
  have hh := hm (show (0 : ℝ)∈Icc 0 z from ⟨le_rfl,hz0⟩)
    (show z∈Icc 0 z from ⟨hz0,le_rfl⟩) hz0
  rw [hzero] at hh
  exact sub_nonneg.mp hh

theorem series_log_bounds (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) (n : ℕ) :
    seriesPartial z n ≤ Real.log ((1+z)/(1-z)) ∧
      Real.log ((1+z)/(1-z)) ≤ seriesPartial z n+seriesTail z n := by
  have hl := Real.sum_range_le_log_div hz0 hz1 n
  have hu := half_log_sharp_upper z hz0 hz1 n
  constructor
  · unfold seriesPartial
    push_cast
    linarith
  · unfold seriesPartial seriesTail
    push_cast at hu ⊢
    rw [mul_div_assoc]
    linarith

def rawLower (y : ℝ) (n : ℕ) : ℝ := seriesPartial ((y-1)/(y+1)) n
def rawUpper (y : ℝ) (n : ℕ) : ℝ := rawLower y n+seriesTail ((y-1)/(y+1)) n

theorem raw_log_bounds (y : ℝ) (hy : 1 ≤ y) (n : ℕ) :
    rawLower y n ≤ Real.log y ∧ Real.log y ≤ rawUpper y n := by
  let z := (y-1)/(y+1)
  have hd : 0 < y+1 := by linarith
  have hz0 : 0 ≤ z := div_nonneg (sub_nonneg.mpr hy) hd.le
  have hz1 : z < 1 := (div_lt_one hd).mpr (by linarith)
  have he : (1+z)/(1-z)=y := by
    dsimp [z]
    field_simp
    ring
  have hb := series_log_bounds z hz0 hz1 n
  rw [he] at hb
  exact hb

end SixBirdsQGGR.LogCertificate
