import SixBirdsQGGR.Entropy.VonNeumann
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen

/-! Real logarithm bounds for actual normalized three-outcome distributions.
These are analytic inequalities, independent of any serialized certificate. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR

theorem negMulLog_rational_lower (p : ℝ) (hp : 0<p) (hp1 : p≤1) :
    2*p*(1-p)/(1+p)≤Real.negMulLog p := by
  let x := (1-p)/(1+p)
  have hd : 0<1+p := by linarith
  have hx0 : 0≤x := div_nonneg (by linarith) hd.le
  have hx1 : x<1 := (div_lt_one hd).mpr (by linarith)
  have he : (1+x)/(1-x)=p⁻¹ := by
    dsimp [x]
    field_simp [ne_of_gt hp]
    <;> ring
  have hl := Real.sum_range_le_log_div hx0 hx1 1
  rw [he,Real.log_inv] at hl
  have hl' : 2*x≤-Real.log p := by
    norm_num [Finset.sum_range_succ] at hl
    linarith
  have hm := mul_le_mul_of_nonneg_left hl' hp.le
  calc
    _ = p*(2*x) := by dsimp [x]; ring
    _ ≤ p*(-Real.log p) := hm
    _ = _ := by simp [Real.negMulLog]

theorem log_three_le_rational : Real.log 3≤67/60 := by
  have hl := Real.log_div_le_sum_range_add (x := (1/2 : ℝ)) (by norm_num) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at hl
  linarith

theorem qutrit_entropy_lt_log_three (p : Fin 3 → ℝ)
    (hp : ∀ i,0≤p i) (hn : ∑ i,p i=1) (hne : p 0≠p 1) :
    ∑ i,Real.negMulLog (p i)<Real.log 3 := by
  have hj := Real.strictConcaveOn_negMulLog.lt_map_sum
    (t := (Finset.univ : Finset (Fin 3))) (w := fun _ => (1/3 : ℝ)) (p := p)
    (by intro i _; norm_num) (by norm_num [Fin.sum_univ_succ])
    (by intro i _; exact hp i)
    ⟨0,Finset.mem_univ _,1,Finset.mem_univ _,hne⟩
  have hm : ∑ i : Fin 3,(1/3 : ℝ) • p i=1/3 := by
    simp only [smul_eq_mul,← Finset.mul_sum,hn,mul_one]
  rw [hm] at hj
  simp only [smul_eq_mul,← Finset.mul_sum] at hj
  have he : Real.negMulLog (1/3 : ℝ)=(1/3 : ℝ)*Real.log 3 := by
    simp [Real.negMulLog,Real.log_div]
  rw [he] at hj
  linarith

end SixBirdsQGGR
