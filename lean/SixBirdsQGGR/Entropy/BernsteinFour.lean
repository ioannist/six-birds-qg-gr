import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Degree-four Bernstein witnesses for the experiment's rational curves.
The coefficient vectors are data; identities to the original curves are proved
separately. All five coefficients are retained, including constant curves. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.IntervalCertificate

def weights (u : ℝ) : Fin 5 → ℝ :=
  ![(1-u)^4,4*u*(1-u)^3,6*u^2*(1-u)^2,4*u^3*(1-u),u^4]

def evaluate (b : Fin 5 → ℚ) (u : ℝ) : ℝ := ∑ j,(b j : ℝ)*weights u j

theorem weights_nonneg (u : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) (j : Fin 5) :
    0 ≤ weights u j := by
  have h1 : 0 ≤ 1-u := by linarith
  have hu0 := hu.1
  fin_cases j <;> dsimp [weights] <;> positivity

theorem weights_sum (u : ℝ) : ∑ j,weights u j=1 := by
  simp [weights,Fin.sum_univ_succ]
  ring

theorem evaluate_bounds (b : Fin 5 → ℚ) (lo hi : ℚ)
    (hb : ∀ j,lo ≤ b j ∧ b j ≤ hi) (u : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) :
    (lo : ℝ) ≤ evaluate b u ∧ evaluate b u ≤ (hi : ℝ) := by
  have hl : ∑ j,(lo : ℝ)*weights u j ≤ evaluate b u := by
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hb j).1) (weights_nonneg u hu j)
  have hh : evaluate b u ≤ ∑ j,(hi : ℝ)*weights u j := by
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hb j).2) (weights_nonneg u hu j)
  simpa [← Finset.mul_sum,weights_sum] using And.intro hl hh

theorem quotient_bounds (n d : Fin 5 → ℚ) (nl nh dl dh : ℚ)
    (hn : ∀ j,nl ≤ n j ∧ n j ≤ nh) (hd : ∀ j,dl ≤ d j ∧ d j ≤ dh)
    (hnl : 0 < nl) (hdl : 0 < dl) (u : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) :
    ((nl/dh : ℚ) : ℝ) ≤ evaluate n u/evaluate d u ∧
      evaluate n u/evaluate d u ≤ ((nh/dl : ℚ) : ℝ) := by
  have hnb := evaluate_bounds n nl nh hn u hu
  have hdb := evaluate_bounds d dl dh hd u hu
  have hnp : (0:ℝ) < nl := by exact_mod_cast hnl
  have hdp : (0:ℝ) < dl := by exact_mod_cast hdl
  have hden : 0 < evaluate d u := hdp.trans_le hdb.1
  push_cast
  exact ⟨(div_le_div_of_nonneg_right hnb.1 hden.le).trans'
      (div_le_div_of_nonneg_left hnp.le hden hdb.2),
    (div_le_div_of_nonneg_right hnb.2 hden.le).trans
      (div_le_div_of_nonneg_left ((hnp.le.trans hnb.1).trans hnb.2) hdp hdb.1)⟩

end SixBirdsQGGR.IntervalCertificate
