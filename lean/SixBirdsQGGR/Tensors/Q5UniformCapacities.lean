import SixBirdsQGGR.Tensors.Q5CapacityBounds

/-! Direct analytic bounds on the original Q5 amplitudes and probabilities
throughout |t|<1. These give actual entropy-capacity inequalities on a larger
interval than the experiment's box, without assuming interval certificates. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR.Q5.Curve

theorem amplitude_close_unit (e i : Fin 3) (t : ℝ) (ht : |t| < 1) :
    initial e i-1/40 < amplitude e t i ∧ amplitude e t i < initial e i+1/40 := by
  obtain ⟨htl,htr⟩ := abs_lt.mp ht
  have hsq : t^2 < 1 := by nlinarith [sq_nonneg (t-1),sq_nonneg (t+1)]
  fin_cases i
  · change initial e 0-1/40 < amplitude e t 0 ∧ amplitude e t 0 < initial e 0+1/40
    have he : amplitude e t 0=
        (initial e 0*(1-(rate e*t)^2)-2*initial e 1*(rate e*t))/(1+(rate e*t)^2) := by
      simp [amplitude,circleCos,circleSin]
      ring
    rw [he]
    constructor
    · apply (lt_div_iff₀ (denominator_pos _)).mpr
      fin_cases e <;> norm_num [initial,rate] <;> nlinarith
    · apply (div_lt_iff₀ (denominator_pos _)).mpr
      fin_cases e <;> norm_num [initial,rate] <;> nlinarith
  · change initial e 1-1/40 < amplitude e t 1 ∧ amplitude e t 1 < initial e 1+1/40
    have he : amplitude e t 1=
        (2*initial e 0*(rate e*t)+initial e 1*(1-(rate e*t)^2))/(1+(rate e*t)^2) := by
      simp [amplitude,circleCos,circleSin]
      ring
    rw [he]
    constructor
    · apply (lt_div_iff₀ (denominator_pos _)).mpr
      fin_cases e <;> norm_num [initial,rate] <;> nlinarith
    · apply (div_lt_iff₀ (denominator_pos _)).mpr
      fin_cases e <;> norm_num [initial,rate] <;> nlinarith
  · change initial e 2-1/40 < initial e 2 ∧ initial e 2 < initial e 2+1/40
    constructor <;> linarith

def probabilityLower (e i : Fin 3) : ℝ := if i=2 then initial e i^2 else (initial e i-1/40)^2
def probabilityUpper (e i : Fin 3) : ℝ := if i=2 then initial e i^2 else (initial e i+1/40)^2

theorem probability_box_unit (e i : Fin 3) (t : ℝ) (ht : |t| < 1) :
    probabilityLower e i ≤ probability e t i ∧ probability e t i ≤ probabilityUpper e i := by
  have ha := amplitude_close_unit e i t ht
  have hp : 0 < initial e i-1/40 := by fin_cases e <;> fin_cases i <;> norm_num [initial]
  by_cases hi : i=2
  · subst i
    simp [probabilityLower,probabilityUpper,probability,amplitude]
  · simp only [probabilityLower,probabilityUpper,hi,if_false,probability]
    constructor <;> nlinarith

theorem probability_box_endpoints (e i : Fin 3) :
    0 < probabilityLower e i ∧ probabilityLower e i ≤ probabilityUpper e i ∧ probabilityUpper e i < 1 := by
  fin_cases e <;> fin_cases i <;> norm_num [probabilityLower,probabilityUpper,initial,Fin.ext_iff]

def uniformEntropyLower (e : Fin 3) : ℝ :=
  ∑ i,2*probabilityLower e i*(1-probabilityUpper e i)/(1+probabilityUpper e i)

theorem uniform_entropy_lower_pos (e : Fin 3) : 0 < uniformEntropyLower e := by
  fin_cases e <;> norm_num [uniformEntropyLower,probabilityLower,probabilityUpper,initial,Fin.sum_univ_succ,Fin.ext_iff]

theorem uniform_entropy_lower_sum : (9/4 : ℝ) < ∑ e,uniformEntropyLower e := by
  norm_num [uniformEntropyLower,probabilityLower,probabilityUpper,initial,Fin.sum_univ_succ,Fin.ext_iff]

theorem uniform_entropy_lower (e : Fin 3) (t : ℝ) (ht : |t| < 1) :
    uniformEntropyLower e ≤ vonNeumannEntropy (state t e).matrix := by
  have he : vonNeumannEntropy (state t e).matrix=∑ i,Real.negMulLog (probability e t i) := by
    rw [state,vonNeumannEntropy_diagonal]
    simp [Real.negMulLog,Finset.sum_neg_distrib]
  rw [he]
  apply Finset.sum_le_sum
  intro i _
  rcases probability_box_unit e i t ht with ⟨hlo,hhi⟩
  rcases probability_box_endpoints e i with ⟨hlp,_,hhu⟩
  have hpp : 0 < probability e t i := hlp.trans_le hlo
  have hprod : 2*probabilityLower e i*(1-probabilityUpper e i) ≤
      2*probability e t i*(1-probability e t i) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ 1-probabilityUpper e i by linarith),
      mul_nonneg hpp.le (sub_nonneg.mpr hhi)]
  calc
    _ ≤ 2*probability e t i*(1-probability e t i)/(1+probabilityUpper e i) :=
      div_le_div_of_nonneg_right hprod (by linarith)
    _ ≤ 2*probability e t i*(1-probability e t i)/(1+probability e t i) :=
      div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hpp.le) (by linarith)) (by linarith) (by linarith)
    _ ≤ _ := negMulLog_rational_lower _ hpp (by linarith)

theorem entropy_capacity_pos_unit (e : Fin 3) (t : ℝ) (ht : |t| < 1) :
    0 < vonNeumannEntropy (state t e).matrix :=
  (uniform_entropy_lower_pos e).trans_le (uniform_entropy_lower e t ht)

theorem entropy_capacity_lt_flat_unit (e : Fin 3) (t : ℝ) (ht : |t| < 1) :
    vonNeumannEntropy (state t e).matrix < Real.log 3 := by
  have h0 := amplitude_close_unit e 0 t ht
  have h1 := amplitude_close_unit e 1 t ht
  have hid : initial e 1+1/40 < initial e 0-1/40 := by fin_cases e <;> norm_num [initial]
  have hpos := amplitude_pos_unit e 1 t ht
  have hne : probability e t 0≠probability e t 1 := by
    unfold probability
    nlinarith
  have he : vonNeumannEntropy (state t e).matrix=∑ i,Real.negMulLog (probability e t i) := by
    rw [state,vonNeumannEntropy_diagonal]
    simp [Real.negMulLog,Finset.sum_neg_distrib]
  rw [he]
  exact qutrit_entropy_lt_log_three _ (fun i => sq_nonneg _) (amplitude_norm e t) hne

theorem entropy_capacity_sum_gt_two_flat_unit (t : ℝ) (ht : |t| < 1) :
    2*Real.log 3 < ∑ e,vonNeumannEntropy (state t e).matrix := by
  have hl : ∑ e,uniformEntropyLower e ≤ ∑ e,vonNeumannEntropy (state t e).matrix :=
    Finset.sum_le_sum (fun e _ => uniform_entropy_lower e t ht)
  linarith [uniform_entropy_lower_sum,log_three_le_rational]

end SixBirdsQGGR.Q5.Curve
