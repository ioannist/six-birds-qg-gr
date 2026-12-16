import SixBirdsQGGR.Tensors.Q5RegularCurve
import SixBirdsQGGR.Entropy.ProbabilityBounds

/-! Strict actual Q5 entropy-capacity inequalities, derived from the original
initial rational probabilities. Continuity supplies an actual open chamber
around zero; this does not assign it the Python interval's numerical radius. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
open Filter Topology
namespace SixBirdsQGGR.Q5.Curve

def initialEntropyLower (e : Fin 3) : ℝ :=
  ∑ i,2*initial e i^2*(1-initial e i^2)/(1+initial e i^2)

theorem initial_probability_unit (e i : Fin 3) : 0 < initial e i^2 ∧ initial e i^2≤1 := by
  fin_cases e <;> fin_cases i <;> norm_num [initial]

theorem initial_probability_nonconstant (e : Fin 3) : initial e 0^2≠initial e 1^2 := by
  fin_cases e <;> norm_num [initial]

theorem initial_entropy_scalar (e : Fin 3) :
    vonNeumannEntropy (state 0 e).matrix=∑ i,Real.negMulLog (initial e i^2) := by
  rw [state,vonNeumannEntropy_diagonal]
  simp [probability,amplitude_zero,Real.negMulLog,Finset.sum_neg_distrib]

theorem initial_entropy_lower (e : Fin 3) :
    initialEntropyLower e≤vonNeumannEntropy (state 0 e).matrix := by
  rw [initial_entropy_scalar]
  exact Finset.sum_le_sum (fun i _ => negMulLog_rational_lower _
    (initial_probability_unit e i).1 (initial_probability_unit e i).2)

theorem initial_entropy_lower_pos (e : Fin 3) : 0 < initialEntropyLower e := by
  fin_cases e <;> norm_num [initialEntropyLower,initial,Fin.sum_univ_succ]

theorem initial_entropy_lower_sum : (12/5 : ℝ)<∑ e,initialEntropyLower e := by
  norm_num [initialEntropyLower,initial,Fin.sum_univ_succ]

theorem initial_entropy_pos (e : Fin 3) : 0<vonNeumannEntropy (state 0 e).matrix :=
  (initial_entropy_lower_pos e).trans_le (initial_entropy_lower e)

theorem initial_entropy_lt_flat (e : Fin 3) : vonNeumannEntropy (state 0 e).matrix<Real.log 3 := by
  rw [initial_entropy_scalar]
  exact qutrit_entropy_lt_log_three (fun i => initial e i^2)
    (fun i => sq_nonneg _) (initial_norm e) (initial_probability_nonconstant e)

theorem initial_entropy_sum_gt_two_flat :
    2*Real.log 3<∑ e,vonNeumannEntropy (state 0 e).matrix := by
  have hl : ∑ e,initialEntropyLower e≤∑ e,vonNeumannEntropy (state 0 e).matrix :=
    Finset.sum_le_sum (fun e _ => initial_entropy_lower e)
  linarith [initial_entropy_lower_sum,log_three_le_rational]

theorem entropy_capacity_chamber_eventually : ∀ᶠ t : ℝ in 𝓝 0,
    (∀ e,0<vonNeumannEntropy (state t e).matrix ∧
      vonNeumannEntropy (state t e).matrix<Real.log 3) ∧
      2*Real.log 3<∑ e,vonNeumannEntropy (state t e).matrix := by
  have hc (e : Fin 3) : ContinuousAt (fun t => vonNeumannEntropy (state t e).matrix) 0 :=
    (entropy_hasDerivAt_zero e).continuousAt
  have he (e : Fin 3) : ∀ᶠ t : ℝ in 𝓝 0,0<vonNeumannEntropy (state t e).matrix ∧
      vonNeumannEntropy (state t e).matrix<Real.log 3 :=
    ((continuousAt_const.eventually_lt (hc e) (initial_entropy_pos e))).and
      ((hc e).eventually_lt continuousAt_const (initial_entropy_lt_flat e))
  have ha : ∀ᶠ t : ℝ in 𝓝 0,∀ e : Fin 3,0<vonNeumannEntropy (state t e).matrix ∧
      vonNeumannEntropy (state t e).matrix<Real.log 3 :=
    Filter.eventually_all.mpr he
  have hs : ContinuousAt (fun t => ∑ e,vonNeumannEntropy (state t e).matrix) 0 :=
    (HasDerivAt.fun_sum (fun (e : Fin 3) _ => entropy_hasDerivAt_zero e)).continuousAt
  exact ha.and (continuousAt_const.eventually_lt hs initial_entropy_sum_gt_two_flat)

end SixBirdsQGGR.Q5.Curve
