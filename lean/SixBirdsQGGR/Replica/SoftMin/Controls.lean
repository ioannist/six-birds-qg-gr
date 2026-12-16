import SixBirdsQGGR.Replica.SoftMin.Regimes
import SixBirdsQGGR.Replica.SoftMin.GraphCuts
import SixBirdsQGGR.Replica.SoftMin.IncidenceCuts

/-! Exact mechanism controls on actual real exp/log formulas. These reject
omitting cardinality, ignoring nonminimal candidates, epsilon-zero substitution,
negative temperature, and extending positive-weight theorems to cancellations. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Replica.SoftMinControls
open Real FiniteSoftMin

def threeCosts : Fin 3 → ℝ := ![0,log 2,log 2]

theorem three_cost_minimum : minimum threeCosts=0 := by
  have h : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
  exact minimum_eq_of_le threeCosts 0 (by intro j;fin_cases j <;> simp [threeCosts] <;> linarith)

theorem three_cost_gap : gap threeCosts 0 (by norm_num)=log 2 := by
  letI : DecidableEq (Fin 3) := Classical.decEq _
  unfold gap
  apply Finset.inf'_eq_of_forall
  intro j hj
  have hne := (Finset.mem_erase.mp hj).1
  fin_cases j <;> simp_all [threeCosts]

theorem three_cost_unique : ∀ j : Fin 3,j ≠ 0 → threeCosts 0 < threeCosts j := by
  intro j hj
  have h : 0 < log (2 : ℝ) := log_pos (by norm_num)
  fin_cases j <;> simp_all [threeCosts]

theorem three_cost_deficit : deficit threeCosts 1=log 2 := by
  rw [deficit_exact _ _ (by norm_num)]
  have he : exp (-log (2 : ℝ))=1/2 := by rw [exp_neg,exp_log (by norm_num)];norm_num
  unfold remainder
  rw [three_cost_minimum]
  norm_num [threeCosts,Fin.sum_univ_succ,he]

theorem missing_tail_multiplicity_fails :
    deficit threeCosts 1 > (1 : ℝ)*exp (-gap threeCosts 0 (by norm_num)/(1 : ℝ)) := by
  rw [three_cost_deficit,three_cost_gap]
  have h := log_lt_sub_one_of_pos (show (0 : ℝ)<1/2 by norm_num) (by norm_num : (1/2 : ℝ) ≠ 1)
  rw [show (1/2 : ℝ)=(2 : ℝ)⁻¹ by norm_num,log_inv] at h
  rw [div_one,one_mul,exp_neg,exp_log (by norm_num)]
  norm_num at *
  linarith

theorem cardinal_two_bound_fails_for_three_ties :
    deficit (fun _ : Fin 3 => (0 : ℝ)) 1 > (1 : ℝ)*log 2 := by
  rw [deficit_exact _ _ (by norm_num),constant_remainder]
  norm_num only [Fintype.card_fin,Nat.cast_ofNat,one_mul]
  exact log_lt_log (by norm_num) (by norm_num)

theorem zero_temperature_not_substitution :
    freeEnergy (fun _ : Fin 2 => (1 : ℝ)) 0=0 ∧ minimum (fun _ : Fin 2 => (1 : ℝ))=1 := by
  simp [freeEnergy,constant_minimum]

theorem negative_temperature_upper_bound_fails :
    minimum (fun _ : Fin 2 => (0 : ℝ)) < freeEnergy (fun _ : Fin 2 => (0 : ℝ)) (-1) := by
  simp only [constant_minimum,freeEnergy,partition,neg_neg,zero_div,neg_zero,exp_zero]
  norm_num
  exact log_pos (by norm_num)

theorem dropping_nonminimal_candidates_changes_soft_value :
    minimum (fun _ : Unit => (0 : ℝ))=minimum (fun i : Fin 2 => if i=0 then 0 else 1) ∧
    freeEnergy (fun i : Fin 2 => if i=0 then 0 else 1) 1 < freeEnergy (fun _ : Unit => (0 : ℝ)) 1 := by
  have hm : minimum (fun i : Fin 2 => if i=0 then (0 : ℝ) else 1)=0 :=
    minimum_eq_of_le _ 0 (by intro j;fin_cases j <;> norm_num)
  have hs := freeEnergy_strict_below_minimum (fun i : Fin 2 => if i=0 then (0 : ℝ) else 1) 1 (by norm_num) (by norm_num)
  rw [hm] at hs
  have hu := (singleton_exact (fun _ : Unit => (0 : ℝ)) 1 (by norm_num)).1
  simpa only [constant_minimum] using And.intro (constant_minimum (J := Unit) 0 |>.trans hm.symm) (by simpa only [hu,constant_minimum] using hs)

def cancelledPartition : ℝ := exp (-1)-exp (-1)
def cancelledFreeEnergy : ℝ := -log cancelledPartition

theorem signed_cancellation_invalidates_positive_sandwich :
    cancelledPartition=0 ∧ cancelledFreeEnergy < 1-log 2 := by
  have h := log_lt_sub_one_of_pos (show (0 : ℝ)<2 by norm_num) (by norm_num : (2 : ℝ) ≠ 1)
  simp only [cancelledPartition,sub_self,cancelledFreeEnergy,log_zero,neg_zero]
  constructor
  · trivial
  · linarith

end SixBirdsQGGR.Replica.SoftMinControls
