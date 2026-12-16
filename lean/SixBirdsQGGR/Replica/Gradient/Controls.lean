import SixBirdsQGGR.Replica.Gradient

/-! Actual original four-edge constant2 rejection, singleton/tie/duplicate and
capacity-boundary controls. Every vector is linked to the derivative of the
original free energy; no sampled rational stand-in for exp/log is used. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Replica.SoftMinGradient.Controls
open Real FiniteSoftMin

def counterRows : Fin 2 → Fin 4 → ℝ := ![![1,1,0,0],![0,0,1,1]]
def counterCapacity : Fin 4 → ℝ := ![0,0,0,1]

theorem counter_binary : ∀ j e,counterRows j e=0 ∨ counterRows j e=1 := by
  intro j e
  fin_cases j <;> fin_cases e <;> norm_num [counterRows]

theorem counter_capacity_boundary : (∀ e,0 ≤ counterCapacity e) ∧ counterCapacity 0=0 := by
  constructor
  · intro e;fin_cases e <;> norm_num [counterCapacity]
  · rfl

theorem counter_costs : IncidenceSoftMin.costs counterRows counterCapacity = ![(0 : ℝ),1] := by
  ext j
  fin_cases j <;> norm_num [IncidenceSoftMin.costs,counterRows,counterCapacity,Fin.sum_univ_succ]

theorem counter_unique : counterCapacity ∈ FiniteCuts.chamber counterRows 0 := by
  intro j hj
  change IncidenceSoftMin.costs counterRows counterCapacity 0 < IncidenceSoftMin.costs counterRows counterCapacity j
  rw [counter_costs]
  fin_cases j <;> simp_all

theorem counter_gap : gap (IncidenceSoftMin.costs counterRows counterCapacity) 0 (by norm_num)=1 := by
  letI : DecidableEq (Fin 2) := Classical.decEq _
  unfold gap
  apply Finset.inf'_eq_of_forall
  intro j hj
  have hne := (Finset.mem_erase.mp hj).1
  rw [counter_costs]
  fin_cases j <;> simp_all

theorem counter_radius : radius counterRows 0=4 := by
  apply le_antisymm
  · simpa using radius_le_edge_count counterRows counter_binary 0
  · have h := distance_le_radius counterRows 0 1
    norm_num [l1,counterRows,Fin.sum_univ_succ] at h
    exact h

theorem counter_competitor_weight : weight (IncidenceSoftMin.costs counterRows counterCapacity) 1 1=1/(exp 1+1) := by
  rw [counter_costs]
  norm_num [weight,partition,Fin.sum_univ_two]
  rw [exp_neg]
  have hp := exp_pos (1 : ℝ)
  field_simp [exp_ne_zero,ne_of_gt (show 0 < exp (1 : ℝ)+1 by positivity)]

theorem counter_l1_exact : l1 (gibbsVector counterRows counterCapacity 1-counterRows 0)=4/(exp 1+1) := by
  let w := weight (![(0 : ℝ),1]) 1 1
  have hw : 0 ≤ w := weight_nonnegative _ _ _
  have hs := weight_sum (![(0 : ℝ),1]) 1
  simp only [Fin.sum_univ_two] at hs
  have hd (e : Fin 4) : gibbsVector counterRows counterCapacity 1 e-counterRows 0 e =
      if e<2 then -w else w := by
    unfold gibbsVector
    rw [counter_costs]
    fin_cases e <;> norm_num [counterRows,Fin.sum_univ_two,Fin.lt_def] <;> dsimp [w] <;> linarith
  have hwExact : w=1/(exp 1+1) := by
    simpa only [counter_costs] using counter_competitor_weight
  simp only [l1,Pi.sub_apply,hd]
  norm_num [Fin.sum_univ_succ,Fin.lt_def,abs_of_nonneg hw,abs_neg]
  rw [hwExact]
  ring

theorem universal_two_fails :
    2*exp (-(gap (IncidenceSoftMin.costs counterRows counterCapacity) 0 (by norm_num))/(1 : ℝ)) <
      l1 (gibbsVector counterRows counterCapacity 1-counterRows 0) := by
  rw [counter_l1_exact,counter_gap]
  norm_num only [div_one]
  rw [exp_neg]
  have hp := exp_pos (1 : ℝ)
  have he : 1 < exp (1 : ℝ) := one_lt_exp_iff.mpr (by norm_num)
  change 2/exp (1 : ℝ) < 4/(exp (1 : ℝ)+1)
  apply (div_lt_div_iff₀ hp (by positivity)).mpr
  nlinarith

/-- The exact counterexample uses the actual derivative, not a synthetic field. -/
theorem counter_actual_derivative :
    HasFDerivAt (fun c => IncidenceSoftMin.freeEnergy counterRows c 1)
      (FiniteCuts.cost (gibbsVector counterRows counterCapacity 1)) counterCapacity :=
  freeEnergy_hasFDerivAt _ _ _ (by norm_num)

def tieRows : Fin 2 → Fin 2 → ℝ := ![![1,0],![0,1]]

theorem tie_vector (ε : ℝ) : gibbsVector tieRows (fun _ => 0) ε=fun _ => 1/2 := by
  ext e
  fin_cases e <;> norm_num [gibbsVector,weight,partition,IncidenceSoftMin.costs,tieRows,Fin.sum_univ_two]

theorem tie_actual_derivative (ε : ℝ) (hε : 0 < ε) :
    HasFDerivAt (fun c => IncidenceSoftMin.freeEnergy tieRows c ε)
      (FiniteCuts.cost (fun _ => 1/2)) (fun _ => 0) := by
  simpa only [tie_vector] using freeEnergy_hasFDerivAt tieRows (fun _ => 0) ε hε

theorem tied_distinct_vector_is_not_selected (ε : ℝ) :
    gibbsVector tieRows (fun _ => 0) ε ≠ tieRows 0 := by
  intro h
  have he := congrFun h 0
  rw [tie_vector] at he
  norm_num [tieRows] at he

theorem duplicate_labels_retained (ε : ℝ) :
    IncidenceSoftMin.partition (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ℝ)) (fun _ => 0) ε=2 ∧
    gibbsVector (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ℝ)) (fun _ => 0) ε=fun _ => 1 := by
  refine ⟨?_,identical_incidence_gradient _ _ ε 0 (fun _ => rfl)⟩
  norm_num [IncidenceSoftMin.partition,IncidenceSoftMin.costs,Fin.sum_univ_two]

/-- Empty labelled family is excluded: its partition is not positive. This is
not a claimed physical interpretation of Mathlib's totalized log at zero. -/
theorem empty_family_partition (Y : Fin 0 → Fin 1 → ℝ) (c : Fin 1 → ℝ) (ε : ℝ) :
    IncidenceSoftMin.partition Y c ε=0 := by simp [IncidenceSoftMin.partition]

end SixBirdsQGGR.Replica.SoftMinGradient.Controls
