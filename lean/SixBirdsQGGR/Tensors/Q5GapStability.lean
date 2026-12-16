import SixBirdsQGGR.Tensors.Q5GapTable
import SixBirdsQGGR.Tensors.Q5GapLipschitz

/-! A uniform quantitative stability radius in the four-capacity family
(three nonflat bonds and the common flat capacity). Equal grouped-cost cuts
remain distinct assignments. This is not an ambient 14-independent-edge
unique-cut claim at the 68 ties. -/
noncomputable section
open scoped BigOperators
open SixBirdsQGGR.Certificates
namespace SixBirdsQGGR.Q5.Gap

def stabilityRadius (m : Fin 256) : ℚ := q5GapLowerData m/88

theorem stabilityRadius_pos (m : Fin 256) : 0 < stabilityRadius m := by
  exact div_pos (serialized_gap_lower_positive m) (by norm_num)

theorem serialized_gap_lower_le_two (m : Fin 256) : q5GapLowerData m ≤ 2 := by
  rw [(q5GapData_class_return m).1]
  have hc : ∀ c : Fin 3,classDecimalLower c ≤ 2 := by decide +kernel
  exact hc _

theorem stabilityRadius_le (m : Fin 256) : stabilityRadius m ≤ 1/44 := by
  have hh := serialized_gap_lower_le_two m
  unfold stabilityRadius
  linarith

theorem original_capacity_lower (t : ℝ) (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) (j : Fin 4) :
    (3/4 : ℝ) < capacityVector t j := by
  have he (e : Fin 3) : (3/4 : ℝ) < vonNeumannEntropy (Curve.state t e).matrix := by
    have hl : (3/4 : ℝ) < (q5CapacityDecimalLo e : ℝ) := by
      fin_cases e <;> norm_num [q5CapacityDecimalLo]
    exact hl.trans_le (q5Original_capacity_decimal_box e t ht).1
  fin_cases j
  · exact he 0
  · exact he 1
  · exact he 2
  · exact (by norm_num : (3/4 : ℝ)<274653072167/250000000000).trans_le q5Original_flat_decimal_box.1

theorem perturbed_capacity_positive (m : Fin 256) (t : ℝ)
    (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) (v : Fin 4 → ℝ)
    (hv : ∀ j,|v j-capacityVector t j| ≤ (stabilityRadius m : ℝ)) (j : Fin 4) : 0 < v j := by
  have hl := original_capacity_lower t ht j
  have hr : (stabilityRadius m : ℝ) ≤ ((1/44 : ℚ) : ℝ) := Rat.cast_le.mpr (stabilityRadius_le m)
  norm_num at hr
  have hh := (abs_le.mp (hv j)).1
  linarith

theorem perturbed_gap_lower (m : Fin 256) (b : Fin 5 → Bool)
    (hb : difference (serialMask m) b≠0) (t : ℝ)
    (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) (v : Fin 4 → ℝ)
    (hv : ∀ j,|v j-capacityVector t j| ≤ (stabilityRadius m : ℝ)) :
    (q5GapLowerData m : ℝ)/2 ≤ groupedCost (serialMask m) b v-
      groupedCost (serialMask m) (tableCutBits (serialMask m)) v := by
  have hl := original_all_different_cost_gaps m b hb t ht
  rw [originalGap_coordinates] at hl
  have hh := gap_lipschitz (serialMask m) b v (capacityVector t) _ hv
  have hr : (stabilityRadius m : ℝ)=(q5GapLowerData m : ℝ)/88 := by simp [stabilityRadius]
  rw [hr] at hh
  rw [groupedCost_difference]
  have hh' := (abs_le.mp hh).1
  linarith

theorem stable_grouped_minimum (m : Fin 256) (t : ℝ)
    (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) (v : Fin 4 → ℝ)
    (hv : ∀ j,|v j-capacityVector t j| ≤ (stabilityRadius m : ℝ)) (b : Fin 5 → Bool) :
    groupedCost (serialMask m) (tableCutBits (serialMask m)) v ≤ groupedCost (serialMask m) b v := by
  by_cases hd : difference (serialMask m) b=0
  · have hh : groupedCost (serialMask m) b v-
        groupedCost (serialMask m) (tableCutBits (serialMask m)) v=0 := by
      rw [groupedCost_difference,hd]; simp
    exact (sub_eq_zero.mp hh).symm.le
  · have hh := perturbed_gap_lower m b hd t ht v hv
    have hp : (0 : ℝ) < q5GapLowerData m := by exact_mod_cast serialized_gap_lower_positive m
    linarith

theorem stable_grouped_tie_iff (m : Fin 256) (t : ℝ)
    (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) (v : Fin 4 → ℝ)
    (hv : ∀ j,|v j-capacityVector t j| ≤ (stabilityRadius m : ℝ)) (b : Fin 5 → Bool) :
    groupedCost (serialMask m) b v=groupedCost (serialMask m) (tableCutBits (serialMask m)) v ↔
      difference (serialMask m) b=0 := by
  constructor
  · intro he
    by_contra hd
    have hh := perturbed_gap_lower m b hd t ht v hv
    have hp : (0 : ℝ) < q5GapLowerData m := by exact_mod_cast serialized_gap_lower_positive m
    rw [he,sub_self] at hh
    linarith
  · intro hd
    apply sub_eq_zero.mp
    rw [groupedCost_difference,hd]
    simp

theorem actual_perturbed_cost_return (S : Finset (Fin 8)) (b : Fin 5 → Bool) (v : Fin 4 → ℝ) :
    Graph.actualCost S b (fun e => v e.castSucc) (v 3)=groupedCost S b v := by
  rw [actualCost_grouped]
  apply Finset.sum_congr rfl
  intro j _
  fin_cases j <;> rfl

theorem actual_perturbed_minCut (m : Fin 256) (t : ℝ)
    (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) (v : Fin 4 → ℝ)
    (hv : ∀ j,|v j-capacityVector t j| ≤ (stabilityRadius m : ℝ)) :
    CutGraph.minCut Graph.graph Graph.terminals (Graph.region (serialMask m))
      (Graph.capacity (fun e => v e.castSucc) (v 3))=
        Graph.actualCost (serialMask m) (tableCutBits (serialMask m)) (fun e => v e.castSucc) (v 3) := by
  apply le_antisymm
  · exact CutGraph.minCut_le _ _ _ _ (Graph.cutOfBits _ _)
  · apply (CutGraph.le_minCut_iff _ _ _ _ _).mpr
    intro s
    obtain ⟨b,rfl⟩ := Graph.all_cuts_covered (serialMask m) s
    change Graph.actualCost (serialMask m) (tableCutBits (serialMask m)) _ _ ≤
      Graph.actualCost (serialMask m) b _ _
    rw [actual_perturbed_cost_return,actual_perturbed_cost_return]
    exact stable_grouped_minimum m t ht v hv b

theorem original_minimizer_set_stable (m : Fin 256) (t : ℝ)
    (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) (v : Fin 4 → ℝ)
    (hv : ∀ j,|v j-capacityVector t j| ≤ (stabilityRadius m : ℝ)) (b : Fin 5 → Bool) :
    (Graph.actualCost (serialMask m) b (fun e => v e.castSucc) (v 3)=
      CutGraph.minCut Graph.graph Graph.terminals (Graph.region (serialMask m))
        (Graph.capacity (fun e => v e.castSucc) (v 3))) ↔
    (Graph.actualCost (serialMask m) b (fun e => vonNeumannEntropy (Curve.state t e).matrix) (Real.log 3)=
      CutGraph.minCut Graph.graph Graph.terminals (Graph.region (serialMask m)) (quantumCapacity t)) := by
  rw [actual_perturbed_minCut m t ht v hv,actual_perturbed_cost_return,actual_perturbed_cost_return]
  exact (stable_grouped_tie_iff m t ht v hv b).trans (original_minimizing_iff_grouped m b t ht).symm

end SixBirdsQGGR.Q5.Gap
