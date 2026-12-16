import SixBirdsQGGR.Tensors.Q5UnitCuts

/-! Concrete controls on the original fourteen-edge graph. Dropping the sum
bound or the per-edge upper bound changes the actual minimum. Balanced
constant cuts have equal costs on the grouped family and different incidences. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR.Q5.Graph

theorem balanced_constant_costs (A : Finset (Fin 8)) (hA : A.card=4)
    (h : Fin 3 → ℝ) (flat : ℝ) :
    actualCost A (canonicalBits false false) h flat=actualCost A (canonicalBits true true) h flat := by
  rw [false_false_cost,true_true_cost,hA]
  norm_num

theorem missing_sum_bound_changes_minimum :
    CutGraph.minCut graph terminals (region {0,1,2}) (capacity (fun _ => 1/10) 1) <
      (boundarySize {0,1,2} : ℝ)*1 := by
  have hl := CutGraph.minCut_le graph terminals (region {0,1,2}) (capacity (fun _ => (1/10 : ℝ)) 1)
    (cutOfBits {0,1,2} (canonicalBits true false))
  change CutGraph.minCut graph terminals (region {0,1,2}) (capacity (fun _ => (1/10 : ℝ)) 1) ≤
    actualCost {0,1,2} (canonicalBits true false) (fun _ => 1/10) 1 at hl
  rw [canonical_cost_counts] at hl
  norm_num [leftCount,rightCount,Fin.sum_univ_succ,Fin.ext_iff] at hl
  norm_num [boundarySize,Fin.ext_iff]
  linarith

theorem missing_edge_upper_bound_changes_bridge :
    CutGraph.minCut graph terminals (region leftBridge) (capacity (fun _ => 2) 1) <
      ∑ _ : Fin 3,(2 : ℝ) := by
  have hl := CutGraph.minCut_le graph terminals (region leftBridge) (capacity (fun _ => (2 : ℝ)) 1)
    (cutOfBits leftBridge (fun i => decide (i≠1)))
  change CutGraph.minCut graph terminals (region leftBridge) (capacity (fun _ => (2 : ℝ)) 1) ≤
    actualCost leftBridge (fun i => decide (i≠1)) (fun _ => 2) 1 at hl
  norm_num [actualCost_decomposition,terminalCost,pathCost,leftBridge,Fin.ext_iff,
    Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons] at hl
  change CutGraph.minCut graph terminals (region leftBridge) (capacity (fun _ => (2 : ℝ)) 1) ≤ 3 at hl
  norm_num [Fin.sum_univ_succ]
  linarith

theorem sum_control_keeps_individual_bounds :
    (∀ e : Fin 3,0 < (fun _ => (1/10 : ℝ)) e ∧ (fun _ => (1/10 : ℝ)) e < 1) ∧
      ¬(2 : ℝ)*1 < ∑ _ : Fin 3,(1/10 : ℝ) := by
  norm_num [Fin.sum_univ_succ]

theorem upper_control_keeps_sum_bound :
    (∀ e : Fin 3,0 < (fun _ => (2 : ℝ)) e) ∧ (2 : ℝ)*1 < ∑ _ : Fin 3,(2 : ℝ) := by
  norm_num [Fin.sum_univ_succ]

end SixBirdsQGGR.Q5.Graph
