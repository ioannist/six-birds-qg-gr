import SixBirdsQGGR.Tensors.Q5CutFamily
import SixBirdsQGGR.Tensors.Q5UniformCapacities
import SixBirdsQGGR.Tensors.Q5CutIncidence

/-! All original Q5 graph minima, all minimizing assignments, exactly 68
full-incidence ties and actual cut-curve derivatives throughout |t|<1.
This contains the declared experiment box [-1/100,1/100]. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Q5

theorem capacityChamber_eq_unit : capacityChamber={t : ℝ | |t| < 1} := by
  ext t
  constructor
  · exact fun ht => ht.1
  · intro ht
    exact ⟨ht,fun e => ⟨Curve.entropy_capacity_pos_unit e t ht,Curve.entropy_capacity_lt_flat_unit e t ht⟩,
      Curve.entropy_capacity_sum_gt_two_flat_unit t ht⟩

theorem unit_mem_capacityChamber (t : ℝ) (ht : |t| < 1) : t∈capacityChamber := by
  rw [capacityChamber_eq_unit]
  exact ht

theorem unit_all_region_minCut (t : ℝ) (ht : |t| < 1) (A : Finset (Fin 8)) :
    CutGraph.minCut Graph.graph Graph.terminals (Graph.region A) (quantumCapacity t)=
      Graph.predictedMinimum A (fun e => vonNeumannEntropy (Curve.state t e).matrix) (Real.log 3) :=
  chamber_all_region_minCut t (unit_mem_capacityChamber t ht) A

theorem unit_all_region_cut_hasDerivAt (t : ℝ) (ht : |t| < 1) (A : Finset (Fin 8)) :
    HasDerivAt (fun s => CutGraph.minCut Graph.graph Graph.terminals (Graph.region A) (quantumCapacity s))
      (quantumCutSlopeAt A t) t :=
  chamber_all_region_cut_hasDerivAt t (unit_mem_capacityChamber t ht) A

def expectedMinimizing (A : Finset (Fin 8)) (b : Fin 5 → Bool) : Prop :=
  if A=Graph.leftBridge then b=Graph.canonicalBits true false
  else if A=Graph.rightBridge then b=Graph.canonicalBits false true
  else (b=Graph.canonicalBits false false ∧ A.card ≤ 4) ∨
    (b=Graph.canonicalBits true true ∧ 4 ≤ A.card)

theorem unit_minimizing_iff (t : ℝ) (ht : |t| < 1) (A : Finset (Fin 8)) (b : Fin 5 → Bool) :
    Graph.actualCost A b (fun e => vonNeumannEntropy (Curve.state t e).matrix) (Real.log 3)=
      CutGraph.minCut Graph.graph Graph.terminals (Graph.region A) (quantumCapacity t) ↔ expectedMinimizing A b := by
  have hp := fun e => Curve.entropy_capacity_pos_unit e t ht
  have hf := fun e => Curve.entropy_capacity_lt_flat_unit e t ht
  have hH := Curve.entropy_capacity_sum_gt_two_flat_unit t ht
  by_cases hL : A=Graph.leftBridge
  · subst A
    simp only [expectedMinimizing,if_true]
    exact Graph.leftBridge_minimizing_iff b _ _ hp hf
  · by_cases hR : A=Graph.rightBridge
    · subst A
      simp only [expectedMinimizing,hL,if_false,if_true]
      exact Graph.rightBridge_minimizing_iff b _ _ hp hf
    · simp only [expectedMinimizing,hL,hR,if_false]
      exact Graph.nonbridge_minimizing_iff A hL hR b _ _ hp hf hH

theorem unit_actual_tied_region_count (t : ℝ) (ht : |t| < 1) :
    (Finset.univ.filter (fun A : Finset (Fin 8) => ∃ b c : Fin 5 → Bool,b≠c ∧
      Graph.actualCost A b (fun e => vonNeumannEntropy (Curve.state t e).matrix) (Real.log 3)=
        CutGraph.minCut Graph.graph Graph.terminals (Graph.region A) (quantumCapacity t) ∧
      Graph.actualCost A c (fun e => vonNeumannEntropy (Curve.state t e).matrix) (Real.log 3)=
        CutGraph.minCut Graph.graph Graph.terminals (Graph.region A) (quantumCapacity t))).card=68 :=
  Graph.actual_tied_region_count _ _ (fun e => Curve.entropy_capacity_pos_unit e t ht)
    (fun e => Curve.entropy_capacity_lt_flat_unit e t ht) (Curve.entropy_capacity_sum_gt_two_flat_unit t ht)

theorem experiment_interval_mem_unit (t : ℝ) (ht : t∈Set.Icc (-1/100 : ℝ) (1/100)) : |t| < 1 := by
  exact abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩

end SixBirdsQGGR.Q5
