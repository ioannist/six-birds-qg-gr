import SixBirdsQGGR.Replica.CapacityBridge

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Capacity.Controls

def pure : Density (Fin 2) := diagonalDensity ![(1 : ℝ),0]
  (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two])

theorem pure_support_zero : pure.matrix 1 1=0 ∧ purity pure=1 ∧ c1 pure=0 ∧ c2 pure=0 := by
  have h := diagonal_capacities ![(1 : ℝ),0]
    (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two])
  change c1 pure=_ ∧ c2 pure=_ at h
  refine ⟨by rfl,?_,?_,?_⟩
  · norm_num [pure,purity,diagonalDensity,Matrix.mul_apply,Matrix.trace,Fin.sum_univ_two]
  · simpa [Fin.sum_univ_two] using h.1
  · simpa [Fin.sum_univ_two] using h.2

def oneEdge : CutGraph.Graph (Fin 2) (Fin 1) := ⟨fun _ => 0,fun _ => 1⟩

theorem one_edge_incidence (s : CutGraph.Cut (Finset.univ : Finset (Fin 2)) {0}) (e : Fin 1) :
    CutGraph.incidence oneEdge Finset.univ {0} s e=1 := by
  have h0 := s.property 0 (Finset.mem_univ _)
  have h1 := s.property 1 (Finset.mem_univ _)
  norm_num at h0 h1
  simp [CutGraph.incidence,oneEdge,h0,h1]

theorem one_edge_return (c : Fin 1→ℝ) :
    CutGraph.minCut oneEdge Finset.univ {0} c=c 0 := by
  have hrow : ∀ s : CutGraph.Cut (Finset.univ : Finset (Fin 2)) {0},
      FiniteCuts.cost (CutGraph.incidence oneEdge Finset.univ {0} s) c=c 0 := by
    intro s
    simp [FiniteCuts.cost_apply,one_edge_incidence]
  obtain ⟨s,hs⟩ := value_attained (CutGraph.incidence oneEdge Finset.univ {0}) c
  exact hs.trans (hrow s)

theorem nonflat_graph_sharp :
    CutGraph.minCut oneEdge Finset.univ {0} (fun _ => c2 nonflat) <
      CutGraph.minCut oneEdge Finset.univ {0} (fun _ => c1 nonflat) ∧
    |CutGraph.minCut oneEdge Finset.univ {0} (fun _ => c1 nonflat)-
      CutGraph.minCut oneEdge Finset.univ {0} (fun _ => c2 nonflat)| =
      ∑ _e : Fin 1, |c1 nonflat-c2 nonflat| := by
  simp only [one_edge_return,Finset.sum_const,Fintype.card_fin,Finset.card_univ,
    one_smul]
  exact ⟨nonflat_strict,trivial⟩

theorem mixed_base_values :
    inBase 2 (c1 (uniformDensity 2 (by norm_num)))=1 ∧
    inBase 4 (c2 (uniformDensity 2 (by norm_num)))=1/2 := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ)<2)).ne'
  rw [(uniform_capacities 2 (by norm_num)).1,(uniform_capacities 2 (by norm_num)).2]
  have h4 : Real.log 4=2*Real.log 2 := by
    rw [show (4 : ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
  constructor
  · exact div_self h2
  · unfold inBase
    rw [h4]
    field_simp
    norm_num

theorem wrong_mixed_base :
    ¬ |inBase 2 (c1 (uniformDensity 2 (by norm_num)))-
       inBase 4 (c2 (uniformDensity 2 (by norm_num)))| ≤
       |c1 (uniformDensity 2 (by norm_num))-c2 (uniformDensity 2 (by norm_num))| := by
  rw [(mixed_base_values).1,(mixed_base_values).2,
    (uniform_capacities 2 (by norm_num)).1,(uniform_capacities 2 (by norm_num)).2]
  norm_num

def twoEdgeRow : Fin 1→Fin 2→ℝ := fun _ => ![1,1]

theorem two_edge_return (c : Fin 2→ℝ) : FiniteCuts.value twoEdgeRow c=c 0+c 1 := by
  simp [FiniteCuts.value,FiniteCuts.cost_apply,twoEdgeRow,Fin.sum_univ_two]

theorem missing_l1 :
    ¬ |FiniteCuts.value twoEdgeRow (fun _ => 1)-FiniteCuts.value twoEdgeRow (fun _ => 0)| ≤
      (1 : ℝ) := by
  rw [two_edge_return,two_edge_return]
  norm_num

theorem missing_absolute :
    ¬ |FiniteCuts.value twoEdgeRow (fun _ => 0)-FiniteCuts.value twoEdgeRow (fun _ => 1)| ≤
      ∑ _e : Fin 2, ((0 : ℝ)-1) := by
  rw [two_edge_return,two_edge_return]
  norm_num [Fin.sum_univ_two]

def choiceRows : Fin 2→Fin 1→ℝ := ![fun _ => 0,fun _ => 1]

theorem choice_value (c : Fin 1→ℝ) (hc : 0≤c 0) : FiniteCuts.value choiceRows c=0 := by
  have h := FiniteCuts.value_eq_of_minimum choiceRows c 0 (by
    intro k
    fin_cases k <;> simp [FiniteCuts.cost_apply,choiceRows,hc])
  simpa [FiniteCuts.cost_apply,choiceRows] using h

theorem missing_minimum :
    FiniteCuts.value choiceRows (fun _ => 1) ≠ FiniteCuts.cost (choiceRows 1) (fun _ => 1) := by
  rw [choice_value _ (by norm_num)]
  norm_num [FiniteCuts.cost_apply,choiceRows]

theorem negative_scale_fails :
    FiniteCuts.value choiceRows (fun _ => -(1 : ℝ)) ≠
      -(FiniteCuts.value choiceRows (fun _ => (1 : ℝ))) := by
  have h := FiniteCuts.value_eq_of_minimum choiceRows (fun _ => -(1 : ℝ)) 1 (by
    intro k
    fin_cases k <;> norm_num [FiniteCuts.cost_apply,choiceRows])
  rw [choice_value (fun _ => (1 : ℝ)) (by norm_num),h]
  norm_num [FiniteCuts.cost_apply,choiceRows]
end SixBirdsQGGR.Capacity.Controls
