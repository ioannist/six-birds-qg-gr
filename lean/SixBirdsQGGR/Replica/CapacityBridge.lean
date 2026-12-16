import SixBirdsQGGR.Replica.CapacityBridge.Base

/-! Original T6(2), with E01: two intrinsic readouts of each full finite bond
state, their graph hard-minimum comparison, and a common positive unit change.
The static value theorem imposes no full-rank or T5 differentiability premise. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Capacity
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
variable {δ : E→Type*} [∀ e,Fintype (δ e)] [∀ e,DecidableEq (δ e)]

theorem original_T6_CAPACITY (G : CutGraph.Graph V E) (T A : Finset V)
    (ρ : ∀ e,Density (δ e)) :
    (∀ e, 0≤c1 (ρ e)) ∧
    (∀ e, 0<purity (ρ e) ∧ purity (ρ e)≤1 ∧ 0≤c2 (ρ e) ∧
      c2 (ρ e)=renyiEntropy 2 (ρ e).matrix) ∧
    |CutGraph.minCut G T A (fun e => c1 (ρ e))-
      CutGraph.minCut G T A (fun e => c2 (ρ e))| ≤ ∑ e, |c1 (ρ e)-c2 (ρ e)| := by
  refine ⟨?_,?_,density_graph_bridge G T A ρ⟩
  · intro e
    exact (capacities_nonnegative _).1
  · intro e
    exact ⟨purity_pos _,purity_le_one _,(capacities_nonnegative _).2,c2_renyi _⟩

theorem original_common_base (G : CutGraph.Graph V E) (T A : Finset V)
    (ρ : ∀ e,Density (δ e)) (q : ℝ) (hq : 1<q) :
    (∀ e, 0≤ inBase q (c1 (ρ e)) ∧ 0≤ inBase q (c2 (ρ e))) ∧
    CutGraph.minCut G T A (fun e => inBase q (c1 (ρ e))) =
      inBase q (CutGraph.minCut G T A (fun e => c1 (ρ e))) ∧
    CutGraph.minCut G T A (fun e => inBase q (c2 (ρ e))) =
      inBase q (CutGraph.minCut G T A (fun e => c2 (ρ e))) ∧
    |inBase q (CutGraph.minCut G T A (fun e => c1 (ρ e)))-
      inBase q (CutGraph.minCut G T A (fun e => c2 (ρ e)))| ≤
      ∑ e, |inBase q (c1 (ρ e))-inBase q (c2 (ρ e))| :=
  ⟨fun e => base_capacities _ q hq,graph_base G T A _ q hq,
    graph_base G T A _ q hq,graph_common_base_bridge G T A _ _ q hq⟩
end SixBirdsQGGR.Capacity
