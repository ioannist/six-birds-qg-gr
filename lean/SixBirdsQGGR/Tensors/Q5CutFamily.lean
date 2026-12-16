import SixBirdsQGGR.Tensors.Q5GlobalCuts
import SixBirdsQGGR.Tensors.Q5BridgeCuts

/-! A constructed common open chamber for the actual rational Q5 curve.
Every region's minimum, minimizing-assignment ties and curve derivative hold
there. The existence of a radius does not certify the declared numeric box. -/
noncomputable section
open scoped BigOperators
open Filter Topology
namespace SixBirdsQGGR.Q5

theorem entropy_capacity_continuous (e : Fin 3) :
    Continuous (fun t => vonNeumannEntropy (Curve.state t e).matrix) := by
  have he (t : ℝ) : vonNeumannEntropy (Curve.state t e).matrix=
      ∑ i,Real.negMulLog (Curve.probability e t i) := by
    rw [Curve.state,vonNeumannEntropy_diagonal]
    simp [Real.negMulLog,Finset.sum_neg_distrib]
  simp_rw [he]
  apply continuous_finset_sum
  intro i _
  exact Real.continuous_negMulLog.comp
    (show Differentiable ℝ (fun t => Curve.probability e t i) from
      fun t => Curve.probability_differentiableAt e i t).continuous

def capacityChamber : Set ℝ := {t | |t| < 1 ∧
  (∀ e,0 < vonNeumannEntropy (Curve.state t e).matrix ∧
    vonNeumannEntropy (Curve.state t e).matrix < Real.log 3) ∧
    2*Real.log 3 < ∑ e,vonNeumannEntropy (Curve.state t e).matrix}

theorem capacityChamber_isOpen : IsOpen capacityChamber := by
  have ha : IsOpen {t : ℝ | |t| < 1} := isOpen_lt continuous_abs continuous_const
  have he : IsOpen (⋂ e : Fin 3, {t : ℝ | 0 < vonNeumannEntropy (Curve.state t e).matrix} ∩
      {t : ℝ | vonNeumannEntropy (Curve.state t e).matrix < Real.log 3}) := isOpen_iInter_of_finite (fun e : Fin 3 =>
    (isOpen_lt continuous_const (entropy_capacity_continuous e)).inter
      (isOpen_lt (entropy_capacity_continuous e) continuous_const))
  have hs := isOpen_lt (continuous_const : Continuous (fun _ : ℝ => 2*Real.log 3))
    (continuous_finset_sum Finset.univ (fun e _ => entropy_capacity_continuous e))
  simpa only [capacityChamber,Set.setOf_and,Set.setOf_forall] using ha.inter (he.inter hs)

theorem zero_mem_capacityChamber : (0 : ℝ)∈capacityChamber := by
  refine ⟨by norm_num,?_,Curve.initial_entropy_sum_gt_two_flat⟩
  exact fun e => ⟨Curve.initial_entropy_pos e,Curve.initial_entropy_lt_flat e⟩

theorem capacityChamber_positive_radius : ∃ ε : ℝ,0 < ε ∧ ∀ t,|t| < ε → t∈capacityChamber := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (capacityChamber_isOpen.mem_nhds zero_mem_capacityChamber)
  refine ⟨ε,hε,fun t ht => hball ?_⟩
  simpa [Metric.mem_ball,Real.dist_eq] using ht

theorem chamber_all_region_minCut (t : ℝ) (ht : t∈capacityChamber) (A : Finset (Fin 8)) :
    CutGraph.minCut Graph.graph Graph.terminals (Graph.region A) (quantumCapacity t)=
      Graph.predictedMinimum A (fun e => vonNeumannEntropy (Curve.state t e).matrix) (Real.log 3) :=
  Graph.all_region_minCut A _ _ (fun e => (ht.2.1 e).1) (fun e => (ht.2.1 e).2) ht.2.2

def quantumCutSlopeAt (A : Finset (Fin 8)) (t : ℝ) : ℝ :=
  if A=Graph.leftBridge ∨ A=Graph.rightBridge then ∑ e,Curve.entropySlopeAt t e else 0

theorem chamber_all_region_cut_hasDerivAt (t : ℝ) (ht : t∈capacityChamber) (A : Finset (Fin 8)) :
    HasDerivAt (fun s => CutGraph.minCut Graph.graph Graph.terminals (Graph.region A) (quantumCapacity s))
      (quantumCutSlopeAt A t) t := by
  have hd : HasDerivAt
      (fun s => Graph.predictedMinimum A (fun e => vonNeumannEntropy (Curve.state s e).matrix) (Real.log 3))
      (quantumCutSlopeAt A t) t := by
    unfold Graph.predictedMinimum quantumCutSlopeAt
    by_cases hA : A=Graph.leftBridge ∨ A=Graph.rightBridge
    · simp only [hA,if_true]
      exact HasDerivAt.fun_sum (fun e _ => Curve.entropy_hasDerivAt_unit e t ht.1)
    · simp only [hA,if_false]
      exact hasDerivAt_const t _
  apply hd.congr_of_eventuallyEq
  filter_upwards [capacityChamber_isOpen.mem_nhds ht] with s hs
  exact chamber_all_region_minCut s hs A

theorem chamber_two_minima_iff (t : ℝ) (ht : t∈capacityChamber) (A : Finset (Fin 8)) :
    (∃ b c : Fin 5 → Bool,b≠c ∧
      Graph.actualCost A b (fun e => vonNeumannEntropy (Curve.state t e).matrix) (Real.log 3)=
        CutGraph.minCut Graph.graph Graph.terminals (Graph.region A) (quantumCapacity t) ∧
      Graph.actualCost A c (fun e => vonNeumannEntropy (Curve.state t e).matrix) (Real.log 3)=
        CutGraph.minCut Graph.graph Graph.terminals (Graph.region A) (quantumCapacity t)) ↔ A∈Graph.tiedMasks :=
  Graph.two_minima_iff_tiedMask A _ _ (fun e => (ht.2.1 e).1) (fun e => (ht.2.1 e).2) ht.2.2

end SixBirdsQGGR.Q5
