import SixBirdsQGGR.Tensors.Q5CutClassification
import SixBirdsQGGR.Tensors.Q5CapacityBounds
import SixBirdsQGGR.Tensors.Q5Readouts

/-! All actual Q5 graph minima and curve derivatives on one common open
neighborhood of zero. The neighborhood is constructed by continuity; no
numerical radius or ambient capacity derivative at a tie is asserted. -/
noncomputable section
open scoped BigOperators
open Filter Topology
namespace SixBirdsQGGR.Q5

theorem all_region_quantum_minCut_zero (A : Finset (Fin 8)) :
    CutGraph.minCut Graph.graph Graph.terminals (Graph.region A) (quantumCapacity 0)=
      Graph.predictedMinimum A (fun e => vonNeumannEntropy (Curve.state 0 e).matrix) (Real.log 3) :=
  Graph.all_region_minCut A _ _ Curve.initial_entropy_pos Curve.initial_entropy_lt_flat
    Curve.initial_entropy_sum_gt_two_flat

theorem all_region_quantum_minCut_eventually : ∀ᶠ t : ℝ in 𝓝 0,∀ A : Finset (Fin 8),
    CutGraph.minCut Graph.graph Graph.terminals (Graph.region A) (quantumCapacity t)=
      Graph.predictedMinimum A (fun e => vonNeumannEntropy (Curve.state t e).matrix) (Real.log 3) := by
  filter_upwards [Curve.entropy_capacity_chamber_eventually] with t ht
  intro A
  exact Graph.all_region_minCut A _ _ (fun e => (ht.1 e).1) (fun e => (ht.1 e).2) ht.2

def quantumCutSlope (A : Finset (Fin 8)) : ℝ :=
  if A=Graph.leftBridge ∨ A=Graph.rightBridge then ∑ e,Curve.entropySlope e else 0

theorem all_region_quantum_cut_hasDerivAt_zero (A : Finset (Fin 8)) :
    HasDerivAt (fun t => CutGraph.minCut Graph.graph Graph.terminals (Graph.region A) (quantumCapacity t))
      (quantumCutSlope A) 0 := by
  have hd : HasDerivAt
      (fun t => Graph.predictedMinimum A (fun e => vonNeumannEntropy (Curve.state t e).matrix) (Real.log 3))
      (quantumCutSlope A) 0 := by
    unfold Graph.predictedMinimum quantumCutSlope
    by_cases hA : A=Graph.leftBridge ∨ A=Graph.rightBridge
    · simp only [hA,if_true]
      exact HasDerivAt.fun_sum (fun e _ => Curve.entropy_hasDerivAt_zero e)
    · simp only [hA,if_false]
      exact hasDerivAt_const 0 _
  apply hd.congr_of_eventuallyEq
  filter_upwards [all_region_quantum_minCut_eventually] with t ht
  exact ht A

theorem nonbridge_quantum_cut_derivative_zero (A : Finset (Fin 8))
    (hL : A≠Graph.leftBridge) (hR : A≠Graph.rightBridge) :
    deriv (fun t => CutGraph.minCut Graph.graph Graph.terminals (Graph.region A) (quantumCapacity t)) 0=0 := by
  rw [(all_region_quantum_cut_hasDerivAt_zero A).deriv]
  simp [quantumCutSlope,hL,hR]

end SixBirdsQGGR.Q5
