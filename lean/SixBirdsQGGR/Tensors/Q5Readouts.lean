import SixBirdsQGGR.Tensors.Q5Regions
import SixBirdsQGGR.Tensors.Q5Curve
import SixBirdsQGGR.Entropy.BlockDiagonal
import SixBirdsQGGR.Tensors.Q5Graph

/-! Original physical readouts for the three named Q5 off-bridge regions.
The rational experiment curve is instantiated, including actual derivatives. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Matrix.Norms.L2Operator
open Filter Topology
namespace SixBirdsQGGR.Q5

def complexAmplitude (t : ℝ) (e i : Fin 3) : ℂ := Curve.amplitude e t i

theorem complexAmplitude_normalized (t : ℝ) (e : Fin 3) :
    ∑ i, star (complexAmplitude t e i)*complexAmplitude t e i=1 := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) (Curve.amplitude_norm e t)
  simpa [complexAmplitude,Complex.star_def,Complex.ofReal_sum,pow_two] using h

def regionalState {A B : Type*} [Fintype A] [Fintype B]
    (e : (HalfBoundary × HalfBoundary) ≃ A × B) (t : ℝ) : Density (A × B) :=
  (Curve.networkState t).reindex e

theorem regionalState_reduction {A B : Type*} [Fintype A] [Fintype B]
    (e : (HalfBoundary × HalfBoundary) ≃ A × B) (t : ℝ) :
    (regionalState e t).marginalRight.matrix=regionalReduction e (complexAmplitude t) := rfl

theorem l0_curve_reduction (t : ℝ) :
    (regionalState regionL0 t).marginalRight.matrix=(Curve.state t 0).matrix := by
  rw [regionalState_reduction,l0_reduction _ (complexAmplitude_normalized t)]
  ext i j
  simp [Curve.state,Curve.probability,complexAmplitude,pow_two]

theorem l01_curve_reduction (t : ℝ) :
    (regionalState regionL01 t).marginalRight.matrix=
      (Curve.state t 0).matrix ⊗ₖ (Curve.state t 1).matrix := by
  rw [regionalState_reduction,l01_reduction _ (complexAmplitude_normalized t)]
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases hac : a=c <;> by_cases hbd : b=d <;>
    simp [Curve.state,Curve.probability,complexAmplitude,pow_two,Matrix.kronecker_apply,
      Matrix.diagonal_apply,hac,hbd,Prod.mk.injEq] <;> ring

theorem l0r0_curve_reduction (t : ℝ) :
    (regionalState regionL0R0 t).marginalRight.matrix=
      copyWedge*(Curve.state t 0).matrix*copyWedgeᴴ := by
  rw [regionalState_reduction,l0r0_reduction _ (complexAmplitude_normalized t)]
  congr 2
  ext i j
  simp [Curve.state,Curve.probability,complexAmplitude,pow_two]

theorem l0_entropy (t : ℝ) :
    vonNeumannEntropy (regionalState regionL0 t).marginalRight.matrix=
      vonNeumannEntropy (Curve.state t 0).matrix := by rw [l0_curve_reduction]

theorem l01_entropy (t : ℝ) :
    vonNeumannEntropy (regionalState regionL01 t).marginalRight.matrix=
      vonNeumannEntropy (Curve.state t 0).matrix+vonNeumannEntropy (Curve.state t 1).matrix := by
  rw [l01_curve_reduction,entropy_tensor_density _ (Curve.state t 0).positive.isHermitian]
  simp only [(Curve.state t 0).trace_one,Complex.one_re,one_mul]

theorem l0r0_entropy (t : ℝ) :
    vonNeumannEntropy (regionalState regionL0R0 t).marginalRight.matrix=
      vonNeumannEntropy (Curve.state t 0).matrix := by
  rw [l0r0_curve_reduction,vonNeumannEntropy_isometry copyWedge copyWedge_isometry _
    (Curve.state t 0).positive.isHermitian]

theorem l0_entropy_hasDerivAt_zero :
    HasDerivAt (fun t => vonNeumannEntropy (regionalState regionL0 t).marginalRight.matrix)
      (Curve.entropySlope 0) 0 := by
  apply (Curve.entropy_hasDerivAt_zero 0).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall l0_entropy

theorem l01_entropy_hasDerivAt_zero :
    HasDerivAt (fun t => vonNeumannEntropy (regionalState regionL01 t).marginalRight.matrix)
      (Curve.entropySlope 0+Curve.entropySlope 1) 0 := by
  apply ((Curve.entropy_hasDerivAt_zero 0).add (Curve.entropy_hasDerivAt_zero 1)).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall l01_entropy

theorem l0r0_entropy_hasDerivAt_zero :
    HasDerivAt (fun t => vonNeumannEntropy (regionalState regionL0R0 t).marginalRight.matrix)
      (Curve.entropySlope 0) 0 := by
  apply (Curve.entropy_hasDerivAt_zero 0).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall l0r0_entropy

theorem named_off_bridge_responses_nonzero :
    0 < deriv (fun t => vonNeumannEntropy (regionalState regionL0 t).marginalRight.matrix) 0 ∧
    0 < deriv (fun t => vonNeumannEntropy (regionalState regionL01 t).marginalRight.matrix) 0 ∧
    0 < deriv (fun t => vonNeumannEntropy (regionalState regionL0R0 t).marginalRight.matrix) 0 := by
  rw [l0_entropy_hasDerivAt_zero.deriv,l01_entropy_hasDerivAt_zero.deriv,l0r0_entropy_hasDerivAt_zero.deriv]
  exact ⟨Curve.entropySlope_zero_pos,Curve.leftPairSlope_pos,Curve.entropySlope_zero_pos⟩

def quantumCapacity (t : ℝ) : Graph.Edge → ℝ :=
  Graph.capacity (fun e => vonNeumannEntropy (Curve.state t e).matrix) (Real.log 3)

theorem named_quantum_minCut (j : Fin 3) (t : ℝ) :
    CutGraph.minCut Graph.graph Graph.terminals (Graph.region (Graph.namedRegion j)) (quantumCapacity t)=
      Graph.namedSize j*Real.log 3 := by
  exact Graph.named_minCut j _ _ (fun e => density_entropy_nonneg (Curve.state t e))
    (Real.log_nonneg (by norm_num))

theorem named_cut_hasDerivAt_zero (j : Fin 3) :
    HasDerivAt (fun t => CutGraph.minCut Graph.graph Graph.terminals
      (Graph.region (Graph.namedRegion j)) (quantumCapacity t)) 0 0 := by
  apply (hasDerivAt_const (0 : ℝ) (Graph.namedSize j*Real.log 3)).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (named_quantum_minCut j)

theorem named_original_response_failures :
    deriv (fun t => vonNeumannEntropy (regionalState regionL0 t).marginalRight.matrix) 0≠
      deriv (fun t => CutGraph.minCut Graph.graph Graph.terminals
        (Graph.region (Graph.namedRegion 0)) (quantumCapacity t)) 0 ∧
    deriv (fun t => vonNeumannEntropy (regionalState regionL01 t).marginalRight.matrix) 0≠
      deriv (fun t => CutGraph.minCut Graph.graph Graph.terminals
        (Graph.region (Graph.namedRegion 1)) (quantumCapacity t)) 0 ∧
    deriv (fun t => vonNeumannEntropy (regionalState regionL0R0 t).marginalRight.matrix) 0≠
      deriv (fun t => CutGraph.minCut Graph.graph Graph.terminals
        (Graph.region (Graph.namedRegion 2)) (quantumCapacity t)) 0 := by
  rw [(named_cut_hasDerivAt_zero 0).deriv,(named_cut_hasDerivAt_zero 1).deriv,(named_cut_hasDerivAt_zero 2).deriv]
  exact ⟨ne_of_gt named_off_bridge_responses_nonzero.1,
    ne_of_gt named_off_bridge_responses_nonzero.2.1,ne_of_gt named_off_bridge_responses_nonzero.2.2⟩

end SixBirdsQGGR.Q5
