import SixBirdsQGGR.Entropy.Reindex
import SixBirdsQGGR.Tensors.Q5BridgeCoordinates
import SixBirdsQGGR.Tensors.Q5GlobalCuts

/-! Original physical bridge response, with the full mask carrier transported
through the actual density matrix. Both bridge orientations are included. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix
namespace SixBirdsQGGR.Q5

theorem bridge_mask_density_return (b : Bool) (t : ℝ) :
    (regionalState (bridgeRegion b) t).marginalRight.matrix=
      ((regionalState (maskRegion (bridgeTerminals b)) t).marginalRight.matrix).submatrix
        (bridgeMaskCoordinates b).symm (bridgeMaskCoordinates b).symm := by
  have hk : regionalKet (bridgeRegion b) (complexAmplitude t)=
      (regionalKet (maskRegion (bridgeTerminals b)) (complexAmplitude t)).submatrix
        (bridgeMaskCoordinates b).symm (bridgeComplementCoordinates b).symm := by
    rw [← bridge_mask_region_return]
    rfl
  simp only [regionalState_reduction,regional_reduction_return,hk]
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]

theorem bridge_region_density (b : Bool) (t : ℝ) :
    (regionalState (bridgeRegion b) t).marginalRight.matrix=
      (Curve.networkState t).marginalRight.matrix := by
  rw [regionalState_reduction,regional_reduction_return,bridge_region_ket]
  change ket (diagonalBonds (complexAmplitude t))*(ket (diagonalBonds (complexAmplitude t)))ᴴ =
    partialTraceRight (IsometricCut.pureMatrix (ket (Curve.bond t)))
  exact (IsometricCut.partialTrace_pureMatrix _).symm

theorem bridge_mask_entropy_network_return (b : Bool) (t : ℝ) :
    vonNeumannEntropy (regionalState (maskRegion (bridgeTerminals b)) t).marginalRight.matrix=
      vonNeumannEntropy (Curve.networkState t).marginalRight.matrix := by
  rw [← bridge_region_density b t,bridge_mask_density_return]
  exact (vonNeumannEntropy_submatrix_equiv _
    (regionalState (maskRegion (bridgeTerminals b)) t).marginalRight.positive.isHermitian
    (bridgeMaskCoordinates b).symm).symm

theorem bridge_mask_entropy_hasDerivAt_zero (b : Bool) :
    HasDerivAt (fun t => vonNeumannEntropy
      (regionalState (maskRegion (bridgeTerminals b)) t).marginalRight.matrix)
      (∑ e,Curve.entropySlope e) 0 := by
  apply Curve.network_firstLaw_zero.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (bridge_mask_entropy_network_return b)

theorem bridge_mask_response_match_zero (b : Bool) :
    deriv (fun t => vonNeumannEntropy
      (regionalState (maskRegion (bridgeTerminals b)) t).marginalRight.matrix) 0=
      deriv (fun t => CutGraph.minCut Graph.graph Graph.terminals
        (Graph.region (bridgeTerminals b)) (quantumCapacity t)) 0 := by
  rw [(bridge_mask_entropy_hasDerivAt_zero b).deriv,
    (all_region_quantum_cut_hasDerivAt_zero _).deriv]
  cases b <;> simp [quantumCutSlope,bridgeTerminals]

end SixBirdsQGGR.Q5
