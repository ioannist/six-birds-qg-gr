import SixBirdsQGGR.Tensors.Q5AllRegionReadouts
import SixBirdsQGGR.Tensors.Q5EntropyIntervals
import SixBirdsQGGR.Tensors.Q5BridgeMaskResponse
import SixBirdsQGGR.Tensors.Q5SerialMasks

/-! Actual physical entropy and derivative in the original serialized
intervals, and response equality precisely on the two bridge orientations. -/
noncomputable section
open scoped BigOperators
open SixBirdsQGGR.Certificates
namespace SixBirdsQGGR.Q5
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem physicalEntropyClass_serial (m : Fin 256) :
    physicalEntropyClass (serialMask m)=q5EntropyRegionClass m := by
  have h : ∀ m : Fin 256,physicalEntropyClass (serialMask m)=q5EntropyRegionClass m := by decide
  exact h m

theorem all_region_original_entropy_deriv_ne_zero (S : Finset (Fin 8))
    (h0 : S≠∅) (h1 : S≠Finset.univ) :
    deriv (fun t => vonNeumannEntropy (regionalState (maskRegion S) t).marginalRight.matrix) 0≠0 := by
  rw [all_region_original_entropy_deriv_zero]
  exact readoutEntropySlope_zero_ne_zero _ (physicalEntropyClass_proper_ne_zero S h0 h1)

theorem original_serialized_entropy_interval (m : Fin 256) :
    (q5RegionEntropyLower m:ℝ) ≤
        vonNeumannEntropy (regionalState (maskRegion (serialMask m)) 0).marginalRight.matrix ∧
      vonNeumannEntropy (regionalState (maskRegion (serialMask m)) 0).marginalRight.matrix ≤
        (q5RegionEntropyUpper m:ℝ) := by
  rw [all_region_original_entropy_readout_zero,physicalEntropyClass_serial,
    (q5EntropyRegionFields_return m).1,(q5EntropyRegionFields_return m).2.1]
  exact readoutEntropy_zero_interval _

theorem original_serialized_entropy_derivative_interval (m : Fin 256) :
    (q5RegionSlopeLower m:ℝ) ≤
        deriv (fun t => vonNeumannEntropy
          (regionalState (maskRegion (serialMask m)) t).marginalRight.matrix) 0 ∧
      deriv (fun t => vonNeumannEntropy
        (regionalState (maskRegion (serialMask m)) t).marginalRight.matrix) 0 ≤
        (q5RegionSlopeUpper m:ℝ) := by
  rw [all_region_original_entropy_deriv_zero,physicalEntropyClass_serial,
    (q5EntropyRegionFields_return m).2.2.1,(q5EntropyRegionFields_return m).2.2.2]
  exact readoutEntropySlope_zero_interval _

theorem all_region_original_response_match_iff (S : Finset (Fin 8))
    (h0 : S≠∅) (h1 : S≠Finset.univ) :
    (deriv (fun t => vonNeumannEntropy (regionalState (maskRegion S) t).marginalRight.matrix) 0=
      deriv (fun t => CutGraph.minCut Graph.graph Graph.terminals (Graph.region S) (quantumCapacity t)) 0) ↔
        S=Graph.leftBridge ∨ S=Graph.rightBridge := by
  constructor
  · intro he
    by_contra hn
    have hL : S≠Graph.leftBridge := fun h => hn (Or.inl h)
    have hR : S≠Graph.rightBridge := fun h => hn (Or.inr h)
    rw [nonbridge_quantum_cut_derivative_zero S hL hR] at he
    exact all_region_original_entropy_deriv_ne_zero S h0 h1 he
  · intro he
    rcases he with rfl | rfl
    · exact bridge_mask_response_match_zero false
    · exact bridge_mask_response_match_zero true

end SixBirdsQGGR.Q5
