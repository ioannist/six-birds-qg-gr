import SixBirdsQGGR.Tensors.Q5PhysicalSupport
import SixBirdsQGGR.Tensors.Q5CutSerialization

/-! Coarser scalar agreements do not identify original metadata: two
different physical carriers have equal entropy, and a wrong edge vector has
the exact same cost on the actual equal-flat-capacity family. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Q5
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem same_entropy_wrong_readout_control :
    vonNeumannEntropy (regionalState (maskRegion (serialMask 1)) 0).marginalRight.matrix=
      vonNeumannEntropy (regionalState (maskRegion (serialMask 17)) 0).marginalRight.matrix ∧
      Fintype.card (MaskCoordinates (serialMask 1))≠Fintype.card (MaskCoordinates (serialMask 17)) ∧
      serialMask 17≠metadataReadoutMask (serialMask 1) := by
  refine ⟨?_,?_,?_⟩
  · rw [all_region_original_entropy_readout_zero,all_region_original_entropy_readout_zero]
    have h : physicalEntropyClass (serialMask 1)=physicalEntropyClass (serialMask 17) := by decide
    rw [h]
  · rw [maskCoordinates_card,maskCoordinates_card]
    decide
  · decide

theorem same_cost_wrong_incidence_control (t : ℝ) :
    (∑ e : Fin 14,((if e=1 then 1 else 0:ℕ):ℝ)*quantumCapacity t e)=
      (∑ e : Fin 14,(naturalIncidence (serialMask 1) (tableCutBits (serialMask 1)) e:ℝ)*quantumCapacity t e) ∧
      (fun e : Fin 14 => if e=1 then (1:ℕ) else 0)≠
        naturalIncidence (serialMask 1) (tableCutBits (serialMask 1)) := by
  classical
  have hn : naturalIncidence (serialMask 1) (tableCutBits (serialMask 1))=
      fun e : Fin 14 => if e=0 then 1 else 0 := by
    have h : ∀ e : Fin 14,naturalIncidence (serialMask 1) (tableCutBits (serialMask 1)) e=
      if e=0 then 1 else 0 := by decide
    funext e
    exact h e
  rw [hn]
  constructor
  · simp [quantumCapacity,Graph.capacity]
  · intro he
    have h := congrFun he 0
    norm_num at h

end SixBirdsQGGR.Q5
