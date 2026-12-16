import SixBirdsQGGR.Operational.HistoryInstrumentGraft
import SixBirdsQGGR.Process.InstrumentBranchObservability

/-! Exact association with retained history labels, and a chronological-order
control. Association is lawful; exchanging noncommuting experiments is not. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.InstrumentTrees
open FinalOperations

def associatedSuffix (T : Protocol) (U : Leaves T → Protocol)
    (V : Leaves (graft T U) → Protocol) (l : Leaves T) : Protocol :=
  graft (U l) (fun m => V (graftLeaf T U l m))

theorem graft_branch_associative (T : Protocol) (U : Leaves T → Protocol)
    (V : Leaves (graft T U) → Protocol) (l : Leaves T) (m : Leaves (U l))
    (n : Leaves (V (graftLeaf T U l m))) (W : CMatrix Wire Wire) :
    branch (graft (graft T U) V) (graftLeaf (graft T U) V (graftLeaf T U l m) n) W =
      branch (graft T (associatedSuffix T U V))
        (graftLeaf T (associatedSuffix T U V) l
          (graftLeaf (U l) (fun m => V (graftLeaf T U l m)) m n)) W := by
  simp only [branch_graft,associatedSuffix]

theorem computational_tree_total (W : CMatrix Wire Wire) :
    total InstrumentBranchObservability.computationalTree W = dephase W := by
  rw [InstrumentBranchObservability.computationalTree,total_step]
  simp only [total_stop]
  exact (computationalInstrument.forget W).trans (computational_total W)

def hThenMeasure : Protocol := graft (channelProtocol Recombination.channel)
  (fun _ => InstrumentBranchObservability.computationalTree)

def measureThenH : Protocol := graft InstrumentBranchObservability.computationalTree
  (fun _ => channelProtocol Recombination.channel)

theorem h_then_measure_return (W : CMatrix Wire Wire) :
    total hThenMeasure W = dephase (Recombination.update W) := by
  rw [hThenMeasure,total_common_suffix,channel_protocol_total,computational_tree_total]
  rfl

theorem measure_then_h_return (W : CMatrix Wire Wire) :
    total measureThenH W = Recombination.update (dephase W) := by
  rw [measureThenH,total_common_suffix,computational_tree_total,channel_protocol_total]
  rfl

theorem h_then_measure_one :
    bornFinal identityChoi identityChoi (sectorEffect 0) (total hThenMeasure WitnessModel.coherent) = 1 := by
  rw [h_then_measure_return,Recombination.sector_readout_dephase]
  exact Recombination.coherent_future_one

theorem measure_then_h_half :
    bornFinal identityChoi identityChoi (sectorEffect 0) (total measureThenH WitnessModel.coherent) = 1/2 := by
  rw [measure_then_h_return]
  exact Recombination.classical_future_half

theorem chronological_order_matters :
    total hThenMeasure WitnessModel.coherent ≠ total measureThenH WitnessModel.coherent := by
  intro he
  have hp := congrArg (bornFinal identityChoi identityChoi (sectorEffect 0)) he
  rw [h_then_measure_one,measure_then_h_half] at hp
  norm_num at hp

theorem initial_probability_half :
    bornFinal identityChoi identityChoi (sectorEffect 0) WitnessModel.coherent = 1/2 := by
  rw [WitnessModel.coherent,bornFinal_sector_switch _ WitnessModel.target_normalized _ _ _
    identityChoi_tp identityChoi_tp]
  exact WitnessModel.control_entry 0 0

theorem forgetting_does_not_undo : total hThenMeasure WitnessModel.coherent ≠ WitnessModel.coherent := by
  intro he
  have hp := congrArg (bornFinal identityChoi identityChoi (sectorEffect 0)) he
  rw [h_then_measure_one,initial_probability_half] at hp
  norm_num at hp

end SixBirdsQGGR.Process.InstrumentTrees
