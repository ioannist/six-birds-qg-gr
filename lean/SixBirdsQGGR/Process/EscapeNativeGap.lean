import SixBirdsQGGR.Process.ProcessEscapes

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.ProcessEscapes
open Operational Operational.Experiments Operational.Experiments.Physical

/-- The recombination gap is an actual native event probability with the same
empty lab words, hTree/hLeaf and computational final control outcome. -/
theorem prepared_native_future_gap :
    probability (model dropFO [] [] InstrumentBranchObservability.hTree) () ()
      InstrumentBranchObservability.hLeaf (sectorEffect 0) -
    probability (model dropRS [] [] InstrumentBranchObservability.hTree) () ()
      InstrumentBranchObservability.hLeaf (sectorEffect 0) = 1/2 := by
  rw [probability_return,probability_return]
  simp only [model,Operational.Experiments.selected]
  rw [show TrustedLab.wordChoi [] () = identityChoi from identityChoi_is_identity_channel.symm]
  rw [dropFO_seed,dropRS_seed,InstrumentBranchObservability.h_leaf_return,
    InstrumentBranchObservability.h_leaf_return,Recombination.coherent_future_one,
    Recombination.classical_future_half]
  norm_num

end SixBirdsQGGR.Process.ProcessEscapes
