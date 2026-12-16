import SixBirdsQGGR.Process.OriginalFutureLanding

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.OriginalFutureLanding.Controls
open Operational Operational.Experiments Operational.Experiments.Physical

theorem no_nominal_closure :
    ¬ ∃ (ψ : Qubit → ℂ) (ρ : CMatrix Qubit Qubit), Recombination.update WitnessModel.coherent = switch ψ ρ :=
  full_nominal_nonclosure.1

theorem future_q_changes :
    q (advance (state coherentPublic) InstrumentBranchObservability.hTree InstrumentBranchObservability.hLeaf) ≠
      q (advance (state classicalPublic) InstrumentBranchObservability.hTree InstrumentBranchObservability.hLeaf) := by
  intro h
  have he := congrArg matrix h
  simp only [Nominal.dephase_physical_matrix,advance_return,matrix_state,coherent_public_raw,
    classical_public_raw,InstrumentBranchObservability.h_leaf_return] at he
  exact Recombination.future_dephase_split he

theorem selected_not_trace_four :
    ¬ Matrix.trace (InstrumentTrees.branch InstrumentBranchObservability.computationalTree
      ⟨(0 : Qubit),()⟩ WitnessModel.coherent) = 4 := by
  rw [InstrumentBranchObservability.computational_selected_trace]
  norm_num

theorem hadamard_not_restricted :
    ¬ InstrumentBranchObservability.NonRecombining InstrumentBranchObservability.hTree :=
  block_adaptive_invariant.2.2.2.1

end SixBirdsQGGR.Process.OriginalFutureLanding.Controls
