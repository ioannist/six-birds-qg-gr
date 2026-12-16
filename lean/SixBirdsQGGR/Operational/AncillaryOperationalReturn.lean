import SixBirdsQGGR.Operational.HistoryAncillaryTrees
import SixBirdsQGGR.Process.AncillaryControls

/-! Return of the native ancillary tester to actual prepared public histories
and their physical quotient. Seven explicit normalized replacement equations
hold on the independently routed coefficient array and complete tree totals.
This is a constructed-carrier return, not full continuation-image recognition
or a compiler for arbitrary multi-use coupled-memory local programs. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.History.Ancillary
open Process InstrumentTrees Experiments

theorem native_higher_order (s : Data) (ψ : Qubit → ℂ) :
    projectorA (coefficient s ψ) = coefficient s ψ ∧
    projectorB (coefficient s ψ) = coefficient s ψ ∧
    projectorF (coefficient s ψ) = coefficient s ψ ∧
    projectorAB (coefficient s ψ) = coefficient s ψ ∧
    projectorAF (coefficient s ψ) = coefficient s ψ ∧
    projectorBF (coefficient s ψ) = coefficient s ψ ∧
    projectorABF (coefficient s ψ) = coefficient s ψ := by
  rw [coefficient_return]
  exact switch_full_constraints ψ (matrix s)

theorem total_higher_order (s : Data) (ψ : Qubit → ℂ) (T : Protocol) :
    FullConstraints (totalKernel s ψ T) := by
  rw [total_kernel_return]
  exact FinalOperations.apply_full_constraints _ (InstrumentTrees.family_complete T) _
    (switch_full_constraints ψ (matrix s))

theorem native_trace (s : Data) (hs : Positive s) (hn : History.Normalized s)
    (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ) : Matrix.trace (coefficient s ψ) = 4 := by
  rw [coefficient_return]
  exact switch_trace ψ hψ (recognizedDensity s hs hn)

def publicResponse {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (x : PublicState) (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) : ℂ :=
  leafResponse x.experiment.preparation.data x.experiment.preparation.target
    x.experiment.schedule.final x.report M N E σ

theorem public_response_return {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (x : PublicState) (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    publicResponse x M N E σ = outcomeProbability M N E σ x.raw :=
  leaf_response_return _ _ _ _ M N E σ

theorem public_response_nonnegative {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (x : PublicState) (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ))
    (hM : M.PosSemidef) (hN : N.PosSemidef) (hE : E.PosSemidef) (hσ : σ.PosSemidef) :
    0 ≤ publicResponse x M N E σ :=
  leaf_response_nonnegative _ (canonical_native_positive x.experiment.preparation.geometry) _ _ _ M N E σ hM hN hE hσ

theorem physical_response_constant {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (x y : PublicState) (h : Physical.Equivalent x y)
    (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    publicResponse x M N E σ = publicResponse y M N E σ := by
  rw [public_response_return,public_response_return,(Physical.equivalent_iff_raw x y).mp h]

def physicalResponse {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (s : Physical.State) (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) : ℂ :=
  Quotient.lift (fun x => publicResponse x M N E σ)
    (fun x y h => physical_response_constant x y h M N E σ) s

theorem physical_response_state {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (x : PublicState) (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    physicalResponse (Physical.state x) M N E σ = publicResponse x M N E σ := rfl

theorem physical_response_return {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (s : Physical.State) (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    physicalResponse s M N E σ = outcomeProbability M N E σ (Physical.matrix s) := by
  induction s using Quotient.inductionOn with | h x => exact public_response_return x M N E σ

theorem physical_advance_return {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (s : Physical.State) (T : Protocol) (l : Leaves T)
    (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    physicalResponse (Physical.advance s T l) M N E σ =
      outcomeProbability M N E σ (InstrumentTrees.branch T l (Physical.matrix s)) := by
  rw [physical_response_return,Physical.advance_return]

theorem prepared_tree_normalized {α β γ A B C : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ] [Fintype A] [Fintype B] [Fintype C]
    (p : Experiments.Preparation) (T : Protocol) (σ : Density ((α × β) × γ))
    (M : A → AncChoi α) (N : B → AncChoi β) (E : C → CMatrix (γ × Final) (γ × Final))
    (hpM : ∀ a, (M a).PosSemidef) (hpN : ∀ b, (N b).PosSemidef) (hpE : ∀ c, (E c).PosSemidef)
    (hM : AncTP (∑ a, M a)) (hN : AncTP (∑ b, N b)) (hE : ∑ c, E c = 1) :
    (∑ a, ∑ b, ∑ c, ∑ l : Leaves T,
      leafResponse p.data p.target T l (M a) (N b) (E c) σ.matrix) = 1 :=
  tree_normalized p.data (canonical_native_positive p.geometry) (canonical_native_normalized p.geometry)
    p.target p.normalized T σ M N E hpM hpN hpE hM hN hE

def controlData : Data := fromMatrix Controls.coherentControl.matrix

theorem control_data_matrix : matrix controlData = Controls.coherentControl.matrix :=
  matrix_from_hermitian _ Controls.coherentControl.positive.isHermitian

theorem native_shared_coupled_one :
    response controlData Controls.complexTarget Controls.coupledChoi Controls.coupledChoi 1 Controls.sharedGHZ.matrix = 1 := by
  rw [response_return,control_data_matrix]
  exact Controls.shared_coupled_normalization

theorem native_negative_effect :
    response controlData Controls.complexTarget Controls.coupledChoi Controls.coupledChoi
      ((-1 : ℂ) • 1) Controls.sharedGHZ.matrix = -1 := by
  rw [response_return,control_data_matrix]
  exact Controls.final_positivity_is_required

theorem native_incomplete_effect :
    response controlData Controls.complexTarget Controls.coupledChoi Controls.coupledChoi
      ((2 : ℂ) • 1) Controls.sharedGHZ.matrix = 2 := by
  rw [response_return,control_data_matrix]
  exact Controls.final_completeness_is_required

def witnessData : Data := fromMatrix WitnessModel.control.matrix

theorem witness_data_matrix : matrix witnessData = WitnessModel.control.matrix :=
  matrix_from_hermitian _ WitnessModel.control.positive.isHermitian

theorem selected_native_trace_two :
    Matrix.trace (leafKernel witnessData WitnessModel.target
      InstrumentBranchObservability.computationalTree ⟨(0 : Qubit),()⟩) = 2 := by
  rw [leaf_kernel_return,witness_data_matrix]
  exact InstrumentBranchObservability.computational_selected_trace

theorem selected_native_not_normalized :
    ¬ ProjectorValid (leafKernel witnessData WitnessModel.target
      InstrumentBranchObservability.computationalTree ⟨(0 : Qubit),()⟩) := by
  intro h
  have ht := h.2.1
  rw [selected_native_trace_two] at ht
  norm_num at ht

end SixBirdsQGGR.Operational.History.Ancillary
