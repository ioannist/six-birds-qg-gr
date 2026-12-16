import SixBirdsQGGR.Operational.NominalParentRetention

/-! Boundary, target-phase and update controls on the actual native nominal
carrier. Nonselective computational dephasing is an actual finite instrument
channel and remains nominal. Hadamard recombination is lawful on physical
continuations but leaves the entire nominal seed family. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.Experiments.Physical.Nominal
open Process InstrumentTrees

def boundary (b : Qubit) : Carrier :=
  realize (Parents.basisTarget 0) (Parents.basisTarget_normalized 0) (sectorDensity b)

theorem boundary_geometry_zero : geometry (boundary 0) 1 = 0 := by
  apply Complex.ofReal_injective
  rw [show boundary 0 = realize (Parents.basisTarget 0) (Parents.basisTarget_normalized 0) (sectorDensity 0) from rfl,
    geometry_realize]
  simp [sectorDensity]

theorem boundary_geometry_one : geometry (boundary 0) 0 = 1 := by
  apply Complex.ofReal_injective
  rw [show boundary 0 = realize (Parents.basisTarget 0) (Parents.basisTarget_normalized 0) (sectorDensity 0) from rfl,
    geometry_realize]
  simp [sectorDensity]

theorem boundary_quantum_zero : ∀ P Q w v r o, quantum (boundary 0) 1 P Q w v r o = 0 :=
  quantum_zero _ _ boundary_geometry_zero

theorem boundary_outside_positive : ¬ ∀ c : Qubit, geometry (boundary 0) c ≠ 0 := by
  intro h
  exact h 1 boundary_geometry_zero

theorem boundary_quantum_matrix_zero : quantumMatrix (boundary 0) 1 = 0 := by
  apply conditionalComb_zero_weight
  rw [← geometry_return,boundary_geometry_zero]
  rfl

def uniformBoundary : PositiveCarrier :=
  positiveRealize (Parents.halfData (Parents.basisTarget 0) (Parents.basisTarget_normalized 0))

theorem boundary_quantum_reset_changes : quantum (boundary 0) ≠ quantum uniformBoundary.val := by
  intro h
  have he := congrArg (fun f => Matrix.trace (f 1)) ((quantum_eq_iff _ _).mp h)
  have hu : quantumMatrix uniformBoundary.val 1 = branch (Parents.basisTarget 0) 1 := by
    change conditionalComb (matrix (realize _ _ _).val) 1 = _
    rw [realize_matrix]
    exact conditionalComb_switch_nonzero _ (Parents.basisTarget_normalized 0) _ 1
      ((Parents.halfData _ (Parents.basisTarget_normalized 0)).nonzero 1)
  dsimp only at he
  rw [boundary_quantum_matrix_zero,hu,Matrix.trace_zero,branch_trace _ (Parents.basisTarget_normalized 0)] at he
  norm_num at he

theorem normalized_neg (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ) : Process.Normalized (-ψ) := by
  simpa [Process.Normalized,Pi.neg_apply] using hψ

theorem switch_neg_target (ψ : Qubit → ℂ) (ρ : CMatrix Qubit Qubit) : switch (-ψ) ρ = switch ψ ρ := by
  have hg : gamma (-ψ) = -gamma ψ := by
    ext i c
    simp only [gamma,Pi.neg_apply,Matrix.neg_apply]
    split_ifs <;> simp
  simp [switch,hg]

theorem target_sign_same_state (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ) (ρ : Density Qubit) :
    realize (-ψ) (normalized_neg ψ hψ) ρ = realize ψ hψ ρ := by
  apply represent_injective
  apply Subtype.ext
  exact (realize_matrix _ _ _).trans ((switch_neg_target ψ ρ.matrix).trans (realize_matrix ψ hψ ρ).symm)

theorem target_parameter_not_injective :
    ∃ p q : Preparation, p.target ≠ q.target ∧ prepare p = prepare q := by
  let ψ := Parents.basisTarget 0
  let hψ := Parents.basisTarget_normalized 0
  refine ⟨Preparation.ofDensity WitnessModel.control (-ψ) (normalized_neg ψ hψ),
    Preparation.ofDensity WitnessModel.control ψ hψ,?_,target_sign_same_state ψ hψ _⟩
  intro h
  have he := congrFun h 0
  norm_num [Preparation.ofDensity,ψ,Parents.basisTarget] at he

def dephaseNominal (n : Carrier) : Carrier :=
  realize (source n).target (source n).normalized (diagonalDensity (source n).control)

theorem dephase_nominal_matrix (n : Carrier) :
    matrix (dephaseNominal n).val = dephase (matrix n.val) := by
  rw [dephaseNominal,realize_matrix,← source_matrix,Preparation.seed,dephase_switch]
  rfl

theorem geometry_dephase (n : Carrier) : geometry (dephaseNominal n) = geometry n := by
  funext c
  apply Complex.ofReal_injective
  rw [geometry_return,geometry_return,dephase_nominal_matrix,sectorWeight,sectorWeight,
    Recombination.sector_block_dephase]

theorem quantum_dephase (n : Carrier) : quantum (dephaseNominal n) = quantum n := by
  apply (quantum_eq_iff _ _).mpr
  funext c
  simp only [quantumMatrix,conditionalComb,dephase_nominal_matrix,sectorWeight,
    Recombination.sector_block_dephase]

theorem dephase_nominal_idempotent (n : Carrier) : dephaseNominal (dephaseNominal n) = dephaseNominal n := by
  apply represent_injective
  apply Subtype.ext
  rw [represent_matrix,represent_matrix,dephase_nominal_matrix,dephase_nominal_matrix]
  exact dephase_idempotent _

theorem channel_protocol_branch (C : KrausChannel Final) (W : CMatrix Wire Wire) :
    InstrumentTrees.branch (channelProtocol C) ⟨(0 : Fin 1),()⟩ W = FinalOperations.apply C.operator W := by
  change InstrumentTrees.branch (.step (oneReport C) (fun _ => .stop)) ⟨(0 : Fin 1),()⟩ W = _
  rw [branch_step,branch_stop]
  rfl

theorem instrument_channel_apply (I : FinalOperations.Instrument) (W : CMatrix Wire Wire) :
    FinalOperations.apply I.channel.operator W = I.total W := by
  ext i j
  change krausMap I.channel.operator (FinalOperations.block W (labIndex i) (labIndex j))
    (finalIndex i) (finalIndex j) = _
  rw [FinalOperations.Instrument.channel,KrausChannel.ofFamily_krausMap]
  rfl

def dephasePhysical (s : State) : State :=
  advance s (channelProtocol FinalOperations.computationalInstrument.channel) ⟨(0 : Fin 1),()⟩

theorem dephase_physical_matrix (s : State) : matrix (dephasePhysical s) = dephase (matrix s) := by
  rw [dephasePhysical,advance_return,channel_protocol_branch,instrument_channel_apply,
    FinalOperations.computational_total]

theorem dephase_native_square (n : Carrier) : (dephaseNominal n).val = dephasePhysical n.val := by
  apply matrix_injective
  rw [dephase_nominal_matrix,dephase_physical_matrix]

theorem recombination_outside_nominal :
    ¬ ∃ p : Preparation, prepared p = advance (prepared coherentPreparation)
      InstrumentBranchObservability.hTree InstrumentBranchObservability.hLeaf := by
  rw [initial_range_iff,advance_return,prepared_matrix]
  have hs : coherentPreparation.seed = WitnessModel.coherent := by
    simpa only [coherentExperiment,initial_process] using coherent_process
  rw [hs,InstrumentBranchObservability.h_leaf_return]
  rintro ⟨ψ,hψ,ρ,he⟩
  exact Recombination.nominal_family_not_closed ⟨ψ,ρ.matrix,he⟩

end SixBirdsQGGR.Operational.Experiments.Physical.Nominal
