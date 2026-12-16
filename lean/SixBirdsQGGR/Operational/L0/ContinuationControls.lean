import SixBirdsQGGR.Operational.L0.ContinuationAssembly

/-! Actual recombination control: current identity-lab flag readouts can agree
while a lawful subsequent recombination separates them. This prevents an
incorrect invariant/fixed-order extension of the nominal parent claim. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.History.ContinuationReadouts
open Process InstrumentTrees Experiments Experiments.Physical

theorem empty_total_choi : (∑ w : TrustedLab.Outcomes [],TrustedLab.wordChoi [] w) = identityChoi := by
  classical
  ext x y
  simp only [Matrix.sum_apply]
  change (∑ w : Unit,TrustedLab.wordChoi [] w x y) = identityChoi x y
  rw [Fintype.sum_unique]
  exact congrArg (fun M : Choi => M x y) History.Output.identity_choi.symm

theorem geometry_identity_flag (s : State) (c : Qubit) :
    geometry s c = (bornFinal identityChoi identityChoi (sectorEffect c) (Physical.matrix s)).re := by
  rw [geometry,normalizer_return,process_normalizer_formula,empty_total_choi]

theorem current_geometry_agrees : geometry (state coherentPublic) = geometry (state classicalPublic) := by
  have hq : Nominal.dephasePhysical (state coherentPublic) = state classicalPublic := by
    apply Physical.matrix_injective
    rw [Nominal.dephase_physical_matrix,Physical.matrix_state,Physical.matrix_state,
      coherent_public_raw,classical_public_raw]
    rfl
  have h := geometry_dephase (state coherentPublic)
  rw [hq] at h
  exact h.symm

theorem recombination_geometry_gap :
    geometry (advance (state coherentPublic) InstrumentBranchObservability.hTree InstrumentBranchObservability.hLeaf) 0 -
      geometry (advance (state classicalPublic) InstrumentBranchObservability.hTree InstrumentBranchObservability.hLeaf) 0 = 1/2 := by
  simp only [geometry_identity_flag,advance_return]
  exact physical_future_gap

theorem recombined_geometry_not_current_parent_factor :
    ¬ Packages.FactorsOnImage geometry (fun s =>
      geometry (advance s InstrumentBranchObservability.hTree InstrumentBranchObservability.hLeaf) 0) := by
  apply (Packages.not_factorsOnImage_iff_split _ _).mpr
  refine ⟨state coherentPublic,state classicalPublic,current_geometry_agrees,?_⟩
  intro h
  have hg := recombination_geometry_gap
  dsimp only at h
  rw [h,sub_self] at hg
  norm_num at hg

end SixBirdsQGGR.Operational.History.ContinuationReadouts
