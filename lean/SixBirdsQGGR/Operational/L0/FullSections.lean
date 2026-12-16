import SixBirdsQGGR.Operational.L0.SupportDensity

/-! Actual full-boundary canonical parent preparations and reached sections.
The quantum preparation normalizes only active support. The geometry preparation
uses a fixed target and actual diagonal weights. No Cartesian source law is
assumed or inferred outside the original positive strict regime. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.History.FullParentSections
open Process Packages Experiments Experiments.Physical Experiments.Physical.Nominal

def quantumReset (n : Carrier) : Carrier :=
  realize (source n).target (source n).normalized (supportDensity (source n).control)

def geometryReset (n : Carrier) : Carrier :=
  realize (Parents.basisTarget 0) (Parents.basisTarget_normalized 0) (diagonalDensity (source n).control)

theorem quantum_reset_prepared (n : Carrier) :
    (quantumReset n).val = state (initialPublic (Preparation.ofDensity
      (supportDensity (source n).control) (source n).target (source n).normalized)) := rfl

theorem geometry_reset_prepared (n : Carrier) :
    (geometryReset n).val = state (initialPublic (Preparation.ofDensity
      (diagonalDensity (source n).control) (Parents.basisTarget 0) (Parents.basisTarget_normalized 0))) := rfl

theorem quantum_reset_retains (n : Carrier) : quantum (quantumReset n) = quantum n := by
  apply (quantum_eq_iff _ _).mpr
  funext c
  rw [quantumMatrix,quantumReset,realize_matrix,quantumMatrix,← source_matrix n,Preparation.seed]
  exact support_conditional_return _ (source n).normalized _ c

theorem geometry_reset_retains (n : Carrier) : geometry (geometryReset n) = geometry n := by
  funext c
  apply Complex.ofReal_injective
  rw [geometryReset,geometry_realize,geometry_source]
  simp [diagonalDensity,diagonalControl]

theorem quantum_reset_formula (n : Carrier) :
    Physical.matrix (quantumReset n).val = supportQuantumMatrix (quantumMatrix n) := by
  rw [quantumReset,realize_matrix,support_switch_formula _ (source n).normalized]
  congr 1
  funext c
  rw [quantumMatrix,← source_matrix n]
  rfl

theorem geometry_reset_formula (n : Carrier) :
    Physical.matrix (geometryReset n).val = switch (Parents.basisTarget 0)
      (Matrix.diagonal (fun c => (geometry n c : ℂ))) := by
  rw [geometryReset,realize_matrix]
  congr 1
  ext c d
  by_cases h : c=d
  · subst d
    simp only [diagonalDensity,diagonalControl,Matrix.diagonal_apply_eq]
    exact (geometry_source n c).symm
  · simp [diagonalDensity,diagonalControl,Matrix.diagonal_apply,h]

theorem quantum_reset_fiber (n m : Carrier) (h : quantum n = quantum m) : quantumReset n = quantumReset m := by
  apply Subtype.ext
  apply Physical.matrix_injective
  rw [quantum_reset_formula,quantum_reset_formula,(quantum_eq_iff n m).mp h]

theorem geometry_reset_fiber (n m : Carrier) (h : geometry n = geometry m) : geometryReset n = geometryReset m := by
  apply Subtype.ext
  apply Physical.matrix_injective
  rw [geometry_reset_formula,geometry_reset_formula,h]

def quantumSection : ReachedSection quantum where
  lift a := quantumReset (Classical.choose a.property)
  section_law a := (quantum_reset_retains _).trans (Classical.choose_spec a.property)

def geometrySection : ReachedSection geometry where
  lift a := geometryReset (Classical.choose a.property)
  section_law a := (geometry_reset_retains _).trans (Classical.choose_spec a.property)

theorem quantum_reconstruct (n : Carrier) : quantumSection.reconstruct n = quantumReset n :=
  quantum_reset_fiber _ n (Classical.choose_spec (show quantum n ∈ Set.range quantum from ⟨n,rfl⟩))

theorem geometry_reconstruct (n : Carrier) : geometrySection.reconstruct n = geometryReset n :=
  geometry_reset_fiber _ n (Classical.choose_spec (show geometry n ∈ Set.range geometry from ⟨n,rfl⟩))

def quantumFormed : Set Carrier := Set.range quantumReset

def geometryFormed : Set Carrier := Set.range geometryReset

theorem quantum_reset_idempotent (n : Carrier) : quantumReset (quantumReset n) = quantumReset n :=
  quantum_reset_fiber _ _ (quantum_reset_retains n)

theorem geometry_reset_idempotent (n : Carrier) : geometryReset (geometryReset n) = geometryReset n :=
  geometry_reset_fiber _ _ (geometry_reset_retains n)

theorem quantum_formed_fixed (n : Carrier) (h : n ∈ quantumFormed) : quantumSection.reconstruct n = n := by
  obtain ⟨m,rfl⟩ := h
  rw [quantum_reconstruct,quantum_reset_idempotent]

theorem geometry_formed_fixed (n : Carrier) (h : n ∈ geometryFormed) : geometrySection.reconstruct n = n := by
  obtain ⟨m,rfl⟩ := h
  rw [geometry_reconstruct,geometry_reset_idempotent]

theorem quantum_reconstruct_formed (n : Carrier) : quantumSection.reconstruct n ∈ quantumFormed := by
  rw [quantum_reconstruct]
  exact ⟨n,rfl⟩

theorem geometry_reconstruct_formed (n : Carrier) : geometrySection.reconstruct n ∈ geometryFormed := by
  rw [geometry_reconstruct]
  exact ⟨n,rfl⟩

def joinSection : ReachedSection represent where
  lift a := representationEquiv.symm a.val
  section_law a := representationEquiv.apply_symm_apply a.val

theorem join_reconstruct (n : Carrier) : joinSection.reconstruct n = n := representationEquiv.symm_apply_apply n

def joinFormed : Set Carrier := Set.univ

theorem join_formed_fixed (n : Carrier) (_ : n ∈ joinFormed) : joinSection.reconstruct n = n := join_reconstruct n

theorem full_nominal_parent_siblings : SiblingReadouts quantum geometry := by
  apply (siblings_iff_opposite_splits _ _).mpr
  constructor
  · obtain ⟨n,m,hq,hg⟩ := native_weight_split
    exact ⟨n.val,m.val,hq,hg⟩
  · obtain ⟨n,m,hg,hq⟩ := native_target_split
    exact ⟨n.val,m.val,hg,hq⟩

end SixBirdsQGGR.Operational.History.FullParentSections
