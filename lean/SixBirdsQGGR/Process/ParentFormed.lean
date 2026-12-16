import SixBirdsQGGR.Process.Parents
import SixBirdsQGGR.Process.ConditionalBorn

/-! Designated parent-formed states are actual canonical preparation families,
not arbitrary fixed points inferred only from idempotence. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Parents

def geometryFormed : Set Nominal := Set.range (fun d : Data => (geometryReset d).point)
def quantumFormed : Set Nominal := Set.range (fun ψ : {ψ : Qubit → ℂ // Normalized ψ} =>
  (halfData ψ.val ψ.property).point)

theorem geometry_canonical_fixed (d : Data) :
    geometrySection.reconstruct (geometryReset d).point = (geometryReset d).point := by
  apply Subtype.ext
  rw [Packages.ReachedSection.reconstruct, geometry_section_matrix]
  change switch (basisTarget 0) _ = switch (basisTarget 0) (diagonalControl d.control.matrix)
  congr 1
  ext c e
  simp only [diagonalControl, Matrix.diagonal_apply]
  split_ifs
  · rw [qG_point]
    simp [geometryReset, diagonalDensity, diagonalControl]
  · rfl

theorem quantum_canonical_fixed (ψ : Qubit → ℂ) (hψ : Normalized ψ) :
    quantumSection.reconstruct (halfData ψ hψ).point = (halfData ψ hψ).point := by
  apply Subtype.ext
  rw [Packages.ReachedSection.reconstruct, quantum_section_matrix]
  simp only [qQ_point]
  exact (halfData_matrix ψ hψ).symm

theorem geometry_formed_fixed :
    ∀ W ∈ geometryFormed, geometrySection.reconstruct W = W := by
  rintro W ⟨d, rfl⟩
  exact geometry_canonical_fixed d

theorem quantum_formed_fixed :
    ∀ W ∈ quantumFormed, quantumSection.reconstruct W = W := by
  rintro W ⟨ψ, rfl⟩
  exact quantum_canonical_fixed ψ.val ψ.property

theorem geometry_reconstruct_formed (W : Nominal) :
    geometrySection.reconstruct W ∈ geometryFormed := by
  exact ⟨_, rfl⟩

theorem quantum_reconstruct_formed (W : Nominal) :
    quantumSection.reconstruct W ∈ quantumFormed := by
  let a : Set.range qQ := ⟨qQ W, W, rfl⟩
  let d := sourceData (Classical.choose a.property)
  exact ⟨⟨d.target, d.normalized⟩, rfl⟩

theorem nominal_weights_strictly_positive (W : Nominal) (c : Qubit) : 0 < qG W c := by
  rw [qG, sourceData_matrix]
  rw [Data.matrix, sectorWeight_switch _ (sourceData W).normalized]
  exact (density_nonzero_iff_positive (sourceData W).control c).mp ((sourceData W).nonzero c)

/-- The represented sibling-closure return, using the same source and actual
canonical formed preparations for both parents. Full package laws are separate. -/
theorem nominal_parent_closures :
    Packages.SiblingReadouts qQ qG ∧
    (∀ a : Set.range qQ, qQ (quantumSection.lift a) = a.val) ∧
    (∀ a : Set.range qG, qG (geometrySection.lift a) = a.val) ∧
    (∀ W ∈ quantumFormed, quantumSection.reconstruct W = W) ∧
    (∀ W ∈ geometryFormed, geometrySection.reconstruct W = W) :=
  ⟨nominal_parent_siblings, quantum_section_law, geometry_section_law,
    quantum_formed_fixed, geometry_formed_fixed⟩

end SixBirdsQGGR.Process.Parents
