import SixBirdsQGGR.Operational.L0.ExportedPositive
import SixBirdsQGGR.Operational.L0.ExportedPrograms

/-! The declared old canonical tests are retained when actual exported-memory
program tests are added. Expanded positivity recovers exactly the same native
cone; no new spin-factor axiom or represented-image admission test is added.
The Cauchy preparation calculus is unchanged, including its boundary sources. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.History.ExportedMemory
open Process
universe u

def ProgramPositive (s : Data) : Prop :=
  ∀ (A B : LocalMemory.Alphabet) (i : Fin A.states) (j : Fin B.states)
    (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U)
    (γ : Type u) [Fintype γ]
    (ψ : Qubit → ℂ)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)),
    σ.PosSemidef → (LocalMemory.Exported.output s ψ T U l m σ).PosSemidef

def ExpandedPositive (s : Data) : Prop := Protocols.WordPositive s ∧ ProgramPositive.{u} s

theorem positive_programs (s : Data) (hs : Positive s) : ProgramPositive.{u} s := by
  intro A B i j T U l m γ _ ψ σ hσ
  exact family_positive s hs ψ _ _ σ hσ

theorem expanded_positive_iff (s : Data) : ExpandedPositive.{u} s ↔ Positive s := by
  constructor
  · intro h
    exact (Protocols.word_positive_iff s).mp h.1
  · intro hs
    exact ⟨(Protocols.word_positive_iff s).mpr hs,positive_programs s hs⟩

theorem expanded_preparation_exact_range (s : Data) :
    (∃ p : CauchyPreparation, evaluateLimit p = s) ↔
      ExpandedPositive.{u} s ∧ History.Normalized s := by
  rw [expanded_positive_iff,completed_preparation_exact_range]

/-- The same actual normalized preparation reaches every density point;
exporting memory does not turn a boundary source into an invalid procedure. -/
theorem every_density_still_prepared (ρ : Density Qubit) :
    ∃ p : CauchyPreparation, matrix (evaluateLimit p) = ρ.matrix ∧
      ExpandedPositive.{u} (evaluateLimit p) ∧ History.Normalized (evaluateLimit p) := by
  obtain ⟨p,hp⟩ := completed_preparation_density_return ρ
  exact ⟨p,hp,(expanded_positive_iff _).mpr (evaluate_limit_positive p),evaluate_limit_normalized p⟩

def ExpandedEquivalent (p q : CauchyPreparation) : Prop :=
  canonicalPreparationBehaviour.r p q ∧
  ∀ (A B : LocalMemory.Alphabet) (i : Fin A.states) (j : Fin B.states)
    (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U)
    (γ : Type u) [Fintype γ] (ψ : Qubit → ℂ)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)),
    LocalMemory.Exported.output (evaluateLimit p) ψ T U l m σ =
      LocalMemory.Exported.output (evaluateLimit q) ψ T U l m σ

theorem expanded_equivalent_iff (p q : CauchyPreparation) :
    ExpandedEquivalent.{u} p q ↔ canonicalPreparationBehaviour.r p q := by
  constructor
  · exact And.left
  · intro hpq
    refine ⟨hpq,?_⟩
    have h := (Protocols.equivalent_iff_eq _ _ (evaluate_limit_normalized p)
      (evaluate_limit_normalized q)).mp hpq
    intro A B i j T U l m γ _ ψ σ
    rw [h]

theorem expanded_equivalent_iff_native (p q : CauchyPreparation) :
    ExpandedEquivalent.{u} p q ↔ evaluateLimit p = evaluateLimit q := by
  rw [expanded_equivalent_iff]
  exact Protocols.equivalent_iff_eq _ _ (evaluate_limit_normalized p) (evaluate_limit_normalized q)

/-- Full program matrices add no distinctions invisible to the old complete
canonical protocol tests. This is a same-domain behavior theorem, not a choice
of a section of a lossy readout. -/
theorem canonical_all_program_faithfulness (s t : CanonicalState) :
    (∀ P Q w v r f z o, canonicalProbability s P Q w v r f z o =
      canonicalProbability t P Q w v r f z o) ↔
      s = t ∧
      ∀ (A B : LocalMemory.Alphabet) (i : Fin A.states) (j : Fin B.states)
        (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
        (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U)
        (γ : Type u) [Fintype γ] (ψ : Qubit → ℂ)
        (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)),
        LocalMemory.Exported.output (canonicalNative s) ψ T U l m σ =
          LocalMemory.Exported.output (canonicalNative t) ψ T U l m σ := by
  rw [canonical_behaviour_faithful]
  constructor
  · rintro rfl
    exact ⟨rfl,by intros; rfl⟩
  · exact And.left

end SixBirdsQGGR.Operational.History.ExportedMemory
