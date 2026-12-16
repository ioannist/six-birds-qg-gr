import SixBirdsQGGR.Operational.HistoryPreparationSurjectivity

/-! Operational states of the completed native preparation calculus are
equivalence classes of procedures with identical finite-word behaviours.
The state quotient is defined before its density representation. This is the
explicit scalar-history/Cauchy construction, not the full canonical QG carrier. -/
noncomputable section
namespace SixBirdsQGGR.Operational.History
open Process TrustedFilter

def preparationBehaviour : Setoid CauchyPreparation where
  r p q := ∀ (P : List Symbol) (w : Outcomes P) (o : Fin 2),
    probability (evaluateLimit p) P w o = probability (evaluateLimit q) P w o
  iseqv := ⟨fun _ _ _ _ => rfl,fun h P w o => (h P w o).symm,
    fun h g P w o => (h P w o).trans (g P w o)⟩

abbrev PreparedState := Quotient preparationBehaviour

def nativeState : PreparedState → Data := Quotient.lift evaluateLimit
  (fun p q h => behaviour_faithful _ _ h)

def stateProbability (s : PreparedState) (P : List Symbol) (w : Outcomes P) (o : Fin 2) : ℝ := by
  refine Quotient.lift (fun p => probability (evaluateLimit p) P w o) ?_ s
  intro p q h
  change preparationBehaviour.r p q at h
  exact h P w o

theorem native_state_positive (s : PreparedState) : Positive (nativeState s) := by
  induction s using Quotient.inductionOn with
  | h p => exact evaluate_limit_positive p

theorem native_state_normalized (s : PreparedState) : Normalized (nativeState s) := by
  induction s using Quotient.inductionOn with
  | h p => exact evaluate_limit_normalized p

theorem state_probability_return (s : PreparedState) (P : List Symbol) (w : Outcomes P) (o : Fin 2) :
    stateProbability s P w o = probability (nativeState s) P w o := by
  induction s using Quotient.inductionOn with
  | h p => rfl

theorem native_state_injective : Function.Injective nativeState := by
  intro s t h
  induction s using Quotient.inductionOn with
  | h p =>
    induction t using Quotient.inductionOn with
    | h q =>
      apply Quotient.sound
      intro P w o
      exact congrArg (fun x => probability x P w o) h

theorem native_state_exact_range (s : Data) :
    (∃ x : PreparedState, nativeState x = s) ↔ Positive s ∧ Normalized s := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨native_state_positive x,native_state_normalized x⟩
  · intro hs
    obtain ⟨p,hp⟩ := (completed_preparation_exact_range s).mpr hs
    exact ⟨Quotient.mk preparationBehaviour p,hp⟩

theorem state_behaviour_faithful (s t : PreparedState) :
    (∀ (P : List Symbol) (w : Outcomes P) (o : Fin 2),
      stateProbability s P w o = stateProbability t P w o) ↔ s=t := by
  constructor
  · intro h
    apply native_state_injective
    apply behaviour_faithful
    intro P w o
    simpa only [state_probability_return] using h P w o
  · rintro rfl P w o
    rfl

def geometryRepresentation (s : PreparedState) : Density Qubit :=
  recognizedDensity (nativeState s) (native_state_positive s) (native_state_normalized s)

theorem density_eq_of_matrix_eq (ρ σ : Density Qubit) (h : ρ.matrix = σ.matrix) : ρ=σ := by
  cases ρ
  cases σ
  cases h
  rfl

theorem geometry_representation_surjective : Function.Surjective geometryRepresentation := by
  intro ρ
  obtain ⟨p,hp⟩ := completed_preparation_density_return ρ
  refine ⟨Quotient.mk preparationBehaviour p,?_⟩
  apply density_eq_of_matrix_eq
  exact hp

theorem geometry_representation_injective : Function.Injective geometryRepresentation := by
  intro s t h
  apply native_state_injective
  apply matrix_injective
  exact congrArg Density.matrix h

theorem state_selected_born_return (s : PreparedState) (P : List Symbol) (w : Outcomes P) :
    (stateProbability s P w 0 : ℂ) = wordProbability P w 0
      (switch WitnessModel.target (geometryRepresentation s).matrix) := by
  rw [state_probability_return]
  exact selected_event_return _ P w

end SixBirdsQGGR.Operational.History
