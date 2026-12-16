import SixBirdsQGGR.Operational.HistoryLabProtocols

/-! The state quotient uses every word/outcome of the declared complete trusted
alphabet. Its equivalence with the earlier filter quotient and its density
representation are proved after that native definition. -/
noncomputable section
open scoped Kronecker
namespace SixBirdsQGGR.Operational.History
open Process TrustedLab Wiring

def canonicalPreparationBehaviour : Setoid CauchyPreparation where
  r p q := Protocols.Equivalent (evaluateLimit p) (evaluateLimit q)
  iseqv := ⟨fun _ _ _ _ _ _ _ _ _ => rfl,
    fun h P Q w v r f z o => (h P Q w v r f z o).symm,
    fun h g P Q w v r f z o => (h P Q w v r f z o).trans (g P Q w v r f z o)⟩

abbrev CanonicalState := Quotient canonicalPreparationBehaviour

theorem canonical_preparation_equivalence (p q : CauchyPreparation) :
    canonicalPreparationBehaviour.r p q ↔ preparationBehaviour.r p q := by
  constructor
  · intro h
    have he := (Protocols.equivalent_iff_eq _ _ (evaluate_limit_normalized p)
      (evaluate_limit_normalized q)).mp h
    intro P w o
    exact congrArg (fun s => History.probability s P w o) he
  · intro h
    exact (Protocols.equivalent_iff_eq _ _ (evaluate_limit_normalized p)
      (evaluate_limit_normalized q)).mpr (behaviour_faithful _ _ h)

def canonicalStateEquiv : CanonicalState ≃ PreparedState where
  toFun := Quotient.map id (fun p q h => (canonical_preparation_equivalence p q).mp h)
  invFun := Quotient.map id (fun p q h => (canonical_preparation_equivalence p q).mpr h)
  left_inv := by intro s; induction s using Quotient.inductionOn with | h p => rfl
  right_inv := by intro s; induction s using Quotient.inductionOn with | h p => rfl

def canonicalNative (s : CanonicalState) : Data := nativeState (canonicalStateEquiv s)

def canonicalProbability (s : CanonicalState) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) (r : Protocols.TargetSetting) (f : Qubit)
    (z : Reading) (o : Qubit) : ℝ := by
  refine Quotient.lift
    (fun p => Protocols.probability (evaluateLimit p) WitnessModel.target P Q w v r f z o) ?_ s
  intro p q h
  exact h P Q w v r f z o

theorem canonical_probability_return (s : CanonicalState) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) (r : Protocols.TargetSetting) (f : Qubit)
    (z : Reading) (o : Qubit) :
    canonicalProbability s P Q w v r f z o =
      Protocols.probability (canonicalNative s) WitnessModel.target P Q w v r f z o := by
  induction s using Quotient.inductionOn with | h p => rfl

theorem canonical_native_positive (s : CanonicalState) : Positive (canonicalNative s) :=
  native_state_positive _

theorem canonical_native_normalized (s : CanonicalState) : Normalized (canonicalNative s) :=
  native_state_normalized _

theorem canonical_native_injective : Function.Injective canonicalNative :=
  native_state_injective.comp canonicalStateEquiv.injective

theorem canonical_behaviour_faithful (s t : CanonicalState) :
    (∀ P Q w v r f z o, canonicalProbability s P Q w v r f z o =
      canonicalProbability t P Q w v r f z o) ↔ s=t := by
  constructor
  · intro h
    apply canonical_native_injective
    apply (Protocols.equivalent_iff_eq _ _ (canonical_native_normalized s)
      (canonical_native_normalized t)).mp
    intro P Q w v r f z o
    simpa only [canonical_probability_return] using h P Q w v r f z o
  · rintro rfl P Q w v r f z o
    rfl

theorem canonical_preparation_exact_range (s : Data) :
    (∃ p : CauchyPreparation, evaluateLimit p=s) ↔ Protocols.WordPositive s ∧ Normalized s := by
  rw [completed_preparation_exact_range,Protocols.word_positive_iff]

def canonicalGeometryRepresentation (s : CanonicalState) : Density Qubit :=
  geometryRepresentation (canonicalStateEquiv s)

theorem canonical_geometry_injective : Function.Injective canonicalGeometryRepresentation :=
  geometry_representation_injective.comp canonicalStateEquiv.injective

theorem canonical_geometry_surjective : Function.Surjective canonicalGeometryRepresentation :=
  geometry_representation_surjective.comp canonicalStateEquiv.surjective

theorem canonical_born_return (s : CanonicalState) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) (r : Protocols.TargetSetting) (f : Qubit)
    (z : Reading) (o : Qubit) :
    (canonicalProbability s P Q w v r f z o : ℂ) =
      bornFinal (wordChoi P w) (wordChoi Q v) (Protocols.targetEffect r f ⊗ₖ readingEffect z o)
        (switch WitnessModel.target (canonicalGeometryRepresentation s).matrix) := by
  rw [canonical_probability_return]
  exact Protocols.probability_born_return (canonicalNative s) (canonical_native_positive s)
    WitnessModel.target P Q w v r f z o

theorem canonical_limit_probability (p : CauchyPreparation) (ψ : Qubit → ℂ)
    (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q) (r : Protocols.TargetSetting)
    (f : Qubit) (z : Reading) (o : Qubit) :
    Filter.Tendsto (fun n => Protocols.probability (evaluate (p.code n)) ψ P Q w v r f z o)
      Filter.atTop (nhds (Protocols.probability (evaluateLimit p) ψ P Q w v r f z o)) :=
  ((Protocols.probability_continuous ψ P Q w v r f z o).tendsto _).comp (evaluate_limit_tendsto p)

end SixBirdsQGGR.Operational.History
