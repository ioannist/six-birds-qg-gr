import SixBirdsQGGR.Join.Siblings

/-! The v2 L2 bridge. Arbitrary set carriers (hence all finite cases), all Boolean
observables on Q_U, or only q_U-descending observables on J. No protocol or region
family is needed for this abstract bridge. Physical retention/route/status premises
are not inferred from observation squares; see F51Structure and its controls. -/
noncomputable section
namespace SixBirdsQGGR.Packages
universe u v w x
variable {J : Type u} {U : Type v} {A : Type w} {B : Type x}

/-- Any semantic join supplies observation squares on the identity quotient.
This construction supplies no formedness, route, status, role or residual law. -/
theorem semantic_join_has_observation_squares (pA : J → A) (pB : J → B) :
    ∃ (qU : J → J) (πA : J → A) (πB : J → B),
      Function.Surjective qU ∧ (∀ j, πA (qU j) = pA j) ∧
        (∀ j, πB (qU j) = pB j) :=
  ⟨id, pA, pB, fun j => ⟨j,rfl⟩, fun _ => rfl, fun _ => rfl⟩

/-- Equality-indicator observable constructs the strict witness rather than assuming it. -/
theorem exists_boolean_split_of_not_injective {Y : Type*} (q : U → Y)
    (h : ¬ Function.Injective q) : ∃ f : U → Bool, SplitPair q f := by
  classical
  simp only [Function.Injective, not_forall] at h
  obtain ⟨u, v, heq, hne⟩ := h
  refine ⟨fun x => decide (x = u), u, v, heq, ?_⟩
  simp [Ne.symm hne]

theorem injective_iff_all_boolean_factor {Y : Type*} (q : U → Y) :
    Function.Injective q ↔ ∀ f : U → Bool, FactorsOnImage q f := by
  constructor
  · intro h f
    apply (factorsOnImage_iff_fiberConstant _ _).mpr
    exact fun u v heq => congrArg f (h heq)
  · intro h
    by_contra hn
    obtain ⟨f, hs⟩ := exists_boolean_split_of_not_injective q hn
    exact (factorsOnImage_iff_no_split q f).mp (h f) hs

/-- F51 pairing criterion with the observable quantifier on the parent quotient. -/
theorem pairing_injective_iff_boolean_factor (πA : U → A) (πB : U → B) :
    Function.Injective (pair πA πB) ↔
      ∀ f : U → Bool, FactorsOnImage (pair πA πB) f :=
  injective_iff_all_boolean_factor _

theorem noninjective_pairing_has_strict_boolean (πA : U → A) (πB : U → B)
    (h : ¬ Function.Injective (pair πA πB)) :
    ∃ f : U → Bool, StrictObservable πA πB f := by
  obtain ⟨f, hf⟩ := exists_boolean_split_of_not_injective (pair πA πB) h
  exact ⟨f, (strict_iff_pair_split _ _ _).mpr hf⟩

/-- All f∘q_U, not all observables of J. Surjectivity is essential for the reverse. -/
theorem pullback_factors_iff (qU : J → U) (hq : Function.Surjective qU)
    {Y X : Type*} (P : U → Y) (f : U → X) :
    FactorsOnImage (P ∘ qU) (f ∘ qU) ↔ FactorsOnImage P f := by
  rw [factorsOnImage_iff_fiberConstant, factorsOnImage_iff_fiberConstant]
  constructor
  · intro h u v heq
    obtain ⟨j, rfl⟩ := hq u
    obtain ⟨k, rfl⟩ := hq v
    exact h j k heq
  · intro h j k heq
    exact h (qU j) (qU k) heq

theorem pairing_injective_iff_descending_boolean_factor (qU : J → U)
    (hq : Function.Surjective qU) (πA : U → A) (πB : U → B) :
    Function.Injective (pair πA πB) ↔
      ∀ f : U → Bool, FactorsOnImage ((pair πA πB) ∘ qU) (f ∘ qU) := by
  rw [pairing_injective_iff_boolean_factor]
  exact forall_congr' (fun f => (pullback_factors_iff qU hq (pair πA πB) f).symm)

theorem split_pullback_iff (qU : J → U) (hq : Function.Surjective qU)
    {Y X : Type*} (P : U → Y) (f : U → X) :
    SplitPair (P ∘ qU) (f ∘ qU) ↔ SplitPair P f := by
  rw [← not_factorsOnImage_iff_split, ← not_factorsOnImage_iff_split,
    pullback_factors_iff qU hq P f]

theorem strict_pullback_iff (qU : J → U) (hq : Function.Surjective qU)
    (πA : U → A) (πB : U → B) {X : Type*} (f : U → X) :
    StrictObservable (πA ∘ qU) (πB ∘ qU) (f ∘ qU) ↔
      StrictObservable πA πB f := by
  rw [strict_iff_pair_split, strict_iff_pair_split]
  exact split_pullback_iff qU hq (pair πA πB) f

/-- The exact F51 kernel statement; both implications on original J are retained. -/
theorem pairing_injective_iff_exact_child_kernel (qU : J → U)
    (hq : Function.Surjective qU) (πA : U → A) (πB : U → B) :
    Function.Injective (pair πA πB) ↔
      ∀ j k, qU j = qU k ↔
        πA (qU j) = πA (qU k) ∧ πB (qU j) = πB (qU k) := by
  constructor
  · intro h j k
    constructor
    · intro he
      exact ⟨congrArg πA he, congrArg πB he⟩
    · rintro ⟨ha, hb⟩
      exact h (Prod.ext ha hb)
  · intro h u v he
    obtain ⟨j, rfl⟩ := hq u
    obtain ⟨k, rfl⟩ := hq v
    exact (h j k).mpr ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

end SixBirdsQGGR.Packages
