import SixBirdsQGGR.Join.F51Structure

/-! Constructed finite original-domain controls for v2 A0/L2. No quantum/geometry
recognition is inferred from these Boolean models. All claim/residual carriers in
F51 controls are Bool (inhabited); negative controls change actual maps/predicates. -/
noncomputable section
namespace SixBirdsQGGR.Packages.Controls

abbrev Cube := Bool × Bool × Bool

def left (j : Cube) : Bool := j.1
def right (j : Cube) : Bool := j.2.1
def hidden (j : Cube) : Bool := j.2.2

theorem cube_siblings : SiblingReadouts left right := by
  apply (siblings_iff_opposite_splits _ _).mpr
  exact ⟨⟨(false,false,false),(false,true,false),rfl,by decide⟩,
    ⟨(false,false,false),(true,false,false),rfl,by decide⟩⟩

theorem cube_strict : StrictObservable left right hidden := by
  exact (strict_iff_pair_split _ _ _).mpr
    ⟨(false,false,false),(false,false,true),rfl,by decide⟩

theorem cube_named_refinement_nonfactor :
    ¬ FactorsOnImage (pair left right) hidden := cube_strict.2.2

theorem cube_not_scheduling_only : ¬ FactorsOnImage (fun _ : Cube => ()) hidden := by
  exact (not_factorsOnImage_iff_split _ _).mpr
    ⟨(false,false,false),(false,false,true),rfl,by decide⟩

/-- Even a strict observable factors through the identity refinement. -/
theorem cube_identity_refinement_control :
    CommonRefinement left right id ∧ FactorsOnImage id hidden :=
  ⟨⟨pair left right,fun _ => rfl⟩,factorsOnImage_identity hidden⟩

def leftSection : ReachedSection left where
  lift a := (a.val,false,false)
  section_law _ := rfl

def rightSection : ReachedSection right where
  lift b := (false,b.val,false)
  section_law _ := rfl

def joinSection : ReachedSection (id : Cube → Cube) where
  lift r := r.val
  section_law _ := rfl

theorem cube_parent_retention (j : Cube) :
    left (joinSection.reconstruct j) = left j ∧
      right (joinSection.reconstruct j) = right j := ⟨rfl,rfl⟩

theorem cube_parent_formed (j : Cube) :
    leftSection.reconstruct j = j ↔ j.2.1 = false ∧ j.2.2 = false := by
  rcases j with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem cube_idempotence_not_all_fixed :
    (∀ j, leftSection.reconstruct (leftSection.reconstruct j) = leftSection.reconstruct j) ∧
      leftSection.reconstruct (false,true,true) ≠ (false,true,true) := by
  exact ⟨leftSection.reconstruct_idempotent,by decide⟩

theorem cube_static_reconstructions_commute (j : Cube) :
    leftSection.reconstruct (rightSection.reconstruct j) =
      rightSection.reconstruct (leftSection.reconstruct j) := rfl

/-- Two parent nonfactorizations alone do not imply strictness against the pair. -/
theorem xor_not_a_strict_join :
    (¬ FactorsOnImage (Prod.fst : Bool × Bool → Bool) (fun j => Bool.xor j.1 j.2)) ∧
    (¬ FactorsOnImage (Prod.snd : Bool × Bool → Bool) (fun j => Bool.xor j.1 j.2)) ∧
    FactorsOnImage (pair (Prod.fst : Bool × Bool → Bool) Prod.snd)
      (fun j => Bool.xor j.1 j.2) := by
  refine ⟨(not_factorsOnImage_iff_split _ _).mpr ?_,
    (not_factorsOnImage_iff_split _ _).mpr ?_,
    ⟨fun y => Bool.xor y.val.1 y.val.2,fun _ => rfl⟩⟩
  · exact ⟨(false,false),(false,true),rfl,by decide⟩
  · exact ⟨(false,false),(true,false),rfl,by decide⟩

/-- The proposal's original J={0,1}², q_U(a,b)=a counterexample. -/
def quotient (j : Bool × Bool) : Bool := j.1

def quotientPair (a : Bool) : Bool × Bool := (a,false)

theorem quotient_surjective : Function.Surjective quotient :=
  fun a => ⟨(a,false),rfl⟩

theorem quotient_pair_injective : Function.Injective quotientPair := by
  intro a b h
  exact congrArg Prod.fst h

theorem extra_original_distinction :
    ¬ FactorsOnImage (quotientPair ∘ quotient) (Prod.snd : Bool × Bool → Bool) := by
  exact (not_factorsOnImage_iff_split _ _).mpr
    ⟨(false,false),(false,true),rfl,by decide⟩

theorem quotient_all_descending_observables :
    ∀ f : Bool → Bool, FactorsOnImage (quotientPair ∘ quotient) (f ∘ quotient) :=
  (injective_iff_all_boolean_factor quotientPair).mp quotient_pair_injective |>
    fun h f => (pullback_factors_iff quotient quotient_surjective quotientPair f).mpr (h f)

theorem noninjective_quotient_pair_strict :
    StrictObservable (Prod.fst : Bool × Bool → Bool) (fun _ : Bool × Bool => false) Prod.snd := by
  exact (strict_iff_pair_split _ _ _).mpr
    ⟨(false,false),(false,true),rfl,by decide⟩

/-- Surjectivity cannot be dropped in the original-carrier reverse criterion. -/
theorem unreachable_quotient_control :
    (∀ f : Bool → Bool, FactorsOnImage
      ((fun _ : Bool => ()) ∘ (fun _ : Unit => false))
      (f ∘ (fun _ : Unit => false))) ∧
      ¬ Function.Injective (fun _ : Bool => ()) := by
  constructor
  · intro f
    exact ⟨fun _ => f false,fun _ => rfl⟩
  · intro h
    have : false = true := h (show (():Unit)=() from rfl)
    cases this

/-- Empty-image factors exist even though a total postprocessor Unit→Empty cannot. -/
theorem empty_image_not_global :
    FactorsOnImage (fun e : Empty => (Empty.elim e : Unit)) (fun e : Empty => e) ∧
      ¬ (∃ g : Unit → Empty, ∀ e : Empty, e = g (Empty.elim e)) := by
  constructor
  · exact ⟨fun a => Empty.elim (Classical.choose a.property),fun e => Empty.elim e⟩
  · rintro ⟨g,_⟩
    exact Empty.elim (g ())

abbrev BoolF51 := F51Data Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool

def identityF51 : BoolF51 where
  qU := id
  interpretA := id
  observeA := id
  interpretB := id
  observeB := id
  πA := id
  πB := id
  routeUA := id
  routeUB := id
  routeA := id
  routeB := id
  claimA := id
  claimB := id
  statusA := id
  statusB := id
  statusU := id
  translateA := id
  translateB := id
  parentFormed := ∀ b : Bool, id (id b) = id b
  rolePreserved := ∀ b : Bool, id b = b
  residualPasses := fun b => id b = b

theorem identity_f51_exact : identityF51.Exact := by
  repeat' constructor
  all_goals intro b; rfl

/-- Drop one actual route equation while keeping both observation squares. -/
def badRoute : BoolF51 := { identityF51 with routeUA := Bool.not }

theorem squares_do_not_supply_routes : badRoute.Squares ∧ ¬ badRoute.Routes := by
  constructor
  · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · intro h
    have he := h.1 false
    change true = false at he
    cases he

def badStatus : BoolF51 := { identityF51 with statusU := Bool.not }

theorem squares_do_not_supply_statuses : badStatus.Squares ∧ ¬ badStatus.Statuses := by
  constructor
  · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · intro h
    have he := h.1 false
    change true = false at he
    cases he

def badFormed : BoolF51 := { identityF51 with parentFormed := False }
def badRole : BoolF51 := { identityF51 with rolePreserved := False }
def badResidual : BoolF51 := { identityF51 with residualPasses := fun _ => False }

theorem remaining_f51_fields_independent :
    (badFormed.Squares ∧ ¬ badFormed.Exact) ∧
    (badRole.Squares ∧ ¬ badRole.Exact) ∧
    (badResidual.Squares ∧ ¬ badResidual.Exact) := by
  refine ⟨⟨⟨fun _ => rfl,fun _ => rfl⟩,fun h => h.2.1⟩,
    ⟨⟨fun _ => rfl,fun _ => rfl⟩,fun h => h.2.2.2.2.1⟩,
    ⟨⟨fun _ => rfl,fun _ => rfl⟩,fun h => h.2.2.2.2.2 false⟩⟩

theorem semantic_refinement_does_not_supply_exact_f51 :
    CommonRefinement (badRoute.observeA ∘ badRoute.interpretA)
      (badRoute.observeB ∘ badRoute.interpretB) badRoute.qU ∧ ¬ badRoute.Exact :=
  ⟨badRoute.commonRefinement_of_squares squares_do_not_supply_routes.1,
    fun h => squares_do_not_supply_routes.2 h.2.2.1⟩

end SixBirdsQGGR.Packages.Controls
