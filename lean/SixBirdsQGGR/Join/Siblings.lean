import Mathlib.Data.Set.Function
import Mathlib.Tactic

/-! Set-level v2 package foundations. All maps have one common source. Factorization
is on the reached image, including empty carriers/codomains. This module does not
postulate quantum, operational-cone or geometric lawfulness. Concrete applicability,
formed-object, protocol, provenance and budget proofs are separate obligations. -/
noncomputable section
namespace SixBirdsQGGR.Packages

universe u v w x
variable {J : Type u} {A : Type v} {B : Type w} {X : Type x}

def FactorsOnImage (q : J → A) (f : J → X) : Prop :=
  ∃ g : Set.range q → X, ∀ j, f j = g ⟨q j, j, rfl⟩

def FiberConstant (q : J → A) (f : J → X) : Prop :=
  ∀ j k, q j = q k → f j = f k

def SplitPair (q : J → A) (f : J → X) : Prop :=
  ∃ j k, q j = q k ∧ f j ≠ f k

theorem factorsOnImage_iff_fiberConstant (q : J → A) (f : J → X) :
    FactorsOnImage q f ↔ FiberConstant q f := by
  constructor
  · rintro ⟨g, hg⟩ j k h
    rw [hg j, hg k]
    exact congrArg g (Subtype.ext h)
  · intro h
    refine ⟨fun a => f (Classical.choose a.property), ?_⟩
    intro j
    exact h j _ (Classical.choose_spec (show q j ∈ Set.range q from ⟨j, rfl⟩)).symm

theorem not_factorsOnImage_iff_split (q : J → A) (f : J → X) :
    ¬ FactorsOnImage q f ↔ SplitPair q f := by
  classical
  rw [factorsOnImage_iff_fiberConstant]
  simp only [FiberConstant, SplitPair, not_forall, exists_prop]

theorem factorsOnImage_iff_no_split (q : J → A) (f : J → X) :
    FactorsOnImage q f ↔ ¬ SplitPair q f := by
  classical
  simpa only [not_not] using not_congr (not_factorsOnImage_iff_split q f)

theorem factorsOnImage_refl (q : J → A) : FactorsOnImage q q :=
  ⟨Subtype.val, fun _ => rfl⟩

theorem factorsOnImage_identity (f : J → X) : FactorsOnImage id f :=
  ⟨fun j => f j.val, fun _ => rfl⟩

theorem factorsOnImage_trans {C : Type*} {q : J → A} {f : J → B} {g : J → C}
    (hf : FactorsOnImage q f) (hg : FactorsOnImage f g) : FactorsOnImage q g := by
  rw [factorsOnImage_iff_fiberConstant] at hf hg ⊢
  exact fun j k h => hg j k (hf j k h)

def pair (pA : J → A) (pB : J → B) (j : J) : A × B := (pA j, pB j)

theorem factorsOnImage_pair_left (pA : J → A) (pB : J → B) :
    FactorsOnImage (pair pA pB) pA := ⟨fun y => y.val.1, fun _ => rfl⟩

theorem factorsOnImage_pair_right (pA : J → A) (pB : J → B) :
    FactorsOnImage (pair pA pB) pB := ⟨fun y => y.val.2, fun _ => rfl⟩

def SiblingReadouts (pA : J → A) (pB : J → B) : Prop :=
  ¬ FactorsOnImage pA pB ∧ ¬ FactorsOnImage pB pA

theorem siblings_iff_opposite_splits (pA : J → A) (pB : J → B) :
    SiblingReadouts pA pB ↔ SplitPair pA pB ∧ SplitPair pB pA := by
  rw [SiblingReadouts, not_factorsOnImage_iff_split, not_factorsOnImage_iff_split]

def StrictObservable (pA : J → A) (pB : J → B) (f : J → X) : Prop :=
  ¬ FactorsOnImage pA f ∧ ¬ FactorsOnImage pB f ∧
    ¬ FactorsOnImage (pair pA pB) f

theorem strict_iff_pair_split (pA : J → A) (pB : J → B) (f : J → X) :
    StrictObservable pA pB f ↔ SplitPair (pair pA pB) f := by
  constructor
  · exact fun h => (not_factorsOnImage_iff_split _ _).mp h.2.2
  · rintro ⟨j, k, h, hf⟩
    exact ⟨(not_factorsOnImage_iff_split _ _).mpr ⟨j, k, congrArg Prod.fst h, hf⟩,
      (not_factorsOnImage_iff_split _ _).mpr ⟨j, k, congrArg Prod.snd h, hf⟩,
      (not_factorsOnImage_iff_split _ _).mpr ⟨j, k, h, hf⟩⟩

def CommonRefinement {R : Type*} (pA : J → A) (pB : J → B) (L : J → R) : Prop :=
  ∃ h : R → A × B, ∀ j, h (L j) = pair pA pB j

theorem commonRefinement_iff_squares {R : Type*}
    (pA : J → A) (pB : J → B) (L : J → R) :
    CommonRefinement pA pB L ↔
      ∃ (πA : R → A) (πB : R → B), (∀ j, πA (L j) = pA j) ∧
        (∀ j, πB (L j) = pB j) := by
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨fun r => (h r).1, fun r => (h r).2,
      fun j => congrArg Prod.fst (hh j), fun j => congrArg Prod.snd (hh j)⟩
  · rintro ⟨a, b, ha, hb⟩
    exact ⟨fun r => (a r, b r), fun j => Prod.ext (ha j) (hb j)⟩

theorem factors_pair_of_refinement {R : Type*} {pA : J → A} {pB : J → B}
    {L : J → R} {f : J → X} (hL : CommonRefinement pA pB L)
    (hf : FactorsOnImage (pair pA pB) f) : FactorsOnImage L f := by
  rcases hL with ⟨h, hh⟩
  rw [factorsOnImage_iff_fiberConstant] at hf ⊢
  intro j k hjk
  apply hf j k
  rw [← hh j, ← hh k, hjk]

/-- Section law is independent of any desired strict observable or target dynamics. -/
structure ReachedSection (q : J → A) where
  lift : Set.range q → J
  section_law : ∀ a, q (lift a) = a.val

namespace ReachedSection
variable {q : J → A}

def reconstruct (s : ReachedSection q) (j : J) : J := s.lift ⟨q j, j, rfl⟩

theorem observe_reconstruct (s : ReachedSection q) (j : J) :
    q (s.reconstruct j) = q j := s.section_law _

theorem reconstruct_idempotent (s : ReachedSection q) :
    ∀ j, s.reconstruct (s.reconstruct j) = s.reconstruct j := by
  intro j
  apply congrArg s.lift
  exact Subtype.ext (s.observe_reconstruct j)

theorem reconstruct_fixed_iff_range (s : ReachedSection q) (j : J) :
    s.reconstruct j = j ↔ j ∈ Set.range s.lift := by
  constructor
  · intro h
    exact ⟨⟨q j, j, rfl⟩, h⟩
  · rintro ⟨a, rfl⟩
    apply congrArg s.lift
    exact Subtype.ext (s.section_law a)

/-- Full formed-object assertion is exactly a subset condition, not idempotence. -/
theorem formed_fixed_iff (s : ReachedSection q) (formed : Set J) :
    (∀ j ∈ formed, s.reconstruct j = j) ↔ formed ⊆ Set.range s.lift := by
  simp only [s.reconstruct_fixed_iff_range, Set.subset_def]

end ReachedSection

/-- A finer section plus observation squares derives parent retention. -/
theorem parent_retained {R : Type*} {q : J → A} {L : J → R}
    (s : ReachedSection L) (π : R → A) (square : ∀ j, π (L j) = q j) (j : J) :
    q (s.reconstruct j) = q j := by
  rw [← square, s.observe_reconstruct, square]

theorem parent_reconstruction_retained {R : Type*} {q : J → A} {L : J → R}
    (s : ReachedSection L) (p : ReachedSection q) (π : R → A)
    (square : ∀ j, π (L j) = q j) (j : J) :
    p.reconstruct (s.reconstruct j) = p.reconstruct j := by
  apply congrArg p.lift
  exact Subtype.ext (parent_retained s π square j)

end SixBirdsQGGR.Packages
