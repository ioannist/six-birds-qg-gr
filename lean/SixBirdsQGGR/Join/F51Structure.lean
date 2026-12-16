import SixBirdsQGGR.Join.F51Bridge

/-! Explicit F51 data and its full law. Data contain maps and declared predicates,
not a proof of exact unification. The observation squares alone give the semantic
refinement; route/status/formedness/role/residual obligations remain independent.
This is a set-level adapter of the inspected F51 source, not a new physical model. -/
namespace SixBirdsQGGR.Packages

structure F51Data (J U CA A CB B KA KB KU SA SB SU C : Type*) where
  qU : J → U
  interpretA : J → CA
  observeA : CA → A
  interpretB : J → CB
  observeB : CB → B
  πA : U → A
  πB : U → B
  routeUA : U → U
  routeUB : U → U
  routeA : A → A
  routeB : B → B
  claimA : KA → KU
  claimB : KB → KU
  statusA : KA → SA
  statusB : KB → SB
  statusU : KU → SU
  translateA : SA → SU
  translateB : SB → SU
  parentFormed : Prop
  rolePreserved : Prop
  residualPasses : C → Prop

namespace F51Data
variable {J U CA A CB B KA KB KU SA SB SU C : Type*}
variable (d : F51Data J U CA A CB B KA KB KU SA SB SU C)

def Squares : Prop :=
  (∀ j, d.πA (d.qU j) = d.observeA (d.interpretA j)) ∧
  (∀ j, d.πB (d.qU j) = d.observeB (d.interpretB j))

def Routes : Prop :=
  (∀ u, d.πA (d.routeUA u) = d.routeA (d.πA u)) ∧
  (∀ u, d.πB (d.routeUB u) = d.routeB (d.πB u))

def Statuses : Prop :=
  (∀ k, d.statusU (d.claimA k) = d.translateA (d.statusA k)) ∧
  (∀ k, d.statusU (d.claimB k) = d.translateB (d.statusB k))

def Remaining : Prop :=
  d.parentFormed ∧ d.Routes ∧ d.Statuses ∧ d.rolePreserved ∧ ∀ c, d.residualPasses c

/-- Every original F51 gate, with the claim and residual quantifiers retained. -/
def Exact : Prop := d.Squares ∧ d.Remaining

theorem exact_iff_full_fields : d.Exact ↔
    d.parentFormed ∧
    (∀ j, d.πA (d.qU j) = d.observeA (d.interpretA j)) ∧
    (∀ j, d.πB (d.qU j) = d.observeB (d.interpretB j)) ∧
    (∀ u, d.πA (d.routeUA u) = d.routeA (d.πA u)) ∧
    (∀ u, d.πB (d.routeUB u) = d.routeB (d.πB u)) ∧
    (∀ k, d.statusU (d.claimA k) = d.translateA (d.statusA k)) ∧
    (∀ k, d.statusU (d.claimB k) = d.translateB (d.statusB k)) ∧
    d.rolePreserved ∧ (∀ c, d.residualPasses c) := by
  simp only [Exact, Squares, Remaining, Routes, Statuses]
  tauto

theorem paired_square (h : d.Squares) :
    pair d.πA d.πB ∘ d.qU =
      pair (d.observeA ∘ d.interpretA) (d.observeB ∘ d.interpretB) := by
  funext j
  exact Prod.ext (h.1 j) (h.2 j)

theorem kernel_inclusion (h : d.Squares) (j k : J) (he : d.qU j = d.qU k) :
    d.observeA (d.interpretA j) = d.observeA (d.interpretA k) ∧
      d.observeB (d.interpretB j) = d.observeB (d.interpretB k) := by
  exact ⟨(h.1 j).symm.trans ((congrArg d.πA he).trans (h.1 k)),
    (h.2 j).symm.trans ((congrArg d.πB he).trans (h.2 k))⟩

theorem commonRefinement_of_squares (h : d.Squares) :
    CommonRefinement (d.observeA ∘ d.interpretA) (d.observeB ∘ d.interpretB) d.qU :=
  ⟨pair d.πA d.πB, fun j => congrFun (d.paired_square h) j⟩

theorem pairing_injective_iff_original_kernel (h : d.Squares)
    (hq : Function.Surjective d.qU) :
    Function.Injective (pair d.πA d.πB) ↔
      ∀ j k, d.qU j = d.qU k ↔
        d.observeA (d.interpretA j) = d.observeA (d.interpretA k) ∧
        d.observeB (d.interpretB j) = d.observeB (d.interpretB k) := by
  simpa only [h.1, h.2] using
    pairing_injective_iff_exact_child_kernel d.qU hq d.πA d.πB

/-- Observation squares identify pulled-back child readouts; no global default. -/
theorem descending_boolean_criterion (h : d.Squares) (hq : Function.Surjective d.qU) :
    Function.Injective (pair d.πA d.πB) ↔
      ∀ f : U → Bool,
        FactorsOnImage (pair (d.observeA ∘ d.interpretA) (d.observeB ∘ d.interpretB))
          (f ∘ d.qU) := by
  rw [← d.paired_square h]
  exact pairing_injective_iff_descending_boolean_factor d.qU hq d.πA d.πB

/-- Conditional full converse: the remaining F51 laws are explicit hypotheses,
not conclusions of the squares or a field carrying the requested implication. -/
theorem exact_of_squares_and_remaining (h : d.Squares) (hr : d.Remaining) :
    d.Exact := ⟨h, hr⟩

theorem semantic_refinement_of_exact (h : d.Exact) :
    CommonRefinement (d.observeA ∘ d.interpretA) (d.observeB ∘ d.interpretB) d.qU :=
  d.commonRefinement_of_squares h.1

end F51Data
end SixBirdsQGGR.Packages
