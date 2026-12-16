import SixBirdsQGGR.Routes.NestedTower.Source.FiniteSum

noncomputable section

open scoped BigOperators

namespace SixBirdsQGGR.Imported.RealTower

/-- Pointwise nonnegativity. -/
def NonnegativeRow (r : Row α) : Prop := ∀ a, 0 ≤ r a

/-- Exact finite probability row. -/
def IsProbability [Fintype α] (r : Row α) : Prop :=
  NonnegativeRow r ∧ rowMass r = 1

structure ProbabilityRow (α : Type u) [Fintype α] where
  val : Row α
  nonnegative : NonnegativeRow val
  mass_one : rowMass val = 1

namespace ProbabilityRow

variable {α : Type u} [Fintype α]

instance : CoeFun (ProbabilityRow α) (fun _ => α → ℝ) := ⟨fun p => p.val⟩

@[simp] theorem isProbability (p : ProbabilityRow α) : IsProbability p.val :=
  ⟨p.nonnegative, p.mass_one⟩

end ProbabilityRow

end SixBirdsQGGR.Imported.RealTower
