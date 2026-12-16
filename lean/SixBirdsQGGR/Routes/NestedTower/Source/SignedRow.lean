import SixBirdsQGGR.Routes.NestedTower.Source.FiniteSum

noncomputable section

open scoped BigOperators

namespace SixBirdsQGGR.Imported.RealTower

/-- A row whose total signed mass is zero. -/
def ZeroTotal [Fintype α] (r : Row α) : Prop := rowMass r = 0

@[simp] theorem zeroTotal_zero [Fintype α] : ZeroTotal (zeroRow α) := by
  simp [ZeroTotal, rowMass, zeroRow]

end SixBirdsQGGR.Imported.RealTower
