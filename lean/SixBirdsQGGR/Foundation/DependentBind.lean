import SixBirdsQGGR.Process.OperationUpdates

/-! Composition of finite selected histories and dependent public instruments.
Public labels are summed only at the effect level; hidden Kraus labels remain
the private product indices constructed by `compose`. No selected history is
assumed complete, and empty public fibres and zero histories are permitted. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.LocalOperation

variable {I J O : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]

omit [DecidableEq J] in
/-- The effect of a selected composition, without a completeness premise. -/
theorem compose_effect_formula (g : History J O) (h : History I J) :
    (compose g h).effect =
      ∑ j, (h.operator j).conjTranspose * g.effect * h.operator j := by
  rw [compose,ofFamily_effect]
  simp only [RectangularKraus.compose,Fintype.sum_prod_type,
    Matrix.conjTranspose_mul,Matrix.mul_assoc]
  simp only [History.effect,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]

/-- A complete dependent later instrument preserves the effect of an arbitrary
selected earlier history. Each public outcome may have its own output carrier. -/
theorem sum_compose_effect {R : Type*} [Fintype R]
    {O : R → Type*} [∀ r,Fintype (O r)] [∀ r,DecidableEq (O r)]
    (g : (r : R) → History J (O r)) (h : History I J)
    (hc : (∑ r,(g r).effect) = 1) :
    (∑ r,(compose (g r) h).effect) = h.effect := by
  simp only [compose_effect_formula]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, (h.operator j).conjTranspose * (∑ r,(g r).effect) * h.operator j := by
      simp only [Matrix.mul_sum,Matrix.sum_mul]
    _ = h.effect := by
      rw [hc]
      simp only [Matrix.mul_one,History.effect]

/-- Two complete dependent public instruments bind to a complete instrument.
The final public alphabet is `Sigma R`; neither public label is identified
with the internal hidden Kraus labels of either selected history. -/
theorem bind_complete {A : Type*} [Fintype A]
    {J : A → Type*} [∀ a,Fintype (J a)] [∀ a,DecidableEq (J a)]
    {R : A → Type*} [∀ a,Fintype (R a)]
    {O : (a : A) → R a → Type*}
    [∀ a r,Fintype (O a r)] [∀ a r,DecidableEq (O a r)]
    (hs : (a : A) → History I (J a))
    (gs : (a : A) → (r : R a) → History (J a) (O a r))
    (hh : (∑ a,(hs a).effect) = 1)
    (hg : ∀ a,(∑ r,(gs a r).effect) = 1) :
    (∑ p : Sigma R,(compose (gs p.1 p.2) (hs p.1)).effect) = 1 := by
  rw [Fintype.sum_sigma]
  simp only [sum_compose_effect _ _ (hg _)]
  exact hh

end SixBirdsQGGR.Process.LocalOperation
