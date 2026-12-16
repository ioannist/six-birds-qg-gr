import SixBirdsQGGR.Routes.NestedTower.Accumulation

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Routes.NestedTower
open SixBirdsQGGR.Imported.RealTower
universe u v

/-- Restrict a raw protocol alphabet to its actual reached image. -/
def imageLens {Z : Type u} {X : Type v} (f : Z → X) : ReachedLens Z (Set.range f) where
 map z := ⟨f z,⟨z,rfl⟩⟩
 reached := by
  rintro ⟨x,z,hz⟩
  exact ⟨z,Subtype.ext hz⟩

theorem imageLens_finite {Z : Type u} {X : Type v} [Fintype Z] (f : Z → X) :
 (Set.range f).Finite := Set.finite_range f

theorem unreached_prototype_impossible {Z : Type u} {X : Type v} [Fintype Z]
 (f : Z → X) (x : X) (hunreached : ∀ z,f z≠x) (row : Row Z)
 (hsupport : ∀ z,row z≠0 → f z=x) : ¬IsProbability row := by
 intro h
 have hz := supported_row_mass_zero_of_unreached f x hunreached row hsupport
 linarith [h.2]

/-- The section law is derived from primitive stochasticity and block support;
it is not an extra target-return assumption. -/
def blockLift_of_supported {Z : Type u} {X : Type v}
 [Fintype Z] [Fintype X] [DecidableEq X] (f : ReachedLens Z X)
 (U : StochasticKernel X Z) (hsupport : ∀ x z,U.val x z≠0 → f.map z=x) : BlockLift Z X f where
 kernel := U
 supported := hsupport
 «section» := by
  funext x y
  by_cases h : y=x
  · subst y
    simp only [kernelComp,ReachedLens.qKernel,identityKernel,ite_true]
    calc
     _=∑ z,U.val x z := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : U.val x z=0
      · simp [hz]
      · simp [hsupport x z hz]
     _=1 := U.row_mass_one x
  · simp only [kernelComp,ReachedLens.qKernel,identityKernel,if_neg h]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : U.val x z=0
    · simp [hz]
    · simp [hsupport x z hz,h]

end SixBirdsQGGR.Routes.NestedTower
