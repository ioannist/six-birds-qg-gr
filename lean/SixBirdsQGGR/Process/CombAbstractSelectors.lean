import SixBirdsQGGR.Process.CombOrderedRealization

/-! Finite selectors over the full abstract normalized ordered matrix class,
with an actual finite-memory realization of every selected branch. No finite
support premise is substituted for the separate general measure-selector goal. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.Comb.Abstract
variable {J : Type*} [Fintype J]
  (W : J → CMatrix Wire Wire) (hp : ∀ j,(W j).PosSemidef)
  (ho : ∀ j,OrderedAB (W j) ∨ OrderedBA (W j)) (ht : ∀ j,Matrix.trace (W j)=4)

def selectorBranches (j : J) : Branch := realizeBranch (W j) (hp j) (ho j) (ht j)

theorem selector_branch_return (j : J) : (selectorBranches W hp ho ht j).matrix=W j :=
  realize_branch_return (W j) (hp j) (ho j) (ht j)

theorem selector_return (p : J → ℝ) :
    mixture p (selectorBranches W hp ho ht)=∑ j,(p j:ℂ) • W j := by
  simp only [mixture,selector_branch_return]

include hp ho ht

theorem selector_cone (p : J → ℝ) (h : ∀ j,0≤p j) :
    CausalCone (∑ j,(p j:ℂ) • W j) := by
  rw [← selector_return W hp ho ht]
  exact mixture_cone p h _

theorem selector_probability_valid (p : J → ℝ) (h : ∀ j,0≤p j) (hs : ∑ j,p j=1) :
    ProbabilityValid (∑ j,(p j:ℂ) • W j) := by
  rw [← selector_return W hp ho ht]
  exact mixture_probability_valid p h hs _

theorem selector_measured_bound (p : J → ℝ) (h : ∀ j,0≤p j) :
    0≤MeasurementReturn.measured WitnessModel.witness (∑ j,(p j:ℂ) • W j) :=
  MeasurementReturn.measured_cone_bound _ (selector_cone W hp ho ht p h)

theorem selector_not_coherent (p : J → ℝ) (h : ∀ j,0≤p j) :
    (∑ j,(p j:ℂ) • W j)≠WitnessModel.coherent := by
  rw [← selector_return W hp ho ht]
  exact mixture_not_coherent p h _

variable {α β γ A B : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [Fintype A] [Fintype B] [DecidableEq γ]

theorem selector_output_return (p : J → ℝ)
    (K : A → CMatrix Qubit (α×Qubit)) (L : B → CMatrix Qubit (β×Qubit))
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    mixtureOutput p (selectorBranches W hp ho ht) K L σ=
      testerOutput (∑ j,(p j:ℂ) • W j) (sourceChoi K) (sourceChoi L) σ := by
  rw [mixture_output_return,selector_return]

end SixBirdsQGGR.Process.Comb.Abstract
