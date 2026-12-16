import SixBirdsQGGR.Replica.SoftMin.Gap
import SixBirdsQGGR.Cuts.Chambers

/-! The original arbitrary finite incidence/capacity family, with exactly its
specified multiplicity. Cost and hard minimum return the existing cut API. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Replica.IncidenceSoftMin
open Real FiniteSoftMin
variable {J E : Type*} [Fintype J] [Nonempty J] [Fintype E]

def costs (Y : J → E → ℝ) (c : E → ℝ) : J → ℝ := fun j => ∑ e,Y j e*c e

def partition (Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ) : ℝ := ∑ j,exp (-costs Y c j/ε)
def freeEnergy (Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ) : ℝ := -ε*log (partition Y c ε)

theorem cost_return (Y : J → E → ℝ) (c : E → ℝ) (j : J) :
    costs Y c j=FiniteCuts.cost (Y j) c := rfl

theorem minimum_return (Y : J → E → ℝ) (c : E → ℝ) :
    FiniteSoftMin.minimum (costs Y c)=FiniteCuts.value Y c := rfl

theorem cost_nonnegative (Y : J → E → ℝ) (c : E → ℝ)
    (hY : ∀ j e,Y j e=0 ∨ Y j e=1) (hc : ∀ e,0 ≤ c e) (j : J) : 0 ≤ costs Y c j := by
  apply Finset.sum_nonneg
  intro e _
  rcases hY j e with h|h <;> simp only [h,zero_mul,one_mul]
  · exact le_rfl
  · exact hc e

theorem global_cut_family_sandwich (Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ) (hε : 0 < ε) :
    FiniteCuts.value Y c-ε*log (Fintype.card J) ≤ freeEnergy Y c ε ∧
    freeEnergy Y c ε ≤ FiniteCuts.value Y c :=
  FiniteSoftMin.global_sandwich (costs Y c) ε hε

theorem singleton_cut_family (Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hN : Fintype.card J=1) : freeEnergy Y c ε=FiniteCuts.value Y c :=
  singleton_exact_of_card (costs Y c) ε hε hN

theorem unique_gap_cut_family (Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ) (hε : 0 < ε)
    (i : J) (hN : 1 < Fintype.card J) (hu : c ∈ FiniteCuts.chamber Y i) :
    0 < gap (costs Y c) i hN ∧
    0 ≤ FiniteCuts.value Y c-freeEnergy Y c ε ∧
    FiniteCuts.value Y c-freeEnergy Y c ε ≤
      ε*log (1+((Fintype.card J : ℝ)-1)*exp (-gap (costs Y c) i hN/ε)) ∧
    FiniteCuts.value Y c-freeEnergy Y c ε ≤
      ε*((Fintype.card J : ℝ)-1)*exp (-gap (costs Y c) i hN/ε) := by
  exact (unique_minimum_gap_bounds (costs Y c) ε hε i hN hu).2

end SixBirdsQGGR.Replica.IncidenceSoftMin
