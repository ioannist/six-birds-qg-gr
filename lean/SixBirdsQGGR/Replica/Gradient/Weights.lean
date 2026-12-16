import SixBirdsQGGR.Replica.SoftMin

/-! Actual normalized Boltzmann weights of arbitrary finite labelled costs.
Labels, including duplicate costs, are retained in every denominator and tail. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Replica.SoftMinGradient
open Real FiniteSoftMin
variable {J : Type*} [Fintype J] [Nonempty J]
local instance : DecidableEq J := Classical.decEq J

def weight (C : J → ℝ) (ε : ℝ) (j : J) : ℝ := exp (-C j/ε)/partition C ε

theorem weight_positive (C : J → ℝ) (ε : ℝ) (j : J) : 0 < weight C ε j :=
  div_pos (exp_pos _) (partition_positive C ε)

theorem weight_nonnegative (C : J → ℝ) (ε : ℝ) (j : J) : 0 ≤ weight C ε j :=
  (weight_positive C ε j).le

theorem weight_sum (C : J → ℝ) (ε : ℝ) : (∑ j,weight C ε j)=1 := by
  simp only [weight,← Finset.sum_div]
  exact div_self (partition_positive C ε).ne'

def competingMass (C : J → ℝ) (ε : ℝ) (i : J) : ℝ :=
  ∑ j ∈ (Finset.univ.erase i),weight C ε j

theorem competing_nonnegative (C : J → ℝ) (ε : ℝ) (i : J) : 0 ≤ competingMass C ε i :=
  Finset.sum_nonneg (fun j _ => weight_nonnegative C ε j)

theorem denominator_ge_term (C : J → ℝ) (ε : ℝ) (i : J) :
    exp (-C i/ε) ≤ partition C ε := by
  unfold partition
  exact Finset.single_le_sum (fun j _ => (exp_pos (-C j/ε)).le) (Finset.mem_univ i)

theorem weight_gap_bound (C : J → ℝ) (ε γ : ℝ) (hε : 0 < ε) (i j : J)
    (hgap : γ ≤ C j-C i) : weight C ε j ≤ exp (-γ/ε) := by
  calc
    _ ≤ exp (-C j/ε)/exp (-C i/ε) :=
      div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) (denominator_ge_term C ε i)
    _ = exp (-(C j-C i)/ε) := by
      rw [← exp_sub]
      congr 1
      ring
    _ ≤ exp (-γ/ε) := by
      apply exp_le_exp.mpr
      exact (div_le_div_iff_of_pos_right hε).mpr (by linarith)

/-- Exact count of competing labels. This includes the empty tail for N=1. -/
theorem competing_mass_bound (C : J → ℝ) (ε γ : ℝ) (hε : 0 < ε) (i : J)
    (hgap : ∀ j,j ≠ i → γ ≤ C j-C i) :
    competingMass C ε i ≤ ((Fintype.card J-1 : ℕ) : ℝ)*exp (-γ/ε) := by
  unfold competingMass
  calc
    _ ≤ ∑ _j ∈ (Finset.univ.erase i),exp (-γ/ε) := by
      apply Finset.sum_le_sum
      intro j hj
      exact weight_gap_bound C ε γ hε i j (hgap j (Finset.mem_erase.mp hj).1)
    _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]

theorem actual_gap_mass_bound (C : J → ℝ) (ε : ℝ) (hε : 0 < ε) (i : J)
    (hN : 1 < Fintype.card J) :
    competingMass C ε i ≤ ((Fintype.card J-1 : ℕ) : ℝ)*exp (-gap C i hN/ε) :=
  competing_mass_bound C ε _ hε i (gap_le C i hN)

theorem all_tied_weights (C : J → ℝ) (ε a : ℝ) (ht : ∀ j,C j=a) (j : J) :
    weight C ε j=1/(Fintype.card J : ℝ) := by
  have hN : (Fintype.card J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)
  have hp := (exp_pos (-a/ε)).ne'
  simp only [weight,partition,ht,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp [hN,hp]

end SixBirdsQGGR.Replica.SoftMinGradient
