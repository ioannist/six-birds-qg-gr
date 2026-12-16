import SixBirdsQGGR.Replica.SoftMin.FiniteSoftMin

/-! Finite competitor tail, actual positive minimum gap, strictness and ties. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Replica.FiniteSoftMin
open Real
variable {J : Type*} [Fintype J] [Nonempty J]
local instance : DecidableEq J := Classical.decEq J

def tail (C : J → ℝ) (ε : ℝ) (i : J) : ℝ := by
  classical
  exact ∑ j ∈ (Finset.univ.erase i),exp (-(C j-minimum C)/ε)

theorem competitors_nonempty (i : J) (hN : 1 < Fintype.card J) :
    (Finset.univ.erase i).Nonempty := by
  classical
  obtain ⟨j,hj,hne⟩ := Finset.exists_mem_ne (by simpa using hN : 1 < (Finset.univ : Finset J).card) i
  exact ⟨j,Finset.mem_erase.mpr ⟨hne,hj⟩⟩

def gap (C : J → ℝ) (i : J) (hN : 1 < Fintype.card J) : ℝ :=
  (Finset.univ.erase i).inf' (competitors_nonempty i hN) (fun j => C j-C i)

theorem gap_le (C : J → ℝ) (i : J) (hN : 1 < Fintype.card J) (j : J) (hj : j ≠ i) :
    gap C i hN ≤ C j-C i := by
  classical
  exact Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)

theorem gap_attained (C : J → ℝ) (i : J) (hN : 1 < Fintype.card J) :
    ∃ j,j ≠ i ∧ gap C i hN=C j-C i := by
  classical
  obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_inf' (competitors_nonempty i hN) (fun j => C j-C i)
  exact ⟨j,(Finset.mem_erase.mp hj).1,he⟩

theorem gap_positive (C : J → ℝ) (i : J) (hN : 1 < Fintype.card J)
    (hu : ∀ j,j ≠ i → C i < C j) : 0 < gap C i hN := by
  classical
  apply (Finset.lt_inf'_iff _).mpr
  intro j hj
  exact sub_pos.mpr (hu j (Finset.mem_erase.mp hj).1)

theorem remainder_tail (C : J → ℝ) (ε : ℝ) (i : J) (hi : C i=minimum C) :
    remainder C ε=1+tail C ε i := by
  classical
  have h := Finset.sum_erase_add Finset.univ (fun j => exp (-(C j-minimum C)/ε)) (Finset.mem_univ i)
  simpa only [hi,sub_self,neg_zero,zero_div,exp_zero,add_comm] using h.symm

theorem tail_bound (C : J → ℝ) (ε γ : ℝ) (hε : 0 < ε) (i : J)
    (hi : C i=minimum C) (hgap : ∀ j,j ≠ i → γ ≤ C j-C i) :
    tail C ε i ≤ ((Fintype.card J : ℝ)-1)*exp (-γ/ε) := by
  classical
  have hc : ((Finset.univ.erase i).card : ℝ)=(Fintype.card J : ℝ)-1 := by
    have h := Finset.card_erase_add_one (Finset.mem_univ i)
    have h' := congrArg (fun n : ℕ => (n : ℝ)) h
    simp only [Nat.cast_add,Nat.cast_one,Finset.card_univ] at h'
    linarith
  unfold tail
  calc
    _ ≤ ∑ _j ∈ (Finset.univ.erase i),exp (-γ/ε) := by
      apply Finset.sum_le_sum
      intro j hj
      apply exp_le_exp.mpr
      apply (div_le_div_iff_of_pos_right hε).mpr
      have hg := hgap j (Finset.mem_erase.mp hj).1
      rw [hi] at hg
      linarith
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul,hc]

theorem gap_deficit_bounds (C : J → ℝ) (ε γ : ℝ) (hε : 0 < ε) (i : J)
    (hi : C i=minimum C) (hgap : ∀ j,j ≠ i → γ ≤ C j-C i) :
    0 ≤ deficit C ε ∧
    deficit C ε ≤ ε*log (1+((Fintype.card J : ℝ)-1)*exp (-γ/ε)) ∧
    deficit C ε ≤ ε*((Fintype.card J : ℝ)-1)*exp (-γ/ε) := by
  have ht := tail_bound C ε γ hε i hi hgap
  have hr := remainder_lower C ε
  have hb : 0 < 1+((Fintype.card J : ℝ)-1)*exp (-γ/ε) := by
    rw [remainder_tail C ε i hi] at hr
    linarith
  have hlog := log_le_log (remainder_positive C ε) (by rw [remainder_tail C ε i hi];linarith :
    remainder C ε ≤ 1+((Fintype.card J : ℝ)-1)*exp (-γ/ε))
  have hl := log_le_sub_one_of_pos hb
  refine ⟨(deficit_bounds C ε hε).1,?_,?_⟩
  · rw [deficit_exact C ε hε]
    exact mul_le_mul_of_nonneg_left hlog hε.le
  · rw [deficit_exact C ε hε]
    have hmul := mul_le_mul_of_nonneg_left (hlog.trans hl) hε.le
    nlinarith

theorem unique_minimum_gap_bounds (C : J → ℝ) (ε : ℝ) (hε : 0 < ε)
    (i : J) (hN : 1 < Fintype.card J) (hu : ∀ j,j ≠ i → C i < C j) :
    minimum C=C i ∧ 0 < gap C i hN ∧
    0 ≤ deficit C ε ∧
    deficit C ε ≤ ε*log (1+((Fintype.card J : ℝ)-1)*exp (-gap C i hN/ε)) ∧
    deficit C ε ≤ ε*((Fintype.card J : ℝ)-1)*exp (-gap C i hN/ε) := by
  have hi : minimum C=C i := minimum_eq_of_le C i (fun j => by
    by_cases hj : j=i
    · subst j;exact le_rfl
    · exact (hu j hj).le)
  exact ⟨hi,gap_positive C i hN hu,gap_deficit_bounds C ε (gap C i hN) hε i hi.symm (gap_le C i hN)⟩

theorem deficit_strict_positive (C : J → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hN : 1 < Fintype.card J) : 0 < deficit C ε := by
  classical
  obtain ⟨i,hi⟩ := minimum_attained C
  have ht : 0 < tail C ε i := Finset.sum_pos (fun j _ => exp_pos _) (competitors_nonempty i hN)
  rw [deficit_exact C ε hε,remainder_tail C ε i hi]
  exact mul_pos hε (log_pos (by linarith))

theorem freeEnergy_strict_below_minimum (C : J → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hN : 1 < Fintype.card J) : freeEnergy C ε < minimum C := by
  have h := deficit_strict_positive C ε hε hN
  unfold deficit at h
  linarith

end SixBirdsQGGR.Replica.FiniteSoftMin
