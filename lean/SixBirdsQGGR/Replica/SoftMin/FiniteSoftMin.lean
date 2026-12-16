import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Actual finite log-sum-exp soft minimum. No target-valued input fields:
minimum, partition, free energy and shifted remainder are actual finite formulas.
The real cost theorem is stronger than its nonnegative graph-cut restriction. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Replica.FiniteSoftMin
open Real
variable {J : Type*} [Fintype J] [Nonempty J]

def minimum (C : J → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty C
def partition (C : J → ℝ) (ε : ℝ) : ℝ := ∑ j,exp (-C j/ε)
def freeEnergy (C : J → ℝ) (ε : ℝ) : ℝ := -ε*log (partition C ε)
def remainder (C : J → ℝ) (ε : ℝ) : ℝ := ∑ j,exp (-(C j-minimum C)/ε)
def deficit (C : J → ℝ) (ε : ℝ) : ℝ := minimum C-freeEnergy C ε

theorem minimum_le (C : J → ℝ) (j : J) : minimum C ≤ C j :=
  Finset.inf'_le _ (Finset.mem_univ j)

theorem minimum_attained (C : J → ℝ) : ∃ j, C j=minimum C := by
  obtain ⟨j,_,h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty C
  exact ⟨j,h.symm⟩

theorem minimum_eq_of_le (C : J → ℝ) (i : J) (hi : ∀ j,C i ≤ C j) : minimum C=C i := by
  apply le_antisymm (minimum_le C i)
  exact Finset.le_inf' Finset.univ_nonempty C (fun j _ => hi j)

theorem partition_positive (C : J → ℝ) (ε : ℝ) : 0 < partition C ε := by
  exact Finset.sum_pos (fun j _ => exp_pos _) Finset.univ_nonempty

theorem remainder_positive (C : J → ℝ) (ε : ℝ) : 0 < remainder C ε := by
  exact partition_positive (fun j => C j-minimum C) ε

theorem remainder_lower (C : J → ℝ) (ε : ℝ) : 1 ≤ remainder C ε := by
  obtain ⟨i,hi⟩ := minimum_attained C
  have h := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => (exp_pos (-(C j-minimum C)/ε)).le)
    (Finset.mem_univ i)
  simpa only [hi,sub_self,neg_zero,zero_div,exp_zero] using h

theorem remainder_upper (C : J → ℝ) (ε : ℝ) (hε : 0 < ε) :
    remainder C ε ≤ Fintype.card J := by
  calc
    _ ≤ ∑ _j : J,(1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sub_nonneg.mpr (minimum_le C j))) hε.le)
    _ = Fintype.card J := by simp

theorem partition_factor (C : J → ℝ) (ε : ℝ) :
    partition C ε=exp (-minimum C/ε)*remainder C ε := by
  rw [partition,remainder,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← exp_add]
  congr 1
  ring

theorem deficit_exact (C : J → ℝ) (ε : ℝ) (hε : 0 < ε) :
    deficit C ε=ε*log (remainder C ε) := by
  unfold deficit freeEnergy
  rw [partition_factor,log_mul (exp_ne_zero _) (ne_of_gt (remainder_positive C ε)),log_exp]
  field_simp [ne_of_gt hε]
  ring

theorem deficit_bounds (C : J → ℝ) (ε : ℝ) (hε : 0 < ε) :
    0 ≤ deficit C ε ∧ deficit C ε ≤ ε*log (Fintype.card J) := by
  rw [deficit_exact C ε hε]
  exact ⟨mul_nonneg hε.le (log_nonneg (remainder_lower C ε)),
    mul_le_mul_of_nonneg_left (log_le_log (remainder_positive C ε) (remainder_upper C ε hε)) hε.le⟩

theorem global_sandwich (C : J → ℝ) (ε : ℝ) (hε : 0 < ε) :
    minimum C-ε*log (Fintype.card J) ≤ freeEnergy C ε ∧ freeEnergy C ε ≤ minimum C := by
  have h := deficit_bounds C ε hε
  unfold deficit at h
  constructor <;> linarith [h.1,h.2]

theorem constant_minimum (a : ℝ) : minimum (fun _ : J => a)=a := by
  exact Finset.inf'_const Finset.univ_nonempty a

theorem constant_remainder (a ε : ℝ) : remainder (fun _ : J => a) ε=Fintype.card J := by
  simp [remainder,constant_minimum]

theorem all_tied_exact (a ε : ℝ) (hε : 0 < ε) :
    freeEnergy (fun _ : J => a) ε=a-ε*log (Fintype.card J) := by
  have h := deficit_exact (fun _ : J => a) ε hε
  rw [constant_remainder,deficit,constant_minimum] at h
  linarith

theorem singleton_exact [Unique J] (C : J → ℝ) (ε : ℝ) (hε : 0 < ε) :
    freeEnergy C ε=minimum C ∧ minimum C=C default := by
  have h := deficit_bounds C ε hε
  simp only [Fintype.card_unique,Nat.cast_one,log_one,mul_zero] at h
  have hm := minimum_eq_of_le C default (fun j => by rw [Subsingleton.elim j default])
  exact ⟨by unfold deficit at h;linarith [h.1,h.2],hm⟩

theorem singleton_exact_of_card (C : J → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hN : Fintype.card J=1) : freeEnergy C ε=minimum C := by
  have h := deficit_bounds C ε hε
  rw [hN] at h
  norm_num at h
  unfold deficit at h
  linarith [h.1,h.2]

end SixBirdsQGGR.Replica.FiniteSoftMin
