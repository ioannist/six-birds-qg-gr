import SixBirdsQGGR.Replica.SoftMin.Gap

/-! Tie multiplicity, strict global regime and explicit positive-temperature
accuracy. Zero temperature is approached through epsilon>0, never substituted. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Replica.FiniteSoftMin
open Real
variable {J : Type*} [Fintype J] [Nonempty J]
local instance : DecidableEq J := Classical.decEq J

def minimizers (C : J → ℝ) : Finset J := by
  classical
  exact Finset.univ.filter (fun j => C j=minimum C)

theorem minimizers_nonempty (C : J → ℝ) : (minimizers C).Nonempty := by
  classical
  obtain ⟨i,hi⟩ := minimum_attained C
  exact ⟨i,by simp [minimizers,hi]⟩

theorem tied_remainder_lower (C : J → ℝ) (ε : ℝ) :
    ((minimizers C).card : ℝ) ≤ remainder C ε := by
  classical
  calc
    _ = ∑ j ∈ minimizers C,exp (-(C j-minimum C)/ε) := by
      symm
      have h : ∀ j ∈ minimizers C,exp (-(C j-minimum C)/ε)=(1 : ℝ) := by
        intro j hj
        have he := (Finset.mem_filter.mp hj).2
        simp only [he,sub_self,neg_zero,zero_div,exp_zero]
      simp_rw [Finset.sum_congr rfl h]
      simp
    _ ≤ remainder C ε := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun j _ _ => (exp_pos _).le)

theorem tied_deficit_lower (C : J → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ε*log ((minimizers C).card) ≤ deficit C ε := by
  rw [deficit_exact C ε hε]
  have hk : (0 : ℝ) < (minimizers C).card := by exact_mod_cast (minimizers_nonempty C).card_pos
  exact mul_le_mul_of_nonneg_left (log_le_log hk (tied_remainder_lower C ε)) hε.le

theorem strict_lower_sandwich (C : J → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hvar : ∃ j,minimum C < C j) : minimum C-ε*log (Fintype.card J) < freeEnergy C ε := by
  classical
  have hu : remainder C ε < (Fintype.card J : ℝ) := by
    calc
      _ < ∑ _j : J,(1 : ℝ) := by
        apply Finset.sum_lt_sum
        · intro j _
          exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (sub_nonneg.mpr (minimum_le C j))) hε.le)
        · obtain ⟨j,hj⟩ := hvar
          exact ⟨j,Finset.mem_univ j,exp_lt_one_iff.mpr
            (div_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hj)) hε)⟩
      _ = _ := by simp
  have hd : deficit C ε < ε*log (Fintype.card J) := by
    rw [deficit_exact C ε hε]
    exact mul_lt_mul_of_pos_left (log_lt_log (remainder_positive C ε) hu) hε
  unfold deficit at hd
  linarith

theorem absolute_value_error (C : J → ℝ) (ε : ℝ) (hε : 0 < ε) :
    |freeEnergy C ε-minimum C|=deficit C ε ∧
    |freeEnergy C ε-minimum C| ≤ ε*log (Fintype.card J) := by
  have h := global_sandwich C ε hε
  have he : |freeEnergy C ε-minimum C|=deficit C ε := by
    rw [abs_of_nonpos (sub_nonpos.mpr h.2),deficit]
    ring
  exact ⟨he,he ▸ (deficit_bounds C ε hε).2⟩

/-- Explicit delta criterion for the positive-temperature limit, uniform in
all real costs with the fixed cardinality. -/
theorem positive_temperature_accuracy (C : J → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ,0 < η ∧ ∀ ε : ℝ,0 < ε → ε < η → |freeEnergy C ε-minimum C| < δ := by
  have hcard : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hl : 0 ≤ log (Fintype.card J) := log_nonneg hcard
  let η := δ/(log (Fintype.card J)+1)
  refine ⟨η,div_pos hδ (by linarith),?_⟩
  intro ε hε he
  have hm : ε*(log (Fintype.card J)+1)<δ := (lt_div_iff₀ (by linarith)).mp he
  have hb := (absolute_value_error C ε hε).2
  nlinarith

end SixBirdsQGGR.Replica.FiniteSoftMin
