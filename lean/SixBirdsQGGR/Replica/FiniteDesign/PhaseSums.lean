import SixBirdsQGGR.Foundation.States

/-! Finite local phase independence. No Haar integration is assumed. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Replica.FiniteDesign

def phase : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

theorem phase_unit (k : Fin 4) : phase k * star (phase k) = 1 := by
  fin_cases k <;> norm_num [phase, Complex.I_sq]

def balanced {ι : Type*} [DecidableEq ι] (a b c d x : ι) : Prop :=
  (if x = a then 1 else 0 : ℕ) + (if x = c then 1 else 0) =
  (if x = b then 1 else 0 : ℕ) + (if x = d then 1 else 0)

instance {ι : Type*} [DecidableEq ι] (a b c d x : ι) :
    Decidable (balanced a b c d x) := inferInstanceAs (Decidable (_ = _))

def coordinate {ι : Type*} [DecidableEq ι] (a b c d x : ι) (k : Fin 4) : ℂ :=
  (if x = a then phase k else 1) * (if x = b then star (phase k) else 1) *
  (if x = c then phase k else 1) * (if x = d then star (phase k) else 1)

theorem phase_bool_sum (p q r s : Bool) :
    (∑ k : Fin 4, (if p then phase k else 1) * (if q then star (phase k) else 1) *
      (if r then phase k else 1) * (if s then star (phase k) else 1)) =
      if (if p then 1 else 0 : ℕ) + (if r then 1 else 0) =
        (if q then 1 else 0 : ℕ) + (if s then 1 else 0) then 4 else 0 := by
  cases p <;> cases q <;> cases r <;> cases s <;>
    norm_num [phase, Fin.sum_univ_succ, Complex.I_sq]

theorem coordinate_sum {ι : Type*} [DecidableEq ι] (a b c d x : ι) :
    ∑ k : Fin 4, coordinate a b c d x k = if balanced a b c d x then 4 else 0 := by
  simpa [coordinate, balanced] using
    phase_bool_sum (decide (x = a)) (decide (x = b)) (decide (x = c)) (decide (x = d))

theorem balance_pairings {ι : Type*} [DecidableEq ι] (a b c d : ι) :
    (∀ x, balanced a b c d x) ↔ (a = b ∧ c = d) ∨ (a = d ∧ c = b) := by
  constructor
  · intro h
    have ha := h a
    have hc := h c
    unfold balanced at ha hc
    by_cases hab : a = b <;> by_cases hac : a = c <;>
      by_cases had : a = d <;> by_cases hcb : c = b <;> by_cases hcd : c = d <;>
      simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) x <;> simp [balanced, add_comm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem phase_product (z : ι → Fin 4) (a b c d : ι) :
    (∏ x, coordinate a b c d x (z x)) =
      phase (z a) * star (phase (z b)) * phase (z c) * star (phase (z d)) := by
  simp only [coordinate, Finset.prod_mul_distrib]
  simp only [Fintype.prod_ite_eq']

theorem phase_fourth_sum (a b c d : ι) :
    (∑ z : ι → Fin 4,
      phase (z a) * star (phase (z b)) * phase (z c) * star (phase (z d))) =
      if (a = b ∧ c = d) ∨ (a = d ∧ c = b) then (4 : ℂ) ^ Fintype.card ι else 0 := by
  simp_rw [← phase_product]
  rw [← Fintype.prod_sum]
  simp_rw [coordinate_sum]
  by_cases h : ∀ x, balanced a b c d x
  · rw [if_pos ((balance_pairings a b c d).mp h)]
    simp only [if_pos (h _), Finset.prod_const, Finset.card_univ]
  · rw [if_neg (fun hh => h ((balance_pairings a b c d).mpr hh))]
    push_neg at h
    obtain ⟨x, hx⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx)

theorem phase_second_sum (a b : ι) :
    (∑ z : ι → Fin 4, phase (z a) * star (phase (z b))) =
      if a = b then (4 : ℂ) ^ Fintype.card ι else 0 := by
  have h := phase_fourth_sum a b b b
  simpa only [mul_assoc, phase_unit, mul_one, and_true, or_self, eq_self_iff_true] using h

end SixBirdsQGGR.Replica.FiniteDesign
