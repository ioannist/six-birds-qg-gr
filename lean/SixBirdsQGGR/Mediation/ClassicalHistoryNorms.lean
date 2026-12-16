import SixBirdsQGGR.Foundation.Quantum

/-! Two actual spectator populations rule out cancellation between
independently isometric histories of the same two maps. -/

namespace SixBirdsQGGR.Mediation.ClassicalHistoryNorms

theorem two_label_norms_zero (p₀₀ p₁₀ p₀₁ p₁₁ x y : ℝ)
    (hdet : p₀₀ * p₁₁ - p₁₀ * p₀₁ ≠ 0)
    (h₀ : p₀₀ * x = p₁₀ * y) (h₁ : p₀₁ * x = p₁₁ * y) :
    x = 0 ∧ y = 0 := by
  have hx : (p₀₀ * p₁₁ - p₁₀ * p₀₁) * x = 0 := by
    linear_combination p₁₁ * h₀ - p₁₀ * h₁
  have hy : (p₀₀ * p₁₁ - p₁₀ * p₀₁) * y = 0 := by
    linear_combination p₀₁ * h₀ - p₀₀ * h₁
  exact ⟨(mul_eq_zero.mp hx).resolve_left hdet, (mul_eq_zero.mp hy).resolve_left hdet⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem weight_magnitude_balance (p q : ℝ) (f g : F)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hcancel : p • f + q • g = 0) :
    p * ‖f‖ = q * ‖g‖ := by
  have hneg : p • f = -(q • g) := eq_neg_of_add_eq_zero_left hcancel
  have hnorm := congrArg norm hneg
  simpa only [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp,
    abs_of_nonneg hq] using hnorm

theorem zero_of_two_history_cancellations
    (f g f₀ f₁ g₀ g₁ : F) (p₀₀ p₁₀ p₀₁ p₁₁ : ℝ)
    (hdet : p₀₀ * p₁₁ - p₁₀ * p₀₁ ≠ 0)
    (hp₀₀ : 0 ≤ p₀₀) (hp₁₀ : 0 ≤ p₁₀) (hp₀₁ : 0 ≤ p₀₁) (hp₁₁ : 0 ≤ p₁₁)
    (hf₀ : ‖f₀‖ = ‖f‖) (hf₁ : ‖f₁‖ = ‖f‖)
    (hg₀ : ‖g₀‖ = ‖g‖) (hg₁ : ‖g₁‖ = ‖g‖)
    (h₀ : p₀₀ • f₀ + p₁₀ • g₀ = 0) (h₁ : p₀₁ • f₁ + p₁₁ • g₁ = 0) :
    f = 0 ∧ g = 0 := by
  have hbalance₀ : p₀₀ * ‖f‖ = p₁₀ * ‖g‖ := by
    simpa only [hf₀, hg₀] using weight_magnitude_balance p₀₀ p₁₀ f₀ g₀ hp₀₀ hp₁₀ h₀
  have hbalance₁ : p₀₁ * ‖f‖ = p₁₁ * ‖g‖ := by
    simpa only [hf₁, hg₁] using weight_magnitude_balance p₀₁ p₁₁ f₁ g₁ hp₀₁ hp₁₁ h₁
  have h := two_label_norms_zero p₀₀ p₁₀ p₀₁ p₁₁ ‖f‖ ‖g‖ hdet hbalance₀ hbalance₁
  exact ⟨norm_eq_zero.mp h.1, norm_eq_zero.mp h.2⟩

end SixBirdsQGGR.Mediation.ClassicalHistoryNorms

#print axioms SixBirdsQGGR.Mediation.ClassicalHistoryNorms.two_label_norms_zero
#print axioms SixBirdsQGGR.Mediation.ClassicalHistoryNorms.weight_magnitude_balance
#print axioms SixBirdsQGGR.Mediation.ClassicalHistoryNorms.zero_of_two_history_cancellations
