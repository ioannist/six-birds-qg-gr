import SixBirdsQGGR.Foundation.Quantum

/-! Moving a virtual bus probe through the two actual conditional histories. -/

namespace SixBirdsQGGR.Mediation.ConditionalBusHistories

open scoped Matrix

variable {M R : Type*} [Fintype M] [DecidableEq M]

theorem crossed_history_preimage (U V X : CMatrix M M)
    (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1) :
    U * (Uᴴ * X * V) * Vᴴ = X := by
  calc
    U * (Uᴴ * X * V) * Vᴴ = (U * Uᴴ) * X * (V * Vᴴ) := by
      simp only [Matrix.mul_assoc]
    _ = X := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]

theorem within_order_history_preimage (U X : CMatrix M M) (hU : U * Uᴴ = 1) :
    U * (Uᴴ * X * U) * Uᴴ = X ∧
      Matrix.trace (Uᴴ * X * U) = Matrix.trace X := by
  refine ⟨crossed_history_preimage U U X hU hU, ?_⟩
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]

theorem remove_crossed_history_after_isolation (F : CMatrix M M → CMatrix R R)
    (U V : CMatrix M M) (p : ℂ) (hp : p ≠ 0)
    (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1)
    (h : ∀ X, p • F (U * X * Vᴴ) = 0) (X : CMatrix M M) :
    F X = 0 := by
  have htest := h (Uᴴ * X * V)
  rw [crossed_history_preimage U V X hU hV] at htest
  exact (smul_eq_zero.mp htest).resolve_left hp

end SixBirdsQGGR.Mediation.ConditionalBusHistories

#print axioms SixBirdsQGGR.Mediation.ConditionalBusHistories.crossed_history_preimage
#print axioms SixBirdsQGGR.Mediation.ConditionalBusHistories.within_order_history_preimage
#print axioms SixBirdsQGGR.Mediation.ConditionalBusHistories.remove_crossed_history_after_isolation
