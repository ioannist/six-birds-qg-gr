import SixBirdsQGGR.Completion.RadiationConservation

/-! Compute the geometric coefficient independently of the observer's calorimetry. -/

noncomputable section
open Filter Set Topology
namespace SixBirdsQGGR.Continuum.Radiation

open EinsteinGlobal
variable (q : Data)

theorem scalar_zero (x : E4) (hx : x ∈ domain) :
    ricciScalar (metric q) (inverse q) x = 0 := by
  unfold metric inverse
  rw [flrw_ricciScalar _ _ _ x (scale_germ q hx) (rate_deriv q hx)]
  unfold rate acceleration
  field_simp [(scale_pos q hx).ne']
  ring

/-- Curvature readout for a spatial volume correction in the observer frame. -/
def bending (x v : E4) : ℝ :=
  3 * speed q ^ 2 / scale q (x 0) ^ 4 * v 0 ^ 2 +
  speed q ^ 2 / scale q (x 0) ^ 2 * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2)

theorem curvature (x : E4) (hx : x ∈ domain) (v : E4) :
    pair (einstein (metric q) (inverse q) x) v v = bending q x v := by
  unfold pair einstein
  simp only [scalar_zero q x hx, mul_zero, zero_mul, sub_zero]
  unfold metric inverse
  simp_rw [flrw_ricci _ _ _ x (scale_germ q hx) (rate_deriv q hx)]
  simp [Fin.sum_univ_four, bending, acceleration, rate]
  field_simp [(scale_pos q hx).ne']
  ring

/-- This is exactly the named escaping-sequence *trace* criterion.
It does not assert asymptotic flatness in a stronger metric topology. -/
theorem trace_boundary :
    AsymptoticFlatnessLambdaZeroPremise (metric q) (inverse q) (stress q) domain := by
  let seq : ℕ → E4 := fun n => ![(n : ℝ) + 1, 0, 0, 0]
  have hs : ∀ n : ℕ, seq n ∈ domain := by
    intro n
    change 0 < (n : ℝ) + 1
    positivity
  refine ⟨seq, hs, ?_, ?_, ?_⟩
  · refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ) + 1) (fun n => ?_)
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hp : 0 < seq n 0 := hs n
    exact (show (n : ℝ) + 1 = ‖seq n 0‖ by rw [Real.norm_eq_abs, abs_of_pos hp]; rfl).le.trans
      (norm_le_pi_norm _ 0)
  · simp_rw [show ∀ n, ricciScalar (metric q) (inverse q) (seq n) = 0 from
      fun n => scalar_zero q _ (hs n)]
    exact tendsto_const_nhds
  · simp_rw [show ∀ n, tensorTrace (inverse q) (stress q) (seq n) = 0 from
      fun n => stress_traceless q _ (hs n)]
    exact tendsto_const_nhds

theorem metric_symm (x : E4) (a b : Fin 4) :
    metric q x a b = metric q x b a := flrw_symm _ _ _ _

theorem metric_left (x : E4) (hx : x ∈ domain) :
    metric q x * inverse q x = 1 := flrw_mul_inv _ _ (scale_pos q hx).ne'

theorem metric_right (x : E4) (hx : x ∈ domain) :
    inverse q x * metric q x = 1 := flrwInv_mul _ _ (scale_pos q hx).ne'


end SixBirdsQGGR.Continuum.Radiation
end
