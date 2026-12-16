import SixBirdsQGGR.Completion.RadiationFlux

/-! Conservation by direct transport of the photon density and energy. -/

noncomputable section
open Filter Set Topology
namespace SixBirdsQGGR.Continuum.Radiation

open EinsteinGlobal
variable (q : Data)

theorem density_rate {t : ℝ} (ht : 0 < t) :
    HasDerivAt (density q) (-4 * speed q * energy q / scale q t ^ 6) t := by
  have ha := (scale_pos q ht).ne'
  have h := (hasDerivAt_const t (energy q)).div
    ((scale_deriv q ht).pow 4) (pow_ne_zero 4 ha)
  convert h using 1
  simp only [rate, Pi.pow_apply]
  field_simp
  ring

theorem spatial_rate {t : ℝ} (ht : 0 < t) :
    HasDerivAt (spatialStress q) (-2 * speed q * energy q / (3 * scale q t ^ 4)) t := by
  have ha := (scale_pos q ht).ne'
  have h := (hasDerivAt_const t (energy q)).div
    (((scale_deriv q ht).pow 2).const_mul 3) (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha))
  convert h using 1
  simp only [rate, Pi.pow_apply]
  field_simp
  ring

theorem stress_diff (x : E4) (hx : x ∈ domain) (μ ν : Fin 4) :
    DifferentiableAt ℝ (fun y => stress q y μ ν) x := by
  simp_rw [stress_eq q]
  by_cases h : μ = ν
  · subst ν
    by_cases hz : μ = 0
    · simp only [Matrix.diagonal_apply_eq, if_pos hz]
      exact differentiableAt_comp_proj 0 x (density_rate q hx)
    · simp only [Matrix.diagonal_apply_eq, if_neg hz]
      exact differentiableAt_comp_proj 0 x (spatial_rate q hx)
  · simp only [Matrix.diagonal_apply, if_neg h]
    exact differentiableAt_const _

theorem stress_traceless (x : E4) (hx : x ∈ domain) :
    tensorTrace (inverse q) (stress q) x = 0 := by
  unfold tensorTrace
  rw [stress_eq]
  simp [inverse, flrwInv, density, spatialStress, Fin.sum_univ_four]
  field_simp [(scale_pos q hx).ne']
  ring

theorem conservation (x : E4) (hx : x ∈ domain) (ν : Fin 4) :
    covDiv (metric q) (inverse q) (stress q) x ν = 0 := by
  have ha := (scale_pos q hx).ne'
  have hc : scale q (x 0) * rate q (x 0) = speed q := by
    rw [rate]
    field_simp
  unfold covDiv covDeriv metric inverse
  simp_rw [flrw_christoffel _ _ x ha (scale_deriv q hx), stress_eq q]
  fin_cases ν <;>
    simp [Fin.sum_univ_four, flrwInv, coordDeriv_const,
      coordDeriv_comp_proj 0 _ x (density_rate q hx),
      coordDeriv_comp_proj 0 _ x (spatial_rate q hx), hc]
  unfold density spatialStress rate
  field_simp [ha]
  ring


end SixBirdsQGGR.Continuum.Radiation
end
