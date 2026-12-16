import SixBirdsQGGR.Completion.RadiationEntropy

/-! Independent fourth-order coefficients from the metric and from the six-beam source. -/

noncomputable section
open Filter Set Topology
namespace SixBirdsQGGR.Continuum.Radiation

open EinsteinGlobal

namespace Ball

variable {q : Data} (B : Ball q)

def deficit (r : ℝ) := physGeodesicFixedVolAreaDeficit (metric q) B.chart 0 r

def signal : ℝ :=
  (2 * Real.pi / q.hbar) * (geomBallCoeff * pair (stress q B.x) B.v B.v)

theorem signal_positive : 0 < B.signal := by
  have := q.hh
  have := energy_positive q _ B.hx _ B.hv
  unfold signal geomBallCoeff
  positivity

theorem geometric_limit :
    Tendsto (fun r : ℝ => r⁻¹ ^ 4 * B.deficit r) (𝓝[>] 0)
      (𝓝 (-geomBallCoeff * bending q B.x B.v)) := by
  have h := geomFixedVolAreaDeficit_limit (metric q) (inverse q) (fun _ => 0) B.x
    (tet q _ B.hx) B.hv (metric_smooth q _ B.hx) B.symm B.left B.right
  have he := physGeodesicFixedVolAreaDeficit_sub_geomFixedVolAreaDeficit_o4
    (metric q) (inverse q) (fun _ => 0) B.x (tet q _ B.hx) B.hv B.chart B.jet
    (metric_smooth q _ B.hx) B.symm B.left B.right
  simpa only [deficit, mul_sub, sub_add_cancel, zero_mul, add_zero, zero_add,
    curvature q B.x B.hx] using he.add h

theorem radiation_limit :
    Tendsto (fun r : ℝ => r⁻¹ ^ 4 * B.modular r) (𝓝[>] 0) (𝓝 B.signal) := by
  have hc : ∀ y ∈ domain, ∀ μ ν, ContinuousAt (fun z => stress q z μ ν) y :=
    fun y hy μ ν => (stress_diff q _ hy μ ν).continuousAt
  have h := geomModularEnergy_limit (metric q) (inverse q) (stress q)
    domain domain_open B.x B.hx (tet q _ B.hx) B.hv hc
  have he := selectedD3CurvedBallModular_at_physFixedVolRadius_sub_geomModularEnergy_o4
    (metric q) (inverse q) (stress q) (fun _ => 0) domain domain_open B.x B.hx
    (tet q _ B.hx) B.hv B.chart B.jet (metric_smooth q _ B.hx)
    B.symm B.left B.right hc q.hbar q.hh.ne'
  have ht := he.add (h.const_mul (2 * Real.pi / q.hbar))
  rw [zero_add] at ht
  apply ht.congr'
  refine Eventually.of_forall fun r => ?_
  unfold modular radius
  ring

/-- This comparison uses the optimum of the lapse action. Only here is the
metric response related to the kinetic stress. -/
theorem match_action :
    eta q * (-geomBallCoeff * bending q B.x B.v) = -B.signal := by
  unfold signal
  rw [stress_pair]
  unfold density spatialStress
  rw [← kinetic_speed q]
  have hg := q.hG
  have hh := q.hh
  have ha := scale_pos q B.hx
  unfold eta kinetic bending
  field_simp
  ring

theorem area_limit :
    Tendsto (fun r : ℝ => r⁻¹ ^ 4 * (eta q * B.deficit r)) (𝓝[>] 0) (𝓝 (-B.signal)) := by
  rw [← B.match_action]
  apply (B.geometric_limit.const_mul (eta q)).congr'
  exact Eventually.of_forall fun _ => mul_left_comm _ _ _

end Ball


end SixBirdsQGGR.Continuum.Radiation
end
