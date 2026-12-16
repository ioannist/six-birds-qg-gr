import SixBirdsQGGR.Completion.RadiationStationarity

/-! A single preparation, from the classical action and native D3 variations to every observer. -/

noncomputable section
open Filter Set Topology
namespace SixBirdsQGGR.Continuum.Radiation

open EinsteinGlobal D3CountingMatter

namespace Ball

variable {q : Data} (B : Ball q)

/-- Keep the measured parents, their derivatives and both limits tied to this ball.
The resolution varies at fixed physical radius before the radius tends to zero. -/
structure Readouts : Prop where
  allowed : ∀ᶠ r in 𝓝[>] (0 : ℝ), B.admitted r
  native : ∀ r (hr : B.admitted r) N, ∀ᶠ t : ℝ in 𝓝 0,
    ∃ hc : D3CountingMatter.chart (B.state r hr N t), Native q B r ⟨B.state r hr N t, hc⟩
  meter : ∀ r (hr : B.admitted r) N,
    P6703.energyUnit q.hbar * B.response r hr N D3CountingMatter.energy = B.sampled r hr N
  capacity : ∀ r (hr : B.admitted r) N,
    deriv (fun t => Geometry.capacity (B.state r hr N t).1) 0 =
      kappa • deriv (fun t => graphEnergy (B.state r hr N t)) 0
  finite : ∀ r (hr : B.admitted r) N,
    B.areaSlope r hr N + B.matterSlope r hr N = B.boundarySlope r hr N ∧
      B.boundarySlope r hr N = 0
  sample : ∀ r (hr : B.admitted r),
    Tendsto (B.sampled r hr) atTop (𝓝 (∫ y in B.region r, B.beam r y))
  integral : ∀ r, (2 * Real.pi / q.hbar) * (∫ y in B.region r, B.beam r y) = B.modular r
  bulk : ∀ r (hr : B.admitted r), Tendsto (B.matterSlope r hr) atTop (𝓝 (B.modular r))
  area : ∀ r (hr : B.admitted r), Tendsto (B.areaSlope r hr) atTop (𝓝 (-B.modular r))
  match_area : Tendsto (fun r : ℝ => r⁻¹ ^ 4 * (eta q * B.deficit r - B.cuts r))
    (𝓝[>] 0) (𝓝 0)
  nonzero : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ hr : B.admitted r, 0 < B.modular r ∧
      ∀ᶠ N in atTop, 0 < B.matterSlope r hr N ∧ B.areaSlope r hr N < 0
  physical : B.Stationary (eta q)
  control : ∀ c, B.Stationary c → c = eta q

theorem readouts : B.Readouts :=
  ⟨B.admission, B.finite_native, B.measured_energy, B.actual_capacity, B.finite_balance,
    B.sample_limit, B.integral_eq, B.matter_limit, B.cut_limit, B.calibrated_cut, B.visible,
    B.stationary, fun _ => B.unique_units⟩

end Ball

/-- All hypotheses are outputs here. The expanding chart has t > 0.
The escaping-sequence criterion concerns traces only. -/
structure Realization (q : Data) (Ψ : Charts q) : Prop where
  selected : ∀ l, Selected q l ↔ l = lapse q
  time : ∀ t, 0 < t → properTime q (scale q t) = t
  null : ∀ x ∈ domain, ∀ i s, pair (inverse q x) (ray q x i s) (ray q x i s) = 0
  positive : ∀ (x : E4) (hx : x ∈ domain) (v : E4), CurvedFutureUnit (tet q x hx) v →
    0 < pair (stress q x) v v
  geo : Geodesic q Ψ
  all_balls : ∀ x hx v hv, (geo.ball x hx v hv).Readouts
  regular : ∀ x ∈ domain, ∀ μ ν, ContDiffAt ℝ 3 (fun y => metric q y μ ν) x
  symmetric : ∀ x ∈ domain, ∀ a b, metric q x a b = metric q x b a
  left : ∀ x ∈ domain, metric q x * inverse q x = 1
  right : ∀ x ∈ domain, inverse q x * metric q x = 1
  source_symm : ∀ x ∈ domain, ∀ a b, stress q x a b = stress q x b a
  source_diff : ∀ x ∈ domain, ∀ μ ν, DifferentiableAt ℝ (fun y => stress q y μ ν) x
  conserved : ∀ x ∈ domain, ∀ i, covDiv (metric q) (inverse q) (stress q) x i = 0
  boundary : AsymptoticFlatnessLambdaZeroPremise (metric q) (inverse q) (stress q) domain

theorem prepared : ∀ q : Data, ∃ Ψ : Charts q, Realization q Ψ := by
  intro q
  refine ⟨charts q, ?_, fun _ ht => scale_clock q ht, ray_null q, energy_positive q,
    geodesic q, fun _ _ _ _ => Ball.readouts _, metric_smooth q,
    fun x _ => metric_symm q x, metric_left q, metric_right q, fun x _ => stress_symm q x,
    stress_diff q, conservation q, trace_boundary q⟩
  intro l
  exact ⟨fun hl => (selected_unique q).unique hl (lapse_selected q),
    fun he => he.symm ▸ lapse_selected q⟩


end SixBirdsQGGR.Continuum.Radiation
end
