import SixBirdsQGGR.Completion.RadiationNative

/-! Measure the three reference-subtracted entropy derivatives and return the native energy. -/

noncomputable section
open Filter Set Topology
namespace SixBirdsQGGR.Continuum.Radiation

open EinsteinGlobal D3CountingMatter Stage2.NativeD3Bridge
open scoped Matrix ComplexOrder

namespace Ball

variable {q : Data} (B : Ball q) (r : ℝ) (hr : B.admitted r) (N : ℕ)

/-- The subtracted number is the entropy of the unperturbed D3 state. -/
def response (f : Parameter → ℝ) :=
  deriv (fun t => f (B.state r hr N t) - f base) 0

def areaSlope := B.response r hr N cut
def matterSlope := B.response r hr N bulkEntropy
def boundarySlope := B.response r hr N totalEntropy

theorem response_deriv (f : Parameter → ℝ) :
    B.response r hr N f = deriv (fun t => f (B.state r hr N t)) 0 := by
  exact deriv_sub_const (f base)

theorem measured_energy :
    P6703.energyUnit q.hbar * B.response r hr N D3CountingMatter.energy =
      B.sampled r hr N := by
  rw [response_deriv]
  unfold state
  rw [(energy_hasDerivAt base_chart _).deriv]
  exact B.physical_units r hr N

theorem bulk_slope :
    B.matterSlope r hr N = (2 * Real.pi / q.hbar) * B.sampled r hr N := by
  unfold matterSlope
  rw [response_deriv]
  unfold state
  rw [(bulk_hasDerivAt base_chart _).deriv]
  change D3CountingMatter.slope (1/10) * B.amplitude r hr N = _
  rw [h_tenth_slope, ← P6703.exact_energy_modular_units _ _ q.hh.ne', B.physical_units]

theorem cut_slope :
    B.areaSlope r hr N = B.response r hr N areaEntropy := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [B.finite_native r hr N] with t ht
  obtain ⟨_, h⟩ := ht
  have hb : areaEntropy base = cut base := registered_cut_area_return base_chart (by norm_num [base])
  exact congrArg₂ (· - ·) h.minimum.symm hb.symm

theorem finite_balance :
    B.areaSlope r hr N + B.matterSlope r hr N = B.boundarySlope r hr N ∧
      B.boundarySlope r hr N = 0 := by
  unfold boundarySlope matterSlope
  rw [cut_slope, response_deriv, response_deriv, response_deriv]
  constructor
  · unfold state
    rw [(total_hasDerivAt base_chart _).deriv, (area_hasDerivAt base_chart _).deriv,
      (bulk_hasDerivAt base_chart _).deriv]
  · exact base_stationary (B.direction r hr N) (B.lawful r hr N)

theorem actual_capacity :
    deriv (fun t => Geometry.capacity (B.state r hr N t).1) 0 =
      kappa • deriv (fun t => graphEnergy (B.state r hr N t)) 0 :=
  original_domain_return _ (B.lawful r hr N)

/-- Sampling is refined with the ball fixed. No derivative is moved through this limit. -/
theorem matter_limit : Tendsto (B.matterSlope r hr) atTop (𝓝 (B.modular r)) := by
  rw [← B.integral_eq r]
  apply ((B.sample_limit r hr).const_mul (2 * Real.pi / q.hbar)).congr'
  exact Eventually.of_forall fun j => (B.bulk_slope r hr j).symm

theorem cut_limit : Tendsto (B.areaSlope r hr) atTop (𝓝 (-B.modular r)) := by
  apply (B.matter_limit r hr).neg.congr'
  refine Eventually.of_forall fun j => ?_
  have h := B.finite_balance r hr j
  exact (eq_neg_of_add_eq_zero_left (h.1.trans h.2)).symm

end Ball


end SixBirdsQGGR.Continuum.Radiation
end
