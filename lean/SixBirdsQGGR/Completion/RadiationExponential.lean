import SixBirdsQGGR.Completion.RadiationTrajectory

/-! Affine reparametrization in a neighborhood of each time, including the origin. -/

noncomputable section
open Filter Set Topology
namespace SixBirdsQGGR.Continuum.Radiation

open EinsteinGlobal
namespace Paths

variable {q : Data} {x u : E4} {c t : ℝ}

theorem relative_time (ht : |t| < c) : |t / c| < 1 := by
  have hc := (abs_nonneg _).trans_lt ht
  rw [abs_div, abs_of_pos hc]
  exact (div_lt_one hc).mpr ht

theorem Short.position (hu : Short q x (c • u)) (ht : |t| < c) :
    endpoint q x (t • u) = flow x (velocity q x (c • u)) (t / c) := by
  have hc := (abs_nonneg _).trans_lt ht
  rw [← hu.endpoint_eq (relative_time ht).le, smul_smul, div_mul_cancel₀ _ hc.ne']

theorem Short.dposition (hu : Short q x (c • u)) (ht : |t| < c) (μ : Fin 4) :
    HasDerivAt (fun s : ℝ => endpoint q x (s • u) μ)
      (vAt (velocity q x (c • u)) (t / c) μ * (1 / c)) t := by
  have h := (flow_deriv x (velocity q x (c • u)) (t / c) μ).comp t
    ((hasDerivAt_id' t).div_const c)
  apply h.congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht)] with s hs
  exact congrArg (fun y : E4 => y μ) (hu.position hs)

theorem Short.ddposition (hu : Short q x (c • u)) (ht : |t| < c) (μ : Fin 4) :
    deriv (deriv (fun s : ℝ => endpoint q x (s • u) μ)) t =
      accel q x (velocity q x (c • u)) (t / c) μ * (1 / c) * (1 / c) := by
  have h := ((hu.velocity_deriv (relative_time ht) μ).comp t
    ((hasDerivAt_id' t).div_const c)).mul_const (1 / c)
  apply HasDerivAt.deriv
  apply h.congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht)] with s hs
  exact (hu.dposition hs μ).deriv

theorem Short.radial_ode (hu : Short q x (c • u)) (ht : |t| < c) (μ : Fin 4) :
    deriv (deriv (fun s : ℝ => endpoint q x (s • u) μ)) t +
      ∑ α : Fin 4, ∑ β : Fin 4,
        christoffel (metric q) (inverse q) μ α β (endpoint q x (t • u)) *
          deriv (fun s : ℝ => endpoint q x (s • u) α) t *
          deriv (fun s : ℝ => endpoint q x (s • u) β) t = 0 := by
  have h := hu.ode (_root_.abs_le.mp (relative_time ht).le) μ
  have d := fun α => (hu.dposition ht α).deriv
  rw [hu.ddposition ht μ, hu.position ht]
  simp_rw [d]
  have aux := congrArg (fun z : ℝ => z * (1 / c) * (1 / c)) h
  simp only [add_mul, Finset.sum_mul, zero_mul] at aux
  rw [← aux]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Short.radial_initial (hu : Short q x (c • u)) (hc : 0 < c) (μ : Fin 4) :
    HasDerivAt (fun s : ℝ => endpoint q x (s • u) μ) (u μ) 0 := by
  have h := hu.dposition (t := 0) (by rwa [abs_zero]) μ
  rw [zero_div, hu.initial, Pi.smul_apply, smul_eq_mul] at h
  convert h using 1
  field_simp [hc.ne']

/-- The extra time needed to differentiate exists throughout an open ball. -/
theorem enlarge {w : Fin 3 → ℝ} {R : ℝ} (h : ‖t • w‖ < R) :
    ∃ c : ℝ, |t| < c ∧ ‖c • w‖ < R := by
  have he : ‖|t| • w‖ < R := by
    simpa [norm_smul, Real.norm_eq_abs] using h
  have hopen : IsOpen {b : ℝ | ‖b • w‖ < R} :=
    isOpen_lt (continuous_id.smul continuous_const).norm continuous_const
  have hsmall : ∀ᶠ c in 𝓝[>] |t|, ‖c • w‖ < R :=
    (hopen.eventually_mem he).filter_mono nhdsWithin_le_nhds
  exact (eventually_mem_nhdsWithin.and hsmall).exists

end Paths


end SixBirdsQGGR.Continuum.Radiation
end
