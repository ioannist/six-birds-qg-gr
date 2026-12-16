import SixBirdsQGGR.Completion.RadiationPrepared

/-! Apply the original Einstein theorem on the whole expanding chart to the prepared data. -/

noncomputable section
open Filter Set Topology
namespace SixBirdsQGGR.Continuum.Radiation

open EinsteinGlobal

/-- The flat reference is fixed throughout. Verify the separate trace boundary
criterion on this same metric and source when specifying the constant. -/
theorem global_return :
    ∀ q : Data, (∃ Ψ : Charts q, Realization q Ψ) ∧
      ∃ c : ℝ, (∀ x ∈ domain, einstein (metric q) (inverse q) x + c • metric q x =
        (8 * Real.pi * q.GN) • stress q x) ∧ c = 0 := by
  intro q
  obtain ⟨Ψ, H⟩ := prepared q
  let center : E4 := ![1, 0, 0, 0]
  have hc : center ∈ domain := show (0 : ℝ) < 1 from zero_lt_one
  obtain ⟨c, _, returned⟩ :=
    global_einstein_lambda_return_from_geodesic_exp_and_d3_modular
      (metric q) (inverse q) (stress q) (fun _ => 0) domain domain_open domain_connected
      center hc (tet q) Ψ H.geo H.regular H.symmetric H.left H.right H.source_symm
      H.source_diff (fun _ _ => differentiableAt_const _) H.conserved
      (eta q) q.hbar q.GN (eta_pos q).ne' q.hh.ne' q.hG.ne' rfl
      (fun x hx v hv => (H.all_balls x hx v hv).physical)
  exact ⟨⟨Ψ, H⟩, c, returned, lambda_eq_zero_of_asymptotic_flatness_premise
    (metric q) (inverse q) (stress q) domain c q.GN H.right H.symmetric returned H.boundary⟩


end SixBirdsQGGR.Continuum.Radiation
end
