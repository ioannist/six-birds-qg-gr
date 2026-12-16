import SixBirdsQGGR.Completion.RadiationVelocity

/-! Solve all short velocity paths at once by local inversion on the Banach space. -/

noncomputable section
open Filter Set Topology
namespace SixBirdsQGGR.Continuum.Radiation

open EinsteinGlobal
namespace Paths

variable (q : Data) (x : E4)

def homeo : OpenPartialHomeomorph P4 P4 :=
  (motion_smooth q x).toOpenPartialHomeomorph _ (motion_deriv q x) (by norm_num)

theorem source : (0 : P4) ∈ (homeo q x).source :=
  (motion_smooth q x).mem_toOpenPartialHomeomorph_source (motion_deriv q x) (by norm_num)

theorem target : (0 : P4) ∈ (homeo q x).target := by
  rw [← motion_zero q x]
  exact (homeo q x).map_source (source q x)

theorem inverse_smooth : ContDiffAt ℝ 3 (homeo q x).symm 0 := by
  rw [← motion_zero q x]
  exact (motion_smooth q x).to_localInverse (motion_deriv q x) (by norm_num)

def velocity (u : E4) : P4 := (homeo q x).symm (constant u)

theorem velocity_zero : velocity q x 0 = 0 := by
  unfold velocity
  conv_lhs => rw [map_zero, ← motion_zero q x]
  exact (homeo q x).left_inv (source q x)

theorem velocity_smooth : ContDiffAt ℝ 3 (velocity q x) 0 := by
  have hc : ContDiffAt ℝ 3 (homeo q x).symm (constant 0) := by
    rw [map_zero]
    exact inverse_smooth q x
  exact hc.comp 0 constant.contDiff.contDiffAt

/-- Uniqueness is needed for every contraction of this path and its
corresponding initial data, with no global inverse hypothesis. -/
structure Short (u : E4) : Prop where
  solves : motion q x (velocity q x u) = constant u
  small : ‖velocity q x u‖ < x 0
  unique : ∀ (W : P4) (v : E4), ‖W‖ ≤ ‖velocity q x u‖ →
    motion q x W = constant v → velocity q x v = W

theorem short_near (hx : x ∈ domain) : ∀ᶠ u in 𝓝 (0 : E4), Short q x u := by
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.mp ((homeo q x).open_source.mem_nhds (source q x))
  have hs : ∀ᶠ u in 𝓝 (0 : E4), ‖velocity q x u‖ < min ε (x 0) := by
    have hc := (velocity_smooth q x).continuousAt.norm
    have h : ‖velocity q x 0‖ < min ε (x 0) := by
      rw [velocity_zero, norm_zero]
      exact lt_min hε hx
    exact hc.eventually (gt_mem_nhds h)
  have ht : ∀ᶠ u in 𝓝 (0 : E4), constant u ∈ (homeo q x).target := by
    have h : constant 0 ∈ (homeo q x).target := by rw [map_zero]; exact target q x
    exact constant.continuous.continuousAt.eventually
      ((homeo q x).open_target.eventually_mem h)
  filter_upwards [hs, ht] with u hu htu
  obtain ⟨he, ht'⟩ := lt_min_iff.mp hu
  refine ⟨(homeo q x).right_inv htu, ht', ?_⟩
  intro W v hw heq
  have hm : W ∈ (homeo q x).source :=
    hball (by rw [Metric.mem_ball, dist_zero_right]; exact hw.trans_lt he)
  unfold velocity
  rw [← heq]
  exact (homeo q x).left_inv hm

end Paths


end SixBirdsQGGR.Continuum.Radiation
end
