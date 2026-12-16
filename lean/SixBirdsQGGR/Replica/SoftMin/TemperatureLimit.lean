import SixBirdsQGGR.Replica.SoftMin.Regimes

/-! The genuine one-sided epsilon→0+ limit, separately from totalized epsilon=0. -/
noncomputable section
open Filter Topology
namespace SixBirdsQGGR.Replica.FiniteSoftMin
variable {J : Type*} [Fintype J] [Nonempty J]

theorem positive_temperature_limit (C : J → ℝ) :
    Tendsto (fun ε : ℝ => freeEnergy C ε) (𝓝[>] (0 : ℝ)) (𝓝 (minimum C)) := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro δ hδ
  obtain ⟨η,hη,hηrule⟩ := positive_temperature_accuracy C δ hδ
  refine ⟨η,hη,?_⟩
  intro ε hε hdist
  have hp : (0 : ℝ) < ε := hε
  have he : ε < η := by simpa only [Real.dist_eq,sub_zero,abs_of_pos hp] using hdist
  simpa only [Real.dist_eq] using hηrule ε hp he

end SixBirdsQGGR.Replica.FiniteSoftMin
