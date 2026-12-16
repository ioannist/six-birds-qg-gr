import SixBirdsQGGR.Completion.RadiationBeam

/-! Finite quadrature from spatial partitions chosen before evaluating the incoming radiation. -/

noncomputable section
open Filter Set Topology
namespace SixBirdsQGGR.Continuum.Radiation

open MeasureTheory

namespace Ball

variable {q : Data} (B : Ball q)

/-- Quantize locations, independently of all observed energies. The origin is the first site. -/
def mesh (r : ℝ) (hr : B.admitted r) (N : ℕ) : SimpleFunc Disk Disk :=
  SimpleFunc.approxOn id measurable_id (B.region r) 0
    (Metric.mem_closedBall_self hr.1.1.le) N

theorem mesh_mem (r : ℝ) (hr : B.admitted r) (N : ℕ) (z : Disk) :
    B.mesh r hr N z ∈ B.region r := SimpleFunc.approxOn_mem ..

def weight (r : ℝ) (M : SimpleFunc Disk Disk) (z : Disk) : ℝ :=
  (MeasureTheory.volume.restrict (B.region r)).real (M ⁻¹' {z})

def sampled (r : ℝ) (hr : B.admitted r) (N : ℕ) : ℝ :=
  ∑ z ∈ (B.mesh r hr N).range, B.weight r (B.mesh r hr N) z * B.beam r z

theorem partition_sum (r : ℝ) (M : SimpleFunc Disk Disk) (f : Disk → ℝ) :
    (∑ z ∈ M.range, B.weight r M z * f z) = ∫ y in B.region r, f (M y) := by
  classical
  let μ := MeasureTheory.volume.restrict (B.region r)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (isCompact_closedBall (0 : Disk) (B.radius r)).measure_lt_top.ne
  let F (z : Disk) := (M ⁻¹' {z}).indicator (fun _ => f z)
  have he (y : Disk) : f (M y) = ∑ z ∈ M.range, F z y := by
    simp [F, indicator, M.mem_range_self y]
  have hi (z : Disk) : Integrable (F z) μ :=
    (integrable_const _).indicator (M.measurableSet_fiber z)
  simp_rw [he]
  rw [integral_finset_sum M.range (f := F) (μ := μ) (fun z _ => hi z)]
  apply Finset.sum_congr rfl
  intro z _
  unfold F
  rw [integral_indicator_const _ (M.measurableSet_fiber z), smul_eq_mul]
  rfl

theorem weight_mass (r : ℝ) (M : SimpleFunc Disk Disk) :
    (∑ z ∈ M.range, B.weight r M z) = MeasureTheory.volume.real (B.region r) := by
  simpa using B.partition_sum r M (fun _ => 1)

theorem sample_limit (r : ℝ) (hr : B.admitted r) :
    Tendsto (B.sampled r hr) atTop (𝓝 (∫ y in B.region r, B.beam r y)) := by
  have hk : IsCompact (B.region r) := isCompact_closedBall _ _
  haveI : IsFiniteMeasure (MeasureTheory.volume.restrict (B.region r)) :=
    isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  have hc := B.beam_cont hr
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hc
  suffices Tendsto (fun N => ∫ y in B.region r, B.beam r (B.mesh r hr N y))
      atTop (𝓝 (∫ y in B.region r, B.beam r y)) by
    exact this.congr' (Eventually.of_forall fun N =>
      (B.partition_sum r (B.mesh r hr N) (B.beam r)).symm)
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · intro N
    exact ((B.mesh r hr N).map (B.beam r)).measurable.aestronglyMeasurable
  · exact integrable_const _
  · intro N
    exact Eventually.of_forall fun y => hC _ (B.mesh_mem r hr N y)
  · filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
    have hm : Tendsto (fun N => B.mesh r hr N z) atTop (𝓝 z) :=
      SimpleFunc.tendsto_approxOn measurable_id (Metric.mem_closedBall_self hr.1.1.le)
        (subset_closure hz)
    exact (hc z hz).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hm
        (Eventually.of_forall fun N => B.mesh_mem r hr N z))

end Ball


end SixBirdsQGGR.Continuum.Radiation
end
