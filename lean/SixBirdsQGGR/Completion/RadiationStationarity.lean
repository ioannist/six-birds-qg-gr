import SixBirdsQGGR.Completion.RadiationArea

/-! Return both finite limits before shrinking the physical ball. The nonzero signal fixes the units. -/

noncomputable section
open Filter Set Topology
namespace SixBirdsQGGR.Continuum.Radiation

namespace Ball

variable {q : Data} (B : Ball q)

open Classical in
def cuts (r : ℝ) :=
  if hr : B.admitted r then limUnder atTop (B.areaSlope r hr) else 0

open Classical in
def matter (r : ℝ) :=
  if hr : B.admitted r then limUnder atTop (B.matterSlope r hr) else 0

theorem limits {r : ℝ} (hr : B.admitted r) :
    B.cuts r = -B.modular r ∧ B.matter r = B.modular r := by
  unfold cuts matter
  rw [dif_pos hr, dif_pos hr]
  exact ⟨(B.cut_limit r hr).limUnder_eq, (B.matter_limit r hr).limUnder_eq⟩

theorem balance {r : ℝ} (hr : B.admitted r) : B.cuts r + B.matter r = 0 := by
  have ha := B.cut_limit r hr
  have hm := B.matter_limit r hr
  rw [← (B.limits hr).1] at ha
  rw [← (B.limits hr).2] at hm
  refine tendsto_nhds_unique (ha.add hm) (tendsto_const_nhds.congr' ?_)
  refine Eventually.of_forall fun j => ?_
  have h := B.finite_balance r hr j
  exact (h.1.trans h.2).symm

theorem calibrated_cut :
    Tendsto (fun r : ℝ => r⁻¹ ^ 4 * (eta q * B.deficit r - B.cuts r))
      (𝓝[>] 0) (𝓝 0) := by
  have hc : Tendsto (fun r : ℝ => r⁻¹ ^ 4 * B.cuts r) (𝓝[>] 0) (𝓝 (-B.signal)) := by
    apply B.radiation_limit.neg.congr'
    filter_upwards [B.admission] with r hr
    simp only [(B.limits hr).1, mul_neg]
  have h := B.area_limit.sub hc
  rw [sub_self] at h
  simpa only [mul_sub] using h

def Stationary (c : ℝ) : Prop :=
  Tendsto (fun r : ℝ => r⁻¹ ^ 4 * (c * B.deficit r + B.modular r))
      (𝓝[>] 0) (𝓝 0)

theorem stationary : B.Stationary (eta q) := by
  apply B.calibrated_cut.congr'
  filter_upwards [B.admission] with r hr
  have he := eq_neg_of_add_eq_zero_left (B.balance hr)
  rw [he, (B.limits hr).2, sub_neg_eq_add]

theorem unique_units {c : ℝ} (h : B.Stationary c) : c = eta q := by
  have hu := eta_pos q
  have hn := B.signal_positive
  have ht := (B.area_limit.const_mul (c / eta q)).add B.radiation_limit
  have hzero : c / eta q * -B.signal + B.signal = 0 := by
    apply tendsto_nhds_unique ht
    apply h.congr'
    refine Eventually.of_forall fun r => ?_
    field_simp
  field_simp at hzero
  nlinarith

theorem visible :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ hr : B.admitted r, 0 < B.modular r ∧
      ∀ᶠ N in atTop, 0 < B.matterSlope r hr N ∧ B.areaSlope r hr N < 0 := by
  filter_upwards [B.admission, B.radiation_limit.eventually (lt_mem_nhds B.signal_positive)]
    with r hr hp
  have hmod : 0 < B.modular r := pos_of_mul_pos_right hp (by positivity)
  exact ⟨hr, hmod, ((B.matter_limit r hr).eventually (lt_mem_nhds hmod)).and
    ((B.cut_limit r hr).eventually (gt_mem_nhds (neg_lt_zero.mpr hmod)))⟩

end Ball


end SixBirdsQGGR.Continuum.Radiation
end
