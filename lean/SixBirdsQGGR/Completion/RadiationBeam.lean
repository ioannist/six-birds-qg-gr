import SixBirdsQGGR.Completion.RadiationBall

/-! Incoming energy in the observer chart. The kernel uses the registered normal-coordinate measure. -/

noncomputable section
open Filter Set Topology
namespace SixBirdsQGGR.Continuum.Radiation

open EinsteinGlobal

abbrev Disk := EuclideanSpace ℝ (Fin 3)

namespace Ball

variable {q : Data} (B : Ball q)

def event (z : Disk) : E4 := B.chart (fun i => z i)

theorem origin : B.event 0 = B.x := B.he.origin

def region (r : ℝ) : Set Disk := Metric.closedBall 0 (B.radius r)

def ready (z : Disk) : Prop :=
  ContinuousAt B.event z ∧ B.event z ∈ domain ∧
  ∀ i s, 0 < contraction q (B.event z) B.v i s

def admitted (r : ℝ) : Prop :=
  B.exactVolume r ∧ ∀ z ∈ B.region r, B.ready z

theorem ready_near : ∀ᶠ z in 𝓝 (0 : Disk), B.ready z := by
  have hc : ContDiffAt ℝ 3 B.event 0 := by
    have hu : ContDiffAt ℝ 3 (fun z : Disk => (fun i => z i)) 0 := by
      exact contDiffAt_pi.mpr fun i => (EuclideanSpace.proj i : Disk →L[ℝ] ℝ).contDiff.contDiffAt
    have he : ContDiffAt ℝ 3 B.chart 0 := contDiffAt_pi.mpr B.he.smooth
    exact he.comp 0 hu
  have hx : B.event 0 ∈ domain := B.origin ▸ B.hx
  have ha : ContinuousAt (fun z => scale q (B.event z 0)) 0 :=
    (scale_deriv q hx).continuousAt.comp (f := fun z : Disk => B.event z 0)
      ((continuous_apply 0).continuousAt.comp hc.continuousAt)
  have hp : ∀ᶠ z in 𝓝 (0 : Disk), ∀ (i : Fin 3) (s : Bool),
      0 < contraction q (B.event z) B.v i s := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro s
    have hp0 : 0 < contraction q (B.event 0) B.v i s := by
      rw [B.origin]
      exact contraction_pos q _ B.hx _ B.hv i s
    have hcont : ContinuousAt (fun z => contraction q (B.event z) B.v i s) 0 := by
      cases s <;> simp only [contraction_eq, Bool.false_eq_true, if_false, if_true] <;> fun_prop
    exact hcont.eventually (lt_mem_nhds hp0)
  filter_upwards [hc.eventually (by decide), hc.continuousAt.eventually
    (domain_open.eventually_mem hx), hp] with z h1 h2 h3
  exact ⟨h1.continuousAt, h2, h3⟩

theorem admission : ∀ᶠ r in 𝓝[>] (0 : ℝ), B.admitted r := by
  obtain ⟨d, hd, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp B.ready_near
  filter_upwards [B.volume, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hd))] with r hr hs
  have hs' : r < d / 2 := hs
  exact ⟨hr, fun _ hz => h (Metric.closedBall_subset_closedBall
    (show B.radius r ≤ d by linarith [hr.2.1]) hz)⟩

def window (r : ℝ) (z : Disk) := ((B.radius r) ^ 2 - ‖z‖ ^ 2) / (2 * B.radius r)

/-- Incoming number flux times observer energy, summed on all six rays. -/
def beam (r : ℝ) (z : Disk) : ℝ :=
  B.window r z * ∑ i : Fin 3, ∑ s : Bool,
    (redshift q (B.event z 0) * contraction q (B.event z) B.v i s) *
    (occupation q (B.event z 0) * contraction q (B.event z) B.v i s)

theorem beam_eq (r : ℝ) (z : Disk) :
    B.beam r z = B.window r z * pair (stress q (B.event z)) B.v B.v := by
  rw [beam, beam_identity]

theorem beam_cont {r : ℝ} (h : B.admitted r) : ContinuousOn (B.beam r) (B.region r) := by
  intro z hz
  obtain ⟨hc, hm, _⟩ := h.2 z hz
  have hs : ∀ μ ν, ContinuousAt (fun y => stress q (B.event y) μ ν) z :=
    fun μ ν => (stress_diff q _ hm μ ν).continuousAt.comp hc
  suffices ContinuousAt (B.beam r) z from this.continuousWithinAt
  simp only [show B.beam r = fun y => B.window r y *
    pair (stress q (B.event y)) B.v B.v from funext (B.beam_eq r), window, pair]
  have hr := h.1.1
  fun_prop (disch := positivity)

def modular (r : ℝ) :=
  selectedD3CurvedBallModular (stress q) B.chart B.v q.hbar (B.radius r)

theorem integral_eq (r : ℝ) :
    (2 * Real.pi / q.hbar) * (∫ z in B.region r, B.beam r z) = B.modular r := by
  simp only [beam_eq, window, region, event, modular, selectedD3CurvedBallModular]

end Ball


end SixBirdsQGGR.Continuum.Radiation
end
