import SixBirdsQGGR.Completion.NativeInterval
import SixBirdsQGGR.Completion.TemporalInterval
import SixBirdsQGGR.Verdict.OriginalNoiseAlternative

/-! The potential apparatus measures two radii on the same source.
Its difference recovers the calibrated derivative before classification. The decoder uses only
counts at r and 2r. The Newton calibration is a separate theorem. -/
noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
open MeasureTheory

namespace SixBirdsQGGR.Completion.Assay
open Verdict Verdict.ConcreteSemantics Integration.Stage4Argument

/-- Probability of a click when an independent uniform threshold on [0,1]
does not exceed the analog voltage. -/
def threshold (x : ℝ) : ℝ := (seeds (Set.Icc 0 x)).toReal

theorem seed_probability : IsProbabilityMeasure seeds := by
  constructor
  unfold seeds
  norm_num

theorem threshold_eq {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1) : threshold x = x := by
  have hs : Set.Icc (0:ℝ) x ⊆ Set.Icc 0 1 :=
    fun _ hy => ⟨hy.1, hy.2.trans h.2⟩
  rw [threshold, seeds, Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_self_of_subset_left hs, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal h.1]

namespace Potential

def voltage (s : ForceSource) (x : ℝ) :=
  -s.potential x / (s.separation * s.forceUnit)

def click (s : ForceSource) (b : Bool) : ℝ :=
  threshold (voltage s (if b then s.separation else 2 * s.separation))

theorem newton_deriv {s : ForceSource} (h : NewtonSourceLaw s) :
    deriv s.potential s.separation =
      s.coupling * s.massA * s.massB / s.separation^2 := by
  obtain ⟨_, _, _, hr, _, hv⟩ := h
  have eq : Filter.EventuallyEq (nhds s.separation) s.potential
      (fun r => -s.coupling * s.massA * s.massB / r) := by
    filter_upwards [lt_mem_nhds hr] with r hpos
    exact hv r hpos
  rw [eq.deriv_eq]
  have deriv := ((hasDerivAt_const s.separation (-s.coupling * s.massA * s.massB)).div
    (hasDerivAt_id' s.separation) hr.ne').deriv
  exact deriv.trans (by ring)

theorem contrast_voltage (m : Model) (h : NewtonSourceLaw m.force) :
    voltage m.force m.force.separation = forceSignal m ∧
    voltage m.force (2 * m.force.separation) = forceSignal m / 2 := by
  have hd := newton_deriv h
  obtain ⟨hc, ha, hb, hr, hu, hv⟩ := h
  have hn : 0 ≤ m.force.coupling * m.force.massA * m.force.massB / m.force.separation^2 :=
    by positivity
  unfold voltage forceSignal
  rw [hd, abs_of_nonneg hn, hv _ hr, hv _ (by positivity)]
  constructor <;> field_simp

theorem calibrated (m : Model) (h : NewtonSourceLaw m.force) (bound : forceSignal m ≤ 1) :
    (∀ b, 0 ≤ click m.force b ∧ click m.force b ≤ 1) ∧
    2 * (click m.force true - click m.force false) = forceSignal m := by
  obtain ⟨h₁,h₂⟩ := contrast_voltage m h
  have hp := h.2.2.2.2.1
  have hn : 0 ≤ forceSignal m := div_nonneg (abs_nonneg _) hp.le
  have ht : click m.force true = forceSignal m := by
    change threshold (voltage m.force m.force.separation) = _
    rw [h₁, threshold_eq ⟨hn,bound⟩]
  have hf : click m.force false = forceSignal m / 2 := by
    change threshold (voltage m.force (2*m.force.separation)) = _
    rw [h₂, threshold_eq (show 0 ≤ forceSignal m / 2 ∧ forceSignal m / 2 ≤ 1 from
      ⟨by linarith, by linarith⟩)]
  constructor
  · intro b
    cases b <;> simp only [ht,hf] <;> constructor <;> linarith
  · rw [ht, hf]; ring

end Potential

end SixBirdsQGGR.Completion.Assay
