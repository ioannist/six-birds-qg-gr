import SixBirdsQGGR.Completion.FrequencyPanel

/-! Original entanglement coordinate, with its exact closed interval,
positive and negative boundaries, and sampling loss. -/
noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 600000
open MeasureTheory

namespace SixBirdsQGGR.Completion.Tomography
open Process.LocalFrame Mediation.Classification Verdict Verdict.ConcreteSemantics

/-- Rational endpoints on a fixed grid. The input need not be positive. -/
def grid (y : ℝ) : ℚ := (⌊2000*y⌋ : ℚ) / 2000

def rounded (y : ℝ) : Records.Interval :=
  ⟨grid y - 1/400, grid y + 1/400⟩

theorem rounded_valid (y : ℝ) : (rounded y).WellFormed ∧
    (rounded y).hi - (rounded y).lo = (1/200 : ℚ) := by
  change grid y - 1/400 ≤ grid y + 1/400 ∧ grid y + 1/400 - (grid y - 1/400) = _
  exact ⟨by linarith, by ring⟩

theorem rounded_covers {x y : ℝ} (h : |y - x| ≤ 128 * (1/64000)) :
    (rounded y).Covers x := by
  have hlo := Int.floor_le (2000*y)
  have hhi := Int.lt_floor_add_one (2000*y)
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  simp only [Records.Interval.Covers, rounded, grid]
  push_cast
  constructor <;> linarith

def interval (ω : Outcome) : Records.Interval :=
  rounded (estimate (fun r => frequency (ω r)))

/-- Confidence holds on the entire two-qubit state space with one fixed
choice of settings, count, estimator and resolution. -/
theorem uniform_sampling (ρ : Density Local) :
    IsProbabilityMeasure (trial ρ) ∧
    (∀ ω : Outcome, (interval ω).WellFormed ∧
      (interval ω).hi - (interval ω).lo = (1/200 : ℚ)) ∧
    trial ρ {ω : Outcome | ¬ (interval ω).Covers (negativity (partialTranspose ρ.matrix))} ≤
      ENNReal.ofReal (1/100) := by
  refine ⟨panel_probability shots _ (click_unit ρ), fun _ => rounded_valid _,
    le_trans (measure_mono ?_) (simultaneous ρ)⟩
  intro ω hf ha
  exact hf (rounded_covers (estimate_error ρ (fun r => frequency (ω r)) ha))

/-- Original comparator on the actual native output. This controls the
probability of an incorrect sign. The classifier may decline to sign. -/
theorem native_gie_return (m : Model) :
    trial (FrozenCarrier.nativeOutput m.core m.point).marginalRight
      {ω : Outcome | ¬ thresholdCompatible
        (Records.scalar (some (interval ω)) (1/100) (1/1000))
        (entanglementSignal m) (1/100) (1/1000)} ≤ ENNReal.ofReal (1/100) := by
  let ρ := (FrozenCarrier.nativeOutput m.core m.point).marginalRight
  refine le_trans (measure_mono ?_) (uniform_sampling ρ).2.2
  intro ω hbad hcov
  apply hbad
  have h := Records.scalar_sound (some (interval ω)) (entanglementSignal m)
    (1/100) (1/1000) hcov
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h

end SixBirdsQGGR.Completion.Tomography
