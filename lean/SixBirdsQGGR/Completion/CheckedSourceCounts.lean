import SixBirdsQGGR.Completion.CheckedPulseResponse

/-! Binary readings with fixed finite resources and rational endpoint arithmetic. -/
noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
open MeasureTheory

namespace SixBirdsQGGR.Completion.Assay
open Verdict Verdict.ConcreteSemantics Integration.Stage4Argument

theorem count_real {N : ℕ} (ω : Tomography.Batch N) :
    (Adequacy.empFreq N ω : ℝ) = Tomography.frequency ω := by
  unfold Adequacy.empFreq Tomography.frequency
  push_cast
  rfl

namespace Potential

def shots : ℕ := 100000000
abbrev Outcome := Bool → Tomography.Batch shots

def trial (m : Model) : Measure Outcome := Tomography.panel shots (click m.force)

def estimate (ω : Outcome) : ℚ :=
  2 * (Adequacy.empFreq shots (ω true) - Adequacy.empFreq shots (ω false))

def interval (ω : Outcome) : Records.Interval :=
  ⟨estimate ω - 1/200, estimate ω + 1/200⟩

theorem valid (ω : Outcome) : (interval ω).WellFormed ∧
    (interval ω).hi - (interval ω).lo ≤ Adequacy.uniformResolution.force := by
  change estimate ω - 1/200 ≤ estimate ω + 1/200 ∧
    estimate ω + 1/200 - (estimate ω - 1/200) ≤ 1/100
  constructor <;> linarith

theorem sampling (m : Model) (h : NewtonSourceLaw m.force) (bound : forceSignal m ≤ 1) :
    IsProbabilityMeasure (trial m) ∧
    trial m {ω | ¬ (interval ω).Covers (forceSignal m)} ≤ ENNReal.ofReal (1/200) := by
  obtain ⟨hp,he⟩ := calibrated m h bound
  refine ⟨Tomography.panel_probability shots _ hp, (measure_mono ?_).trans
    ((Tomography.panel_confidence shots _ (1/1000) (by norm_num [shots]) hp
      (by norm_num)).trans ?_)⟩
  · intro ω hf ha
    apply hf
    obtain ⟨ht₁,ht₂⟩ := abs_le.mp (ha true)
    obtain ⟨hf₁,hf₂⟩ := abs_le.mp (ha false)
    simp only [Records.Interval.Covers,interval,estimate]
    push_cast
    rw [count_real,count_real]
    constructor <;> linarith
  · apply ENNReal.ofReal_le_ofReal
    norm_num [shots]

end Potential

namespace Pulse

def shots : ℕ := 10^84
abbrev Outcome := Unit → Tomography.Batch shots

def trial (m : Model) : Measure Outcome := Tomography.panel shots (fun _ => click m.spectral)

def estimate (ω : Outcome) : ℚ := 9/10^8 * Adequacy.empFreq shots (ω ())

def interval (ω : Outcome) : Records.Interval :=
  ⟨estimate ω - 5/10^48, estimate ω + 5/10^48⟩

theorem valid (ω : Outcome) : (interval ω).WellFormed ∧
    (interval ω).hi - (interval ω).lo ≤ Adequacy.uniformResolution.spectrum := by
  change estimate ω - 5/10^48 ≤ estimate ω + 5/10^48 ∧
    estimate ω + 5/10^48 - (estimate ω - 5/10^48) ≤ 1/10^47
  constructor <;> linarith

theorem sampling (m : Model) (hl : SpectralLaw m.spectral) (hs : Shape m.spectral) :
    IsProbabilityMeasure (trial m) ∧
    trial m {ω | ¬ (interval ω).Covers (predictedPSD m.spectral HybridSpectralTest.testedFrequency)}
      ≤ ENNReal.ofReal (1/400) := by
  obtain ⟨hp,he⟩ := calibrated m.spectral hl hs
  let p : Unit → ℝ := fun _ => click m.spectral
  refine ⟨Tomography.panel_probability shots p (fun _ => hp), (measure_mono ?_).trans
    ((Tomography.panel_confidence shots p (1/10^41) (by norm_num [shots]) (fun _ => hp)
      (by norm_num)).trans ?_)⟩
  · intro ω hf ha
    apply hf
    obtain ⟨h₁,h₂⟩ := abs_le.mp (ha ())
    dsimp only [p] at h₁ h₂
    simp only [Records.Interval.Covers,interval,estimate,he]
    push_cast
    rw [count_real]
    constructor <;> linarith
  · apply ENNReal.ofReal_le_ofReal
    norm_num [shots]

end Pulse

end SixBirdsQGGR.Completion.Assay
