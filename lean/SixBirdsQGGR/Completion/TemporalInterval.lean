import SixBirdsQGGR.Completion.OrderInstrument

/-! No postselection. The decision to report a narrow interval on a
small branch depends on an independently justified preparation class.
Otherwise that branch receives the entire algebraic score range. -/
noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 600000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.Completion.Parity
open Process Mediation.Classification Verdict Verdict.ConcreteSemantics

open TemporalTest MeasureTheory

def counts (ω : Outcome) (s : Setting) : ℚ := Adequacy.empFreq shots (ω s)

theorem counts_real (ω : Outcome) (s : Setting) :
    (counts ω s : ℝ) = Tomography.frequency (ω s) := by
  unfold counts Adequacy.empFreq Tomography.frequency
  push_cast
  rfl

def scoreInterval (g : Bool) (u v : ℚ) : Records.Interval :=
  if 1/200 ≤ u then ⟨|8*v/u - 4| - 1/4, |8*v/u - 4| + 1/4⟩
  else if g then ⟨0,0⟩ else ⟨0,4⟩

def estimate (g : Bool) (ω : Outcome) : Records.Temporal := fun z =>
  ⟨⟨counts ω (z,false) - 1/10000, counts ω (z,false) + 1/10000⟩,
    scoreInterval g (counts ω (z,false)) (counts ω (z,true))⟩

theorem report_bounds (g : Bool) (ω : Outcome) (z : Fin 2) :
    ((estimate g ω z).mass.WellFormed ∧ (estimate g ω z).absCHSH.WellFormed) ∧
    (estimate g ω z).mass.hi - (estimate g ω z).mass.lo ≤ (1/10 : ℚ) ∧
    (g = true → (estimate g ω z).absCHSH.hi - (estimate g ω z).absCHSH.lo ≤ (1/2 : ℚ)) := by
  unfold estimate
  simp only [Records.Interval.WellFormed]
  unfold scoreInterval
  split_ifs with h h' <;> simp only <;> refine ⟨⟨?_,?_⟩, ?_, ?_⟩
  all_goals first | linarith | intro hg; first | contradiction | linarith

theorem payoff (m : Model) (z : Fin 2) :
    |bellScore m m.point z| ≤ 4 ∧
    (4 + bellScore m m.point z) * bellMass m m.point z =
      8 * win (temporalSelected m m.point z) := by
  obtain ⟨hw,hw',eq⟩ := game_law _ (selected_pos m z)
  unfold bellScore bellMass conditionalCHSH
  rcases (hw.trans hw').eq_or_lt with h0 | hp
  · have e := le_antisymm (hw'.trans h0.ge) hw
    rw [← h0, e, div_zero, abs_zero, mul_zero, mul_zero]
    norm_num
  · refine ⟨abs_le.mpr ⟨(le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩, ?_⟩
    · linarith
    · linarith
    · rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hp)]
      exact eq.symm

/-- Uniform error on the reported branch. Only the empirical
denominator needs a lower bound. -/
theorem ratio_error {u v p w b : ℝ} (hu : 1/200 ≤ u)
    (hu' : |u-p| ≤ 1/20000) (hv' : |v-w| ≤ 1/20000)
    (hb : |b| ≤ 4) (identity : (4+b)*p = 8*w) :
    |(|8*v/u - 4| - |b|)| ≤ 1/4 := by
  have up : 0 < u := by linarith
  have ha : |4+b| ≤ 8 := (abs_add_le _ _).trans (by rw [abs_of_pos (by norm_num : (0:ℝ)<4)]; linarith)
  have he : |(4+b)*(u-p)| ≤ 8*(1/20000) := by
    rw [abs_mul]
    exact mul_le_mul ha hu' (abs_nonneg _) (by norm_num)
  obtain ⟨hl,hh⟩ := abs_le.mp he
  obtain ⟨vl,vh⟩ := abs_le.mp hv'
  have low : 4 + b - 1/4 ≤ 8*v/u := (le_div_iff₀ up).mpr (by linarith)
  have high : 8*v/u ≤ 4 + b + 1/4 := (div_le_iff₀ up).mpr (by linarith)
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem score_covers (m : Model) (g : Bool) (hg : g = true → Gap m)
    (z : Fin 2) (u v : ℚ) (hu : |(u:ℝ) - bellMass m m.point z| ≤ 1/20000)
    (hv : |(v:ℝ) - win (temporalSelected m m.point z)| ≤ 1/20000) :
    (scoreInterval g u v).Covers |bellScore m m.point z| := by
  obtain ⟨hb,eq⟩ := payoff m z
  unfold scoreInterval
  split_ifs with h h'
  · have hu₀ : (1/200 : ℝ) ≤ u := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h
    obtain ⟨hl,hh⟩ := abs_le.mp (ratio_error hu₀ hu hv hb eq)
    simp only [Records.Interval.Covers]
    push_cast
    constructor <;> linarith
  · have hu₀ : (u:ℝ) < 1/200 := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        (Rat.cast_lt (K := ℝ)).mpr (lt_of_not_ge h)
    have hz : bellMass m m.point z = 0 := (hg h' z).resolve_right (by
      linarith [(abs_le.mp hu).1])
    have e : bellScore m m.point z = 0 := by
      unfold bellScore conditionalCHSH
      rw [show mass (temporalSelected m m.point z) = 0 from hz, div_zero]
    norm_num [Records.Interval.Covers, e]
  · simpa only [Records.Interval.Covers, Rat.cast_zero, Rat.cast_ofNat] using
      And.intro (abs_nonneg (bellScore m m.point z)) hb

theorem enclosure (m : Model) (g : Bool) (hg : g = true → Gap m) (ω : Outcome)
    (h : Tomography.Accurate (click m) (1/20000) ω) :
    Records.temporalCovers (some (estimate g ω)) m := by
  intro z
  have hu : |(counts ω (z,false) : ℝ) - bellMass m m.point z| ≤ 1/20000 := by
    rw [counts_real]
    exact h (z,false)
  have hv : |(counts ω (z,true) : ℝ) - win (temporalSelected m m.point z)| ≤ 1/20000 := by
    rw [counts_real]
    exact h (z,true)
  refine ⟨?_, score_covers m g hg z _ _ hu hv⟩
  obtain ⟨hl,hh⟩ := abs_le.mp hu
  simp only [estimate, Records.Interval.Covers]
  push_cast
  constructor <;> linarith

theorem joint_sampling (m : Model) (g : Bool) (hg : g = true → Gap m) :
    IsProbabilityMeasure (trial m) ∧
    (∀ ω : Outcome, ∀ z : Fin 2,
      ((estimate g ω z).mass.WellFormed ∧ (estimate g ω z).absCHSH.WellFormed) ∧
      (estimate g ω z).mass.hi - (estimate g ω z).mass.lo ≤ (1/10 : ℚ) ∧
      (g = true → (estimate g ω z).absCHSH.hi - (estimate g ω z).absCHSH.lo ≤ (1/2 : ℚ))) ∧
    trial m {ω : Outcome | ¬ Records.temporalCovers (some (estimate g ω)) m} ≤
      ENNReal.ofReal (1/100) := by
  refine ⟨Tomography.panel_probability shots _ (click_unit m), report_bounds g,
    le_trans (measure_mono ?_) (simultaneous m)⟩
  intro ω hf ha
  exact hf (enclosure m g hg ω ha)

theorem temporal_return (m : Model) (g : Bool) (hg : g = true → Gap m) (ready : Bool) :
    trial m {ω : Outcome | ¬ temporalCompatible (Records.temporal ready
      (some (estimate g ω))) m} ≤ ENNReal.ofReal (1/100) := by
  refine le_trans (measure_mono ?_) (joint_sampling m g hg).2.2
  intro ω hf hc
  exact hf (Records.temporal_sound ready (some (estimate g ω)) m hc)

end SixBirdsQGGR.Completion.Parity
