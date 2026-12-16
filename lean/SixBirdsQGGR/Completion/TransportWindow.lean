import SixBirdsQGGR.Completion.CheckedSourcedHeadline

/-! All times use light units with the end of transport at zero.
There is one threshold for both interventions and all four clocks.
The hold durations are fixed at design time. -/
noncomputable section
set_option smartUnfolding false
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped Matrix Kronecker ComplexOrder BigOperators
open Matrix
namespace SixBirdsQGGR.Completion.Gravity
open Verdict Verdict.ConcreteSemantics Mediation Process

def instant (s : ForceSource) (b : ℝ) (c i j : Qubit) : ℝ :=
  threshold s + 1 - (hold s * rate s b c i j + 100)

def finishTime (s : ForceSource) : ℝ := finalTime s + 1

theorem shifted (s : ForceSource) (b : ℝ) (c i j : Qubit) :
    instant s b c i j = trigger s b c i j + 1 := by
  unfold instant trigger
  ring

theorem crossing (s : ForceSource) (b : ℝ) (c i j : Qubit) (t : ℝ) :
    hold s * rate s b c i j + 100 + t = threshold s + 1 ↔ t = instant s b c i j := by
  unfold instant
  constructor <;> intro h <;> linarith

theorem slow_fast_interval {s : ForceSource} (hs : UnitSource s) {b : ℝ}
    (hb : b ∈ Set.Icc (0:ℝ) 1) (c i j : Qubit) :
    slow s ≤ rate s b c i j ∧ rate s b c i j ≤ 1 := by
  obtain ⟨hl,hu⟩ := hb
  unfold slow rate
  rw [radii]
  split <;> unfold lapse
  all_goals
    simp only [unit_potential hs (by norm_num : (0:ℝ) < 10),
      unit_potential hs (by norm_num : (0:ℝ) < 26)]
    constructor
    · apply Real.sqrt_le_sqrt
      linarith
    · rw [Real.sqrt_le_iff]
      constructor <;> linarith

theorem normalized_loss {s : ForceSource} (hs : UnitSource s) :
    0 < hold s * (1-fast s) ∧ hold s * (1-fast s) < 5/8 := by
  obtain ⟨h0,h1,h2⟩ := rates hs
  have g : 0 < fast s - slow s := sub_pos.mpr h1
  have p : 0 < 1 + fast s := by linarith
  have e : 8*(1-fast s)*(1+fast s) = 5*(fast s-slow s)*(fast s+slow s) := by
    have a : fast s ^ 2 = 1 - 1/130000 := by
      unfold fast lapse
      rw [unit_potential hs (by norm_num : (0:ℝ) < 26),Real.sq_sqrt (by norm_num)]
      norm_num
    have d : slow s ^ 2 = 1 - 1/50000 := by
      unfold slow lapse
      rw [unit_potential hs (by norm_num : (0:ℝ) < 10),Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  have u : 8*(1-fast s) < 5*(fast s-slow s) := by
    apply lt_of_mul_lt_mul_right _ p.le
    rw [e]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have he : hold s * (fast s - slow s) = 1 := div_mul_cancel₀ _ g.ne'
  exact ⟨mul_pos (hold_pos hs) (sub_pos.mpr h2),by
    linarith only [mul_lt_mul_of_pos_left u (hold_pos hs),he]⟩

theorem off_instant (s : ForceSource) (c i j : Qubit) :
    instant s 0 c i j = 1 - hold s * (1-fast s) := by
  rw [shifted,no_delay,threshold]
  ring

theorem on_instant {s : ForceSource} (hs : UnitSource s) (c i j : Qubit) :
    instant s 1 c i j = if c = j then 1 else 2 := by
  rw [shifted,reversal hs]
  split <;> norm_num

theorem timing_window {s : ForceSource} (hs : UnitSource s) {b : ℝ}
    (hb : b ∈ Set.Icc (0:ℝ) 1) (c i j : Qubit) :
    3/8 < instant s b c i j ∧ instant s b c i j ≤ 2 ∧
      instant s b c i j + 100 + hold s + 100 < finishTime s := by
  obtain ⟨hl,hu⟩ := slow_fast_interval hs hb c i j
  have ht := hold_pos hs
  have he : hold s * (fast s - slow s) = 1 :=
    div_mul_cancel₀ _ (sub_pos.mpr (rates hs).2.1).ne'
  unfold instant threshold finishTime finalTime
  refine ⟨?_,?_,?_⟩
  · linarith only [(normalized_loss hs).2,mul_le_mul_of_nonneg_left hu ht.le]
  all_goals linarith only [he,mul_le_mul_of_nonneg_left hl ht.le]

/-- Every partial first hold, and every partial transport offset, lie
strictly below the set point. -/
theorem before_arrival {s : ForceSource} (hs : UnitSource s) {b : ℝ}
    (hb : b ∈ Set.Icc (0:ℝ) 1) (c i j : Qubit) (u δ : ℝ)
    (hu : u ≤ hold s) (hd : δ ≤ 100) :
    u * rate s b c i j + δ < threshold s + 1 := by
  have hp := (rates hs).1.trans_le (slow_fast_interval hs hb c i j).1
  have h := (timing_window hs hb c i j).1
  unfold instant at h
  linarith only [h,hd,mul_le_mul_of_nonneg_right hu hp.le]

theorem off_window {s : ForceSource} (hs : UnitSource s) :
    3/8 < 1 - hold s * (1-fast s) ∧ 1 - hold s * (1-fast s) < 1 := by
  obtain ⟨hl,hu⟩ := normalized_loss hs
  constructor <;> linarith

theorem flight_window {s : ForceSource} (hs : UnitSource s) :
    (∀ i j, distance (clockSite i j) ((clockSite i j).1,0) < 100) ∧
    (∀ c, distance (location c) (location (swapped c)) < 100 ∧
          distance (location (swapped c)) (0,0) < 100) ∧
    2 + 100 + hold s + 100 < finishTime s ∧ 2 < finishTime s := by
  obtain ⟨ha,hb,hc,hd⟩ := transport hs
  unfold finishTime
  exact ⟨ha,hb,by linarith,by linarith⟩

end SixBirdsQGGR.Completion.Gravity
