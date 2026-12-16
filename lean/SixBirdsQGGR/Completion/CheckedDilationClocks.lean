import SixBirdsQGGR.Completion.CheckedSourcedWords

/-! Light-coordinate units for times and clock readings, c = 100. Ideal
symmetric transport contributes a common clock offset. The rate law is a
specified static model on each hold. No estimate for deviations from it. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped Matrix Kronecker ComplexOrder BigOperators
open Matrix
namespace SixBirdsQGGR.Completion.Gravity
open Verdict Verdict.ConcreteSemantics Mediation Process

def clockSite (i j : Qubit) : ℝ × ℝ :=
  (if i = 0 then -10 else 10, if j = 0 then 12 else -12)
def location (c : Qubit) : ℝ × ℝ := (0, if c = 0 then -12 else 12)
def swapped (c : Qubit) : Qubit := if c = 0 then 1 else 0
def radius (c i j : Qubit) := distance (clockSite i j) (location c)

theorem radii (c i j : Qubit) : radius c i j = if c = j then 26 else 10 := by
  fin_cases c <;> fin_cases i <;> fin_cases j <;>
    norm_num [radius,distance,clockSite,location,Real.sqrt_eq_iff_eq_sq]

def lapse (s : ForceSource) (b r : ℝ) : ℝ :=
  Real.sqrt (1 + 2 * b * s.potential r / 10000)
def slow (s : ForceSource) := lapse s 1 10
def fast (s : ForceSource) := lapse s 1 26
def hold (s : ForceSource) := 1 / (fast s - slow s)
def rate (s : ForceSource) (b : ℝ) (c i j : Qubit) := lapse s b (radius c i j)
def threshold (s : ForceSource) := hold s * fast s + 100
def trigger (s : ForceSource) (b : ℝ) (c i j : Qubit) :=
  threshold s - (hold s * rate s b c i j + 100)

theorem rates {s : ForceSource} (hs : UnitSource s) :
    0 < slow s ∧ slow s < fast s ∧ fast s < 1 := by
  unfold slow fast lapse
  rw [unit_potential hs (by norm_num : (0:ℝ) < 10),
    unit_potential hs (by norm_num : (0:ℝ) < 26)]
  refine ⟨Real.sqrt_pos.2 (by norm_num),Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)⟩

theorem hold_pos {s : ForceSource} (hs : UnitSource s) : 0 < hold s :=
  div_pos one_pos (sub_pos.2 (rates hs).2.1)

theorem hit (s : ForceSource) (b : ℝ) (c i j : Qubit) (t : ℝ) :
    hold s * rate s b c i j + 100 + t = threshold s ↔ t = trigger s b c i j := by
  unfold trigger
  constructor <;> intro h <;> linarith

theorem reversal {s : ForceSource} (hs : UnitSource s) (c i j : Qubit) :
    trigger s 1 c i j = if c = j then 0 else 1 := by
  rw [trigger,threshold,rate,radii]
  split
  · change hold s * fast s + 100 - (hold s * fast s + 100) = 0
    ring
  · change hold s * fast s + 100 - (hold s * slow s + 100) = 1
    have e : hold s * (fast s - slow s) = 1 :=
      div_mul_cancel₀ _ (sub_pos.2 (rates hs).2.1).ne'
    linarith

theorem no_delay (s : ForceSource) (c i j : Qubit) :
    trigger s 0 c i j = threshold s - (hold s + 100) := by
  simp [trigger,rate,lapse]

/-- The clock record holds all four readings. Between the holds, any
common free ticking would add the same scalar to every entry. -/
abbrev Record := Qubit → Qubit → ℝ
def initialRecord (s : ForceSource) (c : Qubit) : Record :=
  fun i j => hold s * rate s 1 c i j
def echoRecord (s : ForceSource) (c : Qubit) : Record :=
  initialRecord s c + initialRecord s (swapped c)

theorem exposed {s : ForceSource} (hs : UnitSource s) :
    Function.Injective (initialRecord s) := by
  intro c d h
  have t := congrFun (congrFun h 0) c
  have e : trigger s 1 c 0 c = trigger s 1 d 0 c := by
    unfold trigger
    unfold initialRecord at t
    rw [t]
  by_contra hc
  simp [reversal hs,Ne.symm hc] at e

theorem erased (s : ForceSource) (c : Qubit) :
    echoRecord s c = fun _ _ => hold s * (fast s + slow s) := by
  funext i j
  simp only [echoRecord,Pi.add_apply,initialRecord,rate,radii]
  fin_cases c <;> fin_cases j <;> norm_num [swapped,fast,slow] <;> ring

def finalTime (s : ForceSource) : ℝ := 2 + hold s + 200

theorem transport {s : ForceSource} (hs : UnitSource s) :
    (∀ i j, distance (clockSite i j) ((clockSite i j).1,0) < 100) ∧
    (∀ c, distance (location c) (location (swapped c)) < 100 ∧
          distance (location (swapped c)) (0,0) < 100) ∧
    1 + 100 + hold s + 100 < finalTime s ∧ 1 < finalTime s := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    apply (Real.sqrt_lt (by positivity) (by norm_num)).2
    fin_cases j <;> norm_num [clockSite]
  · intro c
    constructor <;> apply (Real.sqrt_lt (by positivity) (by norm_num)).2 <;>
      fin_cases c <;> norm_num [location,swapped]
  · unfold finalTime
    linarith
  · unfold finalTime
    linarith [hold_pos hs]

end SixBirdsQGGR.Completion.Gravity
