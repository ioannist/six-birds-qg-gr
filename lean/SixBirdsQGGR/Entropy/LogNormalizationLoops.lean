import SixBirdsQGGR.Entropy.LogNormalizationArithmetic

/-! The two original normalization while loops, in their original order.
Each state contains an exact positive rational and a signed integer counter.
Well-founded recursion proves termination; finite traces retain every guard and
update. This models rational/integer operations, not a Python interpreter. -/
namespace SixBirdsQGGR.LogCertificate.Normalization

structure State where
  current : ℚ
  exponent : ℤ
  positive : 0<current
  deriving DecidableEq

def State.value (s : State) : ℚ := s.current*(2:ℚ)^s.exponent
def initial (x : ℚ) (hx : 0<x) : State := ⟨x,0,hx⟩
def lowStep (s : State) : State := ⟨2*s.current,s.exponent-1,by nlinarith [s.positive]⟩
def highStep (s : State) : State := ⟨s.current/2,s.exponent+1,div_pos s.positive (by norm_num)⟩

theorem lowStep_value (s : State) : (lowStep s).value=s.value := by
  simp only [State.value,lowStep,zpow_sub₀ (by norm_num : (2:ℚ)≠0),zpow_one]
  ring

theorem highStep_value (s : State) : (highStep s).value=s.value := by
  simp only [State.value,highStep,zpow_add₀ (by norm_num : (2:ℚ)≠0),zpow_one]
  ring

def lowLoop (s : State) : State :=
  if h : s.current<1 then lowLoop (lowStep s) else s
termination_by (dyadicIndex s.current).natAbs
decreasing_by exact low_step_measure s.current s.positive h

def highLoop (s : State) : State :=
  if h : 2≤s.current then highLoop (highStep s) else s
termination_by (dyadicIndex s.current).natAbs
decreasing_by exact high_step_measure s.current s.positive h

inductive LowRuns : State → State → ℕ → Prop where
  | stop (s : State) (guard : ¬s.current<1) : LowRuns s s 0
  | step {s t : State} {n : ℕ} (guard : s.current<1) (tail : LowRuns (lowStep s) t n) :
      LowRuns s t (n+1)

inductive HighRuns : State → State → ℕ → Prop where
  | stop (s : State) (guard : ¬2≤s.current) : HighRuns s s 0
  | step {s t : State} {n : ℕ} (guard : 2≤s.current) (tail : HighRuns (highStep s) t n) :
      HighRuns s t (n+1)

theorem lowLoop_trace (s : State) : ∃ n,LowRuns s (lowLoop s) n := by
  rw [lowLoop]
  split_ifs with h
  · obtain ⟨n,hn⟩ := lowLoop_trace (lowStep s)
    exact ⟨n+1,LowRuns.step h hn⟩
  · exact ⟨0,LowRuns.stop s h⟩
termination_by (dyadicIndex s.current).natAbs
decreasing_by exact low_step_measure s.current s.positive h

theorem highLoop_trace (s : State) : ∃ n,HighRuns s (highLoop s) n := by
  rw [highLoop]
  split_ifs with h
  · obtain ⟨n,hn⟩ := highLoop_trace (highStep s)
    exact ⟨n+1,HighRuns.step h hn⟩
  · exact ⟨0,HighRuns.stop s h⟩
termination_by (dyadicIndex s.current).natAbs
decreasing_by exact high_step_measure s.current s.positive h

theorem LowRuns.value_eq {s t : State} {n : ℕ} (h : LowRuns s t n) : t.value=s.value := by
  induction h with
  | stop => rfl
  | @step s t n hg ht ih => exact ih.trans (lowStep_value s)

theorem HighRuns.value_eq {s t : State} {n : ℕ} (h : HighRuns s t n) : t.value=s.value := by
  induction h with
  | stop => rfl
  | @step s t n hg ht ih => exact ih.trans (highStep_value s)

theorem LowRuns.lower {s t : State} {n : ℕ} (h : LowRuns s t n) : 1≤t.current := by
  induction h with
  | stop s hg => exact le_of_not_gt hg
  | step hg ht ih => exact ih

theorem LowRuns.below_two {s t : State} {n : ℕ} (h : LowRuns s t n)
    (hs : s.current<2) : t.current<2 := by
  induction h with
  | stop => exact hs
  | @step s t n hg ht ih => exact ih (by change 2*s.current<2; linarith)

theorem HighRuns.upper {s t : State} {n : ℕ} (h : HighRuns s t n) : t.current<2 := by
  induction h with
  | stop s hg => exact lt_of_not_ge hg
  | step hg ht ih => exact ih

theorem HighRuns.lower {s t : State} {n : ℕ} (h : HighRuns s t n)
    (hs : 1≤s.current) : 1≤t.current := by
  induction h with
  | stop => exact hs
  | @step s t n hg ht ih => exact ih (by change 1≤s.current/2; linarith)

theorem LowRuns.exponent_eq {s t : State} {n : ℕ} (h : LowRuns s t n) :
    t.exponent=s.exponent-(n:ℤ) := by
  induction h with
  | stop => simp
  | @step s t n hg ht ih => change t.exponent=s.exponent-1-(n:ℤ) at ih; omega

theorem HighRuns.exponent_eq {s t : State} {n : ℕ} (h : HighRuns s t n) :
    t.exponent=s.exponent+(n:ℤ) := by
  induction h with
  | stop => simp
  | @step s t n hg ht ih => change t.exponent=s.exponent+1+(n:ℤ) at ih; omega

theorem LowRuns.index_eq {s t : State} {n : ℕ} (h : LowRuns s t n) :
    dyadicIndex t.current=dyadicIndex s.current+(n:ℤ) := by
  induction h with
  | stop => simp
  | @step s t n hg ht ih =>
      change dyadicIndex t.current=dyadicIndex (2*s.current)+(n:ℤ) at ih
      rw [dyadicIndex_mul_two s.current s.positive] at ih
      omega

theorem HighRuns.index_eq {s t : State} {n : ℕ} (h : HighRuns s t n) :
    dyadicIndex t.current=dyadicIndex s.current-(n:ℤ) := by
  induction h with
  | stop => simp
  | @step s t n hg ht ih =>
      change dyadicIndex t.current=dyadicIndex (s.current/2)-(n:ℤ) at ih
      rw [dyadicIndex_div_two s.current s.positive] at ih
      omega

def normalize (x : ℚ) (hx : 0<x) : State := highLoop (lowLoop (initial x hx))

theorem normalize_trace (x : ℚ) (hx : 0<x) :
    ∃ middle n m,LowRuns (initial x hx) middle n ∧ HighRuns middle (normalize x hx) m := by
  obtain ⟨n,hn⟩ := lowLoop_trace (initial x hx)
  obtain ⟨m,hm⟩ := highLoop_trace (lowLoop (initial x hx))
  exact ⟨_,n,m,hn,hm⟩

theorem normalize_range (x : ℚ) (hx : 0<x) :
    1≤(normalize x hx).current ∧ (normalize x hx).current<2 := by
  obtain ⟨mid,n,m,hn,hm⟩ := normalize_trace x hx
  exact ⟨hm.lower hn.lower,hm.upper⟩

theorem normalize_value (x : ℚ) (hx : 0<x) : x=(normalize x hx).value := by
  obtain ⟨mid,n,m,hn,hm⟩ := normalize_trace x hx
  have h := hm.value_eq.trans hn.value_eq
  simpa [State.value,initial] using h.symm

def witness (x : ℚ) (hx : 0<x) (terms : ℕ) : Witness where
  argument := x
  reduced := (normalize x hx).current
  exponent := (normalize x hx).exponent
  terms := terms

theorem witness_valid (x : ℚ) (hx : 0<x) (n : ℕ) (hn : 0<n) : (witness x hx n).Valid :=
  ⟨(normalize_range x hx).1,(normalize_range x hx).2,hn,normalize_value x hx⟩

theorem generated_log_bounds (x : ℚ) (hx : 0<x) (n : ℕ) (hn : 0<n) :
    ((witness x hx n).lower:ℝ)≤Real.log (x:ℝ) ∧
      Real.log (x:ℝ)≤((witness x hx n).upper:ℝ) :=
  (witness x hx n).log_bounds (witness_valid x hx n hn)

end SixBirdsQGGR.LogCertificate.Normalization
