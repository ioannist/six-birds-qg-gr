import SixBirdsQGGR.Process.SelectiveFilterCone

/-! Exact controls for the universal represented filter route: the old rational
countertest, a missed imaginary direction for real-only filters, and the zero
branch. These controls do not prove independent L0 availability. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix
namespace SixBirdsQGGR.Process.SelectiveFilter

def counterAmplitude : Amplitudes := fun i => if i=0 then 5/13 else -1

theorem counter_admissible : Admissible counterAmplitude := by
  intro i
  fin_cases i <;> norm_num [counterAmplitude,Complex.normSq]

theorem counter_event : event counterAmplitude FilterControl.indefiniteControl = -(15/676 : ℂ) := by
  rw [event_return]
  norm_num [quadratic,dotProduct,Matrix.mulVec,Fin.sum_univ_two,Pi.star_apply,
    counterAmplitude,FilterControl.indefiniteControl,Complex.conj_ofNat,Complex.ext_iff]

def imaginaryCandidate : CMatrix Qubit Qubit := fun i j =>
  if i=j then 1/2 else if i=0 then -Complex.I else Complex.I

def phaseAmplitude : Amplitudes := fun i => if i=0 then 1 else Complex.I

theorem imaginary_hermitian : imaginaryCandidate.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [imaginaryCandidate,Matrix.conjTranspose_apply,Complex.ext_iff]

theorem imaginary_trace_one : Matrix.trace imaginaryCandidate = 1 := by
  norm_num [Matrix.trace,Fin.sum_univ_two,imaginaryCandidate]

theorem phase_admissible : Admissible phaseAmplitude := by
  intro i
  fin_cases i <;> norm_num [phaseAmplitude,Complex.normSq]

theorem phase_event : event phaseAmplitude imaginaryCandidate = -(1/2 : ℂ) := by
  rw [event_return]
  norm_num [quadratic,dotProduct,Matrix.mulVec,Fin.sum_univ_two,Pi.star_apply,
    phaseAmplitude,imaginaryCandidate,Complex.ext_iff]

/-- Every real diagonal-filter direction misses this candidate's negative
imaginary eigen-direction, even though the complex legal filter detects it. -/
theorem real_filter_value (u v : ℝ) :
    event (fun i => if i=0 then (u : ℂ) else (v : ℂ)) imaginaryCandidate =
      (((u^2+v^2)/4 : ℝ) : ℂ) := by
  rw [event_return]
  norm_num [quadratic,dotProduct,Matrix.mulVec,Fin.sum_univ_two,Pi.star_apply,
    imaginaryCandidate,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_pow]
  ring

theorem real_filter_nonnegative (u v : ℝ) :
    0 ≤ event (fun i => if i=0 then (u : ℂ) else (v : ℂ)) imaginaryCandidate := by
  rw [real_filter_value]
  exact Complex.nonneg_iff.mpr ⟨by dsimp; positivity,by simp [-Complex.ofReal_pow]⟩

theorem imaginary_not_positive : ¬ imaginaryCandidate.PosSemidef := by
  intro hp
  have h := event_nonnegative phaseAmplitude imaginaryCandidate hp
  rw [phase_event] at h
  norm_num [Complex.nonneg_iff] at h
  linarith

theorem zero_event (R : CMatrix Qubit Qubit) : event (fun _ => 0) R = 0 := by
  rw [event_return]
  simp [quadratic,dotProduct,Matrix.mulVec]

end SixBirdsQGGR.Process.SelectiveFilter
