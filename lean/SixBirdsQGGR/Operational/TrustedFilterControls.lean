import SixBirdsQGGR.Operational.TrustedFilterEvents
import SixBirdsQGGR.Operational.TrustedFilterDensity

noncomputable section
open scoped BigOperators ComplexOrder Matrix
namespace SixBirdsQGGR.Operational.TrustedFilter
open Process Process.SelectiveFilter

theorem phase_complement (t : ℝ) : complementAmplitude (phase t) = fun _ => 0 := by
  funext i
  by_cases hi : i=0
  · simp [complementAmplitude,phase,hi,Complex.normSq]
  · simp [complementAmplitude,phase,hi,Complex.normSq_eq_norm_sq]

theorem phase_zero_branch : wordKraus [.phase] (1,()) = 0 := by
  simp [wordKraus,kraus,operator,amplitude,phase_complement]

theorem phase_zero_choi : wordChoi [.phase] (1,()) = 0 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [wordChoi,sourceChoi_entry,phase_zero_branch]

theorem phase_zero_probability (o : Qubit) (W : CMatrix Wire Wire) :
    wordProbability [.phase] (1,()) o W = 0 := by
  have hz : labTest 0 FilterControl.flipChoi = 0 := by
    ext i j
    simp [labTest]
  simp [wordProbability,phase_zero_choi,bornFinal,hz]

theorem selected_damping_incomplete : ¬ (kraus .leftOne 0).conjTranspose * kraus .leftOne 0 = 1 := by
  intro h
  have he := congrArg (fun M : CMatrix Qubit Qubit => (M 0 0).re) h
  simp [kraus,operator,amplitude,damping,Matrix.mul_apply,
    Matrix.diagonal_apply,-Complex.ofReal_exp] at he
  have hp := Real.exp_pos (-1 : ℝ)
  have hb : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  nlinarith [mul_pos hp (sub_pos.mpr hb)]

theorem empty_has_one_outcome : Fintype.card (Outcomes []) = 1 := by simp [Outcomes]

theorem one_symbol_has_two_outcomes (s : Symbol) : Fintype.card (Outcomes [s]) = 2 := by
  simpa using outcomes_card [s]

/-- Accepted symmetry: these diagonal trusted primitives commute. They cannot
replace the separately required noncommuting lab words in L0 recognition. -/
theorem two_steps_commute (s t : Symbol) (o p : Qubit) :
    wordKraus [s,t] (o,(p,())) = wordKraus [t,s] (p,(o,())) := by
  simp only [wordKraus,Matrix.one_mul,kraus_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

end SixBirdsQGGR.Operational.TrustedFilter
