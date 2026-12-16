import SixBirdsQGGR.Operational.TrustedFilterCone
import SixBirdsQGGR.Process.SelectiveFilterControls

noncomputable section
open scoped BigOperators ComplexOrder Matrix
namespace SixBirdsQGGR.Operational.TrustedFilter
open Process Process.SelectiveFilter

theorem ratio_nonzero (P : List Symbol) : ratio P ≠ 0 :=
  div_ne_zero (selected_nonzero P 0) (selected_nonzero P 1)

/-- Dense ratios do not assert exact access to the omitted zero ratio. This
is a test-family statement, not a no-go for operational preparations. -/
theorem ratios_not_surjective : ¬ Function.Surjective ratio := by
  intro h
  obtain ⟨P,hP⟩ := h 0
  exact ratio_nonzero P hP

theorem nonpositive_candidate_fails_word (R : CMatrix Qubit Qubit) (hR : R.IsHermitian)
    (hp : ¬ R.PosSemidef) : ∃ P : List Symbol,
      ¬ 0 ≤ wordProbability P (selected P) 0 (switch WitnessModel.target R) := by
  apply not_forall.mp
  intro h
  exact hp ((positive_iff_selected_words R hR).mpr h)

theorem imaginary_fails_word : ∃ P : List Symbol,
    ¬ 0 ≤ wordProbability P (selected P) 0 (switch WitnessModel.target imaginaryCandidate) :=
  nonpositive_candidate_fails_word _ imaginary_hermitian imaginary_not_positive

theorem imaginary_empty_nonnegative :
    0 ≤ wordProbability [] (selected []) 0 (switch WitnessModel.target imaginaryCandidate) := by
  simpa [wordProbability,finalEffect,word_choi_return,wordAmplitude,selected,event] using
    real_filter_nonnegative 1 1

theorem word_zero_event (P : List Symbol) :
    wordProbability P (selected P) 0 (switch WitnessModel.target (0 : CMatrix Qubit Qubit)) = 0 := by
  rw [word_event_return]
  simp [quadratic,dotProduct,Matrix.mulVec]

theorem empty_scale : wordScale [] = 1/2 := by
  norm_num [wordScale,selectedAmplitude,wordAmplitude,Complex.normSq]

theorem identity_empty_event :
    wordProbability [] (selected []) 0 (switch WitnessModel.target (1 : CMatrix Qubit Qubit)) = 1 := by
  rw [word_event_return]
  norm_num [wordAmplitude,quadratic,dotProduct,Matrix.mulVec,Fin.sum_univ_two,Pi.star_apply]

end SixBirdsQGGR.Operational.TrustedFilter
