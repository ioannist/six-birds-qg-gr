import SixBirdsQGGR.Operational.HistoryWords
import SixBirdsQGGR.Operational.TrustedFilterCone

/-! Matrix recognition is introduced only after the scalar history rules and
their native word-event cone. This proves recognition for that explicitly
constructed rule system. It does not prove that unspecified geometry sources
satisfy the rules, that all positive points are operationally preparable, or
that the larger canonical switch alphabet has been implemented. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.History
open Process Process.SelectiveFilter TrustedFilter

def matrix (s : Data) : CMatrix Qubit Qubit := fun i j =>
  if i=0 then if j=0 then (s.1 0 : ℂ) else s.2
  else if j=0 then star s.2 else (s.1 1 : ℂ)

theorem matrix_hermitian (s : Data) : (matrix s).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix,Matrix.conjTranspose_apply]

theorem matrix_trace (s : Data) : Matrix.trace (matrix s) = (mass s : ℂ) := by
  simp [Matrix.trace,Fin.sum_univ_two,matrix,mass]

theorem matrix_zero : matrix 0 = 0 := by
  ext i j
  simp [matrix]

theorem matrix_smul (r : ℝ) (s : Data) : matrix (r • s) = r • matrix s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix,Complex.real_smul]

def fromMatrix (R : CMatrix Qubit Qubit) : Data :=
  (fun i => (R i i).re, R 0 1)

theorem matrix_from_hermitian (R : CMatrix Qubit Qubit) (hR : R.IsHermitian) :
    matrix (fromMatrix R) = R := by
  ext i j
  fin_cases i <;> fin_cases j
  · change ((R 0 0).re : ℂ) = R 0 0
    exact Complex.conj_eq_iff_re.mp (hR.apply 0 0)
  · rfl
  · change star (R 0 1) = R 1 0
    exact hR.apply 1 0
  · change ((R 1 1).re : ℂ) = R 1 1
    exact Complex.conj_eq_iff_re.mp (hR.apply 1 1)

theorem matrix_injective : Function.Injective matrix := by
  intro s t h
  have h0 := congrArg (fun R => (R 0 0).re) h
  have h1 := congrArg (fun R => (R 1 1).re) h
  have hc := congrArg (fun R => R 0 1) h
  norm_num [matrix] at h0 h1 hc
  apply Prod.ext
  · funext i
    fin_cases i
    · exact h0
    · exact h1
  · exact hc

theorem response_quadratic (s : Data) (a : Amplitudes) :
    (response s a : ℂ) = (1/2 : ℂ) * quadratic (matrix s) (star a) := by
  apply Complex.ext <;>
    simp [response,diagonalMass,quadratic,matrix,dotProduct,Matrix.mulVec,
      Fin.sum_univ_two,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.star_def] <;> ring

/-- Actual selected event equality, for every word/outcome and arbitrary
native data, including indefinite and unnormalized candidates. -/
theorem selected_event_return (s : Data) (P : List Symbol) (w : Outcomes P) :
    (probability s P w 0 : ℂ) =
      wordProbability P w 0 (switch WitnessModel.target (matrix s)) := by
  rw [word_event_return]
  simpa only [probability,if_pos rfl] using response_quadratic s (wordAmplitude P w)

theorem positive_iff_matrix (s : Data) : Positive s ↔ (matrix s).PosSemidef := by
  constructor
  · intro hs
    apply (positive_iff_selected_words (matrix s) (matrix_hermitian s)).mpr
    intro P
    rw [← selected_event_return]
    exact Complex.nonneg_iff.mpr ⟨hs P (selected P) 0,by simp⟩
  · intro hs P w o
    unfold probability
    have he := response_quadratic s
      (if o=0 then wordAmplitude P w else signFlip (wordAmplitude P w))
    have hp : 0 ≤ ((response s
        (if o=0 then wordAmplitude P w else signFlip (wordAmplitude P w))) : ℂ) := by
      rw [he]
      exact mul_nonneg (by norm_num [Complex.nonneg_iff])
        (hs.dotProduct_mulVec_nonneg _)
    exact (Complex.nonneg_iff.mp hp).1

/-- Algebraic surjectivity for positive normalized native data. This theorem
does not assert availability of a preparation procedure for its witness. -/
theorem density_has_native_data (ρ : Density Qubit) :
    ∃ s : Data, Positive s ∧ Normalized s ∧ matrix s = ρ.matrix := by
  refine ⟨fromMatrix ρ.matrix,?_,?_,matrix_from_hermitian _ ρ.positive.isHermitian⟩
  · rw [positive_iff_matrix,matrix_from_hermitian _ ρ.positive.isHermitian]
    exact ρ.positive
  · have he := matrix_trace (fromMatrix ρ.matrix)
    rw [matrix_from_hermitian _ ρ.positive.isHermitian,ρ.trace_one] at he
    have hr := congrArg Complex.re he
    simpa [Normalized] using hr.symm

open scoped MatrixOrder in
theorem positive_pointed (s : Data) (hp : Positive s) (hn : Positive (-s)) : s = 0 := by
  have hp' := (positive_iff_matrix s).mp hp
  have hn' := (positive_iff_matrix (-s)).mp hn
  have he : matrix (-s) = -matrix s := by
    simpa only [neg_one_smul] using matrix_smul (-1) s
  rw [he] at hn'
  have hz : matrix s = 0 := le_antisymm (neg_nonneg.mp hn'.nonneg) hp'.nonneg
  apply matrix_injective
  rwa [matrix_zero]

/-- Equality on the actual finite-word behaviour tables is faithful on the
native four-real-dimensional rule carrier, without a positivity assumption. -/
theorem behaviour_faithful (s t : Data)
    (h : ∀ (P : List Symbol) (w : Outcomes P) (o : Fin 2),
      probability s P w o = probability t P w o) : s = t := by
  have hp : Positive (s-t) := by
    intro P w o
    rw [probability_sub,h]
    simp
  have hn : Positive (-(s-t)) := by
    rw [neg_sub]
    intro P w o
    rw [probability_sub,← h]
    simp
  exact sub_eq_zero.mp (positive_pointed (s-t) hp hn)

theorem positive_zero_mass_is_zero (s : Data) (hs : Positive s) (hm : mass s = 0) : s = 0 := by
  have hp := (positive_iff_matrix s).mp hs
  have ht : Matrix.trace (matrix s) = 0 := by rw [matrix_trace,hm]; simp
  apply matrix_injective
  rw [matrix_zero]
  exact hp.trace_eq_zero_iff.mp ht

theorem update_matrix (a : Amplitudes) (s : Data) :
    matrix (update a s) = Matrix.diagonal a * matrix s * (Matrix.diagonal a).conjTranspose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix,update,Matrix.mul_apply,Matrix.diagonal_apply,
      Matrix.conjTranspose_apply,Fin.sum_univ_two,Complex.normSq_eq_conj_mul_self] <;> ring

def recognizedDensity (s : Data) (hs : Positive s) (hn : Normalized s) : Density Qubit where
  matrix := matrix s
  positive := (positive_iff_matrix s).mp hs
  trace_one := by rw [matrix_trace]; exact_mod_cast hn

theorem recognized_density_return (s : Data) (hs : Positive s) (hn : Normalized s)
    (P : List Symbol) (w : Outcomes P) :
    (probability s P w 0 : ℂ) =
      wordProbability P w 0 (switch WitnessModel.target (recognizedDensity s hs hn).matrix) :=
  selected_event_return s P w

end SixBirdsQGGR.Operational.History
