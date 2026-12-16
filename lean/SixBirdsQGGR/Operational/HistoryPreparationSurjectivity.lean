import SixBirdsQGGR.Operational.HistoryPreparationLimits
import SixBirdsQGGR.Operational.HistoryRecognition

/-! Sufficiency for the explicitly completed native procedure calculus.
Every component ray is supplied by an actual lawful procedure sequence before
the algebraic two-ray decomposition is consumed. The balanced source, scalar
history law and mathematical Cauchy rule remain declared construction choices;
full canonical switch/physical source applicability is not inferred. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.History
open Process

theorem matrix_addition (s t : Data) : matrix (s+t) = matrix s + matrix t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix]

theorem matrix_pure (a : Amplitudes) :
    matrix (pureData a) = Matrix.vecMulVec a (star a) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix,pureData,Matrix.vecMulVec,Complex.normSq_eq_conj_mul_self] <;> ring

theorem two_pure_decomposition (s : Data) (hs : Positive s) :
    ∃ a b : Amplitudes, s = pureData a + pureData b := by
  have hm := (positive_iff_matrix s).mp hs
  obtain ⟨B,hB⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hm
  refine ⟨(fun i => star (B 0 i)),(fun i => star (B 1 i)),?_⟩
  apply matrix_injective
  rw [matrix_addition,matrix_pure,matrix_pure,hB]
  ext i j
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,Matrix.vecMulVec]

theorem pure_mass_nonnegative (a : Amplitudes) : 0 ≤ mass (pureData a) := by
  exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem pure_nonzero_of_mass (a : Amplitudes) (ha : mass (pureData a) ≠ 0) :
    ∃ i, a i ≠ 0 := by
  by_contra h
  push_neg at h
  apply ha
  simp [mass,pureData,h]

theorem weighted_condition_return (s : Data) (hs : Positive s) :
    mass s • condition s = s := by
  by_cases hm : mass s = 0
  · have hz := positive_zero_mass_is_zero s hs hm
    simp [hm,hz,mass]
  · rw [condition,if_neg hm,smul_smul,mul_inv_cancel₀ hm,one_smul]

/-- The zero-mass component gets a lawful normalized fallback procedure, whose
weight is zero. No zero vector is normalized or installed as a pure source. -/
theorem weighted_pure_preparation (a : Amplitudes) :
    ∃ p : CauchyPreparation, mass (pureData a) • evaluateLimit p = pureData a := by
  by_cases hm : mass (pureData a) = 0
  · refine ⟨constantPreparation .balanced .balanced,?_⟩
    have hz := positive_zero_mass_is_zero _ (pure_positive a) hm
    simp [hm,hz,mass]
  · obtain ⟨p,hp⟩ := pure_limit_preparation a (pure_nonzero_of_mass a hm)
    refine ⟨p,?_⟩
    rw [hp]
    exact weighted_condition_return _ (pure_positive a)

theorem normalized_positive_preparation (s : Data) (hs : Positive s) (hn : Normalized s) :
    ∃ p : CauchyPreparation, evaluateLimit p = s := by
  obtain ⟨a,b,hab⟩ := two_pure_decomposition s hs
  obtain ⟨p,hp⟩ := weighted_pure_preparation a
  obtain ⟨q,hq⟩ := weighted_pure_preparation b
  have ht : mass (pureData a) + mass (pureData b) = 1 := by
    rw [← mass_add,← hab]
    exact hn
  have h0 := pure_mass_nonnegative a
  have h1 := pure_mass_nonnegative b
  let r : Coin := ⟨mass (pureData a),h0,by linarith⟩
  refine ⟨randomizeLimits r p q,?_⟩
  rw [randomize_limits_return]
  change mass (pureData a) • evaluateLimit p + (1-mass (pureData a)) • evaluateLimit q = s
  have he : 1-mass (pureData a) = mass (pureData b) := by linarith
  rw [he,hp,hq]
  exact hab.symm

theorem completed_preparation_exact_range (s : Data) :
    (∃ p : CauchyPreparation, evaluateLimit p = s) ↔ Positive s ∧ Normalized s := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨evaluate_limit_positive p,evaluate_limit_normalized p⟩
  · rintro ⟨hs,hn⟩
    exact normalized_positive_preparation s hs hn

theorem completed_preparation_density_return (ρ : Density Qubit) :
    ∃ p : CauchyPreparation, matrix (evaluateLimit p) = ρ.matrix := by
  obtain ⟨s,hs,hn,he⟩ := density_has_native_data ρ
  obtain ⟨p,hp⟩ := normalized_positive_preparation s hs hn
  exact ⟨p,by rw [hp,he]⟩

theorem finite_preparation_selected_return (p : Preparation)
    (P : List TrustedFilter.Symbol) (w : TrustedFilter.Outcomes P) :
    (probability (evaluate p) P w 0 : ℂ) = TrustedFilter.wordProbability P w 0
      (switch WitnessModel.target (matrix (evaluate p))) := selected_event_return _ P w

theorem completed_preparation_selected_return (p : CauchyPreparation)
    (P : List TrustedFilter.Symbol) (w : TrustedFilter.Outcomes P) :
    (probability (evaluateLimit p) P w 0 : ℂ) = TrustedFilter.wordProbability P w 0
      (switch WitnessModel.target (matrix (evaluateLimit p))) := selected_event_return _ P w

end SixBirdsQGGR.Operational.History
