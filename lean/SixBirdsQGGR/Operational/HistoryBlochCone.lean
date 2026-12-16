import SixBirdsQGGR.Operational.HistoryCanonicalStates

/-! A boundary-safe scalar characterization of the actual all-word native
event cone. The curved ball is derived; it is not a validity definition. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix
namespace SixBirdsQGGR.Operational.History.Wiring
open Process

theorem matrix_det_real (s : Data) :
    (matrix s).det.re = s.1 0*s.1 1-Complex.normSq s.2 := by
  simp [matrix,Matrix.det_fin_two,Complex.normSq_apply,Complex.mul_re]

theorem quadratic_imaginary_zero (s : Data) (v : Qubit → ℂ) :
    (star v ⬝ᵥ (matrix s *ᵥ v)).im = 0 := by
  simp [matrix,dotProduct,Matrix.mulVec,Fin.sum_univ_two,Complex.mul_re,
    Complex.mul_im,Complex.star_def]
  ring

theorem quadratic_complete_square (s : Data) (v : Qubit → ℂ) :
    s.1 0 * (star v ⬝ᵥ (matrix s *ᵥ v)).re =
      Complex.normSq ((s.1 0 : ℂ)*v 0+s.2*v 1) +
      (s.1 0*s.1 1-Complex.normSq s.2)*Complex.normSq (v 1) := by
  simp [matrix,dotProduct,Matrix.mulVec,Fin.sum_univ_two,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,Complex.star_def]
  ring

theorem matrix_positive_scalar_iff (s : Data) :
    (matrix s).PosSemidef ↔
      0 ≤ s.1 0 ∧ 0 ≤ s.1 1 ∧ Complex.normSq s.2 ≤ s.1 0*s.1 1 := by
  constructor
  · intro hs
    have h0 := (Complex.nonneg_iff.mp (hs.diag_nonneg (i:=0))).1
    have h1 := (Complex.nonneg_iff.mp (hs.diag_nonneg (i:=1))).1
    have hd := (Complex.nonneg_iff.mp hs.det_nonneg).1
    rw [matrix_det_real] at hd
    refine ⟨?_,?_,by linarith⟩
    · simpa [matrix] using h0
    · simpa [matrix] using h1
  · rintro ⟨h0,h1,hc⟩
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (matrix_hermitian s)
    intro v
    apply Complex.nonneg_iff.mpr
    refine ⟨?_,(quadratic_imaginary_zero s v).symm⟩
    by_cases hz : s.1 0=0
    · have he : s.2=0 := Complex.normSq_eq_zero.mp
        (le_antisymm (by simpa [hz] using hc) (Complex.normSq_nonneg _))
      have hq : (star v ⬝ᵥ (matrix s *ᵥ v)).re = s.1 1*Complex.normSq (v 1) := by
        simp [matrix,dotProduct,Matrix.mulVec,Fin.sum_univ_two,hz,he,
          Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.star_def]
        ring
      rw [hq]
      exact mul_nonneg h1 (Complex.normSq_nonneg _)
    · have hp : 0 < s.1 0 := lt_of_le_of_ne h0 (Ne.symm hz)
      have hsquare := quadratic_complete_square s v
      have hnonneg := add_nonneg
        (Complex.normSq_nonneg ((s.1 0 : ℂ)*v 0+s.2*v 1))
        (mul_nonneg (sub_nonneg.mpr hc) (Complex.normSq_nonneg (v 1)))
      nlinarith

theorem positive_scalar_iff (s : Data) : Positive s ↔
    0 ≤ s.1 0 ∧ 0 ≤ s.1 1 ∧ Complex.normSq s.2 ≤ s.1 0*s.1 1 := by
  rw [positive_iff_matrix,matrix_positive_scalar_iff]

theorem normalized_bloch_ball (s : Data) (hn : History.Normalized s) :
    Positive s ↔ blochX s ^ 2 + blochY s ^ 2 + blochZ s ^ 2 ≤ 1 := by
  have hm : s.1 0+s.1 1=1 := hn
  rw [positive_scalar_iff]
  simp only [blochX,blochY,blochZ]
  have hnorm := Complex.normSq_nonneg s.2
  rw [Complex.normSq_apply] at hnorm
  constructor
  · rintro ⟨h0,h1,hc⟩
    rw [Complex.normSq_apply] at hc
    nlinarith [sq_nonneg (s.1 0+s.1 1-1)]
  · intro hb
    have hc : Complex.normSq s.2 ≤ s.1 0*s.1 1 := by
      rw [Complex.normSq_apply]
      nlinarith [sq_nonneg (s.1 0+s.1 1-1)]
    have he : s.1 1=1-s.1 0 := by linarith
    have hc' := hc
    rw [he,Complex.normSq_apply] at hc'
    refine ⟨?_,?_,hc⟩
    · nlinarith [sq_nonneg (s.1 0)]
    · rw [he]
      nlinarith [sq_nonneg (1-s.1 0)]

theorem canonical_word_bloch_ball (s : Data) (hn : History.Normalized s) :
    Protocols.WordPositive s ↔ blochX s ^ 2 + blochY s ^ 2 + blochZ s ^ 2 ≤ 1 := by
  rw [Protocols.word_positive_iff,normalized_bloch_ball s hn]

theorem bloch_preparation_exact_range (s : Data) (hn : History.Normalized s) :
    (∃ p : CauchyPreparation, evaluateLimit p=s) ↔
      blochX s ^ 2 + blochY s ^ 2 + blochZ s ^ 2 ≤ 1 := by
  rw [completed_preparation_exact_range,and_iff_left hn,normalized_bloch_ball s hn]

end SixBirdsQGGR.Operational.History.Wiring
