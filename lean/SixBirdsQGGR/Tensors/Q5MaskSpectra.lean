import SixBirdsQGGR.Tensors.Q5MaskReadouts

/-! Complete characteristic polynomials on the original physical regional
carrier. Reading the complementary diagonal requires an explicit extra-zero
factor; equality of entropy alone would not supply that factor. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Q5

theorem maskCoordinates_card (S : Finset (Fin 8)) :
    Fintype.card (MaskCoordinates S)=3^S.card := by
  simp [MaskCoordinates,MaskIndex]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem small_opposite_forms_card (S : Finset (Fin 8)) (hg : ¬3≤(maskForms Sᶜ).card) :
    Sᶜ.card≤S.card := by
  have hc : ∀ S : Finset (Fin 8),¬3≤(maskForms Sᶜ).card → Sᶜ.card≤S.card := by decide
  exact hc S hg

theorem mask_opposite_gram_charpoly (S : Finset (Fin 8)) (t : ℝ) :
    ((regionalKet (maskRegion S) (complexAmplitude t))ᴴ*
      regionalKet (maskRegion S) (complexAmplitude t)).charpoly=
      ((regionalKet (maskRegion S) (complexAmplitude t))ᵀ*
        ((regionalKet (maskRegion S) (complexAmplitude t))ᵀ)ᴴ).charpoly := by
  rw [← Matrix.charpoly_transpose ((regionalKet (maskRegion S) (complexAmplitude t))ᴴ*
    regionalKet (maskRegion S) (complexAmplitude t))]
  simp only [Matrix.transpose_mul,Matrix.transpose_conjTranspose,Matrix.conjTranspose_transpose]

theorem mask_original_charpoly_via_complement (S : Finset (Fin 8)) (t : ℝ)
    (hf : Function.Injective (maskProjection S)) (hcard : Sᶜ.card≤S.card) :
    (regionalState (maskRegion S) t).marginalRight.matrix.charpoly=
      Polynomial.X^(3^S.card-3^Sᶜ.card)*
        ∏ a,(Polynomial.X-Polynomial.C (maskProbability Sᶜ t a : ℂ)) := by
  have hc : Fintype.card (MaskCoordinates Sᶜ)≤Fintype.card (MaskCoordinates S) := by
    rw [maskCoordinates_card,maskCoordinates_card]
    exact Nat.pow_le_pow_right (by decide) hcard
  rw [regionalState_reduction,regional_reduction_return,Matrix.charpoly_mul_comm_of_le _ _ hc,
    mask_opposite_gram_charpoly,mask_opposite_diagonal_charpoly S t hf,
    maskCoordinates_card,maskCoordinates_card]

theorem nonexceptional_original_charpoly (S : Finset (Fin 8)) (hS : S∉exceptionalMasks) (t : ℝ) :
    (regionalState (maskRegion S) t).marginalRight.matrix.charpoly=
      if 3≤(maskForms Sᶜ).card then
        ∏ a,(Polynomial.X-Polynomial.C (maskProbability S t a : ℂ))
      else Polynomial.X^(3^S.card-3^Sᶜ.card)*
        ∏ a,(Polynomial.X-Polynomial.C (maskProbability Sᶜ t a : ℂ)) := by
  by_cases hg : 3≤(maskForms Sᶜ).card
  · rw [if_pos hg]
    exact mask_curve_diagonal_charpoly S t (maskProjection_injective Sᶜ hg)
  · rw [if_neg hg]
    rcases mask_form_classification S with hf | hc | he
    · exact mask_original_charpoly_via_complement S t (maskProjection_injective S hf)
        (small_opposite_forms_card S hg)
    · exact False.elim (hg hc)
    · exact False.elim (hS he)

end SixBirdsQGGR.Q5
