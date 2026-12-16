import SixBirdsQGGR.Foundation.Purity
import SixBirdsQGGR.Tensors.Q5ComplementPurity
import SixBirdsQGGR.Tensors.Q5MaskReadouts

/-! The original full regional density purity returned to a finite source-pair
sum whenever one actual physical projection is injective. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR.Q5

def maskProbabilityPurity (S : Finset (Fin 8)) (t : ℝ) : ℝ :=
  ∑ u : Bridge,∑ v : Bridge,if maskProjection S u=maskProjection S v then
    productProbability t u*productProbability t v else 0

theorem mask_probability_purity (S : Finset (Fin 8)) (t : ℝ) :
    (∑ a,maskProbability S t a^2)=maskProbabilityPurity S t :=
  fiberSum_sq_sum (maskProjection S) (productProbability t)

theorem mask_purity_of_opposite_injective (S : Finset (Fin 8)) (t : ℝ)
    (hg : Function.Injective (maskProjection Sᶜ)) :
    matrixPurity (regionalState (maskRegion S) t).marginalRight.matrix=maskProbabilityPurity S t := by
  rw [mask_curve_reduction_diagonal S t hg,matrixPurity_real_diagonal,mask_probability_purity]

theorem mask_purity_of_selected_injective (S : Finset (Fin 8)) (t : ℝ)
    (hf : Function.Injective (maskProjection S)) :
    matrixPurity (regionalState (maskRegion S) t).marginalRight.matrix=maskProbabilityPurity Sᶜ t := by
  rw [actual_complement_purity]
  apply mask_purity_of_opposite_injective
  rw [compl_compl S]
  exact hf

theorem nonexceptional_mask_purity (S : Finset (Fin 8)) (hS : S∉exceptionalMasks) (t : ℝ) :
    matrixPurity (regionalState (maskRegion S) t).marginalRight.matrix=
      maskProbabilityPurity (diagonalReadoutMask S) t := by
  by_cases hg : 3 ≤ (maskForms Sᶜ).card
  · rw [show diagonalReadoutMask S=S from if_pos hg]
    exact mask_purity_of_opposite_injective S t (maskProjection_injective Sᶜ hg)
  · rw [show diagonalReadoutMask S=Sᶜ from if_neg hg]
    rcases mask_form_classification S with hf | hc | he
    · exact mask_purity_of_selected_injective S t (maskProjection_injective S hf)
    · exact False.elim (hg hc)
    · exact False.elim (hS he)

end SixBirdsQGGR.Q5
