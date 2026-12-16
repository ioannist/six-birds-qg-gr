import SixBirdsQGGR.Tensors.Q5CoherentMaskCoordinates
import SixBirdsQGGR.Foundation.Purity

/-! The original coherent mask purity on all physical coordinates, with the
actual three-convolution return and its exact initial rational evaluation. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR.Q5

theorem coherent_curve_purity (s : Equiv.Perm (Fin 3)) (t : ℝ) :
    matrixPurity (regionalState (coherentRegion s) t).marginalRight.matrix=
      ∑ h,Curve.convolution (s 0) (s 1) t h^2 := by
  rw [coherent_curve_reduction,matrixPurity_gram_products,coherentA_gram,matrixPurity_real_diagonal]

theorem coherentComplement_curve_purity (s : Equiv.Perm (Fin 3)) (t : ℝ) :
    matrixPurity (regionalState (coherentComplement s) t).marginalRight.matrix=
      ∑ h,Curve.convolution (s 0) (s 1) t h^2 := by
  rw [regionalState_reduction,regional_reduction_return,coherentComplement_regionalKet,
    ← pure_complement_purity,← regional_reduction_return,← regionalState_reduction]
  exact coherent_curve_purity s t

theorem sixCoherent_mask_curve_purity (j : Fin 3) (opposite : Bool) (t : ℝ) :
    matrixPurity (regionalState (maskRegion (sixCoherentTerminals j opposite)) t).marginalRight.matrix=
      ∑ h,Curve.convolution ((pairPermutation j) 0) ((pairPermutation j) 1) t h^2 := by
  rw [coherent_mask_purity_return]
  cases opposite
  · exact coherent_curve_purity _ t
  · exact coherentComplement_curve_purity _ t

theorem sixCoherent_mask_purity_zero (j : Fin 3) (opposite : Bool) :
    matrixPurity (regionalState (maskRegion (sixCoherentTerminals j opposite)) 0).marginalRight.matrix=
      ∑ h,coherentProbabilityZero j h^2 := by
  rw [sixCoherent_mask_curve_purity]
  simp only [coherentProbabilityZero_eq]

end SixBirdsQGGR.Q5
