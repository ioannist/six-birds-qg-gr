import SixBirdsQGGR.Tensors.Q5MaskProbabilities

/-! Actual entropy for every nonexceptional physical mask. The readout uses
one actual diagonal marginal, retaining all its physical zero modes. Equality
with the other marginal is proved for the original pure ket. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
open Filter Topology
namespace SixBirdsQGGR.Q5

theorem mask_curve_opposite_diagonal (S : Finset (Fin 8)) (t : ℝ)
    (hf : Function.Injective (maskProjection S)) :
    (regionalKet (maskRegion S) (complexAmplitude t))ᵀ*
      ((regionalKet (maskRegion S) (complexAmplitude t))ᵀ)ᴴ=
        Matrix.diagonal (fun a => (maskProbability Sᶜ t a : ℂ)) := by
  rw [mask_sparse_synthesis]
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.diagonal_transpose]
  rw [← Matrix.mul_assoc,sparse_reduction_diagonal _ _ hf]
  rw [mask_amplitude_pushforward]

theorem mask_entropy_of_opposite_injective (S : Finset (Fin 8)) (t : ℝ)
    (hg : Function.Injective (maskProjection Sᶜ)) :
    vonNeumannEntropy (regionalState (maskRegion S) t).marginalRight.matrix=
      ∑ a,Real.negMulLog (maskProbability S t a) := by
  rw [mask_curve_reduction_diagonal S t hg,vonNeumannEntropy_diagonal]
  simp [Real.negMulLog,Finset.sum_neg_distrib]

theorem mask_entropy_of_selected_injective (S : Finset (Fin 8)) (t : ℝ)
    (hf : Function.Injective (maskProjection S)) :
    vonNeumannEntropy (regionalState (maskRegion S) t).marginalRight.matrix=
      ∑ a,Real.negMulLog (maskProbability Sᶜ t a) := by
  rw [regionalState_reduction,regional_reduction_return,vonNeumannEntropy_pure_complement,
    mask_curve_opposite_diagonal S t hf,vonNeumannEntropy_diagonal]
  simp [Real.negMulLog,Finset.sum_neg_distrib]

def diagonalReadoutMask (S : Finset (Fin 8)) : Finset (Fin 8) :=
  if 3≤(maskForms Sᶜ).card then S else Sᶜ

theorem nonexceptional_mask_entropy (S : Finset (Fin 8)) (hS : S∉exceptionalMasks) (t : ℝ) :
    vonNeumannEntropy (regionalState (maskRegion S) t).marginalRight.matrix=
      ∑ a,Real.negMulLog (maskProbability (diagonalReadoutMask S) t a) := by
  by_cases hg : 3≤(maskForms Sᶜ).card
  · rw [show diagonalReadoutMask S=S from if_pos hg]
    exact mask_entropy_of_opposite_injective S t (maskProjection_injective Sᶜ hg)
  · rw [show diagonalReadoutMask S=Sᶜ from if_neg hg]
    rcases mask_form_classification S with hf | hc | he
    · exact mask_entropy_of_selected_injective S t (maskProjection_injective S hf)
    · exact False.elim (hg hc)
    · exact False.elim (hS he)

def maskEntropySlope (S : Finset (Fin 8)) (t : ℝ) : ℝ :=
  -∑ a,maskProbabilityDot S t a*Real.log (maskProbability S t a)

theorem mask_negMulLog_hasDerivAt_unit (S : Finset (Fin 8)) (a : MaskCoordinates S)
    (t : ℝ) (ht : |t|<1) :
    HasDerivAt (fun s => Real.negMulLog (maskProbability S s a))
      ((-Real.log (maskProbability S t a)-1)*maskProbabilityDot S t a) t := by
  by_cases ha : a∈Set.range (maskProjection S)
  · exact (Real.hasDerivAt_negMulLog (ne_of_gt (maskProbability_pos_of_range S t ht a ha))).comp t
      (maskProbability_hasDerivAt S t a)
  · simp only [maskProbabilityDot_zero_of_not_range S a ha,mul_zero]
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [] with s
    rw [maskProbability_zero_of_not_range S a ha,Real.negMulLog_zero]

theorem mask_probability_entropy_hasDerivAt_unit (S : Finset (Fin 8)) (t : ℝ) (ht : |t|<1) :
    HasDerivAt (fun s => ∑ a,Real.negMulLog (maskProbability S s a)) (maskEntropySlope S t) t := by
  have hd := HasDerivAt.fun_sum (fun a (_ : a∈(Finset.univ : Finset (MaskCoordinates S))) =>
    mask_negMulLog_hasDerivAt_unit S a t ht)
  convert hd using 1
  simp only [maskEntropySlope,sub_mul,neg_mul,one_mul,Finset.sum_sub_distrib,
    Finset.sum_neg_distrib,maskProbabilityDot_sum,sub_zero,mul_comm]

theorem nonexceptional_original_entropy_hasDerivAt_unit (S : Finset (Fin 8))
    (hS : S∉exceptionalMasks) (t : ℝ) (ht : |t|<1) :
    HasDerivAt (fun s => vonNeumannEntropy (regionalState (maskRegion S) s).marginalRight.matrix)
      (maskEntropySlope (diagonalReadoutMask S) t) t := by
  apply (mask_probability_entropy_hasDerivAt_unit (diagonalReadoutMask S) t ht).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (nonexceptional_mask_entropy S hS)

theorem mask_curve_diagonal_charpoly (S : Finset (Fin 8)) (t : ℝ)
    (hg : Function.Injective (maskProjection Sᶜ)) :
    (regionalState (maskRegion S) t).marginalRight.matrix.charpoly=
      ∏ a,(Polynomial.X-Polynomial.C (maskProbability S t a : ℂ)) := by
  rw [mask_curve_reduction_diagonal S t hg,Matrix.charpoly_diagonal]

theorem mask_opposite_diagonal_charpoly (S : Finset (Fin 8)) (t : ℝ)
    (hf : Function.Injective (maskProjection S)) :
    ((regionalKet (maskRegion S) (complexAmplitude t))ᵀ*
      ((regionalKet (maskRegion S) (complexAmplitude t))ᵀ)ᴴ).charpoly=
        ∏ a,(Polynomial.X-Polynomial.C (maskProbability Sᶜ t a : ℂ)) := by
  rw [mask_curve_opposite_diagonal S t hf,Matrix.charpoly_diagonal]

end SixBirdsQGGR.Q5
