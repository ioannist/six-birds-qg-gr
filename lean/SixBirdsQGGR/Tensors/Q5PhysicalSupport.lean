import SixBirdsQGGR.Foundation.MatrixRank
import SixBirdsQGGR.Tensors.Q5AllRegionReadouts
import SixBirdsQGGR.Tensors.Q5MaskSpectra

/-! Actual rank and actual kernel dimension on every original physical
carrier, throughout the positive-support interval. The serialized readout
may use a complementary marginal; its carrier dimension is kept separate. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Q5
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def metadataReadoutMask (S : Finset (Fin 8)) : Finset (Fin 8) :=
  if S=sixCoherentTerminals 0 false ∨ S=sixCoherentTerminals 0 true then sixCoherentTerminals 0 false
  else if S=sixCoherentTerminals 1 false ∨ S=sixCoherentTerminals 1 true then sixCoherentTerminals 1 false
  else if S=sixCoherentTerminals 2 false ∨ S=sixCoherentTerminals 2 true then sixCoherentTerminals 2 false
  else diagonalReadoutMask S

def physicalSupportSize (S : Finset (Fin 8)) : ℕ :=
  if S∈exceptionalMasks then 3 else 3^(min (maskForms (diagonalReadoutMask S)).card 3)

theorem metadataReadoutMask_coherent (j : Fin 3) (b : Bool) :
    metadataReadoutMask (sixCoherentTerminals j b)=sixCoherentTerminals j false := by
  have h : ∀ (j : Fin 3) (b : Bool),
    metadataReadoutMask (sixCoherentTerminals j b)=sixCoherentTerminals j false := by decide
  exact h j b

theorem metadataReadoutMask_nonexceptional (S : Finset (Fin 8)) (hS : S∉exceptionalMasks) :
    metadataReadoutMask S=diagonalReadoutMask S := by
  have h : ∀ S : Finset (Fin 8),S∉exceptionalMasks → metadataReadoutMask S=diagonalReadoutMask S := by decide
  exact h S hS

theorem metadataReadoutMask_side (S : Finset (Fin 8)) :
    metadataReadoutMask S=S ∨ metadataReadoutMask S=Sᶜ := by
  have h : ∀ S : Finset (Fin 8),metadataReadoutMask S=S ∨ metadataReadoutMask S=Sᶜ := by decide
  exact h S

theorem physicalSupportSize_coherent (j : Fin 3) (b : Bool) :
    physicalSupportSize (sixCoherentTerminals j b)=3 := by
  have h : ∀ (j : Fin 3) (b : Bool),physicalSupportSize (sixCoherentTerminals j b)=3 := by decide
  exact h j b

theorem actual_complement_entropy (A : Finset (Fin 8)) (t : ℝ) :
    vonNeumannEntropy (regionalState (maskRegion A) t).marginalRight.matrix=
      vonNeumannEntropy (regionalState (maskRegion Aᶜ) t).marginalRight.matrix := by
  simp only [regionalState_reduction,regional_reduction_return,complement_regionalKet A (complexAmplitude t)]
  rw [← vonNeumannEntropy_pure_complement]
  have hg :
      (regionalKet (maskRegion Aᶜ) (complexAmplitude t)).submatrix id (maskCoordinateCast (compl_compl A)).symm*
        ((regionalKet (maskRegion Aᶜ) (complexAmplitude t)).submatrix id
          (maskCoordinateCast (compl_compl A)).symm)ᴴ=
      regionalKet (maskRegion Aᶜ) (complexAmplitude t)*(regionalKet (maskRegion Aᶜ) (complexAmplitude t))ᴴ := by
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
    rfl
  rw [hg]

theorem metadataReadoutMask_entropy_return (S : Finset (Fin 8)) (t : ℝ) :
    vonNeumannEntropy (regionalState (maskRegion S) t).marginalRight.matrix=
      vonNeumannEntropy (regionalState (maskRegion (metadataReadoutMask S)) t).marginalRight.matrix := by
  rcases metadataReadoutMask_side S with h | h
  · rw [h]
  · rw [h]
    exact actual_complement_entropy S t

theorem mask_probability_diagonal_rank (S : Finset (Fin 8)) (t : ℝ) (ht : |t|<1) :
    (Matrix.diagonal (fun a => (maskProbability S t a:ℂ))).rank=
      3^(min (maskForms S).card 3) := by
  rw [matrix_rank_positive_diagonal_range (maskProjection S) (maskProbability S t)
    (maskProbability_pos_of_range S t ht) (fun a ha => maskProbability_zero_of_not_range S a ha t)]
  exact mask_projection_support_card S

theorem nonexceptional_original_rank (S : Finset (Fin 8)) (hS : S∉exceptionalMasks)
    (t : ℝ) (ht : |t|<1) :
    (regionalState (maskRegion S) t).marginalRight.matrix.rank=physicalSupportSize S := by
  simp only [physicalSupportSize,if_neg hS]
  by_cases hg : 3≤(maskForms Sᶜ).card
  · rw [show diagonalReadoutMask S=S from if_pos hg,
      mask_curve_reduction_diagonal S t (maskProjection_injective Sᶜ hg)]
    exact mask_probability_diagonal_rank S t ht
  · rw [show diagonalReadoutMask S=Sᶜ from if_neg hg]
    rcases mask_form_classification S with hf | hc | he
    · rw [regionalState_reduction,regional_reduction_return,matrix_rank_pure_complement,
        mask_curve_opposite_diagonal S t (maskProjection_injective S hf)]
      exact mask_probability_diagonal_rank Sᶜ t ht
    · exact False.elim (hg hc)
    · exact False.elim (hS he)

theorem coherent_curve_rank (s : Equiv.Perm (Fin 3)) (t : ℝ) (ht : |t|<1) :
    (regionalState (coherentRegion s) t).marginalRight.matrix.rank=3 := by
  rw [coherent_curve_reduction,Matrix.rank_self_mul_conjTranspose,
    ← Matrix.rank_conjTranspose_mul_self (coherentA s t),coherentA_gram,
    matrix_rank_positive_diagonal _ (fun h => Curve.convolution_pos_unit _ _ h t ht)]
  rfl

theorem coherentComplement_curve_rank (s : Equiv.Perm (Fin 3)) (t : ℝ) (ht : |t|<1) :
    (regionalState (coherentComplement s) t).marginalRight.matrix.rank=3 := by
  rw [coherentComplement_curve_reduction,
    matrix_rank_isometric_sandwich _ (coherentC_isometry s t),
    matrix_rank_positive_diagonal _ (fun h => Curve.convolution_pos_unit _ _ h t ht)]
  rfl

theorem coherent_mask_rank (j : Fin 3) (b : Bool) (t : ℝ) (ht : |t|<1) :
    (regionalState (maskRegion (sixCoherentTerminals j b)) t).marginalRight.matrix.rank=3 := by
  have hr : (regionalState (sixCoherentRegion j b) t).marginalRight.matrix.rank=
      (regionalState (maskRegion (sixCoherentTerminals j b)) t).marginalRight.matrix.rank := by
    rw [coherent_mask_density_return,Matrix.rank_submatrix]
  rw [← hr]
  cases b
  · exact coherent_curve_rank _ t ht
  · exact coherentComplement_curve_rank _ t ht

theorem all_region_original_rank (S : Finset (Fin 8)) (t : ℝ) (ht : |t|<1) :
    (regionalState (maskRegion S) t).marginalRight.matrix.rank=physicalSupportSize S := by
  by_cases hS : S∈exceptionalMasks
  · obtain ⟨⟨j,b⟩,_,rfl⟩ := Finset.mem_image.mp hS
    rw [physicalSupportSize_coherent]
    exact coherent_mask_rank j b t ht
  · exact nonexceptional_original_rank S hS t ht

theorem all_region_original_nullity (S : Finset (Fin 8)) (t : ℝ) (ht : |t|<1) :
    matrixNullity (regionalState (maskRegion S) t).marginalRight.matrix=
      3^S.card-physicalSupportSize S := by
  rw [matrix_nullity_eq_sub_rank,all_region_original_rank S t ht,maskCoordinates_card]

end SixBirdsQGGR.Q5
