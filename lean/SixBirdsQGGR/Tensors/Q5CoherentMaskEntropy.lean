import SixBirdsQGGR.Entropy.Reindex
import SixBirdsQGGR.Tensors.Q5CoherentMaskCoordinates
import SixBirdsQGGR.Certificates.Q5ReadoutData

/-! Original 81-dimensional physical entropy returns for the six coherent
regions. Scalar compression retains probability and actual tangent jointly;
the full physical density return is the separately proved coordinate map. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Q5
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem coherent_mask_entropy_return (j : Fin 3) (b : Bool) (t : ℝ) :
    vonNeumannEntropy (regionalState (maskRegion (sixCoherentTerminals j b)) t).marginalRight.matrix=
      ∑ h,Real.negMulLog (Curve.convolution ((pairPermutation j) 0) ((pairPermutation j) 1) t h) := by
  rw [← sixCoherent_curve_entropy j b t,coherent_mask_density_return]
  exact (vonNeumannEntropy_submatrix_equiv _
    (regionalState (maskRegion (sixCoherentTerminals j b)) t).marginalRight.positive.isHermitian
    (coherentMaskCoordinates j b).symm).symm

theorem coherent_mask_entropy_hasDerivAt_unit (j : Fin 3) (b : Bool) (t : ℝ) (ht : |t|<1) :
    HasDerivAt (fun s => vonNeumannEntropy
      (regionalState (maskRegion (sixCoherentTerminals j b)) s).marginalRight.matrix)
      (Curve.convolutionEntropySlope ((pairPermutation j) 0) ((pairPermutation j) 1) t) t := by
  apply (Curve.convolution_entropy_hasDerivAt_unit _ _ t ht).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (coherent_mask_entropy_return j b)

theorem coherent_readout_probability_fiber (j : Fin 3) (t : ℝ) (h : Fin 3) :
    readoutProbability (coherentClass j) t (coherentReadoutLabel h)=
      fiberSum (coherentSourceProjection j) (productProbability t) h := by
  simp only [readoutProbability,readoutProjection_coherent,fiberSum,Function.comp_apply,
    coherentReadoutLabel_injective.eq_iff]

theorem coherent_readout_tangent_fiber (j : Fin 3) (t : ℝ) (h : Fin 3) :
    readoutProbabilityDot (coherentClass j) t (coherentReadoutLabel h)=
      fiberSum (coherentSourceProjection j) (productProbabilityDot t) h := by
  simp only [readoutProbabilityDot,readoutProjection_coherent,fiberSum,Function.comp_apply,
    coherentReadoutLabel_injective.eq_iff]

theorem coherent_readout_flat (h : Fin 3) :
    formFlat (coherentReadoutLabel h)=⟨27*h.val,by omega⟩ := by
  have hh : ∀ h : Fin 3,formFlat (coherentReadoutLabel h)=⟨27*h.val,by omega⟩ := by decide
  exact hh h

theorem coherent_readout_probability_zero (j h : Fin 3) :
    readoutProbability (coherentClass j) 0 (coherentReadoutLabel h)=
      Curve.convolution ((pairPermutation j) 0) ((pairPermutation j) 1) 0 h := by
  have hd := readoutProbability_zero_rational (coherentClass j) (formFlat (coherentReadoutLabel h))
  rw [(Certificates.q5ReadoutData_return _ _).1] at hd
  simp only [Equiv.symm_apply_apply] at hd
  rw [hd,coherentProbabilityZero_eq,coherent_readout_flat]
  fin_cases j <;> fin_cases h <;>
    norm_num [coherentClass,Certificates.q5ReadoutMassData,sourceDenominator,
      coherentProbabilityZero,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]

theorem coherent_readout_tangent_zero (j h : Fin 3) :
    readoutProbabilityDot (coherentClass j) 0 (coherentReadoutLabel h)=
      Curve.convolutionDot ((pairPermutation j) 0) ((pairPermutation j) 1) 0 h := by
  have hd := readoutProbabilityDot_zero_rational (coherentClass j) (formFlat (coherentReadoutLabel h))
  rw [(Certificates.q5ReadoutData_return _ _).2] at hd
  simp only [Equiv.symm_apply_apply] at hd
  rw [hd,coherentProbabilityDotZero_eq,coherent_readout_flat]
  fin_cases j <;> fin_cases h <;>
    norm_num [coherentClass,Certificates.q5ReadoutTangentData,sourceTangentDenominator,
      sourceDenominator,coherentProbabilityDotZero,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]

theorem coherent_readout_entropy_zero (j : Fin 3) :
    readoutEntropy (coherentClass j) 0=
      ∑ h,Real.negMulLog (Curve.convolution ((pairPermutation j) 0) ((pairPermutation j) 1) 0 h) := by
  have hh := fiber_entropy_equal_kernel (readoutProjection (coherentClass j))
    (coherentSourceProjection j) (readoutProjection_coherent_kernel j) (productProbability 0)
  change readoutEntropy (coherentClass j) 0=_ at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro h _
  rw [← coherent_readout_probability_fiber,coherent_readout_probability_zero]

theorem coherent_readout_entropySlope_zero (j : Fin 3) :
    readoutEntropySlope (coherentClass j) 0=
      Curve.convolutionEntropySlope ((pairPermutation j) 0) ((pairPermutation j) 1) 0 := by
  have hh := fiber_entropy_slope_equal_kernel (readoutProjection (coherentClass j))
    (coherentSourceProjection j) (readoutProjection_coherent_kernel j)
    (productProbability 0) (productProbabilityDot 0)
  change readoutEntropySlope (coherentClass j) 0=_ at hh
  rw [hh]
  unfold Curve.convolutionEntropySlope
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  rw [← coherent_readout_probability_fiber,← coherent_readout_tangent_fiber,
    coherent_readout_probability_zero,coherent_readout_tangent_zero]

theorem coherent_mask_entropy_readout_zero (j : Fin 3) (b : Bool) :
    vonNeumannEntropy (regionalState (maskRegion (sixCoherentTerminals j b)) 0).marginalRight.matrix=
      readoutEntropy (coherentClass j) 0 := by
  rw [coherent_mask_entropy_return,coherent_readout_entropy_zero]

theorem coherent_mask_entropy_readout_hasDerivAt_zero (j : Fin 3) (b : Bool) :
    HasDerivAt (fun s => vonNeumannEntropy
      (regionalState (maskRegion (sixCoherentTerminals j b)) s).marginalRight.matrix)
      (readoutEntropySlope (coherentClass j) 0) 0 := by
  rw [coherent_readout_entropySlope_zero]
  exact coherent_mask_entropy_hasDerivAt_unit j b 0 (by norm_num)

end SixBirdsQGGR.Q5
