import SixBirdsQGGR.Tensors.Q5CoherentTangents

/-! Actual modular pairings, including complementary support motion. The
covectors pair with the original constructed matrix tangents, not supplied jets. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter Topology
namespace SixBirdsQGGR.Q5

theorem coherentC_tangent (s : Equiv.Perm (Fin 3)) (t : ℝ) :
    (coherentCDot s t)ᴴ*coherentC s t+(coherentC s t)ᴴ*coherentCDot s t=0 :=
  EntropyVariation.moving_isometry_tangent _ _ t (coherentC_hasDerivAt s t)
    (Filter.Eventually.of_forall (coherentC_isometry s))

theorem coherentComplement_modular_pair (s : Equiv.Perm (Fin 3)) (t : ℝ) :
    (Matrix.trace (coherentComplementTangent s t*
      (-supportedLog (regionalState (coherentComplement s) t).marginalRight.matrix))).re=
        Curve.convolutionEntropySlope (s 0) (s 1) t := by
  let D := Matrix.diagonal (fun h => (Curve.convolution (s 0) (s 1) t h : ℂ))
  let H := Matrix.diagonal (fun h => (Curve.convolutionDot (s 0) (s 1) t h : ℂ))
  have hd : D.IsHermitian := by simp [D,Matrix.IsHermitian]
  have ht : coherentComplementTangent s t=
      EntropyVariation.movingTangent (coherentC s t) (coherentCDot s t) D H := by
    simp [coherentComplementTangent,EntropyVariation.movingTangent,D,H,add_assoc,add_comm,add_left_comm]
  rw [ht,coherentComplement_curve_reduction]
  change (Matrix.trace (EntropyVariation.movingTangent (coherentC s t) (coherentCDot s t) D H*
    (-supportedLog (coherentC s t*D*(coherentC s t)ᴴ)))).re=_
  rw [EntropyVariation.moving_modular_pair _ _ (coherentC_isometry s t) (coherentC_tangent s t) D H hd]
  have hp := coherent_gram_modular_pair s t
  rw [coherent_actual_gram_tangent,coherentA_gram] at hp
  exact hp

theorem coherentComplement_supportMotion_zero (s : Equiv.Perm (Fin 3)) (t : ℝ) :
    Matrix.trace ((coherentCDot s t*
      Matrix.diagonal (fun h => (Curve.convolution (s 0) (s 1) t h : ℂ))*(coherentC s t)ᴴ+
      coherentC s t*Matrix.diagonal (fun h => (Curve.convolution (s 0) (s 1) t h : ℂ))*(coherentCDot s t)ᴴ)*
      (-supportedLog (regionalState (coherentComplement s) t).marginalRight.matrix))=0 := by
  let D := Matrix.diagonal (fun h => (Curve.convolution (s 0) (s 1) t h : ℂ))
  have hd : D.IsHermitian := by simp [D,Matrix.IsHermitian]
  have he : -supportedLog (regionalState (coherentComplement s) t).marginalRight.matrix=
      coherentC s t*(-supportedLog D)*(coherentC s t)ᴴ := by
    rw [coherentComplement_curve_reduction,supportedLog_isometry _ (coherentC_isometry s t) _ hd]
    simp [D,Matrix.mul_neg,Matrix.neg_mul]
  rw [he]
  exact EntropyVariation.rotation_trace_pair _ _ (coherentC_isometry s t) (coherentC_tangent s t)
    D _ (EntropyVariation.supportedLog_commute D hd)

theorem coherent_original_firstLaw_unit (s : Equiv.Perm (Fin 3)) (t : ℝ) (ht : |t|<1) :
    HasDerivAt (fun u => vonNeumannEntropy (regionalState (coherentRegion s) u).marginalRight.matrix)
      (Matrix.trace (((coherentADot s t)ᴴ*coherentA s t+(coherentA s t)ᴴ*coherentADot s t)*
        (-supportedLog ((coherentA s t)ᴴ*coherentA s t)))).re t := by
  rw [coherent_gram_modular_pair]
  apply (Curve.convolution_entropy_hasDerivAt_unit (s 0) (s 1) t ht).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (coherent_curve_entropy s)

theorem coherentComplement_original_firstLaw_unit (s : Equiv.Perm (Fin 3)) (t : ℝ) (ht : |t|<1) :
    HasDerivAt (fun u => vonNeumannEntropy (regionalState (coherentComplement s) u).marginalRight.matrix)
      (Matrix.trace (coherentComplementTangent s t*
        (-supportedLog (regionalState (coherentComplement s) t).marginalRight.matrix))).re t := by
  rw [coherentComplement_modular_pair]
  apply (Curve.convolution_entropy_hasDerivAt_unit (s 0) (s 1) t ht).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (coherentComplement_curve_entropy s)

end SixBirdsQGGR.Q5
