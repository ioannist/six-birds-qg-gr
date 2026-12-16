import SixBirdsQGGR.Tensors.Q5CoherentMotionControl

/-! Lawful density curves with identical entropy but different physical
derivatives: freeze the actual complementary support while keeping the same
normalized convolution curve. Both families meet at the original state. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter Topology
namespace SixBirdsQGGR.Q5

def convolutionDensity (e f : Fin 3) (t : ℝ) : Density (Fin 3) where
  matrix := Matrix.diagonal (fun h => (Curve.convolution e f t h : ℂ))
  positive := Matrix.posSemidef_diagonal_iff.mpr
    (fun h => Complex.zero_le_real.mpr (Curve.convolution_nonneg e f h t))
  trace_one := by
    rw [Matrix.trace_diagonal,← Complex.ofReal_sum]
    exact_mod_cast Curve.convolution_normalized e f t

def frozenCoherentDensity (s : Equiv.Perm (Fin 3)) (t : ℝ) : Density PairCopy :=
  (convolutionDensity (s 0) (s 1) t).encode (coherentC s 0) (coherentC_isometry s 0)

theorem frozenCoherent_initial (s : Equiv.Perm (Fin 3)) :
    (frozenCoherentDensity s 0).matrix=(regionalState (coherentComplement s) 0).marginalRight.matrix :=
  (coherentComplement_curve_reduction s 0).symm

theorem frozenCoherent_entropy (s : Equiv.Perm (Fin 3)) (t : ℝ) :
    vonNeumannEntropy (frozenCoherentDensity s t).matrix=
      vonNeumannEntropy (regionalState (coherentComplement s) t).marginalRight.matrix := by
  rw [coherentComplement_curve_entropy]
  change vonNeumannEntropy ((convolutionDensity (s 0) (s 1) t).encode _ _).matrix=_
  rw [density_entropy_encode]
  change vonNeumannEntropy (Matrix.diagonal (fun h => (Curve.convolution (s 0) (s 1) t h : ℂ)))=_
  rw [vonNeumannEntropy_diagonal]
  simp [Real.negMulLog,Finset.sum_neg_distrib]

theorem frozenCoherent_hasDerivAt (s : Equiv.Perm (Fin 3)) (t : ℝ) :
    HasDerivAt (fun u => (frozenCoherentDensity s u).matrix)
      (coherentC s 0*Matrix.diagonal (fun h => (Curve.convolutionDot (s 0) (s 1) t h : ℂ))*(coherentC s 0)ᴴ) t := by
  have hp := MatrixCalculus.hasDerivAt_mul (fun _ : ℝ => coherentC s 0)
    (fun u => Matrix.diagonal (fun h => (Curve.convolution (s 0) (s 1) u h : ℂ))) _ _ t
    (hasDerivAt_const t _) (convolutionMatrix_hasDerivAt s t)
  have hd := MatrixCalculus.hasDerivAt_mul _ (fun _ : ℝ => (coherentC s 0)ᴴ) _ _ t hp (hasDerivAt_const t _)
  simpa only [Matrix.zero_mul,zero_add,Matrix.mul_zero,add_zero] using hd

theorem frozenCoherent_derivative_differs (j : Fin 3) :
    deriv (fun t => (regionalState (coherentComplement (pairPermutation j)) t).marginalRight.matrix) 0≠
      deriv (fun t => (frozenCoherentDensity (pairPermutation j) t).matrix) 0 := by
  rw [(coherentComplement_original_density_hasDerivAt (pairPermutation j) 0).deriv,
    (frozenCoherent_hasDerivAt (pairPermutation j) 0).deriv]
  exact coherentComplementTangent_ne_bulk_only j

end SixBirdsQGGR.Q5
