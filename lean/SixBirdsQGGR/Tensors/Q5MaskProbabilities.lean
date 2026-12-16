import SixBirdsQGGR.Tensors.Q5MaskClassification
import SixBirdsQGGR.Tensors.Q5RegularCurve

/-! The original rational Q5 probability curve pushed onto every physical
terminal subset. Missing physical labels remain exact zero probabilities. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
open Filter Topology
namespace SixBirdsQGGR.Q5

def productProbability (t : ℝ) (u : Bridge) : ℝ := ∏ e,Curve.probability e t (u e)
def productProbabilityDot (t : ℝ) (u : Bridge) : ℝ :=
  ∑ e, (∏ j∈Finset.univ.erase e,Curve.probability j t (u j))*Curve.probabilitySlope e t (u e)

theorem productProbability_hasDerivAt (t : ℝ) (u : Bridge) :
    HasDerivAt (fun s => productProbability s u) (productProbabilityDot t u) t := by
  simpa only [productProbability,productProbabilityDot,smul_eq_mul] using
    HasDerivAt.fun_finset_prod (u := (Finset.univ : Finset (Fin 3)))
      (fun e _ => (Curve.probability_differentiableAt e (u e) t).hasDerivAt)

theorem productProbability_nonneg (t : ℝ) (u : Bridge) : 0≤productProbability t u :=
  Finset.prod_nonneg (fun e _ => sq_nonneg _)

theorem productProbability_pos_unit (t : ℝ) (ht : |t|<1) (u : Bridge) : 0 < productProbability t u :=
  Finset.prod_pos (fun e _ => sq_pos_of_pos (Curve.amplitude_pos_unit e (u e) t ht))

theorem productProbability_normalized (t : ℝ) : ∑ u,productProbability t u=1 := by
  unfold productProbability
  rw [← Fintype.prod_sum]
  have hn (e : Fin 3) : ∑ i,Curve.probability e t i=1 := Curve.amplitude_norm e t
  simp only [hn,Finset.prod_const_one]

def maskProbability (S : Finset (Fin 8)) (t : ℝ) : MaskCoordinates S → ℝ :=
  fiberSum (maskProjection S) (productProbability t)

def maskProbabilityDot (S : Finset (Fin 8)) (t : ℝ) : MaskCoordinates S → ℝ :=
  fiberSum (maskProjection S) (productProbabilityDot t)

theorem maskProbability_hasDerivAt (S : Finset (Fin 8)) (t : ℝ) (a : MaskCoordinates S) :
    HasDerivAt (fun s => maskProbability S s a) (maskProbabilityDot S t a) t := by
  unfold maskProbability maskProbabilityDot fiberSum
  apply HasDerivAt.fun_sum
  intro u _
  by_cases hu : maskProjection S u=a
  · simp only [hu,if_true]
    exact productProbability_hasDerivAt t u
  · simpa only [hu,if_false] using hasDerivAt_const t (0 : ℝ)

theorem maskProbability_nonneg (S : Finset (Fin 8)) (t : ℝ) (a : MaskCoordinates S) :
    0 ≤ maskProbability S t a := fiberSum_nonneg _ _ (productProbability_nonneg t) a

theorem maskProbability_normalized (S : Finset (Fin 8)) (t : ℝ) : ∑ a,maskProbability S t a=1 := by
  rw [maskProbability,fiberSum_total,productProbability_normalized]

theorem maskProbability_pos_of_range (S : Finset (Fin 8)) (t : ℝ) (ht : |t|<1)
    (a : MaskCoordinates S) (ha : a∈Set.range (maskProjection S)) : 0 < maskProbability S t a :=
  fiberSum_pos_of_range _ _ (productProbability_pos_unit t ht) a ha

theorem maskProbability_zero_of_not_range (S : Finset (Fin 8)) (a : MaskCoordinates S)
    (ha : a∉Set.range (maskProjection S)) (t : ℝ) : maskProbability S t a=0 :=
  fiberSum_zero_of_not_range _ _ a ha

theorem maskProbabilityDot_zero_of_not_range (S : Finset (Fin 8)) (a : MaskCoordinates S)
    (ha : a∉Set.range (maskProjection S)) (t : ℝ) : maskProbabilityDot S t a=0 :=
  fiberSum_zero_of_not_range _ _ a ha

theorem maskProbabilityDot_sum (S : Finset (Fin 8)) (t : ℝ) : ∑ a,maskProbabilityDot S t a=0 := by
  have hd := HasDerivAt.fun_sum (fun a (_ : a∈(Finset.univ : Finset (MaskCoordinates S))) =>
    maskProbability_hasDerivAt S t a)
  have hc : HasDerivAt (fun s => ∑ a,maskProbability S s a) 0 t := by
    apply (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (maskProbability_normalized S)
  exact hd.unique hc

theorem diagonalAmplitude_probability (t : ℝ) (u : Bridge) :
    diagonalAmplitude (complexAmplitude t) u*star (diagonalAmplitude (complexAmplitude t) u)=
      (productProbability t u : ℂ) := by
  simp [diagonalAmplitude,productProbability,complexAmplitude,Curve.probability,
    Complex.star_def,Complex.ofReal_prod,← Finset.prod_mul_distrib,pow_two]

theorem mask_amplitude_pushforward (S : Finset (Fin 8)) (t : ℝ) :
    fiberSum (maskProjection S) (fun u => diagonalAmplitude (complexAmplitude t) u*
      star (diagonalAmplitude (complexAmplitude t) u))=
        fun a => (maskProbability S t a : ℂ) := by
  funext a
  unfold maskProbability fiberSum
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : maskProjection S u=a
  · simpa only [hu,if_true] using diagonalAmplitude_probability t u
  · simp [hu]

theorem mask_curve_reduction_diagonal (S : Finset (Fin 8)) (t : ℝ)
    (hg : Function.Injective (maskProjection Sᶜ)) :
    (regionalState (maskRegion S) t).marginalRight.matrix=
      Matrix.diagonal (fun a => (maskProbability S t a : ℂ)) := by
  rw [regionalState_reduction,mask_reduction_diagonal S _ hg]
  rw [mask_amplitude_pushforward]

end SixBirdsQGGR.Q5
