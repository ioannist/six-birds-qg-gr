import SixBirdsQGGR.Tensors.Q5RegularCurve

/-! Actual convolution probabilities and entropy derivatives of the declared
rational Q5 curve. No probability jet or entropy response is supplied. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
open Filter Topology
namespace SixBirdsQGGR.Q5.Curve

def convolution (e f : Fin 3) (t : ℝ) (h : Fin 3) : ℝ :=
  ∑ i, probability e t i*probability f t (h-i)

def convolutionDot (e f : Fin 3) (t : ℝ) (h : Fin 3) : ℝ :=
  ∑ i, (probabilitySlope e t i*probability f t (h-i)+
    probability e t i*probabilitySlope f t (h-i))

theorem convolution_hasDerivAt (e f h : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => convolution e f s h) (convolutionDot e f t h) t := by
  unfold convolution convolutionDot
  apply HasDerivAt.fun_sum
  intro i _
  exact (probability_differentiableAt e i t).hasDerivAt.mul
    (probability_differentiableAt f (h-i) t).hasDerivAt

theorem convolution_nonneg (e f h : Fin 3) (t : ℝ) : 0≤convolution e f t h :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem convolution_pos_unit (e f h : Fin 3) (t : ℝ) (ht : |t|<1) :
    0 < convolution e f t h := by
  apply Finset.sum_pos
  · intro i _
    exact mul_pos (sq_pos_of_pos (amplitude_pos_unit e i t ht))
      (sq_pos_of_pos (amplitude_pos_unit f (h-i) t ht))
  · exact Finset.univ_nonempty

theorem convolution_normalized (e f : Fin 3) (t : ℝ) : ∑ h,convolution e f t h=1 := by
  unfold convolution
  rw [Finset.sum_comm]
  calc
    _ = ∑ i,probability e t i*(∑ h,probability f t (h-i)) := by simp only [Finset.mul_sum]
    _ = ∑ i,probability e t i := by
      apply Finset.sum_congr rfl
      intro i _
      have hs : (∑ h,probability f t (h-i))=1 :=
        (Equiv.sum_comp (Equiv.subRight i) (probability f t)).trans (amplitude_norm f t)
      rw [hs,mul_one]
    _ = 1 := amplitude_norm e t

theorem convolutionDot_sum (e f : Fin 3) (t : ℝ) : ∑ h,convolutionDot e f t h=0 := by
  have hd := HasDerivAt.fun_sum (fun h (_ : h∈(Finset.univ : Finset (Fin 3))) => convolution_hasDerivAt e f h t)
  have hc : HasDerivAt (fun s => ∑ h,convolution e f s h) 0 t := by
    apply (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (convolution_normalized e f)
  exact hd.unique hc

def convolutionEntropySlope (e f : Fin 3) (t : ℝ) : ℝ :=
  -∑ h,convolutionDot e f t h*Real.log (convolution e f t h)

theorem convolution_entropy_hasDerivAt_unit (e f : Fin 3) (t : ℝ) (ht : |t|<1) :
    HasDerivAt (fun s => ∑ h,Real.negMulLog (convolution e f s h))
      (convolutionEntropySlope e f t) t := by
  have hd : HasDerivAt (fun s => ∑ h,Real.negMulLog (convolution e f s h))
      (∑ h,(-Real.log (convolution e f t h)-1)*convolutionDot e f t h) t := by
    apply HasDerivAt.fun_sum
    intro h _
    exact (Real.hasDerivAt_negMulLog (ne_of_gt (convolution_pos_unit e f h t ht))).comp t
      (convolution_hasDerivAt e f h t)
  convert hd using 1
  simp only [convolutionEntropySlope,sub_mul,neg_mul,one_mul,Finset.sum_sub_distrib,
    Finset.sum_neg_distrib,convolutionDot_sum,sub_zero,mul_comm]

theorem convolutionDot_zero (e f h : Fin 3) : convolutionDot e f 0 h=
    ∑ i, (probabilityDot e i*initial f (h-i)^2+initial e i^2*probabilityDot f (h-i)) := by
  unfold convolutionDot
  apply Finset.sum_congr rfl
  intro i _
  have he : probabilitySlope e 0 i=probabilityDot e i := (probability_hasDerivAt_zero e i).deriv
  have hf : probabilitySlope f 0 (h-i)=probabilityDot f (h-i) := (probability_hasDerivAt_zero f (h-i)).deriv
  rw [he,hf]
  simp [probability,amplitude_zero]

end SixBirdsQGGR.Q5.Curve
