import SixBirdsQGGR.Tensors.Q5MaskReadouts
import SixBirdsQGGR.Entropy.MatrixCalculus

/-! Original ket and density derivatives for every physical terminal mask,
constructed from the nine original rational amplitudes. Both density-motion
terms survive without an injectivity or diagonal-support hypothesis. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter Topology
namespace SixBirdsQGGR.Q5

def productAmplitude (t : ℝ) (u : Bridge) : ℝ := ∏ e,Curve.amplitude e t (u e)
def productAmplitudeDot (t : ℝ) (u : Bridge) : ℝ :=
  ∑ e,(∏ j∈Finset.univ.erase e,Curve.amplitude j t (u j))*deriv (fun s => Curve.amplitude e s (u e)) t

theorem productAmplitude_hasDerivAt (t : ℝ) (u : Bridge) :
    HasDerivAt (fun s => productAmplitude s u) (productAmplitudeDot t u) t := by
  simpa only [productAmplitude,productAmplitudeDot,smul_eq_mul] using
    HasDerivAt.fun_finset_prod (u := (Finset.univ : Finset (Fin 3)))
      (fun e _ => (Curve.amplitude_differentiableAt e (u e) t).hasDerivAt)

def maskKetSynthesis (S : Finset (Fin 8)) :
    (Bridge → ℝ) →L[ℝ] CMatrix (MaskCoordinates S) (MaskCoordinates Sᶜ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x a b => ∑ u,if a=maskProjection S u ∧ b=maskProjection Sᶜ u then (x u : ℂ) else 0
    map_add' := by
      intro x y
      ext a b
      change (∑ u,if a=maskProjection S u ∧ b=maskProjection Sᶜ u then ((x u+y u : ℝ) : ℂ) else 0)=_
      simp only [Matrix.add_apply]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      by_cases hc : a=maskProjection S u ∧ b=maskProjection Sᶜ u <;> simp [hc]
    map_smul' := by
      intro r x
      ext a b
      change (∑ u,if a=maskProjection S u ∧ b=maskProjection Sᶜ u then ((r*x u : ℝ) : ℂ) else 0)=
        r • ∑ u,if a=maskProjection S u ∧ b=maskProjection Sᶜ u then (x u : ℂ) else 0
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro u _
      by_cases hc : a=maskProjection S u ∧ b=maskProjection Sᶜ u <;> simp [hc,Complex.real_smul] }

theorem maskKetSynthesis_return (S : Finset (Fin 8)) (t : ℝ) :
    regionalKet (maskRegion S) (complexAmplitude t)=maskKetSynthesis S (productAmplitude t) := by
  rw [mask_sparse_synthesis]
  ext a b
  rw [sparse_synthesis_apply]
  simp [maskKetSynthesis,productAmplitude,diagonalAmplitude,complexAmplitude,Complex.ofReal_prod]

def maskKetDot (S : Finset (Fin 8)) (t : ℝ) : CMatrix (MaskCoordinates S) (MaskCoordinates Sᶜ) :=
  maskKetSynthesis S (productAmplitudeDot t)

theorem mask_original_ket_hasDerivAt (S : Finset (Fin 8)) (t : ℝ) :
    HasDerivAt (fun s => regionalKet (maskRegion S) (complexAmplitude s)) (maskKetDot S t) t := by
  have hp : HasDerivAt (fun s => productAmplitude s) (productAmplitudeDot t) t :=
    hasDerivAt_pi.mpr (fun u => productAmplitude_hasDerivAt t u)
  apply ((maskKetSynthesis S).hasFDerivAt.comp_hasDerivAt t hp).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (maskKetSynthesis_return S)

def maskDensityDot (S : Finset (Fin 8)) (t : ℝ) : CMatrix (MaskCoordinates S) (MaskCoordinates S) :=
  let Z := regionalKet (maskRegion S) (complexAmplitude t)
  maskKetDot S t*Zᴴ+Z*(maskKetDot S t)ᴴ

theorem mask_original_density_hasDerivAt (S : Finset (Fin 8)) (t : ℝ) :
    HasDerivAt (fun s => (regionalState (maskRegion S) s).marginalRight.matrix) (maskDensityDot S t) t := by
  have hz := mask_original_ket_hasDerivAt S t
  apply (MatrixCalculus.hasDerivAt_mul _ _ _ _ t hz
    (MatrixCalculus.hasDerivAt_adjoint _ _ _ hz)).congr_of_eventuallyEq
  filter_upwards [] with s
  rw [regionalState_reduction,regional_reduction_return]

end SixBirdsQGGR.Q5
