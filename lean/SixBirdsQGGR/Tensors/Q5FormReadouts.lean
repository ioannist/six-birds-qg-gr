import SixBirdsQGGR.Foundation.FiberReadout
import SixBirdsQGGR.Tensors.Q5FormPurity

/-! Probability and actual tangent compression by observed forms. The fixed
81-label form carrier includes unreachable zeros and is a readout carrier,
not an identification of the original physical matrices. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Q5
set_option maxRecDepth 10000
set_option maxHeartbeats 0

abbrev FormCoordinates := Fin 4 → Fin 3

def formProjection (T : Finset (Fin 4)) (u : Bridge) : FormCoordinates :=
  fun j => if j∈T then formValue u j else 0

theorem formProjection_eq_iff (T : Finset (Fin 4)) (u v : Bridge) :
    formProjection T u=formProjection T v ↔ formCollision T u v := by
  constructor
  · intro he j hj
    have hh := congrFun he j
    simpa only [formProjection,if_pos hj] using hh
  · intro he
    funext j
    by_cases hj : j∈T
    · simpa only [formProjection,if_pos hj] using he j hj
    · simp only [formProjection,if_neg hj]

theorem mask_form_equal_kernel (S : Finset (Fin 8)) (u v : Bridge) :
    maskProjection S u=maskProjection S v ↔
      formProjection (maskForms S) u=formProjection (maskForms S) v := by
  rw [maskProjection_eq_sourceCollision,formProjection_eq_iff,sourceCollision_iff_formCollision]

def formProbability (T : Finset (Fin 4)) (t : ℝ) : FormCoordinates → ℝ :=
  fiberSum (formProjection T) (productProbability t)
def formProbabilityDot (T : Finset (Fin 4)) (t : ℝ) : FormCoordinates → ℝ :=
  fiberSum (formProjection T) (productProbabilityDot t)

def formEntropy (T : Finset (Fin 4)) (t : ℝ) : ℝ :=
  ∑ a,Real.negMulLog (formProbability T t a)
def formEntropySlope (T : Finset (Fin 4)) (t : ℝ) : ℝ :=
  -∑ a,formProbabilityDot T t a*Real.log (formProbability T t a)

theorem mask_form_probability_return (S : Finset (Fin 8)) (t : ℝ)
    (a : Set.range (maskProjection S)) :
    maskProbability S t a.val=formProbability (maskForms S) t
      (kernelRangeEquiv (maskProjection S) (formProjection (maskForms S)) (mask_form_equal_kernel S) a).val :=
  fiberSum_equal_kernel_range _ _ (mask_form_equal_kernel S) _ a

theorem mask_form_tangent_return (S : Finset (Fin 8)) (t : ℝ)
    (a : Set.range (maskProjection S)) :
    maskProbabilityDot S t a.val=formProbabilityDot (maskForms S) t
      (kernelRangeEquiv (maskProjection S) (formProjection (maskForms S)) (mask_form_equal_kernel S) a).val :=
  fiberSum_equal_kernel_range _ _ (mask_form_equal_kernel S) _ a

theorem mask_form_entropy_return (S : Finset (Fin 8)) (t : ℝ) :
    (∑ a,Real.negMulLog (maskProbability S t a))=formEntropy (maskForms S) t :=
  fiber_entropy_equal_kernel _ _ (mask_form_equal_kernel S) _

theorem mask_form_entropySlope_return (S : Finset (Fin 8)) (t : ℝ) :
    maskEntropySlope S t=formEntropySlope (maskForms S) t :=
  fiber_entropy_slope_equal_kernel _ _ (mask_form_equal_kernel S) _ _

theorem nonexceptional_original_form_entropy (S : Finset (Fin 8)) (hS : S∉exceptionalMasks) (t : ℝ) :
    vonNeumannEntropy (regionalState (maskRegion S) t).marginalRight.matrix=
      formEntropy (maskForms (diagonalReadoutMask S)) t := by
  rw [nonexceptional_mask_entropy S hS,mask_form_entropy_return]

theorem nonexceptional_original_form_hasDerivAt (S : Finset (Fin 8))
    (hS : S∉exceptionalMasks) (t : ℝ) (ht : |t|<1) :
    HasDerivAt (fun s => vonNeumannEntropy (regionalState (maskRegion S) s).marginalRight.matrix)
      (formEntropySlope (maskForms (diagonalReadoutMask S)) t) t := by
  rw [← mask_form_entropySlope_return]
  exact nonexceptional_original_entropy_hasDerivAt_unit S hS t ht

theorem formProbability_hasDerivAt (T : Finset (Fin 4)) (t : ℝ) (a : FormCoordinates) :
    HasDerivAt (fun s => formProbability T s a) (formProbabilityDot T t a) t := by
  unfold formProbability formProbabilityDot fiberSum
  apply HasDerivAt.fun_sum
  intro u _
  by_cases hu : formProjection T u=a
  · simpa only [if_pos hu] using productProbability_hasDerivAt t u
  · simpa only [if_neg hu] using hasDerivAt_const t (0 : ℝ)

def formSupport (T : Finset (Fin 4)) : Finset FormCoordinates :=
  Finset.univ.image (formProjection T)

theorem formSupport_card (T : Finset (Fin 4)) : (formSupport T).card=3^(min T.card 3) := by
  have hc : ∀ T : Finset (Fin 4),(formSupport T).card=3^(min T.card 3) := by decide
  exact hc T

theorem formSupport_range (T : Finset (Fin 4)) (a : FormCoordinates) :
    a∈formSupport T ↔ a∈Set.range (formProjection T) := by simp [formSupport]

theorem mask_projection_support_card (S : Finset (Fin 8)) :
    Fintype.card (Set.range (maskProjection S))=3^(min (maskForms S).card 3) := by
  have h1 : Fintype.card (Set.range (maskProjection S))=
      Fintype.card (Set.range (formProjection (maskForms S))) :=
    Fintype.card_congr (kernelRangeEquiv (maskProjection S) (formProjection (maskForms S)) (mask_form_equal_kernel S))
  have he : Fintype.card (Set.range (formProjection (maskForms S)))=(formSupport (maskForms S)).card := by
    classical
    let e : Set.range (formProjection (maskForms S)) ≃ (formSupport (maskForms S)) :=
      Equiv.subtypeEquivRight (fun a => (formSupport_range (maskForms S) a).symm)
    have hh : Fintype.card (Set.range (formProjection (maskForms S)))=
        Fintype.card (formSupport (maskForms S)) := Fintype.card_congr e
    exact hh.trans (Fintype.card_coe (formSupport (maskForms S)))
  exact h1.trans (he.trans (formSupport_card _))

end SixBirdsQGGR.Q5
