import SixBirdsQGGR.Process.MeasurementReturn

/-! Faithfulness of real calibrated event probabilities on full 64-wire positive
process matrices, including unnormalized branches and zero. The algebraic
complex-data lemma holds on all matrices. This is tomography, not an independent
characterization of the physically preparable image. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.TomographyFaithful
open ProductFrame MeasurementReturn LocalFrame

theorem selected_complex_faithful (W V : CMatrix Wire Wire)
    (h : ∀ r : Settings, probability r 0 0 0 W = probability r 0 0 0 V) : W = V := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro H
  rw [← statistic_return H W,← statistic_return H V]
  apply Finset.sum_congr rfl
  intro r _
  have hr := h r
  rw [selected_return,selected_return] at hr
  have ht : Matrix.trace (primal r * W) = Matrix.trace (primal r * V) := by
    linear_combination (8 : ℂ) * hr
  rw [born_return,born_return]
  exact congrArg (fun z : ℂ => coefficient H r * z) ht

theorem probability_im_zero (r : Settings) (a b c : Qubit) (W : CMatrix Wire Wire)
    (hW : W.PosSemidef) : (probability r a b c W).im = 0 :=
  (Complex.nonneg_iff.mp (probability_nonnegative r a b c W hW)).2.symm

theorem selected_real_iff (W V : CMatrix Wire Wire) (hW : W.PosSemidef) (hV : V.PosSemidef) :
    (∀ r : Settings, (probability r 0 0 0 W).re = (probability r 0 0 0 V).re) ↔ W = V := by
  constructor
  · intro h
    apply selected_complex_faithful W V
    intro r
    exact Complex.ext (h r) (by rw [probability_im_zero r 0 0 0 W hW,
      probability_im_zero r 0 0 0 V hV])
  · rintro rfl r
    rfl

theorem all_real_iff (W V : CMatrix Wire Wire) (hW : W.PosSemidef) (hV : V.PosSemidef) :
    (∀ (r : Settings) (a b c : Qubit),
      (probability r a b c W).re = (probability r a b c V).re) ↔ W = V := by
  constructor
  · intro h
    exact (selected_real_iff W V hW hV).mp (fun r => h r 0 0 0)
  · rintro rfl r a b c
    rfl

end SixBirdsQGGR.Process.TomographyFaithful
