import SixBirdsQGGR.Process.OutcomeDecoder
import SixBirdsQGGR.Process.TomographyFaithful

/-! Explicit full-complex reconstruction from each fixed lab-outcome column.
This also identifies the finite-dimensional Borel sigma algebra with the
calibrated probability interface. No process measurability premise is needed
when the actual native probabilities are known measurable. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.Elementwise
open scoped SixBirdsQGGR.MatrixIntegral
open MeasureTheory
namespace SixBirdsQGGR.Process.CalibratedObservation
open ProductFrame

def reconstructZero (p : Settings → ℂ) : CMatrix Wire Wire := fun i j =>
  ∑ r : Settings,(8*coefficient (Matrix.single j i 1) r)*p r

def reconstruct (a b : Qubit) (p : Settings → ℂ) : CMatrix Wire Wire := reconstructZero (decode a b p)

theorem complex_statistic_return (H W : CMatrix Wire Wire) :
    (∑ r : Settings,(8*coefficient H r)*MeasurementReturn.probability r 0 0 0 W)=Matrix.trace (H*W) := by
  calc
    _ = ∑ r : Settings,coefficient H r*bornFinal (LocalFrame.projector r.1)
        (LocalFrame.projector r.2.1) (LocalFrame.projector r.2.2) W := by
      apply Finset.sum_congr rfl
      intro r _
      rw [MeasurementReturn.selected_return,born_return]
      change (8*coefficient H r)*((1/8:ℂ)*Matrix.trace (primal r*W))=
        coefficient H r*Matrix.trace (primal r*W)
      ring
    _ = _ := statistic_return H W

theorem reconstruct_zero_return (W : CMatrix Wire Wire) :
    reconstructZero (fun r => MeasurementReturn.probability r 0 0 0 W)=W := by
  ext i j
  rw [reconstructZero,complex_statistic_return]
  simp [Matrix.trace_single_mul]

theorem reconstruct_return (a b : Qubit) (W : CMatrix Wire Wire) :
    reconstruct a b (fun r => MeasurementReturn.probability r a b 0 W)=W := by
  have hd : decode a b (fun r => MeasurementReturn.probability r a b 0 W)=
      fun r => MeasurementReturn.probability r 0 0 0 W := by
    funext r
    exact decode_return a b W r
  rw [reconstruct,hd,reconstruct_zero_return]

theorem fixed_outcome_faithful (a b : Qubit) (W V : CMatrix Wire Wire)
    (h : ∀ r : Settings,MeasurementReturn.probability r a b 0 W=MeasurementReturn.probability r a b 0 V) : W=V := by
  rw [← reconstruct_return a b W,← reconstruct_return a b V]
  congr 1
  funext r
  exact h r

/-- Real event data suffice on positive matrices; no normalization is used. -/
def reconstructReal (a b : Qubit) (p : Settings → ℝ) : CMatrix Wire Wire :=
  reconstruct a b (fun r => (p r : ℂ))

theorem reconstruct_real_return (a b : Qubit) (W : CMatrix Wire Wire) (hW : W.PosSemidef) :
    reconstructReal a b (fun r => (MeasurementReturn.probability r a b 0 W).re)=W := by
  have he : (fun r => ((MeasurementReturn.probability r a b 0 W).re : ℂ))=
      fun r => MeasurementReturn.probability r a b 0 W := by
    funext r
    apply Complex.ext
    · simp
    · simp [TomographyFaithful.probability_im_zero r a b 0 W hW]
  rw [reconstructReal,he,reconstruct_return]

variable {X : Type} [MeasurableSpace X] (p : X → Settings → ℂ)
  (hp : ∀ r,Measurable (fun x => p x r))

include hp

theorem decode_first_measurable (a : Qubit) (r : Settings) :
    Measurable (fun x => decodeFirst a (p x) r) := by
  by_cases ha : a=0
  · simpa only [decodeFirst,ha,ite_true] using hp r
  · have hs : Measurable (fun x => ∑ k : Fin 4,p x (diagonalSetting k,r.2.1,r.2.2)) :=
      Finset.measurable_sum _ (fun _ _ => hp _)
    simpa only [decodeFirst,ha,ite_false] using (measurable_const.mul hs).sub (hp r)

theorem decode_second_measurable (b : Qubit) (r : Settings) :
    Measurable (fun x => decodeSecond b (p x) r) := by
  by_cases hb : b=0
  · simpa only [decodeSecond,hb,ite_true] using hp r
  · have hs : Measurable (fun x => ∑ k : Fin 4,p x (r.1,diagonalSetting k,r.2.2)) :=
      Finset.measurable_sum _ (fun _ _ => hp _)
    simpa only [decodeSecond,hb,ite_false] using (measurable_const.mul hs).sub (hp r)

theorem decode_measurable (a b : Qubit) (r : Settings) :
    Measurable (fun x => decode a b (p x) r) :=
  decode_second_measurable (fun x => decodeFirst a (p x)) (decode_first_measurable p hp a) b r

theorem reconstruct_zero_measurable : Measurable (fun x => reconstructZero (p x)) := by
  change @Measurable X (Wire → Wire → ℂ) _ (borel _) _
  rw [← @BorelSpace.measurable_eq (Wire → Wire → ℂ) _ MeasurableSpace.pi inferInstance]
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact Finset.measurable_sum _ (fun r _ => measurable_const.mul (hp r))

theorem reconstruct_measurable (a b : Qubit) : Measurable (fun x => reconstruct a b (p x)) :=
  reconstruct_zero_measurable (fun x => decode a b (p x)) (decode_measurable p hp a b)

omit hp

theorem measurable_iff_probabilities (a b : Qubit) (W : X → CMatrix Wire Wire) :
    Measurable W ↔ ∀ r : Settings,Measurable (fun x => MeasurementReturn.probability r a b 0 (W x)) := by
  constructor
  · intro hm r
    have hc : Continuous (fun V : CMatrix Wire Wire => MeasurementReturn.probability r a b 0 V) := by
      exact (Feedback.Selector.probabilityLinear r a b 0).toContinuousLinearMap.continuous.congr
        (Feedback.Selector.probability_linear_return r a b 0)
    exact hc.measurable.comp hm
  · intro hm
    have h := reconstruct_measurable (fun x r => MeasurementReturn.probability r a b 0 (W x)) hm a b
    simpa only [reconstruct_return] using h

theorem measurable_iff_real_probabilities (a b : Qubit) (W : X → CMatrix Wire Wire)
    (hW : ∀ x,(W x).PosSemidef) :
    Measurable W ↔ ∀ r : Settings,Measurable (fun x => (MeasurementReturn.probability r a b 0 (W x)).re) := by
  constructor
  · intro hm r
    exact Complex.continuous_re.measurable.comp ((measurable_iff_probabilities a b W).mp hm r)
  · intro hm
    apply (measurable_iff_probabilities a b W).mpr
    intro r
    have h := (hm r).complex_ofReal
    have he (x : X) : ((MeasurementReturn.probability r a b 0 (W x)).re : ℂ)=
        MeasurementReturn.probability r a b 0 (W x) := by
      apply Complex.ext
      · simp
      · simp [TomographyFaithful.probability_im_zero r a b 0 (W x) (hW x)]
    simpa only [he] using h

end SixBirdsQGGR.Process.CalibratedObservation
