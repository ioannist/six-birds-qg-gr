import SixBirdsQGGR.Process.CombOrderIntegral

/-! Arbitrary probability selectors over measurable ordered process families.
Finite-dimensional PSD trace bounds supply integrability. No finite support or
common memory dimension is imposed. The selector is fixed before test settings. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.Elementwise
open scoped SixBirdsQGGR.MatrixIntegral
open MeasureTheory
namespace SixBirdsQGGR.Process.Comb.Selector
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (W : X → CMatrix Wire Wire)

def barycenter : CMatrix Wire Wire := ∫ x,W x ∂μ

def leftFamily : X → CMatrix Wire Wire := {x | OrderedAB (W x)}.indicator W
def rightFamily : X → CMatrix Wire Wire := {x | OrderedAB (W x)}ᶜ.indicator W

theorem family_split (x : X) : W x=leftFamily W x+rightFamily W x := by
  classical
  by_cases h : OrderedAB (W x) <;> simp [leftFamily,rightFamily,h]

variable {μ W}

theorem left_integrable (hm : Measurable W) (hi : Integrable W μ) :
    Integrable (leftFamily W) μ := hi.indicator (measurable_ab hm)

theorem right_integrable (hm : Measurable W) (hi : Integrable W μ) :
    Integrable (rightFamily W) μ := hi.indicator (measurable_ab hm).compl

theorem left_positive (hp : ∀ᵐ x ∂μ,(W x).PosSemidef) :
    ∀ᵐ x ∂μ,(leftFamily W x).PosSemidef := by
  classical
  filter_upwards [hp] with x hx
  by_cases h : OrderedAB (W x) <;> simp [leftFamily,h,hx,Matrix.PosSemidef.zero]

theorem right_positive (hp : ∀ᵐ x ∂μ,(W x).PosSemidef) :
    ∀ᵐ x ∂μ,(rightFamily W x).PosSemidef := by
  classical
  filter_upwards [hp] with x hx
  by_cases h : OrderedAB (W x) <;> simp [rightFamily,h,hx,Matrix.PosSemidef.zero]

theorem left_ordered : ∀ x,OrderedAB (leftFamily W x) := by
  classical
  intro x
  by_cases h : OrderedAB (W x) <;> simp [leftFamily,h,ordered_zero.1]

theorem right_ordered (ho : ∀ᵐ x ∂μ,OrderedAB (W x) ∨ OrderedBA (W x)) :
    ∀ᵐ x ∂μ,OrderedBA (rightFamily W x) := by
  classical
  filter_upwards [ho] with x hx
  by_cases h : OrderedAB (W x)
  · simp [rightFamily,h,ordered_zero.2]
  · simpa [rightFamily,h] using hx.resolve_left h

theorem barycenter_split (hm : Measurable W) (hi : Integrable W μ) :
    barycenter μ W=(∫ x,leftFamily W x ∂μ)+(∫ x,rightFamily W x ∂μ) := by
  change (∫ x,W x ∂μ)=_
  calc
    _ = ∫ x,leftFamily W x+rightFamily W x ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall (family_split W))
    _ = _ := integral_add (left_integrable hm hi) (right_integrable hm hi)

theorem integrable [IsFiniteMeasure μ] (hm : Measurable W)
    (hp : ∀ᵐ x ∂μ,(W x).PosSemidef) (ht : ∀ᵐ x ∂μ,Matrix.trace (W x)=4) : Integrable W μ := by
  apply MatrixIntegral.bounded_positive_integrable hm.aestronglyMeasurable hp
  filter_upwards [ht] with x hx
  simp [hx]

theorem barycenter_positive (hi : Integrable W μ) (hp : ∀ᵐ x ∂μ,(W x).PosSemidef) :
    (barycenter μ W).PosSemidef := MatrixIntegral.positive_integral hi hp

theorem barycenter_cone (hm : Measurable W) (hi : Integrable W μ)
    (hp : ∀ᵐ x ∂μ,(W x).PosSemidef)
    (ho : ∀ᵐ x ∂μ,OrderedAB (W x) ∨ OrderedBA (W x)) : CausalCone (barycenter μ W) := by
  refine ⟨∫ x,leftFamily W x ∂μ,∫ x,rightFamily W x ∂μ,
    MatrixIntegral.positive_integral (left_integrable hm hi) (left_positive hp),
    integral_ab (left_integrable hm hi) (Filter.Eventually.of_forall left_ordered),
    MatrixIntegral.positive_integral (right_integrable hm hi) (right_positive hp),
    integral_ba (right_integrable hm hi) (right_ordered ho),barycenter_split hm hi⟩

theorem barycenter_trace [IsProbabilityMeasure μ] (hi : Integrable W μ)
    (ht : ∀ᵐ x ∂μ,Matrix.trace (W x)=4) : Matrix.trace (barycenter μ W)=4 := by
  rw [barycenter,MatrixIntegral.trace_return hi,integral_congr_ae ht]
  simp

theorem probability_selector_cone [IsProbabilityMeasure μ] (hm : Measurable W)
    (hp : ∀ᵐ x ∂μ,(W x).PosSemidef)
    (ho : ∀ᵐ x ∂μ,OrderedAB (W x) ∨ OrderedBA (W x))
    (ht : ∀ᵐ x ∂μ,Matrix.trace (W x)=4) : CausalCone (barycenter μ W) :=
  barycenter_cone hm (integrable hm hp ht) hp ho

theorem probability_selector_measured_bound [IsProbabilityMeasure μ] (hm : Measurable W)
    (hp : ∀ᵐ x ∂μ,(W x).PosSemidef)
    (ho : ∀ᵐ x ∂μ,OrderedAB (W x) ∨ OrderedBA (W x))
    (ht : ∀ᵐ x ∂μ,Matrix.trace (W x)=4) :
    0≤MeasurementReturn.measured WitnessModel.witness (barycenter μ W) :=
  MeasurementReturn.measured_cone_bound _ (probability_selector_cone hm hp ho ht)

theorem probability_selector_not_coherent [IsProbabilityMeasure μ] (hm : Measurable W)
    (hp : ∀ᵐ x ∂μ,(W x).PosSemidef)
    (ho : ∀ᵐ x ∂μ,OrderedAB (W x) ∨ OrderedBA (W x))
    (ht : ∀ᵐ x ∂μ,Matrix.trace (W x)=4) : barycenter μ W≠WitnessModel.coherent := by
  intro h
  have hb := probability_selector_measured_bound hm hp ho ht
  rw [h,MeasurementReturn.measured_coherent] at hb
  have hr := (Complex.nonneg_iff.mp hb).1
  norm_num [Complex.div_re] at hr

end SixBirdsQGGR.Process.Comb.Selector
