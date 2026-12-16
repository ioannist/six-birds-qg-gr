import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-! The point-mask and shrinking-mask tests for the massive-source detector.
The position law of the physical detector is the Born position measure. -/

namespace SixBirdsQGGR.Verdict.TemporalDetectorLocalization

open Filter MeasureTheory
open scoped ENNReal Topology

variable {Position : Type*} [MeasurableSpace Position]
variable {position reference : Measure Position} [NoAtoms reference]

theorem point_mask_zero (normal : position ≪ reference) (point : Position) :
    position {point} = 0 :=
  normal (measure_singleton point)

theorem shrinking_masks_zero [IsFiniteMeasure position]
    (normal : position ≪ reference) (point : Position) {mask : ℕ → Set Position}
    (measurable : ∀ n, MeasurableSet (mask n)) (nested : Antitone mask)
    (localized : (⋂ n, mask n) ⊆ {point}) :
    Tendsto (fun n => position (mask n)) atTop (𝓝 0) := by
  have intersection_zero : position (⋂ n, mask n) = 0 :=
    measure_mono_null localized (point_mask_zero normal point)
  simpa only [Function.comp_apply, intersection_zero] using
    (tendsto_measure_iInter_atTop (μ := position)
      (fun n => (measurable n).nullMeasurableSet) nested
      ⟨0, measure_ne_top position (mask 0)⟩)

theorem point_mask_all_miss (normal : position ≪ reference) (point : Position)
    {left right miss : ℝ≥0∞} (clicks : left + right = position {point})
    (complete : miss + (left + right) = 1) :
    left = 0 ∧ right = 0 ∧ miss = 1 := by
  rw [point_mask_zero normal point] at clicks
  have labels_zero : left = 0 ∧ right = 0 := by simpa using clicks
  exact ⟨labels_zero.1, labels_zero.2, by simpa [clicks] using complete⟩

#print axioms point_mask_zero
#print axioms shrinking_masks_zero
#print axioms point_mask_all_miss

end SixBirdsQGGR.Verdict.TemporalDetectorLocalization
