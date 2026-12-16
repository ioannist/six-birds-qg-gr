import SixBirdsQGGR.Substrate.Inputs.FamilyReadouts
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! The frozen primary pushforward is an actual probability measure, as well
as a normalized finite real law. This supplies measure typing; geometric
interpretation/coherence remains an explicitly separate audit obligation. -/
noncomputable section
open scoped BigOperators ENNReal
namespace SixBirdsQGGR.Substrate.InputFamily

def macroPMF (p : Preparation) : PMF (Fin 4) :=
  PMF.ofFintype (fun x => ENNReal.ofReal (measure p x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (measure_distribution p).1 i)]
    rw [(measure_distribution p).2]
    exact ENNReal.ofReal_one)

theorem macro_pmf_return (p : Preparation) (x : Fin 4) :
    macroPMF p x=ENNReal.ofReal (measure p x) := rfl

def macroMeasure (p : Preparation) : MeasureTheory.Measure (Fin 4) := (macroPMF p).toMeasure

theorem macro_measure_probability (p : Preparation) : MeasureTheory.IsProbabilityMeasure (macroMeasure p) := by
  unfold macroMeasure
  infer_instance

theorem macro_measure_singleton (p : Preparation) (x : Fin 4) :
    macroMeasure p {x}=ENNReal.ofReal (measure p x) := by
  change (macroPMF p).toMeasure {x}=ENNReal.ofReal (measure p x)
  exact ((macroPMF p).toMeasure_apply_singleton x (measurableSet_singleton x)).trans (macro_pmf_return p x)

end SixBirdsQGGR.Substrate.InputFamily
