import SixBirdsQGGR.Substrate.MetricBorel.ActualMetric
import SixBirdsQGGR.Substrate.Inputs.NotchReadouts
import SixBirdsQGGR.Substrate.Inputs.Fidelity
import SixBirdsQGGR.Substrate.Inputs.Landing

/-! This packet fills metric/Borel applicability for the frozen P112 input
maps. It makes no sibling census, infinite coherence or autonomy assertion. -/
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped ENNReal BigOperators
namespace SixBirdsQGGR.Substrate.MetricBorel
open InputFamily InputCode Retained

theorem original_same_simplex_metric_measure (c : Fin 2122) (p : Preparation) :
    letI := actualMetric c
    (∀ x y,edist x y=distance retainedK c x y) ∧
    BorelSpace (Fin 4) ∧
    MeasureTheory.IsProbabilityMeasure (macroMeasure p) ∧
    (∀ x,macroMeasure p {x}=ENNReal.ofReal (measure p x)) ∧
    BornCalculus.GIsDensity 32 (frame c).s (qQ c p) ∧
    GeoSBT.IsDistribution (RetainedNotch.qC c p).2.2 ∧
    join c p=p := by
  letI := actualMetric c
  exact ⟨actual_metric_distance c,actual_borel_space c,macro_measure_probability p,
    macro_measure_singleton p,retained_frame_domain c p,
    RetainedNotch.actual_qC_complete c p,rfl⟩

/-- The original mathematical normalized update remains N(p K^m), never a
power of the Plot proxy. No native floating-step identity is asserted. -/
theorem original_update_unchanged (c : Fin 2122) (m : ℕ) (p : Preparation) :
    (∀ j,0≤BornCalculus.normalizedKernel32 ((retainedK c)^m) p j) ∧
    (∑ j,BornCalculus.normalizedKernel32 ((retainedK c)^m) p j)=1 :=
  all_original_power_updates_total c m p

/-- Full frozen input return with the missing actual metric/Borel applicability
now derived on the same carrier and every original preparation. -/
theorem original_INPUTS_metric_borel_returns (c : Fin 2122) (m : ℕ) (p : Preparation) :
    letI := actualMetric c
    BorelSpace (Fin 4) ∧
    MeasureTheory.IsProbabilityMeasure (macroMeasure p) ∧
    (∀ A : Set (Fin 4),macroMeasure p A=
      ∑ x : Fin 4,if x∈A then ENNReal.ofReal (measure p x) else 0) ∧
    (∀ x y,edist x y=distance retainedK c x y) ∧
    ((∀ j,0≤BornCalculus.normalizedKernel32 ((retainedK c)^m) p j) ∧
      (∑ j,BornCalculus.normalizedKernel32 ((retainedK c)^m) p j)=1) ∧
    BornCalculus.GIsDensity 32 (frame c).s (qQ c p) ∧
    GeoSBT.IsDistribution (qG retainedK c p).2 ∧
    GeoSBT.IsDistribution (RetainedNotch.qC c p).2.2 ∧
    (∀ j,(∑ i,stationaryReference c i*proxy (retainedK c) i j)=stationaryReference c j) ∧
    0≤RetainedNotch.stationaryArrow c ∧
    (∀ x y z,distance retainedK c x x=0 ∧
      distance retainedK c x y=distance retainedK c y x ∧
      distance retainedK c x z≤distance retainedK c x y+distance retainedK c y z) ∧
    join c p=p := by
  letI := actualMetric c
  exact ⟨actual_borel_space c,macro_measure_probability p,actual_borel_set_mass c p,
    actual_metric_distance c,RetainedInputLanding.original_INPUTS_constructed_returns c m p⟩

end SixBirdsQGGR.Substrate.MetricBorel
