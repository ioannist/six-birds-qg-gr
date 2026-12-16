import SixBirdsQGGR.Substrate.SiblingCensus.CensusRelations
import SixBirdsQGGR.Substrate.MetricBorel.MetricLanding
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open scoped BigOperators ENNReal
namespace SixBirdsQGGR.Substrate.SiblingCensus
open InputFamily InputCode

/-- The actual P112 probability measure, equipped by the sealed P143 bridge
with the Borel structure of its exact same metric and same Fin4 carrier. -/
def metricMeasureReadout (a : Fin 2122) (p : Preparation) :=
  (distance retainedK a,macroMeasure p)

theorem macro_measure_recovers_law {p q : Preparation}
    (he : macroMeasure p=macroMeasure q) : measure p=measure q := by
  funext x
  have hm := congrArg (fun μ : MeasureTheory.Measure (Fin 4) => μ {x}) he
  change macroMeasure p {x}=macroMeasure q {x} at hm
  rw [macro_measure_singleton,macro_measure_singleton] at hm
  exact (ENNReal.ofReal_eq_ofReal_iff ((measure_distribution p).1 x) ((measure_distribution q).1 x)).mp hm

theorem law_recovers_macro_measure {p q : Preparation} (he : measure p=measure q) :
    macroMeasure p=macroMeasure q := by
  have hp : macroPMF p=macroPMF q := by
    ext x
    simp only [macro_pmf_return]
    rw [he]
  exact congrArg PMF.toMeasure hp

theorem actual_metric_measure_fibres (a : Fin 2122) (p q : Preparation) :
    metricMeasureReadout a p=metricMeasureReadout a q ↔ qG retainedK a p=qG retainedK a q := by
  constructor
  · intro h
    apply Prod.ext
    · rfl
    · exact macro_measure_recovers_law (congrArg Prod.snd h)
  · intro h
    apply Prod.ext
    · rfl
    · exact law_recovers_macro_measure (congrArg Prod.snd h)

theorem actual_borel_opposite_split_pairs (a : Fin 2122) :
    (∃ p q : Preparation,qQ a p=qQ a q ∧ metricMeasureReadout a p ≠ metricMeasureReadout a q) ∧
    (∃ p q : Preparation,metricMeasureReadout a p=metricMeasureReadout a q ∧ qQ a p ≠ qQ a q) := by
  obtain ⟨⟨p,q,hQ,hG⟩,⟨r,s,hG',hQ'⟩⟩ := all_retained_opposite_split_pairs a
  exact ⟨⟨p,q,hQ,fun h => hG ((actual_metric_measure_fibres a p q).mp h)⟩,
    ⟨r,s,(actual_metric_measure_fibres a r s).mpr hG',hQ'⟩⟩

/-- Actual carrier/metric/Borel applicability is derived for each preparation,
while both original-domain split pairs are supplied for every retained case. -/
theorem original_L1_CENSUS_static_return (a : Fin 2122) :
    (∀ p : Preparation,
      letI := MetricBorel.actualMetric a
      BorelSpace (Fin 4) ∧ MeasureTheory.IsProbabilityMeasure (macroMeasure p) ∧
      (∀ x y,edist x y=(metricMeasureReadout a p).1 x y) ∧
      (∀ x,(metricMeasureReadout a p).2 {x}=ENNReal.ofReal (measure p x)) ∧
      BornCalculus.GIsDensity 32 (frame a).s (qQ a p) ∧
      GeoSBT.IsDistribution (RetainedNotch.qC a p).2.2) ∧
    ((∃ p q : Preparation,qQ a p=qQ a q ∧ metricMeasureReadout a p ≠ metricMeasureReadout a q) ∧
    (∃ p q : Preparation,metricMeasureReadout a p=metricMeasureReadout a q ∧ qQ a p ≠ qQ a q)) ∧
    Function.Injective (RetainedNotch.qC a) := by
  refine ⟨?_,actual_borel_opposite_split_pairs a,actual_causal_injective a⟩
  intro p
  letI := MetricBorel.actualMetric a
  exact ⟨MetricBorel.actual_borel_space a,macro_measure_probability p,
    MetricBorel.actual_metric_distance a,macro_measure_singleton p,
    retained_frame_domain a p,RetainedNotch.actual_qC_complete a p⟩

end SixBirdsQGGR.Substrate.SiblingCensus

namespace SixBirdsQGGR.Substrate.SiblingCensus
open InputFamily

theorem actual_causal_recovers_borel_geometry (a : Fin 2122) :
    ∃ f : Set.range (RetainedNotch.qC a) →
      (Fin 4 → Fin 4 → ℝ≥0∞) × MeasureTheory.Measure (Fin 4),
      ∀ p,metricMeasureReadout a p=f ⟨RetainedNotch.qC a p,⟨p,rfl⟩⟩ :=
  any_readout_factors_causal a (metricMeasureReadout a)

theorem actual_borel_geometry_not_through_quantum (a : Fin 2122) :
    ¬ ∃ f : Set.range (qQ a) →
      (Fin 4 → Fin 4 → ℝ≥0∞) × MeasureTheory.Measure (Fin 4),
      ∀ p,metricMeasureReadout a p=f ⟨qQ a p,⟨p,rfl⟩⟩ := by
  rw [BornCalculus.factor_on_image_iff]
  intro h
  obtain ⟨⟨p,q,hQ,hG⟩,_⟩ := actual_borel_opposite_split_pairs a
  exact hG (h p q hQ)

theorem actual_quantum_not_through_borel_geometry (a : Fin 2122) :
    ¬ ∃ f : Set.range (metricMeasureReadout a) → BornCalculus.M2,
      ∀ p,qQ a p=f ⟨metricMeasureReadout a p,⟨p,rfl⟩⟩ := by
  rw [BornCalculus.factor_on_image_iff]
  intro h
  obtain ⟨_,⟨p,q,hG,hQ⟩⟩ := actual_borel_opposite_split_pairs a
  exact hQ (h p q hG)

end SixBirdsQGGR.Substrate.SiblingCensus

namespace SixBirdsQGGR.Substrate.SiblingCensus
open InputFamily

/-- Singleton masses in the actual Borel probability measure retain the split
under every finite relabeling, including every metric isometry. -/
theorem actual_borel_split_survives_relabeling (a : Fin 2122) (e : Fin 4 ≃ Fin 4) :
    ¬ ∀ x,macroMeasure (perturbedPreparation (retainedAnchors a)) {x} =
      macroMeasure uniformPreparation {e x} := by
  intro h
  apply amplitude_pair_survives_relabeling (retainedAnchors a) e
  intro x
  have hx := h x
  rw [macro_measure_singleton,macro_measure_singleton] at hx
  exact (ENNReal.ofReal_eq_ofReal_iff
    ((measure_distribution (perturbedPreparation (retainedAnchors a))).1 x)
    ((measure_distribution uniformPreparation).1 (e x))).mp hx

end SixBirdsQGGR.Substrate.SiblingCensus
