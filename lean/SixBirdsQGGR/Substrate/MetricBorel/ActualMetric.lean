import SixBirdsQGGR.Substrate.MetricBorel.ActualBounds
import SixBirdsQGGR.Substrate.MetricBorel.ProtocolGap
import SixBirdsQGGR.Substrate.Inputs.MeasureReadout
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Actual metric and Borel structure on the original Fin4 carrier, with
exactly the frozen P112 extended distance and probability measure. -/
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped ENNReal
namespace SixBirdsQGGR.Substrate.MetricBorel
open InputFamily InputCode

def gap : ℝ≥0∞ := ENNReal.ofReal (Real.log 2)

theorem gap_positive : 0<gap := ENNReal.ofReal_pos.mpr log_two_positive

theorem actual_edge_gap (c : Fin 2122) (x y : Fin 4) (hxy : x≠y) :
    gap≤edgeCost retainedK c x y := by
  unfold edgeCost
  rw [if_neg hxy]
  split_ifs
  · exact ENNReal.ofReal_le_ofReal (floored_cost_gap (actual_half_bound c x y hxy))
  · exact le_top

theorem actual_protocol_gap (c : Fin 2122) {x y : Fin 4}
    (p : GeoSBT.Protocol (Fin 4) x y) (hxy : x≠y) : gap≤p.cost (edgeCost retainedK c) :=
  protocol_gap _ gap (actual_edge_gap c) p hxy

theorem actual_distance_gap (c : Fin 2122) {x y : Fin 4} (hxy : x≠y) :
    gap≤distance retainedK c x y := weighted_edist_gap _ gap (actual_edge_gap c) hxy

theorem actual_distance_zero_iff (c : Fin 2122) (x y : Fin 4) :
    distance retainedK c x y=0 ↔ x=y := by
  constructor
  · exact weighted_edist_separated _ gap gap_positive (actual_edge_gap c)
  · intro h
    subst y
    exact GeoSBT.weightedEdist_self _ _

theorem actual_star_edge_finite (c : Fin 2122) (x : Fin 4) :
    edgeCost retainedK c 1 x≠⊤ := by
  by_cases hx : x=1
  · subst x
    simp [edgeCost]
  · simp only [edgeCost,if_neg (Ne.symm hx),if_pos (actual_positive_star c x hx)]
    exact ENNReal.ofReal_ne_top

theorem actual_distance_finite (c : Fin 2122) (x y : Fin 4) :
    distance retainedK c x y≠⊤ := by
  exact weighted_edist_finite_star _ 1 (fun z =>
    ⟨by rw [edge_cost_symmetric];exact actual_star_edge_finite c z,actual_star_edge_finite c z⟩) x y

def actualEMetric (c : Fin 2122) : EMetricSpace (Fin 4) :=
  { metricStructure retainedK c with
    eq_of_edist_eq_zero := fun h => (actual_distance_zero_iff c _ _).mp h }

theorem actual_emetric_distance (c : Fin 2122) (x y : Fin 4) :
    @edist (Fin 4) (actualEMetric c).toEDist x y=distance retainedK c x y := rfl

def actualMetric (c : Fin 2122) : MetricSpace (Fin 4) :=
  letI := actualEMetric c
  EMetricSpace.toMetricSpace (actual_distance_finite c)

theorem actual_metric_distance (c : Fin 2122) (x y : Fin 4) :
    @edist (Fin 4) (actualMetric c).toEDist x y=distance retainedK c x y := rfl

theorem actual_real_distance (c : Fin 2122) (x y : Fin 4) :
    @dist (Fin 4) (actualMetric c).toDist x y=(distance retainedK c x y).toReal := rfl

theorem actual_discrete_topology (c : Fin 2122) :
    letI := actualMetric c
    DiscreteTopology (Fin 4) := by
  letI := actualMetric c
  infer_instance

theorem actual_borel_top (c : Fin 2122) :
    letI := actualMetric c
    borel (Fin 4)=⊤ := by
  letI := actualMetric c
  exact borel_eq_top_of_discrete

theorem actual_borel_space (c : Fin 2122) :
    letI := actualMetric c
    BorelSpace (Fin 4) := by
  letI := actualMetric c
  infer_instance

theorem actual_borel_set_mass (c : Fin 2122) (p : Preparation) (A : Set (Fin 4)) :
    letI := actualMetric c
    macroMeasure p A=∑ x : Fin 4,if x∈A then ENNReal.ofReal (measure p x) else 0 := by
  letI := actualMetric c
  classical
  change (macroPMF p).toMeasure A=_
  rw [(macroPMF p).toMeasure_apply (MeasurableSet.of_discrete : MeasurableSet A),tsum_fintype]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x∈A <;> simp [Set.indicator,hx,macro_pmf_return]

/-- The existing P112 measure is already on precisely this metric's Borel
sigma algebra. No change of weights, normalization or carrier is made. -/
theorem actual_metric_measure_return (c : Fin 2122) (p : Preparation) :
    letI := actualMetric c
    BorelSpace (Fin 4) ∧
    MeasureTheory.IsProbabilityMeasure (macroMeasure p) ∧
    (∀ x,macroMeasure p {x}=ENNReal.ofReal ((qG retainedK c p).2 x)) ∧
    (∀ x y,edist x y=(qG retainedK c p).1 x y) := by
  letI := actualMetric c
  exact ⟨actual_borel_space c,macro_measure_probability p,
    macro_measure_singleton p,fun x y => actual_metric_distance c x y⟩

end SixBirdsQGGR.Substrate.MetricBorel
