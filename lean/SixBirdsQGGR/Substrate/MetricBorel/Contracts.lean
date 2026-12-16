import SixBirdsQGGR.Substrate.MetricBorel.Controls

/-! Exact exported-type checks and failed-mechanism guards. -/
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped ENNReal BigOperators
open SixBirdsQGGR.Substrate
open MetricBorel InputFamily InputCode

example (k : Fin 1304) : Certificate (exponent k) (allCode k) := all_certificates k
example (c : Fin 2122) (x y : Fin 4) (h : x≠y) : symmetrized retainedK c x y≤1/2 := actual_half_bound c x y h
example (c : Fin 2122) (x : Fin 4) (h : x≠1) : 0<symmetrized retainedK c 1 x := actual_positive_star c x h
example (c : Fin 2122) {x y : Fin 4} (p : GeoSBT.Protocol (Fin 4) x y) (h : x≠y) :
    ENNReal.ofReal (Real.log 2)≤p.cost (edgeCost retainedK c) := actual_protocol_gap c p h
example (c : Fin 2122) (x y : Fin 4) : distance retainedK c x y=0 ↔ x=y := actual_distance_zero_iff c x y
example (c : Fin 2122) (x y : Fin 4) : distance retainedK c x y≠⊤ := actual_distance_finite c x y
example (c : Fin 2122) (x y : Fin 4) :
    @edist (Fin 4) (actualMetric c).toEDist x y=distance retainedK c x y := actual_metric_distance c x y
example (c : Fin 2122) : letI := actualMetric c; borel (Fin 4)=⊤ := actual_borel_top c
example (c : Fin 2122) : letI := actualMetric c; BorelSpace (Fin 4) := actual_borel_space c
example (c : Fin 2122) (p : Preparation) (A : Set (Fin 4)) :
    letI := actualMetric c
    macroMeasure p A=∑ x : Fin 4,if x∈A then ENNReal.ofReal (measure p x) else 0 := actual_borel_set_mass c p A
example (c : Fin 2122) (p : Preparation) :
    letI := actualMetric c
    MeasureTheory.IsProbabilityMeasure (macroMeasure p) := (actual_metric_measure_return c p).2.1
example (c : Fin 2122) (m : ℕ) (p : Preparation) :
    (∀ j,0≤BornCalculus.normalizedKernel32 ((retainedK c)^m) p j) ∧
    (∑ j,BornCalculus.normalizedKernel32 ((retainedK c)^m) p j)=1 := original_update_unchanged c m p

example (bad : ∀ x y : Fin 2,
    GeoSBT.weightedEdist (fun (_ _ : Fin 2) => (0 : ℝ≥0∞)) x y=0 → x=y) : False := no_gap_no_separation bad
example (bad : GeoSBT.weightedEdist disconnectedCost 0 1≠⊤) : False := bad no_star_no_finiteness
example (bad : ∀ (c : Fin 2122) (x y : Fin 4),x≠y → edgeCost retainedK c x y≠⊤) : False :=
  bad 557 0 2 (by decide) absent_edge_finite_distance.1
