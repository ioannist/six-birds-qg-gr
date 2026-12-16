import SixBirdsQGGR.Certificates.Q5GapData

/-! Quantitative original Q5 gap table. Competitors are every one of the 32
assignments with a different grouped cost from the chosen actual minimizer.
Equal grouped costs retain all their original assignments. -/
noncomputable section
open scoped BigOperators
open SixBirdsQGGR.Certificates SixBirdsQGGR.LogCertificate
namespace SixBirdsQGGR.Q5.Gap

def competitors (m : Fin 256) : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun b => difference (serialMask m) b≠0)

theorem witness_mem_competitors (m : Fin 256) : q5GapWitness m∈competitors m := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(q5GapAttainer_all m).1⟩

theorem competitors_nonempty (m : Fin 256) : (competitors m).Nonempty :=
  ⟨q5GapWitness m,witness_mem_competitors m⟩

def lowerMinimum (m : Fin 256) : ℚ := (competitors m).inf' (competitors_nonempty m)
  (fun b => evaluate (lowerCoefficients (difference (serialMask m) b)))
def upperMinimum (m : Fin 256) : ℚ := (competitors m).inf' (competitors_nonempty m)
  (fun b => evaluate (upperCoefficients (difference (serialMask m) b)))

def nearestGap (m : Fin 256) (t : ℝ) : ℝ :=
  (competitors m).inf' (competitors_nonempty m) (fun b => originalGap (serialMask m) b t)

theorem class_lower_le (m : Fin 256) (b : Fin 5 → Bool)
    (hb : difference (serialMask m) b≠0) :
    classLower (q5GapClass m) ≤ evaluate (lowerCoefficients (difference (serialMask m) b)) := by
  exact evaluate_le_of_coarse _ _ ((q5GapComparison_all m) b hb).1

theorem class_upper_le (m : Fin 256) (b : Fin 5 → Bool)
    (hb : difference (serialMask m) b≠0) :
    classUpper (q5GapClass m) ≤ evaluate (upperCoefficients (difference (serialMask m) b)) := by
  exact evaluate_le_of_coarse _ _ ((q5GapComparison_all m) b hb).2

theorem lowerMinimum_return (m : Fin 256) : lowerMinimum m=classLower (q5GapClass m) := by
  apply le_antisymm
  · have hh := Finset.inf'_le
      (fun b => evaluate (lowerCoefficients (difference (serialMask m) b))) (witness_mem_competitors m)
    simpa [lowerMinimum,(q5GapAttainer_all m).2.1] using hh
  · exact Finset.le_inf' (competitors_nonempty m) _
      (fun b hb => class_lower_le m b (Finset.mem_filter.mp hb).2)

theorem upperMinimum_return (m : Fin 256) : upperMinimum m=classUpper (q5GapClass m) := by
  apply le_antisymm
  · have hh := Finset.inf'_le
      (fun b => evaluate (upperCoefficients (difference (serialMask m) b))) (witness_mem_competitors m)
    simpa [upperMinimum,(q5GapAttainer_all m).2.2] using hh
  · exact Finset.le_inf' (competitors_nonempty m) _
      (fun b hb => class_upper_le m b (Finset.mem_filter.mp hb).2)

theorem original_nearest_gap_box (m : Fin 256) (t : ℝ)
    (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) :
    (lowerMinimum m : ℝ) ≤ nearestGap m t ∧ nearestGap m t ≤ (upperMinimum m : ℝ) := by
  rw [lowerMinimum_return,upperMinimum_return]
  constructor
  · apply Finset.le_inf' (competitors_nonempty m) _
    intro b hb
    have hh : (classLower (q5GapClass m) : ℝ) ≤
        (evaluate (lowerCoefficients (difference (serialMask m) b)) : ℝ) := by
      exact_mod_cast class_lower_le m b (Finset.mem_filter.mp hb).2
    exact hh.trans (original_gap_box _ b t ht).1
  · have hh := Finset.inf'_le (fun b => originalGap (serialMask m) b t) (witness_mem_competitors m)
    have hu := (original_gap_box (serialMask m) (q5GapWitness m) t ht).2
    rw [(q5GapAttainer_all m).2.2] at hu
    exact hh.trans hu

theorem serialized_gap_rounding (m : Fin 256) :
    outwardLower (lowerMinimum m) (10^12)=q5GapLowerData m ∧
      outwardUpper (upperMinimum m) (10^12)=q5GapUpperData m := by
  rw [lowerMinimum_return,upperMinimum_return,(class_decimal_return _).1,(class_decimal_return _).2]
  exact ⟨(q5GapData_class_return m).1.symm,(q5GapData_class_return m).2.symm⟩

theorem original_serialized_gap_box (m : Fin 256) (t : ℝ)
    (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) :
    (q5GapLowerData m : ℝ) ≤ nearestGap m t ∧ nearestGap m t ≤ (q5GapUpperData m : ℝ) := by
  have hh := outward_bounds _ _ _ (original_nearest_gap_box m t ht) (10^12) (by norm_num)
  rwa [(serialized_gap_rounding m).1,(serialized_gap_rounding m).2] at hh

theorem original_all_254_gap_fields (i : Fin 254) (t : ℝ)
    (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) :
    (q5GapLowerData (properMaskNumber i) : ℝ) ≤ nearestGap (properMaskNumber i) t ∧
      nearestGap (properMaskNumber i) t ≤ (q5GapUpperData (properMaskNumber i) : ℝ) :=
  original_serialized_gap_box (properMaskNumber i) t ht

theorem serialized_gap_lower_positive (m : Fin 256) : 0 < q5GapLowerData m := by
  rw [(q5GapData_class_return m).1]
  exact class_decimal_positive _

theorem original_all_different_cost_gaps (m : Fin 256) (b : Fin 5 → Bool)
    (hb : difference (serialMask m) b≠0) (t : ℝ)
    (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) :
    (q5GapLowerData m : ℝ) ≤ originalGap (serialMask m) b t := by
  have hb' : b∈competitors m := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
  exact (original_serialized_gap_box m t ht).1.trans
    (Finset.inf'_le (fun c => originalGap (serialMask m) c t) hb')

theorem original_different_cost_strict (m : Fin 256) (b : Fin 5 → Bool)
    (hb : difference (serialMask m) b≠0) (t : ℝ)
    (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) : 0 < originalGap (serialMask m) b t := by
  have hp : (0 : ℝ) < q5GapLowerData m := by exact_mod_cast serialized_gap_lower_positive m
  exact hp.trans_le (original_all_different_cost_gaps m b hb t ht)

theorem same_grouped_cost_gap_zero (S : Finset (Fin 8)) (b : Fin 5 → Bool)
    (hb : difference S b=0) (t : ℝ) : originalGap S b t=0 := by
  rw [originalGap_coordinates,hb]
  simp

theorem originalGap_minCut_return (m : Fin 256) (b : Fin 5 → Bool) (t : ℝ)
    (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) :
    originalGap (serialMask m) b t=
      Graph.actualCost (serialMask m) b (fun e => vonNeumannEntropy (Curve.state t e).matrix) (Real.log 3)-
        CutGraph.minCut Graph.graph Graph.terminals (Graph.region (serialMask m)) (quantumCapacity t) := by
  unfold originalGap
  rw [table_cut_actual_minimizes _ t
    (experiment_interval_mem_unit t (by simpa only [Set.mem_Icc,neg_div] using ht))]

theorem original_minimizing_iff_grouped (m : Fin 256) (b : Fin 5 → Bool) (t : ℝ)
    (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) :
    Graph.actualCost (serialMask m) b (fun e => vonNeumannEntropy (Curve.state t e).matrix) (Real.log 3)=
      CutGraph.minCut Graph.graph Graph.terminals (Graph.region (serialMask m)) (quantumCapacity t) ↔
        difference (serialMask m) b=0 := by
  rw [← table_cut_actual_minimizes _ t
    (experiment_interval_mem_unit t (by simpa only [Set.mem_Icc,neg_div] using ht))]
  constructor
  · intro he
    by_contra hd
    have hp := original_different_cost_strict m b hd t ht
    have hz : originalGap (serialMask m) b t=0 := by unfold originalGap; rw [he,sub_self]
    linarith
  · intro hd
    exact sub_eq_zero.mp (same_grouped_cost_gap_zero (serialMask m) b hd t)

end SixBirdsQGGR.Q5.Gap
