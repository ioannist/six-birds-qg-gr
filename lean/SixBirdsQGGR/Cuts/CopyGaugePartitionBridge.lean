import SixBirdsQGGR.Cuts.CopyGaugeControl
import SixBirdsQGGR.Cuts.NormalizedRatio

/-! P375 SOURCE ONLY. The SAME fixed C2_L1 path capacity LABELS (1,4)/(2,2)
have the accepted native gauge/normalized-vector equality, but different raw
and normalized formal cut partitions. The label-to-cut map is declared below.
No entropy-calibrated physical-capacity, shared-leading, move or orbit claim. -/
noncomputable section
open scoped BigOperators

namespace SixBirdsQGGR.CutPartition.CopyGaugePartitionBridge

/-- Exactly the accepted copy-path edge endpoints, retaining both occurrences. -/
def graph : CutGraph.Graph (Fin 3) (Fin 2) where
  source := CopyGaugeControl.edgeSource
  target := CopyGaugeControl.edgeTarget

/-- Exactly the two accepted physical boundary vertices, in their source order. -/
def terminals : Finset (Fin 3) :=
  {CopyGaugeControl.boundaryVertex 0, CopyGaugeControl.boundaryVertex 1}

def weights14 : Fin 2 → ℕ := ![1, 4]
def weights22 : Fin 2 → ℕ := ![2, 2]

/-- Direct capacity-LABEL dictionary used by the owning C2_L1 convention.
The same c is used in c/(1+c) and as formal cut weight; no logarithm or
von Neumann/Renyi entropy calibration is silently inserted. -/
def labels (n : Fin 2 → ℕ) : Fin 2 → ℝ := fun e => (n e : ℝ)

theorem label_scaling (n : Fin 2 → ℕ) (e : Fin 2) :
    labels n e = (n e : ℝ) / (1 : ℝ) := by simp [labels]

theorem endpoint_dictionary :
    graph.source = CopyGaugeControl.edgeSource ∧
    graph.target = CopyGaugeControl.edgeTarget ∧
    CopyGaugeControl.boundaryVertex 0 = 0 ∧ CopyGaugeControl.boundaryVertex 1 = 2 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem terminals_eq : terminals = ({0, 2} : Finset (Fin 3)) := rfl

theorem proper_region :
    ({0} : Finset (Fin 3)) ⊆ terminals ∧ ({0} : Finset (Fin 3)) ≠ ∅ ∧
      ({0} : Finset (Fin 3)) ≠ terminals := by
  refine ⟨?_, by simp, ?_⟩
  · intro v hv
    have hv' : v = 0 := Finset.mem_singleton.mp hv
    subst v
    simp [terminals_eq]
  · intro h
    have hm : (2 : Fin 3) ∈ terminals := by simp [terminals_eq]
    rw [← h] at hm
    exact (by decide : (2 : Fin 3) ≠ 0) (Finset.mem_singleton.mp hm)

theorem source_parameters14 : labels weights14 0 = 1 ∧ labels weights14 1 = 4 := by
  norm_num [labels, weights14]

theorem source_parameters22 : labels weights22 0 = 2 ∧ labels weights22 1 = 2 := by
  norm_num [labels, weights22]

theorem labels_positive : (∀ e, 0 < labels weights14 e) ∧ (∀ e, 0 < labels weights22 e) := by
  constructor <;> intro e <;> fin_cases e <;> norm_num [labels, weights14, weights22]

/-- The only free old vertex is1; its two choices are both retained. -/
def assign (A : Finset (Fin 3)) (center : Bool) : CutGraph.Cut terminals A :=
  ⟨![decide ((0 : Fin 3) ∈ A), center, decide ((2 : Fin 3) ∈ A)], by
    intro v hv
    have hv' : v = 0 ∨ v = 2 := by
      simpa only [terminals_eq, Finset.mem_insert, Finset.mem_singleton] using hv
    rcases hv' with rfl | rfl <;> rfl⟩

def assignmentEquiv (A : Finset (Fin 3)) : Bool ≃ CutGraph.Cut terminals A where
  toFun := assign A
  invFun s := s.val 1
  left_inv _ := rfl
  right_inv s := by
    apply Subtype.ext
    funext i
    fin_cases i
    · simpa [assign] using (s.property 0 (by simp [terminals_eq])).symm
    · rfl
    · simpa [assign, Matrix.cons_val_two] using (s.property 2 (by simp [terminals_eq])).symm

theorem exponent_assign (A : Finset (Fin 3)) (n : Fin 2 → ℕ) (center : Bool) :
    exponent graph terminals A n (assign A center) =
      (if decide ((0 : Fin 3) ∈ A) = center then 0 else n 0) +
      (if center = decide ((2 : Fin 3) ∈ A) then 0 else n 1) := by
  simp [exponent, graph, CopyGaugeControl.edgeSource, CopyGaugeControl.edgeTarget,
    assign, Fin.sum_univ_two, Matrix.cons_val_two]

/-- The same direct label dictionary returns the formal exponent to the
actual real graph cut cost with common denominator1. -/
theorem real_label_cut_cost (A : Finset (Fin 3)) (n : Fin 2 → ℕ)
    (s : CutGraph.Cut terminals A) :
    Replica.GraphSoftMin.cost graph terminals A (labels n) s =
      (exponent graph terminals A n s : ℝ) := by
  have h := cost_scaled graph terminals A (labels n) 1 n
    (by intro e; simpa only [Nat.cast_one] using label_scaling n e) s
  simpa using h

/-- Actual CutPartition sum over the full assignment bijection; no polynomial
is stipulated from desired coefficients. -/
theorem polynomial_sum (A : Finset (Fin 3)) (n : Fin 2 → ℕ) :
    polynomial graph terminals A n = ∑ center : Bool,
      Polynomial.monomial (exponent graph terminals A n (assign A center)) 1 := by
  classical
  exact ((assignmentEquiv A).sum_comp
    (fun s : CutGraph.Cut terminals A => Polynomial.monomial (exponent graph terminals A n s) 1)).symm

theorem empty_polynomial (n : Fin 2 → ℕ) :
    polynomial graph terminals ∅ n = 1 + Polynomial.monomial (n 0 + n 1) (1 : ℕ) := by
  rw [polynomial_sum, Fintype.sum_bool]
  simp [exponent_assign, add_comm]

theorem zero_polynomial (n : Fin 2 → ℕ) :
    polynomial graph terminals ({0} : Finset (Fin 3)) n =
      Polynomial.monomial (n 0) (1 : ℕ) + Polynomial.monomial (n 1) 1 := by
  rw [polynomial_sum, Fintype.sum_bool]
  simp [exponent_assign, add_comm]

theorem empty14 :
    polynomial graph terminals ∅ weights14 = 1 + Polynomial.monomial 5 (1 : ℕ) := by
  simpa [weights14] using empty_polynomial weights14

theorem empty22 :
    polynomial graph terminals ∅ weights22 = 1 + Polynomial.monomial 4 (1 : ℕ) := by
  simpa [weights22] using empty_polynomial weights22

theorem zero14 :
    polynomial graph terminals ({0} : Finset (Fin 3)) weights14 =
      Polynomial.monomial 1 (1 : ℕ) + Polynomial.monomial 4 1 := by
  simpa [weights14] using zero_polynomial weights14

/-- The coefficient2 records TWO assignments at the same exponent, not one. -/
theorem zero22 :
    polynomial graph terminals ({0} : Finset (Fin 3)) weights22 =
      Polynomial.monomial 2 (2 : ℕ) := by
  rw [zero_polynomial]
  change Polynomial.monomial 2 (1 : ℕ) + Polynomial.monomial 2 1 =
    Polynomial.monomial 2 (2 : ℕ)
  exact (map_add (Polynomial.monomial 2) (1 : ℕ) 1).symm

theorem raw_split :
    polynomial graph terminals ({0} : Finset (Fin 3)) weights14 ≠
      polynomial graph terminals ({0} : Finset (Fin 3)) weights22 := by
  intro h
  have hc := congrArg (fun P : Polynomial ℕ => P.coeff 1) h
  rw [zero14, zero22] at hc
  norm_num [Polynomial.coeff_monomial] at hc

theorem normalized_split :
    Ratio.normalized graph terminals ({0} : Finset (Fin 3)) weights14 ≠
      Ratio.normalized graph terminals ({0} : Finset (Fin 3)) weights22 := by
  apply Ratio.normalized_ne_of_cross_coefficient graph terminals {0} weights14 weights22 1
  rw [zero14, zero22, empty14, empty22]
  norm_num [mul_add, add_mul, Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial]

/-- This is the actual accepted four-coordinate complex vector theorem,
using EXACTLY the two label inputs represented by the formal cut weights. -/
theorem native_state_equal :
    CopyGaugeControl.state (labels weights14 0) (labels weights14 1) =
      CopyGaugeControl.state (labels weights22 0) (labels weights22 1) := by
  simpa [labels, weights14, weights22] using CopyGaugeControl.fixture_state_equal

theorem native_states_unit :
    ‖CopyGaugeControl.state (labels weights14 0) (labels weights14 1)‖ = 1 ∧
      ‖CopyGaugeControl.state (labels weights22 0) (labels weights22 1)‖ = 1 := by
  constructor
  · apply CopyGaugeControl.state_unit_norm <;> norm_num [labels, weights14]
  · apply CopyGaugeControl.state_unit_norm <;> norm_num [labels, weights22]

/-- Joint fixed-presentation control. The gauge and inverse, positive vertex
rescalings, local tensor insertions and native normalized-state equality are
reused from the ACTUAL accepted source; neither equality is a record premise. -/
theorem actual_gauge_partition_control :
    CopyGaugeControl.gauge0 1 2 * CopyGaugeControl.gauge0Inv 1 2 = 1 ∧
    CopyGaugeControl.gauge0Inv 1 2 * CopyGaugeControl.gauge0 1 2 = 1 ∧
    (0 < CopyGaugeControl.vertexScale 1 2 ∧ 0 < CopyGaugeControl.vertexScale 4 2) ∧
    (∀ x z, CopyGaugeControl.tensor0 2 x z = (CopyGaugeControl.vertexScale 1 2 : ℂ) *
      CopyGaugeControl.sourceAction (CopyGaugeControl.gauge0 1 2) (CopyGaugeControl.tensor0 1) x z) ∧
    (∀ x y, CopyGaugeControl.tensor1 2 x y = (CopyGaugeControl.vertexScale 4 2 : ℂ) *
      CopyGaugeControl.rightAction CopyGaugeControl.gauge1
        (CopyGaugeControl.leftAction (CopyGaugeControl.gauge0Inv 1 2) (CopyGaugeControl.tensor1 4)) x y) ∧
    (∀ y z, CopyGaugeControl.tensor2 y z =
      CopyGaugeControl.leftAction CopyGaugeControl.gauge1 CopyGaugeControl.tensor2 y z) ∧
    CopyGaugeControl.state 2 2 = CopyGaugeControl.state 1 4 ∧
    (‖CopyGaugeControl.state 1 4‖ = 1 ∧ ‖CopyGaugeControl.state 2 2‖ = 1) ∧
    polynomial graph terminals ({0} : Finset (Fin 3)) weights14 ≠
      polynomial graph terminals ({0} : Finset (Fin 3)) weights22 ∧
    Ratio.normalized graph terminals ({0} : Finset (Fin 3)) weights14 ≠
      Ratio.normalized graph terminals ({0} : Finset (Fin 3)) weights22 := by
  obtain ⟨hr, hl, hs, h0, h1, h2, hv, hn0, hn1⟩ := CopyGaugeControl.fixture_gauge_and_state
  exact ⟨hr, hl, hs, h0, h1, h2, hv, ⟨hn0, hn1⟩, raw_split, normalized_split⟩

theorem equal_native_state_does_not_force_formal_ratio :
    ¬ (CopyGaugeControl.state 1 4 = CopyGaugeControl.state 2 2 →
      Ratio.normalized graph terminals ({0} : Finset (Fin 3)) weights14 =
        Ratio.normalized graph terminals ({0} : Finset (Fin 3)) weights22) := by
  intro h
  exact normalized_split (h CopyGaugeControl.fixture_state_equal)

/-- Formal nonidentity is not inequality at every numerical evaluation:
both complete numerators and denominators agree at X=1. -/
theorem evaluation_one_coincides :
    (polynomial graph terminals ({0} : Finset (Fin 3)) weights14).eval 1 =
      (polynomial graph terminals ({0} : Finset (Fin 3)) weights22).eval 1 ∧
    (polynomial graph terminals ∅ weights14).eval 1 =
      (polynomial graph terminals ∅ weights22).eval 1 := by
  rw [zero14, zero22, empty14, empty22]
  norm_num [Polynomial.eval_monomial]

end SixBirdsQGGR.CutPartition.CopyGaugePartitionBridge
