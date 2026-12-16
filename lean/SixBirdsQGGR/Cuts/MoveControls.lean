import SixBirdsQGGR.Cuts.DanglingControl
import SixBirdsQGGR.Moves.GraphCounterexamples

/-! P300 SOURCE ONLY. One ACTUAL series-move countercontrol: the path with
capacities1,2 and the single edge with capacity1 preserve the complete real
min-cut fingerprint but have different normalized formal partition ratios.
All source Cut carriers are retained. No all-q or full-orbit claim. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.CutPartition.MoveControls
open SixBirdsQGGR.Moves.Counterexamples

def pathWeights : Fin 2 → ℕ := ![1, 2]
def edgeWeights : Fin 1 → ℕ := ![1]
def boundaryWord : Fin 2 → Bool := ![true, false]

/-- The natural polynomial weights are the SAME primitive rational capacities. -/
theorem path_weights_rational (e : Fin 2) : (pathWeights e : ℚ) = pathCapacity e := by
  fin_cases e <;> norm_num [pathWeights, pathCapacity]

theorem edge_weights_rational (e : Fin 1) : (edgeWeights e : ℚ) = edgeCapacity e := by
  fin_cases e <;> norm_num [edgeWeights, edgeCapacity]

/-- Both graphs use the common denominator L=1, with faithful REAL scaling. -/
theorem path_weights_real (e : Fin 2) :
    realCapacity pathCapacity e = (pathWeights e : ℝ) / (1 : ℝ) := by
  fin_cases e <;> norm_num [realCapacity, pathCapacity, pathWeights]

theorem edge_weights_real (e : Fin 1) :
    realCapacity edgeCapacity e = (edgeWeights e : ℝ) / (1 : ℝ) := by
  fin_cases e <;> norm_num [realCapacity, edgeCapacity, edgeWeights]

theorem path_region_zero : pathRegion boundaryWord = ({0} : Finset (Fin 3)) := by
  ext v
  fin_cases v <;> norm_num [pathRegion, pathBoundary, boundaryWord,
    Matrix.cons_val_two, Matrix.cons_val_three]

theorem edge_region_zero : edgeRegion boundaryWord = ({0} : Finset (Fin 2)) := by
  ext v
  fin_cases v <;> norm_num [edgeRegion, boundaryWord, Matrix.cons_val_two]

/-- The dangling-control bijection is a bijection of the SAME full path Cut
carrier: both boundary sets are definitionally {0,1}. No free state is dropped. -/
theorem path_polynomial_sum (A : Finset (Fin 3)) :
    polynomial pathGraph pathBoundary A pathWeights =
      ∑ leaf : Bool, Polynomial.monomial
        (exponent pathGraph pathBoundary A pathWeights (DanglingControl.assign A leaf)) 1 := by
  classical
  exact ((DanglingControl.leafEquiv A).sum_comp
    (fun s : CutGraph.Cut pathBoundary A =>
      Polynomial.monomial (exponent pathGraph pathBoundary A pathWeights s) 1)).symm

theorem path_empty_false_exponent :
    exponent pathGraph pathBoundary ∅ pathWeights (DanglingControl.assign ∅ false) = 0 := by
  norm_num [exponent, pathGraph, pathWeights, DanglingControl.assign,
    Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three]

theorem path_empty_true_exponent :
    exponent pathGraph pathBoundary ∅ pathWeights (DanglingControl.assign ∅ true) = 3 := by
  norm_num [exponent, pathGraph, pathWeights, DanglingControl.assign,
    Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three]

theorem path_zero_false_exponent :
    exponent pathGraph pathBoundary ({0} : Finset (Fin 3)) pathWeights
      (DanglingControl.assign {0} false) = 1 := by
  norm_num [exponent, pathGraph, pathWeights, DanglingControl.assign,
    Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three]

theorem path_zero_true_exponent :
    exponent pathGraph pathBoundary ({0} : Finset (Fin 3)) pathWeights
      (DanglingControl.assign {0} true) = 2 := by
  norm_num [exponent, pathGraph, pathWeights, DanglingControl.assign,
    Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three]

/-- The full empty-region path polynomial is 1+X^3. -/
theorem path_empty_polynomial :
    polynomial pathGraph pathBoundary ∅ pathWeights =
      1 + Polynomial.monomial 3 (1 : ℕ) := by
  rw [path_polynomial_sum, Fintype.sum_bool,
    path_empty_true_exponent, path_empty_false_exponent]
  simp [add_comm]

/-- Both center choices contribute: the path region{0} polynomial is X+X^2. -/
theorem path_zero_polynomial :
    polynomial pathGraph pathBoundary ({0} : Finset (Fin 3)) pathWeights =
      Polynomial.monomial 1 (1 : ℕ) + Polynomial.monomial 2 1 := by
  rw [path_polynomial_sum, Fintype.sum_bool,
    path_zero_true_exponent, path_zero_false_exponent]
  exact add_comm _ _

/-- The full all-terminal edge carrier has its unique compatible cut, as
proved for the actual T7 edge graph. This is not a chosen-assignment sum. -/
theorem edge_polynomial_single (b : Fin 2 → Bool) :
    polynomial edgeGraph Finset.univ (edgeRegion b) edgeWeights =
      Polynomial.monomial
        (exponent edgeGraph Finset.univ (edgeRegion b) edgeWeights (edgeCut b)) 1 := by
  classical
  unfold polynomial
  apply Finset.sum_eq_single (edgeCut b)
  · intro s _ hne
    exact (hne (edge_cut_unique b s)).elim
  · simp

/-- The full empty-region edge polynomial is1. -/
theorem edge_empty_polynomial :
    polynomial edgeGraph Finset.univ ∅ edgeWeights = (1 : Polynomial ℕ) := by
  have hregion : edgeRegion (fun _ : Fin 2 => false) = ∅ := by
    ext v
    simp [edgeRegion]
  rw [← hregion, edge_polynomial_single]
  norm_num [exponent, edgeGraph, edgeWeights, edgeCut, Fin.sum_univ_succ]

/-- The edge region{0} polynomial is X. -/
theorem edge_zero_polynomial :
    polynomial edgeGraph Finset.univ ({0} : Finset (Fin 2)) edgeWeights =
      Polynomial.monomial 1 (1 : ℕ) := by
  rw [← edge_region_zero, edge_polynomial_single]
  norm_num [exponent, edgeGraph, edgeWeights, edgeCut, boundaryWord,
    Fin.sum_univ_succ, Matrix.cons_val_two]

theorem path_normalized_value :
    Ratio.normalized pathGraph pathBoundary ({0} : Finset (Fin 3)) pathWeights =
      Ratio.embedding (Polynomial.monomial 1 1 + Polynomial.monomial 2 1) /
        Ratio.embedding (1 + Polynomial.monomial 3 1) := by
  unfold Ratio.normalized
  rw [path_zero_polynomial, path_empty_polynomial]

theorem edge_normalized_value :
    Ratio.normalized edgeGraph Finset.univ ({0} : Finset (Fin 2)) edgeWeights =
      Ratio.embedding (Polynomial.monomial 1 1) := by
  unfold Ratio.normalized
  rw [edge_zero_polynomial, edge_empty_polynomial, map_one Ratio.embedding, div_one]

/-- A raw separation too, independently witnessed by coefficient2. -/
theorem series_raw_split :
    polynomial pathGraph pathBoundary ({0} : Finset (Fin 3)) pathWeights ≠
      polynomial edgeGraph Finset.univ ({0} : Finset (Fin 2)) edgeWeights := by
  intro h
  rw [path_zero_polynomial, edge_zero_polynomial] at h
  have hc := congrArg (fun P : Polynomial ℕ => P.coeff 2) h
  norm_num [Polynomial.coeff_monomial] at hc

/-- The two different graph carriers share the ACTUAL formal CutField.
Nonzero denominators are derived generically from the inhabited full sums.
Faithful embedding reduces equality to cross products; coefficient2 is1vs0. -/
theorem series_normalized_split :
    Ratio.normalized pathGraph pathBoundary ({0} : Finset (Fin 3)) pathWeights ≠
      Ratio.normalized edgeGraph Finset.univ ({0} : Finset (Fin 2)) edgeWeights := by
  intro h
  have hp := Ratio.empty_denominator_ne_zero pathGraph pathBoundary pathWeights
  have he := Ratio.empty_denominator_ne_zero edgeGraph Finset.univ edgeWeights
  unfold Ratio.normalized at h
  have hcross :
      Ratio.embedding
        (polynomial pathGraph pathBoundary ({0} : Finset (Fin 3)) pathWeights *
          polynomial edgeGraph Finset.univ ∅ edgeWeights) =
      Ratio.embedding
        (polynomial edgeGraph Finset.univ ({0} : Finset (Fin 2)) edgeWeights *
          polynomial pathGraph pathBoundary ∅ pathWeights) := by
    simpa only [map_mul] using (div_eq_div_iff hp he).mp h
  have hnat := Ratio.embedding_injective hcross
  rw [path_zero_polynomial, edge_empty_polynomial,
    edge_zero_polynomial, path_empty_polynomial] at hnat
  have hc := congrArg (fun P : Polynomial ℕ => P.coeff 2) hnat
  norm_num [mul_add, Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial] at hc

/-- The precise accepted T7 topology/capacity relation, with removed vertex2
nonterminal and unchanged terminal order0,1, holds for these SAME endpoints. -/
theorem actual_series_move :
    SeriesMoveAtTwo pathGraph edgeGraph pathCapacity edgeCapacity :=
  SixBirdsQGGR.Moves.Counterexamples.series_move

theorem actual_series_endpoint : SeriesEndpoint pathCapacity edgeCapacity :=
  SixBirdsQGGR.Moves.Counterexamples.series_endpoint

/-- Every Boolean terminal word is preserved, including empty and full regions. -/
theorem actual_complete_fingerprint (b : Fin 2 → Bool) :
    CutGraph.minCut pathGraph pathBoundary (pathRegion b) (realCapacity pathCapacity) =
      CutGraph.minCut edgeGraph Finset.univ (edgeRegion b) (realCapacity edgeCapacity) :=
  SixBirdsQGGR.Moves.Counterexamples.series_complete_fingerprint b

theorem actual_path_strict (b : Fin 2 → Bool) (s : CutGraph.Cut pathBoundary (pathRegion b))
    (hne : s ≠ pathCut b) :
    cutCost pathGraph pathCapacity (pathCut b) < cutCost pathGraph pathCapacity s :=
  SixBirdsQGGR.Moves.Counterexamples.path_strict b s hne

theorem actual_edge_unique (b : Fin 2 → Bool) (s : CutGraph.Cut Finset.univ (edgeRegion b)) :
    s = edgeCut b :=
  SixBirdsQGGR.Moves.Counterexamples.edge_cut_unique b s

/-- The concrete one-step move, complete real fingerprint and strict/unique
full carriers coexist with a different normalized formal partition ratio. -/
theorem actual_series_control :
    SeriesMoveAtTwo pathGraph edgeGraph pathCapacity edgeCapacity ∧
    (∀ b : Fin 2 → Bool,
      CutGraph.minCut pathGraph pathBoundary (pathRegion b) (realCapacity pathCapacity) =
        CutGraph.minCut edgeGraph Finset.univ (edgeRegion b) (realCapacity edgeCapacity)) ∧
    (∀ (b : Fin 2 → Bool) (s : CutGraph.Cut pathBoundary (pathRegion b)),
      s ≠ pathCut b →
        cutCost pathGraph pathCapacity (pathCut b) < cutCost pathGraph pathCapacity s) ∧
    (∀ (b : Fin 2 → Bool) (s : CutGraph.Cut Finset.univ (edgeRegion b)), s = edgeCut b) ∧
    Ratio.normalized pathGraph pathBoundary ({0} : Finset (Fin 3)) pathWeights ≠
      Ratio.normalized edgeGraph Finset.univ ({0} : Finset (Fin 2)) edgeWeights := by
  exact ⟨actual_series_move, actual_complete_fingerprint,
    actual_path_strict, actual_edge_unique, series_normalized_split⟩

/-- A normalized T8 split cannot certify absence of THIS one-step T7 move. -/
theorem normalized_split_does_not_exclude_series :
    ¬ (Ratio.normalized pathGraph pathBoundary ({0} : Finset (Fin 3)) pathWeights ≠
        Ratio.normalized edgeGraph Finset.univ ({0} : Finset (Fin 2)) edgeWeights →
      ¬ SeriesMoveAtTwo pathGraph edgeGraph pathCapacity edgeCapacity) := by
  intro h
  exact h series_normalized_split actual_series_move

/-- Complementary false-target control: raw split does not imply normalized
split, using the already checked dangling factor cancellation, for EVERY A. -/
theorem dangling_raw_split_normalized_equal (A : Finset (Fin 3)) :
    polynomial DanglingControl.graph DanglingControl.terminals A (DanglingControl.weights 2) ≠
      polynomial DanglingControl.graph DanglingControl.terminals A (DanglingControl.weights 3) ∧
    Ratio.normalized DanglingControl.graph DanglingControl.terminals A (DanglingControl.weights 2) =
      Ratio.normalized DanglingControl.graph DanglingControl.terminals A (DanglingControl.weights 3) :=
  ⟨DanglingControl.raw_two_three_split A, DanglingControl.normalized_two_three_coincide A⟩

theorem raw_split_does_not_imply_normalized_split (A : Finset (Fin 3)) :
    ¬ (polynomial DanglingControl.graph DanglingControl.terminals A (DanglingControl.weights 2) ≠
        polynomial DanglingControl.graph DanglingControl.terminals A (DanglingControl.weights 3) →
      Ratio.normalized DanglingControl.graph DanglingControl.terminals A (DanglingControl.weights 2) ≠
        Ratio.normalized DanglingControl.graph DanglingControl.terminals A (DanglingControl.weights 3)) := by
  intro h
  exact h (DanglingControl.raw_two_three_split A) (DanglingControl.normalized_two_three_coincide A)

end SixBirdsQGGR.CutPartition.MoveControls
