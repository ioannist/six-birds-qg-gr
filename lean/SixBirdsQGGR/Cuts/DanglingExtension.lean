import SixBirdsQGGR.Cuts.NormalizedRatio
import Mathlib.Data.Fintype.BigOperators

/-! SOURCE ONLY. A fresh nonterminal leaf on an arbitrary finite multigraph.
The actual full cut carrier, polynomial, fraction-field ratio and real-cost
common-denominator dictionary are retained. No physical/orbit claim. -/
noncomputable section
open scoped BigOperators Classical

namespace SixBirdsQGGR.CutPartition.DanglingExtension
open SixBirdsQGGR
universe u w
variable {V : Type u} {E : Type w} [Fintype V] [DecidableEq V] [Fintype E]

/-- Every old occurrence survives; Unit supplies exactly one new occurrence. -/
def graph (G : CutGraph.Graph V E) (v : V) : CutGraph.Graph (Option V) (E ⊕ Unit) where
  source := Sum.elim (fun e => some (G.source e)) (fun _ => some v)
  target := Sum.elim (fun e => some (G.target e)) (fun _ => none)

def weights (n : E → ℕ) (b : ℕ) : E ⊕ Unit → ℕ := Sum.elim n (fun _ => b)

def liftedSet (S : Finset V) : Finset (Option V) := S.image some

theorem old_vertex_injective : Function.Injective (some : V → Option V) := by
  intro x y h
  exact Option.some.inj h

@[simp] theorem some_mem_liftedSet (S : Finset V) (v : V) :
    some v ∈ liftedSet S ↔ v ∈ S := by simp [liftedSet]

@[simp] theorem leaf_not_terminal (T : Finset V) : none ∉ liftedSet T := by
  simp [liftedSet]

@[simp] theorem lifted_empty : liftedSet (∅ : Finset V) = ∅ := by simp [liftedSet]

theorem region_subset (T A : Finset V) (hA : A ⊆ T) : liftedSet A ⊆ liftedSet T := by
  intro x hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
  exact (some_mem_liftedSet T v).mpr (hA hv)

theorem old_endpoints (G : CutGraph.Graph V E) (v : V) (e : E) :
    (graph G v).source (Sum.inl e) = some (G.source e) ∧
      (graph G v).target (Sum.inl e) = some (G.target e) := ⟨rfl, rfl⟩

theorem new_edge_nonloop (G : CutGraph.Graph V E) (v : V) :
    (graph G v).source (Sum.inr ()) ≠ (graph G v).target (Sum.inr ()) := by
  simp [graph]

/-- The fresh vertex is incident to EXACTLY the one added edge occurrence. -/
theorem leaf_incident_iff (G : CutGraph.Graph V E) (v : V) (e : E ⊕ Unit) :
    ((graph G v).source e = none ∨ (graph G v).target e = none) ↔ e = Sum.inr () := by
  cases e with
  | inl e => simp [graph]
  | inr u => cases u; simp [graph]

def restrictCut (T A : Finset V) (t : CutGraph.Cut (liftedSet T) (liftedSet A)) :
    CutGraph.Cut T A :=
  ⟨fun x => t.val (some x), by
    intro x hx
    simpa only [some_mem_liftedSet] using
      t.property (some x) ((some_mem_liftedSet T x).mpr hx)⟩

/-- The Bool parameter is the new edge CROSSING, not the absolute leaf spin. -/
def extendCut (v : V) (T A : Finset V) (s : CutGraph.Cut T A) (bit : Bool) :
    CutGraph.Cut (liftedSet T) (liftedSet A) :=
  ⟨fun x => match x with
    | none => Bool.xor (s.val v) bit
    | some y => s.val y, by
    intro x hx
    cases x with
    | none => exact (leaf_not_terminal T hx).elim
    | some y =>
      simpa only [some_mem_liftedSet] using
        s.property y ((some_mem_liftedSet T y).mp hx)⟩

def crossingBit (v : V) (t : Option V → Bool) : Bool := Bool.xor (t (some v)) (t none)

theorem xor_cancel (x y : Bool) : Bool.xor x (Bool.xor x y) = y := by
  cases x <;> cases y <;> rfl

@[simp] theorem restrict_extend (v : V) (T A : Finset V) (s : CutGraph.Cut T A) (bit : Bool) :
    restrictCut T A (extendCut v T A s bit) = s := by
  apply Subtype.ext
  funext x
  rfl

@[simp] theorem crossing_extend (v : V) (T A : Finset V) (s : CutGraph.Cut T A) (bit : Bool) :
    crossingBit v (extendCut v T A s bit).val = bit := by
  exact xor_cancel (s.val v) bit

theorem extend_restrict (v : V) (T A : Finset V)
    (t : CutGraph.Cut (liftedSet T) (liftedSet A)) :
    extendCut v T A (restrictCut T A t) (crossingBit v t.val) = t := by
  apply Subtype.ext
  funext x
  cases x with
  | none => exact xor_cancel (t.val (some v)) (t.val none)
  | some y => rfl

/-- Actual bijection including both leaf choices for every old legal cut. -/
def cutEquiv (v : V) (T A : Finset V) :
    CutGraph.Cut (liftedSet T) (liftedSet A) ≃ CutGraph.Cut T A × Bool where
  toFun t := (restrictCut T A t, crossingBit v t.val)
  invFun p := extendCut v T A p.1 p.2
  left_inv t := extend_restrict v T A t
  right_inv p := by
    apply Prod.ext
    · exact restrict_extend v T A p.1 p.2
    · exact crossing_extend v T A p.1 p.2

theorem assignment_count_doubles (v : V) (T A : Finset V) :
    Fintype.card (CutGraph.Cut (liftedSet T) (liftedSet A)) =
      Fintype.card (CutGraph.Cut T A) * 2 := by
  simpa only [Fintype.card_prod, Fintype.card_bool] using Fintype.card_congr (cutEquiv v T A)

theorem exponent_extend (G : CutGraph.Graph V E) (v : V) (T A : Finset V)
    (n : E → ℕ) (b : ℕ) (s : CutGraph.Cut T A) (bit : Bool) :
    exponent (graph G v) (liftedSet T) (liftedSet A) (weights n b) (extendCut v T A s bit) =
      exponent G T A n s + if bit then b else 0 := by
  cases h : s.val v <;> cases bit <;>
    simp [exponent, graph, weights, extendCut, Fintype.sum_sum_type, Fintype.sum_unique, h]

/-- DERIVED from all assignments through cutEquiv, including exponent collisions. -/
theorem polynomial_factor (G : CutGraph.Graph V E) (v : V) (T A : Finset V)
    (n : E → ℕ) (b : ℕ) :
    polynomial (graph G v) (liftedSet T) (liftedSet A) (weights n b) =
      polynomial G T A n * (1 + Polynomial.monomial b 1) := by
  classical
  calc
    polynomial (graph G v) (liftedSet T) (liftedSet A) (weights n b) =
        ∑ p : CutGraph.Cut T A × Bool, Polynomial.monomial
          (exponent (graph G v) (liftedSet T) (liftedSet A) (weights n b)
            ((cutEquiv v T A).symm p)) 1 :=
      ((cutEquiv v T A).symm.sum_comp
        (fun t : CutGraph.Cut (liftedSet T) (liftedSet A) =>
          Polynomial.monomial (exponent (graph G v) (liftedSet T) (liftedSet A) (weights n b) t) 1)).symm
    _ = ∑ s : CutGraph.Cut T A, ∑ bit : Bool,
        Polynomial.monomial (exponent G T A n s + if bit then b else 0) 1 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro bit _
      change Polynomial.monomial
        (exponent (graph G v) (liftedSet T) (liftedSet A) (weights n b) (extendCut v T A s bit)) 1 = _
      rw [exponent_extend]
    _ = ∑ s : CutGraph.Cut T A,
        Polynomial.monomial (exponent G T A n s) 1 * (1 + Polynomial.monomial b 1) := by
      apply Finset.sum_congr rfl
      intro s _
      simp [Fintype.sum_bool, mul_add, Polynomial.monomial_mul_monomial, add_comm]
    _ = polynomial G T A n * (1 + Polynomial.monomial b 1) := by
      simpa only [polynomial] using
        (Finset.sum_mul Finset.univ
          (fun s : CutGraph.Cut T A => Polynomial.monomial (exponent G T A n s) (1 : ℕ))
          (1 + Polynomial.monomial b 1)).symm

theorem empty_polynomial_factor (G : CutGraph.Graph V E) (v : V) (T : Finset V)
    (n : E → ℕ) (b : ℕ) :
    polynomial (graph G v) (liftedSet T) ∅ (weights n b) =
      polynomial G T ∅ n * (1 + Polynomial.monomial b 1) := by
  simpa only [lifted_empty] using polynomial_factor G v T ∅ n b

theorem factor_ne_zero (b : ℕ) : (1 + Polynomial.monomial b 1 : Polynomial ℕ) ≠ 0 := by
  intro h
  have he := congrArg (fun p : Polynomial ℕ => p.eval 1) h
  norm_num [Polynomial.eval_monomial] at he

/-- Both actual full-cut empty denominators are proved nonzero, never assumed. -/
theorem normalized_extension (G : CutGraph.Graph V E) (v : V) (T A : Finset V)
    (n : E → ℕ) (b : ℕ) :
    Ratio.normalized (graph G v) (liftedSet T) (liftedSet A) (weights n b) =
      Ratio.normalized G T A n := by
  have hold := Ratio.empty_denominator_ne_zero G T n
  have hnew := Ratio.empty_denominator_ne_zero (graph G v) (liftedSet T) (weights n b)
  rw [empty_polynomial_factor G v T n b, map_mul] at hnew
  unfold Ratio.normalized
  rw [polynomial_factor G v T A n b, empty_polynomial_factor G v T n b, map_mul, map_mul]
  apply (div_eq_div_iff hnew hold).mpr
  ring

theorem normalized_independent_leaf_weight (G : CutGraph.Graph V E) (v : V) (T A : Finset V)
    (n : E → ℕ) (b d : ℕ) :
    Ratio.normalized (graph G v) (liftedSet T) (liftedSet A) (weights n b) =
      Ratio.normalized (graph G v) (liftedSet T) (liftedSet A) (weights n d) := by
  rw [normalized_extension, normalized_extension]

/-- At zero weight the two leaf assignments collide in exponent but BOTH count. -/
theorem zero_weight_factor (G : CutGraph.Graph V E) (v : V) (T A : Finset V) (n : E → ℕ) :
    polynomial (graph G v) (liftedSet T) (liftedSet A) (weights n 0) =
      polynomial G T A n * 2 := by
  simpa only [Polynomial.monomial_zero_one, one_add_one_eq_two] using polynomial_factor G v T A n 0

theorem positive_weights (n : E → ℕ) (b : ℕ) (hn : ∀ e, 0 < n e) (hb : 0 < b) :
    ∀ e, 0 < weights n b e := by
  intro e
  cases e with
  | inl e => exact hn e
  | inr e => exact hb

theorem legal_positive_return (G : CutGraph.Graph V E) (v : V) (T A : Finset V)
    (hA : A ⊆ T) (n : E → ℕ) (b : ℕ) (hn : ∀ e, 0 < n e) (hb : 0 < b) :
    none ∉ liftedSet T ∧ liftedSet A ⊆ liftedSet T ∧
      (∀ e, 0 < weights n b e) ∧
      polynomial (graph G v) (liftedSet T) (liftedSet A) (weights n b) =
        polynomial G T A n * (1 + Polynomial.monomial b 1) ∧
      Ratio.normalized (graph G v) (liftedSet T) (liftedSet A) (weights n b) = Ratio.normalized G T A n :=
  ⟨leaf_not_terminal T, region_subset T A hA, positive_weights n b hn hb,
    polynomial_factor G v T A n b, normalized_extension G v T A n b⟩

def realWeights (c : E → ℝ) (d : ℝ) : E ⊕ Unit → ℝ := Sum.elim c (fun _ => d)

theorem scaling_extension (c : E → ℝ) (d : ℝ) (L : ℕ) (n : E → ℕ) (b : ℕ)
    (hc : ∀ e, c e = (n e : ℝ) / L) (hd : d = (b : ℝ) / L) :
    ∀ e, realWeights c d e = (weights n b e : ℝ) / L := by
  intro e
  cases e with
  | inl e => exact hc e
  | inr e => exact hd

/-- Actual native REAL cut costs, using one exact common natural denominator. -/
theorem native_cost_return (G : CutGraph.Graph V E) (v : V) (T A : Finset V)
    (c : E → ℝ) (d : ℝ) (L : ℕ) (n : E → ℕ) (b : ℕ)
    (hc : ∀ e, c e = (n e : ℝ) / L) (hd : d = (b : ℝ) / L)
    (s : CutGraph.Cut T A) (bit : Bool) :
    Replica.GraphSoftMin.cost (graph G v) (liftedSet T) (liftedSet A) (realWeights c d)
        (extendCut v T A s bit) =
      Replica.GraphSoftMin.cost G T A c s + if bit then d else 0 := by
  rw [cost_scaled (graph G v) (liftedSet T) (liftedSet A) (realWeights c d) L
        (weights n b) (scaling_extension c d L n b hc hd),
    cost_scaled G T A c L n hc, exponent_extend]
  cases bit <;> simp [Nat.cast_add, add_div, hd]

def rationalWeights (c : E → ℚ) (d : ℚ) : E ⊕ Unit → ℚ := Sum.elim c (fun _ => d)

/-- The common denominator is CONSTRUCTED, not an assumed calibration field. -/
theorem rational_common_realization (c : E → ℚ) (d : ℚ)
    (hc : ∀ e, 0 ≤ c e) (hd : 0 ≤ d) :
    ∃ (L : ℕ) (n : E → ℕ) (b : ℕ), 0 < L ∧
      (∀ e, (c e : ℝ) = (n e : ℝ) / L) ∧ (d : ℝ) = (b : ℝ) / L := by
  have hnonneg : ∀ e, 0 ≤ rationalWeights c d e := by
    intro e
    cases e with
    | inl e => exact hc e
    | inr e => exact hd
  obtain ⟨L, N, hL, hN⟩ := Replica.Normalization.rational_common_denominator (rationalWeights c d) hnonneg
  refine ⟨L, (fun e => N (Sum.inl e)), N (Sum.inr ()), hL, ?_, ?_⟩
  · intro e
    simpa only [rationalWeights, Sum.elim_inl] using hN (Sum.inl e)
  · simpa only [rationalWeights, Sum.elim_inr] using hN (Sum.inr ())

theorem positive_nat_labels (c : E → ℚ) (d : ℚ) (L : ℕ) (n : E → ℕ) (b : ℕ)
    (hc : ∀ e, 0 < c e) (hd : 0 < d)
    (hcn : ∀ e, (c e : ℝ) = (n e : ℝ) / L) (hdb : (d : ℝ) = (b : ℝ) / L) :
    (∀ e, 0 < n e) ∧ 0 < b := by
  constructor
  · intro e
    by_contra hnot
    have hn : n e = 0 := by omega
    have hzero : (c e : ℝ) = 0 := by simpa [hn] using hcn e
    have hpos : (0 : ℝ) < (c e : ℝ) := Rat.cast_pos.mpr (hc e)
    linarith
  · by_contra hnot
    have hb : b = 0 := by omega
    have hzero : (d : ℝ) = 0 := by simpa [hb] using hdb
    have hpos : (0 : ℝ) < (d : ℝ) := Rat.cast_pos.mpr hd
    linarith

theorem positive_rational_control (G : CutGraph.Graph V E) (v : V) (T A : Finset V)
    (hA : A ⊆ T) (c : E → ℚ) (d : ℚ) (hc : ∀ e, 0 < c e) (hd : 0 < d) :
    ∃ (L : ℕ) (n : E → ℕ) (b : ℕ), 0 < L ∧ (∀ e, 0 < n e) ∧ 0 < b ∧
      (∀ e, (c e : ℝ) = (n e : ℝ) / L) ∧ (d : ℝ) = (b : ℝ) / L ∧
      liftedSet A ⊆ liftedSet T ∧
      polynomial (graph G v) (liftedSet T) (liftedSet A) (weights n b) =
        polynomial G T A n * (1 + Polynomial.monomial b 1) ∧
      Ratio.normalized (graph G v) (liftedSet T) (liftedSet A) (weights n b) = Ratio.normalized G T A n := by
  obtain ⟨L, n, b, hL, hcn, hdb⟩ := rational_common_realization c d (fun e => (hc e).le) hd.le
  obtain ⟨hn, hb⟩ := positive_nat_labels c d L n b hc hd hcn hdb
  exact ⟨L, n, b, hL, hn, hb, hcn, hdb, region_subset T A hA,
    polynomial_factor G v T A n b, normalized_extension G v T A n b⟩

/-- Raw change is genuine for every region, including zero leaf weight:
the full assignment count doubles and the old count is positive. -/
theorem raw_extension_ne_original (G : CutGraph.Graph V E) (v : V) (T A : Finset V)
    (n : E → ℕ) (b : ℕ) :
    polynomial (graph G v) (liftedSet T) (liftedSet A) (weights n b) ≠ polynomial G T A n := by
  intro h
  have he := congrArg (fun p : Polynomial ℕ => p.eval 1) h
  change (polynomial (graph G v) (liftedSet T) (liftedSet A) (weights n b)).eval 1 =
    (polynomial G T A n).eval 1 at he
  rw [evaluation_one, evaluation_one, assignment_count_doubles v T A] at he
  have hp : 0 < Fintype.card (CutGraph.Cut T A) := Fintype.card_pos
  omega

end SixBirdsQGGR.CutPartition.DanglingExtension
