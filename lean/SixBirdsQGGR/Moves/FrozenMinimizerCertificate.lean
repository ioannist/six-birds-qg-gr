import SixBirdsQGGR.Moves.CommonGraphGuard
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Sort
import Mathlib.Tactic.NormNum

/-!
P4577 SOURCE ONLY / UNCOMPILED / UNQUALIFIED.

The finite certificate contains DATA only: original String edge endpoints,
integer occurrence weights, free-node names, winning free-sublist indices and
one positive integer lower gap. It contains no minimum/uniqueness/legality field.

The checker enumerates EVERY actual proper terminal region and EVERY sublist of
the supplied free list. Its return additionally requires a PROVED equality of
that sublist family with the actual freeSubsets g, a PROVED equality decoding
the integer occurrence rows to the SAME g.weighted_edges, and positive scale.
Thus integer arithmetic is returned to original rational qcost, not substituted
for it. The carrier, ordered terminal rows, old String names, edge multiplicity
and capacities remain the original SourceGraphDecoding.Data.
-/
namespace SixBirdsQGGR.Moves.FrozenMinimizerCertificate
open SixBirdsQGGR.Moves.SourceGraphDecoding
open SixBirdsQGGR.Moves.GraphAcceptance

structure IntegerRow where
  left : String
  right : String
  weight : ℕ
  deriving DecidableEq, Repr

def decodeRow (D : ℕ) (r : IntegerRow) : Row :=
  ⟨r.left, r.right, (r.weight : ℚ) / (D : ℚ)⟩

def decodeRows (D : ℕ) (rs : List IntegerRow) : List Row := rs.map (decodeRow D)

def integerRowCost (rs : List IntegerRow) (s : String → Bool) : ℕ :=
  (rs.map (fun r => if s r.left ≠ s r.right then r.weight else 0)).sum

def integerCost (g : Data) (rs : List IntegerRow) (R U : List String) : ℕ :=
  integerRowCost rs (bits g R U)

/-- A missing/out-of-range index has a harmless empty-sublist default; actual
membership and all strict comparisons are still checked by regionCheckB. -/
def winner (free : List String) (k : ℕ) : List String :=
  (free.sublists[k]?).getD []

def regionCheckB (g : Data) (rs : List IntegerRow) (free : List String)
    (gap : ℕ) (R : List String) (k : ℕ) : Bool :=
  let W := winner free k
  decide (W ∈ free.sublists) &&
    free.sublists.all (fun U =>
      decide (U = W ∨ integerCost g rs R W + gap ≤ integerCost g rs R U))

def certificateCheckB (g : Data) (rs : List IntegerRow) (free : List String)
    (winners : List ℕ) (gap : ℕ) : Bool :=
  decide (0 < gap) && decide (winners.length = (regions g).length) &&
    ((regions g).zip winners).all (fun p => regionCheckB g rs free gap p.1 p.2)

/-- Exact rational decoding, including every repeated edge occurrence. No
positivity assumption is needed for the equality itself. -/
theorem qrowCost_decodeRows (D : ℕ) (rs : List IntegerRow) (s : String → Bool) :
    qrowCost (decodeRows D rs) s = (integerRowCost rs s : ℚ) / (D : ℚ) := by
  induction rs with
  | nil =>
    dsimp only [decodeRows, integerRowCost, qrowCost]
    simp
  | cons r rs ih =>
    change (if s r.left ≠ s r.right then (r.weight : ℚ) / (D : ℚ) else 0) +
      qrowCost (decodeRows D rs) s =
      (((if s r.left ≠ s r.right then r.weight else 0) + integerRowCost rs s : ℕ) : ℚ) /
        (D : ℚ)
    rw [ih]
    by_cases h : s r.left ≠ s r.right <;> simp [h, Nat.cast_add, add_div]

theorem qcost_eq_scaled (g : Data) (D : ℕ) (rs : List IntegerRow)
    (hrows : g.weighted_edges = decodeRows D rs) (R U : List String) :
    qcost g R U = (integerCost g rs R U : ℚ) / (D : ℚ) := by
  change qrowCost g.weighted_edges (bits g R U) = _
  rw [hrows, qrowCost_decodeRows]
  rfl

/-- The candidate beats EVERY other actual feasible free sublist. Existing
minimum/nonempty/nodup laws then show that the actual active list is a singleton.
The candidate's uniqueness is derived, never supplied as a target field. -/
theorem active_length_one_of_strict_winner (g : Data) (R W : List String)
    (hW : W ∈ freeSubsets g)
    (hstrict : ∀ U ∈ freeSubsets g, U ≠ W → qcost g R W < qcost g R U) :
    (active g R).length = 1 := by
  have hall : ∀ U ∈ active g R, U = W := by
    intro U hU
    by_contra hne
    obtain ⟨hfree, hmin⟩ := (active_iff g R U).mp hU
    have hlt := hstrict U hfree hne
    rw [hmin] at hlt
    exact (not_lt_of_ge (minimum_le g R W hW)) hlt
  cases ha : active g R with
  | nil => exact False.elim (active_nonempty g R ha)
  | cons U Us =>
    have hn := active_nodup g R
    rw [ha] at hn
    have ht : Us = [] := by
      cases Us with
      | nil => rfl
      | cons V Vs =>
        have he : U = V :=
          (hall U (by simp [ha])).trans (hall V (by simp [ha])).symm
        exact False.elim ((List.nodup_cons.mp hn).1 (by simp [he]))
    simp only [ha, ht, List.length_cons, List.length_nil]

theorem regionCheckB_sound (g : Data) (D : ℕ) (rs : List IntegerRow)
    (free : List String) (gap : ℕ) (R : List String) (k : ℕ)
    (hD : 0 < D) (hgap : 0 < gap)
    (hrows : g.weighted_edges = decodeRows D rs)
    (hfree : freeSubsets g = free.sublists)
    (hc : regionCheckB g rs free gap R k = true) :
    (active g R).length = 1 := by
  let W := winner free k
  have hcheck : W ∈ free.sublists ∧
      free.sublists.all (fun U =>
        decide (U = W ∨ integerCost g rs R W + gap ≤ integerCost g rs R U)) = true := by
    simpa only [regionCheckB, Bool.and_eq_true, decide_eq_true_eq] using hc
  apply active_length_one_of_strict_winner g R W
  · rw [hfree]
    exact hcheck.1
  · intro U hU hne
    have hu : U ∈ free.sublists := hfree ▸ hU
    have hcases : U = W ∨ integerCost g rs R W + gap ≤ integerCost g rs R U :=
      of_decide_eq_true (List.all_eq_true.mp hcheck.2 U hu)
    have hle : integerCost g rs R W + gap ≤ integerCost g rs R U :=
      hcases.resolve_left hne
    have hlt : integerCost g rs R W < integerCost g rs R U :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_right hgap) hle
    rw [qcost_eq_scaled g D rs hrows R W, qcost_eq_scaled g D rs hrows R U]
    apply (div_lt_div_iff_of_pos_right (show (0 : ℚ) < (D : ℚ) from by exact_mod_cast hD)).mpr
    exact_mod_cast hlt

/-- Complete return to the actual analyzer: every original proper region is
covered by the full zip, whose length is checked, and every actual free sublist
is covered by the proved family equality and the region checker. -/
theorem certificateCheckB_sound (g : Data) (D : ℕ) (rs : List IntegerRow)
    (free : List String) (winners : List ℕ) (gap : ℕ)
    (hD : 0 < D) (hrows : g.weighted_edges = decodeRows D rs)
    (hfree : freeSubsets g = free.sublists)
    (hc : certificateCheckB g rs free winners gap = true) :
    uniqueB (analyze g) = true := by
  have hparts : 0 < gap ∧ winners.length = (regions g).length ∧
      ((regions g).zip winners).all
        (fun p => regionCheckB g rs free gap p.1 p.2) = true := by
    simpa only [certificateCheckB, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hc
  have hall : ∀ R ∈ regions g, (active g R).length = 1 := by
    intro R hR
    have hfst : (((regions g).zip winners).map Prod.fst) = regions g :=
      List.map_fst_zip hparts.2.1.symm.le
    have hm : R ∈ ((regions g).zip winners).map Prod.fst := by
      rw [hfst]
      exact hR
    obtain ⟨⟨R', k⟩, hk, he⟩ := List.mem_map.mp hm
    change R' = R at he
    subst R'
    exact regionCheckB_sound g D rs free gap R k hD hparts.1 hrows hfree
      (List.all_eq_true.mp hparts.2.2 (R, k) hk)
  apply List.all_eq_true.mpr
  intro a ha
  change a ∈ (regions g).map (analyzeRegion g) at ha
  obtain ⟨R, hR, rfl⟩ := List.mem_map.mp ha
  change ((active g R).length == 1) = true
  rw [hall R hR]
  rfl

/-- Separate character-list reflection avoids opaque String lexical evaluation. -/
theorem pairwise_string_le_of_toList (xs : List String)
    (hs : (xs.map String.toList).Pairwise (· ≤ ·)) : xs.Pairwise (· ≤ ·) := by
  simpa only [List.pairwise_map, String.le_iff_toList_le] using hs

/-- Only explicit finite shape facts are needed to expose the actual sorted
node list before arithmetic checking; no sort equality is assumed as data. -/
theorem nodes_eq_of_perm (g : Data) (ns : List String)
    (hp : (terminalNodes g ++ g.weighted_edges.flatMap (fun r => [r.left, r.right])).dedup.Perm ns)
    (hs : ns.Pairwise (· ≤ ·)) : nodes g = ns := by
  exact List.Perm.eq_of_pairwise'
    (List.pairwise_mergeSort' (fun a b : String => a ≤ b) _)
    hs ((List.mergeSort_perm _ _).trans hp)

end SixBirdsQGGR.Moves.FrozenMinimizerCertificate
