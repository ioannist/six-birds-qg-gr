import Lean.Util.CollectAxioms
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic

/-!
SOURCE ONLY. Exact finite packing on the literal carrier Fin n. The hypotheses
are pairwise disjoint actual subsets and a cardinal lower bound, not a supplied
maximum. Eligibility for any physical task is a separate application theorem.
-/

open scoped BigOperators

namespace SixBirdsQGGR.P731DisjointBlocks

/-- Disjoint union counting pays the factor k, even when k=0. -/
theorem count_mul_le {n k m : ℕ} (B : Fin m → Finset (Fin n))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hs : ∀ i, k ≤ (B i).card) : m * k ≤ n := by
  have hsum : (Finset.univ.biUnion B).card = ∑ i : Fin m, (B i).card := by
    apply Finset.card_biUnion
    intro i hi j hj hij
    exact hd hij
  calc
    m * k = ∑ _i : Fin m, k := by simp
    _ ≤ ∑ i : Fin m, (B i).card := Finset.sum_le_sum (fun i _ => hs i)
    _ = (Finset.univ.biUnion B).card := hsum.symm
    _ ≤ n := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_le_card (Finset.subset_univ (Finset.univ.biUnion B)))

/-- Division by a positive natural yields the sharp upper bound. -/
theorem count_le_div {n k m : ℕ} (hk : 0 < k)
    (B : Fin m → Finset (Fin n))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hs : ∀ i, k ≤ (B i).card) : m ≤ n / k :=
  (Nat.le_div_iff_mul_le hk).2 (count_mul_le B hd hs)

/-- Explicit row-major product enumeration, followed by prefix inclusion. -/
def productEmbedding {n k m : ℕ} (h : m * k ≤ n) : Fin m × Fin k ↪ Fin n :=
  (finProdFinEquiv : Fin m × Fin k ≃ Fin (m * k)).toEmbedding.trans (Fin.castLEEmb h)

theorem productEmbedding_val {n k m : ℕ} (h : m * k ≤ n)
    (i : Fin m) (j : Fin k) :
    (productEmbedding h (i, j) : ℕ) = (j : ℕ) + k * (i : ℕ) := rfl

/-- Restrict the global embedding to one fixed block label. -/
def blockEmbedding {n k m : ℕ} (h : m * k ≤ n) (i : Fin m) : Fin k ↪ Fin n where
  toFun j := productEmbedding h (i, j)
  inj' a b hab := congrArg Prod.snd ((productEmbedding h).injective hab)

/-- The i-th actual subset is {k*i, ..., k*i+k-1}, embedded in Fin n. -/
def canonicalBlocks {n k m : ℕ} (h : m * k ≤ n) (i : Fin m) : Finset (Fin n) :=
  Finset.univ.map (blockEmbedding h i)

theorem canonicalBlocks_card {n k m : ℕ} (h : m * k ≤ n) (i : Fin m) :
    (canonicalBlocks h i).card = k := by
  simp [canonicalBlocks]

theorem canonicalBlocks_disjoint {n k m : ℕ} (h : m * k ≤ n) :
    Pairwise (fun i j => Disjoint (canonicalBlocks h i) (canonicalBlocks h j)) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro a ha hb
  change a ∈ Finset.univ.map (blockEmbedding h i) at ha
  change a ∈ Finset.univ.map (blockEmbedding h j) at hb
  rcases Finset.mem_map.mp ha with ⟨u, _hu, hau⟩
  rcases Finset.mem_map.mp hb with ⟨v, _hv, hav⟩
  have heq : productEmbedding h (i, u) = productEmbedding h (j, v) :=
    hau.trans hav.symm
  exact hij (congrArg Prod.fst ((productEmbedding h).injective heq))

/-- Every feasible product bound has an exact-size, explicit disjoint witness.
This construction itself needs no positivity assumption on k. -/
theorem exists_exact_blocks_of_mul_le {n k m : ℕ} (h : m * k ≤ n) :
    ∃ B : Fin m → Finset (Fin n),
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧ ∀ i, (B i).card = k :=
  ⟨canonicalBlocks h, canonicalBlocks_disjoint h, canonicalBlocks_card h⟩

/-- Exact characterization of feasible counts under positive minimum size. -/
theorem exists_blocks_iff_count_le_div {n k m : ℕ} (hk : 0 < k) :
    (∃ B : Fin m → Finset (Fin n),
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧ ∀ i, k ≤ (B i).card) ↔
      m ≤ n / k := by
  constructor
  · rintro ⟨B, hd, hs⟩
    exact count_le_div hk B hd hs
  · intro hm
    obtain ⟨B, hd, hs⟩ := exists_exact_blocks_of_mul_le ((Nat.le_div_iff_mul_le hk).1 hm)
    exact ⟨B, hd, fun i => (hs i).symm.le⟩

/-- n/k is attained, and every family of actual disjoint subsets of minimum
size k has at most that many labels. No partition is assumed as input. -/
theorem attained_maximum (n k : ℕ) (hk : 0 < k) :
    ∃ B : Fin (n / k) → Finset (Fin n),
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (∀ i, (B i).card = k) ∧
      ∀ (m : ℕ) (C : Fin m → Finset (Fin n)),
        Pairwise (fun i j => Disjoint (C i) (C j)) →
        (∀ i, k ≤ (C i).card) → m ≤ n / k := by
  have hfit : (n / k) * k ≤ n := Nat.div_mul_le_self n k
  refine ⟨canonicalBlocks hfit, canonicalBlocks_disjoint hfit,
    canonicalBlocks_card hfit, ?_⟩
  intro m C hd hs
  exact count_le_div hk C hd hs

theorem count_eq_zero_of_carrier_zero {k m : ℕ} (hk : 0 < k)
    (B : Fin m → Finset (Fin 0))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hs : ∀ i, k ≤ (B i).card) : m = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa using count_le_div hk B hd hs

theorem count_eq_zero_of_too_large {n k m : ℕ} (hk : 0 < k) (hnk : n < k)
    (B : Fin m → Finset (Fin n))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hs : ∀ i, k ≤ (B i).card) : m = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa only [Nat.div_eq_of_lt hnk] using count_le_div hk B hd hs

/-- Positivity is necessary for a finite maximum: arbitrarily many labeled
empty blocks are pairwise disjoint and each has size exactly zero. -/
theorem zero_size_no_upper_bound (n R : ℕ) :
    ∃ (m : ℕ) (B : Fin m → Finset (Fin n)),
      R < m ∧ Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      ∀ i, (B i).card = 0 := by
  refine ⟨R + 1, fun _ => ∅, Nat.lt_succ_self R, ?_, ?_⟩
  · intro i j hij
    simp
  · intro i
    rfl

end SixBirdsQGGR.P731DisjointBlocks

#print axioms SixBirdsQGGR.P731DisjointBlocks.count_mul_le
#print axioms SixBirdsQGGR.P731DisjointBlocks.count_le_div
#print axioms SixBirdsQGGR.P731DisjointBlocks.canonicalBlocks_disjoint
#print axioms SixBirdsQGGR.P731DisjointBlocks.exists_exact_blocks_of_mul_le
#print axioms SixBirdsQGGR.P731DisjointBlocks.exists_blocks_iff_count_le_div
#print axioms SixBirdsQGGR.P731DisjointBlocks.attained_maximum
#print axioms SixBirdsQGGR.P731DisjointBlocks.zero_size_no_upper_bound

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `DisjointBlockPacking do throwError "P739 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.P731DisjointBlocks.count_mul_le, "THEOREM"),
    (`SixBirdsQGGR.P731DisjointBlocks.count_le_div, "THEOREM"),
    (`SixBirdsQGGR.P731DisjointBlocks.productEmbedding, "DEFINITION"),
    (`SixBirdsQGGR.P731DisjointBlocks.productEmbedding_val, "THEOREM"),
    (`SixBirdsQGGR.P731DisjointBlocks.blockEmbedding, "DEFINITION"),
    (`SixBirdsQGGR.P731DisjointBlocks.canonicalBlocks, "DEFINITION"),
    (`SixBirdsQGGR.P731DisjointBlocks.canonicalBlocks_card, "THEOREM"),
    (`SixBirdsQGGR.P731DisjointBlocks.canonicalBlocks_disjoint, "THEOREM"),
    (`SixBirdsQGGR.P731DisjointBlocks.exists_exact_blocks_of_mul_le, "THEOREM"),
    (`SixBirdsQGGR.P731DisjointBlocks.exists_blocks_iff_count_le_div, "THEOREM"),
    (`SixBirdsQGGR.P731DisjointBlocks.attained_maximum, "THEOREM"),
    (`SixBirdsQGGR.P731DisjointBlocks.count_eq_zero_of_carrier_zero, "THEOREM"),
    (`SixBirdsQGGR.P731DisjointBlocks.count_eq_zero_of_too_large, "THEOREM"),
    (`SixBirdsQGGR.P731DisjointBlocks.zero_size_no_upper_bound, "THEOREM")]
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P739 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | .inductInfo _ => "INDUCTIVE"
      | .ctorInfo _ => "CONSTRUCTOR"
      | _ => "OTHER"
    unless actual == wanted do throwError "P739 wrong kind {n}: {actual}, wanted {wanted}"
    if info.isUnsafe || info.isPartial then throwError "P739 unsafe/partial {n}"
    logInfo m!"P739_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P739 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P739 unexpected axiom {n}"
  logInfo m!"P739_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P739_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"

