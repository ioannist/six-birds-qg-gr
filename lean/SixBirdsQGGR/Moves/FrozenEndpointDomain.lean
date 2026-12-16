import SixBirdsQGGR.Moves.FrozenEndpointPairs
import SixBirdsQGGR.Moves.T7LegalSymmetricWords
import SixBirdsQGGR.Moves.BoundedWordCells
import Mathlib.Tactic.NormNum

/-!
P4575: SOURCE ONLY / UNCOMPILED / UNQUALIFIED, with an explicit unpaid bridge.
Original milestone: T7.RUNS. This packet constructs ordinary structural domain,
normal-shape, and exact endpoint V/E facts for the actual 38 accepted endpoints.

FULL LegalSymmetricWords.legalB additionally requires uniqueB (analyze g)=true.
No actual-endpoint uniqueness theorem or legalB theorem is claimed here. The
unpaid bridge and exact finite dimensions are recorded in PROVENANCE/HANDOFF.
No result assumes legality, uniqueness, a no-path conclusion, or the target.

The carrier is the SAME SourceGraphDecoding.Data imported unchanged from the
accepted FrozenEndpointPairs module; original String node names, ordered labels,
reduced terminal rows, every weighted occurrence and exact capacities remain.
Every endpoint theorem quantifies over arbitrary name/family String metadata.
The protocol performs no moves. Structural validity and exact node/edge counts
are the readouts; the normal-shape fact uses BoundedWordCells.NormalShape.
Region/tangent families are unused by the proved domain facts. The unpaid
uniqueB obligation ranges over every proper sublist of the ordered labels and
all sublists of the actual free-node list, exactly as CommonGraphGuard defines.
-/
namespace SixBirdsQGGR.Moves.FrozenEndpointDomain
open SixBirdsQGGR.Moves.SourceGraphDecoding
open SixBirdsQGGR.Moves.FrozenEndpointPairs

/-- Assemble ordinary graph validity from explicit terminal, capacity, endpoint
order, distinct-key and nonempty-row facts. No cut/minimum law is an input. -/
theorem valid_of_terminal_positive_keys (g : Data)
    (ht : TerminalValid g) (hp : Positive g)
    (hk : (g.weighted_edges.map (fun r => (r.left, r.right))).Nodup)
    (ho : ∀ p ∈ g.weighted_edges.map (fun r => (r.left, r.right)), p.1 < p.2)
    (he : g.weighted_edges ≠ []) : GraphAcceptance.Valid g := by
  refine ⟨ht, hp, ?_, hk, he⟩
  intro r hr
  exact ho (r.left, r.right) (List.mem_map.mpr ⟨r, hr, rfl⟩)

theorem normalShape_of_valid (g : Data) (hg : GraphAcceptance.Valid g) :
    BoundedWordCells.NormalShape g :=
  ⟨hg.1, hg.2.2.1, hg.2.2.2.1⟩


namespace fiber_001
open FrozenEndpointPairs.fiber_001

/-- The literal normalized row keys of this actual pair; weights are untouched. -/
theorem key_shape : ([("B0", "I0"), ("B1", "I1"), ("B2", "I2"), ("B3", "I3"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("B7", "I3"), ("I0", "I1"), ("I0", "I2"), ("I0", "I3"), ("I1", "I2"), ("I1", "I3"), ("I2", "I3")] : List (String × String)).Nodup ∧
    ∀ p ∈ ([("B0", "I0"), ("B1", "I1"), ("B2", "I2"), ("B3", "I3"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("B7", "I3"), ("I0", "I1"), ("I0", "I2"), ("I0", "I3"), ("I1", "I2"), ("I1", "I3"), ("I2", "I3")] : List (String × String)), p.1 < p.2 := by
  constructor
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact String.lt_iff_toList_lt.mpr (by decide +kernel)

theorem terminal_valid (name family : String) :
    TerminalValid (base name family) := by
  apply (SourceGraphDecoding.terminal_valid_iff _).mpr
  change (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧ (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset = (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup
  exact ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩


theorem base_valid (name family : String) :
    GraphAcceptance.Valid (base name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"B0", "I0", (7009386627097 : ℚ) / 6871947673600⟩,
      ⟨"B1", "I1", (3573412790297 : ℚ) / 3435973836800⟩,
      ⟨"B2", "I2", (1666447310873 : ℚ) / 1717986918400⟩,
      ⟨"B3", "I3", (970662608921 : ℚ) / 858993459200⟩,
      ⟨"B4", "I0", (463856467993 : ℚ) / 429496729600⟩,
      ⟨"B5", "I1", (229780750361 : ℚ) / 214748364800⟩,
      ⟨"B6", "I2", (22548578309 : ℚ) / 21474836480⟩,
      ⟨"B7", "I3", (61203283993 : ℚ) / 53687091200⟩,
      ⟨"I0", "I1", (4831838213 : ℚ) / 5368709120⟩,
      ⟨"I0", "I2", (12348031001 : ℚ) / 13421772800⟩,
      ⟨"I0", "I3", (6979321881 : ℚ) / 6710886400⟩,
      ⟨"I1", "I2", (3657433113 : ℚ) / 3355443200⟩,
      ⟨"I1", "I3", (1744830489 : ℚ) / 1677721600⟩,
      ⟨"I2", "I3", (176160773 : ℚ) / 167772160⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("B0", "I0"), ("B1", "I1"), ("B2", "I2"), ("B3", "I3"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("B7", "I3"), ("I0", "I1"), ("I0", "I2"), ("I0", "I3"), ("I1", "I2"), ("I1", "I3"), ("I2", "I3")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("B0", "I0"), ("B1", "I1"), ("B2", "I2"), ("B3", "I3"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("B7", "I3"), ("I0", "I1"), ("I0", "I2"), ("I0", "I3"), ("I1", "I2"), ("I1", "I3"), ("I2", "I3")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem base_structuralB (name family : String) :
    GraphAcceptance.structuralB (base name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (base_valid name family)

theorem base_normalShape (name family : String) :
    BoundedWordCells.NormalShape (base name family) :=
  normalShape_of_valid _ (base_valid name family)


theorem perturbed_valid (name family : String) :
    GraphAcceptance.Valid (perturbed name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"B0", "I0", (7009386627097 : ℚ) / 6871947673600⟩,
      ⟨"B1", "I1", (3573412790297 : ℚ) / 3435973836800⟩,
      ⟨"B2", "I2", (1666447310873 : ℚ) / 1717986918400⟩,
      ⟨"B3", "I3", (970662608921 : ℚ) / 858993459200⟩,
      ⟨"B4", "I0", (463856467993 : ℚ) / 429496729600⟩,
      ⟨"B5", "I1", (229780750361 : ℚ) / 214748364800⟩,
      ⟨"B6", "I2", (22548578309 : ℚ) / 21474836480⟩,
      ⟨"B7", "I3", (61203283993 : ℚ) / 53687091200⟩,
      ⟨"I0", "I1", (4831838213 : ℚ) / 5368709120⟩,
      ⟨"I0", "I2", (12348031001 : ℚ) / 13421772800⟩,
      ⟨"I0", "I3", (412316864623 : ℚ) / 274877906944⟩,
      ⟨"I1", "I2", (4329327005993 : ℚ) / 6871947673600⟩,
      ⟨"I1", "I3", (1744830489 : ℚ) / 1677721600⟩,
      ⟨"I2", "I3", (176160773 : ℚ) / 167772160⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("B0", "I0"), ("B1", "I1"), ("B2", "I2"), ("B3", "I3"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("B7", "I3"), ("I0", "I1"), ("I0", "I2"), ("I0", "I3"), ("I1", "I2"), ("I1", "I3"), ("I2", "I3")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("B0", "I0"), ("B1", "I1"), ("B2", "I2"), ("B3", "I3"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("B7", "I3"), ("I0", "I1"), ("I0", "I2"), ("I0", "I3"), ("I1", "I2"), ("I1", "I3"), ("I2", "I3")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem perturbed_structuralB (name family : String) :
    GraphAcceptance.structuralB (perturbed name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (perturbed_valid name family)

theorem perturbed_normalShape (name family : String) :
    BoundedWordCells.NormalShape (perturbed name family) :=
  normalShape_of_valid _ (perturbed_valid name family)


/-- Sorting preserves length; the remaining kernel computation uses String
equality only, never the opaque lexical comparator of mergeSort. -/
theorem base_node_count (name family : String) :
    (GraphAcceptance.nodes (base name family)).length = 12 := by
  change ((["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "B0", "I0", "B1", "I1", "B2", "I2", "B3", "I3", "B4", "I0", "B5", "I1", "B6", "I2", "B7", "I3", "I0", "I1", "I0", "I2", "I0", "I3", "I1", "I2", "I1", "I3", "I2", "I3"] : List String).dedup.mergeSort (· ≤ ·)).length = 12
  rw [List.length_mergeSort]
  decide +kernel

theorem perturbed_node_count (name family : String) :
    (GraphAcceptance.nodes (perturbed name family)).length = 12 := by
  change (GraphAcceptance.nodes (base name family)).length = 12
  exact base_node_count name family

theorem base_edge_count (name family : String) :
    (base name family).weighted_edges.length = 14 := rfl

theorem perturbed_edge_count (name family : String) :
    (perturbed name family).weighted_edges.length = 14 := rfl

end fiber_001


namespace fiber_002
open FrozenEndpointPairs.fiber_002

/-- The literal normalized row keys of this actual pair; weights are untouched. -/
theorem key_shape : ([("B0", "I0"), ("B1", "I1"), ("B2", "I2"), ("B3", "I3"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("B7", "I3"), ("I0", "I1"), ("I0", "I2"), ("I0", "I3"), ("I1", "I2"), ("I1", "I3"), ("I2", "I3")] : List (String × String)).Nodup ∧
    ∀ p ∈ ([("B0", "I0"), ("B1", "I1"), ("B2", "I2"), ("B3", "I3"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("B7", "I3"), ("I0", "I1"), ("I0", "I2"), ("I0", "I3"), ("I1", "I2"), ("I1", "I3"), ("I2", "I3")] : List (String × String)), p.1 < p.2 := by
  constructor
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact String.lt_iff_toList_lt.mpr (by decide +kernel)

theorem terminal_valid (name family : String) :
    TerminalValid (base name family) := by
  apply (SourceGraphDecoding.terminal_valid_iff _).mpr
  change (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧ (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset = (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup
  exact ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩


theorem base_valid (name family : String) :
    GraphAcceptance.Valid (base name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"B0", "I0", (7009386627097 : ℚ) / 6871947673600⟩,
      ⟨"B1", "I1", (3573412790297 : ℚ) / 3435973836800⟩,
      ⟨"B2", "I2", (1666447310873 : ℚ) / 1717986918400⟩,
      ⟨"B3", "I3", (970662608921 : ℚ) / 858993459200⟩,
      ⟨"B4", "I0", (463856467993 : ℚ) / 429496729600⟩,
      ⟨"B5", "I1", (229780750361 : ℚ) / 214748364800⟩,
      ⟨"B6", "I2", (22548578309 : ℚ) / 21474836480⟩,
      ⟨"B7", "I3", (61203283993 : ℚ) / 53687091200⟩,
      ⟨"I0", "I1", (4831838213 : ℚ) / 5368709120⟩,
      ⟨"I0", "I2", (12348031001 : ℚ) / 13421772800⟩,
      ⟨"I0", "I3", (6979321881 : ℚ) / 6710886400⟩,
      ⟨"I1", "I2", (3657433113 : ℚ) / 3355443200⟩,
      ⟨"I1", "I3", (1744830489 : ℚ) / 1677721600⟩,
      ⟨"I2", "I3", (176160773 : ℚ) / 167772160⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("B0", "I0"), ("B1", "I1"), ("B2", "I2"), ("B3", "I3"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("B7", "I3"), ("I0", "I1"), ("I0", "I2"), ("I0", "I3"), ("I1", "I2"), ("I1", "I3"), ("I2", "I3")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("B0", "I0"), ("B1", "I1"), ("B2", "I2"), ("B3", "I3"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("B7", "I3"), ("I0", "I1"), ("I0", "I2"), ("I0", "I3"), ("I1", "I2"), ("I1", "I3"), ("I2", "I3")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem base_structuralB (name family : String) :
    GraphAcceptance.structuralB (base name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (base_valid name family)

theorem base_normalShape (name family : String) :
    BoundedWordCells.NormalShape (base name family) :=
  normalShape_of_valid _ (base_valid name family)


theorem perturbed_valid (name family : String) :
    GraphAcceptance.Valid (perturbed name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"B0", "I0", (7009386627097 : ℚ) / 6871947673600⟩,
      ⟨"B1", "I1", (3573412790297 : ℚ) / 3435973836800⟩,
      ⟨"B2", "I2", (1666447310873 : ℚ) / 1717986918400⟩,
      ⟨"B3", "I3", (970662608921 : ℚ) / 858993459200⟩,
      ⟨"B4", "I0", (463856467993 : ℚ) / 429496729600⟩,
      ⟨"B5", "I1", (229780750361 : ℚ) / 214748364800⟩,
      ⟨"B6", "I2", (22548578309 : ℚ) / 21474836480⟩,
      ⟨"B7", "I3", (61203283993 : ℚ) / 53687091200⟩,
      ⟨"I0", "I1", (4831838213 : ℚ) / 5368709120⟩,
      ⟨"I0", "I2", (463856476843 : ℚ) / 343597383680⟩,
      ⟨"I0", "I3", (6979321881 : ℚ) / 6710886400⟩,
      ⟨"I1", "I2", (3657433113 : ℚ) / 3355443200⟩,
      ⟨"I1", "I3", (1047972004649 : ℚ) / 1717986918400⟩,
      ⟨"I2", "I3", (176160773 : ℚ) / 167772160⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("B0", "I0"), ("B1", "I1"), ("B2", "I2"), ("B3", "I3"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("B7", "I3"), ("I0", "I1"), ("I0", "I2"), ("I0", "I3"), ("I1", "I2"), ("I1", "I3"), ("I2", "I3")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("B0", "I0"), ("B1", "I1"), ("B2", "I2"), ("B3", "I3"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("B7", "I3"), ("I0", "I1"), ("I0", "I2"), ("I0", "I3"), ("I1", "I2"), ("I1", "I3"), ("I2", "I3")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem perturbed_structuralB (name family : String) :
    GraphAcceptance.structuralB (perturbed name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (perturbed_valid name family)

theorem perturbed_normalShape (name family : String) :
    BoundedWordCells.NormalShape (perturbed name family) :=
  normalShape_of_valid _ (perturbed_valid name family)


/-- Sorting preserves length; the remaining kernel computation uses String
equality only, never the opaque lexical comparator of mergeSort. -/
theorem base_node_count (name family : String) :
    (GraphAcceptance.nodes (base name family)).length = 12 := by
  change ((["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "B0", "I0", "B1", "I1", "B2", "I2", "B3", "I3", "B4", "I0", "B5", "I1", "B6", "I2", "B7", "I3", "I0", "I1", "I0", "I2", "I0", "I3", "I1", "I2", "I1", "I3", "I2", "I3"] : List String).dedup.mergeSort (· ≤ ·)).length = 12
  rw [List.length_mergeSort]
  decide +kernel

theorem perturbed_node_count (name family : String) :
    (GraphAcceptance.nodes (perturbed name family)).length = 12 := by
  change (GraphAcceptance.nodes (base name family)).length = 12
  exact base_node_count name family

theorem base_edge_count (name family : String) :
    (base name family).weighted_edges.length = 14 := rfl

theorem perturbed_edge_count (name family : String) :
    (perturbed name family).weighted_edges.length = 14 := rfl

end fiber_002


namespace fiber_003
open FrozenEndpointPairs.fiber_003

/-- The literal normalized row keys of this actual pair; weights are untouched. -/
theorem key_shape : ([("B0", "I0"), ("B1", "I1"), ("B2", "I2"), ("B3", "I3"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("B7", "I3"), ("I0", "I1"), ("I0", "I2"), ("I0", "I3"), ("I1", "I2"), ("I1", "I3"), ("I2", "I3")] : List (String × String)).Nodup ∧
    ∀ p ∈ ([("B0", "I0"), ("B1", "I1"), ("B2", "I2"), ("B3", "I3"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("B7", "I3"), ("I0", "I1"), ("I0", "I2"), ("I0", "I3"), ("I1", "I2"), ("I1", "I3"), ("I2", "I3")] : List (String × String)), p.1 < p.2 := by
  constructor
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact String.lt_iff_toList_lt.mpr (by decide +kernel)

theorem terminal_valid (name family : String) :
    TerminalValid (base name family) := by
  apply (SourceGraphDecoding.terminal_valid_iff _).mpr
  change (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧ (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset = (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup
  exact ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩


theorem base_valid (name family : String) :
    GraphAcceptance.Valid (base name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"B0", "I0", (7009386627097 : ℚ) / 6871947673600⟩,
      ⟨"B1", "I1", (3573412790297 : ℚ) / 3435973836800⟩,
      ⟨"B2", "I2", (1666447310873 : ℚ) / 1717986918400⟩,
      ⟨"B3", "I3", (970662608921 : ℚ) / 858993459200⟩,
      ⟨"B4", "I0", (463856467993 : ℚ) / 429496729600⟩,
      ⟨"B5", "I1", (229780750361 : ℚ) / 214748364800⟩,
      ⟨"B6", "I2", (22548578309 : ℚ) / 21474836480⟩,
      ⟨"B7", "I3", (61203283993 : ℚ) / 53687091200⟩,
      ⟨"I0", "I1", (4831838213 : ℚ) / 5368709120⟩,
      ⟨"I0", "I2", (12348031001 : ℚ) / 13421772800⟩,
      ⟨"I0", "I3", (6979321881 : ℚ) / 6710886400⟩,
      ⟨"I1", "I2", (3657433113 : ℚ) / 3355443200⟩,
      ⟨"I1", "I3", (1744830489 : ℚ) / 1677721600⟩,
      ⟨"I2", "I3", (176160773 : ℚ) / 167772160⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("B0", "I0"), ("B1", "I1"), ("B2", "I2"), ("B3", "I3"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("B7", "I3"), ("I0", "I1"), ("I0", "I2"), ("I0", "I3"), ("I1", "I2"), ("I1", "I3"), ("I2", "I3")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("B0", "I0"), ("B1", "I1"), ("B2", "I2"), ("B3", "I3"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("B7", "I3"), ("I0", "I1"), ("I0", "I2"), ("I0", "I3"), ("I1", "I2"), ("I1", "I3"), ("I2", "I3")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem base_structuralB (name family : String) :
    GraphAcceptance.structuralB (base name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (base_valid name family)

theorem base_normalShape (name family : String) :
    BoundedWordCells.NormalShape (base name family) :=
  normalShape_of_valid _ (base_valid name family)


theorem perturbed_valid (name family : String) :
    GraphAcceptance.Valid (perturbed name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"B0", "I0", (7009386627097 : ℚ) / 6871947673600⟩,
      ⟨"B1", "I1", (3573412790297 : ℚ) / 3435973836800⟩,
      ⟨"B2", "I2", (1666447310873 : ℚ) / 1717986918400⟩,
      ⟨"B3", "I3", (970662608921 : ℚ) / 858993459200⟩,
      ⟨"B4", "I0", (463856467993 : ℚ) / 429496729600⟩,
      ⟨"B5", "I1", (229780750361 : ℚ) / 214748364800⟩,
      ⟨"B6", "I2", (22548578309 : ℚ) / 21474836480⟩,
      ⟨"B7", "I3", (61203283993 : ℚ) / 53687091200⟩,
      ⟨"I0", "I1", (2284922644247 : ℚ) / 1717986918400⟩,
      ⟨"I0", "I2", (12348031001 : ℚ) / 13421772800⟩,
      ⟨"I0", "I3", (6979321881 : ℚ) / 6710886400⟩,
      ⟨"I1", "I2", (3657433113 : ℚ) / 3355443200⟩,
      ⟨"I1", "I3", (1744830489 : ℚ) / 1677721600⟩,
      ⟨"I2", "I3", (1065151899433 : ℚ) / 1717986918400⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("B0", "I0"), ("B1", "I1"), ("B2", "I2"), ("B3", "I3"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("B7", "I3"), ("I0", "I1"), ("I0", "I2"), ("I0", "I3"), ("I1", "I2"), ("I1", "I3"), ("I2", "I3")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("B0", "I0"), ("B1", "I1"), ("B2", "I2"), ("B3", "I3"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("B7", "I3"), ("I0", "I1"), ("I0", "I2"), ("I0", "I3"), ("I1", "I2"), ("I1", "I3"), ("I2", "I3")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem perturbed_structuralB (name family : String) :
    GraphAcceptance.structuralB (perturbed name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (perturbed_valid name family)

theorem perturbed_normalShape (name family : String) :
    BoundedWordCells.NormalShape (perturbed name family) :=
  normalShape_of_valid _ (perturbed_valid name family)


/-- Sorting preserves length; the remaining kernel computation uses String
equality only, never the opaque lexical comparator of mergeSort. -/
theorem base_node_count (name family : String) :
    (GraphAcceptance.nodes (base name family)).length = 12 := by
  change ((["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "B0", "I0", "B1", "I1", "B2", "I2", "B3", "I3", "B4", "I0", "B5", "I1", "B6", "I2", "B7", "I3", "I0", "I1", "I0", "I2", "I0", "I3", "I1", "I2", "I1", "I3", "I2", "I3"] : List String).dedup.mergeSort (· ≤ ·)).length = 12
  rw [List.length_mergeSort]
  decide +kernel

theorem perturbed_node_count (name family : String) :
    (GraphAcceptance.nodes (perturbed name family)).length = 12 := by
  change (GraphAcceptance.nodes (base name family)).length = 12
  exact base_node_count name family

theorem base_edge_count (name family : String) :
    (base name family).weighted_edges.length = 14 := rfl

theorem perturbed_edge_count (name family : String) :
    (perturbed name family).weighted_edges.length = 14 := rfl

end fiber_003


namespace fiber_004
open FrozenEndpointPairs.fiber_004

/-- The literal normalized row keys of this actual pair; weights are untouched. -/
theorem key_shape : ([("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B3"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B7"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "I3"), ("<<Y:I0+I1+I2>+I1>", "B0"), ("<<Y:I0+I1+I2>+I1>", "B4"), ("<<Y:I0+I1+I2>+I1>", "I2"), ("B1", "I2"), ("B2", "I3"), ("B5", "I2"), ("B6", "I3"), ("I2", "I3")] : List (String × String)).Nodup ∧
    ∀ p ∈ ([("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B3"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B7"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "I3"), ("<<Y:I0+I1+I2>+I1>", "B0"), ("<<Y:I0+I1+I2>+I1>", "B4"), ("<<Y:I0+I1+I2>+I1>", "I2"), ("B1", "I2"), ("B2", "I3"), ("B5", "I2"), ("B6", "I3"), ("I2", "I3")] : List (String × String)), p.1 < p.2 := by
  constructor
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact String.lt_iff_toList_lt.mpr (by decide +kernel)

theorem terminal_valid (name family : String) :
    TerminalValid (base name family) := by
  apply (SourceGraphDecoding.terminal_valid_iff _).mpr
  change (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧ (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset = (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup
  exact ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩


theorem base_valid (name family : String) :
    GraphAcceptance.Valid (base name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>", (78651589083 : ℚ) / 26843545600⟩,
      ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B3", (764504178713 : ℚ) / 858993459200⟩,
      ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B7", (54223962137 : ℚ) / 53687091200⟩,
      ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "I3", (13153337469 : ℚ) / 6710886400⟩,
      ⟨"<<Y:I0+I1+I2>+I1>", "B0", (7009386627097 : ℚ) / 6871947673600⟩,
      ⟨"<<Y:I0+I1+I2>+I1>", "B4", (489626271769 : ℚ) / 429496729600⟩,
      ⟨"<<Y:I0+I1+I2>+I1>", "I2", (26709327997 : ℚ) / 13421772800⟩,
      ⟨"B1", "I2", (3573412790297 : ℚ) / 3435973836800⟩,
      ⟨"B2", "I3", (68719476737 : ℚ) / 68719476736⟩,
      ⟨"B5", "I2", (216895848473 : ℚ) / 214748364800⟩,
      ⟨"B6", "I3", (106300440601 : ℚ) / 107374182400⟩,
      ⟨"I2", "I3", (788529177 : ℚ) / 838860800⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B3"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B7"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "I3"), ("<<Y:I0+I1+I2>+I1>", "B0"), ("<<Y:I0+I1+I2>+I1>", "B4"), ("<<Y:I0+I1+I2>+I1>", "I2"), ("B1", "I2"), ("B2", "I3"), ("B5", "I2"), ("B6", "I3"), ("I2", "I3")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B3"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B7"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "I3"), ("<<Y:I0+I1+I2>+I1>", "B0"), ("<<Y:I0+I1+I2>+I1>", "B4"), ("<<Y:I0+I1+I2>+I1>", "I2"), ("B1", "I2"), ("B2", "I3"), ("B5", "I2"), ("B6", "I3"), ("I2", "I3")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem base_structuralB (name family : String) :
    GraphAcceptance.structuralB (base name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (base_valid name family)

theorem base_normalShape (name family : String) :
    BoundedWordCells.NormalShape (base name family) :=
  normalShape_of_valid _ (base_valid name family)


theorem perturbed_valid (name family : String) :
    GraphAcceptance.Valid (perturbed name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>", (78651589083 : ℚ) / 26843545600⟩,
      ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B3", (764504178713 : ℚ) / 858993459200⟩,
      ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B7", (54223962137 : ℚ) / 53687091200⟩,
      ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "I3", (3298534935723 : ℚ) / 1374389534720⟩,
      ⟨"<<Y:I0+I1+I2>+I1>", "B0", (7009386627097 : ℚ) / 6871947673600⟩,
      ⟨"<<Y:I0+I1+I2>+I1>", "B4", (489626271769 : ℚ) / 429496729600⟩,
      ⟨"<<Y:I0+I1+I2>+I1>", "I2", (2130303764821 : ℚ) / 1374389534720⟩,
      ⟨"B1", "I2", (3573412790297 : ℚ) / 3435973836800⟩,
      ⟨"B2", "I3", (68719476737 : ℚ) / 68719476736⟩,
      ⟨"B5", "I2", (216895848473 : ℚ) / 214748364800⟩,
      ⟨"B6", "I3", (106300440601 : ℚ) / 107374182400⟩,
      ⟨"I2", "I3", (788529177 : ℚ) / 838860800⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B3"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B7"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "I3"), ("<<Y:I0+I1+I2>+I1>", "B0"), ("<<Y:I0+I1+I2>+I1>", "B4"), ("<<Y:I0+I1+I2>+I1>", "I2"), ("B1", "I2"), ("B2", "I3"), ("B5", "I2"), ("B6", "I3"), ("I2", "I3")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B3"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B7"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "I3"), ("<<Y:I0+I1+I2>+I1>", "B0"), ("<<Y:I0+I1+I2>+I1>", "B4"), ("<<Y:I0+I1+I2>+I1>", "I2"), ("B1", "I2"), ("B2", "I3"), ("B5", "I2"), ("B6", "I3"), ("I2", "I3")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem perturbed_structuralB (name family : String) :
    GraphAcceptance.structuralB (perturbed name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (perturbed_valid name family)

theorem perturbed_normalShape (name family : String) :
    BoundedWordCells.NormalShape (perturbed name family) :=
  normalShape_of_valid _ (perturbed_valid name family)


/-- Sorting preserves length; the remaining kernel computation uses String
equality only, never the opaque lexical comparator of mergeSort. -/
theorem base_node_count (name family : String) :
    (GraphAcceptance.nodes (base name family)).length = 12 := by
  change ((["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>", "<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B3", "<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B7", "<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "I3", "<<Y:I0+I1+I2>+I1>", "B0", "<<Y:I0+I1+I2>+I1>", "B4", "<<Y:I0+I1+I2>+I1>", "I2", "B1", "I2", "B2", "I3", "B5", "I2", "B6", "I3", "I2", "I3"] : List String).dedup.mergeSort (· ≤ ·)).length = 12
  rw [List.length_mergeSort]
  decide +kernel

theorem perturbed_node_count (name family : String) :
    (GraphAcceptance.nodes (perturbed name family)).length = 12 := by
  change (GraphAcceptance.nodes (base name family)).length = 12
  exact base_node_count name family

theorem base_edge_count (name family : String) :
    (base name family).weighted_edges.length = 12 := rfl

theorem perturbed_edge_count (name family : String) :
    (perturbed name family).weighted_edges.length = 12 := rfl

end fiber_004


namespace fiber_005
open FrozenEndpointPairs.fiber_005

/-- The literal normalized row keys of this actual pair; weights are untouched. -/
theorem key_shape : ([("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B3"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B7"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "I3"), ("<<Y:I0+I1+I2>+I1>", "B0"), ("<<Y:I0+I1+I2>+I1>", "B4"), ("<<Y:I0+I1+I2>+I1>", "I2"), ("B1", "I2"), ("B2", "I3"), ("B5", "I2"), ("B6", "I3"), ("I2", "I3")] : List (String × String)).Nodup ∧
    ∀ p ∈ ([("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B3"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B7"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "I3"), ("<<Y:I0+I1+I2>+I1>", "B0"), ("<<Y:I0+I1+I2>+I1>", "B4"), ("<<Y:I0+I1+I2>+I1>", "I2"), ("B1", "I2"), ("B2", "I3"), ("B5", "I2"), ("B6", "I3"), ("I2", "I3")] : List (String × String)), p.1 < p.2 := by
  constructor
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact String.lt_iff_toList_lt.mpr (by decide +kernel)

theorem terminal_valid (name family : String) :
    TerminalValid (base name family) := by
  apply (SourceGraphDecoding.terminal_valid_iff _).mpr
  change (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧ (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset = (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup
  exact ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩


theorem base_valid (name family : String) :
    GraphAcceptance.Valid (base name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>", (78651589083 : ℚ) / 26843545600⟩,
      ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B3", (764504178713 : ℚ) / 858993459200⟩,
      ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B7", (54223962137 : ℚ) / 53687091200⟩,
      ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "I3", (13153337469 : ℚ) / 6710886400⟩,
      ⟨"<<Y:I0+I1+I2>+I1>", "B0", (7009386627097 : ℚ) / 6871947673600⟩,
      ⟨"<<Y:I0+I1+I2>+I1>", "B4", (489626271769 : ℚ) / 429496729600⟩,
      ⟨"<<Y:I0+I1+I2>+I1>", "I2", (26709327997 : ℚ) / 13421772800⟩,
      ⟨"B1", "I2", (3573412790297 : ℚ) / 3435973836800⟩,
      ⟨"B2", "I3", (68719476737 : ℚ) / 68719476736⟩,
      ⟨"B5", "I2", (216895848473 : ℚ) / 214748364800⟩,
      ⟨"B6", "I3", (106300440601 : ℚ) / 107374182400⟩,
      ⟨"I2", "I3", (788529177 : ℚ) / 838860800⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B3"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B7"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "I3"), ("<<Y:I0+I1+I2>+I1>", "B0"), ("<<Y:I0+I1+I2>+I1>", "B4"), ("<<Y:I0+I1+I2>+I1>", "I2"), ("B1", "I2"), ("B2", "I3"), ("B5", "I2"), ("B6", "I3"), ("I2", "I3")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B3"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B7"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "I3"), ("<<Y:I0+I1+I2>+I1>", "B0"), ("<<Y:I0+I1+I2>+I1>", "B4"), ("<<Y:I0+I1+I2>+I1>", "I2"), ("B1", "I2"), ("B2", "I3"), ("B5", "I2"), ("B6", "I3"), ("I2", "I3")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem base_structuralB (name family : String) :
    GraphAcceptance.structuralB (base name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (base_valid name family)

theorem base_normalShape (name family : String) :
    BoundedWordCells.NormalShape (base name family) :=
  normalShape_of_valid _ (base_valid name family)


theorem perturbed_valid (name family : String) :
    GraphAcceptance.Valid (perturbed name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>", (23158463915607 : ℚ) / 6871947673600⟩,
      ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B3", (764504178713 : ℚ) / 858993459200⟩,
      ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B7", (54223962137 : ℚ) / 53687091200⟩,
      ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "I3", (13153337469 : ℚ) / 6710886400⟩,
      ⟨"<<Y:I0+I1+I2>+I1>", "B0", (7009386627097 : ℚ) / 6871947673600⟩,
      ⟨"<<Y:I0+I1+I2>+I1>", "B4", (489626271769 : ℚ) / 429496729600⟩,
      ⟨"<<Y:I0+I1+I2>+I1>", "I2", (26709327997 : ℚ) / 13421772800⟩,
      ⟨"B1", "I2", (3573412790297 : ℚ) / 3435973836800⟩,
      ⟨"B2", "I3", (68719476737 : ℚ) / 68719476736⟩,
      ⟨"B5", "I2", (216895848473 : ℚ) / 214748364800⟩,
      ⟨"B6", "I3", (106300440601 : ℚ) / 107374182400⟩,
      ⟨"I2", "I3", (137438956305 : ℚ) / 274877906944⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B3"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B7"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "I3"), ("<<Y:I0+I1+I2>+I1>", "B0"), ("<<Y:I0+I1+I2>+I1>", "B4"), ("<<Y:I0+I1+I2>+I1>", "I2"), ("B1", "I2"), ("B2", "I3"), ("B5", "I2"), ("B6", "I3"), ("I2", "I3")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B3"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B7"), ("<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "I3"), ("<<Y:I0+I1+I2>+I1>", "B0"), ("<<Y:I0+I1+I2>+I1>", "B4"), ("<<Y:I0+I1+I2>+I1>", "I2"), ("B1", "I2"), ("B2", "I3"), ("B5", "I2"), ("B6", "I3"), ("I2", "I3")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem perturbed_structuralB (name family : String) :
    GraphAcceptance.structuralB (perturbed name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (perturbed_valid name family)

theorem perturbed_normalShape (name family : String) :
    BoundedWordCells.NormalShape (perturbed name family) :=
  normalShape_of_valid _ (perturbed_valid name family)


/-- Sorting preserves length; the remaining kernel computation uses String
equality only, never the opaque lexical comparator of mergeSort. -/
theorem base_node_count (name family : String) :
    (GraphAcceptance.nodes (base name family)).length = 12 := by
  change ((["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>", "<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B3", "<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B7", "<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "I3", "<<Y:I0+I1+I2>+I1>", "B0", "<<Y:I0+I1+I2>+I1>", "B4", "<<Y:I0+I1+I2>+I1>", "I2", "B1", "I2", "B2", "I3", "B5", "I2", "B6", "I3", "I2", "I3"] : List String).dedup.mergeSort (· ≤ ·)).length = 12
  rw [List.length_mergeSort]
  decide +kernel

theorem perturbed_node_count (name family : String) :
    (GraphAcceptance.nodes (perturbed name family)).length = 12 := by
  change (GraphAcceptance.nodes (base name family)).length = 12
  exact base_node_count name family

theorem base_edge_count (name family : String) :
    (base name family).weighted_edges.length = 12 := rfl

theorem perturbed_edge_count (name family : String) :
    (perturbed name family).weighted_edges.length = 12 := rfl

end fiber_005


namespace fiber_006
open FrozenEndpointPairs.fiber_006

/-- The literal normalized row keys of this actual pair; weights are untouched. -/
theorem key_shape : ([("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B3"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B7"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "I3"), ("<<Y:I0+I1+I2>+I2>", "B1"), ("<<Y:I0+I1+I2>+I2>", "B5"), ("<<Y:I0+I1+I2>+I2>", "I1"), ("B0", "I1"), ("B2", "I3"), ("B4", "I1"), ("B6", "I3"), ("I1", "I3")] : List (String × String)).Nodup ∧
    ∀ p ∈ ([("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B3"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B7"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "I3"), ("<<Y:I0+I1+I2>+I2>", "B1"), ("<<Y:I0+I1+I2>+I2>", "B5"), ("<<Y:I0+I1+I2>+I2>", "I1"), ("B0", "I1"), ("B2", "I3"), ("B4", "I1"), ("B6", "I3"), ("I1", "I3")] : List (String × String)), p.1 < p.2 := by
  constructor
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact String.lt_iff_toList_lt.mpr (by decide +kernel)

theorem terminal_valid (name family : String) :
    TerminalValid (base name family) := by
  apply (SourceGraphDecoding.terminal_valid_iff _).mpr
  change (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧ (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset = (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup
  exact ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩


theorem base_valid (name family : String) :
    GraphAcceptance.Valid (base name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>", (79725331307 : ℚ) / 26843545600⟩,
      ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B3", (163208757253 : ℚ) / 171798691840⟩,
      ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B7", (11274289157 : ℚ) / 10737418240⟩,
      ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "I3", (469762057 : ℚ) / 268435456⟩,
      ⟨"<<Y:I0+I1+I2>+I2>", "B1", (3401614098457 : ℚ) / 3435973836800⟩,
      ⟨"<<Y:I0+I1+I2>+I2>", "B5", (231928234009 : ℚ) / 214748364800⟩,
      ⟨"<<Y:I0+I1+I2>+I2>", "I1", (11274289197 : ℚ) / 5368709120⟩,
      ⟨"B0", "I1", (7146825580569 : ℚ) / 6871947673600⟩,
      ⟨"B2", "I3", (326417514501 : ℚ) / 343597383680⟩,
      ⟨"B4", "I1", (94489280517 : ℚ) / 85899345920⟩,
      ⟨"B6", "I3", (108447924249 : ℚ) / 107374182400⟩,
      ⟨"I1", "I3", (1610612761 : ℚ) / 1677721600⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B3"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B7"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "I3"), ("<<Y:I0+I1+I2>+I2>", "B1"), ("<<Y:I0+I1+I2>+I2>", "B5"), ("<<Y:I0+I1+I2>+I2>", "I1"), ("B0", "I1"), ("B2", "I3"), ("B4", "I1"), ("B6", "I3"), ("I1", "I3")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B3"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B7"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "I3"), ("<<Y:I0+I1+I2>+I2>", "B1"), ("<<Y:I0+I1+I2>+I2>", "B5"), ("<<Y:I0+I1+I2>+I2>", "I1"), ("B0", "I1"), ("B2", "I3"), ("B4", "I1"), ("B6", "I3"), ("I1", "I3")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem base_structuralB (name family : String) :
    GraphAcceptance.structuralB (base name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (base_valid name family)

theorem base_normalShape (name family : String) :
    BoundedWordCells.NormalShape (base name family) :=
  normalShape_of_valid _ (base_valid name family)


theorem perturbed_valid (name family : String) :
    GraphAcceptance.Valid (perturbed name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>", (79725331307 : ℚ) / 26843545600⟩,
      ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B3", (163208757253 : ℚ) / 171798691840⟩,
      ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B7", (11274289157 : ℚ) / 10737418240⟩,
      ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "I3", (30374009337687 : ℚ) / 13743895347200⟩,
      ⟨"<<Y:I0+I1+I2>+I2>", "B1", (3401614098457 : ℚ) / 3435973836800⟩,
      ⟨"<<Y:I0+I1+I2>+I2>", "B5", (231928234009 : ℚ) / 214748364800⟩,
      ⟨"<<Y:I0+I1+I2>+I2>", "I1", (22539988325033 : ℚ) / 13743895347200⟩,
      ⟨"B0", "I1", (7146825580569 : ℚ) / 6871947673600⟩,
      ⟨"B2", "I3", (326417514501 : ℚ) / 343597383680⟩,
      ⟨"B4", "I1", (94489280517 : ℚ) / 85899345920⟩,
      ⟨"B6", "I3", (108447924249 : ℚ) / 107374182400⟩,
      ⟨"I1", "I3", (1610612761 : ℚ) / 1677721600⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B3"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B7"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "I3"), ("<<Y:I0+I1+I2>+I2>", "B1"), ("<<Y:I0+I1+I2>+I2>", "B5"), ("<<Y:I0+I1+I2>+I2>", "I1"), ("B0", "I1"), ("B2", "I3"), ("B4", "I1"), ("B6", "I3"), ("I1", "I3")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B3"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B7"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "I3"), ("<<Y:I0+I1+I2>+I2>", "B1"), ("<<Y:I0+I1+I2>+I2>", "B5"), ("<<Y:I0+I1+I2>+I2>", "I1"), ("B0", "I1"), ("B2", "I3"), ("B4", "I1"), ("B6", "I3"), ("I1", "I3")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem perturbed_structuralB (name family : String) :
    GraphAcceptance.structuralB (perturbed name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (perturbed_valid name family)

theorem perturbed_normalShape (name family : String) :
    BoundedWordCells.NormalShape (perturbed name family) :=
  normalShape_of_valid _ (perturbed_valid name family)


/-- Sorting preserves length; the remaining kernel computation uses String
equality only, never the opaque lexical comparator of mergeSort. -/
theorem base_node_count (name family : String) :
    (GraphAcceptance.nodes (base name family)).length = 12 := by
  change ((["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>", "<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B3", "<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B7", "<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "I3", "<<Y:I0+I1+I2>+I2>", "B1", "<<Y:I0+I1+I2>+I2>", "B5", "<<Y:I0+I1+I2>+I2>", "I1", "B0", "I1", "B2", "I3", "B4", "I1", "B6", "I3", "I1", "I3"] : List String).dedup.mergeSort (· ≤ ·)).length = 12
  rw [List.length_mergeSort]
  decide +kernel

theorem perturbed_node_count (name family : String) :
    (GraphAcceptance.nodes (perturbed name family)).length = 12 := by
  change (GraphAcceptance.nodes (base name family)).length = 12
  exact base_node_count name family

theorem base_edge_count (name family : String) :
    (base name family).weighted_edges.length = 12 := rfl

theorem perturbed_edge_count (name family : String) :
    (perturbed name family).weighted_edges.length = 12 := rfl

end fiber_006


namespace fiber_007
open FrozenEndpointPairs.fiber_007

/-- The literal normalized row keys of this actual pair; weights are untouched. -/
theorem key_shape : ([("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B3"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B7"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "I3"), ("<<Y:I0+I1+I2>+I2>", "B1"), ("<<Y:I0+I1+I2>+I2>", "B5"), ("<<Y:I0+I1+I2>+I2>", "I1"), ("B0", "I1"), ("B2", "I3"), ("B4", "I1"), ("B6", "I3"), ("I1", "I3")] : List (String × String)).Nodup ∧
    ∀ p ∈ ([("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B3"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B7"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "I3"), ("<<Y:I0+I1+I2>+I2>", "B1"), ("<<Y:I0+I1+I2>+I2>", "B5"), ("<<Y:I0+I1+I2>+I2>", "I1"), ("B0", "I1"), ("B2", "I3"), ("B4", "I1"), ("B6", "I3"), ("I1", "I3")] : List (String × String)), p.1 < p.2 := by
  constructor
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact String.lt_iff_toList_lt.mpr (by decide +kernel)

theorem terminal_valid (name family : String) :
    TerminalValid (base name family) := by
  apply (SourceGraphDecoding.terminal_valid_iff _).mpr
  change (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧ (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset = (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup
  exact ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩


theorem base_valid (name family : String) :
    GraphAcceptance.Valid (base name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>", (79725331307 : ℚ) / 26843545600⟩,
      ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B3", (163208757253 : ℚ) / 171798691840⟩,
      ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B7", (11274289157 : ℚ) / 10737418240⟩,
      ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "I3", (469762057 : ℚ) / 268435456⟩,
      ⟨"<<Y:I0+I1+I2>+I2>", "B1", (3401614098457 : ℚ) / 3435973836800⟩,
      ⟨"<<Y:I0+I1+I2>+I2>", "B5", (231928234009 : ℚ) / 214748364800⟩,
      ⟨"<<Y:I0+I1+I2>+I2>", "I1", (11274289197 : ℚ) / 5368709120⟩,
      ⟨"B0", "I1", (7146825580569 : ℚ) / 6871947673600⟩,
      ⟨"B2", "I3", (326417514501 : ℚ) / 343597383680⟩,
      ⟨"B4", "I1", (94489280517 : ℚ) / 85899345920⟩,
      ⟨"B6", "I3", (108447924249 : ℚ) / 107374182400⟩,
      ⟨"I1", "I3", (1610612761 : ℚ) / 1677721600⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B3"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B7"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "I3"), ("<<Y:I0+I1+I2>+I2>", "B1"), ("<<Y:I0+I1+I2>+I2>", "B5"), ("<<Y:I0+I1+I2>+I2>", "I1"), ("B0", "I1"), ("B2", "I3"), ("B4", "I1"), ("B6", "I3"), ("I1", "I3")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B3"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B7"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "I3"), ("<<Y:I0+I1+I2>+I2>", "B1"), ("<<Y:I0+I1+I2>+I2>", "B5"), ("<<Y:I0+I1+I2>+I2>", "I1"), ("B0", "I1"), ("B2", "I3"), ("B4", "I1"), ("B6", "I3"), ("I1", "I3")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem base_structuralB (name family : String) :
    GraphAcceptance.structuralB (base name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (base_valid name family)

theorem base_normalShape (name family : String) :
    BoundedWordCells.NormalShape (base name family) :=
  normalShape_of_valid _ (base_valid name family)


theorem perturbed_valid (name family : String) :
    GraphAcceptance.Valid (perturbed name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>", (11493332678871 : ℚ) / 3435973836800⟩,
      ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B3", (163208757253 : ℚ) / 171798691840⟩,
      ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B7", (11274289157 : ℚ) / 10737418240⟩,
      ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "I3", (469762057 : ℚ) / 268435456⟩,
      ⟨"<<Y:I0+I1+I2>+I2>", "B1", (3401614098457 : ℚ) / 3435973836800⟩,
      ⟨"<<Y:I0+I1+I2>+I2>", "B5", (231928234009 : ℚ) / 214748364800⟩,
      ⟨"<<Y:I0+I1+I2>+I2>", "I1", (11274289197 : ℚ) / 5368709120⟩,
      ⟨"B0", "I1", (7146825580569 : ℚ) / 6871947673600⟩,
      ⟨"B2", "I3", (326417514501 : ℚ) / 343597383680⟩,
      ⟨"B4", "I1", (94489280517 : ℚ) / 85899345920⟩,
      ⟨"B6", "I3", (108447924249 : ℚ) / 107374182400⟩,
      ⟨"I1", "I3", (2010044662953 : ℚ) / 3435973836800⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B3"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B7"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "I3"), ("<<Y:I0+I1+I2>+I2>", "B1"), ("<<Y:I0+I1+I2>+I2>", "B5"), ("<<Y:I0+I1+I2>+I2>", "I1"), ("B0", "I1"), ("B2", "I3"), ("B4", "I1"), ("B6", "I3"), ("I1", "I3")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B3"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B7"), ("<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "I3"), ("<<Y:I0+I1+I2>+I2>", "B1"), ("<<Y:I0+I1+I2>+I2>", "B5"), ("<<Y:I0+I1+I2>+I2>", "I1"), ("B0", "I1"), ("B2", "I3"), ("B4", "I1"), ("B6", "I3"), ("I1", "I3")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem perturbed_structuralB (name family : String) :
    GraphAcceptance.structuralB (perturbed name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (perturbed_valid name family)

theorem perturbed_normalShape (name family : String) :
    BoundedWordCells.NormalShape (perturbed name family) :=
  normalShape_of_valid _ (perturbed_valid name family)


/-- Sorting preserves length; the remaining kernel computation uses String
equality only, never the opaque lexical comparator of mergeSort. -/
theorem base_node_count (name family : String) :
    (GraphAcceptance.nodes (base name family)).length = 12 := by
  change ((["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>", "<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B3", "<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B7", "<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "I3", "<<Y:I0+I1+I2>+I2>", "B1", "<<Y:I0+I1+I2>+I2>", "B5", "<<Y:I0+I1+I2>+I2>", "I1", "B0", "I1", "B2", "I3", "B4", "I1", "B6", "I3", "I1", "I3"] : List String).dedup.mergeSort (· ≤ ·)).length = 12
  rw [List.length_mergeSort]
  decide +kernel

theorem perturbed_node_count (name family : String) :
    (GraphAcceptance.nodes (perturbed name family)).length = 12 := by
  change (GraphAcceptance.nodes (base name family)).length = 12
  exact base_node_count name family

theorem base_edge_count (name family : String) :
    (base name family).weighted_edges.length = 12 := rfl

theorem perturbed_edge_count (name family : String) :
    (perturbed name family).weighted_edges.length = 12 := rfl

end fiber_007


namespace fiber_008
open FrozenEndpointPairs.fiber_008

/-- The literal normalized row keys of this actual pair; weights are untouched. -/
theorem key_shape : ([("<I1+I2>", "<Y:<I1+I2>+I0+I3>"), ("<I1+I2>", "B1"), ("<I1+I2>", "B2"), ("<I1+I2>", "B4"), ("<Y:<I1+I2>+I0+I3>", "B3"), ("<Y:<I1+I2>+I0+I3>", "I0"), ("B0", "I0"), ("B4", "I0"), ("B5", "I0")] : List (String × String)).Nodup ∧
    ∀ p ∈ ([("<I1+I2>", "<Y:<I1+I2>+I0+I3>"), ("<I1+I2>", "B1"), ("<I1+I2>", "B2"), ("<I1+I2>", "B4"), ("<Y:<I1+I2>+I0+I3>", "B3"), ("<Y:<I1+I2>+I0+I3>", "I0"), ("B0", "I0"), ("B4", "I0"), ("B5", "I0")] : List (String × String)), p.1 < p.2 := by
  constructor
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact String.lt_iff_toList_lt.mpr (by decide +kernel)

theorem terminal_valid (name family : String) :
    TerminalValid (base name family) := by
  apply (SourceGraphDecoding.terminal_valid_iff _).mpr
  change (["B0", "B1", "B2", "B3", "B4", "B5"] : List String).Nodup ∧ (["B0", "B1", "B2", "B3", "B4", "B5"] : List String).Nodup ∧
    (["B0", "B1", "B2", "B3", "B4", "B5"] : List String).toFinset = (["B0", "B1", "B2", "B3", "B4", "B5"] : List String).toFinset ∧
    (["B0", "B1", "B2", "B3", "B4", "B5"] : List String).Nodup
  exact ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩


theorem base_valid (name family : String) :
    GraphAcceptance.Valid (base name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<I1+I2>", "<Y:<I1+I2>+I0+I3>", (19327353111 : ℚ) / 8589934592⟩,
      ⟨"<I1+I2>", "B1", (738734374937 : ℚ) / 858993459200⟩,
      ⟨"<I1+I2>", "B2", (438086664217 : ℚ) / 429496729600⟩,
      ⟨"<I1+I2>", "B4", (120259087113 : ℚ) / 214748364800⟩,
      ⟨"<Y:<I1+I2>+I0+I3>", "B3", (223338299417 : ℚ) / 214748364800⟩,
      ⟨"<Y:<I1+I2>+I0+I3>", "I0", (498216210511 : ℚ) / 214748364800⟩,
      ⟨"B0", "I0", (395136991237 : ℚ) / 343597383680⟩,
      ⟨"B4", "I0", (115964114217 : ℚ) / 214748364800⟩,
      ⟨"B5", "I0", (58518929433 : ℚ) / 53687091200⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<I1+I2>", "<Y:<I1+I2>+I0+I3>"), ("<I1+I2>", "B1"), ("<I1+I2>", "B2"), ("<I1+I2>", "B4"), ("<Y:<I1+I2>+I0+I3>", "B3"), ("<Y:<I1+I2>+I0+I3>", "I0"), ("B0", "I0"), ("B4", "I0"), ("B5", "I0")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<I1+I2>", "<Y:<I1+I2>+I0+I3>"), ("<I1+I2>", "B1"), ("<I1+I2>", "B2"), ("<I1+I2>", "B4"), ("<Y:<I1+I2>+I0+I3>", "B3"), ("<Y:<I1+I2>+I0+I3>", "I0"), ("B0", "I0"), ("B4", "I0"), ("B5", "I0")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem base_structuralB (name family : String) :
    GraphAcceptance.structuralB (base name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (base_valid name family)

theorem base_normalShape (name family : String) :
    BoundedWordCells.NormalShape (base name family) :=
  normalShape_of_valid _ (base_valid name family)


theorem perturbed_valid (name family : String) :
    GraphAcceptance.Valid (perturbed name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<I1+I2>", "<Y:<I1+I2>+I0+I3>", (16527034388583 : ℚ) / 6871947673600⟩,
      ⟨"<I1+I2>", "B1", (738734374937 : ℚ) / 858993459200⟩,
      ⟨"<I1+I2>", "B2", (438086664217 : ℚ) / 429496729600⟩,
      ⟨"<I1+I2>", "B4", (4913442687399 : ℚ) / 6871947673600⟩,
      ⟨"<Y:<I1+I2>+I0+I3>", "B3", (223338299417 : ℚ) / 214748364800⟩,
      ⟨"<Y:<I1+I2>+I0+I3>", "I0", (14877766836569 : ℚ) / 6871947673600⟩,
      ⟨"B0", "I0", (395136991237 : ℚ) / 343597383680⟩,
      ⟨"B4", "I0", (2645699755161 : ℚ) / 6871947673600⟩,
      ⟨"B5", "I0", (58518929433 : ℚ) / 53687091200⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<I1+I2>", "<Y:<I1+I2>+I0+I3>"), ("<I1+I2>", "B1"), ("<I1+I2>", "B2"), ("<I1+I2>", "B4"), ("<Y:<I1+I2>+I0+I3>", "B3"), ("<Y:<I1+I2>+I0+I3>", "I0"), ("B0", "I0"), ("B4", "I0"), ("B5", "I0")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<I1+I2>", "<Y:<I1+I2>+I0+I3>"), ("<I1+I2>", "B1"), ("<I1+I2>", "B2"), ("<I1+I2>", "B4"), ("<Y:<I1+I2>+I0+I3>", "B3"), ("<Y:<I1+I2>+I0+I3>", "I0"), ("B0", "I0"), ("B4", "I0"), ("B5", "I0")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem perturbed_structuralB (name family : String) :
    GraphAcceptance.structuralB (perturbed name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (perturbed_valid name family)

theorem perturbed_normalShape (name family : String) :
    BoundedWordCells.NormalShape (perturbed name family) :=
  normalShape_of_valid _ (perturbed_valid name family)


/-- Sorting preserves length; the remaining kernel computation uses String
equality only, never the opaque lexical comparator of mergeSort. -/
theorem base_node_count (name family : String) :
    (GraphAcceptance.nodes (base name family)).length = 9 := by
  change ((["B0", "B1", "B2", "B3", "B4", "B5", "<I1+I2>", "<Y:<I1+I2>+I0+I3>", "<I1+I2>", "B1", "<I1+I2>", "B2", "<I1+I2>", "B4", "<Y:<I1+I2>+I0+I3>", "B3", "<Y:<I1+I2>+I0+I3>", "I0", "B0", "I0", "B4", "I0", "B5", "I0"] : List String).dedup.mergeSort (· ≤ ·)).length = 9
  rw [List.length_mergeSort]
  decide +kernel

theorem perturbed_node_count (name family : String) :
    (GraphAcceptance.nodes (perturbed name family)).length = 9 := by
  change (GraphAcceptance.nodes (base name family)).length = 9
  exact base_node_count name family

theorem base_edge_count (name family : String) :
    (base name family).weighted_edges.length = 9 := rfl

theorem perturbed_edge_count (name family : String) :
    (perturbed name family).weighted_edges.length = 9 := rfl

end fiber_008


namespace fiber_009
open FrozenEndpointPairs.fiber_009

/-- The literal normalized row keys of this actual pair; weights are untouched. -/
theorem key_shape : ([("<I0+I4>", "<Y:<I0+I4>+I1+I2>"), ("<I0+I4>", "B2"), ("<I0+I4>", "B3"), ("<I0+I4>", "B4"), ("<Y:<I0+I4>+I1+I2>", "B1"), ("<Y:<I0+I4>+I1+I2>", "I1"), ("B0", "I1"), ("B2", "I1"), ("B5", "I1")] : List (String × String)).Nodup ∧
    ∀ p ∈ ([("<I0+I4>", "<Y:<I0+I4>+I1+I2>"), ("<I0+I4>", "B2"), ("<I0+I4>", "B3"), ("<I0+I4>", "B4"), ("<Y:<I0+I4>+I1+I2>", "B1"), ("<Y:<I0+I4>+I1+I2>", "I1"), ("B0", "I1"), ("B2", "I1"), ("B5", "I1")] : List (String × String)), p.1 < p.2 := by
  constructor
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact String.lt_iff_toList_lt.mpr (by decide +kernel)

theorem terminal_valid (name family : String) :
    TerminalValid (base name family) := by
  apply (SourceGraphDecoding.terminal_valid_iff _).mpr
  change (["B0", "B1", "B2", "B3", "B4", "B5"] : List String).Nodup ∧ (["B0", "B1", "B2", "B3", "B4", "B5"] : List String).Nodup ∧
    (["B0", "B1", "B2", "B3", "B4", "B5"] : List String).toFinset = (["B0", "B1", "B2", "B3", "B4", "B5"] : List String).toFinset ∧
    (["B0", "B1", "B2", "B3", "B4", "B5"] : List String).Nodup
  exact ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩


theorem base_valid (name family : String) :
    GraphAcceptance.Valid (base name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<I0+I4>", "<Y:<I0+I4>+I1+I2>", (2074469237543 : ℚ) / 858993459200⟩,
      ⟨"<I0+I4>", "B2", (390842018361 : ℚ) / 858993459200⟩,
      ⟨"<I0+I4>", "B3", (234075717657 : ℚ) / 214748364800⟩,
      ⟨"<I0+I4>", "B4", (117037858841 : ℚ) / 107374182400⟩,
      ⟨"<Y:<I0+I4>+I1+I2>", "B1", (807453851673 : ℚ) / 858993459200⟩,
      ⟨"<Y:<I0+I4>+I1+I2>", "I1", (90194314783 : ℚ) / 34359738368⟩,
      ⟨"B0", "I1", (1924145348633 : ℚ) / 1717986918400⟩,
      ⟨"B2", "I1", (356482291193 : ℚ) / 858993459200⟩,
      ⟨"B5", "I1", (59592671257 : ℚ) / 53687091200⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<I0+I4>", "<Y:<I0+I4>+I1+I2>"), ("<I0+I4>", "B2"), ("<I0+I4>", "B3"), ("<I0+I4>", "B4"), ("<Y:<I0+I4>+I1+I2>", "B1"), ("<Y:<I0+I4>+I1+I2>", "I1"), ("B0", "I1"), ("B2", "I1"), ("B5", "I1")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<I0+I4>", "<Y:<I0+I4>+I1+I2>"), ("<I0+I4>", "B2"), ("<I0+I4>", "B3"), ("<I0+I4>", "B4"), ("<Y:<I0+I4>+I1+I2>", "B1"), ("<Y:<I0+I4>+I1+I2>", "I1"), ("B0", "I1"), ("B2", "I1"), ("B5", "I1")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem base_structuralB (name family : String) :
    GraphAcceptance.structuralB (base name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (base_valid name family)

theorem base_normalShape (name family : String) :
    BoundedWordCells.NormalShape (base name family) :=
  normalShape_of_valid _ (base_valid name family)


theorem perturbed_valid (name family : String) :
    GraphAcceptance.Valid (perturbed name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<I0+I4>", "<Y:<I0+I4>+I1+I2>", (17987323393023 : ℚ) / 6871947673600⟩,
      ⟨"<I0+I4>", "B2", (4518305639567 : ℚ) / 6871947673600⟩,
      ⟨"<I0+I4>", "B3", (234075717657 : ℚ) / 214748364800⟩,
      ⟨"<I0+I4>", "B4", (117037858841 : ℚ) / 107374182400⟩,
      ⟨"<Y:<I0+I4>+I1+I2>", "B1", (807453851673 : ℚ) / 858993459200⟩,
      ⟨"<Y:<I0+I4>+I1+I2>", "I1", (16647293463921 : ℚ) / 6871947673600⟩,
      ⟨"B0", "I1", (1924145348633 : ℚ) / 1717986918400⟩,
      ⟨"B2", "I1", (292057767373 : ℚ) / 1374389534720⟩,
      ⟨"B5", "I1", (59592671257 : ℚ) / 53687091200⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<I0+I4>", "<Y:<I0+I4>+I1+I2>"), ("<I0+I4>", "B2"), ("<I0+I4>", "B3"), ("<I0+I4>", "B4"), ("<Y:<I0+I4>+I1+I2>", "B1"), ("<Y:<I0+I4>+I1+I2>", "I1"), ("B0", "I1"), ("B2", "I1"), ("B5", "I1")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<I0+I4>", "<Y:<I0+I4>+I1+I2>"), ("<I0+I4>", "B2"), ("<I0+I4>", "B3"), ("<I0+I4>", "B4"), ("<Y:<I0+I4>+I1+I2>", "B1"), ("<Y:<I0+I4>+I1+I2>", "I1"), ("B0", "I1"), ("B2", "I1"), ("B5", "I1")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem perturbed_structuralB (name family : String) :
    GraphAcceptance.structuralB (perturbed name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (perturbed_valid name family)

theorem perturbed_normalShape (name family : String) :
    BoundedWordCells.NormalShape (perturbed name family) :=
  normalShape_of_valid _ (perturbed_valid name family)


/-- Sorting preserves length; the remaining kernel computation uses String
equality only, never the opaque lexical comparator of mergeSort. -/
theorem base_node_count (name family : String) :
    (GraphAcceptance.nodes (base name family)).length = 9 := by
  change ((["B0", "B1", "B2", "B3", "B4", "B5", "<I0+I4>", "<Y:<I0+I4>+I1+I2>", "<I0+I4>", "B2", "<I0+I4>", "B3", "<I0+I4>", "B4", "<Y:<I0+I4>+I1+I2>", "B1", "<Y:<I0+I4>+I1+I2>", "I1", "B0", "I1", "B2", "I1", "B5", "I1"] : List String).dedup.mergeSort (· ≤ ·)).length = 9
  rw [List.length_mergeSort]
  decide +kernel

theorem perturbed_node_count (name family : String) :
    (GraphAcceptance.nodes (perturbed name family)).length = 9 := by
  change (GraphAcceptance.nodes (base name family)).length = 9
  exact base_node_count name family

theorem base_edge_count (name family : String) :
    (base name family).weighted_edges.length = 9 := rfl

theorem perturbed_edge_count (name family : String) :
    (perturbed name family).weighted_edges.length = 9 := rfl

end fiber_009


namespace fiber_010
open FrozenEndpointPairs.fiber_010

/-- The literal normalized row keys of this actual pair; weights are untouched. -/
theorem key_shape : ([("<<Y:<I0+I3>+I1+I2>+I2>", "<I0+I3>"), ("<<Y:<I0+I3>+I1+I2>+I2>", "B1"), ("<<Y:<I0+I3>+I1+I2>+I2>", "B6"), ("<<Y:<I0+I3>+I1+I2>+I2>", "I1"), ("<I0+I3>", "B2"), ("<I0+I3>", "B3"), ("<I0+I3>", "B4"), ("B0", "I1"), ("B3", "I1"), ("B5", "I1")] : List (String × String)).Nodup ∧
    ∀ p ∈ ([("<<Y:<I0+I3>+I1+I2>+I2>", "<I0+I3>"), ("<<Y:<I0+I3>+I1+I2>+I2>", "B1"), ("<<Y:<I0+I3>+I1+I2>+I2>", "B6"), ("<<Y:<I0+I3>+I1+I2>+I2>", "I1"), ("<I0+I3>", "B2"), ("<I0+I3>", "B3"), ("<I0+I3>", "B4"), ("B0", "I1"), ("B3", "I1"), ("B5", "I1")] : List (String × String)), p.1 < p.2 := by
  constructor
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact String.lt_iff_toList_lt.mpr (by decide +kernel)

theorem terminal_valid (name family : String) :
    TerminalValid (base name family) := by
  apply (SourceGraphDecoding.terminal_valid_iff _).mpr
  change (["B0", "B1", "B2", "B3", "B4", "B5", "B6"] : List String).Nodup ∧ (["B0", "B1", "B2", "B3", "B4", "B5", "B6"] : List String).Nodup ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6"] : List String).toFinset = (["B0", "B1", "B2", "B3", "B4", "B5", "B6"] : List String).toFinset ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6"] : List String).Nodup
  exact ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩


theorem base_valid (name family : String) :
    GraphAcceptance.Valid (base name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<<Y:<I0+I3>+I1+I2>+I2>", "<I0+I3>", (2065879297351 : ℚ) / 858993459200⟩,
      ⟨"<<Y:<I0+I3>+I1+I2>+I2>", "B1", (1958505087001 : ℚ) / 1717986918400⟩,
      ⟨"<<Y:<I0+I3>+I1+I2>+I2>", "B6", (47244640281 : ℚ) / 53687091200⟩,
      ⟨"<<Y:<I0+I3>+I1+I2>+I2>", "I1", (2203318256423 : ℚ) / 858993459200⟩,
      ⟨"<I0+I3>", "B2", (850403524633 : ℚ) / 858993459200⟩,
      ⟨"<I0+I3>", "B3", (373662143577 : ℚ) / 858993459200⟩,
      ⟨"<I0+I3>", "B4", (227633266713 : ℚ) / 214748364800⟩,
      ⟨"B0", "I1", (3573412790297 : ℚ) / 3435973836800⟩,
      ⟨"B3", "I1", (614180334553 : ℚ) / 858993459200⟩,
      ⟨"B5", "I1", (22548578309 : ℚ) / 21474836480⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<<Y:<I0+I3>+I1+I2>+I2>", "<I0+I3>"), ("<<Y:<I0+I3>+I1+I2>+I2>", "B1"), ("<<Y:<I0+I3>+I1+I2>+I2>", "B6"), ("<<Y:<I0+I3>+I1+I2>+I2>", "I1"), ("<I0+I3>", "B2"), ("<I0+I3>", "B3"), ("<I0+I3>", "B4"), ("B0", "I1"), ("B3", "I1"), ("B5", "I1")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<<Y:<I0+I3>+I1+I2>+I2>", "<I0+I3>"), ("<<Y:<I0+I3>+I1+I2>+I2>", "B1"), ("<<Y:<I0+I3>+I1+I2>+I2>", "B6"), ("<<Y:<I0+I3>+I1+I2>+I2>", "I1"), ("<I0+I3>", "B2"), ("<I0+I3>", "B3"), ("<I0+I3>", "B4"), ("B0", "I1"), ("B3", "I1"), ("B5", "I1")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem base_structuralB (name family : String) :
    GraphAcceptance.structuralB (base name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (base_valid name family)

theorem base_normalShape (name family : String) :
    BoundedWordCells.NormalShape (base name family) :=
  normalShape_of_valid _ (base_valid name family)


theorem perturbed_valid (name family : String) :
    GraphAcceptance.Valid (perturbed name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<<Y:<I0+I3>+I1+I2>+I2>", "<I0+I3>", (37142877801783 : ℚ) / 13743895347200⟩,
      ⟨"<<Y:<I0+I3>+I1+I2>+I2>", "B1", (1958505087001 : ℚ) / 1717986918400⟩,
      ⟨"<<Y:<I0+I3>+I1+I2>+I2>", "B6", (47244640281 : ℚ) / 53687091200⟩,
      ⟨"<<Y:<I0+I3>+I1+I2>+I2>", "I1", (31164283058601 : ℚ) / 13743895347200⟩,
      ⟨"<I0+I3>", "B2", (850403524633 : ℚ) / 858993459200⟩,
      ⟨"<I0+I3>", "B3", (10067403341399 : ℚ) / 13743895347200⟩,
      ⟨"<I0+I3>", "B4", (227633266713 : ℚ) / 214748364800⟩,
      ⟨"B0", "I1", (3573412790297 : ℚ) / 3435973836800⟩,
      ⟨"B3", "I1", (5738076308681 : ℚ) / 13743895347200⟩,
      ⟨"B5", "I1", (22548578309 : ℚ) / 21474836480⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<<Y:<I0+I3>+I1+I2>+I2>", "<I0+I3>"), ("<<Y:<I0+I3>+I1+I2>+I2>", "B1"), ("<<Y:<I0+I3>+I1+I2>+I2>", "B6"), ("<<Y:<I0+I3>+I1+I2>+I2>", "I1"), ("<I0+I3>", "B2"), ("<I0+I3>", "B3"), ("<I0+I3>", "B4"), ("B0", "I1"), ("B3", "I1"), ("B5", "I1")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<<Y:<I0+I3>+I1+I2>+I2>", "<I0+I3>"), ("<<Y:<I0+I3>+I1+I2>+I2>", "B1"), ("<<Y:<I0+I3>+I1+I2>+I2>", "B6"), ("<<Y:<I0+I3>+I1+I2>+I2>", "I1"), ("<I0+I3>", "B2"), ("<I0+I3>", "B3"), ("<I0+I3>", "B4"), ("B0", "I1"), ("B3", "I1"), ("B5", "I1")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem perturbed_structuralB (name family : String) :
    GraphAcceptance.structuralB (perturbed name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (perturbed_valid name family)

theorem perturbed_normalShape (name family : String) :
    BoundedWordCells.NormalShape (perturbed name family) :=
  normalShape_of_valid _ (perturbed_valid name family)


/-- Sorting preserves length; the remaining kernel computation uses String
equality only, never the opaque lexical comparator of mergeSort. -/
theorem base_node_count (name family : String) :
    (GraphAcceptance.nodes (base name family)).length = 10 := by
  change ((["B0", "B1", "B2", "B3", "B4", "B5", "B6", "<<Y:<I0+I3>+I1+I2>+I2>", "<I0+I3>", "<<Y:<I0+I3>+I1+I2>+I2>", "B1", "<<Y:<I0+I3>+I1+I2>+I2>", "B6", "<<Y:<I0+I3>+I1+I2>+I2>", "I1", "<I0+I3>", "B2", "<I0+I3>", "B3", "<I0+I3>", "B4", "B0", "I1", "B3", "I1", "B5", "I1"] : List String).dedup.mergeSort (· ≤ ·)).length = 10
  rw [List.length_mergeSort]
  decide +kernel

theorem perturbed_node_count (name family : String) :
    (GraphAcceptance.nodes (perturbed name family)).length = 10 := by
  change (GraphAcceptance.nodes (base name family)).length = 10
  exact base_node_count name family

theorem base_edge_count (name family : String) :
    (base name family).weighted_edges.length = 10 := rfl

theorem perturbed_edge_count (name family : String) :
    (perturbed name family).weighted_edges.length = 10 := rfl

end fiber_010


namespace fiber_011
open FrozenEndpointPairs.fiber_011

/-- The literal normalized row keys of this actual pair; weights are untouched. -/
theorem key_shape : ([("<Y:I0+I1+I3>", "B3"), ("<Y:I0+I1+I3>", "I0"), ("<Y:I0+I1+I3>", "I1"), ("B0", "I0"), ("B1", "I1"), ("B2", "I2"), ("B4", "I0"), ("B4", "I1"), ("B5", "I0"), ("B6", "I1"), ("B7", "I2"), ("I0", "I2"), ("I1", "I2")] : List (String × String)).Nodup ∧
    ∀ p ∈ ([("<Y:I0+I1+I3>", "B3"), ("<Y:I0+I1+I3>", "I0"), ("<Y:I0+I1+I3>", "I1"), ("B0", "I0"), ("B1", "I1"), ("B2", "I2"), ("B4", "I0"), ("B4", "I1"), ("B5", "I0"), ("B6", "I1"), ("B7", "I2"), ("I0", "I2"), ("I1", "I2")] : List (String × String)), p.1 < p.2 := by
  constructor
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact String.lt_iff_toList_lt.mpr (by decide +kernel)

theorem terminal_valid (name family : String) :
    TerminalValid (base name family) := by
  apply (SourceGraphDecoding.terminal_valid_iff _).mpr
  change (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧ (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset = (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup
  exact ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩


theorem base_valid (name family : String) :
    GraphAcceptance.Valid (base name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<Y:I0+I1+I3>", "B3", (34359738369 : ℚ) / 34359738368⟩,
      ⟨"<Y:I0+I1+I3>", "I0", (51539608191 : ℚ) / 34359738368⟩,
      ⟨"<Y:I0+I1+I3>", "I1", (1348619758119 : ℚ) / 858993459200⟩,
      ⟨"B0", "I0", (6047313952793 : ℚ) / 6871947673600⟩,
      ⟨"B1", "I1", (618475290629 : ℚ) / 687194767360⟩,
      ⟨"B2", "I2", (1855425871897 : ℚ) / 1717986918400⟩,
      ⟨"B4", "I0", (506806129753 : ℚ) / 858993459200⟩,
      ⟨"B4", "I1", (292057787353 : ℚ) / 858993459200⟩,
      ⟨"B5", "I0", (229780750361 : ℚ) / 214748364800⟩,
      ⟨"B6", "I1", (100931731481 : ℚ) / 107374182400⟩,
      ⟨"B7", "I2", (53150220313 : ℚ) / 53687091200⟩,
      ⟨"I0", "I2", (1073741825 : ℚ) / 1073741824⟩,
      ⟨"I1", "I2", (3489660953 : ℚ) / 3355443200⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<Y:I0+I1+I3>", "B3"), ("<Y:I0+I1+I3>", "I0"), ("<Y:I0+I1+I3>", "I1"), ("B0", "I0"), ("B1", "I1"), ("B2", "I2"), ("B4", "I0"), ("B4", "I1"), ("B5", "I0"), ("B6", "I1"), ("B7", "I2"), ("I0", "I2"), ("I1", "I2")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<Y:I0+I1+I3>", "B3"), ("<Y:I0+I1+I3>", "I0"), ("<Y:I0+I1+I3>", "I1"), ("B0", "I0"), ("B1", "I1"), ("B2", "I2"), ("B4", "I0"), ("B4", "I1"), ("B5", "I0"), ("B6", "I1"), ("B7", "I2"), ("I0", "I2"), ("I1", "I2")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem base_structuralB (name family : String) :
    GraphAcceptance.structuralB (base name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (base_valid name family)

theorem base_normalShape (name family : String) :
    BoundedWordCells.NormalShape (base name family) :=
  normalShape_of_valid _ (base_valid name family)


theorem perturbed_valid (name family : String) :
    GraphAcceptance.Valid (perturbed name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<Y:I0+I1+I3>", "B3", (34359738369 : ℚ) / 34359738368⟩,
      ⟨"<Y:I0+I1+I3>", "I0", (51539608191 : ℚ) / 34359738368⟩,
      ⟨"<Y:I0+I1+I3>", "I1", (1348619758119 : ℚ) / 858993459200⟩,
      ⟨"B0", "I0", (6047313952793 : ℚ) / 6871947673600⟩,
      ⟨"B1", "I1", (618475290629 : ℚ) / 687194767360⟩,
      ⟨"B2", "I2", (1855425871897 : ℚ) / 1717986918400⟩,
      ⟨"B4", "I0", (1649267432599 : ℚ) / 2748779069440⟩,
      ⟨"B4", "I1", (4535485510701 : ℚ) / 13743895347200⟩,
      ⟨"B5", "I0", (229780750361 : ℚ) / 214748364800⟩,
      ⟨"B6", "I1", (100931731481 : ℚ) / 107374182400⟩,
      ⟨"B7", "I2", (53150220313 : ℚ) / 53687091200⟩,
      ⟨"I0", "I2", (13881334446947 : ℚ) / 13743895347200⟩,
      ⟨"I1", "I2", (14156212176541 : ℚ) / 13743895347200⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<Y:I0+I1+I3>", "B3"), ("<Y:I0+I1+I3>", "I0"), ("<Y:I0+I1+I3>", "I1"), ("B0", "I0"), ("B1", "I1"), ("B2", "I2"), ("B4", "I0"), ("B4", "I1"), ("B5", "I0"), ("B6", "I1"), ("B7", "I2"), ("I0", "I2"), ("I1", "I2")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<Y:I0+I1+I3>", "B3"), ("<Y:I0+I1+I3>", "I0"), ("<Y:I0+I1+I3>", "I1"), ("B0", "I0"), ("B1", "I1"), ("B2", "I2"), ("B4", "I0"), ("B4", "I1"), ("B5", "I0"), ("B6", "I1"), ("B7", "I2"), ("I0", "I2"), ("I1", "I2")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem perturbed_structuralB (name family : String) :
    GraphAcceptance.structuralB (perturbed name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (perturbed_valid name family)

theorem perturbed_normalShape (name family : String) :
    BoundedWordCells.NormalShape (perturbed name family) :=
  normalShape_of_valid _ (perturbed_valid name family)


/-- Sorting preserves length; the remaining kernel computation uses String
equality only, never the opaque lexical comparator of mergeSort. -/
theorem base_node_count (name family : String) :
    (GraphAcceptance.nodes (base name family)).length = 12 := by
  change ((["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "<Y:I0+I1+I3>", "B3", "<Y:I0+I1+I3>", "I0", "<Y:I0+I1+I3>", "I1", "B0", "I0", "B1", "I1", "B2", "I2", "B4", "I0", "B4", "I1", "B5", "I0", "B6", "I1", "B7", "I2", "I0", "I2", "I1", "I2"] : List String).dedup.mergeSort (· ≤ ·)).length = 12
  rw [List.length_mergeSort]
  decide +kernel

theorem perturbed_node_count (name family : String) :
    (GraphAcceptance.nodes (perturbed name family)).length = 12 := by
  change (GraphAcceptance.nodes (base name family)).length = 12
  exact base_node_count name family

theorem base_edge_count (name family : String) :
    (base name family).weighted_edges.length = 13 := rfl

theorem perturbed_edge_count (name family : String) :
    (perturbed name family).weighted_edges.length = 13 := rfl

end fiber_011


namespace fiber_012
open FrozenEndpointPairs.fiber_012

/-- The literal normalized row keys of this actual pair; weights are untouched. -/
theorem key_shape : ([("<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B1"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B6"), ("<<Y:<I0+I4>+I1+I2>+I2>", "I1"), ("<I0+I4>", "B3"), ("<I0+I4>", "B4"), ("<I0+I4>", "I3"), ("B0", "I1"), ("B2", "I3"), ("B5", "I1"), ("B7", "I3"), ("I1", "I3")] : List (String × String)).Nodup ∧
    ∀ p ∈ ([("<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B1"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B6"), ("<<Y:<I0+I4>+I1+I2>+I2>", "I1"), ("<I0+I4>", "B3"), ("<I0+I4>", "B4"), ("<I0+I4>", "I3"), ("B0", "I1"), ("B2", "I3"), ("B5", "I1"), ("B7", "I3"), ("I1", "I3")] : List (String × String)), p.1 < p.2 := by
  constructor
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact String.lt_iff_toList_lt.mpr (by decide +kernel)

theorem terminal_valid (name family : String) :
    TerminalValid (base name family) := by
  apply (SourceGraphDecoding.terminal_valid_iff _).mpr
  change (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧ (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset = (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup
  exact ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩


theorem base_valid (name family : String) :
    GraphAcceptance.Valid (base name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>", (50197431097 : ℚ) / 26843545600⟩,
      ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "B1", (3126736191513 : ℚ) / 3435973836800⟩,
      ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "B6", (22548578309 : ℚ) / 21474836480⟩,
      ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "I1", (7079985277 : ℚ) / 3355443200⟩,
      ⟨"<I0+I4>", "B3", (910533066777 : ℚ) / 858993459200⟩,
      ⟨"<I0+I4>", "B4", (73014444037 : ℚ) / 85899345920⟩,
      ⟨"<I0+I4>", "I3", (12616466457 : ℚ) / 13421772800⟩,
      ⟨"B0", "I1", (6116033429529 : ℚ) / 6871947673600⟩,
      ⟨"B2", "I3", (1649267441689 : ℚ) / 1717986918400⟩,
      ⟨"B5", "I1", (227633266713 : ℚ) / 214748364800⟩,
      ⟨"B7", "I3", (55834574873 : ℚ) / 53687091200⟩,
      ⟨"I1", "I3", (1493172249 : ℚ) / 1677721600⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B1"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B6"), ("<<Y:<I0+I4>+I1+I2>+I2>", "I1"), ("<I0+I4>", "B3"), ("<I0+I4>", "B4"), ("<I0+I4>", "I3"), ("B0", "I1"), ("B2", "I3"), ("B5", "I1"), ("B7", "I3"), ("I1", "I3")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B1"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B6"), ("<<Y:<I0+I4>+I1+I2>+I2>", "I1"), ("<I0+I4>", "B3"), ("<I0+I4>", "B4"), ("<I0+I4>", "I3"), ("B0", "I1"), ("B2", "I3"), ("B5", "I1"), ("B7", "I3"), ("I1", "I3")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem base_structuralB (name family : String) :
    GraphAcceptance.structuralB (base name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (base_valid name family)

theorem base_normalShape (name family : String) :
    BoundedWordCells.NormalShape (base name family) :=
  normalShape_of_valid _ (base_valid name family)


theorem perturbed_valid (name family : String) :
    GraphAcceptance.Valid (perturbed name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>", (58617714858183 : ℚ) / 27487790694400⟩,
      ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "B1", (3126736191513 : ℚ) / 3435973836800⟩,
      ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "B6", (22548578309 : ℚ) / 21474836480⟩,
      ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "I1", (50783693974329 : ℚ) / 27487790694400⟩,
      ⟨"<I0+I4>", "B3", (910533066777 : ℚ) / 858993459200⟩,
      ⟨"<I0+I4>", "B4", (73014444037 : ℚ) / 85899345920⟩,
      ⟨"<I0+I4>", "I3", (33054068718791 : ℚ) / 27487790694400⟩,
      ⟨"B0", "I1", (6116033429529 : ℚ) / 6871947673600⟩,
      ⟨"B2", "I3", (1649267441689 : ℚ) / 1717986918400⟩,
      ⟨"B5", "I1", (227633266713 : ℚ) / 214748364800⟩,
      ⟨"B7", "I3", (55834574873 : ℚ) / 53687091200⟩,
      ⟨"I1", "I3", (17248588712761 : ℚ) / 27487790694400⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B1"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B6"), ("<<Y:<I0+I4>+I1+I2>+I2>", "I1"), ("<I0+I4>", "B3"), ("<I0+I4>", "B4"), ("<I0+I4>", "I3"), ("B0", "I1"), ("B2", "I3"), ("B5", "I1"), ("B7", "I3"), ("I1", "I3")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B1"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B6"), ("<<Y:<I0+I4>+I1+I2>+I2>", "I1"), ("<I0+I4>", "B3"), ("<I0+I4>", "B4"), ("<I0+I4>", "I3"), ("B0", "I1"), ("B2", "I3"), ("B5", "I1"), ("B7", "I3"), ("I1", "I3")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem perturbed_structuralB (name family : String) :
    GraphAcceptance.structuralB (perturbed name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (perturbed_valid name family)

theorem perturbed_normalShape (name family : String) :
    BoundedWordCells.NormalShape (perturbed name family) :=
  normalShape_of_valid _ (perturbed_valid name family)


/-- Sorting preserves length; the remaining kernel computation uses String
equality only, never the opaque lexical comparator of mergeSort. -/
theorem base_node_count (name family : String) :
    (GraphAcceptance.nodes (base name family)).length = 12 := by
  change ((["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>", "<<Y:<I0+I4>+I1+I2>+I2>", "B1", "<<Y:<I0+I4>+I1+I2>+I2>", "B6", "<<Y:<I0+I4>+I1+I2>+I2>", "I1", "<I0+I4>", "B3", "<I0+I4>", "B4", "<I0+I4>", "I3", "B0", "I1", "B2", "I3", "B5", "I1", "B7", "I3", "I1", "I3"] : List String).dedup.mergeSort (· ≤ ·)).length = 12
  rw [List.length_mergeSort]
  decide +kernel

theorem perturbed_node_count (name family : String) :
    (GraphAcceptance.nodes (perturbed name family)).length = 12 := by
  change (GraphAcceptance.nodes (base name family)).length = 12
  exact base_node_count name family

theorem base_edge_count (name family : String) :
    (base name family).weighted_edges.length = 12 := rfl

theorem perturbed_edge_count (name family : String) :
    (perturbed name family).weighted_edges.length = 12 := rfl

end fiber_012


namespace fiber_013
open FrozenEndpointPairs.fiber_013

/-- The literal normalized row keys of this actual pair; weights are untouched. -/
theorem key_shape : ([("<<Y:I0+I1+I3>+I3>", "B2"), ("<<Y:I0+I1+I3>+I3>", "B7"), ("<<Y:I0+I1+I3>+I3>", "I0"), ("<<Y:I0+I1+I3>+I3>", "I1"), ("B0", "I1"), ("B1", "I2"), ("B3", "I0"), ("B3", "I1"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("I0", "I2"), ("I1", "I2")] : List (String × String)).Nodup ∧
    ∀ p ∈ ([("<<Y:I0+I1+I3>+I3>", "B2"), ("<<Y:I0+I1+I3>+I3>", "B7"), ("<<Y:I0+I1+I3>+I3>", "I0"), ("<<Y:I0+I1+I3>+I3>", "I1"), ("B0", "I1"), ("B1", "I2"), ("B3", "I0"), ("B3", "I1"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("I0", "I2"), ("I1", "I2")] : List (String × String)), p.1 < p.2 := by
  constructor
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact String.lt_iff_toList_lt.mpr (by decide +kernel)

theorem terminal_valid (name family : String) :
    TerminalValid (base name family) := by
  apply (SourceGraphDecoding.terminal_valid_iff _).mpr
  change (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧ (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset = (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup
  exact ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩


theorem base_valid (name family : String) :
    GraphAcceptance.Valid (base name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<<Y:I0+I1+I3>+I3>", "B2", (1735166787609 : ℚ) / 1717986918400⟩,
      ⟨"<<Y:I0+I1+I3>+I3>", "B7", (50465865753 : ℚ) / 53687091200⟩,
      ⟨"<<Y:I0+I1+I3>+I3>", "I0", (2851858316519 : ℚ) / 1717986918400⟩,
      ⟨"<<Y:I0+I1+I3>+I3>", "I1", (2851858338919 : ℚ) / 1717986918400⟩,
      ⟨"B0", "I1", (6734508720153 : ℚ) / 6871947673600⟩,
      ⟨"B1", "I2", (3332894621721 : ℚ) / 3435973836800⟩,
      ⟨"B3", "I0", (704374614169 : ℚ) / 1717986918400⟩,
      ⟨"B3", "I1", (188978565509 : ℚ) / 343597383680⟩,
      ⟨"B4", "I0", (382252089369 : ℚ) / 429496729600⟩,
      ⟨"B5", "I1", (216895848473 : ℚ) / 214748364800⟩,
      ⟨"B6", "I2", (120259084313 : ℚ) / 107374182400⟩,
      ⟨"I0", "I2", (25232932889 : ℚ) / 26843545600⟩,
      ⟨"I1", "I2", (570425349 : ℚ) / 671088640⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<<Y:I0+I1+I3>+I3>", "B2"), ("<<Y:I0+I1+I3>+I3>", "B7"), ("<<Y:I0+I1+I3>+I3>", "I0"), ("<<Y:I0+I1+I3>+I3>", "I1"), ("B0", "I1"), ("B1", "I2"), ("B3", "I0"), ("B3", "I1"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("I0", "I2"), ("I1", "I2")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<<Y:I0+I1+I3>+I3>", "B2"), ("<<Y:I0+I1+I3>+I3>", "B7"), ("<<Y:I0+I1+I3>+I3>", "I0"), ("<<Y:I0+I1+I3>+I3>", "I1"), ("B0", "I1"), ("B1", "I2"), ("B3", "I0"), ("B3", "I1"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("I0", "I2"), ("I1", "I2")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem base_structuralB (name family : String) :
    GraphAcceptance.structuralB (base name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (base_valid name family)

theorem base_normalShape (name family : String) :
    BoundedWordCells.NormalShape (base name family) :=
  normalShape_of_valid _ (base_valid name family)


theorem perturbed_valid (name family : String) :
    GraphAcceptance.Valid (perturbed name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<<Y:I0+I1+I3>+I3>", "B2", (1735166787609 : ℚ) / 1717986918400⟩,
      ⟨"<<Y:I0+I1+I3>+I3>", "B7", (50465865753 : ℚ) / 53687091200⟩,
      ⟨"<<Y:I0+I1+I3>+I3>", "I0", (30167850900479 : ℚ) / 13743895347200⟩,
      ⟨"<<Y:I0+I1+I3>+I3>", "I1", (2851858338919 : ℚ) / 1717986918400⟩,
      ⟨"B0", "I1", (6734508720153 : ℚ) / 6871947673600⟩,
      ⟨"B1", "I2", (3332894621721 : ℚ) / 3435973836800⟩,
      ⟨"B3", "I0", (18622978195031 : ℚ) / 27487790694400⟩,
      ⟨"B3", "I1", (7765300872393 : ℚ) / 27487790694400⟩,
      ⟨"B4", "I0", (382252089369 : ℚ) / 429496729600⟩,
      ⟨"B5", "I1", (216895848473 : ℚ) / 214748364800⟩,
      ⟨"B6", "I2", (120259084313 : ℚ) / 107374182400⟩,
      ⟨"I0", "I2", (33191507646663 : ℚ) / 27487790694400⟩,
      ⟨"I1", "I2", (16011637926713 : ℚ) / 27487790694400⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<<Y:I0+I1+I3>+I3>", "B2"), ("<<Y:I0+I1+I3>+I3>", "B7"), ("<<Y:I0+I1+I3>+I3>", "I0"), ("<<Y:I0+I1+I3>+I3>", "I1"), ("B0", "I1"), ("B1", "I2"), ("B3", "I0"), ("B3", "I1"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("I0", "I2"), ("I1", "I2")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<<Y:I0+I1+I3>+I3>", "B2"), ("<<Y:I0+I1+I3>+I3>", "B7"), ("<<Y:I0+I1+I3>+I3>", "I0"), ("<<Y:I0+I1+I3>+I3>", "I1"), ("B0", "I1"), ("B1", "I2"), ("B3", "I0"), ("B3", "I1"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("I0", "I2"), ("I1", "I2")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem perturbed_structuralB (name family : String) :
    GraphAcceptance.structuralB (perturbed name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (perturbed_valid name family)

theorem perturbed_normalShape (name family : String) :
    BoundedWordCells.NormalShape (perturbed name family) :=
  normalShape_of_valid _ (perturbed_valid name family)


/-- Sorting preserves length; the remaining kernel computation uses String
equality only, never the opaque lexical comparator of mergeSort. -/
theorem base_node_count (name family : String) :
    (GraphAcceptance.nodes (base name family)).length = 12 := by
  change ((["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "<<Y:I0+I1+I3>+I3>", "B2", "<<Y:I0+I1+I3>+I3>", "B7", "<<Y:I0+I1+I3>+I3>", "I0", "<<Y:I0+I1+I3>+I3>", "I1", "B0", "I1", "B1", "I2", "B3", "I0", "B3", "I1", "B4", "I0", "B5", "I1", "B6", "I2", "I0", "I2", "I1", "I2"] : List String).dedup.mergeSort (· ≤ ·)).length = 12
  rw [List.length_mergeSort]
  decide +kernel

theorem perturbed_node_count (name family : String) :
    (GraphAcceptance.nodes (perturbed name family)).length = 12 := by
  change (GraphAcceptance.nodes (base name family)).length = 12
  exact base_node_count name family

theorem base_edge_count (name family : String) :
    (base name family).weighted_edges.length = 13 := rfl

theorem perturbed_edge_count (name family : String) :
    (perturbed name family).weighted_edges.length = 13 := rfl

end fiber_013


namespace fiber_014
open FrozenEndpointPairs.fiber_014

/-- The literal normalized row keys of this actual pair; weights are untouched. -/
theorem key_shape : ([("<<Y:I0+I1+I3>+I3>", "B2"), ("<<Y:I0+I1+I3>+I3>", "B7"), ("<<Y:I0+I1+I3>+I3>", "I0"), ("<<Y:I0+I1+I3>+I3>", "I1"), ("B0", "I1"), ("B1", "I2"), ("B3", "I0"), ("B3", "I1"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("I0", "I2"), ("I1", "I2")] : List (String × String)).Nodup ∧
    ∀ p ∈ ([("<<Y:I0+I1+I3>+I3>", "B2"), ("<<Y:I0+I1+I3>+I3>", "B7"), ("<<Y:I0+I1+I3>+I3>", "I0"), ("<<Y:I0+I1+I3>+I3>", "I1"), ("B0", "I1"), ("B1", "I2"), ("B3", "I0"), ("B3", "I1"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("I0", "I2"), ("I1", "I2")] : List (String × String)), p.1 < p.2 := by
  constructor
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact String.lt_iff_toList_lt.mpr (by decide +kernel)

theorem terminal_valid (name family : String) :
    TerminalValid (base name family) := by
  apply (SourceGraphDecoding.terminal_valid_iff _).mpr
  change (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧ (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset = (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup
  exact ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩


theorem base_valid (name family : String) :
    GraphAcceptance.Valid (base name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<<Y:I0+I1+I3>+I3>", "B2", (309237645317 : ℚ) / 343597383680⟩,
      ⟨"<<Y:I0+I1+I3>+I3>", "B7", (50465865753 : ℚ) / 53687091200⟩,
      ⟨"<<Y:I0+I1+I3>+I3>", "I0", (506806147323 : ℚ) / 343597383680⟩,
      ⟨"<<Y:I0+I1+I3>+I3>", "I1", (2654289843303 : ℚ) / 1717986918400⟩,
      ⟨"B0", "I1", (6665789243417 : ℚ) / 6871947673600⟩,
      ⟨"B1", "I2", (3470333575193 : ℚ) / 3435973836800⟩,
      ⟨"B3", "I0", (180388621957 : ℚ) / 343597383680⟩,
      ⟨"B3", "I1", (884763285401 : ℚ) / 1717986918400⟩,
      ⟨"B4", "I0", (459561500697 : ℚ) / 429496729600⟩,
      ⟨"B5", "I1", (242665652249 : ℚ) / 214748364800⟩,
      ⟨"B6", "I2", (121332826137 : ℚ) / 107374182400⟩,
      ⟨"I0", "I2", (24427626521 : ℚ) / 26843545600⟩,
      ⟨"I1", "I2", (637534213 : ℚ) / 671088640⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<<Y:I0+I1+I3>+I3>", "B2"), ("<<Y:I0+I1+I3>+I3>", "B7"), ("<<Y:I0+I1+I3>+I3>", "I0"), ("<<Y:I0+I1+I3>+I3>", "I1"), ("B0", "I1"), ("B1", "I2"), ("B3", "I0"), ("B3", "I1"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("I0", "I2"), ("I1", "I2")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<<Y:I0+I1+I3>+I3>", "B2"), ("<<Y:I0+I1+I3>+I3>", "B7"), ("<<Y:I0+I1+I3>+I3>", "I0"), ("<<Y:I0+I1+I3>+I3>", "I1"), ("B0", "I1"), ("B1", "I2"), ("B3", "I0"), ("B3", "I1"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("I0", "I2"), ("I1", "I2")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem base_structuralB (name family : String) :
    GraphAcceptance.structuralB (base name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (base_valid name family)

theorem base_normalShape (name family : String) :
    BoundedWordCells.NormalShape (base name family) :=
  normalShape_of_valid _ (base_valid name family)


theorem perturbed_valid (name family : String) :
    GraphAcceptance.Valid (perturbed name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<<Y:I0+I1+I3>+I3>", "B2", (309237645317 : ℚ) / 343597383680⟩,
      ⟨"<<Y:I0+I1+I3>+I3>", "B7", (50465865753 : ℚ) / 53687091200⟩,
      ⟨"<<Y:I0+I1+I3>+I3>", "I0", (26525718633471 : ℚ) / 13743895347200⟩,
      ⟨"<<Y:I0+I1+I3>+I3>", "I1", (2654289843303 : ℚ) / 1717986918400⟩,
      ⟨"B0", "I1", (6665789243417 : ℚ) / 6871947673600⟩,
      ⟨"B1", "I2", (3470333575193 : ℚ) / 3435973836800⟩,
      ⟨"B3", "I0", (20684562497111 : ℚ) / 27487790694400⟩,
      ⟨"B3", "I1", (1580547965173 : ℚ) / 5497558138880⟩,
      ⟨"B4", "I0", (459561500697 : ℚ) / 429496729600⟩,
      ⟨"B5", "I1", (242665652249 : ℚ) / 214748364800⟩,
      ⟨"B6", "I2", (121332826137 : ℚ) / 107374182400⟩,
      ⟨"I0", "I2", (6253472459611 : ℚ) / 5497558138880⟩,
      ⟨"I1", "I2", (19859928623929 : ℚ) / 27487790694400⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<<Y:I0+I1+I3>+I3>", "B2"), ("<<Y:I0+I1+I3>+I3>", "B7"), ("<<Y:I0+I1+I3>+I3>", "I0"), ("<<Y:I0+I1+I3>+I3>", "I1"), ("B0", "I1"), ("B1", "I2"), ("B3", "I0"), ("B3", "I1"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("I0", "I2"), ("I1", "I2")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<<Y:I0+I1+I3>+I3>", "B2"), ("<<Y:I0+I1+I3>+I3>", "B7"), ("<<Y:I0+I1+I3>+I3>", "I0"), ("<<Y:I0+I1+I3>+I3>", "I1"), ("B0", "I1"), ("B1", "I2"), ("B3", "I0"), ("B3", "I1"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("I0", "I2"), ("I1", "I2")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem perturbed_structuralB (name family : String) :
    GraphAcceptance.structuralB (perturbed name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (perturbed_valid name family)

theorem perturbed_normalShape (name family : String) :
    BoundedWordCells.NormalShape (perturbed name family) :=
  normalShape_of_valid _ (perturbed_valid name family)


/-- Sorting preserves length; the remaining kernel computation uses String
equality only, never the opaque lexical comparator of mergeSort. -/
theorem base_node_count (name family : String) :
    (GraphAcceptance.nodes (base name family)).length = 12 := by
  change ((["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "<<Y:I0+I1+I3>+I3>", "B2", "<<Y:I0+I1+I3>+I3>", "B7", "<<Y:I0+I1+I3>+I3>", "I0", "<<Y:I0+I1+I3>+I3>", "I1", "B0", "I1", "B1", "I2", "B3", "I0", "B3", "I1", "B4", "I0", "B5", "I1", "B6", "I2", "I0", "I2", "I1", "I2"] : List String).dedup.mergeSort (· ≤ ·)).length = 12
  rw [List.length_mergeSort]
  decide +kernel

theorem perturbed_node_count (name family : String) :
    (GraphAcceptance.nodes (perturbed name family)).length = 12 := by
  change (GraphAcceptance.nodes (base name family)).length = 12
  exact base_node_count name family

theorem base_edge_count (name family : String) :
    (base name family).weighted_edges.length = 13 := rfl

theorem perturbed_edge_count (name family : String) :
    (perturbed name family).weighted_edges.length = 13 := rfl

end fiber_014


namespace fiber_015
open FrozenEndpointPairs.fiber_015

/-- The literal normalized row keys of this actual pair; weights are untouched. -/
theorem key_shape : ([("<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B1"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B6"), ("<<Y:<I0+I4>+I1+I2>+I2>", "I1"), ("<I0+I4>", "B3"), ("<I0+I4>", "B4"), ("<I0+I4>", "I3"), ("B0", "I1"), ("B2", "I3"), ("B5", "I1"), ("B7", "I3"), ("I1", "I3")] : List (String × String)).Nodup ∧
    ∀ p ∈ ([("<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B1"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B6"), ("<<Y:<I0+I4>+I1+I2>+I2>", "I1"), ("<I0+I4>", "B3"), ("<I0+I4>", "B4"), ("<I0+I4>", "I3"), ("B0", "I1"), ("B2", "I3"), ("B5", "I1"), ("B7", "I3"), ("I1", "I3")] : List (String × String)), p.1 < p.2 := by
  constructor
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact String.lt_iff_toList_lt.mpr (by decide +kernel)

theorem terminal_valid (name family : String) :
    TerminalValid (base name family) := by
  apply (SourceGraphDecoding.terminal_valid_iff _).mpr
  change (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧ (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset = (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup
  exact ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩


theorem base_valid (name family : String) :
    GraphAcceptance.Valid (base name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>", (53150221113 : ℚ) / 26843545600⟩,
      ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "B1", (137438953473 : ℚ) / 137438953472⟩,
      ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "B6", (113816633369 : ℚ) / 107374182400⟩,
      ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "I1", (6777995389 : ℚ) / 3355443200⟩,
      ⟨"<I0+I4>", "B3", (764504178713 : ℚ) / 858993459200⟩,
      ⟨"<I0+I4>", "B4", (403726925849 : ℚ) / 429496729600⟩,
      ⟨"<I0+I4>", "I3", (12213813273 : ℚ) / 13421772800⟩,
      ⟨"B0", "I1", (7352984010777 : ℚ) / 6871947673600⟩,
      ⟨"B2", "I3", (1786706395161 : ℚ) / 1717986918400⟩,
      ⟨"B5", "I1", (8589934593 : ℚ) / 8589934592⟩,
      ⟨"B7", "I3", (47781511193 : ℚ) / 53687091200⟩,
      ⟨"I1", "I3", (385875973 : ℚ) / 335544320⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B1"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B6"), ("<<Y:<I0+I4>+I1+I2>+I2>", "I1"), ("<I0+I4>", "B3"), ("<I0+I4>", "B4"), ("<I0+I4>", "I3"), ("B0", "I1"), ("B2", "I3"), ("B5", "I1"), ("B7", "I3"), ("I1", "I3")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B1"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B6"), ("<<Y:<I0+I4>+I1+I2>+I2>", "I1"), ("<I0+I4>", "B3"), ("<I0+I4>", "B4"), ("<I0+I4>", "I3"), ("B0", "I1"), ("B2", "I3"), ("B5", "I1"), ("B7", "I3"), ("I1", "I3")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem base_structuralB (name family : String) :
    GraphAcceptance.structuralB (base name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (base_valid name family)

theorem base_normalShape (name family : String) :
    BoundedWordCells.NormalShape (base name family) :=
  normalShape_of_valid _ (base_valid name family)


theorem perturbed_valid (name family : String) :
    GraphAcceptance.Valid (perturbed name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>", (53150221113 : ℚ) / 26843545600⟩,
      ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "B1", (137438953473 : ℚ) / 137438953472⟩,
      ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "B6", (113816633369 : ℚ) / 107374182400⟩,
      ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "I1", (7164005605703 : ℚ) / 3435973836800⟩,
      ⟨"<I0+I4>", "B3", (764504178713 : ℚ) / 858993459200⟩,
      ⟨"<I0+I4>", "B4", (403726925849 : ℚ) / 429496729600⟩,
      ⟨"<I0+I4>", "I3", (2903397870521 : ℚ) / 3435973836800⟩,
      ⟨"B0", "I1", (7352984010777 : ℚ) / 6871947673600⟩,
      ⟨"B2", "I3", (1786706395161 : ℚ) / 1717986918400⟩,
      ⟨"B5", "I1", (8589934593 : ℚ) / 8589934592⟩,
      ⟨"B7", "I3", (47781511193 : ℚ) / 53687091200⟩,
      ⟨"I1", "I3", (385875973 : ℚ) / 335544320⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B1"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B6"), ("<<Y:<I0+I4>+I1+I2>+I2>", "I1"), ("<I0+I4>", "B3"), ("<I0+I4>", "B4"), ("<I0+I4>", "I3"), ("B0", "I1"), ("B2", "I3"), ("B5", "I1"), ("B7", "I3"), ("I1", "I3")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B1"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B6"), ("<<Y:<I0+I4>+I1+I2>+I2>", "I1"), ("<I0+I4>", "B3"), ("<I0+I4>", "B4"), ("<I0+I4>", "I3"), ("B0", "I1"), ("B2", "I3"), ("B5", "I1"), ("B7", "I3"), ("I1", "I3")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem perturbed_structuralB (name family : String) :
    GraphAcceptance.structuralB (perturbed name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (perturbed_valid name family)

theorem perturbed_normalShape (name family : String) :
    BoundedWordCells.NormalShape (perturbed name family) :=
  normalShape_of_valid _ (perturbed_valid name family)


/-- Sorting preserves length; the remaining kernel computation uses String
equality only, never the opaque lexical comparator of mergeSort. -/
theorem base_node_count (name family : String) :
    (GraphAcceptance.nodes (base name family)).length = 12 := by
  change ((["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>", "<<Y:<I0+I4>+I1+I2>+I2>", "B1", "<<Y:<I0+I4>+I1+I2>+I2>", "B6", "<<Y:<I0+I4>+I1+I2>+I2>", "I1", "<I0+I4>", "B3", "<I0+I4>", "B4", "<I0+I4>", "I3", "B0", "I1", "B2", "I3", "B5", "I1", "B7", "I3", "I1", "I3"] : List String).dedup.mergeSort (· ≤ ·)).length = 12
  rw [List.length_mergeSort]
  decide +kernel

theorem perturbed_node_count (name family : String) :
    (GraphAcceptance.nodes (perturbed name family)).length = 12 := by
  change (GraphAcceptance.nodes (base name family)).length = 12
  exact base_node_count name family

theorem base_edge_count (name family : String) :
    (base name family).weighted_edges.length = 12 := rfl

theorem perturbed_edge_count (name family : String) :
    (perturbed name family).weighted_edges.length = 12 := rfl

end fiber_015


namespace fiber_016
open FrozenEndpointPairs.fiber_016

/-- The literal normalized row keys of this actual pair; weights are untouched. -/
theorem key_shape : ([("<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B1"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B6"), ("<<Y:<I0+I4>+I1+I2>+I2>", "I1"), ("<I0+I4>", "B3"), ("<I0+I4>", "B4"), ("<I0+I4>", "I3"), ("B0", "I1"), ("B2", "I3"), ("B5", "I1"), ("B7", "I3"), ("I1", "I3")] : List (String × String)).Nodup ∧
    ∀ p ∈ ([("<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B1"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B6"), ("<<Y:<I0+I4>+I1+I2>+I2>", "I1"), ("<I0+I4>", "B3"), ("<I0+I4>", "B4"), ("<I0+I4>", "I3"), ("B0", "I1"), ("B2", "I3"), ("B5", "I1"), ("B7", "I3"), ("I1", "I3")] : List (String × String)), p.1 < p.2 := by
  constructor
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact String.lt_iff_toList_lt.mpr (by decide +kernel)

theorem terminal_valid (name family : String) :
    TerminalValid (base name family) := by
  apply (SourceGraphDecoding.terminal_valid_iff _).mpr
  change (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧ (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset = (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup
  exact ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩


theorem base_valid (name family : String) :
    GraphAcceptance.Valid (base name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>", (53150221113 : ℚ) / 26843545600⟩,
      ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "B1", (137438953473 : ℚ) / 137438953472⟩,
      ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "B6", (113816633369 : ℚ) / 107374182400⟩,
      ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "I1", (6777995389 : ℚ) / 3355443200⟩,
      ⟨"<I0+I4>", "B3", (764504178713 : ℚ) / 858993459200⟩,
      ⟨"<I0+I4>", "B4", (403726925849 : ℚ) / 429496729600⟩,
      ⟨"<I0+I4>", "I3", (12213813273 : ℚ) / 13421772800⟩,
      ⟨"B0", "I1", (7352984010777 : ℚ) / 6871947673600⟩,
      ⟨"B2", "I3", (1786706395161 : ℚ) / 1717986918400⟩,
      ⟨"B5", "I1", (8589934593 : ℚ) / 8589934592⟩,
      ⟨"B7", "I3", (47781511193 : ℚ) / 53687091200⟩,
      ⟨"I1", "I3", (385875973 : ℚ) / 335544320⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B1"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B6"), ("<<Y:<I0+I4>+I1+I2>+I2>", "I1"), ("<I0+I4>", "B3"), ("<I0+I4>", "B4"), ("<I0+I4>", "I3"), ("B0", "I1"), ("B2", "I3"), ("B5", "I1"), ("B7", "I3"), ("I1", "I3")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B1"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B6"), ("<<Y:<I0+I4>+I1+I2>+I2>", "I1"), ("<I0+I4>", "B3"), ("<I0+I4>", "B4"), ("<I0+I4>", "I3"), ("B0", "I1"), ("B2", "I3"), ("B5", "I1"), ("B7", "I3"), ("I1", "I3")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem base_structuralB (name family : String) :
    GraphAcceptance.structuralB (base name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (base_valid name family)

theorem base_normalShape (name family : String) :
    BoundedWordCells.NormalShape (base name family) :=
  normalShape_of_valid _ (base_valid name family)


theorem perturbed_valid (name family : String) :
    GraphAcceptance.Valid (perturbed name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>", (7026566629831 : ℚ) / 3435973836800⟩,
      ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "B1", (137438953473 : ℚ) / 137438953472⟩,
      ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "B6", (113816633369 : ℚ) / 107374182400⟩,
      ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "I1", (6777995389 : ℚ) / 3355443200⟩,
      ⟨"<I0+I4>", "B3", (764504178713 : ℚ) / 858993459200⟩,
      ⟨"<I0+I4>", "B4", (403726925849 : ℚ) / 429496729600⟩,
      ⟨"<I0+I4>", "I3", (12213813273 : ℚ) / 13421772800⟩,
      ⟨"B0", "I1", (7352984010777 : ℚ) / 6871947673600⟩,
      ⟨"B2", "I3", (1786706395161 : ℚ) / 1717986918400⟩,
      ⟨"B5", "I1", (8589934593 : ℚ) / 8589934592⟩,
      ⟨"B7", "I3", (47781511193 : ℚ) / 53687091200⟩,
      ⟨"I1", "I3", (3728031636153 : ℚ) / 3435973836800⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B1"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B6"), ("<<Y:<I0+I4>+I1+I2>+I2>", "I1"), ("<I0+I4>", "B3"), ("<I0+I4>", "B4"), ("<I0+I4>", "I3"), ("B0", "I1"), ("B2", "I3"), ("B5", "I1"), ("B7", "I3"), ("I1", "I3")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B1"), ("<<Y:<I0+I4>+I1+I2>+I2>", "B6"), ("<<Y:<I0+I4>+I1+I2>+I2>", "I1"), ("<I0+I4>", "B3"), ("<I0+I4>", "B4"), ("<I0+I4>", "I3"), ("B0", "I1"), ("B2", "I3"), ("B5", "I1"), ("B7", "I3"), ("I1", "I3")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem perturbed_structuralB (name family : String) :
    GraphAcceptance.structuralB (perturbed name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (perturbed_valid name family)

theorem perturbed_normalShape (name family : String) :
    BoundedWordCells.NormalShape (perturbed name family) :=
  normalShape_of_valid _ (perturbed_valid name family)


/-- Sorting preserves length; the remaining kernel computation uses String
equality only, never the opaque lexical comparator of mergeSort. -/
theorem base_node_count (name family : String) :
    (GraphAcceptance.nodes (base name family)).length = 12 := by
  change ((["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>", "<<Y:<I0+I4>+I1+I2>+I2>", "B1", "<<Y:<I0+I4>+I1+I2>+I2>", "B6", "<<Y:<I0+I4>+I1+I2>+I2>", "I1", "<I0+I4>", "B3", "<I0+I4>", "B4", "<I0+I4>", "I3", "B0", "I1", "B2", "I3", "B5", "I1", "B7", "I3", "I1", "I3"] : List String).dedup.mergeSort (· ≤ ·)).length = 12
  rw [List.length_mergeSort]
  decide +kernel

theorem perturbed_node_count (name family : String) :
    (GraphAcceptance.nodes (perturbed name family)).length = 12 := by
  change (GraphAcceptance.nodes (base name family)).length = 12
  exact base_node_count name family

theorem base_edge_count (name family : String) :
    (base name family).weighted_edges.length = 12 := rfl

theorem perturbed_edge_count (name family : String) :
    (perturbed name family).weighted_edges.length = 12 := rfl

end fiber_016


namespace fiber_017
open FrozenEndpointPairs.fiber_017

/-- The literal normalized row keys of this actual pair; weights are untouched. -/
theorem key_shape : ([("<<Y:I0+I1+I2>+I2>", "B1"), ("<<Y:I0+I1+I2>+I2>", "B6"), ("<<Y:I0+I1+I2>+I2>", "I0"), ("<<Y:I0+I1+I2>+I2>", "I1"), ("B0", "I1"), ("B2", "I3"), ("B3", "I0"), ("B3", "I1"), ("B4", "I0"), ("B5", "I1"), ("B7", "I3"), ("I0", "I3"), ("I1", "I3")] : List (String × String)).Nodup ∧
    ∀ p ∈ ([("<<Y:I0+I1+I2>+I2>", "B1"), ("<<Y:I0+I1+I2>+I2>", "B6"), ("<<Y:I0+I1+I2>+I2>", "I0"), ("<<Y:I0+I1+I2>+I2>", "I1"), ("B0", "I1"), ("B2", "I3"), ("B3", "I0"), ("B3", "I1"), ("B4", "I0"), ("B5", "I1"), ("B7", "I3"), ("I0", "I3"), ("I1", "I3")] : List (String × String)), p.1 < p.2 := by
  constructor
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact String.lt_iff_toList_lt.mpr (by decide +kernel)

theorem terminal_valid (name family : String) :
    TerminalValid (base name family) := by
  apply (SourceGraphDecoding.terminal_valid_iff _).mpr
  change (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧ (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset = (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup
  exact ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩


theorem base_valid (name family : String) :
    GraphAcceptance.Valid (base name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<<Y:I0+I1+I2>+I2>", "B1", (3745211482137 : ℚ) / 3435973836800⟩,
      ⟨"<<Y:I0+I1+I2>+I2>", "B6", (109521666073 : ℚ) / 107374182400⟩,
      ⟨"<<Y:I0+I1+I2>+I2>", "I0", (2903397922471 : ℚ) / 1717986918400⟩,
      ⟨"<<Y:I0+I1+I2>+I2>", "I1", (2800318718567 : ℚ) / 1717986918400⟩,
      ⟨"B0", "I1", (7421703487513 : ℚ) / 6871947673600⟩,
      ⟨"B2", "I3", (1786706395161 : ℚ) / 1717986918400⟩,
      ⟨"B3", "I0", (790273960089 : ℚ) / 1717986918400⟩,
      ⟨"B3", "I1", (893353219993 : ℚ) / 1717986918400⟩,
      ⟨"B4", "I0", (438086664217 : ℚ) / 429496729600⟩,
      ⟨"B5", "I1", (47244640261 : ℚ) / 42949672960⟩,
      ⟨"B7", "I3", (47244640281 : ℚ) / 53687091200⟩,
      ⟨"I0", "I3", (14629732377 : ℚ) / 13421772800⟩,
      ⟨"I1", "I3", (1560281113 : ℚ) / 1677721600⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<<Y:I0+I1+I2>+I2>", "B1"), ("<<Y:I0+I1+I2>+I2>", "B6"), ("<<Y:I0+I1+I2>+I2>", "I0"), ("<<Y:I0+I1+I2>+I2>", "I1"), ("B0", "I1"), ("B2", "I3"), ("B3", "I0"), ("B3", "I1"), ("B4", "I0"), ("B5", "I1"), ("B7", "I3"), ("I0", "I3"), ("I1", "I3")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<<Y:I0+I1+I2>+I2>", "B1"), ("<<Y:I0+I1+I2>+I2>", "B6"), ("<<Y:I0+I1+I2>+I2>", "I0"), ("<<Y:I0+I1+I2>+I2>", "I1"), ("B0", "I1"), ("B2", "I3"), ("B3", "I0"), ("B3", "I1"), ("B4", "I0"), ("B5", "I1"), ("B7", "I3"), ("I0", "I3"), ("I1", "I3")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem base_structuralB (name family : String) :
    GraphAcceptance.structuralB (base name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (base_valid name family)

theorem base_normalShape (name family : String) :
    BoundedWordCells.NormalShape (base name family) :=
  normalShape_of_valid _ (base_valid name family)


theorem perturbed_valid (name family : String) :
    GraphAcceptance.Valid (perturbed name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<<Y:I0+I1+I2>+I2>", "B1", (3745211482137 : ℚ) / 3435973836800⟩,
      ⟨"<<Y:I0+I1+I2>+I2>", "B6", (109521666073 : ℚ) / 107374182400⟩,
      ⟨"<<Y:I0+I1+I2>+I2>", "I0", (52639120023351 : ℚ) / 27487790694400⟩,
      ⟨"<<Y:I0+I1+I2>+I2>", "I1", (38620346233257 : ℚ) / 27487790694400⟩,
      ⟨"B0", "I1", (7421703487513 : ℚ) / 6871947673600⟩,
      ⟨"B2", "I3", (1786706395161 : ℚ) / 1717986918400⟩,
      ⟨"B3", "I0", (18829136625239 : ℚ) / 27487790694400⟩,
      ⟨"B3", "I1", (8108898256073 : ℚ) / 27487790694400⟩,
      ⟨"B4", "I0", (438086664217 : ℚ) / 429496729600⟩,
      ⟨"B5", "I1", (47244640261 : ℚ) / 42949672960⟩,
      ⟨"B7", "I3", (47244640281 : ℚ) / 53687091200⟩,
      ⟨"I0", "I3", (21165599217863 : ℚ) / 13743895347200⟩,
      ⟨"I1", "I3", (1560281113 : ℚ) / 1677721600⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<<Y:I0+I1+I2>+I2>", "B1"), ("<<Y:I0+I1+I2>+I2>", "B6"), ("<<Y:I0+I1+I2>+I2>", "I0"), ("<<Y:I0+I1+I2>+I2>", "I1"), ("B0", "I1"), ("B2", "I3"), ("B3", "I0"), ("B3", "I1"), ("B4", "I0"), ("B5", "I1"), ("B7", "I3"), ("I0", "I3"), ("I1", "I3")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<<Y:I0+I1+I2>+I2>", "B1"), ("<<Y:I0+I1+I2>+I2>", "B6"), ("<<Y:I0+I1+I2>+I2>", "I0"), ("<<Y:I0+I1+I2>+I2>", "I1"), ("B0", "I1"), ("B2", "I3"), ("B3", "I0"), ("B3", "I1"), ("B4", "I0"), ("B5", "I1"), ("B7", "I3"), ("I0", "I3"), ("I1", "I3")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem perturbed_structuralB (name family : String) :
    GraphAcceptance.structuralB (perturbed name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (perturbed_valid name family)

theorem perturbed_normalShape (name family : String) :
    BoundedWordCells.NormalShape (perturbed name family) :=
  normalShape_of_valid _ (perturbed_valid name family)


/-- Sorting preserves length; the remaining kernel computation uses String
equality only, never the opaque lexical comparator of mergeSort. -/
theorem base_node_count (name family : String) :
    (GraphAcceptance.nodes (base name family)).length = 12 := by
  change ((["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "<<Y:I0+I1+I2>+I2>", "B1", "<<Y:I0+I1+I2>+I2>", "B6", "<<Y:I0+I1+I2>+I2>", "I0", "<<Y:I0+I1+I2>+I2>", "I1", "B0", "I1", "B2", "I3", "B3", "I0", "B3", "I1", "B4", "I0", "B5", "I1", "B7", "I3", "I0", "I3", "I1", "I3"] : List String).dedup.mergeSort (· ≤ ·)).length = 12
  rw [List.length_mergeSort]
  decide +kernel

theorem perturbed_node_count (name family : String) :
    (GraphAcceptance.nodes (perturbed name family)).length = 12 := by
  change (GraphAcceptance.nodes (base name family)).length = 12
  exact base_node_count name family

theorem base_edge_count (name family : String) :
    (base name family).weighted_edges.length = 13 := rfl

theorem perturbed_edge_count (name family : String) :
    (perturbed name family).weighted_edges.length = 13 := rfl

end fiber_017


namespace fiber_018
open FrozenEndpointPairs.fiber_018

/-- The literal normalized row keys of this actual pair; weights are untouched. -/
theorem key_shape : ([("<<Y:I0+I1+I2>+I2>", "B1"), ("<<Y:I0+I1+I2>+I2>", "B6"), ("<<Y:I0+I1+I2>+I2>", "I0"), ("<<Y:I0+I1+I2>+I2>", "I1"), ("B0", "I1"), ("B2", "I3"), ("B3", "I0"), ("B3", "I1"), ("B4", "I0"), ("B5", "I1"), ("B7", "I3"), ("I0", "I3"), ("I1", "I3")] : List (String × String)).Nodup ∧
    ∀ p ∈ ([("<<Y:I0+I1+I2>+I2>", "B1"), ("<<Y:I0+I1+I2>+I2>", "B6"), ("<<Y:I0+I1+I2>+I2>", "I0"), ("<<Y:I0+I1+I2>+I2>", "I1"), ("B0", "I1"), ("B2", "I3"), ("B3", "I0"), ("B3", "I1"), ("B4", "I0"), ("B5", "I1"), ("B7", "I3"), ("I0", "I3"), ("I1", "I3")] : List (String × String)), p.1 < p.2 := by
  constructor
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact String.lt_iff_toList_lt.mpr (by decide +kernel)

theorem terminal_valid (name family : String) :
    TerminalValid (base name family) := by
  apply (SourceGraphDecoding.terminal_valid_iff _).mpr
  change (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧ (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset = (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup
  exact ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩


theorem base_valid (name family : String) :
    GraphAcceptance.Valid (base name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<<Y:I0+I1+I2>+I2>", "B1", (3745211482137 : ℚ) / 3435973836800⟩,
      ⟨"<<Y:I0+I1+I2>+I2>", "B6", (109521666073 : ℚ) / 107374182400⟩,
      ⟨"<<Y:I0+I1+I2>+I2>", "I0", (2903397922471 : ℚ) / 1717986918400⟩,
      ⟨"<<Y:I0+I1+I2>+I2>", "I1", (2800318718567 : ℚ) / 1717986918400⟩,
      ⟨"B0", "I1", (7421703487513 : ℚ) / 6871947673600⟩,
      ⟨"B2", "I3", (1786706395161 : ℚ) / 1717986918400⟩,
      ⟨"B3", "I0", (790273960089 : ℚ) / 1717986918400⟩,
      ⟨"B3", "I1", (893353219993 : ℚ) / 1717986918400⟩,
      ⟨"B4", "I0", (438086664217 : ℚ) / 429496729600⟩,
      ⟨"B5", "I1", (47244640261 : ℚ) / 42949672960⟩,
      ⟨"B7", "I3", (47244640281 : ℚ) / 53687091200⟩,
      ⟨"I0", "I3", (14629732377 : ℚ) / 13421772800⟩,
      ⟨"I1", "I3", (1560281113 : ℚ) / 1677721600⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<<Y:I0+I1+I2>+I2>", "B1"), ("<<Y:I0+I1+I2>+I2>", "B6"), ("<<Y:I0+I1+I2>+I2>", "I0"), ("<<Y:I0+I1+I2>+I2>", "I1"), ("B0", "I1"), ("B2", "I3"), ("B3", "I0"), ("B3", "I1"), ("B4", "I0"), ("B5", "I1"), ("B7", "I3"), ("I0", "I3"), ("I1", "I3")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<<Y:I0+I1+I2>+I2>", "B1"), ("<<Y:I0+I1+I2>+I2>", "B6"), ("<<Y:I0+I1+I2>+I2>", "I0"), ("<<Y:I0+I1+I2>+I2>", "I1"), ("B0", "I1"), ("B2", "I3"), ("B3", "I0"), ("B3", "I1"), ("B4", "I0"), ("B5", "I1"), ("B7", "I3"), ("I0", "I3"), ("I1", "I3")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem base_structuralB (name family : String) :
    GraphAcceptance.structuralB (base name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (base_valid name family)

theorem base_normalShape (name family : String) :
    BoundedWordCells.NormalShape (base name family) :=
  normalShape_of_valid _ (base_valid name family)


theorem perturbed_valid (name family : String) :
    GraphAcceptance.Valid (perturbed name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"<<Y:I0+I1+I2>+I2>", "B1", (3745211482137 : ℚ) / 3435973836800⟩,
      ⟨"<<Y:I0+I1+I2>+I2>", "B6", (109521666073 : ℚ) / 107374182400⟩,
      ⟨"<<Y:I0+I1+I2>+I2>", "I0", (12128987849329 : ℚ) / 6871947673600⟩,
      ⟨"<<Y:I0+I1+I2>+I2>", "I1", (11373073594083 : ℚ) / 6871947673600⟩,
      ⟨"B0", "I1", (7421703487513 : ℚ) / 6871947673600⟩,
      ⟨"B2", "I3", (1786706395161 : ℚ) / 1717986918400⟩,
      ⟨"B3", "I0", (3332894560171 : ℚ) / 6871947673600⟩,
      ⟨"B3", "I1", (3401614160157 : ℚ) / 6871947673600⟩,
      ⟨"B4", "I0", (438086664217 : ℚ) / 429496729600⟩,
      ⟨"B5", "I1", (47244640261 : ℚ) / 42949672960⟩,
      ⟨"B7", "I3", (47244640281 : ℚ) / 53687091200⟩,
      ⟨"I0", "I3", (14629732377 : ℚ) / 13421772800⟩,
      ⟨"I1", "I3", (3023656999609 : ℚ) / 3435973836800⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("<<Y:I0+I1+I2>+I2>", "B1"), ("<<Y:I0+I1+I2>+I2>", "B6"), ("<<Y:I0+I1+I2>+I2>", "I0"), ("<<Y:I0+I1+I2>+I2>", "I1"), ("B0", "I1"), ("B2", "I3"), ("B3", "I0"), ("B3", "I1"), ("B4", "I0"), ("B5", "I1"), ("B7", "I3"), ("I0", "I3"), ("I1", "I3")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("<<Y:I0+I1+I2>+I2>", "B1"), ("<<Y:I0+I1+I2>+I2>", "B6"), ("<<Y:I0+I1+I2>+I2>", "I0"), ("<<Y:I0+I1+I2>+I2>", "I1"), ("B0", "I1"), ("B2", "I3"), ("B3", "I0"), ("B3", "I1"), ("B4", "I0"), ("B5", "I1"), ("B7", "I3"), ("I0", "I3"), ("I1", "I3")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem perturbed_structuralB (name family : String) :
    GraphAcceptance.structuralB (perturbed name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (perturbed_valid name family)

theorem perturbed_normalShape (name family : String) :
    BoundedWordCells.NormalShape (perturbed name family) :=
  normalShape_of_valid _ (perturbed_valid name family)


/-- Sorting preserves length; the remaining kernel computation uses String
equality only, never the opaque lexical comparator of mergeSort. -/
theorem base_node_count (name family : String) :
    (GraphAcceptance.nodes (base name family)).length = 12 := by
  change ((["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "<<Y:I0+I1+I2>+I2>", "B1", "<<Y:I0+I1+I2>+I2>", "B6", "<<Y:I0+I1+I2>+I2>", "I0", "<<Y:I0+I1+I2>+I2>", "I1", "B0", "I1", "B2", "I3", "B3", "I0", "B3", "I1", "B4", "I0", "B5", "I1", "B7", "I3", "I0", "I3", "I1", "I3"] : List String).dedup.mergeSort (· ≤ ·)).length = 12
  rw [List.length_mergeSort]
  decide +kernel

theorem perturbed_node_count (name family : String) :
    (GraphAcceptance.nodes (perturbed name family)).length = 12 := by
  change (GraphAcceptance.nodes (base name family)).length = 12
  exact base_node_count name family

theorem base_edge_count (name family : String) :
    (base name family).weighted_edges.length = 13 := rfl

theorem perturbed_edge_count (name family : String) :
    (perturbed name family).weighted_edges.length = 13 := rfl

end fiber_018


namespace fiber_019
open FrozenEndpointPairs.fiber_019

/-- The literal normalized row keys of this actual pair; weights are untouched. -/
theorem key_shape : ([("B0", "I1"), ("B1", "I2"), ("B2", "I3"), ("B3", "I4"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("B7", "I3"), ("I0", "I2"), ("I0", "I3"), ("I0", "I4"), ("I1", "I2"), ("I1", "I3"), ("I1", "I4")] : List (String × String)).Nodup ∧
    ∀ p ∈ ([("B0", "I1"), ("B1", "I2"), ("B2", "I3"), ("B3", "I4"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("B7", "I3"), ("I0", "I2"), ("I0", "I3"), ("I0", "I4"), ("I1", "I2"), ("I1", "I3"), ("I1", "I4")] : List (String × String)), p.1 < p.2 := by
  constructor
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact String.lt_iff_toList_lt.mpr (by decide +kernel)

theorem terminal_valid (name family : String) :
    TerminalValid (base name family) := by
  apply (SourceGraphDecoding.terminal_valid_iff _).mpr
  change (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧ (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset = (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).toFinset ∧
    (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"] : List String).Nodup
  exact ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩


theorem base_valid (name family : String) :
    GraphAcceptance.Valid (base name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"B0", "I1", (7490422964249 : ℚ) / 6871947673600⟩,
      ⟨"B1", "I2", (755914244101 : ℚ) / 687194767360⟩,
      ⟨"B2", "I3", (1666447310873 : ℚ) / 1717986918400⟩,
      ⟨"B3", "I4", (910533066777 : ℚ) / 858993459200⟩,
      ⟨"B4", "I0", (416611827737 : ℚ) / 429496729600⟩,
      ⟨"B5", "I1", (199715979289 : ℚ) / 214748364800⟩,
      ⟨"B6", "I2", (22548578309 : ℚ) / 21474836480⟩,
      ⟨"B7", "I3", (46707769369 : ℚ) / 53687091200⟩,
      ⟨"I0", "I2", (28722593817 : ℚ) / 26843545600⟩,
      ⟨"I0", "I3", (11945377817 : ℚ) / 13421772800⟩,
      ⟨"I0", "I4", (1543503877 : ℚ) / 1342177280⟩,
      ⟨"I1", "I2", (570425349 : ℚ) / 671088640⟩,
      ⟨"I1", "I3", (1476395033 : ℚ) / 1677721600⟩,
      ⟨"I1", "I4", (889192473 : ℚ) / 838860800⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("B0", "I1"), ("B1", "I2"), ("B2", "I3"), ("B3", "I4"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("B7", "I3"), ("I0", "I2"), ("I0", "I3"), ("I0", "I4"), ("I1", "I2"), ("I1", "I3"), ("I1", "I4")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("B0", "I1"), ("B1", "I2"), ("B2", "I3"), ("B3", "I4"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("B7", "I3"), ("I0", "I2"), ("I0", "I3"), ("I0", "I4"), ("I1", "I2"), ("I1", "I3"), ("I1", "I4")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem base_structuralB (name family : String) :
    GraphAcceptance.structuralB (base name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (base_valid name family)

theorem base_normalShape (name family : String) :
    BoundedWordCells.NormalShape (base name family) :=
  normalShape_of_valid _ (base_valid name family)


theorem perturbed_valid (name family : String) :
    GraphAcceptance.Valid (perturbed name family) := by
  apply valid_of_terminal_positive_keys
  · change TerminalValid (base name family)
    exact terminal_valid name family
  · intro r hr
    change r ∈ [
      ⟨"B0", "I1", (7490422964249 : ℚ) / 6871947673600⟩,
      ⟨"B1", "I2", (755914244101 : ℚ) / 687194767360⟩,
      ⟨"B2", "I3", (1666447310873 : ℚ) / 1717986918400⟩,
      ⟨"B3", "I4", (910533066777 : ℚ) / 858993459200⟩,
      ⟨"B4", "I0", (416611827737 : ℚ) / 429496729600⟩,
      ⟨"B5", "I1", (199715979289 : ℚ) / 214748364800⟩,
      ⟨"B6", "I2", (22548578309 : ℚ) / 21474836480⟩,
      ⟨"B7", "I3", (46707769369 : ℚ) / 53687091200⟩,
      ⟨"I0", "I2", (6940667226971 : ℚ) / 5497558138880⟩,
      ⟨"I0", "I3", (29755533835463 : ℚ) / 27487790694400⟩,
      ⟨"I0", "I4", (21096879766727 : ℚ) / 13743895347200⟩,
      ⟨"I1", "I2", (18073222228793 : ℚ) / 27487790694400⟩,
      ⟨"I1", "I3", (755914246177 : ℚ) / 1099511627776⟩,
      ⟨"I1", "I4", (889192473 : ℚ) / 838860800⟩] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change ([("B0", "I1"), ("B1", "I2"), ("B2", "I3"), ("B3", "I4"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("B7", "I3"), ("I0", "I2"), ("I0", "I3"), ("I0", "I4"), ("I1", "I2"), ("I1", "I3"), ("I1", "I4")] : List (String × String)).Nodup
    exact key_shape.1
  · change ∀ p ∈ ([("B0", "I1"), ("B1", "I2"), ("B2", "I3"), ("B3", "I4"), ("B4", "I0"), ("B5", "I1"), ("B6", "I2"), ("B7", "I3"), ("I0", "I2"), ("I0", "I3"), ("I0", "I4"), ("I1", "I2"), ("I1", "I3"), ("I1", "I4")] : List (String × String)), p.1 < p.2
    exact key_shape.2
  · exact List.cons_ne_nil _ _

theorem perturbed_structuralB (name family : String) :
    GraphAcceptance.structuralB (perturbed name family) = true :=
  (GraphAcceptance.structuralB_iff _).mpr (perturbed_valid name family)

theorem perturbed_normalShape (name family : String) :
    BoundedWordCells.NormalShape (perturbed name family) :=
  normalShape_of_valid _ (perturbed_valid name family)


/-- Sorting preserves length; the remaining kernel computation uses String
equality only, never the opaque lexical comparator of mergeSort. -/
theorem base_node_count (name family : String) :
    (GraphAcceptance.nodes (base name family)).length = 13 := by
  change ((["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "B0", "I1", "B1", "I2", "B2", "I3", "B3", "I4", "B4", "I0", "B5", "I1", "B6", "I2", "B7", "I3", "I0", "I2", "I0", "I3", "I0", "I4", "I1", "I2", "I1", "I3", "I1", "I4"] : List String).dedup.mergeSort (· ≤ ·)).length = 13
  rw [List.length_mergeSort]
  decide +kernel

theorem perturbed_node_count (name family : String) :
    (GraphAcceptance.nodes (perturbed name family)).length = 13 := by
  change (GraphAcceptance.nodes (base name family)).length = 13
  exact base_node_count name family

theorem base_edge_count (name family : String) :
    (base name family).weighted_edges.length = 14 := rfl

theorem perturbed_edge_count (name family : String) :
    (perturbed name family).weighted_edges.length = 14 := rfl

end fiber_019


end SixBirdsQGGR.Moves.FrozenEndpointDomain
