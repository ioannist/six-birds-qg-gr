import SixBirdsQGGR.Moves.TerminalFixedWeightedKey
import Mathlib.Tactic.NormNum

/-!
P4565: SOURCE ONLY. Not compiled, qualified, axiom-audited, or accepted.

Original milestone: T7.RUNS. This packet supplies only actual endpoint data and
direct terminal-fixed weighted nonisomorphism candidates for all 19 frozen pairs.
It does not certify a bounded search, graph legality, caps, or any positive-depth
separation. It does not complete T7.RUNS or unrestricted P1.

Carrier: SourceGraphDecoding.Data, with arbitrary old String node names and exact
rational edge occurrences. Ordered boundary labels, reduced boundary-map rows,
and raw edge occurrence order are copied literally from the verified P4560 JSON.
Each endpoint constructor takes arbitrary name/family Strings: those metadata are
not supplied by the JSON and are not invariants of WeightedIso. No node renaming,
edge deduplication, boundary-map reconstruction, or row sorting occurs here.

Comparison: TerminalFixedWeightedKey.WeightedIso / weightedIsoB. The raw weight
list is a necessary invariant only. Protocol alphabet: no move is performed;
these are direct endpoint comparisons. Region/tangent family: not used. The
generic theorem assumes only an inhabitant of WeightedIso, with no positivity,
canonicality, graph legality, finiteness cap, cut, or fingerprint hypotheses.

Data provenance and the external-to-Lean representation mapping are recorded in
PROVENANCE.json and HANDOFF.md. This file is emitted by this packet's GENERATE.py.
-/
namespace SixBirdsQGGR.Moves.FrozenEndpointPairs
open SixBirdsQGGR.Moves.SourceGraphDecoding
open SixBirdsQGGR.Moves.TerminalFixedWeightedKey

/-- Raw occurrence weights, preserving repetitions and the source row order. -/
def weights (g : Data) : List ℚ := g.weighted_edges.map Row.weight

/-- ANY weighted terminal-fixed isomorphism preserves the full weight multiset.
No claim about node labels, metadata, row order, or cut fingerprints is assumed. -/
theorem weightedIso_weights_perm {g h : Data} (i : WeightedIso g h) :
    (weights g).Perm (weights h) := by
  simpa only [weights, mapRows, rows, List.map_map, mapRow, normRow,
    Function.comp_def] using i.edge_rows.map Row.weight

theorem no_weightedIso_of_absent_present {g h : Data} (w : ℚ)
    (hg : w ∉ weights g) (hh : w ∈ weights h) :
    ¬ Nonempty (WeightedIso g h) := by
  rintro ⟨i⟩
  exact hg ((weightedIso_weights_perm i).symm.subset hh)

theorem no_weightedIso_of_present_absent {g h : Data} (w : ℚ)
    (hg : w ∈ weights g) (hh : w ∉ weights h) :
    ¬ Nonempty (WeightedIso g h) := by
  rintro ⟨i⟩
  exact hh ((weightedIso_weights_perm i).subset hg)

/-- Use the checked checker equivalence; do not evaluate its node permutations. -/
theorem weightedIsoB_false_of_no_iso {g h : Data}
    (hn : ¬ Nonempty (WeightedIso g h)) : weightedIsoB g h = false := by
  cases hb : weightedIsoB g h with
  | false => rfl
  | true => exact False.elim (hn ((weightedIsoB_iff g h).mp hb))


/-! fiber_001: wheel_W4__b8__leaf_offset0, seed 47, basis 0.
Source V=12, E=14; these counts are provenance, not legal/cap proofs.
Witness multiplicity: base 0, perturbed 1.
-/
namespace fiber_001

def base (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I2", "I3", (176160773 : ℚ) / 167772160⟩]

def perturbed (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I2", "I3", (176160773 : ℚ) / 167772160⟩]


def witness : ℚ := (4329327005993 : ℚ) / 6871947673600

theorem witness_mem_perturbed (name family : String) :
    witness ∈ weights (perturbed name family) := by
  norm_num [witness, weights, perturbed]

theorem witness_not_mem_base (name family : String) :
    witness ∉ weights (base name family) := by
  norm_num [witness, weights, base]

/-- Direct nonisomorphism, universally over independently chosen endpoint metadata. -/
theorem no_weightedIso (baseName baseFamily targetName targetFamily : String) :
    ¬ Nonempty (WeightedIso (base baseName baseFamily)
      (perturbed targetName targetFamily)) := by
  exact no_weightedIso_of_absent_present witness
    (witness_not_mem_base baseName baseFamily) (witness_mem_perturbed targetName targetFamily)

theorem weightedIsoB_false (baseName baseFamily targetName targetFamily : String) :
    weightedIsoB (base baseName baseFamily) (perturbed targetName targetFamily) = false := by
  exact weightedIsoB_false_of_no_iso
    (no_weightedIso baseName baseFamily targetName targetFamily)

end fiber_001


/-! fiber_002: wheel_W4__b8__leaf_offset0, seed 47, basis 1.
Source V=12, E=14; these counts are provenance, not legal/cap proofs.
Witness multiplicity: base 0, perturbed 1.
-/
namespace fiber_002

def base (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I2", "I3", (176160773 : ℚ) / 167772160⟩]

def perturbed (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I2", "I3", (176160773 : ℚ) / 167772160⟩]


def witness : ℚ := (1047972004649 : ℚ) / 1717986918400

theorem witness_mem_perturbed (name family : String) :
    witness ∈ weights (perturbed name family) := by
  norm_num [witness, weights, perturbed]

theorem witness_not_mem_base (name family : String) :
    witness ∉ weights (base name family) := by
  norm_num [witness, weights, base]

/-- Direct nonisomorphism, universally over independently chosen endpoint metadata. -/
theorem no_weightedIso (baseName baseFamily targetName targetFamily : String) :
    ¬ Nonempty (WeightedIso (base baseName baseFamily)
      (perturbed targetName targetFamily)) := by
  exact no_weightedIso_of_absent_present witness
    (witness_not_mem_base baseName baseFamily) (witness_mem_perturbed targetName targetFamily)

theorem weightedIsoB_false (baseName baseFamily targetName targetFamily : String) :
    weightedIsoB (base baseName baseFamily) (perturbed targetName targetFamily) = false := by
  exact weightedIsoB_false_of_no_iso
    (no_weightedIso baseName baseFamily targetName targetFamily)

end fiber_002


/-! fiber_003: wheel_W4__b8__leaf_offset0, seed 47, basis 2.
Source V=12, E=14; these counts are provenance, not legal/cap proofs.
Witness multiplicity: base 0, perturbed 1.
-/
namespace fiber_003

def base (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I2", "I3", (176160773 : ℚ) / 167772160⟩]

def perturbed (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I2", "I3", (1065151899433 : ℚ) / 1717986918400⟩]


def witness : ℚ := (1065151899433 : ℚ) / 1717986918400

theorem witness_mem_perturbed (name family : String) :
    witness ∈ weights (perturbed name family) := by
  norm_num [witness, weights, perturbed]

theorem witness_not_mem_base (name family : String) :
    witness ∉ weights (base name family) := by
  norm_num [witness, weights, base]

/-- Direct nonisomorphism, universally over independently chosen endpoint metadata. -/
theorem no_weightedIso (baseName baseFamily targetName targetFamily : String) :
    ¬ Nonempty (WeightedIso (base baseName baseFamily)
      (perturbed targetName targetFamily)) := by
  exact no_weightedIso_of_absent_present witness
    (witness_not_mem_base baseName baseFamily) (witness_mem_perturbed targetName targetFamily)

theorem weightedIsoB_false (baseName baseFamily targetName targetFamily : String) :
    weightedIsoB (base baseName baseFamily) (perturbed targetName targetFamily) = false := by
  exact weightedIsoB_false_of_no_iso
    (no_weightedIso baseName baseFamily targetName targetFamily)

end fiber_003


/-! fiber_004: wheel_W4__b8__leaf_offset1, seed 17, basis 0.
Source V=12, E=12; these counts are provenance, not legal/cap proofs.
Witness multiplicity: base 0, perturbed 1.
-/
namespace fiber_004

def base (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I2", "I3", (788529177 : ℚ) / 838860800⟩]

def perturbed (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I2", "I3", (788529177 : ℚ) / 838860800⟩]


def witness : ℚ := (2130303764821 : ℚ) / 1374389534720

theorem witness_mem_perturbed (name family : String) :
    witness ∈ weights (perturbed name family) := by
  norm_num [witness, weights, perturbed]

theorem witness_not_mem_base (name family : String) :
    witness ∉ weights (base name family) := by
  norm_num [witness, weights, base]

/-- Direct nonisomorphism, universally over independently chosen endpoint metadata. -/
theorem no_weightedIso (baseName baseFamily targetName targetFamily : String) :
    ¬ Nonempty (WeightedIso (base baseName baseFamily)
      (perturbed targetName targetFamily)) := by
  exact no_weightedIso_of_absent_present witness
    (witness_not_mem_base baseName baseFamily) (witness_mem_perturbed targetName targetFamily)

theorem weightedIsoB_false (baseName baseFamily targetName targetFamily : String) :
    weightedIsoB (base baseName baseFamily) (perturbed targetName targetFamily) = false := by
  exact weightedIsoB_false_of_no_iso
    (no_weightedIso baseName baseFamily targetName targetFamily)

end fiber_004


/-! fiber_005: wheel_W4__b8__leaf_offset1, seed 17, basis 1.
Source V=12, E=12; these counts are provenance, not legal/cap proofs.
Witness multiplicity: base 0, perturbed 1.
-/
namespace fiber_005

def base (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I2", "I3", (788529177 : ℚ) / 838860800⟩]

def perturbed (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I2", "I3", (137438956305 : ℚ) / 274877906944⟩]


def witness : ℚ := (137438956305 : ℚ) / 274877906944

theorem witness_mem_perturbed (name family : String) :
    witness ∈ weights (perturbed name family) := by
  norm_num [witness, weights, perturbed]

theorem witness_not_mem_base (name family : String) :
    witness ∉ weights (base name family) := by
  norm_num [witness, weights, base]

/-- Direct nonisomorphism, universally over independently chosen endpoint metadata. -/
theorem no_weightedIso (baseName baseFamily targetName targetFamily : String) :
    ¬ Nonempty (WeightedIso (base baseName baseFamily)
      (perturbed targetName targetFamily)) := by
  exact no_weightedIso_of_absent_present witness
    (witness_not_mem_base baseName baseFamily) (witness_mem_perturbed targetName targetFamily)

theorem weightedIsoB_false (baseName baseFamily targetName targetFamily : String) :
    weightedIsoB (base baseName baseFamily) (perturbed targetName targetFamily) = false := by
  exact weightedIsoB_false_of_no_iso
    (no_weightedIso baseName baseFamily targetName targetFamily)

end fiber_005


/-! fiber_006: wheel_W4__b8__leaf_offset1, seed 31, basis 0.
Source V=12, E=12; these counts are provenance, not legal/cap proofs.
Witness multiplicity: base 0, perturbed 1.
-/
namespace fiber_006

def base (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I1", "I3", (1610612761 : ℚ) / 1677721600⟩]

def perturbed (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I1", "I3", (1610612761 : ℚ) / 1677721600⟩]


def witness : ℚ := (22539988325033 : ℚ) / 13743895347200

theorem witness_mem_perturbed (name family : String) :
    witness ∈ weights (perturbed name family) := by
  norm_num [witness, weights, perturbed]

theorem witness_not_mem_base (name family : String) :
    witness ∉ weights (base name family) := by
  norm_num [witness, weights, base]

/-- Direct nonisomorphism, universally over independently chosen endpoint metadata. -/
theorem no_weightedIso (baseName baseFamily targetName targetFamily : String) :
    ¬ Nonempty (WeightedIso (base baseName baseFamily)
      (perturbed targetName targetFamily)) := by
  exact no_weightedIso_of_absent_present witness
    (witness_not_mem_base baseName baseFamily) (witness_mem_perturbed targetName targetFamily)

theorem weightedIsoB_false (baseName baseFamily targetName targetFamily : String) :
    weightedIsoB (base baseName baseFamily) (perturbed targetName targetFamily) = false := by
  exact weightedIsoB_false_of_no_iso
    (no_weightedIso baseName baseFamily targetName targetFamily)

end fiber_006


/-! fiber_007: wheel_W4__b8__leaf_offset1, seed 31, basis 1.
Source V=12, E=12; these counts are provenance, not legal/cap proofs.
Witness multiplicity: base 0, perturbed 1.
-/
namespace fiber_007

def base (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I1", "I3", (1610612761 : ℚ) / 1677721600⟩]

def perturbed (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I1", "I3", (2010044662953 : ℚ) / 3435973836800⟩]


def witness : ℚ := (2010044662953 : ℚ) / 3435973836800

theorem witness_mem_perturbed (name family : String) :
    witness ∈ weights (perturbed name family) := by
  norm_num [witness, weights, perturbed]

theorem witness_not_mem_base (name family : String) :
    witness ∉ weights (base name family) := by
  norm_num [witness, weights, base]

/-- Direct nonisomorphism, universally over independently chosen endpoint metadata. -/
theorem no_weightedIso (baseName baseFamily targetName targetFamily : String) :
    ¬ Nonempty (WeightedIso (base baseName baseFamily)
      (perturbed targetName targetFamily)) := by
  exact no_weightedIso_of_absent_present witness
    (witness_not_mem_base baseName baseFamily) (witness_mem_perturbed targetName targetFamily)

theorem weightedIsoB_false (baseName baseFamily targetName targetFamily : String) :
    weightedIsoB (base baseName baseFamily) (perturbed targetName targetFamily) = false := by
  exact weightedIsoB_false_of_no_iso
    (no_weightedIso baseName baseFamily targetName targetFamily)

end fiber_007


/-! fiber_008: K23_bipartite__b6__leaf_offset0, seed 31, basis 0.
Source V=9, E=9; these counts are provenance, not legal/cap proofs.
Witness multiplicity: base 0, perturbed 1.
-/
namespace fiber_008

def base (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5")]
  weighted_edges := [
    ⟨"<I1+I2>", "<Y:<I1+I2>+I0+I3>", (19327353111 : ℚ) / 8589934592⟩,
    ⟨"<I1+I2>", "B1", (738734374937 : ℚ) / 858993459200⟩,
    ⟨"<I1+I2>", "B2", (438086664217 : ℚ) / 429496729600⟩,
    ⟨"<I1+I2>", "B4", (120259087113 : ℚ) / 214748364800⟩,
    ⟨"<Y:<I1+I2>+I0+I3>", "B3", (223338299417 : ℚ) / 214748364800⟩,
    ⟨"<Y:<I1+I2>+I0+I3>", "I0", (498216210511 : ℚ) / 214748364800⟩,
    ⟨"B0", "I0", (395136991237 : ℚ) / 343597383680⟩,
    ⟨"B4", "I0", (115964114217 : ℚ) / 214748364800⟩,
    ⟨"B5", "I0", (58518929433 : ℚ) / 53687091200⟩]

def perturbed (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5")]
  weighted_edges := [
    ⟨"<I1+I2>", "<Y:<I1+I2>+I0+I3>", (16527034388583 : ℚ) / 6871947673600⟩,
    ⟨"<I1+I2>", "B1", (738734374937 : ℚ) / 858993459200⟩,
    ⟨"<I1+I2>", "B2", (438086664217 : ℚ) / 429496729600⟩,
    ⟨"<I1+I2>", "B4", (4913442687399 : ℚ) / 6871947673600⟩,
    ⟨"<Y:<I1+I2>+I0+I3>", "B3", (223338299417 : ℚ) / 214748364800⟩,
    ⟨"<Y:<I1+I2>+I0+I3>", "I0", (14877766836569 : ℚ) / 6871947673600⟩,
    ⟨"B0", "I0", (395136991237 : ℚ) / 343597383680⟩,
    ⟨"B4", "I0", (2645699755161 : ℚ) / 6871947673600⟩,
    ⟨"B5", "I0", (58518929433 : ℚ) / 53687091200⟩]


def witness : ℚ := (2645699755161 : ℚ) / 6871947673600

theorem witness_mem_perturbed (name family : String) :
    witness ∈ weights (perturbed name family) := by
  norm_num [witness, weights, perturbed]

theorem witness_not_mem_base (name family : String) :
    witness ∉ weights (base name family) := by
  norm_num [witness, weights, base]

/-- Direct nonisomorphism, universally over independently chosen endpoint metadata. -/
theorem no_weightedIso (baseName baseFamily targetName targetFamily : String) :
    ¬ Nonempty (WeightedIso (base baseName baseFamily)
      (perturbed targetName targetFamily)) := by
  exact no_weightedIso_of_absent_present witness
    (witness_not_mem_base baseName baseFamily) (witness_mem_perturbed targetName targetFamily)

theorem weightedIsoB_false (baseName baseFamily targetName targetFamily : String) :
    weightedIsoB (base baseName baseFamily) (perturbed targetName targetFamily) = false := by
  exact weightedIsoB_false_of_no_iso
    (no_weightedIso baseName baseFamily targetName targetFamily)

end fiber_008


/-! fiber_009: K23_bipartite__b6__dual_gateway, seed 47, basis 0.
Source V=9, E=9; these counts are provenance, not legal/cap proofs.
Witness multiplicity: base 0, perturbed 1.
-/
namespace fiber_009

def base (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5")]
  weighted_edges := [
    ⟨"<I0+I4>", "<Y:<I0+I4>+I1+I2>", (2074469237543 : ℚ) / 858993459200⟩,
    ⟨"<I0+I4>", "B2", (390842018361 : ℚ) / 858993459200⟩,
    ⟨"<I0+I4>", "B3", (234075717657 : ℚ) / 214748364800⟩,
    ⟨"<I0+I4>", "B4", (117037858841 : ℚ) / 107374182400⟩,
    ⟨"<Y:<I0+I4>+I1+I2>", "B1", (807453851673 : ℚ) / 858993459200⟩,
    ⟨"<Y:<I0+I4>+I1+I2>", "I1", (90194314783 : ℚ) / 34359738368⟩,
    ⟨"B0", "I1", (1924145348633 : ℚ) / 1717986918400⟩,
    ⟨"B2", "I1", (356482291193 : ℚ) / 858993459200⟩,
    ⟨"B5", "I1", (59592671257 : ℚ) / 53687091200⟩]

def perturbed (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5")]
  weighted_edges := [
    ⟨"<I0+I4>", "<Y:<I0+I4>+I1+I2>", (17987323393023 : ℚ) / 6871947673600⟩,
    ⟨"<I0+I4>", "B2", (4518305639567 : ℚ) / 6871947673600⟩,
    ⟨"<I0+I4>", "B3", (234075717657 : ℚ) / 214748364800⟩,
    ⟨"<I0+I4>", "B4", (117037858841 : ℚ) / 107374182400⟩,
    ⟨"<Y:<I0+I4>+I1+I2>", "B1", (807453851673 : ℚ) / 858993459200⟩,
    ⟨"<Y:<I0+I4>+I1+I2>", "I1", (16647293463921 : ℚ) / 6871947673600⟩,
    ⟨"B0", "I1", (1924145348633 : ℚ) / 1717986918400⟩,
    ⟨"B2", "I1", (292057767373 : ℚ) / 1374389534720⟩,
    ⟨"B5", "I1", (59592671257 : ℚ) / 53687091200⟩]


def witness : ℚ := (292057767373 : ℚ) / 1374389534720

theorem witness_mem_perturbed (name family : String) :
    witness ∈ weights (perturbed name family) := by
  norm_num [witness, weights, perturbed]

theorem witness_not_mem_base (name family : String) :
    witness ∉ weights (base name family) := by
  norm_num [witness, weights, base]

/-- Direct nonisomorphism, universally over independently chosen endpoint metadata. -/
theorem no_weightedIso (baseName baseFamily targetName targetFamily : String) :
    ¬ Nonempty (WeightedIso (base baseName baseFamily)
      (perturbed targetName targetFamily)) := by
  exact no_weightedIso_of_absent_present witness
    (witness_not_mem_base baseName baseFamily) (witness_mem_perturbed targetName targetFamily)

theorem weightedIsoB_false (baseName baseFamily targetName targetFamily : String) :
    weightedIsoB (base baseName baseFamily) (perturbed targetName targetFamily) = false := by
  exact weightedIsoB_false_of_no_iso
    (no_weightedIso baseName baseFamily targetName targetFamily)

end fiber_009


/-! fiber_010: K23_bipartite__b7__leaf_offset1, seed 47, basis 0.
Source V=10, E=10; these counts are provenance, not legal/cap proofs.
Witness multiplicity: base 0, perturbed 1.
-/
namespace fiber_010

def base (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6")]
  weighted_edges := [
    ⟨"<<Y:<I0+I3>+I1+I2>+I2>", "<I0+I3>", (2065879297351 : ℚ) / 858993459200⟩,
    ⟨"<<Y:<I0+I3>+I1+I2>+I2>", "B1", (1958505087001 : ℚ) / 1717986918400⟩,
    ⟨"<<Y:<I0+I3>+I1+I2>+I2>", "B6", (47244640281 : ℚ) / 53687091200⟩,
    ⟨"<<Y:<I0+I3>+I1+I2>+I2>", "I1", (2203318256423 : ℚ) / 858993459200⟩,
    ⟨"<I0+I3>", "B2", (850403524633 : ℚ) / 858993459200⟩,
    ⟨"<I0+I3>", "B3", (373662143577 : ℚ) / 858993459200⟩,
    ⟨"<I0+I3>", "B4", (227633266713 : ℚ) / 214748364800⟩,
    ⟨"B0", "I1", (3573412790297 : ℚ) / 3435973836800⟩,
    ⟨"B3", "I1", (614180334553 : ℚ) / 858993459200⟩,
    ⟨"B5", "I1", (22548578309 : ℚ) / 21474836480⟩]

def perturbed (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6")]
  weighted_edges := [
    ⟨"<<Y:<I0+I3>+I1+I2>+I2>", "<I0+I3>", (37142877801783 : ℚ) / 13743895347200⟩,
    ⟨"<<Y:<I0+I3>+I1+I2>+I2>", "B1", (1958505087001 : ℚ) / 1717986918400⟩,
    ⟨"<<Y:<I0+I3>+I1+I2>+I2>", "B6", (47244640281 : ℚ) / 53687091200⟩,
    ⟨"<<Y:<I0+I3>+I1+I2>+I2>", "I1", (31164283058601 : ℚ) / 13743895347200⟩,
    ⟨"<I0+I3>", "B2", (850403524633 : ℚ) / 858993459200⟩,
    ⟨"<I0+I3>", "B3", (10067403341399 : ℚ) / 13743895347200⟩,
    ⟨"<I0+I3>", "B4", (227633266713 : ℚ) / 214748364800⟩,
    ⟨"B0", "I1", (3573412790297 : ℚ) / 3435973836800⟩,
    ⟨"B3", "I1", (5738076308681 : ℚ) / 13743895347200⟩,
    ⟨"B5", "I1", (22548578309 : ℚ) / 21474836480⟩]


def witness : ℚ := (5738076308681 : ℚ) / 13743895347200

theorem witness_mem_perturbed (name family : String) :
    witness ∈ weights (perturbed name family) := by
  norm_num [witness, weights, perturbed]

theorem witness_not_mem_base (name family : String) :
    witness ∉ weights (base name family) := by
  norm_num [witness, weights, base]

/-- Direct nonisomorphism, universally over independently chosen endpoint metadata. -/
theorem no_weightedIso (baseName baseFamily targetName targetFamily : String) :
    ¬ Nonempty (WeightedIso (base baseName baseFamily)
      (perturbed targetName targetFamily)) := by
  exact no_weightedIso_of_absent_present witness
    (witness_not_mem_base baseName baseFamily) (witness_mem_perturbed targetName targetFamily)

theorem weightedIsoB_false (baseName baseFamily targetName targetFamily : String) :
    weightedIsoB (base baseName baseFamily) (perturbed targetName targetFamily) = false := by
  exact weightedIsoB_false_of_no_iso
    (no_weightedIso baseName baseFamily targetName targetFamily)

end fiber_010


/-! fiber_011: K23_bipartite__b8__leaf_offset0, seed 17, basis 0.
Source V=12, E=13; these counts are provenance, not legal/cap proofs.
Witness multiplicity: base 0, perturbed 1.
-/
namespace fiber_011

def base (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I1", "I2", (3489660953 : ℚ) / 3355443200⟩]

def perturbed (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I1", "I2", (14156212176541 : ℚ) / 13743895347200⟩]


def witness : ℚ := (4535485510701 : ℚ) / 13743895347200

theorem witness_mem_perturbed (name family : String) :
    witness ∈ weights (perturbed name family) := by
  norm_num [witness, weights, perturbed]

theorem witness_not_mem_base (name family : String) :
    witness ∉ weights (base name family) := by
  norm_num [witness, weights, base]

/-- Direct nonisomorphism, universally over independently chosen endpoint metadata. -/
theorem no_weightedIso (baseName baseFamily targetName targetFamily : String) :
    ¬ Nonempty (WeightedIso (base baseName baseFamily)
      (perturbed targetName targetFamily)) := by
  exact no_weightedIso_of_absent_present witness
    (witness_not_mem_base baseName baseFamily) (witness_mem_perturbed targetName targetFamily)

theorem weightedIsoB_false (baseName baseFamily targetName targetFamily : String) :
    weightedIsoB (base baseName baseFamily) (perturbed targetName targetFamily) = false := by
  exact weightedIsoB_false_of_no_iso
    (no_weightedIso baseName baseFamily targetName targetFamily)

end fiber_011


/-! fiber_012: K23_bipartite__b8__leaf_offset1, seed 17, basis 0.
Source V=12, E=12; these counts are provenance, not legal/cap proofs.
Witness multiplicity: base 0, perturbed 1.
-/
namespace fiber_012

def base (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I1", "I3", (1493172249 : ℚ) / 1677721600⟩]

def perturbed (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I1", "I3", (17248588712761 : ℚ) / 27487790694400⟩]


def witness : ℚ := (17248588712761 : ℚ) / 27487790694400

theorem witness_mem_perturbed (name family : String) :
    witness ∈ weights (perturbed name family) := by
  norm_num [witness, weights, perturbed]

theorem witness_not_mem_base (name family : String) :
    witness ∉ weights (base name family) := by
  norm_num [witness, weights, base]

/-- Direct nonisomorphism, universally over independently chosen endpoint metadata. -/
theorem no_weightedIso (baseName baseFamily targetName targetFamily : String) :
    ¬ Nonempty (WeightedIso (base baseName baseFamily)
      (perturbed targetName targetFamily)) := by
  exact no_weightedIso_of_absent_present witness
    (witness_not_mem_base baseName baseFamily) (witness_mem_perturbed targetName targetFamily)

theorem weightedIsoB_false (baseName baseFamily targetName targetFamily : String) :
    weightedIsoB (base baseName baseFamily) (perturbed targetName targetFamily) = false := by
  exact weightedIsoB_false_of_no_iso
    (no_weightedIso baseName baseFamily targetName targetFamily)

end fiber_012


/-! fiber_013: K23_bipartite__b8__leaf_offset1, seed 31, basis 0.
Source V=12, E=13; these counts are provenance, not legal/cap proofs.
Witness multiplicity: base 0, perturbed 1.
-/
namespace fiber_013

def base (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I1", "I2", (570425349 : ℚ) / 671088640⟩]

def perturbed (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I1", "I2", (16011637926713 : ℚ) / 27487790694400⟩]


def witness : ℚ := (7765300872393 : ℚ) / 27487790694400

theorem witness_mem_perturbed (name family : String) :
    witness ∈ weights (perturbed name family) := by
  norm_num [witness, weights, perturbed]

theorem witness_not_mem_base (name family : String) :
    witness ∉ weights (base name family) := by
  norm_num [witness, weights, base]

/-- Direct nonisomorphism, universally over independently chosen endpoint metadata. -/
theorem no_weightedIso (baseName baseFamily targetName targetFamily : String) :
    ¬ Nonempty (WeightedIso (base baseName baseFamily)
      (perturbed targetName targetFamily)) := by
  exact no_weightedIso_of_absent_present witness
    (witness_not_mem_base baseName baseFamily) (witness_mem_perturbed targetName targetFamily)

theorem weightedIsoB_false (baseName baseFamily targetName targetFamily : String) :
    weightedIsoB (base baseName baseFamily) (perturbed targetName targetFamily) = false := by
  exact weightedIsoB_false_of_no_iso
    (no_weightedIso baseName baseFamily targetName targetFamily)

end fiber_013


/-! fiber_014: K23_bipartite__b8__leaf_offset1, seed 47, basis 0.
Source V=12, E=13; these counts are provenance, not legal/cap proofs.
Witness multiplicity: base 0, perturbed 1.
-/
namespace fiber_014

def base (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I1", "I2", (637534213 : ℚ) / 671088640⟩]

def perturbed (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I1", "I2", (19859928623929 : ℚ) / 27487790694400⟩]


def witness : ℚ := (1580547965173 : ℚ) / 5497558138880

theorem witness_mem_perturbed (name family : String) :
    witness ∈ weights (perturbed name family) := by
  norm_num [witness, weights, perturbed]

theorem witness_not_mem_base (name family : String) :
    witness ∉ weights (base name family) := by
  norm_num [witness, weights, base]

/-- Direct nonisomorphism, universally over independently chosen endpoint metadata. -/
theorem no_weightedIso (baseName baseFamily targetName targetFamily : String) :
    ¬ Nonempty (WeightedIso (base baseName baseFamily)
      (perturbed targetName targetFamily)) := by
  exact no_weightedIso_of_absent_present witness
    (witness_not_mem_base baseName baseFamily) (witness_mem_perturbed targetName targetFamily)

theorem weightedIsoB_false (baseName baseFamily targetName targetFamily : String) :
    weightedIsoB (base baseName baseFamily) (perturbed targetName targetFamily) = false := by
  exact weightedIsoB_false_of_no_iso
    (no_weightedIso baseName baseFamily targetName targetFamily)

end fiber_014


/-! fiber_015: K23_bipartite__b8__dual_gateway, seed 17, basis 0.
Source V=12, E=12; these counts are provenance, not legal/cap proofs.
Witness multiplicity: base 0, perturbed 1.
-/
namespace fiber_015

def base (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I1", "I3", (385875973 : ℚ) / 335544320⟩]

def perturbed (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I1", "I3", (385875973 : ℚ) / 335544320⟩]


def witness : ℚ := (2903397870521 : ℚ) / 3435973836800

theorem witness_mem_perturbed (name family : String) :
    witness ∈ weights (perturbed name family) := by
  norm_num [witness, weights, perturbed]

theorem witness_not_mem_base (name family : String) :
    witness ∉ weights (base name family) := by
  norm_num [witness, weights, base]

/-- Direct nonisomorphism, universally over independently chosen endpoint metadata. -/
theorem no_weightedIso (baseName baseFamily targetName targetFamily : String) :
    ¬ Nonempty (WeightedIso (base baseName baseFamily)
      (perturbed targetName targetFamily)) := by
  exact no_weightedIso_of_absent_present witness
    (witness_not_mem_base baseName baseFamily) (witness_mem_perturbed targetName targetFamily)

theorem weightedIsoB_false (baseName baseFamily targetName targetFamily : String) :
    weightedIsoB (base baseName baseFamily) (perturbed targetName targetFamily) = false := by
  exact weightedIsoB_false_of_no_iso
    (no_weightedIso baseName baseFamily targetName targetFamily)

end fiber_015


/-! fiber_016: K23_bipartite__b8__dual_gateway, seed 17, basis 1.
Source V=12, E=12; these counts are provenance, not legal/cap proofs.
Witness multiplicity: base 0, perturbed 1.
-/
namespace fiber_016

def base (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I1", "I3", (385875973 : ℚ) / 335544320⟩]

def perturbed (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I1", "I3", (3728031636153 : ℚ) / 3435973836800⟩]


def witness : ℚ := (3728031636153 : ℚ) / 3435973836800

theorem witness_mem_perturbed (name family : String) :
    witness ∈ weights (perturbed name family) := by
  norm_num [witness, weights, perturbed]

theorem witness_not_mem_base (name family : String) :
    witness ∉ weights (base name family) := by
  norm_num [witness, weights, base]

/-- Direct nonisomorphism, universally over independently chosen endpoint metadata. -/
theorem no_weightedIso (baseName baseFamily targetName targetFamily : String) :
    ¬ Nonempty (WeightedIso (base baseName baseFamily)
      (perturbed targetName targetFamily)) := by
  exact no_weightedIso_of_absent_present witness
    (witness_not_mem_base baseName baseFamily) (witness_mem_perturbed targetName targetFamily)

theorem weightedIsoB_false (baseName baseFamily targetName targetFamily : String) :
    weightedIsoB (base baseName baseFamily) (perturbed targetName targetFamily) = false := by
  exact weightedIsoB_false_of_no_iso
    (no_weightedIso baseName baseFamily targetName targetFamily)

end fiber_016


/-! fiber_017: K23_bipartite__b8__dual_gateway, seed 31, basis 0.
Source V=12, E=13; these counts are provenance, not legal/cap proofs.
Witness multiplicity: base 0, perturbed 1.
-/
namespace fiber_017

def base (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I1", "I3", (1560281113 : ℚ) / 1677721600⟩]

def perturbed (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I1", "I3", (1560281113 : ℚ) / 1677721600⟩]


def witness : ℚ := (8108898256073 : ℚ) / 27487790694400

theorem witness_mem_perturbed (name family : String) :
    witness ∈ weights (perturbed name family) := by
  norm_num [witness, weights, perturbed]

theorem witness_not_mem_base (name family : String) :
    witness ∉ weights (base name family) := by
  norm_num [witness, weights, base]

/-- Direct nonisomorphism, universally over independently chosen endpoint metadata. -/
theorem no_weightedIso (baseName baseFamily targetName targetFamily : String) :
    ¬ Nonempty (WeightedIso (base baseName baseFamily)
      (perturbed targetName targetFamily)) := by
  exact no_weightedIso_of_absent_present witness
    (witness_not_mem_base baseName baseFamily) (witness_mem_perturbed targetName targetFamily)

theorem weightedIsoB_false (baseName baseFamily targetName targetFamily : String) :
    weightedIsoB (base baseName baseFamily) (perturbed targetName targetFamily) = false := by
  exact weightedIsoB_false_of_no_iso
    (no_weightedIso baseName baseFamily targetName targetFamily)

end fiber_017


/-! fiber_018: K23_bipartite__b8__dual_gateway, seed 31, basis 1.
Source V=12, E=13; these counts are provenance, not legal/cap proofs.
Witness multiplicity: base 1, perturbed 0.
-/
namespace fiber_018

def base (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I1", "I3", (1560281113 : ℚ) / 1677721600⟩]

def perturbed (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I1", "I3", (3023656999609 : ℚ) / 3435973836800⟩]


def witness : ℚ := (790273960089 : ℚ) / 1717986918400

theorem witness_mem_base (name family : String) :
    witness ∈ weights (base name family) := by
  norm_num [witness, weights, base]

theorem witness_not_mem_perturbed (name family : String) :
    witness ∉ weights (perturbed name family) := by
  norm_num [witness, weights, perturbed]

/-- Direct nonisomorphism, universally over independently chosen endpoint metadata. -/
theorem no_weightedIso (baseName baseFamily targetName targetFamily : String) :
    ¬ Nonempty (WeightedIso (base baseName baseFamily)
      (perturbed targetName targetFamily)) := by
  exact no_weightedIso_of_present_absent witness
    (witness_mem_base baseName baseFamily) (witness_not_mem_perturbed targetName targetFamily)

theorem weightedIsoB_false (baseName baseFamily targetName targetFamily : String) :
    weightedIsoB (base baseName baseFamily) (perturbed targetName targetFamily) = false := by
  exact weightedIsoB_false_of_no_iso
    (no_weightedIso baseName baseFamily targetName targetFamily)

end fiber_018


/-! fiber_019: K23_bipartite__b8__dual_gateway, seed 47, basis 0.
Source V=13, E=14; these counts are provenance, not legal/cap proofs.
Witness multiplicity: base 0, perturbed 1.
-/
namespace fiber_019

def base (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I1", "I4", (889192473 : ℚ) / 838860800⟩]

def perturbed (name family : String) : Data where
  name := name
  family := family
  boundaries := ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7"]
  boundary_nodes := [("B0", "B0"), ("B1", "B1"), ("B2", "B2"), ("B3", "B3"), ("B4", "B4"), ("B5", "B5"), ("B6", "B6"), ("B7", "B7")]
  weighted_edges := [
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
    ⟨"I1", "I4", (889192473 : ℚ) / 838860800⟩]


def witness : ℚ := (18073222228793 : ℚ) / 27487790694400

theorem witness_mem_perturbed (name family : String) :
    witness ∈ weights (perturbed name family) := by
  norm_num [witness, weights, perturbed]

theorem witness_not_mem_base (name family : String) :
    witness ∉ weights (base name family) := by
  norm_num [witness, weights, base]

/-- Direct nonisomorphism, universally over independently chosen endpoint metadata. -/
theorem no_weightedIso (baseName baseFamily targetName targetFamily : String) :
    ¬ Nonempty (WeightedIso (base baseName baseFamily)
      (perturbed targetName targetFamily)) := by
  exact no_weightedIso_of_absent_present witness
    (witness_not_mem_base baseName baseFamily) (witness_mem_perturbed targetName targetFamily)

theorem weightedIsoB_false (baseName baseFamily targetName targetFamily : String) :
    weightedIsoB (base baseName baseFamily) (perturbed targetName targetFamily) = false := by
  exact weightedIsoB_false_of_no_iso
    (no_weightedIso baseName baseFamily targetName targetFamily)

end fiber_019


end SixBirdsQGGR.Moves.FrozenEndpointPairs
