import SixBirdsQGGR.Moves.FrozenEndpointDomain
import SixBirdsQGGR.Moves.FrozenMinimizerCertificate
import SixBirdsQGGR.Moves.FrozenEndpointPairs

/-!
P4577 SOURCE ONLY / UNCOMPILED / UNQUALIFIED. Exact Python construction and
verification are separate evidence, recorded in EXACT_PYTHON_VERIFICATION.json.

Each pair stores only integer rows, a common denominator, the actual ordered
free-node list, one shared winner-index list, and a positive gap per endpoint.
The two checker proof candidates cover ALL actual proper terminal regions and
ALL sublists of the actual free-node list. No all-cost table is stored.
Actual qcost return uses proved exact decoding of EVERY original weighted row.
Old String nodes, ordered terminal rows, edge multiplicities and capacities are
preserved by the accepted imported Data constructors. Arbitrary name/family
metadata are universally quantified and ignored by the physical computation.

These are endpoint minimizer-uniqueness candidates only; no tier run, positive-
depth separation, global disconnection, or completed T7.RUNS is claimed. Full
legality can be assembled with the separate ordinary-domain source only AFTER
root qualification. No previous packet or canonical source is modified here.
-/
namespace SixBirdsQGGR.Moves.FrozenMinimizerInstances
open SixBirdsQGGR.Moves.SourceGraphDecoding
open SixBirdsQGGR.Moves.GraphAcceptance
open SixBirdsQGGR.Moves.FrozenMinimizerCertificate


namespace fiber_001
open FrozenEndpointPairs.fiber_001

def denominator : ℕ := 6871947673600
def freeNames : List String := ["I0", "I1", "I2", "I3"]
def winningIndices : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 0, 0, 3, 0, 0, 0, 15, 0, 15, 15, 15, 0, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 5, 0, 15, 0, 15, 15, 15, 0, 15, 15, 15, 0, 0, 0, 0, 0, 0, 6, 15, 0, 15, 15, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 0, 0, 15, 0, 9, 15, 15, 15, 15, 15, 15, 0, 0, 0, 15, 0, 0, 0, 15, 0, 15, 10, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 15, 0, 0, 0, 15, 0, 15, 15, 15, 12, 15, 15, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15]
def baseGap : ℕ := 3375
def perturbedGap : ℕ := 3375
def baseIntegerRows : List IntegerRow := [
  ⟨"B0", "I0", 7009386627097⟩,
  ⟨"B1", "I1", 7146825580594⟩,
  ⟨"B2", "I2", 6665789243492⟩,
  ⟨"B3", "I3", 7765300871368⟩,
  ⟨"B4", "I0", 7421703487888⟩,
  ⟨"B5", "I1", 7352984011552⟩,
  ⟨"B6", "I2", 7215545058880⟩,
  ⟨"B7", "I3", 7834020351104⟩,
  ⟨"I0", "I1", 6184752912640⟩,
  ⟨"I0", "I2", 6322191872512⟩,
  ⟨"I0", "I3", 7146825606144⟩,
  ⟨"I1", "I2", 7490423015424⟩,
  ⟨"I1", "I3", 7146825682944⟩,
  ⟨"I2", "I3", 7215545262080⟩]
def perturbedIntegerRows : List IntegerRow := [
  ⟨"B0", "I0", 7009386627097⟩,
  ⟨"B1", "I1", 7146825580594⟩,
  ⟨"B2", "I2", 6665789243492⟩,
  ⟨"B3", "I3", 7765300871368⟩,
  ⟨"B4", "I0", 7421703487888⟩,
  ⟨"B5", "I1", 7352984011552⟩,
  ⟨"B6", "I2", 7215545058880⟩,
  ⟨"B7", "I3", 7834020351104⟩,
  ⟨"I0", "I1", 6184752912640⟩,
  ⟨"I0", "I2", 6322191872512⟩,
  ⟨"I0", "I3", 10307921615575⟩,
  ⟨"I1", "I2", 4329327005993⟩,
  ⟨"I1", "I3", 7146825682944⟩,
  ⟨"I2", "I3", 7215545262080⟩]


theorem nodes_exact (name family : String) :
    nodes (base name family) = ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "I0", "I1", "I2", "I3"] := by
  apply nodes_eq_of_perm
  · change (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "B0", "I0", "B1", "I1", "B2", "I2", "B3", "I3", "B4", "I0", "B5", "I1", "B6", "I2", "B7", "I3", "I0", "I1", "I0", "I2", "I0", "I3", "I1", "I2", "I1", "I3", "I2", "I3"] : List String).dedup.Perm ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "I0", "I1", "I2", "I3"]
    decide +kernel
  · apply pairwise_string_le_of_toList
    decide +kernel


theorem base_freeSubsets (name family : String) :
    freeSubsets (base name family) = freeNames.sublists := by
  change (freeNodes (base name family)).sublists = _
  have hf : freeNodes (base name family) = freeNames := by
    change (nodes (base name family)).filter
      (fun x => !((terminalNodes (base name family)).contains x)) = freeNames
    rw [nodes_exact name family]
    dsimp only [terminalNodes,FrozenEndpointPairs.fiber_001.base]
    decide +kernel
  rw [hf]

theorem perturbed_freeSubsets (name family : String) :
    freeSubsets (perturbed name family) = freeNames.sublists := by
  change freeSubsets (base name family) = freeNames.sublists
  exact base_freeSubsets name family


theorem base_rows_decode (name family : String) :
    (base name family).weighted_edges = decodeRows denominator baseIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_001.base, decodeRows,
    denominator, baseIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem base_certificate_check (name family : String) :
    certificateCheckB (base name family) baseIntegerRows freeNames
      winningIndices baseGap = true := by
  change certificateCheckB (base "" "") baseIntegerRows freeNames
    winningIndices baseGap = true
  decide +kernel

theorem base_uniqueB (name family : String) :
    uniqueB (analyze (base name family)) = true := by
  exact certificateCheckB_sound (base name family) denominator baseIntegerRows
    freeNames winningIndices baseGap (by norm_num [denominator])
    (base_rows_decode name family) (base_freeSubsets name family)
    (base_certificate_check name family)


theorem perturbed_rows_decode (name family : String) :
    (perturbed name family).weighted_edges = decodeRows denominator perturbedIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_001.perturbed, decodeRows,
    denominator, perturbedIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem perturbed_certificate_check (name family : String) :
    certificateCheckB (perturbed name family) perturbedIntegerRows freeNames
      winningIndices perturbedGap = true := by
  change certificateCheckB (perturbed "" "") perturbedIntegerRows freeNames
    winningIndices perturbedGap = true
  decide +kernel

theorem perturbed_uniqueB (name family : String) :
    uniqueB (analyze (perturbed name family)) = true := by
  exact certificateCheckB_sound (perturbed name family) denominator perturbedIntegerRows
    freeNames winningIndices perturbedGap (by norm_num [denominator])
    (perturbed_rows_decode name family) (perturbed_freeSubsets name family)
    (perturbed_certificate_check name family)


end fiber_001


namespace fiber_002
open FrozenEndpointPairs.fiber_002

def denominator : ℕ := 6871947673600
def freeNames : List String := ["I0", "I1", "I2", "I3"]
def winningIndices : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 0, 0, 3, 0, 0, 0, 15, 0, 15, 15, 15, 0, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 5, 0, 15, 0, 15, 15, 15, 0, 15, 15, 15, 0, 0, 0, 0, 0, 0, 6, 15, 0, 15, 15, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 0, 0, 15, 0, 9, 15, 15, 15, 15, 15, 15, 0, 0, 0, 15, 0, 0, 0, 15, 0, 15, 10, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 15, 0, 0, 0, 15, 0, 15, 15, 15, 12, 15, 15, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15]
def baseGap : ℕ := 3375
def perturbedGap : ℕ := 3375
def baseIntegerRows : List IntegerRow := [
  ⟨"B0", "I0", 7009386627097⟩,
  ⟨"B1", "I1", 7146825580594⟩,
  ⟨"B2", "I2", 6665789243492⟩,
  ⟨"B3", "I3", 7765300871368⟩,
  ⟨"B4", "I0", 7421703487888⟩,
  ⟨"B5", "I1", 7352984011552⟩,
  ⟨"B6", "I2", 7215545058880⟩,
  ⟨"B7", "I3", 7834020351104⟩,
  ⟨"I0", "I1", 6184752912640⟩,
  ⟨"I0", "I2", 6322191872512⟩,
  ⟨"I0", "I3", 7146825606144⟩,
  ⟨"I1", "I2", 7490423015424⟩,
  ⟨"I1", "I3", 7146825682944⟩,
  ⟨"I2", "I3", 7215545262080⟩]
def perturbedIntegerRows : List IntegerRow := [
  ⟨"B0", "I0", 7009386627097⟩,
  ⟨"B1", "I1", 7146825580594⟩,
  ⟨"B2", "I2", 6665789243492⟩,
  ⟨"B3", "I3", 7765300871368⟩,
  ⟨"B4", "I0", 7421703487888⟩,
  ⟨"B5", "I1", 7352984011552⟩,
  ⟨"B6", "I2", 7215545058880⟩,
  ⟨"B7", "I3", 7834020351104⟩,
  ⟨"I0", "I1", 6184752912640⟩,
  ⟨"I0", "I2", 9277129536860⟩,
  ⟨"I0", "I3", 7146825606144⟩,
  ⟨"I1", "I2", 7490423015424⟩,
  ⟨"I1", "I3", 4191888018596⟩,
  ⟨"I2", "I3", 7215545262080⟩]


theorem nodes_exact (name family : String) :
    nodes (base name family) = ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "I0", "I1", "I2", "I3"] := by
  change nodes (FrozenEndpointPairs.fiber_001.base name family) = _
  exact FrozenMinimizerInstances.fiber_001.nodes_exact name family


theorem base_freeSubsets (name family : String) :
    freeSubsets (base name family) = freeNames.sublists := by
  change (freeNodes (base name family)).sublists = _
  have hf : freeNodes (base name family) = freeNames := by
    change (nodes (base name family)).filter
      (fun x => !((terminalNodes (base name family)).contains x)) = freeNames
    rw [nodes_exact name family]
    dsimp only [terminalNodes,FrozenEndpointPairs.fiber_002.base]
    decide +kernel
  rw [hf]

theorem perturbed_freeSubsets (name family : String) :
    freeSubsets (perturbed name family) = freeNames.sublists := by
  change freeSubsets (base name family) = freeNames.sublists
  exact base_freeSubsets name family


theorem base_rows_decode (name family : String) :
    (base name family).weighted_edges = decodeRows denominator baseIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_002.base, decodeRows,
    denominator, baseIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem base_certificate_check (name family : String) :
    certificateCheckB (base name family) baseIntegerRows freeNames
      winningIndices baseGap = true := by
  change certificateCheckB (FrozenEndpointPairs.fiber_001.base name family)
    FrozenMinimizerInstances.fiber_001.baseIntegerRows FrozenMinimizerInstances.fiber_001.freeNames
    FrozenMinimizerInstances.fiber_001.winningIndices FrozenMinimizerInstances.fiber_001.baseGap = true
  exact FrozenMinimizerInstances.fiber_001.base_certificate_check name family

theorem base_uniqueB (name family : String) :
    uniqueB (analyze (base name family)) = true := by
  exact certificateCheckB_sound (base name family) denominator baseIntegerRows
    freeNames winningIndices baseGap (by norm_num [denominator])
    (base_rows_decode name family) (base_freeSubsets name family)
    (base_certificate_check name family)


theorem perturbed_rows_decode (name family : String) :
    (perturbed name family).weighted_edges = decodeRows denominator perturbedIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_002.perturbed, decodeRows,
    denominator, perturbedIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem perturbed_certificate_check (name family : String) :
    certificateCheckB (perturbed name family) perturbedIntegerRows freeNames
      winningIndices perturbedGap = true := by
  change certificateCheckB (perturbed "" "") perturbedIntegerRows freeNames
    winningIndices perturbedGap = true
  decide +kernel

theorem perturbed_uniqueB (name family : String) :
    uniqueB (analyze (perturbed name family)) = true := by
  exact certificateCheckB_sound (perturbed name family) denominator perturbedIntegerRows
    freeNames winningIndices perturbedGap (by norm_num [denominator])
    (perturbed_rows_decode name family) (perturbed_freeSubsets name family)
    (perturbed_certificate_check name family)


end fiber_002


namespace fiber_003
open FrozenEndpointPairs.fiber_003

def denominator : ℕ := 6871947673600
def freeNames : List String := ["I0", "I1", "I2", "I3"]
def winningIndices : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 0, 0, 3, 0, 0, 0, 15, 0, 15, 15, 15, 0, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 5, 0, 15, 0, 15, 15, 15, 0, 15, 15, 15, 0, 0, 0, 0, 0, 0, 6, 15, 0, 15, 15, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 0, 0, 15, 0, 9, 15, 15, 15, 15, 15, 15, 0, 0, 0, 15, 0, 0, 0, 15, 0, 15, 10, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 15, 0, 0, 0, 15, 0, 15, 15, 15, 12, 15, 15, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15]
def baseGap : ℕ := 3375
def perturbedGap : ℕ := 3375
def baseIntegerRows : List IntegerRow := [
  ⟨"B0", "I0", 7009386627097⟩,
  ⟨"B1", "I1", 7146825580594⟩,
  ⟨"B2", "I2", 6665789243492⟩,
  ⟨"B3", "I3", 7765300871368⟩,
  ⟨"B4", "I0", 7421703487888⟩,
  ⟨"B5", "I1", 7352984011552⟩,
  ⟨"B6", "I2", 7215545058880⟩,
  ⟨"B7", "I3", 7834020351104⟩,
  ⟨"I0", "I1", 6184752912640⟩,
  ⟨"I0", "I2", 6322191872512⟩,
  ⟨"I0", "I3", 7146825606144⟩,
  ⟨"I1", "I2", 7490423015424⟩,
  ⟨"I1", "I3", 7146825682944⟩,
  ⟨"I2", "I3", 7215545262080⟩]
def perturbedIntegerRows : List IntegerRow := [
  ⟨"B0", "I0", 7009386627097⟩,
  ⟨"B1", "I1", 7146825580594⟩,
  ⟨"B2", "I2", 6665789243492⟩,
  ⟨"B3", "I3", 7765300871368⟩,
  ⟨"B4", "I0", 7421703487888⟩,
  ⟨"B5", "I1", 7352984011552⟩,
  ⟨"B6", "I2", 7215545058880⟩,
  ⟨"B7", "I3", 7834020351104⟩,
  ⟨"I0", "I1", 9139690576988⟩,
  ⟨"I0", "I2", 6322191872512⟩,
  ⟨"I0", "I3", 7146825606144⟩,
  ⟨"I1", "I2", 7490423015424⟩,
  ⟨"I1", "I3", 7146825682944⟩,
  ⟨"I2", "I3", 4260607597732⟩]


theorem nodes_exact (name family : String) :
    nodes (base name family) = ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "I0", "I1", "I2", "I3"] := by
  change nodes (FrozenEndpointPairs.fiber_001.base name family) = _
  exact FrozenMinimizerInstances.fiber_001.nodes_exact name family


theorem base_freeSubsets (name family : String) :
    freeSubsets (base name family) = freeNames.sublists := by
  change (freeNodes (base name family)).sublists = _
  have hf : freeNodes (base name family) = freeNames := by
    change (nodes (base name family)).filter
      (fun x => !((terminalNodes (base name family)).contains x)) = freeNames
    rw [nodes_exact name family]
    dsimp only [terminalNodes,FrozenEndpointPairs.fiber_003.base]
    decide +kernel
  rw [hf]

theorem perturbed_freeSubsets (name family : String) :
    freeSubsets (perturbed name family) = freeNames.sublists := by
  change freeSubsets (base name family) = freeNames.sublists
  exact base_freeSubsets name family


theorem base_rows_decode (name family : String) :
    (base name family).weighted_edges = decodeRows denominator baseIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_003.base, decodeRows,
    denominator, baseIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem base_certificate_check (name family : String) :
    certificateCheckB (base name family) baseIntegerRows freeNames
      winningIndices baseGap = true := by
  change certificateCheckB (FrozenEndpointPairs.fiber_001.base name family)
    FrozenMinimizerInstances.fiber_001.baseIntegerRows FrozenMinimizerInstances.fiber_001.freeNames
    FrozenMinimizerInstances.fiber_001.winningIndices FrozenMinimizerInstances.fiber_001.baseGap = true
  exact FrozenMinimizerInstances.fiber_001.base_certificate_check name family

theorem base_uniqueB (name family : String) :
    uniqueB (analyze (base name family)) = true := by
  exact certificateCheckB_sound (base name family) denominator baseIntegerRows
    freeNames winningIndices baseGap (by norm_num [denominator])
    (base_rows_decode name family) (base_freeSubsets name family)
    (base_certificate_check name family)


theorem perturbed_rows_decode (name family : String) :
    (perturbed name family).weighted_edges = decodeRows denominator perturbedIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_003.perturbed, decodeRows,
    denominator, perturbedIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem perturbed_certificate_check (name family : String) :
    certificateCheckB (perturbed name family) perturbedIntegerRows freeNames
      winningIndices perturbedGap = true := by
  change certificateCheckB (perturbed "" "") perturbedIntegerRows freeNames
    winningIndices perturbedGap = true
  decide +kernel

theorem perturbed_uniqueB (name family : String) :
    uniqueB (analyze (perturbed name family)) = true := by
  exact certificateCheckB_sound (perturbed name family) denominator perturbedIntegerRows
    freeNames winningIndices perturbedGap (by norm_num [denominator])
    (perturbed_rows_decode name family) (perturbed_freeSubsets name family)
    (perturbed_certificate_check name family)


end fiber_003


namespace fiber_004
open FrozenEndpointPairs.fiber_004

def denominator : ℕ := 6871947673600
def freeNames : List String := ["<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>", "I2", "I3"]
def winningIndices : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 0, 15, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 6, 0, 15, 15, 15, 0, 15, 15, 15, 0, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 0, 15, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 0, 12, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 3, 15, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 0, 15, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 15, 0, 0, 0, 15, 0, 0, 0, 15, 9, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 0, 15, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15]
def baseGap : ℕ := 2825
def perturbedGap : ℕ := 2825
def baseIntegerRows : List IntegerRow := [
  ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>", 20134806805248⟩,
  ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B3", 6116033429704⟩,
  ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B7", 6940667153536⟩,
  ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "I3", 13469017568256⟩,
  ⟨"<<Y:I0+I1+I2>+I1>", "B0", 7009386627097⟩,
  ⟨"<<Y:I0+I1+I2>+I1>", "B4", 7834020348304⟩,
  ⟨"<<Y:I0+I1+I2>+I1>", "I2", 13675175934464⟩,
  ⟨"B1", "I2", 7146825580594⟩,
  ⟨"B2", "I3", 6871947673700⟩,
  ⟨"B5", "I2", 6940667151136⟩,
  ⟨"B6", "I3", 6803228198464⟩,
  ⟨"I2", "I3", 6459631017984⟩]
def perturbedIntegerRows : List IntegerRow := [
  ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>", 20134806805248⟩,
  ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B3", 6116033429704⟩,
  ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B7", 6940667153536⟩,
  ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "I3", 16492674678615⟩,
  ⟨"<<Y:I0+I1+I2>+I1>", "B0", 7009386627097⟩,
  ⟨"<<Y:I0+I1+I2>+I1>", "B4", 7834020348304⟩,
  ⟨"<<Y:I0+I1+I2>+I1>", "I2", 10651518824105⟩,
  ⟨"B1", "I2", 7146825580594⟩,
  ⟨"B2", "I3", 6871947673700⟩,
  ⟨"B5", "I2", 6940667151136⟩,
  ⟨"B6", "I3", 6803228198464⟩,
  ⟨"I2", "I3", 6459631017984⟩]


theorem nodes_exact (name family : String) :
    nodes (base name family) = ["<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>", "B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "I2", "I3"] := by
  apply nodes_eq_of_perm
  · change (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>", "<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B3", "<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B7", "<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "I3", "<<Y:I0+I1+I2>+I1>", "B0", "<<Y:I0+I1+I2>+I1>", "B4", "<<Y:I0+I1+I2>+I1>", "I2", "B1", "I2", "B2", "I3", "B5", "I2", "B6", "I3", "I2", "I3"] : List String).dedup.Perm ["<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>", "B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "I2", "I3"]
    decide +kernel
  · apply pairwise_string_le_of_toList
    decide +kernel


theorem base_freeSubsets (name family : String) :
    freeSubsets (base name family) = freeNames.sublists := by
  change (freeNodes (base name family)).sublists = _
  have hf : freeNodes (base name family) = freeNames := by
    change (nodes (base name family)).filter
      (fun x => !((terminalNodes (base name family)).contains x)) = freeNames
    rw [nodes_exact name family]
    dsimp only [terminalNodes,FrozenEndpointPairs.fiber_004.base]
    decide +kernel
  rw [hf]

theorem perturbed_freeSubsets (name family : String) :
    freeSubsets (perturbed name family) = freeNames.sublists := by
  change freeSubsets (base name family) = freeNames.sublists
  exact base_freeSubsets name family


theorem base_rows_decode (name family : String) :
    (base name family).weighted_edges = decodeRows denominator baseIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_004.base, decodeRows,
    denominator, baseIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem base_certificate_check (name family : String) :
    certificateCheckB (base name family) baseIntegerRows freeNames
      winningIndices baseGap = true := by
  change certificateCheckB (base "" "") baseIntegerRows freeNames
    winningIndices baseGap = true
  decide +kernel

theorem base_uniqueB (name family : String) :
    uniqueB (analyze (base name family)) = true := by
  exact certificateCheckB_sound (base name family) denominator baseIntegerRows
    freeNames winningIndices baseGap (by norm_num [denominator])
    (base_rows_decode name family) (base_freeSubsets name family)
    (base_certificate_check name family)


theorem perturbed_rows_decode (name family : String) :
    (perturbed name family).weighted_edges = decodeRows denominator perturbedIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_004.perturbed, decodeRows,
    denominator, perturbedIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem perturbed_certificate_check (name family : String) :
    certificateCheckB (perturbed name family) perturbedIntegerRows freeNames
      winningIndices perturbedGap = true := by
  change certificateCheckB (perturbed "" "") perturbedIntegerRows freeNames
    winningIndices perturbedGap = true
  decide +kernel

theorem perturbed_uniqueB (name family : String) :
    uniqueB (analyze (perturbed name family)) = true := by
  exact certificateCheckB_sound (perturbed name family) denominator perturbedIntegerRows
    freeNames winningIndices perturbedGap (by norm_num [denominator])
    (perturbed_rows_decode name family) (perturbed_freeSubsets name family)
    (perturbed_certificate_check name family)


end fiber_004


namespace fiber_005
open FrozenEndpointPairs.fiber_005

def denominator : ℕ := 6871947673600
def freeNames : List String := ["<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>", "I2", "I3"]
def winningIndices : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 0, 15, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 6, 0, 15, 15, 15, 0, 15, 15, 15, 0, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 0, 15, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 0, 12, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 3, 15, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 0, 15, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 15, 0, 0, 0, 15, 0, 0, 0, 15, 9, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 0, 15, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15]
def baseGap : ℕ := 2825
def perturbedGap : ℕ := 2825
def baseIntegerRows : List IntegerRow := [
  ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>", 20134806805248⟩,
  ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B3", 6116033429704⟩,
  ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B7", 6940667153536⟩,
  ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "I3", 13469017568256⟩,
  ⟨"<<Y:I0+I1+I2>+I1>", "B0", 7009386627097⟩,
  ⟨"<<Y:I0+I1+I2>+I1>", "B4", 7834020348304⟩,
  ⟨"<<Y:I0+I1+I2>+I1>", "I2", 13675175934464⟩,
  ⟨"B1", "I2", 7146825580594⟩,
  ⟨"B2", "I3", 6871947673700⟩,
  ⟨"B5", "I2", 6940667151136⟩,
  ⟨"B6", "I3", 6803228198464⟩,
  ⟨"I2", "I3", 6459631017984⟩]
def perturbedIntegerRows : List IntegerRow := [
  ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>", 23158463915607⟩,
  ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B3", 6116033429704⟩,
  ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "B7", 6940667153536⟩,
  ⟨"<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "I3", 13469017568256⟩,
  ⟨"<<Y:I0+I1+I2>+I1>", "B0", 7009386627097⟩,
  ⟨"<<Y:I0+I1+I2>+I1>", "B4", 7834020348304⟩,
  ⟨"<<Y:I0+I1+I2>+I1>", "I2", 13675175934464⟩,
  ⟨"B1", "I2", 7146825580594⟩,
  ⟨"B2", "I3", 6871947673700⟩,
  ⟨"B5", "I2", 6940667151136⟩,
  ⟨"B6", "I3", 6803228198464⟩,
  ⟨"I2", "I3", 3435973907625⟩]


theorem nodes_exact (name family : String) :
    nodes (base name family) = ["<<Y:<<Y:I0+I1+I2>+I1>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I1>", "B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "I2", "I3"] := by
  change nodes (FrozenEndpointPairs.fiber_004.base name family) = _
  exact FrozenMinimizerInstances.fiber_004.nodes_exact name family


theorem base_freeSubsets (name family : String) :
    freeSubsets (base name family) = freeNames.sublists := by
  change (freeNodes (base name family)).sublists = _
  have hf : freeNodes (base name family) = freeNames := by
    change (nodes (base name family)).filter
      (fun x => !((terminalNodes (base name family)).contains x)) = freeNames
    rw [nodes_exact name family]
    dsimp only [terminalNodes,FrozenEndpointPairs.fiber_005.base]
    decide +kernel
  rw [hf]

theorem perturbed_freeSubsets (name family : String) :
    freeSubsets (perturbed name family) = freeNames.sublists := by
  change freeSubsets (base name family) = freeNames.sublists
  exact base_freeSubsets name family


theorem base_rows_decode (name family : String) :
    (base name family).weighted_edges = decodeRows denominator baseIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_005.base, decodeRows,
    denominator, baseIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem base_certificate_check (name family : String) :
    certificateCheckB (base name family) baseIntegerRows freeNames
      winningIndices baseGap = true := by
  change certificateCheckB (FrozenEndpointPairs.fiber_004.base name family)
    FrozenMinimizerInstances.fiber_004.baseIntegerRows FrozenMinimizerInstances.fiber_004.freeNames
    FrozenMinimizerInstances.fiber_004.winningIndices FrozenMinimizerInstances.fiber_004.baseGap = true
  exact FrozenMinimizerInstances.fiber_004.base_certificate_check name family

theorem base_uniqueB (name family : String) :
    uniqueB (analyze (base name family)) = true := by
  exact certificateCheckB_sound (base name family) denominator baseIntegerRows
    freeNames winningIndices baseGap (by norm_num [denominator])
    (base_rows_decode name family) (base_freeSubsets name family)
    (base_certificate_check name family)


theorem perturbed_rows_decode (name family : String) :
    (perturbed name family).weighted_edges = decodeRows denominator perturbedIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_005.perturbed, decodeRows,
    denominator, perturbedIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem perturbed_certificate_check (name family : String) :
    certificateCheckB (perturbed name family) perturbedIntegerRows freeNames
      winningIndices perturbedGap = true := by
  change certificateCheckB (perturbed "" "") perturbedIntegerRows freeNames
    winningIndices perturbedGap = true
  decide +kernel

theorem perturbed_uniqueB (name family : String) :
    uniqueB (analyze (perturbed name family)) = true := by
  exact certificateCheckB_sound (perturbed name family) denominator perturbedIntegerRows
    freeNames winningIndices perturbedGap (by norm_num [denominator])
    (perturbed_rows_decode name family) (perturbed_freeSubsets name family)
    (perturbed_certificate_check name family)


end fiber_005


namespace fiber_006
open FrozenEndpointPairs.fiber_006

def denominator : ℕ := 13743895347200
def freeNames : List String := ["<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>", "I1", "I3"]
def winningIndices : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 6, 0, 15, 15, 15, 0, 15, 15, 15, 0, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 12, 0, 15, 0, 15, 0, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 0, 0, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 15, 15, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 15, 0, 15, 0, 15, 3, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 15, 0, 0, 0, 15, 0, 0, 0, 15, 9, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15]
def baseGap : ℕ := 137438955722
def perturbedGap : ℕ := 137438955722
def baseIntegerRows : List IntegerRow := [
  ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>", 40819369629184⟩,
  ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B3", 13056700580240⟩,
  ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B7", 14431090120960⟩,
  ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "I3", 24051817318400⟩,
  ⟨"<<Y:I0+I1+I2>+I2>", "B1", 13606456393828⟩,
  ⟨"<<Y:I0+I1+I2>+I2>", "B5", 14843406976576⟩,
  ⟨"<<Y:I0+I1+I2>+I2>", "I1", 28862180344320⟩,
  ⟨"B0", "I1", 14293651161138⟩,
  ⟨"B2", "I3", 13056700580040⟩,
  ⟨"B4", "I1", 15118284882720⟩,
  ⟨"B6", "I3", 13881334303872⟩,
  ⟨"I1", "I3", 13194139738112⟩]
def perturbedIntegerRows : List IntegerRow := [
  ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>", 40819369629184⟩,
  ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B3", 13056700580240⟩,
  ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B7", 14431090120960⟩,
  ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "I3", 30374009337687⟩,
  ⟨"<<Y:I0+I1+I2>+I2>", "B1", 13606456393828⟩,
  ⟨"<<Y:I0+I1+I2>+I2>", "B5", 14843406976576⟩,
  ⟨"<<Y:I0+I1+I2>+I2>", "I1", 22539988325033⟩,
  ⟨"B0", "I1", 14293651161138⟩,
  ⟨"B2", "I3", 13056700580040⟩,
  ⟨"B4", "I1", 15118284882720⟩,
  ⟨"B6", "I3", 13881334303872⟩,
  ⟨"I1", "I3", 13194139738112⟩]


theorem nodes_exact (name family : String) :
    nodes (base name family) = ["<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>", "B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "I1", "I3"] := by
  apply nodes_eq_of_perm
  · change (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>", "<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B3", "<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B7", "<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "I3", "<<Y:I0+I1+I2>+I2>", "B1", "<<Y:I0+I1+I2>+I2>", "B5", "<<Y:I0+I1+I2>+I2>", "I1", "B0", "I1", "B2", "I3", "B4", "I1", "B6", "I3", "I1", "I3"] : List String).dedup.Perm ["<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>", "B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "I1", "I3"]
    decide +kernel
  · apply pairwise_string_le_of_toList
    decide +kernel


theorem base_freeSubsets (name family : String) :
    freeSubsets (base name family) = freeNames.sublists := by
  change (freeNodes (base name family)).sublists = _
  have hf : freeNodes (base name family) = freeNames := by
    change (nodes (base name family)).filter
      (fun x => !((terminalNodes (base name family)).contains x)) = freeNames
    rw [nodes_exact name family]
    dsimp only [terminalNodes,FrozenEndpointPairs.fiber_006.base]
    decide +kernel
  rw [hf]

theorem perturbed_freeSubsets (name family : String) :
    freeSubsets (perturbed name family) = freeNames.sublists := by
  change freeSubsets (base name family) = freeNames.sublists
  exact base_freeSubsets name family


theorem base_rows_decode (name family : String) :
    (base name family).weighted_edges = decodeRows denominator baseIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_006.base, decodeRows,
    denominator, baseIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem base_certificate_check (name family : String) :
    certificateCheckB (base name family) baseIntegerRows freeNames
      winningIndices baseGap = true := by
  change certificateCheckB (base "" "") baseIntegerRows freeNames
    winningIndices baseGap = true
  decide +kernel

theorem base_uniqueB (name family : String) :
    uniqueB (analyze (base name family)) = true := by
  exact certificateCheckB_sound (base name family) denominator baseIntegerRows
    freeNames winningIndices baseGap (by norm_num [denominator])
    (base_rows_decode name family) (base_freeSubsets name family)
    (base_certificate_check name family)


theorem perturbed_rows_decode (name family : String) :
    (perturbed name family).weighted_edges = decodeRows denominator perturbedIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_006.perturbed, decodeRows,
    denominator, perturbedIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem perturbed_certificate_check (name family : String) :
    certificateCheckB (perturbed name family) perturbedIntegerRows freeNames
      winningIndices perturbedGap = true := by
  change certificateCheckB (perturbed "" "") perturbedIntegerRows freeNames
    winningIndices perturbedGap = true
  decide +kernel

theorem perturbed_uniqueB (name family : String) :
    uniqueB (analyze (perturbed name family)) = true := by
  exact certificateCheckB_sound (perturbed name family) denominator perturbedIntegerRows
    freeNames winningIndices perturbedGap (by norm_num [denominator])
    (perturbed_rows_decode name family) (perturbed_freeSubsets name family)
    (perturbed_certificate_check name family)


end fiber_006


namespace fiber_007
open FrozenEndpointPairs.fiber_007

def denominator : ℕ := 6871947673600
def freeNames : List String := ["<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>", "I1", "I3"]
def winningIndices : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 6, 0, 15, 15, 15, 0, 15, 15, 15, 0, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 12, 0, 15, 0, 15, 0, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 0, 0, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 15, 15, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 15, 0, 15, 0, 15, 3, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 15, 0, 0, 0, 15, 0, 0, 0, 15, 9, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15]
def baseGap : ℕ := 68719477861
def perturbedGap : ℕ := 68719477861
def baseIntegerRows : List IntegerRow := [
  ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>", 20409684814592⟩,
  ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B3", 6528350290120⟩,
  ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B7", 7215545060480⟩,
  ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "I3", 12025908659200⟩,
  ⟨"<<Y:I0+I1+I2>+I2>", "B1", 6803228196914⟩,
  ⟨"<<Y:I0+I1+I2>+I2>", "B5", 7421703488288⟩,
  ⟨"<<Y:I0+I1+I2>+I2>", "I1", 14431090172160⟩,
  ⟨"B0", "I1", 7146825580569⟩,
  ⟨"B2", "I3", 6528350290020⟩,
  ⟨"B4", "I1", 7559142441360⟩,
  ⟨"B6", "I3", 6940667151936⟩,
  ⟨"I1", "I3", 6597069869056⟩]
def perturbedIntegerRows : List IntegerRow := [
  ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>", 22986665357742⟩,
  ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B3", 6528350290120⟩,
  ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "B7", 7215545060480⟩,
  ⟨"<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "I3", 12025908659200⟩,
  ⟨"<<Y:I0+I1+I2>+I2>", "B1", 6803228196914⟩,
  ⟨"<<Y:I0+I1+I2>+I2>", "B5", 7421703488288⟩,
  ⟨"<<Y:I0+I1+I2>+I2>", "I1", 14431090172160⟩,
  ⟨"B0", "I1", 7146825580569⟩,
  ⟨"B2", "I3", 6528350290020⟩,
  ⟨"B4", "I1", 7559142441360⟩,
  ⟨"B6", "I3", 6940667151936⟩,
  ⟨"I1", "I3", 4020089325906⟩]


theorem nodes_exact (name family : String) :
    nodes (base name family) = ["<<Y:<<Y:I0+I1+I2>+I2>+I0+I3>+I0>", "<<Y:I0+I1+I2>+I2>", "B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "I1", "I3"] := by
  change nodes (FrozenEndpointPairs.fiber_006.base name family) = _
  exact FrozenMinimizerInstances.fiber_006.nodes_exact name family


theorem base_freeSubsets (name family : String) :
    freeSubsets (base name family) = freeNames.sublists := by
  change (freeNodes (base name family)).sublists = _
  have hf : freeNodes (base name family) = freeNames := by
    change (nodes (base name family)).filter
      (fun x => !((terminalNodes (base name family)).contains x)) = freeNames
    rw [nodes_exact name family]
    dsimp only [terminalNodes,FrozenEndpointPairs.fiber_007.base]
    decide +kernel
  rw [hf]

theorem perturbed_freeSubsets (name family : String) :
    freeSubsets (perturbed name family) = freeNames.sublists := by
  change freeSubsets (base name family) = freeNames.sublists
  exact base_freeSubsets name family


theorem base_rows_decode (name family : String) :
    (base name family).weighted_edges = decodeRows denominator baseIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_007.base, decodeRows,
    denominator, baseIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem base_certificate_check (name family : String) :
    certificateCheckB (base name family) baseIntegerRows freeNames
      winningIndices baseGap = true := by
  change certificateCheckB (base "" "") baseIntegerRows freeNames
    winningIndices baseGap = true
  decide +kernel

theorem base_uniqueB (name family : String) :
    uniqueB (analyze (base name family)) = true := by
  exact certificateCheckB_sound (base name family) denominator baseIntegerRows
    freeNames winningIndices baseGap (by norm_num [denominator])
    (base_rows_decode name family) (base_freeSubsets name family)
    (base_certificate_check name family)


theorem perturbed_rows_decode (name family : String) :
    (perturbed name family).weighted_edges = decodeRows denominator perturbedIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_007.perturbed, decodeRows,
    denominator, perturbedIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem perturbed_certificate_check (name family : String) :
    certificateCheckB (perturbed name family) perturbedIntegerRows freeNames
      winningIndices perturbedGap = true := by
  change certificateCheckB (perturbed "" "") perturbedIntegerRows freeNames
    winningIndices perturbedGap = true
  decide +kernel

theorem perturbed_uniqueB (name family : String) :
    uniqueB (analyze (perturbed name family)) = true := by
  exact certificateCheckB_sound (perturbed name family) denominator perturbedIntegerRows
    freeNames winningIndices perturbedGap (by norm_num [denominator])
    (perturbed_rows_decode name family) (perturbed_freeSubsets name family)
    (perturbed_certificate_check name family)


end fiber_007


namespace fiber_008
open FrozenEndpointPairs.fiber_008

def denominator : ℕ := 6871947673600
def freeNames : List String := ["<I1+I2>", "<Y:<I1+I2>+I0+I3>", "I0"]
def winningIndices : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 3, 7, 0, 0, 0, 0, 0, 7, 1, 7, 0, 7, 0, 7, 7, 7, 7, 7, 0, 0, 0, 0, 0, 7, 0, 7, 0, 6, 0, 7, 7, 7, 7, 7, 0, 4, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]
def baseGap : ℕ := 274877684344
def perturbedGap : ℕ := 274877684344
def baseIntegerRows : List IntegerRow := [
  ⟨"<I1+I2>", "<Y:<I1+I2>+I0+I3>", 15461882488800⟩,
  ⟨"<I1+I2>", "B1", 5909874999496⟩,
  ⟨"<I1+I2>", "B2", 7009386627472⟩,
  ⟨"<I1+I2>", "B4", 3848290787616⟩,
  ⟨"<Y:<I1+I2>+I0+I3>", "B3", 7146825581344⟩,
  ⟨"<Y:<I1+I2>+I0+I3>", "I0", 15942918736352⟩,
  ⟨"B0", "I0", 7902739824740⟩,
  ⟨"B4", "I0", 3710851654944⟩,
  ⟨"B5", "I0", 7490422967424⟩]
def perturbedIntegerRows : List IntegerRow := [
  ⟨"<I1+I2>", "<Y:<I1+I2>+I0+I3>", 16527034388583⟩,
  ⟨"<I1+I2>", "B1", 5909874999496⟩,
  ⟨"<I1+I2>", "B2", 7009386627472⟩,
  ⟨"<I1+I2>", "B4", 4913442687399⟩,
  ⟨"<Y:<I1+I2>+I0+I3>", "B3", 7146825581344⟩,
  ⟨"<Y:<I1+I2>+I0+I3>", "I0", 14877766836569⟩,
  ⟨"B0", "I0", 7902739824740⟩,
  ⟨"B4", "I0", 2645699755161⟩,
  ⟨"B5", "I0", 7490422967424⟩]


theorem nodes_exact (name family : String) :
    nodes (base name family) = ["<I1+I2>", "<Y:<I1+I2>+I0+I3>", "B0", "B1", "B2", "B3", "B4", "B5", "I0"] := by
  apply nodes_eq_of_perm
  · change (["B0", "B1", "B2", "B3", "B4", "B5", "<I1+I2>", "<Y:<I1+I2>+I0+I3>", "<I1+I2>", "B1", "<I1+I2>", "B2", "<I1+I2>", "B4", "<Y:<I1+I2>+I0+I3>", "B3", "<Y:<I1+I2>+I0+I3>", "I0", "B0", "I0", "B4", "I0", "B5", "I0"] : List String).dedup.Perm ["<I1+I2>", "<Y:<I1+I2>+I0+I3>", "B0", "B1", "B2", "B3", "B4", "B5", "I0"]
    decide +kernel
  · apply pairwise_string_le_of_toList
    decide +kernel


theorem base_freeSubsets (name family : String) :
    freeSubsets (base name family) = freeNames.sublists := by
  change (freeNodes (base name family)).sublists = _
  have hf : freeNodes (base name family) = freeNames := by
    change (nodes (base name family)).filter
      (fun x => !((terminalNodes (base name family)).contains x)) = freeNames
    rw [nodes_exact name family]
    dsimp only [terminalNodes,FrozenEndpointPairs.fiber_008.base]
    decide +kernel
  rw [hf]

theorem perturbed_freeSubsets (name family : String) :
    freeSubsets (perturbed name family) = freeNames.sublists := by
  change freeSubsets (base name family) = freeNames.sublists
  exact base_freeSubsets name family


theorem base_rows_decode (name family : String) :
    (base name family).weighted_edges = decodeRows denominator baseIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_008.base, decodeRows,
    denominator, baseIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem base_certificate_check (name family : String) :
    certificateCheckB (base name family) baseIntegerRows freeNames
      winningIndices baseGap = true := by
  change certificateCheckB (base "" "") baseIntegerRows freeNames
    winningIndices baseGap = true
  decide +kernel

theorem base_uniqueB (name family : String) :
    uniqueB (analyze (base name family)) = true := by
  exact certificateCheckB_sound (base name family) denominator baseIntegerRows
    freeNames winningIndices baseGap (by norm_num [denominator])
    (base_rows_decode name family) (base_freeSubsets name family)
    (base_certificate_check name family)


theorem perturbed_rows_decode (name family : String) :
    (perturbed name family).weighted_edges = decodeRows denominator perturbedIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_008.perturbed, decodeRows,
    denominator, perturbedIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem perturbed_certificate_check (name family : String) :
    certificateCheckB (perturbed name family) perturbedIntegerRows freeNames
      winningIndices perturbedGap = true := by
  change certificateCheckB (perturbed "" "") perturbedIntegerRows freeNames
    winningIndices perturbedGap = true
  decide +kernel

theorem perturbed_uniqueB (name family : String) :
    uniqueB (analyze (perturbed name family)) = true := by
  exact certificateCheckB_sound (perturbed name family) denominator perturbedIntegerRows
    freeNames winningIndices perturbedGap (by norm_num [denominator])
    (perturbed_rows_decode name family) (perturbed_freeSubsets name family)
    (perturbed_certificate_check name family)


end fiber_008


namespace fiber_009
open FrozenEndpointPairs.fiber_009

def denominator : ℕ := 6871947673600
def freeNames : List String := ["<I0+I4>", "<Y:<I0+I4>+I1+I2>", "I1"]
def winningIndices : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 3, 7, 1, 7, 7, 7, 0, 0, 0, 6, 0, 4, 0, 7, 0, 7, 7, 7, 0, 7, 7, 7, 0, 7, 7, 7, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]
def baseGap : ℕ := 137438688372
def perturbedGap : ℕ := 137438688372
def baseIntegerRows : List IntegerRow := [
  ⟨"<I0+I4>", "<Y:<I0+I4>+I1+I2>", 16595753900344⟩,
  ⟨"<I0+I4>", "B2", 3126736146888⟩,
  ⟨"<I0+I4>", "B3", 7490422965024⟩,
  ⟨"<I0+I4>", "B4", 7490422965824⟩,
  ⟨"<Y:<I0+I4>+I1+I2>", "B1", 6459630813384⟩,
  ⟨"<Y:<I0+I4>+I1+I2>", "I1", 18038862956600⟩,
  ⟨"B0", "I1", 7696581394532⟩,
  ⟨"B2", "I1", 2851858329544⟩,
  ⟨"B5", "I1", 7627861920896⟩]
def perturbedIntegerRows : List IntegerRow := [
  ⟨"<I0+I4>", "<Y:<I0+I4>+I1+I2>", 17987323393023⟩,
  ⟨"<I0+I4>", "B2", 4518305639567⟩,
  ⟨"<I0+I4>", "B3", 7490422965024⟩,
  ⟨"<I0+I4>", "B4", 7490422965824⟩,
  ⟨"<Y:<I0+I4>+I1+I2>", "B1", 6459630813384⟩,
  ⟨"<Y:<I0+I4>+I1+I2>", "I1", 16647293463921⟩,
  ⟨"B0", "I1", 7696581394532⟩,
  ⟨"B2", "I1", 1460288836865⟩,
  ⟨"B5", "I1", 7627861920896⟩]


theorem nodes_exact (name family : String) :
    nodes (base name family) = ["<I0+I4>", "<Y:<I0+I4>+I1+I2>", "B0", "B1", "B2", "B3", "B4", "B5", "I1"] := by
  apply nodes_eq_of_perm
  · change (["B0", "B1", "B2", "B3", "B4", "B5", "<I0+I4>", "<Y:<I0+I4>+I1+I2>", "<I0+I4>", "B2", "<I0+I4>", "B3", "<I0+I4>", "B4", "<Y:<I0+I4>+I1+I2>", "B1", "<Y:<I0+I4>+I1+I2>", "I1", "B0", "I1", "B2", "I1", "B5", "I1"] : List String).dedup.Perm ["<I0+I4>", "<Y:<I0+I4>+I1+I2>", "B0", "B1", "B2", "B3", "B4", "B5", "I1"]
    decide +kernel
  · apply pairwise_string_le_of_toList
    decide +kernel


theorem base_freeSubsets (name family : String) :
    freeSubsets (base name family) = freeNames.sublists := by
  change (freeNodes (base name family)).sublists = _
  have hf : freeNodes (base name family) = freeNames := by
    change (nodes (base name family)).filter
      (fun x => !((terminalNodes (base name family)).contains x)) = freeNames
    rw [nodes_exact name family]
    dsimp only [terminalNodes,FrozenEndpointPairs.fiber_009.base]
    decide +kernel
  rw [hf]

theorem perturbed_freeSubsets (name family : String) :
    freeSubsets (perturbed name family) = freeNames.sublists := by
  change freeSubsets (base name family) = freeNames.sublists
  exact base_freeSubsets name family


theorem base_rows_decode (name family : String) :
    (base name family).weighted_edges = decodeRows denominator baseIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_009.base, decodeRows,
    denominator, baseIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem base_certificate_check (name family : String) :
    certificateCheckB (base name family) baseIntegerRows freeNames
      winningIndices baseGap = true := by
  change certificateCheckB (base "" "") baseIntegerRows freeNames
    winningIndices baseGap = true
  decide +kernel

theorem base_uniqueB (name family : String) :
    uniqueB (analyze (base name family)) = true := by
  exact certificateCheckB_sound (base name family) denominator baseIntegerRows
    freeNames winningIndices baseGap (by norm_num [denominator])
    (base_rows_decode name family) (base_freeSubsets name family)
    (base_certificate_check name family)


theorem perturbed_rows_decode (name family : String) :
    (perturbed name family).weighted_edges = decodeRows denominator perturbedIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_009.perturbed, decodeRows,
    denominator, perturbedIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem perturbed_certificate_check (name family : String) :
    certificateCheckB (perturbed name family) perturbedIntegerRows freeNames
      winningIndices perturbedGap = true := by
  change certificateCheckB (perturbed "" "") perturbedIntegerRows freeNames
    winningIndices perturbedGap = true
  decide +kernel

theorem perturbed_uniqueB (name family : String) :
    uniqueB (analyze (perturbed name family)) = true := by
  exact certificateCheckB_sound (perturbed name family) denominator perturbedIntegerRows
    freeNames winningIndices perturbedGap (by norm_num [denominator])
    (perturbed_rows_decode name family) (perturbed_freeSubsets name family)
    (perturbed_certificate_check name family)


end fiber_009


namespace fiber_010
open FrozenEndpointPairs.fiber_010

def denominator : ℕ := 13743895347200
def freeNames : List String := ["<<Y:<I0+I3>+I1+I2>+I2>", "<I0+I3>", "I1"]
def winningIndices : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 2, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 4, 0, 7, 0, 7, 7, 7, 0, 0, 0, 7, 0, 7, 7, 7, 0, 7, 7, 7, 7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 7, 7, 0, 0, 0, 7, 0, 7, 3, 7, 0, 7, 7, 7, 7, 7, 7, 7, 0, 0, 0, 5, 0, 7, 7, 7, 0, 7, 7, 7, 7, 7, 7, 7, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]
def baseGap : ℕ := 1099511003376
def perturbedGap : ℕ := 1099511003376
def baseIntegerRows : List IntegerRow := [
  ⟨"<<Y:<I0+I3>+I1+I2>+I2>", "<I0+I3>", 33054068757616⟩,
  ⟨"<<Y:<I0+I3>+I1+I2>+I2>", "B1", 15668040696008⟩,
  ⟨"<<Y:<I0+I3>+I1+I2>+I2>", "B6", 12094627911936⟩,
  ⟨"<<Y:<I0+I3>+I1+I2>+I2>", "I1", 35253092102768⟩,
  ⟨"<I0+I3>", "B2", 13606456394128⟩,
  ⟨"<I0+I3>", "B3", 5978594297232⟩,
  ⟨"<I0+I3>", "B4", 14568529069632⟩,
  ⟨"B0", "I1", 14293651161188⟩,
  ⟨"B3", "I1", 9826885352848⟩,
  ⟨"B5", "I1", 14431090117760⟩]
def perturbedIntegerRows : List IntegerRow := [
  ⟨"<<Y:<I0+I3>+I1+I2>+I2>", "<I0+I3>", 37142877801783⟩,
  ⟨"<<Y:<I0+I3>+I1+I2>+I2>", "B1", 15668040696008⟩,
  ⟨"<<Y:<I0+I3>+I1+I2>+I2>", "B6", 12094627911936⟩,
  ⟨"<<Y:<I0+I3>+I1+I2>+I2>", "I1", 31164283058601⟩,
  ⟨"<I0+I3>", "B2", 13606456394128⟩,
  ⟨"<I0+I3>", "B3", 10067403341399⟩,
  ⟨"<I0+I3>", "B4", 14568529069632⟩,
  ⟨"B0", "I1", 14293651161188⟩,
  ⟨"B3", "I1", 5738076308681⟩,
  ⟨"B5", "I1", 14431090117760⟩]


theorem nodes_exact (name family : String) :
    nodes (base name family) = ["<<Y:<I0+I3>+I1+I2>+I2>", "<I0+I3>", "B0", "B1", "B2", "B3", "B4", "B5", "B6", "I1"] := by
  apply nodes_eq_of_perm
  · change (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "<<Y:<I0+I3>+I1+I2>+I2>", "<I0+I3>", "<<Y:<I0+I3>+I1+I2>+I2>", "B1", "<<Y:<I0+I3>+I1+I2>+I2>", "B6", "<<Y:<I0+I3>+I1+I2>+I2>", "I1", "<I0+I3>", "B2", "<I0+I3>", "B3", "<I0+I3>", "B4", "B0", "I1", "B3", "I1", "B5", "I1"] : List String).dedup.Perm ["<<Y:<I0+I3>+I1+I2>+I2>", "<I0+I3>", "B0", "B1", "B2", "B3", "B4", "B5", "B6", "I1"]
    decide +kernel
  · apply pairwise_string_le_of_toList
    decide +kernel


theorem base_freeSubsets (name family : String) :
    freeSubsets (base name family) = freeNames.sublists := by
  change (freeNodes (base name family)).sublists = _
  have hf : freeNodes (base name family) = freeNames := by
    change (nodes (base name family)).filter
      (fun x => !((terminalNodes (base name family)).contains x)) = freeNames
    rw [nodes_exact name family]
    dsimp only [terminalNodes,FrozenEndpointPairs.fiber_010.base]
    decide +kernel
  rw [hf]

theorem perturbed_freeSubsets (name family : String) :
    freeSubsets (perturbed name family) = freeNames.sublists := by
  change freeSubsets (base name family) = freeNames.sublists
  exact base_freeSubsets name family


theorem base_rows_decode (name family : String) :
    (base name family).weighted_edges = decodeRows denominator baseIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_010.base, decodeRows,
    denominator, baseIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem base_certificate_check (name family : String) :
    certificateCheckB (base name family) baseIntegerRows freeNames
      winningIndices baseGap = true := by
  change certificateCheckB (base "" "") baseIntegerRows freeNames
    winningIndices baseGap = true
  decide +kernel

theorem base_uniqueB (name family : String) :
    uniqueB (analyze (base name family)) = true := by
  exact certificateCheckB_sound (base name family) denominator baseIntegerRows
    freeNames winningIndices baseGap (by norm_num [denominator])
    (base_rows_decode name family) (base_freeSubsets name family)
    (base_certificate_check name family)


theorem perturbed_rows_decode (name family : String) :
    (perturbed name family).weighted_edges = decodeRows denominator perturbedIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_010.perturbed, decodeRows,
    denominator, perturbedIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem perturbed_certificate_check (name family : String) :
    certificateCheckB (perturbed name family) perturbedIntegerRows freeNames
      winningIndices perturbedGap = true := by
  change certificateCheckB (perturbed "" "") perturbedIntegerRows freeNames
    winningIndices perturbedGap = true
  decide +kernel

theorem perturbed_uniqueB (name family : String) :
    uniqueB (analyze (perturbed name family)) = true := by
  exact certificateCheckB_sound (perturbed name family) denominator perturbedIntegerRows
    freeNames winningIndices perturbedGap (by norm_num [denominator])
    (perturbed_rows_decode name family) (perturbed_freeSubsets name family)
    (perturbed_certificate_check name family)


end fiber_010


namespace fiber_011
open FrozenEndpointPairs.fiber_011

def denominator : ℕ := 13743895347200
def freeNames : List String := ["<Y:I0+I1+I3>", "I0", "I1", "I2"]
def winningIndices : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 15, 15, 15, 0, 2, 0, 2, 0, 15, 15, 15, 0, 3, 7, 7, 15, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 13, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 5, 7, 15, 15, 15, 15, 0, 0, 0, 0, 0, 15, 15, 15, 0, 7, 7, 7, 15, 15, 15, 15, 0, 2, 0, 7, 15, 15, 15, 15, 7, 7, 7, 7, 15, 15, 15, 15, 0, 0, 0, 0, 8, 8, 8, 8, 0, 0, 0, 0, 8, 15, 13, 15, 0, 0, 0, 0, 8, 8, 8, 15, 0, 0, 0, 15, 15, 15, 15, 15, 0, 0, 0, 0, 8, 10, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 2, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 0, 8, 8, 12, 15, 0, 0, 0, 15, 13, 15, 13, 15, 0, 0, 0, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15]
def baseGap : ℕ := 137438948422
def perturbedGap : ℕ := 137438948422
def baseIntegerRows : List IntegerRow := [
  ⟨"<Y:I0+I1+I3>", "B3", 13743895347600⟩,
  ⟨"<Y:I0+I1+I3>", "I0", 20615843276400⟩,
  ⟨"<Y:I0+I1+I3>", "I1", 21577916129904⟩,
  ⟨"B0", "I0", 12094627905586⟩,
  ⟨"B1", "I1", 12369505812580⟩,
  ⟨"B2", "I2", 14843406975176⟩,
  ⟨"B4", "I0", 8108898076048⟩,
  ⟨"B4", "I1", 4672924597648⟩,
  ⟨"B5", "I0", 14705968023104⟩,
  ⟨"B6", "I1", 12919261629568⟩,
  ⟨"B7", "I2", 13606456400128⟩,
  ⟨"I0", "I2", 13743895360000⟩,
  ⟨"I1", "I2", 14293651263488⟩]
def perturbedIntegerRows : List IntegerRow := [
  ⟨"<Y:I0+I1+I3>", "B3", 13743895347600⟩,
  ⟨"<Y:I0+I1+I3>", "I0", 20615843276400⟩,
  ⟨"<Y:I0+I1+I3>", "I1", 21577916129904⟩,
  ⟨"B0", "I0", 12094627905586⟩,
  ⟨"B1", "I1", 12369505812580⟩,
  ⟨"B2", "I2", 14843406975176⟩,
  ⟨"B4", "I0", 8246337162995⟩,
  ⟨"B4", "I1", 4535485510701⟩,
  ⟨"B5", "I0", 14705968023104⟩,
  ⟨"B6", "I1", 12919261629568⟩,
  ⟨"B7", "I2", 13606456400128⟩,
  ⟨"I0", "I2", 13881334446947⟩,
  ⟨"I1", "I2", 14156212176541⟩]


theorem nodes_exact (name family : String) :
    nodes (base name family) = ["<Y:I0+I1+I3>", "B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "I0", "I1", "I2"] := by
  apply nodes_eq_of_perm
  · change (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "<Y:I0+I1+I3>", "B3", "<Y:I0+I1+I3>", "I0", "<Y:I0+I1+I3>", "I1", "B0", "I0", "B1", "I1", "B2", "I2", "B4", "I0", "B4", "I1", "B5", "I0", "B6", "I1", "B7", "I2", "I0", "I2", "I1", "I2"] : List String).dedup.Perm ["<Y:I0+I1+I3>", "B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "I0", "I1", "I2"]
    decide +kernel
  · apply pairwise_string_le_of_toList
    decide +kernel


theorem base_freeSubsets (name family : String) :
    freeSubsets (base name family) = freeNames.sublists := by
  change (freeNodes (base name family)).sublists = _
  have hf : freeNodes (base name family) = freeNames := by
    change (nodes (base name family)).filter
      (fun x => !((terminalNodes (base name family)).contains x)) = freeNames
    rw [nodes_exact name family]
    dsimp only [terminalNodes,FrozenEndpointPairs.fiber_011.base]
    decide +kernel
  rw [hf]

theorem perturbed_freeSubsets (name family : String) :
    freeSubsets (perturbed name family) = freeNames.sublists := by
  change freeSubsets (base name family) = freeNames.sublists
  exact base_freeSubsets name family


theorem base_rows_decode (name family : String) :
    (base name family).weighted_edges = decodeRows denominator baseIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_011.base, decodeRows,
    denominator, baseIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem base_certificate_check (name family : String) :
    certificateCheckB (base name family) baseIntegerRows freeNames
      winningIndices baseGap = true := by
  change certificateCheckB (base "" "") baseIntegerRows freeNames
    winningIndices baseGap = true
  decide +kernel

theorem base_uniqueB (name family : String) :
    uniqueB (analyze (base name family)) = true := by
  exact certificateCheckB_sound (base name family) denominator baseIntegerRows
    freeNames winningIndices baseGap (by norm_num [denominator])
    (base_rows_decode name family) (base_freeSubsets name family)
    (base_certificate_check name family)


theorem perturbed_rows_decode (name family : String) :
    (perturbed name family).weighted_edges = decodeRows denominator perturbedIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_011.perturbed, decodeRows,
    denominator, perturbedIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem perturbed_certificate_check (name family : String) :
    certificateCheckB (perturbed name family) perturbedIntegerRows freeNames
      winningIndices perturbedGap = true := by
  change certificateCheckB (perturbed "" "") perturbedIntegerRows freeNames
    winningIndices perturbedGap = true
  decide +kernel

theorem perturbed_uniqueB (name family : String) :
    uniqueB (analyze (perturbed name family)) = true := by
  exact certificateCheckB_sound (perturbed name family) denominator perturbedIntegerRows
    freeNames winningIndices perturbedGap (by norm_num [denominator])
    (perturbed_rows_decode name family) (perturbed_freeSubsets name family)
    (perturbed_certificate_check name family)


end fiber_011


namespace fiber_012
open FrozenEndpointPairs.fiber_012

def denominator : ℕ := 27487790694400
def freeNames : List String := ["<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>", "I1", "I3"]
def winningIndices : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 7, 7, 7, 15, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 7, 3, 7, 15, 15, 15, 15, 0, 0, 0, 5, 0, 15, 15, 15, 0, 7, 7, 7, 15, 15, 15, 15, 0, 7, 7, 7, 15, 15, 15, 15, 7, 7, 7, 7, 15, 15, 15, 15, 0, 0, 0, 0, 8, 8, 8, 8, 0, 0, 0, 0, 8, 8, 8, 15, 0, 0, 0, 0, 8, 8, 8, 15, 0, 0, 0, 15, 10, 15, 15, 15, 0, 0, 0, 0, 8, 12, 8, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 15, 8, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 0, 8, 8, 8, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 15, 8, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15]
def baseGap : ℕ := 549755806788
def perturbedGap : ℕ := 549755806788
def baseIntegerRows : List IntegerRow := [
  ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>", 51402169443328⟩,
  ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "B1", 25013889532104⟩,
  ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "B6", 28862180235520⟩,
  ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "I1", 57999239389184⟩,
  ⟨"<I0+I4>", "B3", 29137058136864⟩,
  ⟨"<I0+I4>", "B4", 23364622091840⟩,
  ⟨"<I0+I4>", "I3", 25838523303936⟩,
  ⟨"B0", "I1", 24464133718116⟩,
  ⟨"B2", "I3", 26388279067024⟩,
  ⟨"B5", "I1", 29137058139264⟩,
  ⟨"B7", "I3", 28587302334976⟩,
  ⟨"I1", "I3", 24464134127616⟩]
def perturbedIntegerRows : List IntegerRow := [
  ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>", 58617714858183⟩,
  ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "B1", 25013889532104⟩,
  ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "B6", 28862180235520⟩,
  ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "I1", 50783693974329⟩,
  ⟨"<I0+I4>", "B3", 29137058136864⟩,
  ⟨"<I0+I4>", "B4", 23364622091840⟩,
  ⟨"<I0+I4>", "I3", 33054068718791⟩,
  ⟨"B0", "I1", 24464133718116⟩,
  ⟨"B2", "I3", 26388279067024⟩,
  ⟨"B5", "I1", 29137058139264⟩,
  ⟨"B7", "I3", 28587302334976⟩,
  ⟨"I1", "I3", 17248588712761⟩]


theorem nodes_exact (name family : String) :
    nodes (base name family) = ["<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>", "B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "I1", "I3"] := by
  apply nodes_eq_of_perm
  · change (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>", "<<Y:<I0+I4>+I1+I2>+I2>", "B1", "<<Y:<I0+I4>+I1+I2>+I2>", "B6", "<<Y:<I0+I4>+I1+I2>+I2>", "I1", "<I0+I4>", "B3", "<I0+I4>", "B4", "<I0+I4>", "I3", "B0", "I1", "B2", "I3", "B5", "I1", "B7", "I3", "I1", "I3"] : List String).dedup.Perm ["<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>", "B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "I1", "I3"]
    decide +kernel
  · apply pairwise_string_le_of_toList
    decide +kernel


theorem base_freeSubsets (name family : String) :
    freeSubsets (base name family) = freeNames.sublists := by
  change (freeNodes (base name family)).sublists = _
  have hf : freeNodes (base name family) = freeNames := by
    change (nodes (base name family)).filter
      (fun x => !((terminalNodes (base name family)).contains x)) = freeNames
    rw [nodes_exact name family]
    dsimp only [terminalNodes,FrozenEndpointPairs.fiber_012.base]
    decide +kernel
  rw [hf]

theorem perturbed_freeSubsets (name family : String) :
    freeSubsets (perturbed name family) = freeNames.sublists := by
  change freeSubsets (base name family) = freeNames.sublists
  exact base_freeSubsets name family


theorem base_rows_decode (name family : String) :
    (base name family).weighted_edges = decodeRows denominator baseIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_012.base, decodeRows,
    denominator, baseIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem base_certificate_check (name family : String) :
    certificateCheckB (base name family) baseIntegerRows freeNames
      winningIndices baseGap = true := by
  change certificateCheckB (base "" "") baseIntegerRows freeNames
    winningIndices baseGap = true
  decide +kernel

theorem base_uniqueB (name family : String) :
    uniqueB (analyze (base name family)) = true := by
  exact certificateCheckB_sound (base name family) denominator baseIntegerRows
    freeNames winningIndices baseGap (by norm_num [denominator])
    (base_rows_decode name family) (base_freeSubsets name family)
    (base_certificate_check name family)


theorem perturbed_rows_decode (name family : String) :
    (perturbed name family).weighted_edges = decodeRows denominator perturbedIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_012.perturbed, decodeRows,
    denominator, perturbedIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem perturbed_certificate_check (name family : String) :
    certificateCheckB (perturbed name family) perturbedIntegerRows freeNames
      winningIndices perturbedGap = true := by
  change certificateCheckB (perturbed "" "") perturbedIntegerRows freeNames
    winningIndices perturbedGap = true
  decide +kernel

theorem perturbed_uniqueB (name family : String) :
    uniqueB (analyze (perturbed name family)) = true := by
  exact certificateCheckB_sound (perturbed name family) denominator perturbedIntegerRows
    freeNames winningIndices perturbedGap (by norm_num [denominator])
    (perturbed_rows_decode name family) (perturbed_freeSubsets name family)
    (perturbed_certificate_check name family)


end fiber_012


namespace fiber_013
open FrozenEndpointPairs.fiber_013

def denominator : ℕ := 27487790694400
def freeNames : List String := ["<<Y:I0+I1+I3>+I3>", "I0", "I1", "I2"]
def winningIndices : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 4, 0, 4, 0, 7, 15, 15, 0, 0, 0, 0, 0, 7, 0, 15, 0, 7, 0, 15, 7, 7, 15, 15, 0, 0, 8, 8, 0, 0, 8, 8, 0, 0, 8, 8, 0, 15, 8, 15, 0, 0, 8, 8, 0, 15, 8, 15, 0, 15, 10, 15, 15, 15, 15, 15, 0, 0, 8, 12, 0, 15, 15, 15, 0, 15, 8, 15, 15, 15, 15, 15, 0, 15, 8, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 15, 0, 0, 0, 0, 0, 7, 0, 15, 0, 0, 0, 15, 3, 7, 15, 15, 0, 0, 0, 0, 0, 5, 0, 15, 0, 7, 0, 15, 7, 7, 15, 15, 0, 7, 0, 15, 7, 7, 15, 15, 7, 7, 15, 15, 7, 7, 15, 15, 0, 0, 8, 8, 0, 15, 8, 15, 0, 15, 8, 15, 15, 15, 15, 15, 0, 0, 8, 15, 11, 15, 11, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 15, 8, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15]
def baseGap : ℕ := 549755601388
def perturbedGap : ℕ := 549755601388
def baseIntegerRows : List IntegerRow := [
  ⟨"<<Y:I0+I1+I3>+I3>", "B2", 27762668601744⟩,
  ⟨"<<Y:I0+I1+I3>+I3>", "B7", 25838523265536⟩,
  ⟨"<<Y:I0+I1+I3>+I3>", "I0", 45629733064304⟩,
  ⟨"<<Y:I0+I1+I3>+I3>", "I1", 45629733422704⟩,
  ⟨"B0", "I1", 26938034880612⟩,
  ⟨"B1", "I2", 26663156973768⟩,
  ⟨"B3", "I0", 11269993826704⟩,
  ⟨"B3", "I1", 15118285240720⟩,
  ⟨"B4", "I0", 24464133719616⟩,
  ⟨"B5", "I1", 27762668604544⟩,
  ⟨"B6", "I2", 30786325584128⟩,
  ⟨"I0", "I2", 25838523278336⟩,
  ⟨"I1", "I2", 23364622295040⟩]
def perturbedIntegerRows : List IntegerRow := [
  ⟨"<<Y:I0+I1+I3>+I3>", "B2", 27762668601744⟩,
  ⟨"<<Y:I0+I1+I3>+I3>", "B7", 25838523265536⟩,
  ⟨"<<Y:I0+I1+I3>+I3>", "I0", 60335701800958⟩,
  ⟨"<<Y:I0+I1+I3>+I3>", "I1", 45629733422704⟩,
  ⟨"B0", "I1", 26938034880612⟩,
  ⟨"B1", "I2", 26663156973768⟩,
  ⟨"B3", "I0", 18622978195031⟩,
  ⟨"B3", "I1", 7765300872393⟩,
  ⟨"B4", "I0", 24464133719616⟩,
  ⟨"B5", "I1", 27762668604544⟩,
  ⟨"B6", "I2", 30786325584128⟩,
  ⟨"I0", "I2", 33191507646663⟩,
  ⟨"I1", "I2", 16011637926713⟩]


theorem nodes_exact (name family : String) :
    nodes (base name family) = ["<<Y:I0+I1+I3>+I3>", "B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "I0", "I1", "I2"] := by
  apply nodes_eq_of_perm
  · change (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "<<Y:I0+I1+I3>+I3>", "B2", "<<Y:I0+I1+I3>+I3>", "B7", "<<Y:I0+I1+I3>+I3>", "I0", "<<Y:I0+I1+I3>+I3>", "I1", "B0", "I1", "B1", "I2", "B3", "I0", "B3", "I1", "B4", "I0", "B5", "I1", "B6", "I2", "I0", "I2", "I1", "I2"] : List String).dedup.Perm ["<<Y:I0+I1+I3>+I3>", "B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "I0", "I1", "I2"]
    decide +kernel
  · apply pairwise_string_le_of_toList
    decide +kernel


theorem base_freeSubsets (name family : String) :
    freeSubsets (base name family) = freeNames.sublists := by
  change (freeNodes (base name family)).sublists = _
  have hf : freeNodes (base name family) = freeNames := by
    change (nodes (base name family)).filter
      (fun x => !((terminalNodes (base name family)).contains x)) = freeNames
    rw [nodes_exact name family]
    dsimp only [terminalNodes,FrozenEndpointPairs.fiber_013.base]
    decide +kernel
  rw [hf]

theorem perturbed_freeSubsets (name family : String) :
    freeSubsets (perturbed name family) = freeNames.sublists := by
  change freeSubsets (base name family) = freeNames.sublists
  exact base_freeSubsets name family


theorem base_rows_decode (name family : String) :
    (base name family).weighted_edges = decodeRows denominator baseIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_013.base, decodeRows,
    denominator, baseIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem base_certificate_check (name family : String) :
    certificateCheckB (base name family) baseIntegerRows freeNames
      winningIndices baseGap = true := by
  change certificateCheckB (base "" "") baseIntegerRows freeNames
    winningIndices baseGap = true
  decide +kernel

theorem base_uniqueB (name family : String) :
    uniqueB (analyze (base name family)) = true := by
  exact certificateCheckB_sound (base name family) denominator baseIntegerRows
    freeNames winningIndices baseGap (by norm_num [denominator])
    (base_rows_decode name family) (base_freeSubsets name family)
    (base_certificate_check name family)


theorem perturbed_rows_decode (name family : String) :
    (perturbed name family).weighted_edges = decodeRows denominator perturbedIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_013.perturbed, decodeRows,
    denominator, perturbedIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem perturbed_certificate_check (name family : String) :
    certificateCheckB (perturbed name family) perturbedIntegerRows freeNames
      winningIndices perturbedGap = true := by
  change certificateCheckB (perturbed "" "") perturbedIntegerRows freeNames
    winningIndices perturbedGap = true
  decide +kernel

theorem perturbed_uniqueB (name family : String) :
    uniqueB (analyze (perturbed name family)) = true := by
  exact certificateCheckB_sound (perturbed name family) denominator perturbedIntegerRows
    freeNames winningIndices perturbedGap (by norm_num [denominator])
    (perturbed_rows_decode name family) (perturbed_freeSubsets name family)
    (perturbed_certificate_check name family)


end fiber_013


namespace fiber_014
open FrozenEndpointPairs.fiber_014

def denominator : ℕ := 27487790694400
def freeNames : List String := ["<<Y:I0+I1+I3>+I3>", "I0", "I1", "I2"]
def winningIndices : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4, 0, 7, 0, 15, 0, 0, 0, 15, 0, 7, 15, 15, 0, 7, 15, 15, 7, 7, 15, 15, 0, 0, 8, 8, 0, 0, 8, 8, 0, 0, 8, 8, 0, 0, 8, 15, 0, 0, 8, 8, 0, 0, 8, 15, 0, 15, 10, 15, 15, 15, 15, 15, 0, 0, 8, 12, 0, 15, 8, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 7, 0, 15, 3, 7, 15, 15, 0, 0, 0, 0, 0, 5, 0, 15, 0, 7, 15, 15, 7, 7, 15, 15, 0, 7, 15, 15, 7, 7, 15, 15, 7, 7, 15, 15, 7, 7, 15, 15, 0, 0, 8, 8, 0, 0, 8, 15, 0, 0, 8, 15, 0, 15, 15, 15, 0, 15, 8, 15, 11, 15, 11, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 15, 8, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15]
def baseGap : ℕ := 274877211144
def perturbedGap : ℕ := 274877211144
def baseIntegerRows : List IntegerRow := [
  ⟨"<<Y:I0+I1+I3>+I3>", "B2", 24739011625360⟩,
  ⟨"<<Y:I0+I1+I3>+I3>", "B7", 25838523265536⟩,
  ⟨"<<Y:I0+I1+I3>+I3>", "I0", 40544491785840⟩,
  ⟨"<<Y:I0+I1+I3>+I3>", "I1", 42468637492848⟩,
  ⟨"B0", "I1", 26663156973668⟩,
  ⟨"B1", "I2", 27762668601544⟩,
  ⟨"B3", "I0", 14431089756560⟩,
  ⟨"B3", "I1", 14156212566416⟩,
  ⟨"B4", "I0", 29411936044608⟩,
  ⟨"B5", "I1", 31061203487872⟩,
  ⟨"B6", "I2", 31061203491072⟩,
  ⟨"I0", "I2", 25013889557504⟩,
  ⟨"I1", "I2", 26113401364480⟩]
def perturbedIntegerRows : List IntegerRow := [
  ⟨"<<Y:I0+I1+I3>+I3>", "B2", 24739011625360⟩,
  ⟨"<<Y:I0+I1+I3>+I3>", "B7", 25838523265536⟩,
  ⟨"<<Y:I0+I1+I3>+I3>", "I0", 53051437266942⟩,
  ⟨"<<Y:I0+I1+I3>+I3>", "I1", 42468637492848⟩,
  ⟨"B0", "I1", 26663156973668⟩,
  ⟨"B1", "I2", 27762668601544⟩,
  ⟨"B3", "I0", 20684562497111⟩,
  ⟨"B3", "I1", 7902739825865⟩,
  ⟨"B4", "I0", 29411936044608⟩,
  ⟨"B5", "I1", 31061203487872⟩,
  ⟨"B6", "I2", 31061203491072⟩,
  ⟨"I0", "I2", 31267362298055⟩,
  ⟨"I1", "I2", 19859928623929⟩]


theorem nodes_exact (name family : String) :
    nodes (base name family) = ["<<Y:I0+I1+I3>+I3>", "B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "I0", "I1", "I2"] := by
  change nodes (FrozenEndpointPairs.fiber_013.base name family) = _
  exact FrozenMinimizerInstances.fiber_013.nodes_exact name family


theorem base_freeSubsets (name family : String) :
    freeSubsets (base name family) = freeNames.sublists := by
  change (freeNodes (base name family)).sublists = _
  have hf : freeNodes (base name family) = freeNames := by
    change (nodes (base name family)).filter
      (fun x => !((terminalNodes (base name family)).contains x)) = freeNames
    rw [nodes_exact name family]
    dsimp only [terminalNodes,FrozenEndpointPairs.fiber_014.base]
    decide +kernel
  rw [hf]

theorem perturbed_freeSubsets (name family : String) :
    freeSubsets (perturbed name family) = freeNames.sublists := by
  change freeSubsets (base name family) = freeNames.sublists
  exact base_freeSubsets name family


theorem base_rows_decode (name family : String) :
    (base name family).weighted_edges = decodeRows denominator baseIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_014.base, decodeRows,
    denominator, baseIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem base_certificate_check (name family : String) :
    certificateCheckB (base name family) baseIntegerRows freeNames
      winningIndices baseGap = true := by
  change certificateCheckB (base "" "") baseIntegerRows freeNames
    winningIndices baseGap = true
  decide +kernel

theorem base_uniqueB (name family : String) :
    uniqueB (analyze (base name family)) = true := by
  exact certificateCheckB_sound (base name family) denominator baseIntegerRows
    freeNames winningIndices baseGap (by norm_num [denominator])
    (base_rows_decode name family) (base_freeSubsets name family)
    (base_certificate_check name family)


theorem perturbed_rows_decode (name family : String) :
    (perturbed name family).weighted_edges = decodeRows denominator perturbedIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_014.perturbed, decodeRows,
    denominator, perturbedIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem perturbed_certificate_check (name family : String) :
    certificateCheckB (perturbed name family) perturbedIntegerRows freeNames
      winningIndices perturbedGap = true := by
  change certificateCheckB (perturbed "" "") perturbedIntegerRows freeNames
    winningIndices perturbedGap = true
  decide +kernel

theorem perturbed_uniqueB (name family : String) :
    uniqueB (analyze (perturbed name family)) = true := by
  exact certificateCheckB_sound (perturbed name family) denominator perturbedIntegerRows
    freeNames winningIndices perturbedGap (by norm_num [denominator])
    (perturbed_rows_decode name family) (perturbed_freeSubsets name family)
    (perturbed_certificate_check name family)


end fiber_014


namespace fiber_015
open FrozenEndpointPairs.fiber_015

def denominator : ℕ := 6871947673600
def freeNames : List String := ["<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>", "I1", "I3"]
def winningIndices : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 15, 0, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 15, 3, 15, 0, 15, 15, 15, 0, 0, 0, 5, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 10, 15, 15, 15, 0, 0, 0, 15, 0, 12, 0, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 15, 0, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15]
def baseGap : ℕ := 68719475661
def perturbedGap : ℕ := 68719475661
def baseIntegerRows : List IntegerRow := [
  ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>", 13606456604928⟩,
  ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "B1", 6871947673650⟩,
  ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "B6", 7284264535616⟩,
  ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "I1", 13881334556672⟩,
  ⟨"<I0+I4>", "B3", 6116033429704⟩,
  ⟨"<I0+I4>", "B4", 6459630813584⟩,
  ⟨"<I0+I4>", "I3", 6253472395776⟩,
  ⟨"B0", "I1", 7352984010777⟩,
  ⟨"B2", "I3", 7146825580644⟩,
  ⟨"B5", "I1", 6871947674400⟩,
  ⟨"B7", "I3", 6116033432704⟩,
  ⟨"I1", "I3", 7902739927040⟩]
def perturbedIntegerRows : List IntegerRow := [
  ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>", 13606456604928⟩,
  ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "B1", 6871947673650⟩,
  ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "B6", 7284264535616⟩,
  ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "I1", 14328011211406⟩,
  ⟨"<I0+I4>", "B3", 6116033429704⟩,
  ⟨"<I0+I4>", "B4", 6459630813584⟩,
  ⟨"<I0+I4>", "I3", 5806795741042⟩,
  ⟨"B0", "I1", 7352984010777⟩,
  ⟨"B2", "I3", 7146825580644⟩,
  ⟨"B5", "I1", 6871947674400⟩,
  ⟨"B7", "I3", 6116033432704⟩,
  ⟨"I1", "I3", 7902739927040⟩]


theorem nodes_exact (name family : String) :
    nodes (base name family) = ["<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>", "B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "I1", "I3"] := by
  change nodes (FrozenEndpointPairs.fiber_012.base name family) = _
  exact FrozenMinimizerInstances.fiber_012.nodes_exact name family


theorem base_freeSubsets (name family : String) :
    freeSubsets (base name family) = freeNames.sublists := by
  change (freeNodes (base name family)).sublists = _
  have hf : freeNodes (base name family) = freeNames := by
    change (nodes (base name family)).filter
      (fun x => !((terminalNodes (base name family)).contains x)) = freeNames
    rw [nodes_exact name family]
    dsimp only [terminalNodes,FrozenEndpointPairs.fiber_015.base]
    decide +kernel
  rw [hf]

theorem perturbed_freeSubsets (name family : String) :
    freeSubsets (perturbed name family) = freeNames.sublists := by
  change freeSubsets (base name family) = freeNames.sublists
  exact base_freeSubsets name family


theorem base_rows_decode (name family : String) :
    (base name family).weighted_edges = decodeRows denominator baseIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_015.base, decodeRows,
    denominator, baseIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem base_certificate_check (name family : String) :
    certificateCheckB (base name family) baseIntegerRows freeNames
      winningIndices baseGap = true := by
  change certificateCheckB (base "" "") baseIntegerRows freeNames
    winningIndices baseGap = true
  decide +kernel

theorem base_uniqueB (name family : String) :
    uniqueB (analyze (base name family)) = true := by
  exact certificateCheckB_sound (base name family) denominator baseIntegerRows
    freeNames winningIndices baseGap (by norm_num [denominator])
    (base_rows_decode name family) (base_freeSubsets name family)
    (base_certificate_check name family)


theorem perturbed_rows_decode (name family : String) :
    (perturbed name family).weighted_edges = decodeRows denominator perturbedIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_015.perturbed, decodeRows,
    denominator, perturbedIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem perturbed_certificate_check (name family : String) :
    certificateCheckB (perturbed name family) perturbedIntegerRows freeNames
      winningIndices perturbedGap = true := by
  change certificateCheckB (perturbed "" "") perturbedIntegerRows freeNames
    winningIndices perturbedGap = true
  decide +kernel

theorem perturbed_uniqueB (name family : String) :
    uniqueB (analyze (perturbed name family)) = true := by
  exact certificateCheckB_sound (perturbed name family) denominator perturbedIntegerRows
    freeNames winningIndices perturbedGap (by norm_num [denominator])
    (perturbed_rows_decode name family) (perturbed_freeSubsets name family)
    (perturbed_certificate_check name family)


end fiber_015


namespace fiber_016
open FrozenEndpointPairs.fiber_016

def denominator : ℕ := 6871947673600
def freeNames : List String := ["<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>", "I1", "I3"]
def winningIndices : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 15, 0, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 15, 3, 15, 0, 15, 15, 15, 0, 0, 0, 5, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 10, 15, 15, 15, 0, 0, 0, 15, 0, 12, 0, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 15, 0, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15]
def baseGap : ℕ := 68719475661
def perturbedGap : ℕ := 68719475661
def baseIntegerRows : List IntegerRow := [
  ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>", 13606456604928⟩,
  ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "B1", 6871947673650⟩,
  ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "B6", 7284264535616⟩,
  ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "I1", 13881334556672⟩,
  ⟨"<I0+I4>", "B3", 6116033429704⟩,
  ⟨"<I0+I4>", "B4", 6459630813584⟩,
  ⟨"<I0+I4>", "I3", 6253472395776⟩,
  ⟨"B0", "I1", 7352984010777⟩,
  ⟨"B2", "I3", 7146825580644⟩,
  ⟨"B5", "I1", 6871947674400⟩,
  ⟨"B7", "I3", 6116033432704⟩,
  ⟨"I1", "I3", 7902739927040⟩]
def perturbedIntegerRows : List IntegerRow := [
  ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>", 14053133259662⟩,
  ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "B1", 6871947673650⟩,
  ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "B6", 7284264535616⟩,
  ⟨"<<Y:<I0+I4>+I1+I2>+I2>", "I1", 13881334556672⟩,
  ⟨"<I0+I4>", "B3", 6116033429704⟩,
  ⟨"<I0+I4>", "B4", 6459630813584⟩,
  ⟨"<I0+I4>", "I3", 6253472395776⟩,
  ⟨"B0", "I1", 7352984010777⟩,
  ⟨"B2", "I3", 7146825580644⟩,
  ⟨"B5", "I1", 6871947674400⟩,
  ⟨"B7", "I3", 6116033432704⟩,
  ⟨"I1", "I3", 7456063272306⟩]


theorem nodes_exact (name family : String) :
    nodes (base name family) = ["<<Y:<I0+I4>+I1+I2>+I2>", "<I0+I4>", "B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "I1", "I3"] := by
  change nodes (FrozenEndpointPairs.fiber_012.base name family) = _
  exact FrozenMinimizerInstances.fiber_012.nodes_exact name family


theorem base_freeSubsets (name family : String) :
    freeSubsets (base name family) = freeNames.sublists := by
  change (freeNodes (base name family)).sublists = _
  have hf : freeNodes (base name family) = freeNames := by
    change (nodes (base name family)).filter
      (fun x => !((terminalNodes (base name family)).contains x)) = freeNames
    rw [nodes_exact name family]
    dsimp only [terminalNodes,FrozenEndpointPairs.fiber_016.base]
    decide +kernel
  rw [hf]

theorem perturbed_freeSubsets (name family : String) :
    freeSubsets (perturbed name family) = freeNames.sublists := by
  change freeSubsets (base name family) = freeNames.sublists
  exact base_freeSubsets name family


theorem base_rows_decode (name family : String) :
    (base name family).weighted_edges = decodeRows denominator baseIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_016.base, decodeRows,
    denominator, baseIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem base_certificate_check (name family : String) :
    certificateCheckB (base name family) baseIntegerRows freeNames
      winningIndices baseGap = true := by
  change certificateCheckB (FrozenEndpointPairs.fiber_015.base name family)
    FrozenMinimizerInstances.fiber_015.baseIntegerRows FrozenMinimizerInstances.fiber_015.freeNames
    FrozenMinimizerInstances.fiber_015.winningIndices FrozenMinimizerInstances.fiber_015.baseGap = true
  exact FrozenMinimizerInstances.fiber_015.base_certificate_check name family

theorem base_uniqueB (name family : String) :
    uniqueB (analyze (base name family)) = true := by
  exact certificateCheckB_sound (base name family) denominator baseIntegerRows
    freeNames winningIndices baseGap (by norm_num [denominator])
    (base_rows_decode name family) (base_freeSubsets name family)
    (base_certificate_check name family)


theorem perturbed_rows_decode (name family : String) :
    (perturbed name family).weighted_edges = decodeRows denominator perturbedIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_016.perturbed, decodeRows,
    denominator, perturbedIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem perturbed_certificate_check (name family : String) :
    certificateCheckB (perturbed name family) perturbedIntegerRows freeNames
      winningIndices perturbedGap = true := by
  change certificateCheckB (perturbed "" "") perturbedIntegerRows freeNames
    winningIndices perturbedGap = true
  decide +kernel

theorem perturbed_uniqueB (name family : String) :
    uniqueB (analyze (perturbed name family)) = true := by
  exact certificateCheckB_sound (perturbed name family) denominator perturbedIntegerRows
    freeNames winningIndices perturbedGap (by norm_num [denominator])
    (perturbed_rows_decode name family) (perturbed_freeSubsets name family)
    (perturbed_certificate_check name family)


end fiber_016


namespace fiber_017
open FrozenEndpointPairs.fiber_017

def denominator : ℕ := 27487790694400
def freeNames : List String := ["<<Y:I0+I1+I2>+I2>", "I0", "I1", "I3"]
def winningIndices : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 4, 0, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 15, 11, 15, 0, 0, 3, 15, 0, 15, 15, 15, 0, 0, 0, 5, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 10, 15, 15, 15, 0, 0, 0, 15, 0, 12, 15, 15, 0, 4, 0, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 15, 11, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15]
def baseGap : ℕ := 274877914644
def perturbedGap : ℕ := 274877914644
def baseIntegerRows : List IntegerRow := [
  ⟨"<<Y:I0+I1+I2>+I2>", "B1", 29961691857096⟩,
  ⟨"<<Y:I0+I1+I2>+I2>", "B6", 28037546514688⟩,
  ⟨"<<Y:I0+I1+I2>+I2>", "I0", 46454366759536⟩,
  ⟨"<<Y:I0+I1+I2>+I2>", "I1", 44805099497072⟩,
  ⟨"B0", "I1", 29686813950052⟩,
  ⟨"B2", "I3", 28587302322576⟩,
  ⟨"B3", "I0", 12644383361424⟩,
  ⟨"B3", "I1", 14293651519888⟩,
  ⟨"B4", "I0", 28037546509888⟩,
  ⟨"B5", "I1", 30236569767040⟩,
  ⟨"B7", "I3", 24189255823872⟩,
  ⟨"I0", "I3", 29961691908096⟩,
  ⟨"I1", "I3", 25563645755392⟩]
def perturbedIntegerRows : List IntegerRow := [
  ⟨"<<Y:I0+I1+I2>+I2>", "B1", 29961691857096⟩,
  ⟨"<<Y:I0+I1+I2>+I2>", "B6", 28037546514688⟩,
  ⟨"<<Y:I0+I1+I2>+I2>", "I0", 52639120023351⟩,
  ⟨"<<Y:I0+I1+I2>+I2>", "I1", 38620346233257⟩,
  ⟨"B0", "I1", 29686813950052⟩,
  ⟨"B2", "I3", 28587302322576⟩,
  ⟨"B3", "I0", 18829136625239⟩,
  ⟨"B3", "I1", 8108898256073⟩,
  ⟨"B4", "I0", 28037546509888⟩,
  ⟨"B5", "I1", 30236569767040⟩,
  ⟨"B7", "I3", 24189255823872⟩,
  ⟨"I0", "I3", 42331198435726⟩,
  ⟨"I1", "I3", 25563645755392⟩]


theorem nodes_exact (name family : String) :
    nodes (base name family) = ["<<Y:I0+I1+I2>+I2>", "B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "I0", "I1", "I3"] := by
  apply nodes_eq_of_perm
  · change (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "<<Y:I0+I1+I2>+I2>", "B1", "<<Y:I0+I1+I2>+I2>", "B6", "<<Y:I0+I1+I2>+I2>", "I0", "<<Y:I0+I1+I2>+I2>", "I1", "B0", "I1", "B2", "I3", "B3", "I0", "B3", "I1", "B4", "I0", "B5", "I1", "B7", "I3", "I0", "I3", "I1", "I3"] : List String).dedup.Perm ["<<Y:I0+I1+I2>+I2>", "B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "I0", "I1", "I3"]
    decide +kernel
  · apply pairwise_string_le_of_toList
    decide +kernel


theorem base_freeSubsets (name family : String) :
    freeSubsets (base name family) = freeNames.sublists := by
  change (freeNodes (base name family)).sublists = _
  have hf : freeNodes (base name family) = freeNames := by
    change (nodes (base name family)).filter
      (fun x => !((terminalNodes (base name family)).contains x)) = freeNames
    rw [nodes_exact name family]
    dsimp only [terminalNodes,FrozenEndpointPairs.fiber_017.base]
    decide +kernel
  rw [hf]

theorem perturbed_freeSubsets (name family : String) :
    freeSubsets (perturbed name family) = freeNames.sublists := by
  change freeSubsets (base name family) = freeNames.sublists
  exact base_freeSubsets name family


theorem base_rows_decode (name family : String) :
    (base name family).weighted_edges = decodeRows denominator baseIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_017.base, decodeRows,
    denominator, baseIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem base_certificate_check (name family : String) :
    certificateCheckB (base name family) baseIntegerRows freeNames
      winningIndices baseGap = true := by
  change certificateCheckB (base "" "") baseIntegerRows freeNames
    winningIndices baseGap = true
  decide +kernel

theorem base_uniqueB (name family : String) :
    uniqueB (analyze (base name family)) = true := by
  exact certificateCheckB_sound (base name family) denominator baseIntegerRows
    freeNames winningIndices baseGap (by norm_num [denominator])
    (base_rows_decode name family) (base_freeSubsets name family)
    (base_certificate_check name family)


theorem perturbed_rows_decode (name family : String) :
    (perturbed name family).weighted_edges = decodeRows denominator perturbedIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_017.perturbed, decodeRows,
    denominator, perturbedIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem perturbed_certificate_check (name family : String) :
    certificateCheckB (perturbed name family) perturbedIntegerRows freeNames
      winningIndices perturbedGap = true := by
  change certificateCheckB (perturbed "" "") perturbedIntegerRows freeNames
    winningIndices perturbedGap = true
  decide +kernel

theorem perturbed_uniqueB (name family : String) :
    uniqueB (analyze (perturbed name family)) = true := by
  exact certificateCheckB_sound (perturbed name family) denominator perturbedIntegerRows
    freeNames winningIndices perturbedGap (by norm_num [denominator])
    (perturbed_rows_decode name family) (perturbed_freeSubsets name family)
    (perturbed_certificate_check name family)


end fiber_017


namespace fiber_018
open FrozenEndpointPairs.fiber_018

def denominator : ℕ := 6871947673600
def freeNames : List String := ["<<Y:I0+I1+I2>+I2>", "I0", "I1", "I3"]
def winningIndices : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 4, 0, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 15, 11, 15, 0, 0, 3, 15, 0, 15, 15, 15, 0, 0, 0, 5, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 10, 15, 15, 15, 0, 0, 0, 15, 0, 12, 15, 15, 0, 4, 0, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 0, 0, 15, 0, 15, 11, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 0, 0, 15, 0, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15]
def baseGap : ℕ := 68719478661
def perturbedGap : ℕ := 68719478661
def baseIntegerRows : List IntegerRow := [
  ⟨"<<Y:I0+I1+I2>+I2>", "B1", 7490422964274⟩,
  ⟨"<<Y:I0+I1+I2>+I2>", "B6", 7009386628672⟩,
  ⟨"<<Y:I0+I1+I2>+I2>", "I0", 11613591689884⟩,
  ⟨"<<Y:I0+I1+I2>+I2>", "I1", 11201274874268⟩,
  ⟨"B0", "I1", 7421703487513⟩,
  ⟨"B2", "I3", 7146825580644⟩,
  ⟨"B3", "I0", 3161095840356⟩,
  ⟨"B3", "I1", 3573412879972⟩,
  ⟨"B4", "I0", 7009386627472⟩,
  ⟨"B5", "I1", 7559142441760⟩,
  ⟨"B7", "I3", 6047313955968⟩,
  ⟨"I0", "I3", 7490422977024⟩,
  ⟨"I1", "I3", 6390911438848⟩]
def perturbedIntegerRows : List IntegerRow := [
  ⟨"<<Y:I0+I1+I2>+I2>", "B1", 7490422964274⟩,
  ⟨"<<Y:I0+I1+I2>+I2>", "B6", 7009386628672⟩,
  ⟨"<<Y:I0+I1+I2>+I2>", "I0", 12128987849329⟩,
  ⟨"<<Y:I0+I1+I2>+I2>", "I1", 11373073594083⟩,
  ⟨"B0", "I1", 7421703487513⟩,
  ⟨"B2", "I3", 7146825580644⟩,
  ⟨"B3", "I0", 3332894560171⟩,
  ⟨"B3", "I1", 3401614160157⟩,
  ⟨"B4", "I0", 7009386627472⟩,
  ⟨"B5", "I1", 7559142441760⟩,
  ⟨"B7", "I3", 6047313955968⟩,
  ⟨"I0", "I3", 7490422977024⟩,
  ⟨"I1", "I3", 6047313999218⟩]


theorem nodes_exact (name family : String) :
    nodes (base name family) = ["<<Y:I0+I1+I2>+I2>", "B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "I0", "I1", "I3"] := by
  change nodes (FrozenEndpointPairs.fiber_017.base name family) = _
  exact FrozenMinimizerInstances.fiber_017.nodes_exact name family


theorem base_freeSubsets (name family : String) :
    freeSubsets (base name family) = freeNames.sublists := by
  change (freeNodes (base name family)).sublists = _
  have hf : freeNodes (base name family) = freeNames := by
    change (nodes (base name family)).filter
      (fun x => !((terminalNodes (base name family)).contains x)) = freeNames
    rw [nodes_exact name family]
    dsimp only [terminalNodes,FrozenEndpointPairs.fiber_018.base]
    decide +kernel
  rw [hf]

theorem perturbed_freeSubsets (name family : String) :
    freeSubsets (perturbed name family) = freeNames.sublists := by
  change freeSubsets (base name family) = freeNames.sublists
  exact base_freeSubsets name family


theorem base_rows_decode (name family : String) :
    (base name family).weighted_edges = decodeRows denominator baseIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_018.base, decodeRows,
    denominator, baseIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem base_certificate_check (name family : String) :
    certificateCheckB (base name family) baseIntegerRows freeNames
      winningIndices baseGap = true := by
  change certificateCheckB (base "" "") baseIntegerRows freeNames
    winningIndices baseGap = true
  decide +kernel

theorem base_uniqueB (name family : String) :
    uniqueB (analyze (base name family)) = true := by
  exact certificateCheckB_sound (base name family) denominator baseIntegerRows
    freeNames winningIndices baseGap (by norm_num [denominator])
    (base_rows_decode name family) (base_freeSubsets name family)
    (base_certificate_check name family)


theorem perturbed_rows_decode (name family : String) :
    (perturbed name family).weighted_edges = decodeRows denominator perturbedIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_018.perturbed, decodeRows,
    denominator, perturbedIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem perturbed_certificate_check (name family : String) :
    certificateCheckB (perturbed name family) perturbedIntegerRows freeNames
      winningIndices perturbedGap = true := by
  change certificateCheckB (perturbed "" "") perturbedIntegerRows freeNames
    winningIndices perturbedGap = true
  decide +kernel

theorem perturbed_uniqueB (name family : String) :
    uniqueB (analyze (perturbed name family)) = true := by
  exact certificateCheckB_sound (perturbed name family) denominator perturbedIntegerRows
    freeNames winningIndices perturbedGap (by norm_num [denominator])
    (perturbed_rows_decode name family) (perturbed_freeSubsets name family)
    (perturbed_certificate_check name family)


end fiber_018


namespace fiber_019
open FrozenEndpointPairs.fiber_019

def denominator : ℕ := 27487790694400
def freeNames : List String := ["I0", "I1", "I2", "I3", "I4"]
def winningIndices : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 0, 0, 31, 0, 0, 0, 23, 0, 27, 31, 31, 0, 0, 0, 0, 0, 0, 0, 31, 0, 18, 0, 23, 0, 27, 31, 31, 0, 0, 0, 23, 0, 27, 0, 31, 0, 19, 23, 23, 27, 27, 31, 31, 0, 0, 4, 4, 0, 0, 4, 31, 0, 0, 4, 23, 0, 31, 31, 31, 0, 0, 4, 23, 0, 31, 13, 31, 0, 23, 21, 23, 31, 31, 31, 31, 0, 0, 4, 6, 0, 31, 4, 31, 0, 23, 23, 23, 0, 31, 31, 31, 0, 23, 4, 23, 0, 31, 31, 31, 23, 23, 23, 23, 31, 31, 31, 31, 0, 0, 0, 0, 8, 8, 8, 8, 0, 0, 0, 31, 8, 27, 8, 31, 0, 0, 0, 31, 8, 8, 8, 31, 0, 27, 0, 31, 25, 27, 31, 31, 0, 0, 0, 0, 8, 10, 8, 31, 0, 18, 0, 31, 8, 27, 31, 31, 0, 0, 0, 31, 8, 27, 31, 31, 0, 27, 31, 31, 27, 27, 31, 31, 0, 0, 4, 4, 8, 8, 12, 31, 0, 31, 4, 31, 8, 31, 31, 31, 0, 0, 4, 31, 8, 31, 13, 31, 0, 31, 31, 31, 31, 31, 31, 31, 0, 0, 4, 31, 8, 31, 31, 31, 0, 31, 31, 31, 31, 31, 31, 31, 0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31]
def baseGap : ℕ := 126400
def perturbedGap : ℕ := 549755817788
def baseIntegerRows : List IntegerRow := [
  ⟨"B0", "I1", 29961691856996⟩,
  ⟨"B1", "I2", 30236569764040⟩,
  ⟨"B2", "I3", 26663156973968⟩,
  ⟨"B3", "I4", 29137058136864⟩,
  ⟨"B4", "I0", 26663156975168⟩,
  ⟨"B5", "I1", 25563645348992⟩,
  ⟨"B6", "I2", 28862180235520⟩,
  ⟨"B7", "I3", 23914377916928⟩,
  ⟨"I0", "I2", 29411936068608⟩,
  ⟨"I0", "I3", 24464133769216⟩,
  ⟨"I0", "I4", 31610959400960⟩,
  ⟨"I1", "I2", 23364622295040⟩,
  ⟨"I1", "I3", 24189256220672⟩,
  ⟨"I1", "I4", 29137058955264⟩]
def perturbedIntegerRows : List IntegerRow := [
  ⟨"B0", "I1", 29961691856996⟩,
  ⟨"B1", "I2", 30236569764040⟩,
  ⟨"B2", "I3", 26663156973968⟩,
  ⟨"B3", "I4", 29137058136864⟩,
  ⟨"B4", "I0", 26663156975168⟩,
  ⟨"B5", "I1", 25563645348992⟩,
  ⟨"B6", "I2", 28862180235520⟩,
  ⟨"B7", "I3", 23914377916928⟩,
  ⟨"I0", "I2", 34703336134855⟩,
  ⟨"I0", "I3", 29755533835463⟩,
  ⟨"I0", "I4", 42193759533454⟩,
  ⟨"I1", "I2", 18073222228793⟩,
  ⟨"I1", "I3", 18897856154425⟩,
  ⟨"I1", "I4", 29137058955264⟩]


theorem nodes_exact (name family : String) :
    nodes (base name family) = ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "I0", "I1", "I2", "I3", "I4"] := by
  apply nodes_eq_of_perm
  · change (["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "B0", "I1", "B1", "I2", "B2", "I3", "B3", "I4", "B4", "I0", "B5", "I1", "B6", "I2", "B7", "I3", "I0", "I2", "I0", "I3", "I0", "I4", "I1", "I2", "I1", "I3", "I1", "I4"] : List String).dedup.Perm ["B0", "B1", "B2", "B3", "B4", "B5", "B6", "B7", "I0", "I1", "I2", "I3", "I4"]
    decide +kernel
  · apply pairwise_string_le_of_toList
    decide +kernel


theorem base_freeSubsets (name family : String) :
    freeSubsets (base name family) = freeNames.sublists := by
  change (freeNodes (base name family)).sublists = _
  have hf : freeNodes (base name family) = freeNames := by
    change (nodes (base name family)).filter
      (fun x => !((terminalNodes (base name family)).contains x)) = freeNames
    rw [nodes_exact name family]
    dsimp only [terminalNodes,FrozenEndpointPairs.fiber_019.base]
    decide +kernel
  rw [hf]

theorem perturbed_freeSubsets (name family : String) :
    freeSubsets (perturbed name family) = freeNames.sublists := by
  change freeSubsets (base name family) = freeNames.sublists
  exact base_freeSubsets name family


theorem base_rows_decode (name family : String) :
    (base name family).weighted_edges = decodeRows denominator baseIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_019.base, decodeRows,
    denominator, baseIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem base_certificate_check (name family : String) :
    certificateCheckB (base name family) baseIntegerRows freeNames
      winningIndices baseGap = true := by
  change certificateCheckB (base "" "") baseIntegerRows freeNames
    winningIndices baseGap = true
  decide +kernel

theorem base_uniqueB (name family : String) :
    uniqueB (analyze (base name family)) = true := by
  exact certificateCheckB_sound (base name family) denominator baseIntegerRows
    freeNames winningIndices baseGap (by norm_num [denominator])
    (base_rows_decode name family) (base_freeSubsets name family)
    (base_certificate_check name family)


theorem perturbed_rows_decode (name family : String) :
    (perturbed name family).weighted_edges = decodeRows denominator perturbedIntegerRows := by
  dsimp only [FrozenEndpointPairs.fiber_019.perturbed, decodeRows,
    denominator, perturbedIntegerRows]
  simp only [List.map_cons,List.map_nil]
  dsimp only [decodeRow]
  norm_num

/-- Closed finite Nat arithmetic check; no rational qminimum evaluation and no
native decision tactic. Runtime/resource qualification is still root's work. -/
theorem perturbed_certificate_check (name family : String) :
    certificateCheckB (perturbed name family) perturbedIntegerRows freeNames
      winningIndices perturbedGap = true := by
  change certificateCheckB (perturbed "" "") perturbedIntegerRows freeNames
    winningIndices perturbedGap = true
  decide +kernel

theorem perturbed_uniqueB (name family : String) :
    uniqueB (analyze (perturbed name family)) = true := by
  exact certificateCheckB_sound (perturbed name family) denominator perturbedIntegerRows
    freeNames winningIndices perturbedGap (by norm_num [denominator])
    (perturbed_rows_decode name family) (perturbed_freeSubsets name family)
    (perturbed_certificate_check name family)


end fiber_019



namespace fiber_001

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem base_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_001.base name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_001.base_structuralB name family, base_uniqueB name family⟩

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem perturbed_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_001.perturbed name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_001.perturbed_structuralB name family, perturbed_uniqueB name family⟩

end fiber_001

namespace fiber_002

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem base_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_002.base name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_002.base_structuralB name family, base_uniqueB name family⟩

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem perturbed_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_002.perturbed name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_002.perturbed_structuralB name family, perturbed_uniqueB name family⟩

end fiber_002

namespace fiber_003

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem base_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_003.base name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_003.base_structuralB name family, base_uniqueB name family⟩

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem perturbed_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_003.perturbed name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_003.perturbed_structuralB name family, perturbed_uniqueB name family⟩

end fiber_003

namespace fiber_004

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem base_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_004.base name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_004.base_structuralB name family, base_uniqueB name family⟩

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem perturbed_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_004.perturbed name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_004.perturbed_structuralB name family, perturbed_uniqueB name family⟩

end fiber_004

namespace fiber_005

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem base_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_005.base name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_005.base_structuralB name family, base_uniqueB name family⟩

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem perturbed_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_005.perturbed name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_005.perturbed_structuralB name family, perturbed_uniqueB name family⟩

end fiber_005

namespace fiber_006

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem base_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_006.base name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_006.base_structuralB name family, base_uniqueB name family⟩

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem perturbed_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_006.perturbed name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_006.perturbed_structuralB name family, perturbed_uniqueB name family⟩

end fiber_006

namespace fiber_007

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem base_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_007.base name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_007.base_structuralB name family, base_uniqueB name family⟩

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem perturbed_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_007.perturbed name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_007.perturbed_structuralB name family, perturbed_uniqueB name family⟩

end fiber_007

namespace fiber_008

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem base_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_008.base name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_008.base_structuralB name family, base_uniqueB name family⟩

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem perturbed_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_008.perturbed name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_008.perturbed_structuralB name family, perturbed_uniqueB name family⟩

end fiber_008

namespace fiber_009

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem base_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_009.base name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_009.base_structuralB name family, base_uniqueB name family⟩

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem perturbed_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_009.perturbed name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_009.perturbed_structuralB name family, perturbed_uniqueB name family⟩

end fiber_009

namespace fiber_010

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem base_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_010.base name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_010.base_structuralB name family, base_uniqueB name family⟩

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem perturbed_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_010.perturbed name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_010.perturbed_structuralB name family, perturbed_uniqueB name family⟩

end fiber_010

namespace fiber_011

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem base_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_011.base name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_011.base_structuralB name family, base_uniqueB name family⟩

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem perturbed_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_011.perturbed name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_011.perturbed_structuralB name family, perturbed_uniqueB name family⟩

end fiber_011

namespace fiber_012

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem base_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_012.base name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_012.base_structuralB name family, base_uniqueB name family⟩

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem perturbed_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_012.perturbed name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_012.perturbed_structuralB name family, perturbed_uniqueB name family⟩

end fiber_012

namespace fiber_013

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem base_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_013.base name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_013.base_structuralB name family, base_uniqueB name family⟩

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem perturbed_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_013.perturbed name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_013.perturbed_structuralB name family, perturbed_uniqueB name family⟩

end fiber_013

namespace fiber_014

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem base_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_014.base name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_014.base_structuralB name family, base_uniqueB name family⟩

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem perturbed_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_014.perturbed name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_014.perturbed_structuralB name family, perturbed_uniqueB name family⟩

end fiber_014

namespace fiber_015

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem base_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_015.base name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_015.base_structuralB name family, base_uniqueB name family⟩

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem perturbed_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_015.perturbed name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_015.perturbed_structuralB name family, perturbed_uniqueB name family⟩

end fiber_015

namespace fiber_016

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem base_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_016.base name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_016.base_structuralB name family, base_uniqueB name family⟩

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem perturbed_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_016.perturbed name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_016.perturbed_structuralB name family, perturbed_uniqueB name family⟩

end fiber_016

namespace fiber_017

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem base_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_017.base name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_017.base_structuralB name family, base_uniqueB name family⟩

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem perturbed_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_017.perturbed name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_017.perturbed_structuralB name family, perturbed_uniqueB name family⟩

end fiber_017

namespace fiber_018

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem base_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_018.base name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_018.base_structuralB name family, base_uniqueB name family⟩

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem perturbed_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_018.perturbed name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_018.perturbed_structuralB name family, perturbed_uniqueB name family⟩

end fiber_018

namespace fiber_019

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem base_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_019.base name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_019.base_structuralB name family, base_uniqueB name family⟩

/-- Full actual endpoint legality, assembled from separately checked structural
facts and this same endpoint's all-region minimizer return. -/
theorem perturbed_legalB (name family : String) :
    LegalSymmetricWords.legalB (FrozenEndpointPairs.fiber_019.perturbed name family) = true := by
  exact (LegalSymmetricWords.legalB_iff _).mpr
    ⟨FrozenEndpointDomain.fiber_019.perturbed_structuralB name family, perturbed_uniqueB name family⟩

end fiber_019

end SixBirdsQGGR.Moves.FrozenMinimizerInstances
