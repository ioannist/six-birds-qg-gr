import SixBirdsQGGR.Moves.FrozenMinimizerInstances
import SixBirdsQGGR.Moves.ZeroPhysicalCertificates

/-!
Original T7.RUNS actual57 depth0/1/2 typed output consumer.
SOURCE ONLY / UNQUALIFIED until root compilation and complete axiom checks.
All nineteen original literal endpoints are retained; metadata is universally
arbitrary and does not enter the comparison. Depth0, vertex13 and edge14 are
separate declared bounds containing all original endpoints. The inverse bank
is exactly boundedProtocol13 14, including all six families and orientations.
The zero-depth exclusion follows from constructed exact certificate data on
every retained original pinned cell and physical source coverage. Its finite
choice remains mathematical data; no native full-census traversal is claimed.
Positive-depth outputs remain UNRESOLVED; no global disconnection is claimed.
-/
namespace SixBirdsQGGR.Moves.FrozenTierOutputs
open SourceGraphDecoding TerminalFixedWeightedKey

abbrev Pair := Fin 19

def initial (i : Pair) (name family : String) : Data :=
  match i.val with
  | 0 => FrozenEndpointPairs.fiber_001.base name family
  | 1 => FrozenEndpointPairs.fiber_002.base name family
  | 2 => FrozenEndpointPairs.fiber_003.base name family
  | 3 => FrozenEndpointPairs.fiber_004.base name family
  | 4 => FrozenEndpointPairs.fiber_005.base name family
  | 5 => FrozenEndpointPairs.fiber_006.base name family
  | 6 => FrozenEndpointPairs.fiber_007.base name family
  | 7 => FrozenEndpointPairs.fiber_008.base name family
  | 8 => FrozenEndpointPairs.fiber_009.base name family
  | 9 => FrozenEndpointPairs.fiber_010.base name family
  | 10 => FrozenEndpointPairs.fiber_011.base name family
  | 11 => FrozenEndpointPairs.fiber_012.base name family
  | 12 => FrozenEndpointPairs.fiber_013.base name family
  | 13 => FrozenEndpointPairs.fiber_014.base name family
  | 14 => FrozenEndpointPairs.fiber_015.base name family
  | 15 => FrozenEndpointPairs.fiber_016.base name family
  | 16 => FrozenEndpointPairs.fiber_017.base name family
  | 17 => FrozenEndpointPairs.fiber_018.base name family
  | _ => FrozenEndpointPairs.fiber_019.base name family

def target (i : Pair) (name family : String) : Data :=
  match i.val with
  | 0 => FrozenEndpointPairs.fiber_001.perturbed name family
  | 1 => FrozenEndpointPairs.fiber_002.perturbed name family
  | 2 => FrozenEndpointPairs.fiber_003.perturbed name family
  | 3 => FrozenEndpointPairs.fiber_004.perturbed name family
  | 4 => FrozenEndpointPairs.fiber_005.perturbed name family
  | 5 => FrozenEndpointPairs.fiber_006.perturbed name family
  | 6 => FrozenEndpointPairs.fiber_007.perturbed name family
  | 7 => FrozenEndpointPairs.fiber_008.perturbed name family
  | 8 => FrozenEndpointPairs.fiber_009.perturbed name family
  | 9 => FrozenEndpointPairs.fiber_010.perturbed name family
  | 10 => FrozenEndpointPairs.fiber_011.perturbed name family
  | 11 => FrozenEndpointPairs.fiber_012.perturbed name family
  | 12 => FrozenEndpointPairs.fiber_013.perturbed name family
  | 13 => FrozenEndpointPairs.fiber_014.perturbed name family
  | 14 => FrozenEndpointPairs.fiber_015.perturbed name family
  | 15 => FrozenEndpointPairs.fiber_016.perturbed name family
  | 16 => FrozenEndpointPairs.fiber_017.perturbed name family
  | 17 => FrozenEndpointPairs.fiber_018.perturbed name family
  | _ => FrozenEndpointPairs.fiber_019.perturbed name family

theorem initial_legal (i : Pair) (name family : String) :
    LegalSymmetricWords.legalB (initial i name family) = true := by
  fin_cases i
  · exact FrozenMinimizerInstances.fiber_001.base_legalB name family
  · exact FrozenMinimizerInstances.fiber_002.base_legalB name family
  · exact FrozenMinimizerInstances.fiber_003.base_legalB name family
  · exact FrozenMinimizerInstances.fiber_004.base_legalB name family
  · exact FrozenMinimizerInstances.fiber_005.base_legalB name family
  · exact FrozenMinimizerInstances.fiber_006.base_legalB name family
  · exact FrozenMinimizerInstances.fiber_007.base_legalB name family
  · exact FrozenMinimizerInstances.fiber_008.base_legalB name family
  · exact FrozenMinimizerInstances.fiber_009.base_legalB name family
  · exact FrozenMinimizerInstances.fiber_010.base_legalB name family
  · exact FrozenMinimizerInstances.fiber_011.base_legalB name family
  · exact FrozenMinimizerInstances.fiber_012.base_legalB name family
  · exact FrozenMinimizerInstances.fiber_013.base_legalB name family
  · exact FrozenMinimizerInstances.fiber_014.base_legalB name family
  · exact FrozenMinimizerInstances.fiber_015.base_legalB name family
  · exact FrozenMinimizerInstances.fiber_016.base_legalB name family
  · exact FrozenMinimizerInstances.fiber_017.base_legalB name family
  · exact FrozenMinimizerInstances.fiber_018.base_legalB name family
  · exact FrozenMinimizerInstances.fiber_019.base_legalB name family

theorem target_legal (i : Pair) (name family : String) :
    LegalSymmetricWords.legalB (target i name family) = true := by
  fin_cases i
  · exact FrozenMinimizerInstances.fiber_001.perturbed_legalB name family
  · exact FrozenMinimizerInstances.fiber_002.perturbed_legalB name family
  · exact FrozenMinimizerInstances.fiber_003.perturbed_legalB name family
  · exact FrozenMinimizerInstances.fiber_004.perturbed_legalB name family
  · exact FrozenMinimizerInstances.fiber_005.perturbed_legalB name family
  · exact FrozenMinimizerInstances.fiber_006.perturbed_legalB name family
  · exact FrozenMinimizerInstances.fiber_007.perturbed_legalB name family
  · exact FrozenMinimizerInstances.fiber_008.perturbed_legalB name family
  · exact FrozenMinimizerInstances.fiber_009.perturbed_legalB name family
  · exact FrozenMinimizerInstances.fiber_010.perturbed_legalB name family
  · exact FrozenMinimizerInstances.fiber_011.perturbed_legalB name family
  · exact FrozenMinimizerInstances.fiber_012.perturbed_legalB name family
  · exact FrozenMinimizerInstances.fiber_013.perturbed_legalB name family
  · exact FrozenMinimizerInstances.fiber_014.perturbed_legalB name family
  · exact FrozenMinimizerInstances.fiber_015.perturbed_legalB name family
  · exact FrozenMinimizerInstances.fiber_016.perturbed_legalB name family
  · exact FrozenMinimizerInstances.fiber_017.perturbed_legalB name family
  · exact FrozenMinimizerInstances.fiber_018.perturbed_legalB name family
  · exact FrozenMinimizerInstances.fiber_019.perturbed_legalB name family

theorem endpoints_noniso (i : Pair)
    (baseName baseFamily targetName targetFamily : String) :
    weightedIsoB (initial i baseName baseFamily) (target i targetName targetFamily) = false := by
  fin_cases i
  · exact FrozenEndpointPairs.fiber_001.weightedIsoB_false baseName baseFamily targetName targetFamily
  · exact FrozenEndpointPairs.fiber_002.weightedIsoB_false baseName baseFamily targetName targetFamily
  · exact FrozenEndpointPairs.fiber_003.weightedIsoB_false baseName baseFamily targetName targetFamily
  · exact FrozenEndpointPairs.fiber_004.weightedIsoB_false baseName baseFamily targetName targetFamily
  · exact FrozenEndpointPairs.fiber_005.weightedIsoB_false baseName baseFamily targetName targetFamily
  · exact FrozenEndpointPairs.fiber_006.weightedIsoB_false baseName baseFamily targetName targetFamily
  · exact FrozenEndpointPairs.fiber_007.weightedIsoB_false baseName baseFamily targetName targetFamily
  · exact FrozenEndpointPairs.fiber_008.weightedIsoB_false baseName baseFamily targetName targetFamily
  · exact FrozenEndpointPairs.fiber_009.weightedIsoB_false baseName baseFamily targetName targetFamily
  · exact FrozenEndpointPairs.fiber_010.weightedIsoB_false baseName baseFamily targetName targetFamily
  · exact FrozenEndpointPairs.fiber_011.weightedIsoB_false baseName baseFamily targetName targetFamily
  · exact FrozenEndpointPairs.fiber_012.weightedIsoB_false baseName baseFamily targetName targetFamily
  · exact FrozenEndpointPairs.fiber_013.weightedIsoB_false baseName baseFamily targetName targetFamily
  · exact FrozenEndpointPairs.fiber_014.weightedIsoB_false baseName baseFamily targetName targetFamily
  · exact FrozenEndpointPairs.fiber_015.weightedIsoB_false baseName baseFamily targetName targetFamily
  · exact FrozenEndpointPairs.fiber_016.weightedIsoB_false baseName baseFamily targetName targetFamily
  · exact FrozenEndpointPairs.fiber_017.weightedIsoB_false baseName baseFamily targetName targetFamily
  · exact FrozenEndpointPairs.fiber_018.weightedIsoB_false baseName baseFamily targetName targetFamily
  · exact FrozenEndpointPairs.fiber_019.weightedIsoB_false baseName baseFamily targetName targetFamily

noncomputable def zeroOutput (i : Pair)
    (baseName baseFamily targetName targetFamily : String) :
    ZeroPhysicalCertificates.IntegratedDecision
      (initial i baseName baseFamily) (target i targetName targetFamily) :=
  ZeroPhysicalCertificates.nonisoDecision (initial_legal i baseName baseFamily)
    (target_legal i targetName targetFamily) 13 14
    (endpoints_noniso i baseName baseFamily targetName targetFamily)

theorem zeroOutput_tag (i : Pair) (baseName baseFamily targetName targetFamily : String) :
    (zeroOutput i baseName baseFamily targetName targetFamily).tag =
      PhysicalBoundedDecision.Tag.SEPARATE_WITHIN_BOUNDS := rfl

theorem zeroOutput_sound (i : Pair) (baseName baseFamily targetName targetFamily : String) :
    PhysicalBoundedDecision.BoundedSeparation
      (initial i baseName baseFamily) (target i targetName targetFamily) 0 13 14 :=
  ZeroPhysicalCertificates.integrated_sound.{0} (zeroOutput.{0} i baseName baseFamily targetName targetFamily)

theorem initial_bounds (i : Pair) (name family : String) :
    (GraphAcceptance.nodes (initial i name family)).length ≤ 13 ∧
      (initial i name family).weighted_edges.length ≤ 14 := by
  fin_cases i
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_001.base name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_001.base name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_001.base_node_count,
      FrozenEndpointDomain.fiber_001.base_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_002.base name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_002.base name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_002.base_node_count,
      FrozenEndpointDomain.fiber_002.base_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_003.base name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_003.base name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_003.base_node_count,
      FrozenEndpointDomain.fiber_003.base_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_004.base name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_004.base name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_004.base_node_count,
      FrozenEndpointDomain.fiber_004.base_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_005.base name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_005.base name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_005.base_node_count,
      FrozenEndpointDomain.fiber_005.base_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_006.base name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_006.base name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_006.base_node_count,
      FrozenEndpointDomain.fiber_006.base_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_007.base name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_007.base name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_007.base_node_count,
      FrozenEndpointDomain.fiber_007.base_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_008.base name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_008.base name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_008.base_node_count,
      FrozenEndpointDomain.fiber_008.base_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_009.base name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_009.base name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_009.base_node_count,
      FrozenEndpointDomain.fiber_009.base_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_010.base name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_010.base name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_010.base_node_count,
      FrozenEndpointDomain.fiber_010.base_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_011.base name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_011.base name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_011.base_node_count,
      FrozenEndpointDomain.fiber_011.base_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_012.base name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_012.base name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_012.base_node_count,
      FrozenEndpointDomain.fiber_012.base_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_013.base name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_013.base name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_013.base_node_count,
      FrozenEndpointDomain.fiber_013.base_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_014.base name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_014.base name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_014.base_node_count,
      FrozenEndpointDomain.fiber_014.base_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_015.base name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_015.base name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_015.base_node_count,
      FrozenEndpointDomain.fiber_015.base_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_016.base name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_016.base name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_016.base_node_count,
      FrozenEndpointDomain.fiber_016.base_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_017.base name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_017.base name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_017.base_node_count,
      FrozenEndpointDomain.fiber_017.base_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_018.base name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_018.base name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_018.base_node_count,
      FrozenEndpointDomain.fiber_018.base_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_019.base name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_019.base name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_019.base_node_count,
      FrozenEndpointDomain.fiber_019.base_edge_count]
    decide +kernel

theorem target_bounds (i : Pair) (name family : String) :
    (GraphAcceptance.nodes (target i name family)).length ≤ 13 ∧
      (target i name family).weighted_edges.length ≤ 14 := by
  fin_cases i
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_001.perturbed name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_001.perturbed name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_001.perturbed_node_count,
      FrozenEndpointDomain.fiber_001.perturbed_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_002.perturbed name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_002.perturbed name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_002.perturbed_node_count,
      FrozenEndpointDomain.fiber_002.perturbed_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_003.perturbed name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_003.perturbed name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_003.perturbed_node_count,
      FrozenEndpointDomain.fiber_003.perturbed_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_004.perturbed name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_004.perturbed name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_004.perturbed_node_count,
      FrozenEndpointDomain.fiber_004.perturbed_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_005.perturbed name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_005.perturbed name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_005.perturbed_node_count,
      FrozenEndpointDomain.fiber_005.perturbed_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_006.perturbed name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_006.perturbed name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_006.perturbed_node_count,
      FrozenEndpointDomain.fiber_006.perturbed_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_007.perturbed name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_007.perturbed name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_007.perturbed_node_count,
      FrozenEndpointDomain.fiber_007.perturbed_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_008.perturbed name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_008.perturbed name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_008.perturbed_node_count,
      FrozenEndpointDomain.fiber_008.perturbed_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_009.perturbed name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_009.perturbed name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_009.perturbed_node_count,
      FrozenEndpointDomain.fiber_009.perturbed_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_010.perturbed name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_010.perturbed name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_010.perturbed_node_count,
      FrozenEndpointDomain.fiber_010.perturbed_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_011.perturbed name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_011.perturbed name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_011.perturbed_node_count,
      FrozenEndpointDomain.fiber_011.perturbed_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_012.perturbed name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_012.perturbed name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_012.perturbed_node_count,
      FrozenEndpointDomain.fiber_012.perturbed_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_013.perturbed name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_013.perturbed name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_013.perturbed_node_count,
      FrozenEndpointDomain.fiber_013.perturbed_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_014.perturbed name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_014.perturbed name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_014.perturbed_node_count,
      FrozenEndpointDomain.fiber_014.perturbed_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_015.perturbed name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_015.perturbed name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_015.perturbed_node_count,
      FrozenEndpointDomain.fiber_015.perturbed_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_016.perturbed name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_016.perturbed name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_016.perturbed_node_count,
      FrozenEndpointDomain.fiber_016.perturbed_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_017.perturbed name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_017.perturbed name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_017.perturbed_node_count,
      FrozenEndpointDomain.fiber_017.perturbed_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_018.perturbed name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_018.perturbed name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_018.perturbed_node_count,
      FrozenEndpointDomain.fiber_018.perturbed_edge_count]
    decide +kernel
  · change (GraphAcceptance.nodes (FrozenEndpointPairs.fiber_019.perturbed name family)).length ≤ 13 ∧
      (FrozenEndpointPairs.fiber_019.perturbed name family).weighted_edges.length ≤ 14
    rw [FrozenEndpointDomain.fiber_019.perturbed_node_count,
      FrozenEndpointDomain.fiber_019.perturbed_edge_count]
    decide +kernel

/-! Positive-depth outputs preserve the actual stopping reasons. These
are the existing UNRESOLVED constructor, whose sound meaning is True; the
incomplete attempted subset does not imply any no-path conclusion. -/
def positiveReason (i : Pair) (depth : Fin 2) : String :=
  match depth.val, i.val with
  | 0, 0 => "fiber_001.depth1; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; declared_attempt_subset_exhausted_without_checked_path"
  | 0, 1 => "fiber_002.depth1; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; declared_attempt_subset_exhausted_without_checked_path"
  | 0, 2 => "fiber_003.depth1; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; declared_attempt_subset_exhausted_without_checked_path"
  | 0, 3 => "fiber_004.depth1; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; declared_attempt_subset_exhausted_without_checked_path"
  | 0, 4 => "fiber_005.depth1; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; declared_attempt_subset_exhausted_without_checked_path"
  | 0, 5 => "fiber_006.depth1; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; declared_attempt_subset_exhausted_without_checked_path"
  | 0, 6 => "fiber_007.depth1; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; declared_attempt_subset_exhausted_without_checked_path"
  | 0, 7 => "fiber_008.depth1; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; declared_attempt_subset_exhausted_without_checked_path"
  | 0, 8 => "fiber_009.depth1; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; declared_attempt_subset_exhausted_without_checked_path"
  | 0, 9 => "fiber_010.depth1; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; declared_attempt_subset_exhausted_without_checked_path"
  | 0, 10 => "fiber_011.depth1; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; declared_attempt_subset_exhausted_without_checked_path"
  | 0, 11 => "fiber_012.depth1; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; declared_attempt_subset_exhausted_without_checked_path"
  | 0, 12 => "fiber_013.depth1; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; declared_attempt_subset_exhausted_without_checked_path"
  | 0, 13 => "fiber_014.depth1; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; declared_attempt_subset_exhausted_without_checked_path"
  | 0, 14 => "fiber_015.depth1; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; declared_attempt_subset_exhausted_without_checked_path"
  | 0, 15 => "fiber_016.depth1; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; declared_attempt_subset_exhausted_without_checked_path"
  | 0, 16 => "fiber_017.depth1; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; declared_attempt_subset_exhausted_without_checked_path"
  | 0, 17 => "fiber_018.depth1; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; declared_attempt_subset_exhausted_without_checked_path"
  | 0, 18 => "fiber_019.depth1; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; declared_attempt_subset_exhausted_without_checked_path"
  | 1, 0 => "fiber_001.depth2; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; cpu_limit"
  | 1, 1 => "fiber_002.depth2; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; cpu_limit"
  | 1, 2 => "fiber_003.depth2; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; cpu_limit"
  | 1, 3 => "fiber_004.depth2; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; cpu_limit"
  | 1, 4 => "fiber_005.depth2; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; cpu_limit"
  | 1, 5 => "fiber_006.depth2; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; cpu_limit"
  | 1, 6 => "fiber_007.depth2; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; cpu_limit"
  | 1, 7 => "fiber_008.depth2; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; cpu_limit"
  | 1, 8 => "fiber_009.depth2; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; cpu_limit"
  | 1, 9 => "fiber_010.depth2; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; cpu_limit"
  | 1, 10 => "fiber_011.depth2; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; cpu_limit"
  | 1, 11 => "fiber_012.depth2; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; cpu_limit"
  | 1, 12 => "fiber_013.depth2; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; cpu_limit"
  | 1, 13 => "fiber_014.depth2; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; cpu_limit"
  | 1, 14 => "fiber_015.depth2; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; cpu_limit"
  | 1, 15 => "fiber_016.depth2; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; cpu_limit"
  | 1, 16 => "fiber_017.depth2; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; cpu_limit"
  | 1, 17 => "fiber_018.depth2; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; cpu_limit"
  | _, _ => "fiber_019.depth2; missing_full_symmetric_inverse_template_coverage; missing_complete_graph_word_cell_and_real_branch_coverage; python_proposals_do_not_discharge_actual_lean_checker; cpu_limit"

def positiveOutput (i : Pair) (depth : Fin 2)
    (baseName baseFamily targetName targetFamily : String) :
    PhysicalBoundedDecision.Decision.{0}
      (initial i baseName baseFamily) (target i targetName targetFamily) :=
  .UNRESOLVED (positiveReason i depth)

theorem positiveOutput_tag (i : Pair) (depth : Fin 2)
    (baseName baseFamily targetName targetFamily : String) :
    (positiveOutput i depth baseName baseFamily targetName targetFamily).tag =
      PhysicalBoundedDecision.Tag.UNRESOLVED := rfl

theorem positiveOutput_sound (i : Pair) (depth : Fin 2)
    (baseName baseFamily targetName targetFamily : String) :
    PhysicalBoundedDecision.Sound
      (positiveOutput i depth baseName baseFamily targetName targetFamily) :=
  PhysicalBoundedDecision.sound _

end SixBirdsQGGR.Moves.FrozenTierOutputs
