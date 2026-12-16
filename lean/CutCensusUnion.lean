import AllCutChecks
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.DeriveFintype
import Lean.Util.CollectAxioms

/-! P260 SOURCE ONLY: no Lean execution. Uniform exact original19-case union.
Input record fields contain data only; every conclusion is proved separately.
Execution requires all19 leaf/aggregator/audit actual PASS and NEW PRIMARY grant. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.CutPartition.Exported.Union19

inductive Case where
  | fiber001
  | fiber002
  | fiber003
  | fiber004
  | fiber005
  | fiber006
  | fiber007
  | fiber008
  | fiber009
  | fiber010
  | fiber011
  | fiber012
  | fiber013
  | fiber014
  | fiber015
  | fiber016
  | fiber017
  | fiber018
  | fiber019
  deriving DecidableEq, Fintype

def vertexCount : Case → ℕ
  | .fiber001 => 12
  | .fiber002 => 12
  | .fiber003 => 12
  | .fiber004 => 12
  | .fiber005 => 12
  | .fiber006 => 12
  | .fiber007 => 12
  | .fiber008 => 9
  | .fiber009 => 9
  | .fiber010 => 10
  | .fiber011 => 12
  | .fiber012 => 12
  | .fiber013 => 12
  | .fiber014 => 12
  | .fiber015 => 12
  | .fiber016 => 12
  | .fiber017 => 12
  | .fiber018 => 12
  | .fiber019 => 13

def edgeCount : Case → ℕ
  | .fiber001 => 14
  | .fiber002 => 14
  | .fiber003 => 14
  | .fiber004 => 12
  | .fiber005 => 12
  | .fiber006 => 12
  | .fiber007 => 12
  | .fiber008 => 9
  | .fiber009 => 9
  | .fiber010 => 10
  | .fiber011 => 13
  | .fiber012 => 12
  | .fiber013 => 13
  | .fiber014 => 13
  | .fiber015 => 12
  | .fiber016 => 12
  | .fiber017 => 13
  | .fiber018 => 13
  | .fiber019 => 14

def terminalCount : Case → ℕ
  | .fiber001 => 8
  | .fiber002 => 8
  | .fiber003 => 8
  | .fiber004 => 8
  | .fiber005 => 8
  | .fiber006 => 8
  | .fiber007 => 8
  | .fiber008 => 6
  | .fiber009 => 6
  | .fiber010 => 7
  | .fiber011 => 8
  | .fiber012 => 8
  | .fiber013 => 8
  | .fiber014 => 8
  | .fiber015 => 8
  | .fiber016 => 8
  | .fiber017 => 8
  | .fiber018 => 8
  | .fiber019 => 8

def freeCount : Case → ℕ
  | .fiber001 => 4
  | .fiber002 => 4
  | .fiber003 => 4
  | .fiber004 => 4
  | .fiber005 => 4
  | .fiber006 => 4
  | .fiber007 => 4
  | .fiber008 => 3
  | .fiber009 => 3
  | .fiber010 => 3
  | .fiber011 => 4
  | .fiber012 => 4
  | .fiber013 => 4
  | .fiber014 => 4
  | .fiber015 => 4
  | .fiber016 => 4
  | .fiber017 => 4
  | .fiber018 => 4
  | .fiber019 => 5

def properCount : Case → ℕ
  | .fiber001 => 254
  | .fiber002 => 254
  | .fiber003 => 254
  | .fiber004 => 254
  | .fiber005 => 254
  | .fiber006 => 254
  | .fiber007 => 254
  | .fiber008 => 62
  | .fiber009 => 62
  | .fiber010 => 126
  | .fiber011 => 254
  | .fiber012 => 254
  | .fiber013 => 254
  | .fiber014 => 254
  | .fiber015 => 254
  | .fiber016 => 254
  | .fiber017 => 254
  | .fiber018 => 254
  | .fiber019 => 254

def caseIndex : Case → Fin 19
  | .fiber001 => 0
  | .fiber002 => 1
  | .fiber003 => 2
  | .fiber004 => 3
  | .fiber005 => 4
  | .fiber006 => 5
  | .fiber007 => 6
  | .fiber008 => 7
  | .fiber009 => 8
  | .fiber010 => 9
  | .fiber011 => 10
  | .fiber012 => 11
  | .fiber013 => 12
  | .fiber014 => 13
  | .fiber015 => 14
  | .fiber016 => 15
  | .fiber017 => 16
  | .fiber018 => 17
  | .fiber019 => 18

structure Input (c : Case) where
  originalLabels : Vector String (vertexCount c)
  prefixLabels : Vector String (vertexCount c)
  terminalLabels : Vector String (terminalCount c)
  edgeLabels : Vector (String × String) (edgeCount c)
  originalSources : Vector (Fin (vertexCount c)) (edgeCount c)
  originalTargets : Vector (Fin (vertexCount c)) (edgeCount c)
  terminalVertices : Vector (Fin (vertexCount c)) (terminalCount c)
  vertexEquiv : Fin (vertexCount c) ≃ Fin (vertexCount c)
  originalGraph : CutGraph.Graph (Fin (vertexCount c)) (Fin (edgeCount c))
  originalTerminals : Finset (Fin (vertexCount c))
  graphCode : Codes.GraphCode (terminalCount c) (freeCount c) (edgeCount c)
  capacityLeft : Fin (edgeCount c) → ℚ
  capacityRight : Fin (edgeCount c) → ℚ
  direction : Vector ℤ (edgeCount c)
  step : ℚ
  denominator : ℕ
  left : Vector ℕ (edgeCount c)
  right : Vector ℕ (edgeCount c)
  originalRegion : Fin (2 ^ terminalCount c) → Finset (Fin (vertexCount c))
  allMasks : Vector (Fin (2 ^ terminalCount c)) (2 ^ terminalCount c)
  properMasks : Vector (Fin (2 ^ terminalCount c)) (properCount c)
  rawCertificates : Vector Codes.CoefficientCertificate (properCount c)
  normalizedCertificates : Vector Codes.CoefficientCertificate (properCount c)
  leadingRecords : Vector LeadingRecord (2 ^ terminalCount c)

def input : (c : Case) → Input c
  | .fiber001 => {
      originalLabels := Fiber001.originalLabels
      prefixLabels := Fiber001.prefixLabels
      terminalLabels := Fiber001.terminalLabels
      edgeLabels := Fiber001.edgeLabels
      originalSources := Fiber001.originalSources
      originalTargets := Fiber001.originalTargets
      terminalVertices := Fiber001.terminalVertices
      vertexEquiv := Fiber001.vertexEquiv
      originalGraph := Fiber001.originalGraph
      originalTerminals := Fiber001.originalTerminals
      graphCode := Fiber001.graphCode
      capacityLeft := Fiber001.capacityLeft
      capacityRight := Fiber001.capacityRight
      direction := Fiber001.direction
      step := Fiber001.step
      denominator := Fiber001.denominator
      left := Fiber001.left
      right := Fiber001.right
      originalRegion := Fiber001.originalRegion
      allMasks := Fiber001.allMasks
      properMasks := Fiber001.properMasks
      rawCertificates := Fiber001.rawCertificates
      normalizedCertificates := Fiber001.normalizedCertificates
      leadingRecords := Fiber001.leadingRecords
    }
  | .fiber002 => {
      originalLabels := Fiber002.originalLabels
      prefixLabels := Fiber002.prefixLabels
      terminalLabels := Fiber002.terminalLabels
      edgeLabels := Fiber002.edgeLabels
      originalSources := Fiber002.originalSources
      originalTargets := Fiber002.originalTargets
      terminalVertices := Fiber002.terminalVertices
      vertexEquiv := Fiber002.vertexEquiv
      originalGraph := Fiber002.originalGraph
      originalTerminals := Fiber002.originalTerminals
      graphCode := Fiber002.graphCode
      capacityLeft := Fiber002.capacityLeft
      capacityRight := Fiber002.capacityRight
      direction := Fiber002.direction
      step := Fiber002.step
      denominator := Fiber002.denominator
      left := Fiber002.left
      right := Fiber002.right
      originalRegion := Fiber002.originalRegion
      allMasks := Fiber002.allMasks
      properMasks := Fiber002.properMasks
      rawCertificates := Fiber002.rawCertificates
      normalizedCertificates := Fiber002.normalizedCertificates
      leadingRecords := Fiber002.leadingRecords
    }
  | .fiber003 => {
      originalLabels := Fiber003.originalLabels
      prefixLabels := Fiber003.prefixLabels
      terminalLabels := Fiber003.terminalLabels
      edgeLabels := Fiber003.edgeLabels
      originalSources := Fiber003.originalSources
      originalTargets := Fiber003.originalTargets
      terminalVertices := Fiber003.terminalVertices
      vertexEquiv := Fiber003.vertexEquiv
      originalGraph := Fiber003.originalGraph
      originalTerminals := Fiber003.originalTerminals
      graphCode := Fiber003.graphCode
      capacityLeft := Fiber003.capacityLeft
      capacityRight := Fiber003.capacityRight
      direction := Fiber003.direction
      step := Fiber003.step
      denominator := Fiber003.denominator
      left := Fiber003.left
      right := Fiber003.right
      originalRegion := Fiber003.originalRegion
      allMasks := Fiber003.allMasks
      properMasks := Fiber003.properMasks
      rawCertificates := Fiber003.rawCertificates
      normalizedCertificates := Fiber003.normalizedCertificates
      leadingRecords := Fiber003.leadingRecords
    }
  | .fiber004 => {
      originalLabels := Fiber004.originalLabels
      prefixLabels := Fiber004.prefixLabels
      terminalLabels := Fiber004.terminalLabels
      edgeLabels := Fiber004.edgeLabels
      originalSources := Fiber004.originalSources
      originalTargets := Fiber004.originalTargets
      terminalVertices := Fiber004.terminalVertices
      vertexEquiv := Fiber004.vertexEquiv
      originalGraph := Fiber004.originalGraph
      originalTerminals := Fiber004.originalTerminals
      graphCode := Fiber004.graphCode
      capacityLeft := Fiber004.capacityLeft
      capacityRight := Fiber004.capacityRight
      direction := Fiber004.direction
      step := Fiber004.step
      denominator := Fiber004.denominator
      left := Fiber004.left
      right := Fiber004.right
      originalRegion := Fiber004.originalRegion
      allMasks := Fiber004.allMasks
      properMasks := Fiber004.properMasks
      rawCertificates := Fiber004.rawCertificates
      normalizedCertificates := Fiber004.normalizedCertificates
      leadingRecords := Fiber004.leadingRecords
    }
  | .fiber005 => {
      originalLabels := Fiber005.originalLabels
      prefixLabels := Fiber005.prefixLabels
      terminalLabels := Fiber005.terminalLabels
      edgeLabels := Fiber005.edgeLabels
      originalSources := Fiber005.originalSources
      originalTargets := Fiber005.originalTargets
      terminalVertices := Fiber005.terminalVertices
      vertexEquiv := Fiber005.vertexEquiv
      originalGraph := Fiber005.originalGraph
      originalTerminals := Fiber005.originalTerminals
      graphCode := Fiber005.graphCode
      capacityLeft := Fiber005.capacityLeft
      capacityRight := Fiber005.capacityRight
      direction := Fiber005.direction
      step := Fiber005.step
      denominator := Fiber005.denominator
      left := Fiber005.left
      right := Fiber005.right
      originalRegion := Fiber005.originalRegion
      allMasks := Fiber005.allMasks
      properMasks := Fiber005.properMasks
      rawCertificates := Fiber005.rawCertificates
      normalizedCertificates := Fiber005.normalizedCertificates
      leadingRecords := Fiber005.leadingRecords
    }
  | .fiber006 => {
      originalLabels := Fiber006.originalLabels
      prefixLabels := Fiber006.prefixLabels
      terminalLabels := Fiber006.terminalLabels
      edgeLabels := Fiber006.edgeLabels
      originalSources := Fiber006.originalSources
      originalTargets := Fiber006.originalTargets
      terminalVertices := Fiber006.terminalVertices
      vertexEquiv := Fiber006.vertexEquiv
      originalGraph := Fiber006.originalGraph
      originalTerminals := Fiber006.originalTerminals
      graphCode := Fiber006.graphCode
      capacityLeft := Fiber006.capacityLeft
      capacityRight := Fiber006.capacityRight
      direction := Fiber006.direction
      step := Fiber006.step
      denominator := Fiber006.denominator
      left := Fiber006.left
      right := Fiber006.right
      originalRegion := Fiber006.originalRegion
      allMasks := Fiber006.allMasks
      properMasks := Fiber006.properMasks
      rawCertificates := Fiber006.rawCertificates
      normalizedCertificates := Fiber006.normalizedCertificates
      leadingRecords := Fiber006.leadingRecords
    }
  | .fiber007 => {
      originalLabels := Fiber007.originalLabels
      prefixLabels := Fiber007.prefixLabels
      terminalLabels := Fiber007.terminalLabels
      edgeLabels := Fiber007.edgeLabels
      originalSources := Fiber007.originalSources
      originalTargets := Fiber007.originalTargets
      terminalVertices := Fiber007.terminalVertices
      vertexEquiv := Fiber007.vertexEquiv
      originalGraph := Fiber007.originalGraph
      originalTerminals := Fiber007.originalTerminals
      graphCode := Fiber007.graphCode
      capacityLeft := Fiber007.capacityLeft
      capacityRight := Fiber007.capacityRight
      direction := Fiber007.direction
      step := Fiber007.step
      denominator := Fiber007.denominator
      left := Fiber007.left
      right := Fiber007.right
      originalRegion := Fiber007.originalRegion
      allMasks := Fiber007.allMasks
      properMasks := Fiber007.properMasks
      rawCertificates := Fiber007.rawCertificates
      normalizedCertificates := Fiber007.normalizedCertificates
      leadingRecords := Fiber007.leadingRecords
    }
  | .fiber008 => {
      originalLabels := Fiber008.originalLabels
      prefixLabels := Fiber008.prefixLabels
      terminalLabels := Fiber008.terminalLabels
      edgeLabels := Fiber008.edgeLabels
      originalSources := Fiber008.originalSources
      originalTargets := Fiber008.originalTargets
      terminalVertices := Fiber008.terminalVertices
      vertexEquiv := Fiber008.vertexEquiv
      originalGraph := Fiber008.originalGraph
      originalTerminals := Fiber008.originalTerminals
      graphCode := Fiber008.graphCode
      capacityLeft := Fiber008.capacityLeft
      capacityRight := Fiber008.capacityRight
      direction := Fiber008.direction
      step := Fiber008.step
      denominator := Fiber008.denominator
      left := Fiber008.left
      right := Fiber008.right
      originalRegion := Fiber008.originalRegion
      allMasks := Fiber008.allMasks
      properMasks := Fiber008.properMasks
      rawCertificates := Fiber008.rawCertificates
      normalizedCertificates := Fiber008.normalizedCertificates
      leadingRecords := Fiber008.leadingRecords
    }
  | .fiber009 => {
      originalLabels := Fiber009.originalLabels
      prefixLabels := Fiber009.prefixLabels
      terminalLabels := Fiber009.terminalLabels
      edgeLabels := Fiber009.edgeLabels
      originalSources := Fiber009.originalSources
      originalTargets := Fiber009.originalTargets
      terminalVertices := Fiber009.terminalVertices
      vertexEquiv := Fiber009.vertexEquiv
      originalGraph := Fiber009.originalGraph
      originalTerminals := Fiber009.originalTerminals
      graphCode := Fiber009.graphCode
      capacityLeft := Fiber009.capacityLeft
      capacityRight := Fiber009.capacityRight
      direction := Fiber009.direction
      step := Fiber009.step
      denominator := Fiber009.denominator
      left := Fiber009.left
      right := Fiber009.right
      originalRegion := Fiber009.originalRegion
      allMasks := Fiber009.allMasks
      properMasks := Fiber009.properMasks
      rawCertificates := Fiber009.rawCertificates
      normalizedCertificates := Fiber009.normalizedCertificates
      leadingRecords := Fiber009.leadingRecords
    }
  | .fiber010 => {
      originalLabels := Fiber010.originalLabels
      prefixLabels := Fiber010.prefixLabels
      terminalLabels := Fiber010.terminalLabels
      edgeLabels := Fiber010.edgeLabels
      originalSources := Fiber010.originalSources
      originalTargets := Fiber010.originalTargets
      terminalVertices := Fiber010.terminalVertices
      vertexEquiv := Fiber010.vertexEquiv
      originalGraph := Fiber010.originalGraph
      originalTerminals := Fiber010.originalTerminals
      graphCode := Fiber010.graphCode
      capacityLeft := Fiber010.capacityLeft
      capacityRight := Fiber010.capacityRight
      direction := Fiber010.direction
      step := Fiber010.step
      denominator := Fiber010.denominator
      left := Fiber010.left
      right := Fiber010.right
      originalRegion := Fiber010.originalRegion
      allMasks := Fiber010.allMasks
      properMasks := Fiber010.properMasks
      rawCertificates := Fiber010.rawCertificates
      normalizedCertificates := Fiber010.normalizedCertificates
      leadingRecords := Fiber010.leadingRecords
    }
  | .fiber011 => {
      originalLabels := Fiber011.originalLabels
      prefixLabels := Fiber011.prefixLabels
      terminalLabels := Fiber011.terminalLabels
      edgeLabels := Fiber011.edgeLabels
      originalSources := Fiber011.originalSources
      originalTargets := Fiber011.originalTargets
      terminalVertices := Fiber011.terminalVertices
      vertexEquiv := Fiber011.vertexEquiv
      originalGraph := Fiber011.originalGraph
      originalTerminals := Fiber011.originalTerminals
      graphCode := Fiber011.graphCode
      capacityLeft := Fiber011.capacityLeft
      capacityRight := Fiber011.capacityRight
      direction := Fiber011.direction
      step := Fiber011.step
      denominator := Fiber011.denominator
      left := Fiber011.left
      right := Fiber011.right
      originalRegion := Fiber011.originalRegion
      allMasks := Fiber011.allMasks
      properMasks := Fiber011.properMasks
      rawCertificates := Fiber011.rawCertificates
      normalizedCertificates := Fiber011.normalizedCertificates
      leadingRecords := Fiber011.leadingRecords
    }
  | .fiber012 => {
      originalLabels := Fiber012.originalLabels
      prefixLabels := Fiber012.prefixLabels
      terminalLabels := Fiber012.terminalLabels
      edgeLabels := Fiber012.edgeLabels
      originalSources := Fiber012.originalSources
      originalTargets := Fiber012.originalTargets
      terminalVertices := Fiber012.terminalVertices
      vertexEquiv := Fiber012.vertexEquiv
      originalGraph := Fiber012.originalGraph
      originalTerminals := Fiber012.originalTerminals
      graphCode := Fiber012.graphCode
      capacityLeft := Fiber012.capacityLeft
      capacityRight := Fiber012.capacityRight
      direction := Fiber012.direction
      step := Fiber012.step
      denominator := Fiber012.denominator
      left := Fiber012.left
      right := Fiber012.right
      originalRegion := Fiber012.originalRegion
      allMasks := Fiber012.allMasks
      properMasks := Fiber012.properMasks
      rawCertificates := Fiber012.rawCertificates
      normalizedCertificates := Fiber012.normalizedCertificates
      leadingRecords := Fiber012.leadingRecords
    }
  | .fiber013 => {
      originalLabels := Fiber013.originalLabels
      prefixLabels := Fiber013.prefixLabels
      terminalLabels := Fiber013.terminalLabels
      edgeLabels := Fiber013.edgeLabels
      originalSources := Fiber013.originalSources
      originalTargets := Fiber013.originalTargets
      terminalVertices := Fiber013.terminalVertices
      vertexEquiv := Fiber013.vertexEquiv
      originalGraph := Fiber013.originalGraph
      originalTerminals := Fiber013.originalTerminals
      graphCode := Fiber013.graphCode
      capacityLeft := Fiber013.capacityLeft
      capacityRight := Fiber013.capacityRight
      direction := Fiber013.direction
      step := Fiber013.step
      denominator := Fiber013.denominator
      left := Fiber013.left
      right := Fiber013.right
      originalRegion := Fiber013.originalRegion
      allMasks := Fiber013.allMasks
      properMasks := Fiber013.properMasks
      rawCertificates := Fiber013.rawCertificates
      normalizedCertificates := Fiber013.normalizedCertificates
      leadingRecords := Fiber013.leadingRecords
    }
  | .fiber014 => {
      originalLabels := Fiber014.originalLabels
      prefixLabels := Fiber014.prefixLabels
      terminalLabels := Fiber014.terminalLabels
      edgeLabels := Fiber014.edgeLabels
      originalSources := Fiber014.originalSources
      originalTargets := Fiber014.originalTargets
      terminalVertices := Fiber014.terminalVertices
      vertexEquiv := Fiber014.vertexEquiv
      originalGraph := Fiber014.originalGraph
      originalTerminals := Fiber014.originalTerminals
      graphCode := Fiber014.graphCode
      capacityLeft := Fiber014.capacityLeft
      capacityRight := Fiber014.capacityRight
      direction := Fiber014.direction
      step := Fiber014.step
      denominator := Fiber014.denominator
      left := Fiber014.left
      right := Fiber014.right
      originalRegion := Fiber014.originalRegion
      allMasks := Fiber014.allMasks
      properMasks := Fiber014.properMasks
      rawCertificates := Fiber014.rawCertificates
      normalizedCertificates := Fiber014.normalizedCertificates
      leadingRecords := Fiber014.leadingRecords
    }
  | .fiber015 => {
      originalLabels := Fiber015.originalLabels
      prefixLabels := Fiber015.prefixLabels
      terminalLabels := Fiber015.terminalLabels
      edgeLabels := Fiber015.edgeLabels
      originalSources := Fiber015.originalSources
      originalTargets := Fiber015.originalTargets
      terminalVertices := Fiber015.terminalVertices
      vertexEquiv := Fiber015.vertexEquiv
      originalGraph := Fiber015.originalGraph
      originalTerminals := Fiber015.originalTerminals
      graphCode := Fiber015.graphCode
      capacityLeft := Fiber015.capacityLeft
      capacityRight := Fiber015.capacityRight
      direction := Fiber015.direction
      step := Fiber015.step
      denominator := Fiber015.denominator
      left := Fiber015.left
      right := Fiber015.right
      originalRegion := Fiber015.originalRegion
      allMasks := Fiber015.allMasks
      properMasks := Fiber015.properMasks
      rawCertificates := Fiber015.rawCertificates
      normalizedCertificates := Fiber015.normalizedCertificates
      leadingRecords := Fiber015.leadingRecords
    }
  | .fiber016 => {
      originalLabels := Fiber016.originalLabels
      prefixLabels := Fiber016.prefixLabels
      terminalLabels := Fiber016.terminalLabels
      edgeLabels := Fiber016.edgeLabels
      originalSources := Fiber016.originalSources
      originalTargets := Fiber016.originalTargets
      terminalVertices := Fiber016.terminalVertices
      vertexEquiv := Fiber016.vertexEquiv
      originalGraph := Fiber016.originalGraph
      originalTerminals := Fiber016.originalTerminals
      graphCode := Fiber016.graphCode
      capacityLeft := Fiber016.capacityLeft
      capacityRight := Fiber016.capacityRight
      direction := Fiber016.direction
      step := Fiber016.step
      denominator := Fiber016.denominator
      left := Fiber016.left
      right := Fiber016.right
      originalRegion := Fiber016.originalRegion
      allMasks := Fiber016.allMasks
      properMasks := Fiber016.properMasks
      rawCertificates := Fiber016.rawCertificates
      normalizedCertificates := Fiber016.normalizedCertificates
      leadingRecords := Fiber016.leadingRecords
    }
  | .fiber017 => {
      originalLabels := Fiber017.originalLabels
      prefixLabels := Fiber017.prefixLabels
      terminalLabels := Fiber017.terminalLabels
      edgeLabels := Fiber017.edgeLabels
      originalSources := Fiber017.originalSources
      originalTargets := Fiber017.originalTargets
      terminalVertices := Fiber017.terminalVertices
      vertexEquiv := Fiber017.vertexEquiv
      originalGraph := Fiber017.originalGraph
      originalTerminals := Fiber017.originalTerminals
      graphCode := Fiber017.graphCode
      capacityLeft := Fiber017.capacityLeft
      capacityRight := Fiber017.capacityRight
      direction := Fiber017.direction
      step := Fiber017.step
      denominator := Fiber017.denominator
      left := Fiber017.left
      right := Fiber017.right
      originalRegion := Fiber017.originalRegion
      allMasks := Fiber017.allMasks
      properMasks := Fiber017.properMasks
      rawCertificates := Fiber017.rawCertificates
      normalizedCertificates := Fiber017.normalizedCertificates
      leadingRecords := Fiber017.leadingRecords
    }
  | .fiber018 => {
      originalLabels := Fiber018.originalLabels
      prefixLabels := Fiber018.prefixLabels
      terminalLabels := Fiber018.terminalLabels
      edgeLabels := Fiber018.edgeLabels
      originalSources := Fiber018.originalSources
      originalTargets := Fiber018.originalTargets
      terminalVertices := Fiber018.terminalVertices
      vertexEquiv := Fiber018.vertexEquiv
      originalGraph := Fiber018.originalGraph
      originalTerminals := Fiber018.originalTerminals
      graphCode := Fiber018.graphCode
      capacityLeft := Fiber018.capacityLeft
      capacityRight := Fiber018.capacityRight
      direction := Fiber018.direction
      step := Fiber018.step
      denominator := Fiber018.denominator
      left := Fiber018.left
      right := Fiber018.right
      originalRegion := Fiber018.originalRegion
      allMasks := Fiber018.allMasks
      properMasks := Fiber018.properMasks
      rawCertificates := Fiber018.rawCertificates
      normalizedCertificates := Fiber018.normalizedCertificates
      leadingRecords := Fiber018.leadingRecords
    }
  | .fiber019 => {
      originalLabels := Fiber019.originalLabels
      prefixLabels := Fiber019.prefixLabels
      terminalLabels := Fiber019.terminalLabels
      edgeLabels := Fiber019.edgeLabels
      originalSources := Fiber019.originalSources
      originalTargets := Fiber019.originalTargets
      terminalVertices := Fiber019.terminalVertices
      vertexEquiv := Fiber019.vertexEquiv
      originalGraph := Fiber019.originalGraph
      originalTerminals := Fiber019.originalTerminals
      graphCode := Fiber019.graphCode
      capacityLeft := Fiber019.capacityLeft
      capacityRight := Fiber019.capacityRight
      direction := Fiber019.direction
      step := Fiber019.step
      denominator := Fiber019.denominator
      left := Fiber019.left
      right := Fiber019.right
      originalRegion := Fiber019.originalRegion
      allMasks := Fiber019.allMasks
      properMasks := Fiber019.properMasks
      rawCertificates := Fiber019.rawCertificates
      normalizedCertificates := Fiber019.normalizedCertificates
      leadingRecords := Fiber019.leadingRecords
    }

abbrev ProperWitness := (c : Case) × Fin (properCount c)
abbrev AllMaskWitness := (c : Case) × Fin (2 ^ terminalCount c)

theorem caseIndex_bijective : Function.Bijective caseIndex := by
  decide +kernel

theorem case_card : Fintype.card Case = 19 := by
  decide +kernel

theorem proper_count_formula : 16 * 254 + 2 * 62 + 126 = (4314 : ℕ) := by
  decide +kernel

theorem all_mask_count_formula : 16 * 256 + 2 * 64 + 128 = (4352 : ℕ) := by
  decide +kernel

theorem proper_count_exact (c : Case) : properCount c = 2 ^ terminalCount c - 2 := by
  cases c <;> decide +kernel

theorem proper_count_sum : (∑ c : Case, properCount c) = 4314 := by
  decide +kernel

theorem all_mask_count_sum : (∑ c : Case, 2 ^ terminalCount c) = 4352 := by
  decide +kernel

theorem proper_witness_card : Fintype.card ProperWitness = 4314 := by
  rw [Fintype.card_sigma]
  simpa only [Fintype.card_fin] using proper_count_sum

theorem all_mask_witness_card : Fintype.card AllMaskWitness = 4352 := by
  rw [Fintype.card_sigma]
  simpa only [Fintype.card_fin] using all_mask_count_sum

set_option maxHeartbeats 1800000 in
theorem proper_mask_ordinal (c : Case) (r : Fin (properCount c)) :
    ((input c).properMasks.get r).val = r.val + 1 := by
  cases c <;> revert r <;> decide +kernel

theorem proper_mask_injective (c : Case) : Function.Injective (input c).properMasks.get := by
  intro r s h
  apply Fin.ext
  have hv := congrArg Fin.val h
  rw [proper_mask_ordinal, proper_mask_ordinal] at hv
  exact Nat.add_right_cancel hv

theorem denominator_positive (c : Case) : 0 < (input c).denominator := by
  cases c with
  | fiber001 => exact Fiber001.denominator_positive
  | fiber002 => exact Fiber002.denominator_positive
  | fiber003 => exact Fiber003.denominator_positive
  | fiber004 => exact Fiber004.denominator_positive
  | fiber005 => exact Fiber005.denominator_positive
  | fiber006 => exact Fiber006.denominator_positive
  | fiber007 => exact Fiber007.denominator_positive
  | fiber008 => exact Fiber008.denominator_positive
  | fiber009 => exact Fiber009.denominator_positive
  | fiber010 => exact Fiber010.denominator_positive
  | fiber011 => exact Fiber011.denominator_positive
  | fiber012 => exact Fiber012.denominator_positive
  | fiber013 => exact Fiber013.denominator_positive
  | fiber014 => exact Fiber014.denominator_positive
  | fiber015 => exact Fiber015.denominator_positive
  | fiber016 => exact Fiber016.denominator_positive
  | fiber017 => exact Fiber017.denominator_positive
  | fiber018 => exact Fiber018.denominator_positive
  | fiber019 => exact Fiber019.denominator_positive

theorem capacity_left_positive (c : Case) (a : Fin (edgeCount c)) : 0 < (input c).capacityLeft a := by
  cases c with
  | fiber001 => exact Fiber001.capacityLeft_positive a
  | fiber002 => exact Fiber002.capacityLeft_positive a
  | fiber003 => exact Fiber003.capacityLeft_positive a
  | fiber004 => exact Fiber004.capacityLeft_positive a
  | fiber005 => exact Fiber005.capacityLeft_positive a
  | fiber006 => exact Fiber006.capacityLeft_positive a
  | fiber007 => exact Fiber007.capacityLeft_positive a
  | fiber008 => exact Fiber008.capacityLeft_positive a
  | fiber009 => exact Fiber009.capacityLeft_positive a
  | fiber010 => exact Fiber010.capacityLeft_positive a
  | fiber011 => exact Fiber011.capacityLeft_positive a
  | fiber012 => exact Fiber012.capacityLeft_positive a
  | fiber013 => exact Fiber013.capacityLeft_positive a
  | fiber014 => exact Fiber014.capacityLeft_positive a
  | fiber015 => exact Fiber015.capacityLeft_positive a
  | fiber016 => exact Fiber016.capacityLeft_positive a
  | fiber017 => exact Fiber017.capacityLeft_positive a
  | fiber018 => exact Fiber018.capacityLeft_positive a
  | fiber019 => exact Fiber019.capacityLeft_positive a

theorem capacity_right_positive (c : Case) (a : Fin (edgeCount c)) : 0 < (input c).capacityRight a := by
  cases c with
  | fiber001 => exact Fiber001.capacityRight_positive a
  | fiber002 => exact Fiber002.capacityRight_positive a
  | fiber003 => exact Fiber003.capacityRight_positive a
  | fiber004 => exact Fiber004.capacityRight_positive a
  | fiber005 => exact Fiber005.capacityRight_positive a
  | fiber006 => exact Fiber006.capacityRight_positive a
  | fiber007 => exact Fiber007.capacityRight_positive a
  | fiber008 => exact Fiber008.capacityRight_positive a
  | fiber009 => exact Fiber009.capacityRight_positive a
  | fiber010 => exact Fiber010.capacityRight_positive a
  | fiber011 => exact Fiber011.capacityRight_positive a
  | fiber012 => exact Fiber012.capacityRight_positive a
  | fiber013 => exact Fiber013.capacityRight_positive a
  | fiber014 => exact Fiber014.capacityRight_positive a
  | fiber015 => exact Fiber015.capacityRight_positive a
  | fiber016 => exact Fiber016.capacityRight_positive a
  | fiber017 => exact Fiber017.capacityRight_positive a
  | fiber018 => exact Fiber018.capacityRight_positive a
  | fiber019 => exact Fiber019.capacityRight_positive a

theorem perturbation_exact (c : Case) (a : Fin (edgeCount c)) :
    (input c).capacityRight a = (input c).capacityLeft a + (input c).step * ((input c).direction.get a : ℚ) := by
  cases c with
  | fiber001 => exact Fiber001.perturbation_exact a
  | fiber002 => exact Fiber002.perturbation_exact a
  | fiber003 => exact Fiber003.perturbation_exact a
  | fiber004 => exact Fiber004.perturbation_exact a
  | fiber005 => exact Fiber005.perturbation_exact a
  | fiber006 => exact Fiber006.perturbation_exact a
  | fiber007 => exact Fiber007.perturbation_exact a
  | fiber008 => exact Fiber008.perturbation_exact a
  | fiber009 => exact Fiber009.perturbation_exact a
  | fiber010 => exact Fiber010.perturbation_exact a
  | fiber011 => exact Fiber011.perturbation_exact a
  | fiber012 => exact Fiber012.perturbation_exact a
  | fiber013 => exact Fiber013.perturbation_exact a
  | fiber014 => exact Fiber014.perturbation_exact a
  | fiber015 => exact Fiber015.perturbation_exact a
  | fiber016 => exact Fiber016.perturbation_exact a
  | fiber017 => exact Fiber017.perturbation_exact a
  | fiber018 => exact Fiber018.perturbation_exact a
  | fiber019 => exact Fiber019.perturbation_exact a

theorem scaling_left_rational (c : Case) (a : Fin (edgeCount c)) :
    (input c).capacityLeft a = ((input c).left.get a : ℚ) / (input c).denominator := by
  cases c with
  | fiber001 => exact Fiber001.scalingLeftQ a
  | fiber002 => exact Fiber002.scalingLeftQ a
  | fiber003 => exact Fiber003.scalingLeftQ a
  | fiber004 => exact Fiber004.scalingLeftQ a
  | fiber005 => exact Fiber005.scalingLeftQ a
  | fiber006 => exact Fiber006.scalingLeftQ a
  | fiber007 => exact Fiber007.scalingLeftQ a
  | fiber008 => exact Fiber008.scalingLeftQ a
  | fiber009 => exact Fiber009.scalingLeftQ a
  | fiber010 => exact Fiber010.scalingLeftQ a
  | fiber011 => exact Fiber011.scalingLeftQ a
  | fiber012 => exact Fiber012.scalingLeftQ a
  | fiber013 => exact Fiber013.scalingLeftQ a
  | fiber014 => exact Fiber014.scalingLeftQ a
  | fiber015 => exact Fiber015.scalingLeftQ a
  | fiber016 => exact Fiber016.scalingLeftQ a
  | fiber017 => exact Fiber017.scalingLeftQ a
  | fiber018 => exact Fiber018.scalingLeftQ a
  | fiber019 => exact Fiber019.scalingLeftQ a

theorem scaling_right_rational (c : Case) (a : Fin (edgeCount c)) :
    (input c).capacityRight a = ((input c).right.get a : ℚ) / (input c).denominator := by
  cases c with
  | fiber001 => exact Fiber001.scalingRightQ a
  | fiber002 => exact Fiber002.scalingRightQ a
  | fiber003 => exact Fiber003.scalingRightQ a
  | fiber004 => exact Fiber004.scalingRightQ a
  | fiber005 => exact Fiber005.scalingRightQ a
  | fiber006 => exact Fiber006.scalingRightQ a
  | fiber007 => exact Fiber007.scalingRightQ a
  | fiber008 => exact Fiber008.scalingRightQ a
  | fiber009 => exact Fiber009.scalingRightQ a
  | fiber010 => exact Fiber010.scalingRightQ a
  | fiber011 => exact Fiber011.scalingRightQ a
  | fiber012 => exact Fiber012.scalingRightQ a
  | fiber013 => exact Fiber013.scalingRightQ a
  | fiber014 => exact Fiber014.scalingRightQ a
  | fiber015 => exact Fiber015.scalingRightQ a
  | fiber016 => exact Fiber016.scalingRightQ a
  | fiber017 => exact Fiber017.scalingRightQ a
  | fiber018 => exact Fiber018.scalingRightQ a
  | fiber019 => exact Fiber019.scalingRightQ a

theorem scaling_left_real (c : Case) (a : Fin (edgeCount c)) :
    ((input c).capacityLeft a : ℝ) = ((input c).left.get a : ℝ) / (input c).denominator := by
  cases c with
  | fiber001 => exact Fiber001.scalingLeft a
  | fiber002 => exact Fiber002.scalingLeft a
  | fiber003 => exact Fiber003.scalingLeft a
  | fiber004 => exact Fiber004.scalingLeft a
  | fiber005 => exact Fiber005.scalingLeft a
  | fiber006 => exact Fiber006.scalingLeft a
  | fiber007 => exact Fiber007.scalingLeft a
  | fiber008 => exact Fiber008.scalingLeft a
  | fiber009 => exact Fiber009.scalingLeft a
  | fiber010 => exact Fiber010.scalingLeft a
  | fiber011 => exact Fiber011.scalingLeft a
  | fiber012 => exact Fiber012.scalingLeft a
  | fiber013 => exact Fiber013.scalingLeft a
  | fiber014 => exact Fiber014.scalingLeft a
  | fiber015 => exact Fiber015.scalingLeft a
  | fiber016 => exact Fiber016.scalingLeft a
  | fiber017 => exact Fiber017.scalingLeft a
  | fiber018 => exact Fiber018.scalingLeft a
  | fiber019 => exact Fiber019.scalingLeft a

theorem scaling_right_real (c : Case) (a : Fin (edgeCount c)) :
    ((input c).capacityRight a : ℝ) = ((input c).right.get a : ℝ) / (input c).denominator := by
  cases c with
  | fiber001 => exact Fiber001.scalingRight a
  | fiber002 => exact Fiber002.scalingRight a
  | fiber003 => exact Fiber003.scalingRight a
  | fiber004 => exact Fiber004.scalingRight a
  | fiber005 => exact Fiber005.scalingRight a
  | fiber006 => exact Fiber006.scalingRight a
  | fiber007 => exact Fiber007.scalingRight a
  | fiber008 => exact Fiber008.scalingRight a
  | fiber009 => exact Fiber009.scalingRight a
  | fiber010 => exact Fiber010.scalingRight a
  | fiber011 => exact Fiber011.scalingRight a
  | fiber012 => exact Fiber012.scalingRight a
  | fiber013 => exact Fiber013.scalingRight a
  | fiber014 => exact Fiber014.scalingRight a
  | fiber015 => exact Fiber015.scalingRight a
  | fiber016 => exact Fiber016.scalingRight a
  | fiber017 => exact Fiber017.scalingRight a
  | fiber018 => exact Fiber018.scalingRight a
  | fiber019 => exact Fiber019.scalingRight a

theorem all_masks_return (c : Case) (b : Fin (2 ^ terminalCount c)) : (input c).allMasks.get b = b := by
  cases c with
  | fiber001 => exact Fiber001.all_masks_return b
  | fiber002 => exact Fiber002.all_masks_return b
  | fiber003 => exact Fiber003.all_masks_return b
  | fiber004 => exact Fiber004.all_masks_return b
  | fiber005 => exact Fiber005.all_masks_return b
  | fiber006 => exact Fiber006.all_masks_return b
  | fiber007 => exact Fiber007.all_masks_return b
  | fiber008 => exact Fiber008.all_masks_return b
  | fiber009 => exact Fiber009.all_masks_return b
  | fiber010 => exact Fiber010.all_masks_return b
  | fiber011 => exact Fiber011.all_masks_return b
  | fiber012 => exact Fiber012.all_masks_return b
  | fiber013 => exact Fiber013.all_masks_return b
  | fiber014 => exact Fiber014.all_masks_return b
  | fiber015 => exact Fiber015.all_masks_return b
  | fiber016 => exact Fiber016.all_masks_return b
  | fiber017 => exact Fiber017.all_masks_return b
  | fiber018 => exact Fiber018.all_masks_return b
  | fiber019 => exact Fiber019.all_masks_return b

theorem proper_masks_complete (c : Case) (b : Fin (2 ^ terminalCount c))
    (h0 : 0 < b.val) (h1 : b.val < 2 ^ terminalCount c - 1) :
    ∃ r, (input c).properMasks.get r = b := by
  cases c with
  | fiber001 => exact Fiber001.proper_masks_complete b h0 h1
  | fiber002 => exact Fiber002.proper_masks_complete b h0 h1
  | fiber003 => exact Fiber003.proper_masks_complete b h0 h1
  | fiber004 => exact Fiber004.proper_masks_complete b h0 h1
  | fiber005 => exact Fiber005.proper_masks_complete b h0 h1
  | fiber006 => exact Fiber006.proper_masks_complete b h0 h1
  | fiber007 => exact Fiber007.proper_masks_complete b h0 h1
  | fiber008 => exact Fiber008.proper_masks_complete b h0 h1
  | fiber009 => exact Fiber009.proper_masks_complete b h0 h1
  | fiber010 => exact Fiber010.proper_masks_complete b h0 h1
  | fiber011 => exact Fiber011.proper_masks_complete b h0 h1
  | fiber012 => exact Fiber012.proper_masks_complete b h0 h1
  | fiber013 => exact Fiber013.proper_masks_complete b h0 h1
  | fiber014 => exact Fiber014.proper_masks_complete b h0 h1
  | fiber015 => exact Fiber015.proper_masks_complete b h0 h1
  | fiber016 => exact Fiber016.proper_masks_complete b h0 h1
  | fiber017 => exact Fiber017.proper_masks_complete b h0 h1
  | fiber018 => exact Fiber018.proper_masks_complete b h0 h1
  | fiber019 => exact Fiber019.proper_masks_complete b h0 h1

theorem all_original_regions (c : Case) (A : Finset (Fin (vertexCount c)))
    (hA : A ⊆ (input c).originalTerminals) : ∃ b, (input c).originalRegion b = A := by
  cases c with
  | fiber001 => exact Fiber001.all_original_regions A hA
  | fiber002 => exact Fiber002.all_original_regions A hA
  | fiber003 => exact Fiber003.all_original_regions A hA
  | fiber004 => exact Fiber004.all_original_regions A hA
  | fiber005 => exact Fiber005.all_original_regions A hA
  | fiber006 => exact Fiber006.all_original_regions A hA
  | fiber007 => exact Fiber007.all_original_regions A hA
  | fiber008 => exact Fiber008.all_original_regions A hA
  | fiber009 => exact Fiber009.all_original_regions A hA
  | fiber010 => exact Fiber010.all_original_regions A hA
  | fiber011 => exact Fiber011.all_original_regions A hA
  | fiber012 => exact Fiber012.all_original_regions A hA
  | fiber013 => exact Fiber013.all_original_regions A hA
  | fiber014 => exact Fiber014.all_original_regions A hA
  | fiber015 => exact Fiber015.all_original_regions A hA
  | fiber016 => exact Fiber016.all_original_regions A hA
  | fiber017 => exact Fiber017.all_original_regions A hA
  | fiber018 => exact Fiber018.all_original_regions A hA
  | fiber019 => exact Fiber019.all_original_regions A hA

theorem all_raw_splits (c : Case) (r : Fin (properCount c)) :
    polynomial (input c).originalGraph (input c).originalTerminals ((input c).originalRegion ((input c).properMasks.get r)) (input c).left.get ≠
    polynomial (input c).originalGraph (input c).originalTerminals ((input c).originalRegion ((input c).properMasks.get r)) (input c).right.get := by
  cases c with
  | fiber001 => exact Fiber001.all_raw_splits r
  | fiber002 => exact Fiber002.all_raw_splits r
  | fiber003 => exact Fiber003.all_raw_splits r
  | fiber004 => exact Fiber004.all_raw_splits r
  | fiber005 => exact Fiber005.all_raw_splits r
  | fiber006 => exact Fiber006.all_raw_splits r
  | fiber007 => exact Fiber007.all_raw_splits r
  | fiber008 => exact Fiber008.all_raw_splits r
  | fiber009 => exact Fiber009.all_raw_splits r
  | fiber010 => exact Fiber010.all_raw_splits r
  | fiber011 => exact Fiber011.all_raw_splits r
  | fiber012 => exact Fiber012.all_raw_splits r
  | fiber013 => exact Fiber013.all_raw_splits r
  | fiber014 => exact Fiber014.all_raw_splits r
  | fiber015 => exact Fiber015.all_raw_splits r
  | fiber016 => exact Fiber016.all_raw_splits r
  | fiber017 => exact Fiber017.all_raw_splits r
  | fiber018 => exact Fiber018.all_raw_splits r
  | fiber019 => exact Fiber019.all_raw_splits r

theorem all_normalized_splits (c : Case) (r : Fin (properCount c)) :
    Ratio.normalized (input c).originalGraph (input c).originalTerminals ((input c).originalRegion ((input c).properMasks.get r)) (input c).left.get ≠
    Ratio.normalized (input c).originalGraph (input c).originalTerminals ((input c).originalRegion ((input c).properMasks.get r)) (input c).right.get := by
  cases c with
  | fiber001 => exact Fiber001.all_normalized_splits r
  | fiber002 => exact Fiber002.all_normalized_splits r
  | fiber003 => exact Fiber003.all_normalized_splits r
  | fiber004 => exact Fiber004.all_normalized_splits r
  | fiber005 => exact Fiber005.all_normalized_splits r
  | fiber006 => exact Fiber006.all_normalized_splits r
  | fiber007 => exact Fiber007.all_normalized_splits r
  | fiber008 => exact Fiber008.all_normalized_splits r
  | fiber009 => exact Fiber009.all_normalized_splits r
  | fiber010 => exact Fiber010.all_normalized_splits r
  | fiber011 => exact Fiber011.all_normalized_splits r
  | fiber012 => exact Fiber012.all_normalized_splits r
  | fiber013 => exact Fiber013.all_normalized_splits r
  | fiber014 => exact Fiber014.all_normalized_splits r
  | fiber015 => exact Fiber015.all_normalized_splits r
  | fiber016 => exact Fiber016.all_normalized_splits r
  | fiber017 => exact Fiber017.all_normalized_splits r
  | fiber018 => exact Fiber018.all_normalized_splits r
  | fiber019 => exact Fiber019.all_normalized_splits r

theorem all_shared_leading_minCut (c : Case) (b : Fin (2 ^ terminalCount c)) :
    CutGraph.minCut (input c).originalGraph (input c).originalTerminals ((input c).originalRegion b)
      (fun a => ((input c).capacityLeft a : ℝ)) =
      (((input c).leadingRecords.get b).exponent : ℝ) / (input c).denominator ∧
    CutGraph.minCut (input c).originalGraph (input c).originalTerminals ((input c).originalRegion b)
      (fun a => ((input c).capacityRight a : ℝ)) =
      (((input c).leadingRecords.get b).exponent : ℝ) / (input c).denominator := by
  cases c with
  | fiber001 => exact Fiber001.all_shared_leading_minCut b
  | fiber002 => exact Fiber002.all_shared_leading_minCut b
  | fiber003 => exact Fiber003.all_shared_leading_minCut b
  | fiber004 => exact Fiber004.all_shared_leading_minCut b
  | fiber005 => exact Fiber005.all_shared_leading_minCut b
  | fiber006 => exact Fiber006.all_shared_leading_minCut b
  | fiber007 => exact Fiber007.all_shared_leading_minCut b
  | fiber008 => exact Fiber008.all_shared_leading_minCut b
  | fiber009 => exact Fiber009.all_shared_leading_minCut b
  | fiber010 => exact Fiber010.all_shared_leading_minCut b
  | fiber011 => exact Fiber011.all_shared_leading_minCut b
  | fiber012 => exact Fiber012.all_shared_leading_minCut b
  | fiber013 => exact Fiber013.all_shared_leading_minCut b
  | fiber014 => exact Fiber014.all_shared_leading_minCut b
  | fiber015 => exact Fiber015.all_shared_leading_minCut b
  | fiber016 => exact Fiber016.all_shared_leading_minCut b
  | fiber017 => exact Fiber017.all_shared_leading_minCut b
  | fiber018 => exact Fiber018.all_shared_leading_minCut b
  | fiber019 => exact Fiber019.all_shared_leading_minCut b

theorem all_leading_left_unique_card (c : Case) (b : Fin (2 ^ terminalCount c)) :
    (Finset.univ.filter (fun s : CutGraph.Cut (input c).originalTerminals ((input c).originalRegion b) =>
      exponent (input c).originalGraph (input c).originalTerminals ((input c).originalRegion b) (input c).left.get s =
        ((input c).leadingRecords.get b).exponent)).card = 1 := by
  cases c with
  | fiber001 => exact Fiber001.all_leading_left_unique_card b
  | fiber002 => exact Fiber002.all_leading_left_unique_card b
  | fiber003 => exact Fiber003.all_leading_left_unique_card b
  | fiber004 => exact Fiber004.all_leading_left_unique_card b
  | fiber005 => exact Fiber005.all_leading_left_unique_card b
  | fiber006 => exact Fiber006.all_leading_left_unique_card b
  | fiber007 => exact Fiber007.all_leading_left_unique_card b
  | fiber008 => exact Fiber008.all_leading_left_unique_card b
  | fiber009 => exact Fiber009.all_leading_left_unique_card b
  | fiber010 => exact Fiber010.all_leading_left_unique_card b
  | fiber011 => exact Fiber011.all_leading_left_unique_card b
  | fiber012 => exact Fiber012.all_leading_left_unique_card b
  | fiber013 => exact Fiber013.all_leading_left_unique_card b
  | fiber014 => exact Fiber014.all_leading_left_unique_card b
  | fiber015 => exact Fiber015.all_leading_left_unique_card b
  | fiber016 => exact Fiber016.all_leading_left_unique_card b
  | fiber017 => exact Fiber017.all_leading_left_unique_card b
  | fiber018 => exact Fiber018.all_leading_left_unique_card b
  | fiber019 => exact Fiber019.all_leading_left_unique_card b

theorem all_leading_right_unique_card (c : Case) (b : Fin (2 ^ terminalCount c)) :
    (Finset.univ.filter (fun s : CutGraph.Cut (input c).originalTerminals ((input c).originalRegion b) =>
      exponent (input c).originalGraph (input c).originalTerminals ((input c).originalRegion b) (input c).right.get s =
        ((input c).leadingRecords.get b).exponent)).card = 1 := by
  cases c with
  | fiber001 => exact Fiber001.all_leading_right_unique_card b
  | fiber002 => exact Fiber002.all_leading_right_unique_card b
  | fiber003 => exact Fiber003.all_leading_right_unique_card b
  | fiber004 => exact Fiber004.all_leading_right_unique_card b
  | fiber005 => exact Fiber005.all_leading_right_unique_card b
  | fiber006 => exact Fiber006.all_leading_right_unique_card b
  | fiber007 => exact Fiber007.all_leading_right_unique_card b
  | fiber008 => exact Fiber008.all_leading_right_unique_card b
  | fiber009 => exact Fiber009.all_leading_right_unique_card b
  | fiber010 => exact Fiber010.all_leading_right_unique_card b
  | fiber011 => exact Fiber011.all_leading_right_unique_card b
  | fiber012 => exact Fiber012.all_leading_right_unique_card b
  | fiber013 => exact Fiber013.all_leading_right_unique_card b
  | fiber014 => exact Fiber014.all_leading_right_unique_card b
  | fiber015 => exact Fiber015.all_leading_right_unique_card b
  | fiber016 => exact Fiber016.all_leading_right_unique_card b
  | fiber017 => exact Fiber017.all_leading_right_unique_card b
  | fiber018 => exact Fiber018.all_leading_right_unique_card b
  | fiber019 => exact Fiber019.all_leading_right_unique_card b

end SixBirdsQGGR.CutPartition.Exported.Union19
