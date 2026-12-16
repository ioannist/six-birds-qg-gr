import CutExportBase

/-! SOURCE ONLY: exact original labels/edges/capacities; explicit vertex relabel. -/
open scoped BigOperators
namespace SixBirdsQGGR.CutPartition.Exported.Fiber008
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def originalLabels : Vector String 9 := #v["<I1+I2>", "<Y:<I1+I2>+I0+I3>", "B0", "B1", "B2", "B3", "B4", "B5", "I0"]
def prefixLabels : Vector String 9 := #v["B0", "B1", "B2", "B3", "B4", "B5", "<I1+I2>", "<Y:<I1+I2>+I0+I3>", "I0"]
def terminalLabels : Vector String 6 := #v["B0", "B1", "B2", "B3", "B4", "B5"]
def edgeLabels : Vector (String × String) 9 := #v[("<I1+I2>", "<Y:<I1+I2>+I0+I3>"), ("<I1+I2>", "B1"), ("<I1+I2>", "B2"), ("<I1+I2>", "B4"), ("<Y:<I1+I2>+I0+I3>", "B3"), ("<Y:<I1+I2>+I0+I3>", "I0"), ("B0", "I0"), ("B4", "I0"), ("B5", "I0")]
def originalSources : Vector (Fin 9) 9 := #v[0, 0, 0, 0, 1, 1, 2, 6, 7]
def originalTargets : Vector (Fin 9) 9 := #v[1, 3, 4, 6, 5, 8, 8, 8, 8]
def terminalVertices : Vector (Fin 9) 6 := #v[2, 3, 4, 5, 6, 7]
def forward : Vector (Fin 9) 9 := #v[6, 7, 0, 1, 2, 3, 4, 5, 8]
def inverse : Vector (Fin 9) 9 := #v[2, 3, 4, 5, 6, 7, 0, 1, 8]

def originalGraph : CutGraph.Graph (Fin 9) (Fin 9) where
  source := originalSources.get
  target := originalTargets.get
def originalTerminals : Finset (Fin 9) := {2, 3, 4, 5, 6, 7}

def vertexEquiv : Fin 9 ≃ Fin 9 where
  toFun := forward.get
  invFun := inverse.get
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

def graphCode : Codes.GraphCode 6 3 9 where
  sources := #v[6, 6, 6, 6, 7, 7, 0, 4, 5]
  targets := #v[7, 1, 2, 4, 3, 8, 8, 8, 8]

def capacityLeft : Fin 9 → ℚ := ![((19327353111 : ℚ) / 8589934592), ((738734374937 : ℚ) / 858993459200), ((438086664217 : ℚ) / 429496729600), ((120259087113 : ℚ) / 214748364800), ((223338299417 : ℚ) / 214748364800), ((498216210511 : ℚ) / 214748364800), ((395136991237 : ℚ) / 343597383680), ((115964114217 : ℚ) / 214748364800), ((58518929433 : ℚ) / 53687091200)]
def capacityRight : Fin 9 → ℚ := ![((16527034388583 : ℚ) / 6871947673600), ((738734374937 : ℚ) / 858993459200), ((438086664217 : ℚ) / 429496729600), ((4913442687399 : ℚ) / 6871947673600), ((223338299417 : ℚ) / 214748364800), ((14877766836569 : ℚ) / 6871947673600), ((395136991237 : ℚ) / 343597383680), ((2645699755161 : ℚ) / 6871947673600), ((58518929433 : ℚ) / 53687091200)]
def direction : Vector ℤ 9 := #v[1, 0, 0, 1, 0, -1, 0, -1, 0]
def step : ℚ := ((1065151899783 : ℚ) / 6871947673600)
def denominator : ℕ := 6871947673600
def left : Vector ℕ 9 := #v[15461882488800, 5909874999496, 7009386627472, 3848290787616, 7146825581344, 15942918736352, 7902739824740, 3710851654944, 7490422967424]
def right : Vector ℕ 9 := #v[16527034388583, 5909874999496, 7009386627472, 4913442687399, 7146825581344, 14877766836569, 7902739824740, 2645699755161, 7490422967424]
def maskBits (b : Fin (2 ^ 6)) (j : Fin 6) : Bool :=
  decide (b.val / 2 ^ j.val % 2 = 1)
def originalRegion (b : Fin (2 ^ 6)) : Finset (Fin 9) :=
  originalTerminals.filter (fun v => ∃ j : Fin 6, terminalVertices.get j = v ∧ maskBits b j = true)
def allMasks : Vector (Fin (2 ^ 6)) 64 := #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]
def properMasks : Vector (Fin (2 ^ 6)) 62 := #v[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62]
def rawCertificates : Vector Codes.CoefficientCertificate 62 := #v[⟨25013889559154, 0, 1⟩, ⟨26319559903888, 1, 0⟩, ⟨30923764558650, 0, 1⟩, ⟨25220048275912, 1, 0⟩, ⟨32023276186626, 0, 1⟩, ⟨19310173276416, 1, 0⟩, ⟨27212913101156, 1, 0⟩, ⟨39376260484728, 1, 0⟩, ⟨32160715140498, 0, 1⟩, ⟨33466385485232, 1, 0⟩, ⟨38070590139994, 0, 1⟩, ⟨32366873857256, 1, 0⟩, ⟨39170101767970, 0, 1⟩, ⟨26456998857760, 1, 0⟩, ⟨34359738682500, 1, 0⟩, ⟨37589553800042, 0, 1⟩, ⟨33947421825184, 1, 0⟩, ⟨31679678800546, 0, 1⟩, ⟨39582418625286, 0, 1⟩, ⟨30580167172570, 0, 1⟩, ⟨38482906997310, 0, 1⟩, ⟨24670292173074, 0, 1⟩, ⟨32573031997814, 0, 1⟩, ⟨30442728218698, 0, 1⟩, ⟨26800596243840, 1, 0⟩, ⟨24532853219202, 0, 1⟩, ⟨32435593043942, 0, 1⟩, ⟨23433341591226, 0, 1⟩, ⟨31336081415966, 0, 1⟩, ⟨17523466591730, 0, 1⟩, ⟨25426206416470, 0, 1⟩, ⟨25426206416470, 0, 1⟩, ⟨17523466591730, 0, 1⟩, ⟨31336081415966, 0, 1⟩, ⟨23433341591226, 0, 1⟩, ⟨32435593043942, 0, 1⟩, ⟨24532853219202, 0, 1⟩, ⟨26800596243840, 1, 0⟩, ⟨30442728218698, 0, 1⟩, ⟨32573031997814, 0, 1⟩, ⟨24670292173074, 0, 1⟩, ⟨38482906997310, 0, 1⟩, ⟨30580167172570, 0, 1⟩, ⟨39582418625286, 0, 1⟩, ⟨31679678800546, 0, 1⟩, ⟨33947421825184, 1, 0⟩, ⟨37589553800042, 0, 1⟩, ⟨34359738682500, 1, 0⟩, ⟨26456998857760, 1, 0⟩, ⟨39170101767970, 0, 1⟩, ⟨32366873857256, 1, 0⟩, ⟨38070590139994, 0, 1⟩, ⟨33466385485232, 1, 0⟩, ⟨32160715140498, 0, 1⟩, ⟨39376260484728, 1, 0⟩, ⟨27212913101156, 1, 0⟩, ⟨19310173276416, 1, 0⟩, ⟨32023276186626, 0, 1⟩, ⟨25220048275912, 1, 0⟩, ⟨30923764558650, 0, 1⟩, ⟨26319559903888, 1, 0⟩, ⟨25013889559154, 0, 1⟩]
def normalizedCertificates : Vector Codes.CoefficientCertificate 62 := #v[⟨25013889559154, 0, 1⟩, ⟨26319559903888, 1, 0⟩, ⟨30923764558650, 0, 1⟩, ⟨25220048275912, 1, 0⟩, ⟨32023276186626, 0, 1⟩, ⟨19310173276416, 1, 0⟩, ⟨27212913101156, 1, 0⟩, ⟨63634236128536, 0, 1⟩, ⟨32160715140498, 0, 1⟩, ⟨33466385485232, 1, 0⟩, ⟨38070590139994, 0, 1⟩, ⟨32366873857256, 1, 0⟩, ⟨39170101767970, 0, 1⟩, ⟨26456998857760, 1, 0⟩, ⟨34359738682500, 1, 0⟩, ⟨37589553800042, 0, 1⟩, ⟨33947421825184, 1, 0⟩, ⟨31679678800546, 0, 1⟩, ⟨39582418625286, 0, 1⟩, ⟨30580167172570, 0, 1⟩, ⟨38482906997310, 0, 1⟩, ⟨24670292173074, 0, 1⟩, ⟨32573031997814, 0, 1⟩, ⟨30442728218698, 0, 1⟩, ⟨26800596243840, 1, 0⟩, ⟨24532853219202, 0, 1⟩, ⟨32435593043942, 0, 1⟩, ⟨23433341591226, 0, 1⟩, ⟨31336081415966, 0, 1⟩, ⟨17523466591730, 0, 1⟩, ⟨25426206416470, 0, 1⟩, ⟨25426206416470, 0, 1⟩, ⟨17523466591730, 0, 1⟩, ⟨31336081415966, 0, 1⟩, ⟨23433341591226, 0, 1⟩, ⟨32435593043942, 0, 1⟩, ⟨24532853219202, 0, 1⟩, ⟨26800596243840, 1, 0⟩, ⟨30442728218698, 0, 1⟩, ⟨32573031997814, 0, 1⟩, ⟨24670292173074, 0, 1⟩, ⟨38482906997310, 0, 1⟩, ⟨30580167172570, 0, 1⟩, ⟨39582418625286, 0, 1⟩, ⟨31679678800546, 0, 1⟩, ⟨33947421825184, 1, 0⟩, ⟨37589553800042, 0, 1⟩, ⟨34359738682500, 1, 0⟩, ⟨26456998857760, 1, 0⟩, ⟨39170101767970, 0, 1⟩, ⟨32366873857256, 1, 0⟩, ⟨38070590139994, 0, 1⟩, ⟨33466385485232, 1, 0⟩, ⟨32160715140498, 0, 1⟩, ⟨63634236128536, 0, 1⟩, ⟨27212913101156, 1, 0⟩, ⟨19310173276416, 1, 0⟩, ⟨32023276186626, 0, 1⟩, ⟨25220048275912, 1, 0⟩, ⟨30923764558650, 0, 1⟩, ⟨26319559903888, 1, 0⟩, ⟨25013889559154, 0, 1⟩]
def leadingRecords : Vector LeadingRecord 64 := #v[⟨0, 1, 1⟩, ⟨7902739824740, 1, 1⟩, ⟨5909874999496, 1, 1⟩, ⟨13812614824236, 1, 1⟩, ⟨7009386627472, 1, 1⟩, ⟨14912126452212, 1, 1⟩, ⟨12919261626968, 1, 1⟩, ⟨20822001451708, 1, 1⟩, ⟨7146825581344, 1, 1⟩, ⟨15049565406084, 1, 1⟩, ⟨13056700580840, 1, 1⟩, ⟨20959440405580, 1, 1⟩, ⟨14156212208816, 1, 1⟩, ⟨20959440409480, 1, 1⟩, ⟨19791209523968, 1, 1⟩, ⟨15049565409984, 1, 1⟩, ⟨7559142442560, 1, 1⟩, ⟨15461882267300, 1, 1⟩, ⟨13469017442056, 1, 1⟩, ⟨21371757266796, 1, 1⟩, ⟨14568529070032, 1, 1⟩, ⟨20547123548264, 1, 1⟩, ⟨19172734143744, 1, 1⟩, ⟨14637248548768, 1, 1⟩, ⟨14705968023904, 1, 1⟩, ⟨20409684594392, 1, 1⟩, ⟨20615843023400, 1, 1⟩, ⟨14499809594896, 1, 1⟩, ⟨21303037791660, 1, 1⟩, ⟨13400297966920, 1, 1⟩, ⟨15393162792164, 1, 1⟩, ⟨7490422967424, 1, 1⟩, ⟨7490422967424, 1, 1⟩, ⟨15393162792164, 1, 1⟩, ⟨13400297966920, 1, 1⟩, ⟨21303037791660, 1, 1⟩, ⟨14499809594896, 1, 1⟩, ⟨20615843023400, 1, 1⟩, ⟨20409684594392, 1, 1⟩, ⟨14705968023904, 1, 1⟩, ⟨14637248548768, 1, 1⟩, ⟨19172734143744, 1, 1⟩, ⟨20547123548264, 1, 1⟩, ⟨14568529070032, 1, 1⟩, ⟨21371757266796, 1, 1⟩, ⟨13469017442056, 1, 1⟩, ⟨15461882267300, 1, 1⟩, ⟨7559142442560, 1, 1⟩, ⟨15049565409984, 1, 1⟩, ⟨19791209523968, 1, 1⟩, ⟨20959440409480, 1, 1⟩, ⟨14156212208816, 1, 1⟩, ⟨20959440405580, 1, 1⟩, ⟨13056700580840, 1, 1⟩, ⟨15049565406084, 1, 1⟩, ⟨7146825581344, 1, 1⟩, ⟨20822001451708, 1, 1⟩, ⟨12919261626968, 1, 1⟩, ⟨14912126452212, 1, 1⟩, ⟨7009386627472, 1, 1⟩, ⟨13812614824236, 1, 1⟩, ⟨5909874999496, 1, 1⟩, ⟨7902739824740, 1, 1⟩, ⟨0, 1, 1⟩]

/-- Literal edge-label occurrences retain the original edge index. -/
theorem source_labels : ∀ a, (originalLabels.get (originalSources.get a),
    originalLabels.get (originalTargets.get a)) = edgeLabels.get a := by decide +kernel

theorem vertex_labels : ∀ v, prefixLabels.get (vertexEquiv v) = originalLabels.get v := by
  decide +kernel

theorem labels_injective : ∀ u v, originalLabels.get u = originalLabels.get v → u = v := by
  decide +kernel

theorem endpoints_source (a : Fin 9) :
    vertexEquiv (originalGraph.source a) = graphCode.graph.source a := by
  fin_cases a <;> rfl

theorem endpoints_target (a : Fin 9) :
    vertexEquiv (originalGraph.target a) = graphCode.graph.target a := by
  fin_cases a <;> rfl

theorem graph_transport : Relabel.graph vertexEquiv originalGraph = graphCode.graph := by
  change CutGraph.Graph.mk _ _ = CutGraph.Graph.mk _ _
  congr 1
  · funext a; exact endpoints_source a
  · funext a; exact endpoints_target a

theorem terminal_labels : ∀ j, originalLabels.get (terminalVertices.get j) = terminalLabels.get j := by
  decide +kernel

theorem terminals_transport :
    originalTerminals.map vertexEquiv.toEmbedding = Codes.terminals 6 3 := by
  decide +kernel

theorem mask_bit_order : ∀ b j, Codes.assignmentEquiv 6 b j = maskBits b j := by
  decide +kernel

theorem region_transport : ∀ b,
    (originalRegion b).map vertexEquiv.toEmbedding =
      Codes.region (i := 3) (Codes.assignmentEquiv 6 b) := by
  decide +kernel

theorem all_masks_return : ∀ b, allMasks.get b = b := by decide +kernel

theorem proper_masks_complete : ∀ b : Fin (2 ^ 6),
    0 < b.val → b.val < 2 ^ 6 - 1 → ∃ r, properMasks.get r = b := by
  decide +kernel

theorem original_region_subset (b : Fin (2 ^ 6)) : originalRegion b ⊆ originalTerminals := by
  intro v hv
  exact (Finset.mem_filter.mp hv).1

theorem all_original_regions (A : Finset (Fin 9)) (hA : A ⊆ originalTerminals) :
    ∃ b, originalRegion b = A := by
  have ht : A.map vertexEquiv.toEmbedding ⊆ Codes.terminals 6 3 := by
    rw [← terminals_transport]
    exact Finset.map_subset_map.mpr hA
  obtain ⟨b,hb⟩ := Codes.region_complete (t := 6) (i := 3) (A.map vertexEquiv.toEmbedding) ht
  refine ⟨b, ?_⟩
  apply Finset.map_injective vertexEquiv.toEmbedding
  rw [region_transport, hb]

theorem denominator_positive : 0 < denominator := by decide +kernel

theorem perturbation_exact : ∀ a,
    capacityRight a = capacityLeft a + step * (direction.get a : ℚ) := by
  decide +kernel

theorem capacityLeft_positive : ∀ a, 0 < capacityLeft a := by decide +kernel
theorem capacityRight_positive : ∀ a, 0 < capacityRight a := by decide +kernel

theorem scalingLeftQ : ∀ a, capacityLeft a = (left.get a : ℚ) / denominator := by
  decide +kernel

theorem scalingRightQ : ∀ a, capacityRight a = (right.get a : ℚ) / denominator := by
  decide +kernel

theorem scalingLeft (a : Fin 9) : (capacityLeft a : ℝ) = (left.get a : ℝ) / denominator := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (scalingLeftQ a)
  simpa only [Rat.cast_div, Rat.cast_natCast] using h

theorem scalingRight (a : Fin 9) : (capacityRight a : ℝ) = (right.get a : ℝ) / denominator := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (scalingRightQ a)
  simpa only [Rat.cast_div, Rat.cast_natCast] using h

/-- Actual full Cut equivalence, before the proved terminal/region rewrites. -/
def cutEquiv (b : Fin (2 ^ 6)) := Relabel.cuts vertexEquiv originalTerminals (originalRegion b)

theorem exponent_return (b : Fin (2 ^ 6)) (n : Fin 9 → ℕ)
    (s : CutGraph.Cut originalTerminals (originalRegion b)) :
    exponent (Relabel.graph vertexEquiv originalGraph)
      (originalTerminals.map vertexEquiv.toEmbedding)
      ((originalRegion b).map vertexEquiv.toEmbedding) n (cutEquiv b s) =
      exponent originalGraph originalTerminals (originalRegion b) n s :=
  Relabel.exponent_return vertexEquiv originalGraph originalTerminals (originalRegion b) n s

theorem polynomial_return (b : Fin (2 ^ 6)) (n : Fin 9 → ℕ) :
    polynomial graphCode.graph (Codes.terminals 6 3)
      (Codes.region (i := 3) (Codes.assignmentEquiv 6 b)) n =
      polynomial originalGraph originalTerminals (originalRegion b) n := by
  have h := Relabel.polynomial_return vertexEquiv originalGraph originalTerminals (originalRegion b) n
  simpa only [graph_transport, terminals_transport, region_transport] using h

theorem normalized_return (b : Fin (2 ^ 6)) (n : Fin 9 → ℕ) :
    Ratio.normalized graphCode.graph (Codes.terminals 6 3)
      (Codes.region (i := 3) (Codes.assignmentEquiv 6 b)) n =
      Ratio.normalized originalGraph originalTerminals (originalRegion b) n := by
  have h := Relabel.normalized_return vertexEquiv originalGraph originalTerminals (originalRegion b) n
  simpa only [graph_transport, terminals_transport, region_transport] using h

/-- Real costs return using the SAME shared denominator and original capacities. -/
theorem cost_left_return (b : Fin (2 ^ 6))
    (s : CutGraph.Cut originalTerminals (originalRegion b)) :
    Replica.GraphSoftMin.cost (Relabel.graph vertexEquiv originalGraph)
      (originalTerminals.map vertexEquiv.toEmbedding)
      ((originalRegion b).map vertexEquiv.toEmbedding) (fun a => (capacityLeft a : ℝ))
      (cutEquiv b s) =
    Replica.GraphSoftMin.cost originalGraph originalTerminals (originalRegion b)
      (fun a => (capacityLeft a : ℝ)) s := by
  rw [cost_scaled (Relabel.graph vertexEquiv originalGraph)
      (originalTerminals.map vertexEquiv.toEmbedding)
      ((originalRegion b).map vertexEquiv.toEmbedding) (fun a => (capacityLeft a : ℝ))
      denominator left.get scalingLeft,
    cost_scaled originalGraph originalTerminals (originalRegion b)
      (fun a => (capacityLeft a : ℝ)) denominator left.get scalingLeft, exponent_return]

theorem cost_right_return (b : Fin (2 ^ 6))
    (s : CutGraph.Cut originalTerminals (originalRegion b)) :
    Replica.GraphSoftMin.cost (Relabel.graph vertexEquiv originalGraph)
      (originalTerminals.map vertexEquiv.toEmbedding)
      ((originalRegion b).map vertexEquiv.toEmbedding) (fun a => (capacityRight a : ℝ))
      (cutEquiv b s) =
    Replica.GraphSoftMin.cost originalGraph originalTerminals (originalRegion b)
      (fun a => (capacityRight a : ℝ)) s := by
  rw [cost_scaled (Relabel.graph vertexEquiv originalGraph)
      (originalTerminals.map vertexEquiv.toEmbedding)
      ((originalRegion b).map vertexEquiv.toEmbedding) (fun a => (capacityRight a : ℝ))
      denominator right.get scalingRight,
    cost_scaled originalGraph originalTerminals (originalRegion b)
      (fun a => (capacityRight a : ℝ)) denominator right.get scalingRight, exponent_return]

theorem raw_certificate_return (b : Fin (2 ^ 6)) (c : Codes.CoefficientCertificate)
    (hc : Codes.checkRaw graphCode left right (Codes.assignmentEquiv 6 b) c = true) :
    polynomial originalGraph originalTerminals (originalRegion b) left.get ≠
      polynomial originalGraph originalTerminals (originalRegion b) right.get := by
  have h := Codes.checkRaw_sound graphCode left right (Codes.assignmentEquiv 6 b) c hc
  simpa only [polynomial_return] using h

theorem normalized_certificate_return (b : Fin (2 ^ 6)) (c : Codes.CoefficientCertificate)
    (hc : Codes.checkNormalized graphCode left right (Codes.assignmentEquiv 6 b) c = true) :
    Ratio.normalized originalGraph originalTerminals (originalRegion b) left.get ≠
      Ratio.normalized originalGraph originalTerminals (originalRegion b) right.get := by
  have h := Codes.checkNormalized_sound graphCode left right (Codes.assignmentEquiv 6 b) c hc
  simpa only [normalized_return] using h


theorem leading_left_degree (b : Fin (2 ^ 6)) (k : ℕ)
    (hc : Codes.checkLeading graphCode left (Codes.assignmentEquiv 6 b) k = true) :
    (polynomial originalGraph originalTerminals (originalRegion b) left.get).natTrailingDegree = k := by
  have h := Codes.checkLeading_degree graphCode left (Codes.assignmentEquiv 6 b) k hc
  simpa only [polynomial_return] using h

theorem leading_left_coefficient (b : Fin (2 ^ 6)) (k : ℕ)
    (hc : Codes.checkLeading graphCode left (Codes.assignmentEquiv 6 b) k = true) :
    (polynomial originalGraph originalTerminals (originalRegion b) left.get).coeff k = 1 := by
  have h := Codes.checkLeading_coefficient graphCode left (Codes.assignmentEquiv 6 b) k hc
  simpa only [polynomial_return] using h

theorem leading_left_unique_card (b : Fin (2 ^ 6)) (k : ℕ)
    (hc : Codes.checkLeading graphCode left (Codes.assignmentEquiv 6 b) k = true) :
    (Finset.univ.filter (fun s : CutGraph.Cut originalTerminals (originalRegion b) =>
      exponent originalGraph originalTerminals (originalRegion b) left.get s = k)).card = 1 := by
  rw [← coefficient_count]
  exact leading_left_coefficient b k hc

theorem leading_left_minCut (b : Fin (2 ^ 6)) (k : ℕ)
    (hc : Codes.checkLeading graphCode left (Codes.assignmentEquiv 6 b) k = true) :
    CutGraph.minCut originalGraph originalTerminals (originalRegion b)
      (fun a => (capacityLeft a : ℝ)) = (k : ℝ) / denominator := by
  rw [leading_cut_value originalGraph originalTerminals (originalRegion b)
    (fun a => (capacityLeft a : ℝ)) denominator left.get denominator_positive scalingLeft,
    leading_left_degree b k hc]


theorem leading_right_degree (b : Fin (2 ^ 6)) (k : ℕ)
    (hc : Codes.checkLeading graphCode right (Codes.assignmentEquiv 6 b) k = true) :
    (polynomial originalGraph originalTerminals (originalRegion b) right.get).natTrailingDegree = k := by
  have h := Codes.checkLeading_degree graphCode right (Codes.assignmentEquiv 6 b) k hc
  simpa only [polynomial_return] using h

theorem leading_right_coefficient (b : Fin (2 ^ 6)) (k : ℕ)
    (hc : Codes.checkLeading graphCode right (Codes.assignmentEquiv 6 b) k = true) :
    (polynomial originalGraph originalTerminals (originalRegion b) right.get).coeff k = 1 := by
  have h := Codes.checkLeading_coefficient graphCode right (Codes.assignmentEquiv 6 b) k hc
  simpa only [polynomial_return] using h

theorem leading_right_unique_card (b : Fin (2 ^ 6)) (k : ℕ)
    (hc : Codes.checkLeading graphCode right (Codes.assignmentEquiv 6 b) k = true) :
    (Finset.univ.filter (fun s : CutGraph.Cut originalTerminals (originalRegion b) =>
      exponent originalGraph originalTerminals (originalRegion b) right.get s = k)).card = 1 := by
  rw [← coefficient_count]
  exact leading_right_coefficient b k hc

theorem leading_right_minCut (b : Fin (2 ^ 6)) (k : ℕ)
    (hc : Codes.checkLeading graphCode right (Codes.assignmentEquiv 6 b) k = true) :
    CutGraph.minCut originalGraph originalTerminals (originalRegion b)
      (fun a => (capacityRight a : ℝ)) = (k : ℝ) / denominator := by
  rw [leading_cut_value originalGraph originalTerminals (originalRegion b)
    (fun a => (capacityRight a : ℝ)) denominator right.get denominator_positive scalingRight,
    leading_right_degree b k hc]

end SixBirdsQGGR.CutPartition.Exported.Fiber008
