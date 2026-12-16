import CutExportBase

/-! SOURCE ONLY: exact original labels/edges/capacities; explicit vertex relabel. -/
open scoped BigOperators
namespace SixBirdsQGGR.CutPartition.Exported.Fiber009
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def originalLabels : Vector String 9 := #v["<I0+I4>", "<Y:<I0+I4>+I1+I2>", "B0", "B1", "B2", "B3", "B4", "B5", "I1"]
def prefixLabels : Vector String 9 := #v["B0", "B1", "B2", "B3", "B4", "B5", "<I0+I4>", "<Y:<I0+I4>+I1+I2>", "I1"]
def terminalLabels : Vector String 6 := #v["B0", "B1", "B2", "B3", "B4", "B5"]
def edgeLabels : Vector (String × String) 9 := #v[("<I0+I4>", "<Y:<I0+I4>+I1+I2>"), ("<I0+I4>", "B2"), ("<I0+I4>", "B3"), ("<I0+I4>", "B4"), ("<Y:<I0+I4>+I1+I2>", "B1"), ("<Y:<I0+I4>+I1+I2>", "I1"), ("B0", "I1"), ("B2", "I1"), ("B5", "I1")]
def originalSources : Vector (Fin 9) 9 := #v[0, 0, 0, 0, 1, 1, 2, 4, 7]
def originalTargets : Vector (Fin 9) 9 := #v[1, 4, 5, 6, 3, 8, 8, 8, 8]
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
  sources := #v[6, 6, 6, 6, 7, 7, 0, 2, 5]
  targets := #v[7, 2, 3, 4, 1, 8, 8, 8, 8]

def capacityLeft : Fin 9 → ℚ := ![((2074469237543 : ℚ) / 858993459200), ((390842018361 : ℚ) / 858993459200), ((234075717657 : ℚ) / 214748364800), ((117037858841 : ℚ) / 107374182400), ((807453851673 : ℚ) / 858993459200), ((90194314783 : ℚ) / 34359738368), ((1924145348633 : ℚ) / 1717986918400), ((356482291193 : ℚ) / 858993459200), ((59592671257 : ℚ) / 53687091200)]
def capacityRight : Fin 9 → ℚ := ![((17987323393023 : ℚ) / 6871947673600), ((4518305639567 : ℚ) / 6871947673600), ((234075717657 : ℚ) / 214748364800), ((117037858841 : ℚ) / 107374182400), ((807453851673 : ℚ) / 858993459200), ((16647293463921 : ℚ) / 6871947673600), ((1924145348633 : ℚ) / 1717986918400), ((292057767373 : ℚ) / 1374389534720), ((59592671257 : ℚ) / 53687091200)]
def direction : Vector ℤ 9 := #v[1, 1, 0, 0, 0, -1, 0, -1, 0]
def step : ℚ := ((1391569492679 : ℚ) / 6871947673600)
def denominator : ℕ := 6871947673600
def left : Vector ℕ 9 := #v[16595753900344, 3126736146888, 7490422965024, 7490422965824, 6459630813384, 18038862956600, 7696581394532, 2851858329544, 7627861920896]
def right : Vector ℕ 9 := #v[17987323393023, 4518305639567, 7490422965024, 7490422965824, 6459630813384, 16647293463921, 7696581394532, 1460288836865, 7627861920896]
def maskBits (b : Fin (2 ^ 6)) (j : Fin 6) : Bool :=
  decide (b.val / 2 ^ j.val % 2 = 1)
def originalRegion (b : Fin (2 ^ 6)) : Finset (Fin 9) :=
  originalTerminals.filter (fun v => ∃ j : Fin 6, terminalVertices.get j = v ∧ maskBits b j = true)
def allMasks : Vector (Fin (2 ^ 6)) 64 := #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]
def properMasks : Vector (Fin (2 ^ 6)) 62 := #v[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62]
def rawCertificates : Vector Codes.CoefficientCertificate 62 := #v[⟨25735444221682, 0, 1⟩, ⟨39891656429598, 0, 1⟩, ⟨32195075035066, 0, 1⟩, ⟨39548059045018, 0, 1⟩, ⟨33809982781512, 1, 0⟩, ⟨33088428231634, 0, 1⟩, ⟨27350351968128, 1, 0⟩, ⟨27212913013056, 1, 0⟩, ⟨33225867186706, 0, 1⟩, ⟨33672543826440, 1, 0⟩, ⟨39685498000090, 0, 1⟩, ⟨32057636079994, 0, 1⟩, ⟨39754217474526, 0, 1⟩, ⟨25598005266610, 0, 1⟩, ⟨33294586661142, 0, 1⟩, ⟨27212913012256, 1, 0⟩, ⟨33225867187506, 0, 1⟩, ⟨33672543825640, 1, 0⟩, ⟨39685498000890, 0, 1⟩, ⟨32057636079194, 0, 1⟩, ⟨39754217473726, 0, 1⟩, ⟨25598005265810, 0, 1⟩, ⟨33294586660342, 0, 1⟩, ⟨19722490047232, 1, 0⟩, ⟨27419071441764, 1, 0⟩, ⟨26182120860616, 1, 0⟩, ⟨33878702255148, 1, 0⟩, ⟨24567213114170, 0, 1⟩, ⟨32263794508702, 0, 1⟩, ⟨18107582300786, 0, 1⟩, ⟨25804163695318, 0, 1⟩, ⟨25804163695318, 0, 1⟩, ⟨18107582300786, 0, 1⟩, ⟨32263794508702, 0, 1⟩, ⟨24567213114170, 0, 1⟩, ⟨33878702255148, 1, 0⟩, ⟨26182120860616, 1, 0⟩, ⟨27419071441764, 1, 0⟩, ⟨19722490047232, 1, 0⟩, ⟨33294586660342, 0, 1⟩, ⟨25598005265810, 0, 1⟩, ⟨39754217473726, 0, 1⟩, ⟨32057636079194, 0, 1⟩, ⟨39685498000890, 0, 1⟩, ⟨33672543825640, 1, 0⟩, ⟨33225867187506, 0, 1⟩, ⟨27212913012256, 1, 0⟩, ⟨33294586661142, 0, 1⟩, ⟨25598005266610, 0, 1⟩, ⟨39754217474526, 0, 1⟩, ⟨32057636079994, 0, 1⟩, ⟨39685498000090, 0, 1⟩, ⟨33672543826440, 1, 0⟩, ⟨33225867186706, 0, 1⟩, ⟨27212913013056, 1, 0⟩, ⟨27350351968128, 1, 0⟩, ⟨33088428231634, 0, 1⟩, ⟨33809982781512, 1, 0⟩, ⟨39548059045018, 0, 1⟩, ⟨32195075035066, 0, 1⟩, ⟨39891656429598, 0, 1⟩, ⟨25735444221682, 0, 1⟩]
def normalizedCertificates : Vector Codes.CoefficientCertificate 62 := #v[⟨25735444221682, 0, 1⟩, ⟨68066642473158, 1, 0⟩, ⟨32195075035066, 0, 1⟩, ⟨39410620092646, 1, 0⟩, ⟨33809982781512, 1, 0⟩, ⟨33088428231634, 0, 1⟩, ⟨27350351968128, 1, 0⟩, ⟨27212913013056, 1, 0⟩, ⟨33225867186706, 0, 1⟩, ⟨33672543826440, 1, 0⟩, ⟨39685498000090, 0, 1⟩, ⟨32057636079994, 0, 1⟩, ⟨39754217474526, 0, 1⟩, ⟨25598005266610, 0, 1⟩, ⟨33294586661142, 0, 1⟩, ⟨27212913012256, 1, 0⟩, ⟨33225867187506, 0, 1⟩, ⟨33672543825640, 1, 0⟩, ⟨39685498000890, 0, 1⟩, ⟨32057636079194, 0, 1⟩, ⟨39754217473726, 0, 1⟩, ⟨25598005265810, 0, 1⟩, ⟨33294586660342, 0, 1⟩, ⟨19722490047232, 1, 0⟩, ⟨27419071441764, 1, 0⟩, ⟨26182120860616, 1, 0⟩, ⟨33878702255148, 1, 0⟩, ⟨24567213114170, 0, 1⟩, ⟨32263794508702, 0, 1⟩, ⟨18107582300786, 0, 1⟩, ⟨25804163695318, 0, 1⟩, ⟨25804163695318, 0, 1⟩, ⟨18107582300786, 0, 1⟩, ⟨32263794508702, 0, 1⟩, ⟨24567213114170, 0, 1⟩, ⟨33878702255148, 1, 0⟩, ⟨26182120860616, 1, 0⟩, ⟨27419071441764, 1, 0⟩, ⟨19722490047232, 1, 0⟩, ⟨33294586660342, 0, 1⟩, ⟨25598005265810, 0, 1⟩, ⟨39754217473726, 0, 1⟩, ⟨32057636079194, 0, 1⟩, ⟨39685498000890, 0, 1⟩, ⟨33672543825640, 1, 0⟩, ⟨33225867187506, 0, 1⟩, ⟨27212913012256, 1, 0⟩, ⟨33294586661142, 0, 1⟩, ⟨25598005266610, 0, 1⟩, ⟨39754217474526, 0, 1⟩, ⟨32057636079994, 0, 1⟩, ⟨39685498000090, 0, 1⟩, ⟨33672543826440, 1, 0⟩, ⟨33225867186706, 0, 1⟩, ⟨27212913013056, 1, 0⟩, ⟨27350351968128, 1, 0⟩, ⟨33088428231634, 0, 1⟩, ⟨33809982781512, 1, 0⟩, ⟨39410620092646, 1, 0⟩, ⟨32195075035066, 0, 1⟩, ⟨68066642473158, 1, 0⟩, ⟨25735444221682, 0, 1⟩]
def leadingRecords : Vector LeadingRecord 64 := #v[⟨0, 1, 1⟩, ⟨7696581394532, 1, 1⟩, ⟨6459630813384, 1, 1⟩, ⟨14156212207916, 1, 1⟩, ⟨5978594476432, 1, 1⟩, ⟨13675175870964, 1, 1⟩, ⟨12438225289816, 1, 1⟩, ⟨20134806684348, 1, 1⟩, ⟨7490422965024, 1, 1⟩, ⟨15187004359556, 1, 1⟩, ⟨13950053778408, 1, 1⟩, ⟨21096879363152, 1, 1⟩, ⟨13469017441456, 1, 1⟩, ⟨21165598835988, 1, 1⟩, ⟨19928648254840, 1, 1⟩, ⟨15118284886720, 1, 1⟩, ⟨7490422965824, 1, 1⟩, ⟨15187004360356, 1, 1⟩, ⟨13950053779208, 1, 1⟩, ⟨21096879362352, 1, 1⟩, ⟨13469017442256, 1, 1⟩, ⟨21165598836788, 1, 1⟩, ⟨19928648255640, 1, 1⟩, ⟨15118284885920, 1, 1⟩, ⟨14980845930848, 1, 1⟩, ⟨20066087210712, 1, 1⟩, ⟨21165599103488, 1, 1⟩, ⟨13606456397328, 1, 1⟩, ⟨19447612229888, 1, 1⟩, ⟨14087492734280, 1, 1⟩, ⟨15324443315428, 1, 1⟩, ⟨7627861920896, 1, 1⟩, ⟨7627861920896, 1, 1⟩, ⟨15324443315428, 1, 1⟩, ⟨14087492734280, 1, 1⟩, ⟨19447612229888, 1, 1⟩, ⟨13606456397328, 1, 1⟩, ⟨21165599103488, 1, 1⟩, ⟨20066087210712, 1, 1⟩, ⟨14980845930848, 1, 1⟩, ⟨15118284885920, 1, 1⟩, ⟨19928648255640, 1, 1⟩, ⟨21165598836788, 1, 1⟩, ⟨13469017442256, 1, 1⟩, ⟨21096879362352, 1, 1⟩, ⟨13950053779208, 1, 1⟩, ⟨15187004360356, 1, 1⟩, ⟨7490422965824, 1, 1⟩, ⟨15118284886720, 1, 1⟩, ⟨19928648254840, 1, 1⟩, ⟨21165598835988, 1, 1⟩, ⟨13469017441456, 1, 1⟩, ⟨21096879363152, 1, 1⟩, ⟨13950053778408, 1, 1⟩, ⟨15187004359556, 1, 1⟩, ⟨7490422965024, 1, 1⟩, ⟨20134806684348, 1, 1⟩, ⟨12438225289816, 1, 1⟩, ⟨13675175870964, 1, 1⟩, ⟨5978594476432, 1, 1⟩, ⟨14156212207916, 1, 1⟩, ⟨6459630813384, 1, 1⟩, ⟨7696581394532, 1, 1⟩, ⟨0, 1, 1⟩]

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

end SixBirdsQGGR.CutPartition.Exported.Fiber009
