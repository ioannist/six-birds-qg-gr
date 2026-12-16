import SixBirdsQGGR.Moves.NormalizedReweightTransport
import SixBirdsQGGR.Moves.SourceSignatureCells

/-!
P4370 SOURCE ONLY. Original T7.COVERAGE: complete native/full-cut transport
under capacity reweighting of the SAME ordered String topology.

The original source support/node/vertex carriers, every full Bool assignment,
every actual source region query and every edge occurrence are retained by
earned equivalences. All cost identities quantify an arbitrary REAL vector
INDEPENDENTLY of the nominal rational reweighting w. Minimum/strictness/chamber
returns concern that corresponding vector, never two changed nominal points.

There is no assumed cost, graph-isomorphism or minimum-law field. No selector,
admission, nominal positivity/unique-minimum invariance, arbitrary renaming,
whole-word coverage or normalizer-runtime claim is made. No Lean/lake/object,
declaration audit, review, delegation or canonical/sibling/frozen edit was performed.
-/
noncomputable section
open scoped BigOperators Classical
namespace SixBirdsQGGR.Moves.NativeReweightTransport
open SixBirdsQGGR
open SourceGraphDecoding FixedInverseTemplates SchemaReweightTransport
open SourceSignatureCells SourceFingerprintCells RealSignatureCells AffineWordCells

theorem endpoint_list_reweight (g : Data) (w : Occurrence g → ℚ) :
    (reweight g w).weighted_edges.flatMap (fun r => [r.left, r.right]) =
      g.weighted_edges.flatMap (fun r => [r.left, r.right]) := by
  have h := congrArg (fun s : Shape => s.edges.flatMap (fun p => [p.1, p.2]))
    (erase_reweight g w)
  simpa only [erase, List.flatMap_map, Function.comp_def] using h

theorem nodes_reweight (g : Data) (w : Occurrence g → ℚ) :
    GraphAcceptance.nodes (reweight g w) = GraphAcceptance.nodes g := by
  simp only [GraphAcceptance.nodes, GraphAcceptance.terminalNodes, endpoint_list_reweight]
  rfl

theorem support_reweight (g : Data) (w : Occurrence g → ℚ) :
    support (reweight g w) = support g := by
  ext x
  rw [← GraphAcceptance.mem_nodes (reweight g w) x,
    ← GraphAcceptance.mem_nodes g x, nodes_reweight]

/-- Literal String value is preserved; only the support-membership proof changes. -/
def vertexEquiv (g : Data) (w : Occurrence g → ℚ) : Vertex g ≃ Vertex (reweight g w) where
  toFun v := ⟨v.val, by rw [support_reweight]; exact v.property⟩
  invFun v := ⟨v.val, by rw [← support_reweight g w]; exact v.property⟩
  left_inv v := Subtype.ext rfl
  right_inv v := Subtype.ext rfl

theorem vertexEquiv_val (g : Data) (w : Occurrence g → ℚ) (v : Vertex g) :
    (vertexEquiv g w v).val = v.val := rfl

theorem boundary_transport (g : Data) (w : Occurrence g → ℚ) (v : Vertex g) :
    vertexEquiv g w v ∈ boundary (reweight g w) ↔ v ∈ boundary g := by
  simp only [GraphAcceptance.boundary_mem]
  rfl

theorem boundary_inverse (g : Data) (w : Occurrence g → ℚ) (v : Vertex (reweight g w)) :
    v ∈ boundary (reweight g w) ↔ (vertexEquiv g w).symm v ∈ boundary g := by
  simpa only [Equiv.apply_symm_apply] using boundary_transport g w ((vertexEquiv g w).symm v)

/-- Every label list R is allowed; proper source queries are a retained subfamily. -/
theorem region_transport (g : Data) (w : Occurrence g → ℚ) (R : List String) (v : Vertex g) :
    vertexEquiv g w v ∈ GraphAcceptance.region (reweight g w) R ↔
      v ∈ GraphAcceptance.region g R := by
  simp only [GraphAcceptance.region_mem, boundary_transport]
  rfl

theorem region_inverse (g : Data) (w : Occurrence g → ℚ) (R : List String)
    (v : Vertex (reweight g w)) :
    v ∈ GraphAcceptance.region (reweight g w) R ↔
      (vertexEquiv g w).symm v ∈ GraphAcceptance.region g R := by
  simpa only [Equiv.apply_symm_apply] using region_transport g w R ((vertexEquiv g w).symm v)

/-- The exact proper-label query LIST is unchanged, including its ordering. -/
theorem regions_reweight (g : Data) (w : Occurrence g → ℚ) :
    GraphAcceptance.regions (reweight g w) = GraphAcceptance.regions g := rfl

/-- ALL vertex Bool assignments, with no quotient by incidence or cut value. -/
def assignmentEquiv (g : Data) (w : Occurrence g → ℚ) :
    (Vertex g → Bool) ≃ (Vertex (reweight g w) → Bool) where
  toFun s := fun v => s ((vertexEquiv g w).symm v)
  invFun t := fun v => t (vertexEquiv g w v)
  left_inv s := funext (fun v => congrArg s ((vertexEquiv g w).symm_apply_apply v))
  right_inv t := funext (fun v => congrArg t ((vertexEquiv g w).apply_symm_apply v))

theorem assignment_at_vertex (g : Data) (w : Occurrence g → ℚ)
    (s : Vertex g → Bool) (v : Vertex g) :
    assignmentEquiv g w s (vertexEquiv g w v) = s v :=
  congrArg s ((vertexEquiv g w).symm_apply_apply v)

/-- Every compatible full assignment in either source snapshot is represented.
The terminal compatibility proof uses the actual boundary/region membership laws. -/
def cutEquiv (g : Data) (w : Occurrence g → ℚ) (R : List String) :
    CutGraph.Cut (boundary g) (GraphAcceptance.region g R) ≃
      CutGraph.Cut (boundary (reweight g w)) (GraphAcceptance.region (reweight g w) R) where
  toFun s := ⟨assignmentEquiv g w s.val, by
    intro v hv
    change s.val ((vertexEquiv g w).symm v) = decide (v ∈ GraphAcceptance.region (reweight g w) R)
    simpa only [region_inverse] using
      s.property ((vertexEquiv g w).symm v) ((boundary_inverse g w v).mp hv)⟩
  invFun t := ⟨(assignmentEquiv g w).symm t.val, by
    intro v hv
    change t.val (vertexEquiv g w v) = decide (v ∈ GraphAcceptance.region g R)
    simpa only [region_transport] using
      t.property (vertexEquiv g w v) ((boundary_transport g w v).mpr hv)⟩
  left_inv s := Subtype.ext ((assignmentEquiv g w).symm_apply_apply s.val)
  right_inv t := Subtype.ext ((assignmentEquiv g w).apply_symm_apply t.val)

theorem cut_at_vertex (g : Data) (w : Occurrence g → ℚ) (R : List String)
    (s : CutGraph.Cut (boundary g) (GraphAcceptance.region g R)) (v : Vertex g) :
    (cutEquiv g w R s).val (vertexEquiv g w v) = s.val v :=
  assignment_at_vertex g w s.val v

theorem graph_source_transport (g : Data) (w : Occurrence g → ℚ) (i : Occurrence g) :
    (graph (reweight g w)).source (occurrenceEquiv g w i) = vertexEquiv g w ((graph g).source i) := by
  apply Subtype.ext
  have h := congrArg Row.left (source_occurrence_return g w i)
  exact h

theorem graph_target_transport (g : Data) (w : Occurrence g → ℚ) (i : Occurrence g) :
    (graph (reweight g w)).target (occurrenceEquiv g w i) = vertexEquiv g w ((graph g).target i) := by
  apply Subtype.ext
  have h := congrArg Row.right (source_occurrence_return g w i)
  exact h

/-- Actual full cost equality for every Bool assignment and independent real x.
The edge equivalence retains every ordered raw occurrence, including parallels. -/
theorem assignment_cost_transport (g : Data) (w : Occurrence g → ℚ)
    (x : Occurrence g → ℝ) (s : Vertex g → Bool) :
    DeltaStar.cost (graph (reweight g w)) (realTransport g w x) (assignmentEquiv g w s) =
      DeltaStar.cost (graph g) x s := by
  unfold DeltaStar.cost
  rw [← (occurrenceEquiv g w).sum_comp (fun j =>
    if assignmentEquiv g w s ((graph (reweight g w)).source j) ≠
        assignmentEquiv g w s ((graph (reweight g w)).target j)
    then realTransport g w x j else 0)]
  apply Finset.sum_congr rfl
  intro i _
  rw [graph_source_transport, graph_target_transport, assignment_at_vertex,
    assignment_at_vertex, realTransport_at_occurrence]

theorem cut_cost_transport (g : Data) (w : Occurrence g → ℚ) (R : List String)
    (x : Occurrence g → ℝ) (s : CutGraph.Cut (boundary g) (GraphAcceptance.region g R)) :
    DeltaStar.cost (graph (reweight g w)) (realTransport g w x) (cutEquiv g w R s).val =
      DeltaStar.cost (graph g) x s.val :=
  assignment_cost_transport g w x s.val

theorem incidenceQ_transport (g : Data) (w : Occurrence g → ℚ) (R : List String)
    (s : CutGraph.Cut (boundary g) (GraphAcceptance.region g R)) (i : Occurrence g) :
    ActiveCutCells.incidenceQ (graph (reweight g w)) (cutEquiv g w R s) (occurrenceEquiv g w i) =
      ActiveCutCells.incidenceQ (graph g) s i := by
  simp only [ActiveCutCells.incidenceQ, graph_source_transport, graph_target_transport, cut_at_vertex]

/-- The existing actual affine cut-cost dictionary, on every complete cut. -/
theorem cutCostMap_evalReal_transport (g : Data) (w : Occurrence g → ℚ) (R : List String)
    (x : Occurrence g → ℝ) (s : CutGraph.Cut (boundary g) (GraphAcceptance.region g R)) :
    (NativeFingerprintCells.cutCostMap (graph (reweight g w)) (cutEquiv g w R s)).evalReal
      (realTransport g w x) 0 = (NativeFingerprintCells.cutCostMap (graph g) s).evalReal x 0 := by
  simp only [NativeFingerprintCells.cutCostMap_eval, NativeFingerprintCells.finiteCost_eq_native_cost]
  exact cut_cost_transport g w R x s

theorem minimum_transport (g : Data) (w : Occurrence g → ℚ) (R : List String)
    (x : Occurrence g → ℝ) (s : CutGraph.Cut (boundary g) (GraphAcceptance.region g R)) :
    DeltaStar.IsMinimum (graph (reweight g w)) (realTransport g w x) (cutEquiv g w R s) ↔
      DeltaStar.IsMinimum (graph g) x s := by
  constructor
  · intro hs t
    simpa only [cut_cost_transport] using hs (cutEquiv g w R t)
  · intro hs t
    obtain ⟨u, rfl⟩ := (cutEquiv g w R).surjective t
    simpa only [cut_cost_transport] using hs u

theorem strictMinimum_transport (g : Data) (w : Occurrence g → ℚ) (R : List String)
    (x : Occurrence g → ℝ) (s : CutGraph.Cut (boundary g) (GraphAcceptance.region g R)) :
    DeltaStar.IsStrictMinimum (graph (reweight g w)) (realTransport g w x) (cutEquiv g w R s) ↔
      DeltaStar.IsStrictMinimum (graph g) x s := by
  constructor
  · intro hs t hne
    have hne' : cutEquiv g w R t ≠ cutEquiv g w R s :=
      fun he => hne ((cutEquiv g w R).injective he)
    simpa only [cut_cost_transport] using hs (cutEquiv g w R t) hne'
  · intro hs t hne
    obtain ⟨u, rfl⟩ := (cutEquiv g w R).surjective t
    have hne' : u ≠ s := fun he => hne (congrArg (cutEquiv g w R) he)
    simpa only [cut_cost_transport] using hs u hne'

/-- Uniqueness among FULL assignments is compared at corresponding REAL vectors,
not asserted for changed nominal capacities. All ties are preserved. -/
theorem uniqueMinimum_transport (g : Data) (w : Occurrence g → ℚ) (R : List String)
    (x : Occurrence g → ℝ) :
    (∃! t : CutGraph.Cut (boundary (reweight g w)) (GraphAcceptance.region (reweight g w) R),
      DeltaStar.IsMinimum (graph (reweight g w)) (realTransport g w x) t) ↔
    ∃! s : CutGraph.Cut (boundary g) (GraphAcceptance.region g R), DeltaStar.IsMinimum (graph g) x s := by
  rw [DeltaStar.exists_unique_minimum_iff_exists_strict, DeltaStar.exists_unique_minimum_iff_exists_strict]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨s, rfl⟩ := (cutEquiv g w R).surjective t
    exact ⟨s, (strictMinimum_transport g w R x s).mp ht⟩
  · rintro ⟨s, hs⟩
    exact ⟨cutEquiv g w R s, (strictMinimum_transport g w R x s).mpr hs⟩

/-- Actual native minCut, for every query, without positivity or uniqueness. -/
theorem native_minCut_transport (g : Data) (w : Occurrence g → ℚ) (R : List String)
    (x : Occurrence g → ℝ) :
    CutGraph.minCut (graph (reweight g w)) (boundary (reweight g w))
      (GraphAcceptance.region (reweight g w) R) (realTransport g w x) =
    CutGraph.minCut (graph g) (boundary g) (GraphAcceptance.region g R) x := by
  apply le_antisymm
  · apply (CutGraph.le_minCut_iff (graph g) (boundary g) (GraphAcceptance.region g R) x _).mpr
    intro s
    change _ ≤ DeltaStar.cost (graph g) x s.val
    rw [← cut_cost_transport g w R x s]
    exact CutGraph.minCut_le _ _ _ _ (cutEquiv g w R s)
  · apply (CutGraph.le_minCut_iff (graph (reweight g w)) (boundary (reweight g w))
      (GraphAcceptance.region (reweight g w) R) (realTransport g w x) _).mpr
    intro t
    obtain ⟨s, rfl⟩ := (cutEquiv g w R).surjective t
    change _ ≤ DeltaStar.cost (graph (reweight g w)) (realTransport g w x) (cutEquiv g w R s).val
    rw [cut_cost_transport]
    exact CutGraph.minCut_le _ _ _ _ s

theorem positive_transport (g : Data) (w : Occurrence g → ℚ) (x : Occurrence g → ℝ) :
    (∀ j, 0 < realTransport g w x j) ↔ ∀ i, 0 < x i := by
  constructor
  · intro h i
    simpa only [realTransport_at_occurrence] using h (occurrenceEquiv g w i)
  · intro h j
    obtain ⟨i, rfl⟩ := (occurrenceEquiv g w).surjective j
    simpa only [realTransport_at_occurrence] using h i

/-- All full cuts at every original proper-label index are transported. -/
def patternEquiv (g : Data) (w : Occurrence g → ℚ) (labels : List String) :
    SourcePattern g labels ≃ SourcePattern (reweight g w) labels where
  toFun p := fun i => cutEquiv g w ((properLabels labels).get i) (p i)
  invFun p := fun i => (cutEquiv g w ((properLabels labels).get i)).symm (p i)
  left_inv p := funext (fun i => (cutEquiv g w ((properLabels labels).get i)).symm_apply_apply (p i))
  right_inv p := funext (fun i => (cutEquiv g w ((properLabels labels).get i)).apply_symm_apply (p i))

theorem patternAgree_transport (g : Data) (w : Occurrence g → ℚ) (labels : List String)
    (p : SourcePattern g labels) (u v : Vertex g) :
    PatternAgree (patternEquiv g w labels p) (vertexEquiv g w u) (vertexEquiv g w v) ↔
      PatternAgree p u v := by
  change (∀ i, (cutEquiv g w ((properLabels labels).get i) (p i)).val (vertexEquiv g w u) =
    (cutEquiv g w ((properLabels labels).get i) (p i)).val (vertexEquiv g w v)) ↔ _
  simp only [cut_at_vertex]
  rfl

theorem chamber_transport (g : Data) (w : Occurrence g → ℚ) (labels : List String)
    (p : SourcePattern g labels) (x : Occurrence g → ℝ) :
    Motzkin.RealSolution (ActiveCutCells.cell (graph (reweight g w)) (boundary (reweight g w))
      (query (reweight g w) labels) (patternEquiv g w labels p)) (realTransport g w x) ↔
    Motzkin.RealSolution (ActiveCutCells.cell (graph g) (boundary g) (query g labels) p) x := by
  rw [NativeFingerprintCells.chamber_iff_positive_strict_native,
    NativeFingerprintCells.chamber_iff_positive_strict_native]
  constructor
  · rintro ⟨hp, hs⟩
    exact ⟨(positive_transport g w x).mp hp,
      fun i => (strictMinimum_transport g w ((properLabels labels).get i) x (p i)).mp (hs i)⟩
  · rintro ⟨hp, hs⟩
    exact ⟨(positive_transport g w x).mpr hp,
      fun i => (strictMinimum_transport g w ((properLabels labels).get i) x (p i)).mpr (hs i)⟩

/-- The actual full-minimizer side dictionary at ALL proper source label queries,
without a unique-minimum or chamber hypothesis. -/
theorem sourceNativeAgree_transport (g : Data) (w : Occurrence g → ℚ)
    (x : Occurrence g → ℝ) (u v : Vertex g) :
    SourceNativeAgree (reweight g w) (realTransport g w x) (vertexEquiv g w u) (vertexEquiv g w v) ↔
      SourceNativeAgree g x u v := by
  constructor
  · intro h R hR s hs
    have ht := h R (by simpa only [regions_reweight] using hR) (cutEquiv g w R s)
      ((minimum_transport g w R x s).mpr hs)
    simpa only [cut_at_vertex] using ht
  · intro h R hR t ht
    obtain ⟨s, rfl⟩ := (cutEquiv g w R).surjective t
    have hs := h R (by simpa only [regions_reweight] using hR) s
      ((minimum_transport g w R x s).mp ht)
    simpa only [cut_at_vertex] using hs

/-- Reuse P4363's explicit codomain cast; the global Fin N coordinates stay fixed. -/
theorem global_cutCostMap_evalReal_transport {N : ℕ} (g : Data) (w : Occurrence g → ℚ)
    (R : List String) (s : CutGraph.Cut (boundary g) (GraphAcceptance.region g R))
    (A : Affine N g.weighted_edges.length) (x : Fin N → ℝ) :
    ((NativeFingerprintCells.cutCostMap (graph (reweight g w)) (cutEquiv g w R s)).comp
      (NormalizedReweightTransport.codomainCast (edgeCount_eq g w) A)).evalReal x 0 =
    ((NativeFingerprintCells.cutCostMap (graph g) s).comp A).evalReal x 0 := by
  rw [Affine.evalReal_comp, Affine.evalReal_comp, NormalizedReweightTransport.codomainCast_eval]
  exact cutCostMap_evalReal_transport g w R (A.evalReal x) s

theorem global_native_minCut_transport {N : ℕ} (g : Data) (w : Occurrence g → ℚ)
    (R : List String) (A : Affine N g.weighted_edges.length) (x : Fin N → ℝ) :
    CutGraph.minCut (graph (reweight g w)) (boundary (reweight g w))
      (GraphAcceptance.region (reweight g w) R)
        ((NormalizedReweightTransport.codomainCast (edgeCount_eq g w) A).evalReal x) =
    CutGraph.minCut (graph g) (boundary g) (GraphAcceptance.region g R) (A.evalReal x) := by
  rw [NormalizedReweightTransport.codomainCast_eval]
  exact native_minCut_transport g w R (A.evalReal x)

theorem global_chamber_transport {N : ℕ} (g : Data) (w : Occurrence g → ℚ)
    (labels : List String) (p : SourcePattern g labels)
    (A : Affine N g.weighted_edges.length) (x : Fin N → ℝ) :
    Motzkin.RealSolution (pullback (NormalizedReweightTransport.codomainCast (edgeCount_eq g w) A)
      (ActiveCutCells.cell (graph (reweight g w)) (boundary (reweight g w))
        (query (reweight g w) labels) (patternEquiv g w labels p))) x ↔
    Motzkin.RealSolution (pullback A
      (ActiveCutCells.cell (graph g) (boundary g) (query g labels) p)) x := by
  rw [pullback_realSolution_iff, pullback_realSolution_iff, NormalizedReweightTransport.codomainCast_eval]
  exact chamber_transport g w labels p (A.evalReal x)

end SixBirdsQGGR.Moves.NativeReweightTransport
