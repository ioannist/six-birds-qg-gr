import SixBirdsQGGR.Moves.FiniteTopologyKey
import SixBirdsQGGR.Moves.NativeReweightTransport

/-!
P4382 SOURCE ONLY. Original T7.COVERAGE: arbitrary-real FULL-CUT/NATIVE
transport across actual canonical String-name changes and occurrence permutations.

An actual WeightedIso between the zero snapshots supplies structural data.
Its full edge permutation and normalized UNORDERED endpoint return earn an
ordered-or-swapped endpoint alternative and a symmetric Bool crossing law.
The real cost proof uses that earned law, NOT the zero snapshots' weighted-cost
theorem. Every independent real vector and every complete compatible Bool cut
at every label query is retained. The global affine stage uses the FULL
occurrence equivalence, not a length cast.

No desired cost/native/completeness law is a record field. No original nominal
capacity/selector/admission invariant, six-family raw-schema name transport,
normalizer name transport, word enumeration or full coverage is claimed.
No Lean/lake/object/audit/review/sub-agent/canonical/sibling/frozen edit occurred.
-/
noncomputable section
open scoped BigOperators Classical
namespace SixBirdsQGGR.Moves.CanonicalTopologyTransport
open SixBirdsQGGR
open SourceGraphDecoding TerminalFixedWeightedKey FiniteTopologyKey
open SourceSignatureCells SourceFingerprintCells RealSignatureCells AffineWordCells
variable {g h : Data}

/-- Source -> zero source -> actual zero isomorphism -> inverse zero target. -/
def vertexEquiv (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) : Vertex g ≃ Vertex h :=
  (NativeReweightTransport.vertexEquiv g (fun _ => 0)).trans
    (i.vertex.trans (NativeReweightTransport.vertexEquiv h (fun _ => 0)).symm)

theorem vertexEquiv_val (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (v : Vertex g) :
    (vertexEquiv i v).val = i.map v.val := rfl

theorem ordered_labels (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) :
    g.boundaries = h.boundaries := i.ordered_labels

theorem terminal_tuple_perm (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) :
    (mapTerminals g i.map).Perm h.boundary_nodes := i.terminal_rows

theorem regions_eq (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) :
    GraphAcceptance.regions g = GraphAcceptance.regions h := i.regions_eq

theorem mem_image_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (A : Finset α) (v : α) : e v ∈ A.image e ↔ v ∈ A := by
  constructor
  · intro hv
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hv
    exact e.injective he ▸ hu
  · intro hv
    exact Finset.mem_image.mpr ⟨v, hv, rfl⟩

theorem boundary_transport (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (v : Vertex g) :
    vertexEquiv i v ∈ boundary h ↔ v ∈ boundary g := by
  let z := NativeReweightTransport.vertexEquiv g (fun _ => 0) v
  have hi : i.vertex z ∈ boundary (zeroSnapshot h) ↔ z ∈ boundary (zeroSnapshot g) := by
    rw [← i.boundary_image]
    exact mem_image_equiv i.vertex _ z
  exact (NativeReweightTransport.boundary_inverse h (fun _ => 0) (i.vertex z)).symm.trans
    (hi.trans (NativeReweightTransport.boundary_transport g (fun _ => 0) v))

theorem boundary_inverse (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (v : Vertex h) :
    v ∈ boundary h ↔ (vertexEquiv i).symm v ∈ boundary g := by
  simpa only [Equiv.apply_symm_apply] using boundary_transport i ((vertexEquiv i).symm v)

theorem region_transport (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (R : List String) (v : Vertex g) :
    vertexEquiv i v ∈ GraphAcceptance.region h R ↔ v ∈ GraphAcceptance.region g R := by
  let z := NativeReweightTransport.vertexEquiv g (fun _ => 0) v
  have hi : i.vertex z ∈ GraphAcceptance.region (zeroSnapshot h) R ↔
      z ∈ GraphAcceptance.region (zeroSnapshot g) R := by
    rw [← i.region_image R]
    exact mem_image_equiv i.vertex _ z
  exact (NativeReweightTransport.region_inverse h (fun _ => 0) R (i.vertex z)).symm.trans
    (hi.trans (NativeReweightTransport.region_transport g (fun _ => 0) R v))

theorem region_inverse (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (R : List String) (v : Vertex h) :
    v ∈ GraphAcceptance.region h R ↔ (vertexEquiv i).symm v ∈ GraphAcceptance.region g R := by
  simpa only [Equiv.apply_symm_apply] using region_transport i R ((vertexEquiv i).symm v)

def regionEquiv (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (R : List String) :
    (GraphAcceptance.region g R) ≃ (GraphAcceptance.region h R) where
  toFun v := ⟨vertexEquiv i v.val, (region_transport i R v.val).mpr v.property⟩
  invFun v := ⟨(vertexEquiv i).symm v.val, (region_inverse i R v.val).mp v.property⟩
  left_inv v := Subtype.ext ((vertexEquiv i).symm_apply_apply v.val)
  right_inv v := Subtype.ext ((vertexEquiv i).apply_symm_apply v.val)

def assignmentEquiv (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) :
    (Vertex g → Bool) ≃ (Vertex h → Bool) where
  toFun s := fun v => s ((vertexEquiv i).symm v)
  invFun t := fun v => t (vertexEquiv i v)
  left_inv s := funext (fun v => congrArg s ((vertexEquiv i).symm_apply_apply v))
  right_inv t := funext (fun v => congrArg t ((vertexEquiv i).apply_symm_apply v))

theorem assignment_at_vertex (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (s : Vertex g → Bool) (v : Vertex g) : assignmentEquiv i s (vertexEquiv i v) = s v :=
  congrArg s ((vertexEquiv i).symm_apply_apply v)

/-- Actual complete Cut carriers for EVERY label-list query. -/
def cutEquiv (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (R : List String) :
    CutGraph.Cut (boundary g) (GraphAcceptance.region g R) ≃
      CutGraph.Cut (boundary h) (GraphAcceptance.region h R) where
  toFun s := ⟨assignmentEquiv i s.val, by
    intro v hv
    change s.val ((vertexEquiv i).symm v) = decide (v ∈ GraphAcceptance.region h R)
    simpa only [region_inverse i R v] using
      s.property ((vertexEquiv i).symm v) ((boundary_inverse i v).mp hv)⟩
  invFun t := ⟨(assignmentEquiv i).symm t.val, by
    intro v hv
    change t.val (vertexEquiv i v) = decide (v ∈ GraphAcceptance.region g R)
    simpa only [region_transport i R v] using
      t.property (vertexEquiv i v) ((boundary_transport i v).mpr hv)⟩
  left_inv s := Subtype.ext ((assignmentEquiv i).symm_apply_apply s.val)
  right_inv t := Subtype.ext ((assignmentEquiv i).apply_symm_apply t.val)

theorem cut_at_vertex (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (R : List String)
    (s : CutGraph.Cut (boundary g) (GraphAcceptance.region g R)) (v : Vertex g) :
    (cutEquiv i R s).val (vertexEquiv i v) = s.val v := assignment_at_vertex i s.val v

/-- Equality of unordered normalized endpoints permits either raw orientation.
No monotonicity of the actual String name map is required. -/
theorem minmax_eq_or_swap (a b c d : String)
    (he : (min a b, max a b) = (min c d, max c d)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases le_total a b with hab | hba
  · rcases le_total c d with hcd | hdc
    · left
      simpa only [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd,
        Prod.mk.injEq] using he
    · right
      simpa only [min_eq_left hab, max_eq_right hab, min_eq_right hdc, max_eq_left hdc,
        Prod.mk.injEq] using he
  · rcases le_total c d with hcd | hdc
    · have hp : b = c ∧ a = d := by
        simpa only [min_eq_right hba, max_eq_left hba, min_eq_left hcd, max_eq_right hcd,
          Prod.mk.injEq] using he
      exact Or.inr ⟨hp.2, hp.1⟩
    · have hp : b = d ∧ a = c := by
        simpa only [min_eq_right hba, max_eq_left hba, min_eq_right hdc, max_eq_left hdc,
          Prod.mk.injEq] using he
      exact Or.inl ⟨hp.2, hp.1⟩

theorem graph_endpoints_or_swap (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (j : Occurrence g) :
    ((graph h).source (topologyOccurrences i j) = vertexEquiv i ((graph g).source j) ∧
     (graph h).target (topologyOccurrences i j) = vertexEquiv i ((graph g).target j)) ∨
    ((graph h).source (topologyOccurrences i j) = vertexEquiv i ((graph g).target j) ∧
     (graph h).target (topologyOccurrences i j) = vertexEquiv i ((graph g).source j)) := by
  rcases minmax_eq_or_swap _ _ _ _ (topologyOccurrence_endpoints i j) with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact Or.inl ⟨Subtype.ext hl, Subtype.ext hr⟩
  · exact Or.inr ⟨Subtype.ext hl, Subtype.ext hr⟩

/-- Symmetric crossing is the needed orientation-independent return. -/
theorem crossing_transport (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (s : Vertex g → Bool) (j : Occurrence g) :
    (assignmentEquiv i s ((graph h).source (topologyOccurrences i j)) ≠
      assignmentEquiv i s ((graph h).target (topologyOccurrences i j))) ↔
    s ((graph g).source j) ≠ s ((graph g).target j) := by
  rcases graph_endpoints_or_swap i j with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [hl, hr, assignment_at_vertex, assignment_at_vertex]
  · rw [hl, hr, assignment_at_vertex, assignment_at_vertex]
    exact ne_comm

/-- FULL occurrence permutation on independent real coordinates; not Fin.cast. -/
def capacityEquiv (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) :
    (Occurrence g → ℝ) ≃ (Occurrence h → ℝ) where
  toFun x := fun k => x ((topologyOccurrences i).symm k)
  invFun y := fun j => y (topologyOccurrences i j)
  left_inv x := funext (fun j => congrArg x ((topologyOccurrences i).symm_apply_apply j))
  right_inv y := funext (fun k => congrArg y ((topologyOccurrences i).apply_symm_apply k))

theorem capacity_at_occurrence (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (x : Occurrence g → ℝ) (j : Occurrence g) :
    capacityEquiv i x (topologyOccurrences i j) = x j :=
  congrArg x ((topologyOccurrences i).symm_apply_apply j)

/-- Every full Bool assignment and arbitrary real vector, independently of both
Data snapshots' nominal weights. The zero-weight cost theorem is not used. -/
theorem assignment_cost_transport (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (x : Occurrence g → ℝ) (s : Vertex g → Bool) :
    DeltaStar.cost (graph h) (capacityEquiv i x) (assignmentEquiv i s) = DeltaStar.cost (graph g) x s := by
  unfold DeltaStar.cost
  rw [← (topologyOccurrences i).sum_comp (fun k =>
    if assignmentEquiv i s ((graph h).source k) ≠ assignmentEquiv i s ((graph h).target k)
    then capacityEquiv i x k else 0)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [crossing_transport, capacity_at_occurrence]

theorem cut_cost_transport (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (R : List String)
    (x : Occurrence g → ℝ) (s : CutGraph.Cut (boundary g) (GraphAcceptance.region g R)) :
    DeltaStar.cost (graph h) (capacityEquiv i x) (cutEquiv i R s).val = DeltaStar.cost (graph g) x s.val :=
  assignment_cost_transport i x s.val

theorem incidenceQ_transport (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (R : List String)
    (s : CutGraph.Cut (boundary g) (GraphAcceptance.region g R)) (j : Occurrence g) :
    ActiveCutCells.incidenceQ (graph h) (cutEquiv i R s) (topologyOccurrences i j) =
      ActiveCutCells.incidenceQ (graph g) s j := by
  change (if assignmentEquiv i s.val ((graph h).source (topologyOccurrences i j)) ≠
    assignmentEquiv i s.val ((graph h).target (topologyOccurrences i j)) then 1 else 0) =
    (if s.val ((graph g).source j) ≠ s.val ((graph g).target j) then 1 else 0)
  simp only [crossing_transport]

theorem cutCostMap_evalReal_transport (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (R : List String)
    (x : Occurrence g → ℝ) (s : CutGraph.Cut (boundary g) (GraphAcceptance.region g R)) :
    (NativeFingerprintCells.cutCostMap (graph h) (cutEquiv i R s)).evalReal (capacityEquiv i x) 0 =
      (NativeFingerprintCells.cutCostMap (graph g) s).evalReal x 0 := by
  simp only [NativeFingerprintCells.cutCostMap_eval, NativeFingerprintCells.finiteCost_eq_native_cost]
  exact cut_cost_transport i R x s

theorem minimum_transport (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (R : List String)
    (x : Occurrence g → ℝ) (s : CutGraph.Cut (boundary g) (GraphAcceptance.region g R)) :
    DeltaStar.IsMinimum (graph h) (capacityEquiv i x) (cutEquiv i R s) ↔ DeltaStar.IsMinimum (graph g) x s := by
  constructor
  · intro hs t
    simpa only [cut_cost_transport] using hs (cutEquiv i R t)
  · intro hs t
    obtain ⟨u, rfl⟩ := (cutEquiv i R).surjective t
    simpa only [cut_cost_transport] using hs u

theorem strictMinimum_transport (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (R : List String)
    (x : Occurrence g → ℝ) (s : CutGraph.Cut (boundary g) (GraphAcceptance.region g R)) :
    DeltaStar.IsStrictMinimum (graph h) (capacityEquiv i x) (cutEquiv i R s) ↔
      DeltaStar.IsStrictMinimum (graph g) x s := by
  constructor
  · intro hs t hne
    have hne' : cutEquiv i R t ≠ cutEquiv i R s := fun he => hne ((cutEquiv i R).injective he)
    simpa only [cut_cost_transport] using hs (cutEquiv i R t) hne'
  · intro hs t hne
    obtain ⟨u, rfl⟩ := (cutEquiv i R).surjective t
    have hne' : u ≠ s := fun he => hne (congrArg (cutEquiv i R) he)
    simpa only [cut_cost_transport] using hs u hne'

theorem uniqueMinimum_transport (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (R : List String)
    (x : Occurrence g → ℝ) :
    (∃! t : CutGraph.Cut (boundary h) (GraphAcceptance.region h R),
      DeltaStar.IsMinimum (graph h) (capacityEquiv i x) t) ↔
    ∃! s : CutGraph.Cut (boundary g) (GraphAcceptance.region g R), DeltaStar.IsMinimum (graph g) x s := by
  rw [DeltaStar.exists_unique_minimum_iff_exists_strict, DeltaStar.exists_unique_minimum_iff_exists_strict]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨s, rfl⟩ := (cutEquiv i R).surjective t
    exact ⟨s, (strictMinimum_transport i R x s).mp ht⟩
  · rintro ⟨s, hs⟩
    exact ⟨cutEquiv i R s, (strictMinimum_transport i R x s).mpr hs⟩

theorem native_minCut_transport (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (R : List String)
    (x : Occurrence g → ℝ) :
    CutGraph.minCut (graph h) (boundary h) (GraphAcceptance.region h R) (capacityEquiv i x) =
      CutGraph.minCut (graph g) (boundary g) (GraphAcceptance.region g R) x := by
  apply le_antisymm
  · apply (CutGraph.le_minCut_iff (graph g) (boundary g) (GraphAcceptance.region g R) x _).mpr
    intro s
    change _ ≤ DeltaStar.cost (graph g) x s.val
    rw [← cut_cost_transport i R x s]
    exact CutGraph.minCut_le _ _ _ _ (cutEquiv i R s)
  · apply (CutGraph.le_minCut_iff (graph h) (boundary h) (GraphAcceptance.region h R) (capacityEquiv i x) _).mpr
    intro t
    obtain ⟨s, rfl⟩ := (cutEquiv i R).surjective t
    change _ ≤ DeltaStar.cost (graph h) (capacityEquiv i x) (cutEquiv i R s).val
    rw [cut_cost_transport]
    exact CutGraph.minCut_le _ _ _ _ s

theorem positive_transport (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (x : Occurrence g → ℝ) :
    (∀ k, 0 < capacityEquiv i x k) ↔ ∀ j, 0 < x j := by
  constructor
  · intro hp j
    simpa only [capacity_at_occurrence] using hp (topologyOccurrences i j)
  · intro hp k
    obtain ⟨j, rfl⟩ := (topologyOccurrences i).surjective k
    simpa only [capacity_at_occurrence] using hp j

def patternEquiv (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (labels : List String) :
    SourcePattern g labels ≃ SourcePattern h labels where
  toFun p := fun j => cutEquiv i ((properLabels labels).get j) (p j)
  invFun p := fun j => (cutEquiv i ((properLabels labels).get j)).symm (p j)
  left_inv p := funext (fun j => (cutEquiv i ((properLabels labels).get j)).symm_apply_apply (p j))
  right_inv p := funext (fun j => (cutEquiv i ((properLabels labels).get j)).apply_symm_apply (p j))

theorem patternAgree_transport (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (labels : List String)
    (p : SourcePattern g labels) (u v : Vertex g) :
    PatternAgree (patternEquiv i labels p) (vertexEquiv i u) (vertexEquiv i v) ↔ PatternAgree p u v := by
  change (∀ j, (cutEquiv i ((properLabels labels).get j) (p j)).val (vertexEquiv i u) =
    (cutEquiv i ((properLabels labels).get j) (p j)).val (vertexEquiv i v)) ↔ _
  simp only [cut_at_vertex]
  rfl

theorem chamber_transport (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (labels : List String)
    (p : SourcePattern g labels) (x : Occurrence g → ℝ) :
    Motzkin.RealSolution (ActiveCutCells.cell (graph h) (boundary h) (query h labels)
      (patternEquiv i labels p)) (capacityEquiv i x) ↔
    Motzkin.RealSolution (ActiveCutCells.cell (graph g) (boundary g) (query g labels) p) x := by
  rw [NativeFingerprintCells.chamber_iff_positive_strict_native,
    NativeFingerprintCells.chamber_iff_positive_strict_native]
  constructor
  · rintro ⟨hp, hs⟩
    exact ⟨(positive_transport i x).mp hp,
      fun j => (strictMinimum_transport i ((properLabels labels).get j) x (p j)).mp (hs j)⟩
  · rintro ⟨hp, hs⟩
    exact ⟨(positive_transport i x).mpr hp,
      fun j => (strictMinimum_transport i ((properLabels labels).get j) x (p j)).mpr (hs j)⟩

theorem sourceNativeAgree_transport (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (x : Occurrence g → ℝ) (u v : Vertex g) :
    SourceNativeAgree h (capacityEquiv i x) (vertexEquiv i u) (vertexEquiv i v) ↔ SourceNativeAgree g x u v := by
  constructor
  · intro hn R hR s hs
    have ht := hn R (by simpa only [← regions_eq i] using hR) (cutEquiv i R s)
      ((minimum_transport i R x s).mpr hs)
    simpa only [cut_at_vertex] using ht
  · intro hn R hR t ht
    obtain ⟨s, rfl⟩ := (cutEquiv i R).surjective t
    have hs := hn R (by simpa only [← regions_eq i] using hR) s ((minimum_transport i R x s).mp ht)
    simpa only [cut_at_vertex] using hs

/-- Data-only codomain reindex by the FULL occurrence equivalence. -/
def codomainReindex {N n m : ℕ} (e : Fin n ≃ Fin m) (A : Affine N n) : Affine N m where
  coeff := fun k l => A.coeff (e.symm k) l
  bias := fun k => A.bias (e.symm k)

theorem codomainReindex_eval {N : ℕ} (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (A : Affine N g.weighted_edges.length) (x : Fin N → ℝ) :
    (codomainReindex (topologyOccurrences i) A).evalReal x = capacityEquiv i (A.evalReal x) := rfl

theorem global_cutCostMap_evalReal_transport {N : ℕ} (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (R : List String) (s : CutGraph.Cut (boundary g) (GraphAcceptance.region g R))
    (A : Affine N g.weighted_edges.length) (x : Fin N → ℝ) :
    ((NativeFingerprintCells.cutCostMap (graph h) (cutEquiv i R s)).comp
      (codomainReindex (topologyOccurrences i) A)).evalReal x 0 =
      ((NativeFingerprintCells.cutCostMap (graph g) s).comp A).evalReal x 0 := by
  rw [Affine.evalReal_comp, Affine.evalReal_comp, codomainReindex_eval]
  exact cutCostMap_evalReal_transport i R (A.evalReal x) s

theorem global_native_minCut_transport {N : ℕ} (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (R : List String) (A : Affine N g.weighted_edges.length) (x : Fin N → ℝ) :
    CutGraph.minCut (graph h) (boundary h) (GraphAcceptance.region h R)
      ((codomainReindex (topologyOccurrences i) A).evalReal x) =
    CutGraph.minCut (graph g) (boundary g) (GraphAcceptance.region g R) (A.evalReal x) := by
  rw [codomainReindex_eval]
  exact native_minCut_transport i R (A.evalReal x)

theorem global_chamber_transport {N : ℕ} (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (labels : List String) (p : SourcePattern g labels) (A : Affine N g.weighted_edges.length) (x : Fin N → ℝ) :
    Motzkin.RealSolution (pullback (codomainReindex (topologyOccurrences i) A)
      (ActiveCutCells.cell (graph h) (boundary h) (query h labels) (patternEquiv i labels p))) x ↔
    Motzkin.RealSolution (pullback A (ActiveCutCells.cell (graph g) (boundary g) (query g labels) p)) x := by
  rw [pullback_realSolution_iff, pullback_realSolution_iff, codomainReindex_eval]
  exact chamber_transport i labels p (A.evalReal x)

theorem equal_topologyKey_native_return (hg : TerminalValid g) (hh : TerminalValid h)
    (he : topologyKey g = topologyKey h) :
    ∃ i : WeightedIso (zeroSnapshot g) (zeroSnapshot h), ∀ (x : Occurrence g → ℝ) (R : List String),
      CutGraph.minCut (graph h) (boundary h) (GraphAcceptance.region h R) (capacityEquiv i x) =
        CutGraph.minCut (graph g) (boundary g) (GraphAcceptance.region g R) x := by
  obtain ⟨i⟩ := (topologyKey_eq_iff g h hg hh).mp he
  exact ⟨i, fun x R => native_minCut_transport i R x⟩

end SixBirdsQGGR.Moves.CanonicalTopologyTransport
