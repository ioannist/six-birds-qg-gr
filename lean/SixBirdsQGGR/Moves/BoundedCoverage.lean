import SixBirdsQGGR.Moves.LegalPathWordPresentation
import SixBirdsQGGR.Moves.RuleBaseDecoder
import SixBirdsQGGR.Moves.CanonicalSchemaSourceReturn

/-!
P4445 SOURCE ONLY, UNQUALIFIED pending root compiler and axiom checks.

ORIGINAL T7.COVERAGE: every actual legal bounded fresh path maps into a finite
explicitly bounded combinatorial/rule-cell family, with terminal-fixed sound
canonicalization. The finite family is an OVERAPPROXIMATION. No arbitrary
candidate realization, CONNECT converse, RuleValid premise, or new axiom occurs.

Carrier: actual Data and actual fresh admitted Primitive letters in BOTH
directions, with arbitrary old String names. Protocol: the ONE capacity-free
BankID V E inverse bank, fixed independently of capacities and of the path.
Bounds: depth K and independent EVERY-stage support-vertex V/stored-edge E caps.
Readout: full proper-label native fingerprints, every full compatible Bool cut,
actual selectors/branches, retained masks, normalization, occurrence matchings,
terminal map tuples and actual source execution/admission. Region queries in the
canonical return range over ALL List String, and hence include every proper
query. Affine charts have arbitrary rational coefficients/bias; the semantic
return quantifies EVERY SAME original REAL input, via explicit affine packing.

The rational source point establishes actual source applicability/feasibility;
it is not a replacement for the all-real return. Arbitrary affine pullbacks are
not claimed finite. No manuscript, novelty, runtime checker, decision, original
19-pair experiment, or unrestricted P1 symmetric-closure claim is made.
-/
noncomputable section
open scoped BigOperators Classical
namespace SixBirdsQGGR.Moves.BoundedCoverage
open SixBirdsQGGR SourceGraphDecoding TerminalFixedWeightedKey
open AffineWordCells ConcreteAffineMoves ModuleUniqueBranches FreshAffineSchema
open TemplateSizeCaps TerminalIsoCells FixedInverseTemplates
open FiniteSymbolicWordCensus SymbolicBaseCell RuleBaseDecoder
open LegalPathWordPresentation
attribute [local instance] LegalPathWordPresentation.freshQuiver

/-- Complete finite candidate alphabet, fixed by ordered labels and K/V/E.
The raw/branch tables use P4418's fixed seven-element rational alphabet.
Extra codes may be unrealized; membership never asserts a legal path. -/
def codeBank (labels : List String) (K V E : ℕ) :=
  enrichedCensus labels K V E (BankID V E)

/-- Finite BASE cells, with heterogeneous row counts retained explicitly.
All have the independent padded stage/target dimension (K+2)*E. -/
def cellBank (labels : List String) (K V E : ℕ) :=
  Enriched.decodedBank labels K V E (BankID V E)

theorem cellBank_card_le (labels : List String) (K V E : ℕ) :
    (cellBank labels K V E).card ≤
      Fintype.card (Enriched labels K V E (BankID V E)) := by
  exact (Finset.card_image_le).trans (by rw [Finset.card_univ])

/-- Conclusion only: an actual source Word has an enumerated trace and BASE
cell, actual feasibility, and the complete SAME-original-real-x pullback return.
This predicate is NEVER an input to a path-construction theorem. -/
def WordLanding {N depth : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID)
    (D : BoundedWordCells.Word N depth (Option ID))
    (cuts : UniformWordCells.Patterns D) (q : Fin N → ℚ) : Prop :=
  ∃ C ∈ enrichedCensus D.labels D.maxDepth D.maxVertices D.maxEdges ID,
    IsTrace D cuts C.1 ∧
    C.decodedRows ∈ Enriched.decodedBank D.labels D.maxDepth D.maxVertices D.maxEdges ID ∧
    (∃ (hd : depth ≤ D.maxDepth)
      (he : ∀ s, (D.graph s).weighted_edges.length ≤ D.maxEdges),
      ∀ y : Fin (dimension D.maxDepth D.maxEdges) → ℝ,
        Motzkin.RealSolution C.decode y ↔ Motzkin.RealSolution (baseCell P D cuts hd he) y) ∧
    Motzkin.RealSolution C.decode
      ((packCoordinates D D.maxDepth D.maxEdges).evalReal (SourceFingerprintCells.realPoint q)) ∧
    ∀ x : Fin N → ℝ,
      Motzkin.RealSolution (pullback (packCoordinates D D.maxDepth D.maxEdges) C.decode) x ↔
        Motzkin.RealSolution (UniformWordCells.cell P D cuts) x

/-- Original source semantics, including source-EARNED NormalShape in Structure,
actual endpoint weighted isomorphism/key, every-stage caps and actual Primitive
execution/admission/Span in the oriented source direction of each letter. -/
def ActualSource {N depth : ℕ} {ID : Type*} [Fintype ID]
    (D : BoundedWordCells.Word N depth (Option ID)) : Prop :=
  FixedInverseWordCells.Structure D ∧
  (∀ s t, FreshEquivariantGenerators.semanticGuardB (D.graph s) (D.graph t) = true) ∧
  Nonempty (WeightedIso (D.graph (Fin.last depth)) D.target) ∧
  literalSourceKey (D.graph (Fin.last depth)) = literalSourceKey D.target ∧
  (∀ s, (GraphAcceptance.nodes (D.graph s)).length ≤ D.maxVertices ∧
    (D.graph s).weighted_edges.length ≤ D.maxEdges) ∧
  ∀ j, (D.step j).raw.retained = (D.step j).raw.schema.retained ∧
    (D.step j).raw.schema.Selectors ∧
    (D.step j).raw.schema.postcheck (UniformWordCells.output D j) ∧
    ∃ a : FreshEquivariantGenerators.Primitive (D.graph (D.src j)) (UniformWordCells.output D j),
      a.move = (D.step j).raw.schema.move ∧
      FreshEquivariantGenerators.execute? (D.graph (D.src j)) a.move = some (UniformWordCells.output D j) ∧
      FreshEquivariantGenerators.admitB (D.graph (D.src j)) a.move (UniformWordCells.output D j) = true ∧
      Nonempty (WeightedIso (UniformWordCells.output D j) (D.graph (D.dst j))) ∧
      Nonempty (FreshEquivariantGenerators.Span (D.graph (D.src j)) (D.graph (D.dst j)))

/-- The existing-word endpoint, without any supplied trace, size proof,
selector proof, NormalShape, or code/semantic correspondence hypothesis. The
ordinary rational presentation and original uniform-cell source feasibility
are explicit here; the actual-path endpoint below constructs all of them. -/
theorem actual_word_landing {N depth : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID)
    (D : BoundedWordCells.Word N depth (Option ID))
    (cuts : UniformWordCells.Patterns D) (q : Fin N → ℚ)
    (hcoord : ∀ s, (D.coordinates s).evalReal (SourceFingerprintCells.realPoint q) = capacity (D.graph s))
    (htcoord : D.targetCoordinates.evalReal (SourceFingerprintCells.realPoint q) = capacity D.target)
    (hne : ∀ s, (D.graph s).weighted_edges ≠ [])
    (hc : Motzkin.RealSolution (UniformWordCells.cell P D cuts) (SourceFingerprintCells.realPoint q)) :
    WordLanding P D cuts q ∧ ActualSource D := by
  obtain ⟨c,_,htrace,_,_,_,_,_⟩ :=
    actual_source_word_trace P D cuts q hcoord htcoord hne hc
  obtain ⟨C,hC,hforget,hbank,hd,he,hbase,hpull⟩ :=
    every_IsTrace_decoded P D cuts c htrace
  have hct : IsTrace D cuts C.1 := by rw [hforget]; exact htrace
  have hfeasible := (pullback_realSolution_iff _ _ _).mp
    ((hpull (SourceFingerprintCells.realPoint q)).mpr hc)
  have hread := (UniformWordCells.cell_iff P D cuts _).mp hc
  have hstruct : FixedInverseWordCells.Structure D := by
    obtain ⟨_,_,_,_,_,_,_,h⟩ := hread.1
    exact h
  exact ⟨⟨C,hC,hct,hbank,⟨hd,he,hbase⟩,hfeasible,hpull⟩,
    hstruct,UniformWordCells.source_return P D cuts q hcoord htcoord hne hc⟩

/-- Full semantic expansion at every original real x, rather than a rational
replay claim. This is useful to consume a landing without unfolding the decoder. -/
theorem landing_semantics {N depth : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID)
    (D : BoundedWordCells.Word N depth (Option ID))
    (cuts : UniformWordCells.Patterns D) (q : Fin N → ℚ)
    (hland : WordLanding P D cuts q) :
    ∃ C ∈ enrichedCensus D.labels D.maxDepth D.maxVertices D.maxEdges ID,
      ∀ x : Fin N → ℝ,
        Motzkin.RealSolution (pullback (packCoordinates D D.maxDepth D.maxEdges) C.decode) x ↔
          FixedInverseWordCells.Carried D x ∧ FixedInverseWordCells.GlobalTest P D ∧
          UniformWordCells.Eligible D cuts x ∧ UniformWordCells.NormalizedRows D x ∧
          UniformWordCells.Alignment D cuts := by
  obtain ⟨C,hC,_,_,_,_,hpull⟩ := hland
  exact ⟨C,hC,fun x => (hpull x).trans (UniformWordCells.cell_iff P D cuts x)⟩

/-- Conclusion only: every arbitrary affine chart presenting the actual source
has a finite-cell landing. Its full REAL solution set is retained on the SAME
global x by the explicit packing. The coordinate equalities are ordinary point
presentation, and do not assume coverage or any target semantic law. -/
def ChartLanding {depth : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID)
    (D : BoundedWordCells.Word 0 depth (Option ID))
    (cuts : UniformWordCells.Patterns D) : Prop :=
  ∀ (N : ℕ) (F : ∀ s, Affine N (D.graph s).weighted_edges.length)
    (T : Affine N D.target.weighted_edges.length) (q : Fin N → ℚ),
    (∀ s, (F s).evalReal (SourceFingerprintCells.realPoint q) = capacity (D.graph s)) →
    T.evalReal (SourceFingerprintCells.realPoint q) = capacity D.target →
    WordLanding P (withCoordinates D F T) cuts q ∧ ActualSource (withCoordinates D F T)

theorem all_source_charts {depth : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID)
    (D : BoundedWordCells.Word 0 depth (Option ID))
    (cuts : UniformWordCells.Patterns D)
    (hcoord : ∀ s, (D.coordinates s).evalReal (SourceFingerprintCells.realPoint zeroPoint) = capacity (D.graph s))
    (htcoord : D.targetCoordinates.evalReal (SourceFingerprintCells.realPoint zeroPoint) = capacity D.target)
    (hne : ∀ s, (D.graph s).weighted_edges ≠ [])
    (hc : Motzkin.RealSolution (UniformWordCells.cell P D cuts) (SourceFingerprintCells.realPoint zeroPoint)) :
    ChartLanding P D cuts := by
  intro N F T q hF hT
  have hnew : Motzkin.RealSolution (UniformWordCells.cell P (withCoordinates D F T) cuts)
      (SourceFingerprintCells.realPoint q) :=
    (withCoordinates_cell_iff P D cuts F T (SourceFingerprintCells.realPoint zeroPoint)
      (SourceFingerprintCells.realPoint q) (fun s => (hF s).trans (hcoord s).symm)
      (hT.trans htcoord.symm)).mpr hc
  exact actual_word_landing P (withCoordinates D F T) cuts q hF hT hne hnew

/-- Actual terminal-fixed canonicalization readout for a zero-snapshot
isomorphism. ALL real capacities and ALL full compatible cuts are quantified;
no zero-weight cost equality is used to infer a real cost equality. -/
def TerminalReadout {g b : Data}
    (i : WeightedIso (FiniteTopologyKey.zeroSnapshot g) (FiniteTopologyKey.zeroSnapshot b)) : Prop :=
  g.boundaries = b.boundaries ∧ (mapTerminals g i.map).Perm b.boundary_nodes ∧
  ∀ (x : Occurrence g → ℝ) (R : List String),
    (∀ s : CutGraph.Cut (boundary g) (GraphAcceptance.region g R),
      DeltaStar.cost (graph b) (CanonicalTopologyTransport.capacityEquiv i x)
          (CanonicalTopologyTransport.cutEquiv i R s).val = DeltaStar.cost (graph g) x s.val ∧
      (DeltaStar.IsMinimum (graph b) (CanonicalTopologyTransport.capacityEquiv i x)
          (CanonicalTopologyTransport.cutEquiv i R s) ↔ DeltaStar.IsMinimum (graph g) x s) ∧
      (DeltaStar.IsStrictMinimum (graph b) (CanonicalTopologyTransport.capacityEquiv i x)
          (CanonicalTopologyTransport.cutEquiv i R s) ↔ DeltaStar.IsStrictMinimum (graph g) x s)) ∧
    CutGraph.minCut (graph b) (boundary b) (GraphAcceptance.region b R)
        (CanonicalTopologyTransport.capacityEquiv i x) =
      CutGraph.minCut (graph g) (boundary g) (GraphAcceptance.region g R) x ∧
    ∀ u v : Vertex g,
      SourceSignatureCells.SourceNativeAgree b (CanonicalTopologyTransport.capacityEquiv i x)
          (CanonicalTopologyTransport.vertexEquiv i u) (CanonicalTopologyTransport.vertexEquiv i v) ↔
        SourceSignatureCells.SourceNativeAgree g x u v

theorem terminal_readout {g b : Data}
    (i : WeightedIso (FiniteTopologyKey.zeroSnapshot g) (FiniteTopologyKey.zeroSnapshot b)) :
    TerminalReadout i := by
  exact ⟨CanonicalTopologyTransport.ordered_labels i,
    CanonicalTopologyTransport.terminal_tuple_perm i,fun x R =>
      ⟨fun s => ⟨CanonicalTopologyTransport.cut_cost_transport i R x s,
        CanonicalTopologyTransport.minimum_transport i R x s,
        CanonicalTopologyTransport.strictMinimum_transport i R x s⟩,
        CanonicalTopologyTransport.native_minCut_transport i R x,
        fun u v => CanonicalTopologyTransport.sourceNativeAgree_transport i x u v⟩⟩

/-- Conclusion only, for ONE actual target schema. The same choice supports
the nominal actual source execution/admission AND every arbitrary affine REAL
branch/mask/normalization return. This bridges the two parent return packages;
no claim of arbitrary nominal reweight-selector or admission invariance occurs. -/
def CanonicalLetter {g b out : Data}
    (i : WeightedIso (FiniteTopologyKey.zeroSnapshot g) (FiniteTopologyKey.zeroSnapshot b))
    (p : FreshEquivariantGenerators.Primitive g out) : Prop :=
  ∃ (s : Schema g), s.move = p.move ∧ s.SourceRealization out ∧
    ∃ (t : Schema (RawCanonicalTransport.representative i))
      (d : Fin s.rawSize ≃ Fin t.rawSize)
      (H : RawCanonicalIndexGeometry.Geometry s.rawFrame t.rawFrame d (RawCanonicalTransport.nameEquiv i)),
      AllMovesCanonicalTransport.schemaFamily t = AllMovesCanonicalTransport.schemaFamily s ∧
      t.Selectors ∧
      (∀ j k, t.rawMap.coeff (d j) (RawCanonicalTransport.sourceOccurrences i k) = s.rawMap.coeff j k) ∧
      (∀ j, t.rawMap.bias (d j) = s.rawMap.bias j) ∧
      (∀ x : Occurrence g → ℝ,
        Motzkin.RealSolution t.branch (RawCanonicalIndexGeometry.vector (RawCanonicalTransport.sourceOccurrences i) x) ↔
          Motzkin.RealSolution s.branch x) ∧
      t.retained = CanonicalNormalization.chosenMask H s.retained ∧
      Nonempty (WeightedIso out t.normalizedData) ∧
      t.SourceRealization t.normalizedData ∧
      FreshEquivariantGenerators.execute? (RawCanonicalTransport.representative i) t.move = some t.normalizedData ∧
      FreshEquivariantGenerators.admitB (RawCanonicalTransport.representative i) t.move t.normalizedData = true ∧
      (∃ a : FreshEquivariantGenerators.Primitive (RawCanonicalTransport.representative i) t.normalizedData,
        a.move = t.move) ∧
      ∀ (N : ℕ) (A : Affine N g.weighted_edges.length),
        CanonicalNormalization.Returns H (s.rawMap.comp A)
          (t.rawMap.comp (CanonicalNormalization.inputStage (RawCanonicalTransport.sourceOccurrences i) A)) ∧
        ∀ x : Fin N → ℝ,
          Motzkin.RealSolution
              (pullback (CanonicalNormalization.inputStage (RawCanonicalTransport.sourceOccurrences i) A) t.branch) x ↔
            Motzkin.RealSolution (pullback A s.branch) x

theorem canonical_letter {g b out : Data}
    (i : WeightedIso (FiniteTopologyKey.zeroSnapshot g) (FiniteTopologyKey.zeroSnapshot b))
    (p : FreshEquivariantGenerators.Primitive g out) : CanonicalLetter i p := by
  obtain ⟨s,hm,hsource,hreturn⟩ := CanonicalSchemaSourceReturn.primitive_return i p
  obtain ⟨t,d,H,hfamily,hsel,hcoeff,hbias,hbranch,hmask,hiso,htsource,hexec,hadm,hprim⟩ := hreturn
  refine ⟨s,hm,hsource,t,d,H,hfamily,hsel,hcoeff,hbias,hbranch,hmask,hiso,
    htsource,hexec,hadm,hprim,?_⟩
  intro N A
  refine ⟨CanonicalNormalization.composed_return (RawCanonicalTransport.sourceOccurrences i) d
    (RawCanonicalTransport.nameEquiv i) H s.rawMap t.rawMap hcoeff hbias A,?_⟩
  intro x
  rw [pullback_realSolution_iff,pullback_realSolution_iff,CanonicalNormalization.inputStage_eval]
  exact hbranch (A.evalReal x)

/-- The ORIGINAL bounded-path criterion, written as a conclusion predicate.
Every data/cell/semantic fact here is constructed in bounded_fresh_path_coverage.
The inputs there are only an ACTUAL path, initial legality and independent caps.
The last two clauses make terminal-fixed canonicalization explicit for every
stage and actual oriented letter, including arbitrary same-key representatives. -/
def PathLanding {g h : Data} (p : FreshPath g h) (K V E : ℕ) : Prop :=
  ∃ (G : Fin (p.length+1) → Data)
    (edge : ∀ j : Fin p.length, G j.castSucc ⟶ G j.succ)
    (D : BoundedWordCells.Word 0 p.length (Option (BankID V E)))
    (cuts : UniformWordCells.Patterns D),
    (G 0 = g ∧ G (Fin.last p.length) = h ∧ List.ofFn G = p.vertices ∧
      List.ofFn (fun j => (⟨G j.castSucc,G j.succ,edge j⟩ : EdgeCode Data)) = pathLetters p) ∧
    (D.graph = G ∧ D.reverse = (fun j => letterReverse (edge j)) ∧ D.target = h ∧
      D.labels = g.boundaries ∧ D.maxDepth = K ∧ D.maxVertices = V ∧ D.maxEdges = E) ∧
    ((∀ s, (D.coordinates s).evalReal (SourceFingerprintCells.realPoint zeroPoint) = capacity (D.graph s)) ∧
      D.targetCoordinates.evalReal (SourceFingerprintCells.realPoint zeroPoint) = capacity D.target ∧
      ∀ j, (D.step j).raw.schema.move = (orientedPrimitive G edge j).move) ∧
    Motzkin.RealSolution (UniformWordCells.cell (boundedProtocol V E) D cuts)
      (SourceFingerprintCells.realPoint zeroPoint) ∧
    WordLanding (boundedProtocol V E) D cuts zeroPoint ∧ ActualSource D ∧
    ChartLanding (boundedProtocol V E) D cuts ∧
    (∀ s, FiniteTopologyKey.topologyKey (G s) ∈ FiniteTopologyKey.bank g.boundaries V E) ∧
    (∀ s (b : Data), TerminalValid b →
      FiniteTopologyKey.topologyKey (G s) = FiniteTopologyKey.topologyKey b →
      ∃ i : WeightedIso (FiniteTopologyKey.zeroSnapshot (G s)) (FiniteTopologyKey.zeroSnapshot b),
        TerminalReadout i) ∧
    ∀ j (b : Data)
      (i : WeightedIso (FiniteTopologyKey.zeroSnapshot
        (G (BoundedWordCells.forwardSource (fun j => letterReverse (edge j)) j)))
        (FiniteTopologyKey.zeroSnapshot b)), CanonicalLetter i (orientedPrimitive G edge j)

/-- ORIGINAL T7.COVERAGE ENDPOINT. EVERY actual legal bounded fresh path,
both directions, arbitrary old String labels, one fixed V/E inverse bank.
No Covers, SourceFresh, NormalShape, source realization, cell feasibility,
trace, transport, or target-law premise is imposed. Depth does not pay V or E.
All proof bodies in this packet remain unqualified until root checks them. -/
theorem bounded_fresh_path_coverage {g h : Data} (p : FreshPath g h)
    (hg : LegalSymmetricWords.legalB g = true) (K V E : ℕ) (hd : p.length ≤ K)
    (caps : ∀ v ∈ p.vertices, (GraphAcceptance.nodes v).length ≤ V ∧ v.weighted_edges.length ≤ E) :
    PathLanding p K V E := by
  obtain ⟨G,edge,D,cuts,hg0,hgl,hvertices,hletters,hG,hr,ht,hK,hV,hE,
    hcoord,htcoord,hmove,hcell,_⟩ := bounded_fresh_path p hg K V E hd caps
  have htcoord' : D.targetCoordinates.evalReal (SourceFingerprintCells.realPoint zeroPoint) = capacity D.target := by
    simpa only [ht] using htcoord
  have hlegal := stage_legal G (fun j => letterReverse (edge j)) (orientedPrimitive G edge)
    (hg0.symm ▸ hg)
  have hne : ∀ s, (D.graph s).weighted_edges ≠ [] := by
    intro s
    rw [hG]
    exact (LegalSymmetricWords.legal_valid _ (hlegal s)).2.2.2.2
  obtain ⟨hland,hsource⟩ := actual_word_landing (boundedProtocol V E) D cuts zeroPoint
    hcoord htcoord' hne hcell
  have hlabels : D.labels = g.boundaries :=
    ((hsource.1.1 0).1).symm.trans
      (congrArg Data.boundaries ((congrFun hG 0).trans hg0))
  refine ⟨G,edge,D,cuts,⟨hg0,hgl,hvertices,hletters⟩,
    ⟨hG,hr,ht,hlabels,hK,hV,hE⟩,⟨hcoord,htcoord',hmove⟩,
    hcell,hland,hsource,all_source_charts (boundedProtocol V E) D cuts hcoord htcoord' hne hcell,
    ?_,?_,?_⟩
  · intro s
    have hv := caps (G s) (hvertices ▸ List.mem_ofFn.mpr ⟨s,rfl⟩)
    exact FiniteTopologyKey.topologyKey_mem_bank (G s)
      (LegalSymmetricWords.legal_valid _ (hlegal s)).1 g.boundaries
      ((stage_labels G (fun j => letterReverse (edge j)) (orientedPrimitive G edge) s).symm.trans
        (congrArg Data.boundaries hg0)) V E hv.1 hv.2
  · intro s b hb he
    obtain ⟨i⟩ := (FiniteTopologyKey.topologyKey_eq_iff (G s) b
      (LegalSymmetricWords.legal_valid _ (hlegal s)).1 hb).mp he
    exact ⟨i,terminal_readout i⟩
  · intro j b i
    exact canonical_letter i (orientedPrimitive G edge j)

/-- Direct finite-family consequence of the original endpoint. This direction
is enough for all-cell negative certification; a candidate-to-path converse is
neither used nor claimed. The witness is an ACTUAL feasible extracted code. -/
theorem every_legal_path_hits_bank {g h : Data} (p : FreshPath g h)
    (hg : LegalSymmetricWords.legalB g = true) (K V E : ℕ) (hd : p.length ≤ K)
    (caps : ∀ v ∈ p.vertices, (GraphAcceptance.nodes v).length ≤ V ∧ v.weighted_edges.length ≤ E) :
    ∃ C ∈ codeBank g.boundaries K V E,
      ∃ y : Fin (dimension K E) → ℝ, Motzkin.RealSolution C.decode y := by
  obtain ⟨G,edge,D,cuts,_,hdata,_,_,hland,_,_,_,_,_⟩ :=
    bounded_fresh_path_coverage p hg K V E hd caps
  obtain ⟨_,_,_,hlabels,hK,hV,hE⟩ := hdata
  obtain ⟨C,hC,_,_,_,hfeasible,_⟩ := hland
  have hh : ∃ C ∈ enrichedCensus D.labels D.maxDepth D.maxVertices D.maxEdges (BankID V E),
      ∃ y : Fin (dimension D.maxDepth D.maxEdges) → ℝ, Motzkin.RealSolution C.decode y :=
    ⟨C,hC,_,hfeasible⟩
  erw [hlabels,hK,hV,hE] at hh
  exact hh

/-- Sound use of the finite overapproximation: rejection of EVERY decoded BASE
cell excludes EVERY actual legal path under the original independent bounds.
Feasibility of an unchecked candidate is not CONNECT evidence. -/
theorem all_cells_negative_excludes_path {g h : Data}
    (hg : LegalSymmetricWords.legalB g = true) (K V E : ℕ)
    (negative : ∀ r ∈ cellBank g.boundaries K V E,
      ∀ y : Fin (dimension K E) → ℝ, ¬ Motzkin.RealSolution r.cell y) :
    ¬ ∃ p : FreshPath g h, p.length ≤ K ∧
      ∀ v ∈ p.vertices, (GraphAcceptance.nodes v).length ≤ V ∧ v.weighted_edges.length ≤ E := by
  rintro ⟨p,hd,hcaps⟩
  obtain ⟨C,hC,y,hy⟩ := every_legal_path_hits_bank p hg K V E hd hcaps
  exact negative C.decodedRows (Enriched.decodedRows_mem C) y hy

/-- Depth-zero control: the graph caps survive unchanged even at length zero.
In particular the proof never substitutes a function of depth for either cap. -/
theorem nil_path_keeps_independent_caps (g : Data) (V E : ℕ) :
    (Quiver.Path.nil : FreshPath g g).length = 0 ∧
    ((∀ v ∈ (Quiver.Path.nil : FreshPath g g).vertices,
      (GraphAcceptance.nodes v).length ≤ V ∧ v.weighted_edges.length ≤ E) ↔
      (GraphAcceptance.nodes g).length ≤ V ∧ g.weighted_edges.length ≤ E) := by
  change 0 = 0 ∧ ((∀ v ∈ [g],
    (GraphAcceptance.nodes v).length ≤ V ∧ v.weighted_edges.length ≤ E) ↔ _)
  simp

/-- Historical unsafe literal-name paths enter ONLY under their actual
SourceFresh boundary. The main endpoint above has no SourceFresh hypothesis.
Full chronological vertices and oriented historical move events are retained. -/
theorem historical_path_coverage {g h : Data} (p : LegalSymmetricWords.RawWord g h)
    (hf : historicalFresh p) (hg : LegalSymmetricWords.legalB g = true)
    (K V E : ℕ) (hd : p.length ≤ K)
    (caps : ∀ v ∈ LegalSymmetricWords.RawWord.vertices p,
      (GraphAcceptance.nodes v).length ≤ V ∧ v.weighted_edges.length ≤ E) :
    ∃ q : FreshPath g h, q.length = p.length ∧
      q.vertices = LegalSymmetricWords.RawWord.vertices p ∧ freshEvents q = historicalEvents p ∧
      PathLanding q K V E := by
  obtain ⟨q,hdepth,hvertices,hevents⟩ := historical_path_link p hf
  refine ⟨q,hdepth,hvertices,hevents,bounded_fresh_path_coverage q hg K V E ?_ ?_⟩
  · simpa only [hdepth] using hd
  · intro v hv
    exact caps v (hvertices ▸ hv)

end SixBirdsQGGR.Moves.BoundedCoverage
