import SixBirdsQGGR.Moves.BoundedCoverageQuery
import SixBirdsQGGR.Certificates.MotzkinRecordEncoding

/-! P4524 SOURCE ONLY / UNQUALIFIED. Physical Span words with a final
terminal-fixed WeightedIso to requested h, not metadata-sensitive literal paths.
Source validity, actual Spans, initial legality and final ordinary endpoint
legality are domain inputs. All Word/source/cell/trace/filter/pin laws below are
constructed. K/V/E are independent and apply at EVERY chronological vertex.
No candidate-feasibility converse, runner, status wrapper or review occurs. -/
noncomputable section
open scoped BigOperators Classical
namespace SixBirdsQGGR.Moves.SpanWordCoverage
open SixBirdsQGGR SourceGraphDecoding TerminalFixedWeightedKey
open AffineWordCells ConcreteAffineMoves ModuleUniqueBranches FreshAffineSchema
open TemplateSizeCaps TerminalIsoCells FixedInverseTemplates
open FiniteSymbolicWordCensus SymbolicBaseCell RuleBaseDecoder
open LegalPathWordPresentation BoundedCoverage

/-- Actual physical arrows modulo terminal-fixed weighted graph isomorphism.
Both directions use a forward intrinsic-action Span in its own source direction. -/
def spanQuiver : Quiver Data := ⟨fun a b => FreshEquivariantGenerators.Span a b ⊕
  FreshEquivariantGenerators.Span b a⟩
attribute [local instance] spanQuiver
abbrev SpanPath (g k : Data) := @Quiver.Path Data spanQuiver g k

def reverseLetter {a b : Data} : (a ⟶ b) → Bool
  | .inl _ => false
  | .inr _ => true

def orientedSpan {n : ℕ} (G : Fin (n+1) → Data)
    (edge : ∀ j : Fin n,G j.castSucc ⟶ G j.succ) (j : Fin n) :
    FreshEquivariantGenerators.Span
      (G (BoundedWordCells.forwardSource (fun j => reverseLetter (edge j)) j))
      (G (BoundedWordCells.forwardTarget (fun j => reverseLetter (edge j)) j)) := by
  have pick (e : FreshEquivariantGenerators.Span (G j.castSucc) (G j.succ) ⊕
      FreshEquivariantGenerators.Span (G j.succ) (G j.castSucc)) :
      FreshEquivariantGenerators.Span
        (G (if reverseLetter (a := G j.castSucc) (b := G j.succ) e=true then j.succ else j.castSucc))
        (G (if reverseLetter (a := G j.castSucc) (b := G j.succ) e=true then j.castSucc else j.succ)) := by
    cases e with
    | inl f => exact f
    | inr f => exact f
  exact pick (edge j)

theorem iso_caps {a b : Data} (i : WeightedIso a b) (V E : ℕ)
    (ha : (GraphAcceptance.nodes a).length≤V ∧ a.weighted_edges.length≤E) :
    (GraphAcceptance.nodes b).length≤V ∧ b.weighted_edges.length≤E := by
  have hn := i.nodes_perm.length_eq
  simp only [List.length_map] at hn
  have he := FreshEquivariantGenerators.iso_edge_count i
  exact ⟨hn ▸ ha.1,he ▸ ha.2⟩

theorem span_fingerprint {a b : Data} (f : FreshEquivariantGenerators.Span a b)
    (va : GraphAcceptance.Valid a) :
    GraphAcceptance.fingerprint (GraphAcceptance.analyze a)=
      GraphAcceptance.fingerprint (GraphAcceptance.analyze b) := by
  obtain ⟨out,⟨p⟩,⟨i⟩⟩ := (FreshEquivariantGenerators.span_primitive_dictionary a b va).mp ⟨f⟩
  exact (((FreshEquivariantGenerators.guardB_iff _ _).mp p.guard).2.2).trans i.fingerprint

/-- The raw action is realized at the actual source. The target occurrence
matching is constructed by composing its actual primitive output with the
Span's EARNED WeightedIso, rather than assuming literal output=target. -/
theorem span_letter {g h : Data} (f : FreshEquivariantGenerators.Span g h)
    (vg : GraphAcceptance.Valid g) :
    ∃ (a : BoundedWordCells.Step g h) (cut : UniformSchemaEligibility.Cuts g),
      a.raw.schema.Selectors ∧
      Motzkin.RealSolution (pullback (coordinate g) a.raw.schema.branch) (SourceFingerprintCells.realPoint zeroPoint) ∧
      Motzkin.RealSolution (NormalizedSourceCells.cell (a.raw.schema.rawMap.comp (coordinate g))
        a.raw.schema.rawFrame a.raw.retained) (SourceFingerprintCells.realPoint zeroPoint) ∧
      Motzkin.RealSolution (TerminalIsoCells.cell a.matching (a.raw.map.comp (coordinate g)) (coordinate h))
        (SourceFingerprintCells.realPoint zeroPoint) ∧
      Motzkin.RealSolution (UniformSchemaEligibility.cell a.raw.schema cut (coordinate g) a.raw.retained)
        (SourceFingerprintCells.realPoint zeroPoint) := by
  obtain ⟨out,⟨p⟩,⟨i⟩⟩ := (FreshEquivariantGenerators.span_primitive_dictionary g h vg).mp ⟨f⟩
  obtain ⟨s,hm,hs,bs,hpost,hraw,hbuild,hcell,hout,hrows⟩ := primitive_affine_extraction p
  let raw : BoundedWordCells.RawChoice g := ⟨s,s.retained⟩
  have hpresent : raw.template.Presents out (rationalEval raw.map (actualWeights g)) := by
    rw [hout]
    exact raw.presents_output (actualWeights g)
  obtain ⟨c,hc⟩ := sourceIso_covered out h (rationalEval raw.map (actualWeights g)) (actualWeights h)
    hpresent (BoundedWordCells.stage_presents h) i
  obtain ⟨cut,_,hcut⟩ := SourceSignatureCells.source_pattern_exists g g.boundaries rfl vg.2.1 p.unique.1
  refine ⟨⟨raw,c⟩,cut,hs,?_,?_,?_,?_⟩
  · apply (pullback_realSolution_iff _ _ _).mpr
    rw [coordinate_eval]
    exact bs
  · apply (NormalizedSourceCells.cell_iff _ _ _ _).mpr
    have hn := (NormalizedSourceCells.cell_iff s.rawMap s.rawFrame s.retained (actualRealPoint g)).mp hcell
    simpa only [Affine.evalReal_comp,coordinate_eval] using hn
  · apply (TerminalIsoCells.cell_realSolution_iff _ _ _ _).mpr
    intro j
    rw [Affine.evalReal_comp,coordinate_eval,coordinate_eval]
    exact (rationalEval_cast raw.map (actualWeights g) j).symm.trans
      (congrArg (fun q : ℚ => (q:ℝ)) ((source_weights_iff c _ _).mp hc j))
  · apply (UniformSchemaEligibility.source_cell_iff s cut (coordinate g) s.retained zeroPoint
      (coordinate_eval _ _) vg.2.2.2.1).mpr
    refine ⟨hcut,bs,hcell,hs,?_⟩
    change s.postcheck s.normalizedData
    exact hout ▸ hpost

section Sequence
variable {n : ℕ} (G : Fin (n+1) → Data) (reverse : Fin n → Bool)
  (act : ∀ j,FreshEquivariantGenerators.Span
    (G (BoundedWordCells.forwardSource reverse j)) (G (BoundedWordCells.forwardTarget reverse j)))
  (legal : ∀ s,LegalSymmetricWords.legalB (G s)=true)
include reverse act legal

theorem sequence_labels : ∀ s,(G 0).boundaries=(G s).boundaries := by
  have adjacent (j : Fin n) : (G j.castSucc).boundaries=(G j.succ).boundaries := by
    have hh := (act j).labels
    cases hr : reverse j
    · simpa only [BoundedWordCells.forwardSource,BoundedWordCells.forwardTarget,hr,Bool.false_eq_true,if_false] using hh
    · simpa only [BoundedWordCells.forwardSource,BoundedWordCells.forwardTarget,hr,if_true] using hh.symm
  intro s
  induction s using Fin.induction with
  | zero => rfl
  | succ j ih => exact ih.trans (adjacent j)

theorem sequence_fingerprint : ∀ s,
    GraphAcceptance.fingerprint (GraphAcceptance.analyze (G 0))=
      GraphAcceptance.fingerprint (GraphAcceptance.analyze (G s)) := by
  have adjacent (j : Fin n) : GraphAcceptance.fingerprint (GraphAcceptance.analyze (G j.castSucc))=
      GraphAcceptance.fingerprint (GraphAcceptance.analyze (G j.succ)) := by
    have hh := span_fingerprint (act j) (LegalSymmetricWords.legal_valid _ (legal _))
    cases hr : reverse j
    · simpa only [BoundedWordCells.forwardSource,BoundedWordCells.forwardTarget,hr,Bool.false_eq_true,if_false] using hh
    · simpa only [BoundedWordCells.forwardSource,BoundedWordCells.forwardTarget,hr,if_true] using hh.symm
  intro s
  induction s using Fin.induction with
  | zero => rfl
  | succ j ih => exact ih.trans (adjacent j)

theorem sequence_guards : ∀ s t,FreshEquivariantGenerators.semanticGuardB (G s) (G t)=true := by
  intro s t
  change (GraphAcceptance.structuralB (G s) && GraphAcceptance.structuralB (G t) &&
    GraphAcceptance.guardB (G s) (G t))=true
  rw [Bool.and_eq_true,Bool.and_eq_true,GraphAcceptance.structuralB_iff,GraphAcceptance.structuralB_iff]
  exact ⟨⟨LegalSymmetricWords.legal_valid _ (legal s),LegalSymmetricWords.legal_valid _ (legal t)⟩,
    (FreshEquivariantGenerators.guardB_iff _ _).mpr
      ⟨LegalSymmetricWords.legal_analysis_unique _ (legal s),LegalSymmetricWords.legal_analysis_unique _ (legal t),
        (sequence_fingerprint G reverse act legal s).symm.trans (sequence_fingerprint G reverse act legal t)⟩⟩

/-- Construct the ORIGINAL ordinary Word. Its independent target is requested h,
with a terminal/edge occurrence Matching earned from the actual final WeightedIso.
Every raw selector/min branch/normalization/native/inverse-ID/source cell follows
from the actual spans and the ordinary legal source domain. -/
theorem sequence_word (h : Data) (hh : LegalSymmetricWords.legalB h=true)
    (lastIso : WeightedIso (G (Fin.last n)) h) (K V E : ℕ) (hd : n≤K)
    (caps : ∀ s,(GraphAcceptance.nodes (G s)).length≤V ∧ (G s).weighted_edges.length≤E) :
    ∃ (D : BoundedWordCells.Word 0 n (Option (BankID V E))) (cuts : UniformWordCells.Patterns D),
      D.graph=G ∧ D.reverse=reverse ∧ D.target=h ∧ D.labels=(G 0).boundaries ∧
      D.maxDepth=K ∧ D.maxVertices=V ∧ D.maxEdges=E ∧
      (∀ s,(D.coordinates s).evalReal (SourceFingerprintCells.realPoint zeroPoint)=capacity (D.graph s)) ∧
      D.targetCoordinates.evalReal (SourceFingerprintCells.realPoint zeroPoint)=capacity D.target ∧
      Motzkin.RealSolution (UniformWordCells.cell (boundedProtocol V E) D cuts) (SourceFingerprintCells.realPoint zeroPoint) := by
  let a j := Classical.choose (span_letter (act j) (LegalSymmetricWords.legal_valid _ (legal _)))
  let cut j := Classical.choose (Classical.choose_spec (span_letter (act j) (LegalSymmetricWords.legal_valid _ (legal _))))
  have props j := Classical.choose_spec (Classical.choose_spec (span_letter (act j) (LegalSymmetricWords.legal_valid _ (legal _))))
  have hsel j := (props j).1
  have hb j := (props j).2.1
  have hn j := (props j).2.2.1
  have hm j := (props j).2.2.2.1
  have he j := (props j).2.2.2.2
  have id_exists : ∀ j,∃ id : Option (BankID V E),FixedInverseWordCells.AllowedAt (boundedProtocol V E)
      (reverse j,id,erase (G (BoundedWordCells.forwardSource reverse j)),eraseSchema (a j).raw.schema) := by
    intro j
    cases hr : reverse j
    · exact ⟨none,rfl⟩
    · obtain ⟨patch,hpatch,T,hT,hmatch⟩ := InverseFootprintSizeBounds.schema_covered V E
        (G (BoundedWordCells.forwardSource reverse j)) (a j).raw.schema (hsel j) (caps _).1 (caps _).2
      let id : BankID V E := ⟨T,hT⟩
      refine ⟨some id,?_⟩
      change ∃ i,some id=some i ∧ i∈(boundedProtocol V E).allowed ∧
        Matches ((boundedProtocol V E).templates i) (erase (G (BoundedWordCells.forwardSource reverse j))) (eraseSchema (a j).raw.schema)
      exact ⟨id,rfl,Finset.mem_univ _,patch,hpatch,hmatch⟩
  let ids j := Classical.choose (id_exists j)
  have hids j := Classical.choose_spec (id_exists j)
  obtain ⟨finish,hfinish⟩ := sourceIso_covered (G (Fin.last n)) h
    (actualWeights (G (Fin.last n))) (actualWeights h)
    (BoundedWordCells.stage_presents _) (BoundedWordCells.stage_presents _) lastIso
  let D : BoundedWordCells.Word 0 n (Option (BankID V E)) :=
    { graph := G,labels := (G 0).boundaries,coordinates := fun s => coordinate (G s)
      chosen := SourceFingerprintCells.chosenAt G (G 0).boundaries
      reverse := reverse,step := a,target := h,targetCoordinates := coordinate h,endpoint := finish
      maxDepth := K,maxVertices := V,maxEdges := E
      inverseIDs := Finset.univ,inverseID := ids,inverseRegistry := fun j _ => (a j).raw }
  have hshape : ∀ s,SourceFingerprintCells.OrdinaryStructure (G s) := by
    intro s
    have vs := LegalSymmetricWords.legal_valid _ (legal s)
    exact ⟨vs.1,vs.2.2.1,vs.2.2.2.1,vs.2.2.2.2⟩
  have hsource : Motzkin.RealSolution (SourceFingerprintCells.cell G (G 0).boundaries
      (fun s => coordinate (G s))) (SourceFingerprintCells.realPoint zeroPoint) :=
    (SourceFingerprintCells.source_semanticGuard_iff G (G 0).boundaries
      (fun s => (sequence_labels G reverse act legal s).symm) (fun s => coordinate (G s)) zeroPoint
      (fun s => coordinate_eval _ _) hshape).mpr (sequence_guards G reverse act legal)
  have hnative := (SourceFingerprintCells.cell_iff_native _ _ _ _).mp hsource
  have hstruct : FixedInverseWordCells.Structure D := by
    have vh := LegalSymmetricWords.legal_valid h hh
    refine ⟨?_,⟨vh.1,vh.2.2.1,vh.2.2.2.1⟩,hd⟩
    intro s
    exact ⟨(sequence_labels G reverse act legal s).symm,(hshape s).1,(hshape s).2.1,(hshape s).2.2.1⟩
  have hbase : Motzkin.RealSolution (FixedInverseWordCells.cell (boundedProtocol V E) D) (SourceFingerprintCells.realPoint zeroPoint) := by
    apply (FixedInverseWordCells.cell_iff _ D _).mpr
    refine ⟨⟨hnative.1,hnative.2,?_,?_,?_,?_,?_,hstruct⟩,hids⟩
    · intro j
      exact ((a j).raw.schema.branch_iff _).mp ((pullback_realSolution_iff _ _ _).mp (hb j))
    · intro j
      exact (NormalizedSourceCells.cell_iff _ _ _ _).mp (hn j)
    · intro j
      have hj := (TerminalIsoCells.cell_realSolution_iff _ _ _ _).mp (hm j)
      simpa only [Affine.evalReal_comp] using hj
    · intro j
      change (coordinate (G (Fin.last n))).evalReal (SourceFingerprintCells.realPoint zeroPoint) j=
        (coordinate h).evalReal (SourceFingerprintCells.realPoint zeroPoint) (finish.val.2.1 j)
      rw [coordinate_eval,coordinate_eval]
      exact congrArg (fun q : ℚ => (q:ℝ)) ((source_weights_iff finish _ _).mp hfinish j)
    · intro s
      exact (source_caps_iff (BoundedWordCells.stageTemplate (G s)) (G s) (actualWeights (G s))
        (BoundedWordCells.stage_presents _) V E).mpr (caps s)
  refine ⟨D,cut,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun s => coordinate_eval _ _,coordinate_eval _ _,?_⟩
  dsimp only [UniformWordCells.cell]
  apply (stack_realSolution_iff _ _ _).mpr
  intro tag
  cases tag with
  | inl u =>
    dsimp only [UniformWordCells.blocks,BoundedWordCells.Word.pack]
    simpa only [Affine.evalReal_identity] using hbase
  | inr j =>
    dsimp only [UniformWordCells.blocks,UniformWordCells.leaf,BoundedWordCells.Word.pack]
    simpa only [Affine.evalReal_identity] using he j

end Sequence

/-- Full ordinary Word/source return for the physical path carrier. The endpoint
is h through the actual final matching, while chronological last graph remains k.
The accepted landing supplies EVERY-SAME-real-input chart/decoder return. -/
theorem span_path_word {g k h : Data} (p : SpanPath g k)
    (hg : LegalSymmetricWords.legalB g=true)
    (valid : ∀ v∈p.vertices,GraphAcceptance.Valid v)
    (hh : LegalSymmetricWords.legalB h=true) (finishIso : WeightedIso k h)
    (K V E : ℕ) (hd : p.length≤K)
    (caps : ∀ v∈p.vertices,(GraphAcceptance.nodes v).length≤V ∧ v.weighted_edges.length≤E) :
    ∃ (G : Fin (p.length+1) → Data) (edge : ∀ j : Fin p.length,G j.castSucc ⟶ G j.succ)
      (D : BoundedWordCells.Word 0 p.length (Option (BankID V E))) (cuts : UniformWordCells.Patterns D),
      (G 0=g ∧ G (Fin.last p.length)=k ∧ List.ofFn G=p.vertices ∧
        List.ofFn (fun j => (⟨G j.castSucc,G j.succ,edge j⟩ : EdgeCode Data))=pathLetters p) ∧
      (D.graph=G ∧ D.reverse=(fun j => reverseLetter (edge j)) ∧ D.target=h ∧
        D.labels=g.boundaries ∧ D.maxDepth=K ∧ D.maxVertices=V ∧ D.maxEdges=E) ∧
      ((∀ s,(D.coordinates s).evalReal (SourceFingerprintCells.realPoint zeroPoint)=capacity (D.graph s)) ∧
        D.targetCoordinates.evalReal (SourceFingerprintCells.realPoint zeroPoint)=capacity D.target) ∧
      Motzkin.RealSolution (UniformWordCells.cell (boundedProtocol V E) D cuts) (SourceFingerprintCells.realPoint zeroPoint) ∧
      WordLanding (boundedProtocol V E) D cuts zeroPoint ∧ ActualSource D ∧
      ChartLanding (boundedProtocol V E) D cuts ∧
      ((GraphAcceptance.nodes h).length≤V ∧ h.weighted_edges.length≤E) := by
  obtain ⟨G,edge,hg0,hgl,hgv,hge⟩ := path_linearize p
  let reverse j := reverseLetter (edge j)
  let act := orientedSpan G edge
  have stageValid s : GraphAcceptance.Valid (G s) :=
    valid (G s) (hgv ▸ List.mem_ofFn.mpr ⟨s,rfl⟩)
  have adjacent_unique (j : Fin p.length) :
      GraphAcceptance.uniqueB (GraphAcceptance.analyze (G j.castSucc))=true ∧
      GraphAcceptance.uniqueB (GraphAcceptance.analyze (G j.succ))=true := by
    have letter : FreshEquivariantGenerators.Span (G j.castSucc) (G j.succ) ⊕
        FreshEquivariantGenerators.Span (G j.succ) (G j.castSucc) := edge j
    cases letter with
    | inl f => exact f.unique
    | inr f => exact f.unique.symm
  have legal : ∀ s,LegalSymmetricWords.legalB (G s)=true := by
    intro s
    refine Fin.cases (hg0.symm ▸ hg) (fun j => ?_) s
    apply (LegalSymmetricWords.legalB_iff _).mpr
    exact ⟨(GraphAcceptance.structuralB_iff _).mpr (stageValid j.succ),(adjacent_unique j).2⟩
  have capG s := caps (G s) (hgv ▸ List.mem_ofFn.mpr ⟨s,rfl⟩)
  have lastIso : WeightedIso (G (Fin.last p.length)) h := by
    simpa only [hgl] using finishIso
  obtain ⟨D,cuts,hG,hr,ht,hl,hK,hV,hE,hcoord,htcoord,hcell⟩ :=
    sequence_word G reverse act legal h hh lastIso K V E hd capG
  have hne : ∀ s,(D.graph s).weighted_edges≠[] := by
    intro s
    rw [hG]
    exact (stageValid s).2.2.2.2
  obtain ⟨hland,hsource⟩ := actual_word_landing (boundedProtocol V E) D cuts zeroPoint
    hcoord htcoord hne hcell
  refine ⟨G,edge,D,cuts,⟨hg0,hgl,hgv,hge⟩,
    ⟨hG,hr,ht,hl.trans (congrArg Data.boundaries hg0),hK,hV,hE⟩,
    ⟨hcoord,htcoord⟩,hcell,hland,hsource,
    all_source_charts (boundedProtocol V E) D cuts hcoord htcoord hne hcell,
    iso_caps lastIso V E (capG (Fin.last p.length))⟩

/-- Existing fixed-g/fixed-h endpoint filter and rational capacity pin, applied
to the new earned ordinary Word. The target dictionary is h, not merely k.
The SAME actual packed point survives pinning and solves the actual query cell. -/
theorem every_bounded_span_path_query {g k h : Data} (p : SpanPath g k)
    (hg : LegalSymmetricWords.legalB g=true)
    (valid : ∀ v∈p.vertices,GraphAcceptance.Valid v)
    (hh : LegalSymmetricWords.legalB h=true) (finishIso : WeightedIso k h)
    (K V E : ℕ) (hd : p.length≤K)
    (caps : ∀ v∈p.vertices,(GraphAcceptance.nodes v).length≤V ∧ v.weighted_edges.length≤E) :
    ∃ C∈BoundedCoverageQuery.queryCodes g h K V E,
      ∃ y : Fin (dimension K E) → ℝ,
        (BoundedCoverageQuery.pin g h K E).evalReal y=y ∧
        Motzkin.RealSolution (BoundedCoverageQuery.pinnedDecode g h C) y := by
  obtain ⟨G,edge,D,cuts,hpath,hdata,hpresent,hcell,hland,hsource,hcharts,hcaps⟩ :=
    span_path_word p hg valid hh finishIso K V E hd caps
  obtain ⟨hg0,_,_,_⟩ := hpath
  obtain ⟨hG,hr,ht,hlabels,hK,hV,hE⟩ := hdata
  obtain ⟨hcoord,htcoord⟩ := hpresent
  obtain ⟨C,hC,htrace,hbank,hbase,hfeasible,hpull⟩ := hland
  have hzero : D.graph 0=g := (congrFun hG 0).trans hg0
  have hfits : BoundedCoverageQuery.EndpointFits g h C := by
    simpa only [hzero,ht] using BoundedCoverageQuery.trace_endpointFits D cuts C htrace
  let y := (packCoordinates D D.maxDepth D.maxEdges).evalReal (SourceFingerprintCells.realPoint zeroPoint)
  have hfixed : (BoundedCoverageQuery.pin g h D.maxDepth D.maxEdges).evalReal y=y := by
    simpa only [hzero,ht] using BoundedCoverageQuery.pin_actual_pack_fixed D D.maxDepth D.maxEdges
      hsource.1.2.2 zeroPoint hcoord htcoord
  have hquery : Motzkin.RealSolution (BoundedCoverageQuery.pinnedDecode g h C) y := by
    apply (BoundedCoverageQuery.pinned_decode_semantics g h C y).mpr
    rw [hfixed]
    exact hfeasible
  have hresult : ∃ C∈BoundedCoverageQuery.conditionedCodes g h D.labels D.maxDepth D.maxVertices D.maxEdges (BankID V E),
      ∃ y : Fin (dimension D.maxDepth D.maxEdges) → ℝ,
        (BoundedCoverageQuery.pin g h D.maxDepth D.maxEdges).evalReal y=y ∧
        Motzkin.RealSolution (BoundedCoverageQuery.pinnedDecode g h C) y :=
    ⟨C,(BoundedCoverageQuery.mem_conditionedCodes_iff g h C).mpr ⟨hC,hfits⟩,y,hfixed,hquery⟩
  erw [hlabels,hK,hV,hE] at hresult
  exact hresult

theorem every_bounded_span_path_query_cell {g k h : Data} (p : SpanPath g k)
    (hg : LegalSymmetricWords.legalB g=true)
    (valid : ∀ v∈p.vertices,GraphAcceptance.Valid v)
    (hh : LegalSymmetricWords.legalB h=true) (finishIso : WeightedIso k h)
    (K V E : ℕ) (hd : p.length≤K)
    (caps : ∀ v∈p.vertices,(GraphAcceptance.nodes v).length≤V ∧ v.weighted_edges.length≤E) :
    ∃ r∈BoundedCoverageQuery.queryCells g h K V E,
      ∃ y : Fin (dimension K E) → ℝ,Motzkin.RealSolution r.cell y := by
  obtain ⟨C,hC,y,_,hy⟩ := every_bounded_span_path_query p hg valid hh finishIso K V E hd caps
  exact ⟨BoundedCoverageQuery.pinnedRows g h C,Finset.mem_image.mpr ⟨C,hC,rfl⟩,y,hy⟩

/-- Zero-move physical control: any legal terminal-fixed weighted isomorphism
hits the EXISTING fixed-pair query even if g/h metadata or row order differ.
No literal equality g=h is assumed, and V/E remain independent when K=0. -/
theorem zero_depth_iso_query {g h : Data}
    (hg : LegalSymmetricWords.legalB g=true) (hh : LegalSymmetricWords.legalB h=true)
    (i : WeightedIso g h) (V E : ℕ)
    (caps : (GraphAcceptance.nodes g).length≤V ∧ g.weighted_edges.length≤E) :
    ∃ r∈BoundedCoverageQuery.queryCells g h 0 V E,
      ∃ y : Fin (dimension 0 E) → ℝ,Motzkin.RealSolution r.cell y := by
  refine every_bounded_span_path_query_cell (Quiver.Path.nil : SpanPath g g) hg ?_ hh i 0 V E (by exact le_rfl) ?_
  · intro v hv
    have hv : v=g := by simpa only [Quiver.Path.vertices_nil,List.mem_singleton] using hv
    simpa only [hv] using LegalSymmetricWords.legal_valid g hg
  · intro v hv
    have hv : v=g := by simpa only [Quiver.Path.vertices_nil,List.mem_singleton] using hv
    simpa only [hv] using caps

/-- Existing all-cell exact certificates now exclude the PHYSICAL span path
carrier with final target isomorphism. Each certificate checks encode of THAT
original query r.cell. No cell infeasibility is an input law or record field. -/
theorem checked_query_certificates_exclude_span_paths {g h : Data}
    (hg : LegalSymmetricWords.legalB g=true) (hh : LegalSymmetricWords.legalB h=true)
    (K V E : ℕ)
    (weights : ∀ r∈BoundedCoverageQuery.queryCells g h K V E,
      Motzkin.Multipliers r.weak r.strict r.equal)
    (checked : ∀ r (hr : r∈BoundedCoverageQuery.queryCells g h K V E),
      Certificate.MotzkinRecord.accepts (Certificate.MotzkinRecordEncoding.encode r.cell (weights r hr))=true) :
    ¬ ∃ (k : Data) (p : SpanPath g k),Nonempty (WeightedIso k h) ∧
      (∀ v∈p.vertices,GraphAcceptance.Valid v) ∧ p.length≤K ∧
      ∀ v∈p.vertices,(GraphAcceptance.nodes v).length≤V ∧ v.weighted_edges.length≤E := by
  rintro ⟨k,p,⟨finishIso⟩,valid,hd,caps⟩
  obtain ⟨r,hr,y,hy⟩ := every_bounded_span_path_query_cell p hg valid hh finishIso K V E hd caps
  exact Certificate.MotzkinRecordEncoding.accepted_excludes_original r.cell (weights r hr) (checked r hr) ⟨y,hy⟩

end SixBirdsQGGR.Moves.SpanWordCoverage
