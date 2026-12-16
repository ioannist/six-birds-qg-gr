import SixBirdsQGGR.Moves.BoundedCoverage

/-!
P4498 ORIGINAL T7.COVERAGE omitted-branch construction. SOURCE ONLY;
UNQUALIFIED until primary compiler/axiom/acceptance checks.

The filter below acts on the ACTUAL enriched finite census, inspecting the
six-family tag in its existing SchemaCode. It leaves every retained code
unchanged, including its occurrence/terminal dictionaries, branch/min choices,
retained masks, full-cut observations and rule tables. The inverse alphabet is
the existing capacity-free BankID V E. A finite six-tag checker is deliberately
conservative: acceptance earns full-family coverage; rejection alone is not a
path-existence theorem. The concrete admitted (1,2)->1 SERIES primitive explains
the omitted-series rejection by an actual lost ordered trace.

No endpoint non-connectivity, arbitrary-candidate realization, byte/runtime,
I.CERT, original 19-pair, fiber_008 regression or unrestricted P1 claim occurs.
Depth and EVERY-stage V/E caps are separate inputs throughout.
-/
noncomputable section
open scoped Classical
namespace SixBirdsQGGR.Moves.BoundedCoverageControls
open SixBirdsQGGR SourceGraphDecoding AffineWordCells FreshAffineSchema
open FixedInverseTemplates FiniteSymbolicWordCensus RuleBaseDecoder
open LegalPathWordPresentation BoundedCoverage
attribute [local instance] LegalPathWordPresentation.freshQuiver

abbrev Repertoire := Finset (Fin 6)

/-- Existing schema-family projection, without a replacement grammar. -/
def familyTag {labels : List String} {K V E : ℕ} {ID : Type*}
    (c : Syntax labels K V E ID) (j : Fin c.1.val) : Fin 6 :=
  ((c.2.2.2.2.1 j).1).1

def Keeps {labels : List String} {K V E : ℕ} {ID : Type*}
    (R : Repertoire) (c : Syntax labels K V E ID) : Prop :=
  ∀ j, familyTag c j ∈ R

/-- A filter, not a new census: no field of any retained enriched code changes. -/
def retainedCensus (R : Repertoire) (labels : List String) (K V E : ℕ)
    (ID : Type*) [Fintype ID] : Finset (Enriched labels K V E ID) :=
  (enrichedCensus labels K V E ID).filter (fun C => Keeps R C.1)

/-- The actual corrected capacity-free bounded protocol alphabet. -/
def branchBank (R : Repertoire) (labels : List String) (K V E : ℕ) :=
  retainedCensus R labels K V E (BankID V E)

def fullRepertoire : Repertoire := Finset.univ
def omitSeries : Repertoire := fullRepertoire.erase (BoundedInverseTemplateBank.encodeFamily .series)

/-- Executable finite-alphabet test. Its input is six tag bits, not coverage,
admission, a target law, or a proof-field/conjunct of those properties. -/
def familyCompleteB (R : Repertoire) : Bool := decide (∀ tag : Fin 6, tag ∈ R)

theorem familyCompleteB_iff (R : Repertoire) :
    familyCompleteB R = true ↔ R = fullRepertoire := by
  simp only [familyCompleteB,decide_eq_true_eq]
  constructor
  · intro h
    ext tag
    simp only [fullRepertoire,Finset.mem_univ,iff_true]
    exact h tag
  · intro h
    subst R
    exact fun _ => Finset.mem_univ _

theorem full_checker_accepts : familyCompleteB fullRepertoire = true :=
  (familyCompleteB_iff _).mpr rfl

theorem omitted_series_checker_rejects : familyCompleteB omitSeries = false := by
  decide +kernel

theorem retainedCensus_full (labels : List String) (K V E : ℕ)
    (ID : Type*) [Fintype ID] :
    retainedCensus fullRepertoire labels K V E ID = enrichedCensus labels K V E ID := by
  ext C
  simp only [retainedCensus,Finset.mem_filter,Keeps,fullRepertoire,Finset.mem_univ,
    implies_true,and_true]

theorem branchBank_full (labels : List String) (K V E : ℕ) :
    branchBank fullRepertoire labels K V E = codeBank labels K V E :=
  retainedCensus_full labels K V E (BankID V E)

/-- Acceptance of the independent finite tag check earns the original full
path endpoint AND actual feasible extracted-code membership in this filter.
The endpoint retains all-real affine/chart and terminal-fixed readouts. -/
theorem checker_acceptance_earns_coverage (R : Repertoire)
    (hR : familyCompleteB R = true) {g h : Data} (p : FreshPath g h)
    (hg : LegalSymmetricWords.legalB g = true) (K V E : ℕ) (hd : p.length ≤ K)
    (caps : ∀ v ∈ p.vertices,
      (GraphAcceptance.nodes v).length ≤ V ∧ v.weighted_edges.length ≤ E) :
    PathLanding p K V E ∧
    ∃ C ∈ branchBank R g.boundaries K V E,
      ∃ y : Fin (SymbolicBaseCell.dimension K E) → ℝ, Motzkin.RealSolution C.decode y := by
  have hr : R = fullRepertoire := (familyCompleteB_iff R).mp hR
  subst R
  refine ⟨bounded_fresh_path_coverage p hg K V E hd caps,?_⟩
  rw [branchBank_full]
  exact every_legal_path_hits_bank p hg K V E hd caps

theorem schemaFamily_of_series_move {g : Data} (s : Schema g) (z : String)
    (hm : s.move = .series z) : schemaFamily s = .series := by
  cases s <;> dsimp only [Schema.move] at hm <;> try (solve | cases hm)
  rfl

/-- Exact ordered-source trace loss: EVERY actual enriched representation of
this same Word/selected cuts is removed. Alternative endpoint paths are allowed.
Selectors/admission are not inputs here: IsTrace is the established source trace
relation, and a concrete admitted instance is constructed below. -/
theorem omitted_series_loses_trace {N depth K V E : ℕ} {ID : Type*} [Fintype ID]
    (D : BoundedWordCells.Word N depth (Option ID)) (cuts : UniformWordCells.Patterns D)
    (j : Fin depth) (z : String) (hm : (D.step j).raw.schema.move = .series z)
    (C : Enriched D.labels K V E ID) (ht : IsTrace D cuts C.1) :
    C ∉ retainedCensus omitSeries D.labels K V E ID := by
  intro hc
  have hk := (Finset.mem_filter.mp hc).2
  rcases ht with ⟨hd,hshape,hcaps,hsel,htarget,hcode⟩
  rw [hcode] at hk
  have hj := hk j
  change BoundedInverseTemplateBank.encodeFamily (schemaFamily (D.step j).raw.schema) ∈ omitSeries at hj
  rw [schemaFamily_of_series_move _ z hm] at hj
  change (0 : Fin 6) ∈ Finset.univ.erase 0 at hj
  exact (Finset.mem_erase.mp hj).1 rfl

/-- Imported accepted source computations and admission, transferred along the
literal SERIES dispatcher equality. No supplied admission or target-law field. -/
def tinyPrimitive : FreshEquivariantGenerators.Primitive
    LegalSymmetricWords.tinySeriesSource LegalSymmetricWords.tinySeriesTarget :=
  { move := .series "m"
    choice := by
      exact ((GraphAcceptance.admitB_iff LegalSymmetricWords.tinySeriesSource
        LegalSymmetricWords.tinySeriesTarget (GraphAcceptance.analyze LegalSymmetricWords.tinySeriesSource)
        (.series "m")).mp LegalSymmetricWords.tinySeries_admitted).2.2.1
    executed := by
      exact ((GraphAcceptance.admitB_iff LegalSymmetricWords.tinySeriesSource
        LegalSymmetricWords.tinySeriesTarget (GraphAcceptance.analyze LegalSymmetricWords.tinySeriesSource)
        (.series "m")).mp LegalSymmetricWords.tinySeries_admitted).2.2.2.1
    accepted := by
      have h := (GraphAcceptance.admitB_iff LegalSymmetricWords.tinySeriesSource
        LegalSymmetricWords.tinySeriesTarget (GraphAcceptance.analyze LegalSymmetricWords.tinySeriesSource)
        (.series "m")).mp LegalSymmetricWords.tinySeries_admitted
      dsimp only [FreshEquivariantGenerators.semanticGuardB]
      rw [Bool.and_eq_true,Bool.and_eq_true,GraphAcceptance.structuralB_iff,GraphAcceptance.structuralB_iff]
      exact ⟨⟨h.1,h.2.1⟩,h.2.2.2.2⟩ }

theorem tinyPrimitive_admitted : FreshEquivariantGenerators.admitB
    LegalSymmetricWords.tinySeriesSource tinyPrimitive.move
    LegalSymmetricWords.tinySeriesTarget = true := tinyPrimitive.admission

theorem tiny_distinct_capacity_control :
    LegalSymmetricWords.tinySeriesSource.weighted_edges.map (fun r => r.weight) = [1,2] ∧
    LegalSymmetricWords.tinySeriesTarget.weighted_edges.map (fun r => r.weight) = [1] :=
  ⟨rfl,rfl⟩

def tinyPath : FreshPath LegalSymmetricWords.tinySeriesSource LegalSymmetricWords.tinySeriesTarget :=
  Quiver.Path.cons Quiver.Path.nil (Sum.inl tinyPrimitive)

theorem tinyPath_length : tinyPath.length = 1 := rfl

theorem tinyPath_vertices : tinyPath.vertices =
    [LegalSymmetricWords.tinySeriesSource,LegalSymmetricWords.tinySeriesTarget] := rfl

theorem tinyPath_letters : pathLetters tinyPath =
    [(⟨LegalSymmetricWords.tinySeriesSource,LegalSymmetricWords.tinySeriesTarget,
      Sum.inl tinyPrimitive⟩ : EdgeCode Data)] := rfl

def tinyStages : Fin 2 → Data :=
  ![LegalSymmetricWords.tinySeriesSource,LegalSymmetricWords.tinySeriesTarget]

def tinyAct (j : Fin 1) : FreshEquivariantGenerators.Primitive
    (tinyStages (BoundedWordCells.forwardSource (fun _ : Fin 1 => false) j))
    (tinyStages (BoundedWordCells.forwardTarget (fun _ : Fin 1 => false) j)) := by
  have hj : j = 0 := Fin.ext (by omega)
  subst j
  exact tinyPrimitive

theorem tinyAct_move (j : Fin 1) : (tinyAct j).move = .series "m" := by
  fin_cases j
  rfl

theorem tinyStages_caps (s : Fin 2) :
    (GraphAcceptance.nodes (tinyStages s)).length ≤ 3 ∧
    (tinyStages s).weighted_edges.length ≤ 2 := by
  fin_cases s
  · change (GraphAcceptance.nodes LegalSymmetricWords.tinySeriesSource).length ≤ 3 ∧ _
    rw [LegalSymmetricWords.TinySeriesProof.source_nodes]
    decide +kernel
  · change (GraphAcceptance.nodes LegalSymmetricWords.tinySeriesTarget).length ≤ 3 ∧ _
    rw [LegalSymmetricWords.TinySeriesProof.target_nodes]
    decide +kernel

theorem tinyPath_caps : ∀ v ∈ tinyPath.vertices,
    (GraphAcceptance.nodes v).length ≤ 3 ∧ v.weighted_edges.length ≤ 2 := by
  intro v hv
  rw [tinyPath_vertices] at hv
  rcases List.mem_cons.mp hv with h | h
  · subst v
    exact tinyStages_caps 0
  · have he := List.mem_singleton.mp h
    subst v
    exact tinyStages_caps 1

/-- Full repertoire positive control on the ACTUAL FreshPath carrier. -/
theorem tiny_full_repertoire_coverage :
    PathLanding tinyPath 1 3 2 ∧
    ∃ C ∈ branchBank fullRepertoire LegalSymmetricWords.tinySeriesSource.boundaries 1 3 2,
      ∃ y : Fin (SymbolicBaseCell.dimension 1 2) → ℝ, Motzkin.RealSolution C.decode y :=
  checker_acceptance_earns_coverage fullRepertoire full_checker_accepts tinyPath
    (primitive_legal tinyPrimitive).1 1 3 2 (by simp only [tinyPath_length,le_refl]) tinyPath_caps

/-- Concrete same-letter/source trace control. The ordinary source Word and
all source laws are EARNED by sequence_word/actual_word_landing on the one actual
primitive above, in the fixed BankID 3 2 protocol. Each of the two chronological
stages has its independent V=3/E=2 bounds, and depth is separately K=1.
Every enriched representation of this trace is lost after SERIES deletion.
The source point remains feasible in the unfiltered bank. -/
theorem tiny_omitted_series_control (V E : ℕ) (hv : 3 ≤ V) (he : 2 ≤ E) :
    ∃ (D : BoundedWordCells.Word 0 1 (Option (BankID V E)))
      (cuts : UniformWordCells.Patterns D),
      D.graph = tinyStages ∧ D.reverse = (fun _ => false) ∧
      D.target = LegalSymmetricWords.tinySeriesTarget ∧
      D.maxDepth = 1 ∧ D.maxVertices = V ∧ D.maxEdges = E ∧
      (D.step 0).raw.schema.move = .series "m" ∧
      WordLanding (boundedProtocol V E) D cuts zeroPoint ∧
      ActualSource D ∧
      (∃ C ∈ enrichedCensus D.labels D.maxDepth D.maxVertices D.maxEdges (BankID V E),
        IsTrace D cuts C.1 ∧
        (∃ y : Fin (SymbolicBaseCell.dimension D.maxDepth D.maxEdges) → ℝ,
          Motzkin.RealSolution C.decode y) ∧
        C ∉ retainedCensus omitSeries D.labels D.maxDepth D.maxVertices D.maxEdges (BankID V E)) ∧
      ∀ C : Enriched D.labels D.maxDepth D.maxVertices D.maxEdges (BankID V E),
        IsTrace D cuts C.1 →
        C ∉ retainedCensus omitSeries D.labels D.maxDepth D.maxVertices D.maxEdges (BankID V E) := by
  obtain ⟨D,cuts,hG,hr,ht,hK,hV,hE,hcoord,htcoord,hm,hcell⟩ :=
    sequence_word tinyStages (fun _ => false) tinyAct (boundedProtocol V E)
      (primitive_legal tinyPrimitive).1 1 V E (by decide)
      (fun s => ⟨(tinyStages_caps s).1.trans hv,(tinyStages_caps s).2.trans he⟩)
      (by intro j hj; cases hj)
  have ht' : D.target = LegalSymmetricWords.tinySeriesTarget := ht
  have hne : ∀ s, (D.graph s).weighted_edges ≠ [] := by
    intro s
    rw [hG]
    fin_cases s <;> decide +kernel
  have hm0 : (D.step 0).raw.schema.move = .series "m" := (hm 0).trans (tinyAct_move 0)
  obtain ⟨hland,hsource⟩ := actual_word_landing (boundedProtocol V E) D cuts zeroPoint
    hcoord htcoord hne hcell
  refine ⟨D,cuts,hG,hr,ht',hK,hV,hE,hm0,hland,hsource,?_,
    fun C hc => omitted_series_loses_trace D cuts 0 "m" hm0 C hc⟩
  obtain ⟨C,hC,htrace,_,_,hfeasible,_⟩ := hland
  exact ⟨C,hC,htrace,⟨_,hfeasible⟩,
    omitted_series_loses_trace D cuts 0 "m" hm0 C htrace⟩

end SixBirdsQGGR.Moves.BoundedCoverageControls
