import SixBirdsQGGR.Moves.SpanWordCoverage
import SixBirdsQGGR.Moves.EndpointCodeCertificates
import SixBirdsQGGR.Moves.PhysicalBoundedDecision

/-!
P4546 ORIGINAL T7.RUNS depth0 / T7.DECISION certificate applicability.
SOURCE ONLY / UNQUALIFIED pending root compiler, dependency and axiom checks.

This connects the existing physical SpanPath/terminal-WeightedIso source return
to P4527's endpoint-recomputed K0 census. It certifies EVERY retained original
pinned row package. The filtered image is NOT identified with raw queryCells,
and no conversion to raw-family AllCellMultipliers is asserted. The adapter at
the end keeps the existing four tags and meanings while allowing the newly
proved complete zero-tier family as a second bounded-negative evidence form.
No path/coverage/no-path law is an evidence-record field.

Both endpoint legalities, actual chronological ordinary validity and independent
EVERY-stage V/E caps remain in the physical source domain. K=0 is never used as
a size cap. Exact rational certificates exclude solutions over REALS for the
SAME original pinnedRows.cell. Zero-dimensional and empty families are retained.
No positive-depth realization, full census execution, pair run, byte/CPython,
global P1 separation or manuscript claim occurs.
-/
noncomputable section
open scoped Classical
namespace SixBirdsQGGR.Moves.ZeroPhysicalCertificates
open SixBirdsQGGR SourceGraphDecoding TerminalFixedWeightedKey
open AffineWordCells SymbolicBaseCell FiniteSymbolicWordCensus RuleBaseDecoder
open LegalPathWordPresentation BoundedCoverage BoundedCoverageQuery
open EndpointCodeCertificates
attribute [local instance 2000] SpanWordCoverage.spanQuiver
universe u

/-- The actual physical K0 source return into P4527's complete retained code
family. The chronological last representative may differ from requested h in
metadata, naming or ordering; only the actual final WeightedIso is consumed.
Every source shape/selector/endpoint-filter law below is EARNED, not an input. -/
theorem every_zero_span_path_filtered_query {g k h : Data}
    (p : SpanWordCoverage.SpanPath g k)
    (hg : LegalSymmetricWords.legalB g = true)
    (valid : ∀ v ∈ p.vertices, GraphAcceptance.Valid v)
    (hh : LegalSymmetricWords.legalB h = true) (finishIso : WeightedIso k h)
    (V E : ℕ) (hd : p.length ≤ 0)
    (caps : ∀ v ∈ p.vertices,
      (GraphAcceptance.nodes v).length ≤ V ∧ v.weighted_edges.length ≤ E) :
    ∃ C ∈ zeroQueryCodes g h V E,
      ∃ y : Fin (dimension 0 E) → ℝ, Motzkin.RealSolution (pinnedDecode g h C) y := by
  have hlen : p.length = 0 := Nat.eq_zero_of_le_zero hd
  have hends : g = k := Quiver.Path.eq_of_length_zero p hlen
  subst k
  have hp : p = Quiver.Path.nil := Quiver.Path.eq_nil_of_length_zero p hlen
  subst p
  obtain ⟨G,edge,D,cuts,hpath,hdata,hpresent,hcell,hland,hsource,hcharts,hcaps⟩ :=
    SpanWordCoverage.span_path_word (Quiver.Path.nil : SpanWordCoverage.SpanPath g g)
      hg valid hh finishIso 0 V E (Nat.le_refl 0) caps
  obtain ⟨hg0,_,_,_⟩ := hpath
  obtain ⟨hG,hr,ht,hlabels,hK,hV,hE⟩ := hdata
  obtain ⟨hcoord,htcoord⟩ := hpresent
  have hzero : D.graph 0 = g := (congrFun hG 0).trans hg0
  have hshape : ∀ s, (D.graph s).boundaries = D.labels ∧ TerminalValid (D.graph s) :=
    fun s => ⟨(hsource.1.1 s).1,(hsource.1.1 s).2.1⟩
  have hbound : ∀ s, (GraphAcceptance.nodes (D.graph s)).length ≤ V ∧
      (D.graph s).weighted_edges.length ≤ E := by
    intro s
    simpa only [hV,hE] using hsource.2.2.2.2.1 s
  have hselectors : ∀ j, (D.step j).raw.schema.Selectors := fun j => Fin.elim0 j
  have hnormal : BoundedWordCells.NormalShape D.target := hsource.1.2.1
  have hne : (D.graph 0).weighted_edges ≠ [] := by
    rw [hzero]
    exact (LegalSymmetricWords.legal_valid g hg).2.2.2.2
  have hresult := zero_source_hits_filtered_query D cuts hshape hbound hselectors
    hnormal.1 hnormal hne zeroPoint hcoord htcoord hcell
  let P (a b : Data) : Prop := ∃ C ∈ zeroQueryCodes a b V E,
    ∃ y : Fin (dimension 0 E) → ℝ, Motzkin.RealSolution (pinnedDecode a b C) y
  have hs : P (D.graph 0) D.target := hresult
  have heq₁ : P (D.graph 0) D.target = P g D.target :=
    congrArg (fun a => P a D.target) hzero
  have heq₂ : P g D.target = P g h := congrArg (P g) ht
  exact (heq₁.trans heq₂).mp hs

/-- Complete retained CELL family: the image of EVERY retained enriched code,
without replacing or modifying any original pinned decoded row package. -/
def zeroQueryCells (g h : Data) (V E : ℕ) :=
  (zeroQueryCodes g h V E).image (pinnedRows g h)

abbrev ZeroCell (g h : Data) (V E : ℕ) := ↥(zeroQueryCells g h V E)

theorem every_zero_span_path_filtered_cell {g k h : Data}
    (p : SpanWordCoverage.SpanPath g k)
    (hg : LegalSymmetricWords.legalB g = true)
    (valid : ∀ v ∈ p.vertices, GraphAcceptance.Valid v)
    (hh : LegalSymmetricWords.legalB h = true) (finishIso : WeightedIso k h)
    (V E : ℕ) (hd : p.length ≤ 0)
    (caps : ∀ v ∈ p.vertices,
      (GraphAcceptance.nodes v).length ≤ V ∧ v.weighted_edges.length ≤ E) :
    ∃ r ∈ zeroQueryCells g h V E,
      ∃ y : Fin (dimension 0 E) → ℝ, Motzkin.RealSolution r.cell y := by
  obtain ⟨C,hC,y,hy⟩ := every_zero_span_path_filtered_query p hg valid hh finishIso V E hd caps
  exact ⟨pinnedRows g h C,Finset.mem_image.mpr ⟨C,hC,rfl⟩,y,hy⟩

/-- Data only: rational multipliers for EVERY member of the complete retained
cell image. There is no feasibility, no-path, coverage or soundness field. -/
structure AllZeroCellMultipliers (g h : Data) (V E : ℕ) where
  weights : (r : ZeroCell g h V E) → Motzkin.Multipliers r.val.weak r.val.strict r.val.equal

def zeroCellsCheck {g h : Data} {V E : ℕ} (B : AllZeroCellMultipliers g h V E) : Bool :=
  (Finset.univ : Finset (ZeroCell g h V E)).toList.all (fun r =>
    Certificate.MotzkinRecord.accepts
      (Certificate.MotzkinRecordEncoding.encode r.val.cell (B.weights r)))

theorem zeroCellsCheck_iff {g h : Data} {V E : ℕ} (B : AllZeroCellMultipliers g h V E) :
    zeroCellsCheck B = true ↔ ∀ r : ZeroCell g h V E,
      Certificate.MotzkinRecord.accepts
        (Certificate.MotzkinRecordEncoding.encode r.val.cell (B.weights r)) = true := by
  simp [zeroCellsCheck,List.all_eq_true]

/-- Physical bounded exclusion from certificates for EVERY retained cell.
The independent legal/valid/cap domain and exact P4530 bounded meaning remain
unchanged. Raw-family completeness is not inferred from filtered membership. -/
theorem checked_zero_bounded_separation {g h : Data}
    (hg : LegalSymmetricWords.legalB g = true) (hh : LegalSymmetricWords.legalB h = true)
    (V E : ℕ) (B : AllZeroCellMultipliers g h V E) (hc : zeroCellsCheck B = true) :
    PhysicalBoundedDecision.BoundedSeparation g h 0 V E := by
  rintro ⟨k,p,⟨finishIso⟩,valid,hd,caps⟩
  obtain ⟨r,hr,y,hy⟩ := every_zero_span_path_filtered_cell p hg valid hh finishIso V E hd caps
  exact Certificate.MotzkinRecordEncoding.accepted_excludes_original r.cell
    (B.weights ⟨r,hr⟩) ((zeroCellsCheck_iff B).mp hc ⟨r,hr⟩) ⟨y,hy⟩

private theorem retained_cell_certificate (g h : Data) (V E : ℕ)
    (hiso : weightedIsoB g h = false) (r : ZeroCell g h V E) :
    ∃ W : Motzkin.Multipliers r.val.weak r.val.strict r.val.equal,
      Certificate.MotzkinRecord.accepts
        (Certificate.MotzkinRecordEncoding.encode r.val.cell W) = true := by
  rcases r with ⟨r,hr⟩
  change r ∈ (zeroQueryCodes g h V E).image (pinnedRows g h) at hr
  obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨i,hz,hn,hcheck,hencoded,hreal⟩ := zero_query_exact_certificates g h V E hiso C hC
  exact ⟨equalityWeights (pinnedRows g h C).cell i,hencoded⟩

/-- Constructed rational DATA on every original retained cell. Finite choice
selects P4527's earned one-row signed multiplier, never a supplied no-path law.
This is a mathematical data construction; native full-census execution is not
claimed by a noncomputable definition. -/
def nonisoMultipliers (g h : Data) (V E : ℕ) (hiso : weightedIsoB g h = false) :
    AllZeroCellMultipliers g h V E :=
  ⟨fun r => Classical.choose (retained_cell_certificate g h V E hiso r)⟩

theorem nonisoMultipliers_checked (g h : Data) (V E : ℕ) (hiso : weightedIsoB g h = false) :
    zeroCellsCheck (nonisoMultipliers g h V E hiso) = true := by
  apply (zeroCellsCheck_iff _).mpr
  intro r
  exact Classical.choose_spec (retained_cell_certificate g h V E hiso r)

theorem noniso_zero_physical_separation {g h : Data}
    (hg : LegalSymmetricWords.legalB g = true) (hh : LegalSymmetricWords.legalB h = true)
    (V E : ℕ) (hiso : weightedIsoB g h = false) :
    PhysicalBoundedDecision.BoundedSeparation g h 0 V E :=
  checked_zero_bounded_separation hg hh V E (nonisoMultipliers g h V E hiso)
    (nonisoMultipliers_checked g h V E hiso)

/-- The zero-depth legal isomorphism case survives the NEW filtered family,
including changed metadata, relabelled nonterminals and permuted rows/tuples.
No literal five-field Data equality is imposed. -/
theorem zero_iso_filtered_positive {g h : Data}
    (hg : LegalSymmetricWords.legalB g = true) (hh : LegalSymmetricWords.legalB h = true)
    (i : WeightedIso g h) (V E : ℕ)
    (caps : (GraphAcceptance.nodes g).length ≤ V ∧ g.weighted_edges.length ≤ E) :
    ∃ r ∈ zeroQueryCells g h V E,
      ∃ y : Fin (dimension 0 E) → ℝ, Motzkin.RealSolution r.cell y := by
  apply every_zero_span_path_filtered_cell (Quiver.Path.nil : SpanWordCoverage.SpanPath g g)
    hg ?_ hh i V E (Nat.le_refl 0) ?_
  · intro v hv
    have he : v = g := by simpa only [Quiver.Path.vertices_nil,List.mem_singleton] using hv
    simpa only [he] using LegalSymmetricWords.legal_valid g hg
  · intro v hv
    have he : v = g := by simpa only [Quiver.Path.vertices_nil,List.mem_singleton] using hv
    simpa only [he] using caps

theorem zero_iso_rejects_all_negative {g h : Data}
    (hg : LegalSymmetricWords.legalB g = true) (hh : LegalSymmetricWords.legalB h = true)
    (i : WeightedIso g h) (V E : ℕ)
    (caps : (GraphAcceptance.nodes g).length ≤ V ∧ g.weighted_edges.length ≤ E)
    (B : AllZeroCellMultipliers g h V E) : zeroCellsCheck B = false := by
  cases hc : zeroCellsCheck B
  · rfl
  · obtain ⟨r,hr,y,hy⟩ := zero_iso_filtered_positive hg hh i V E caps
    exact False.elim (Certificate.MotzkinRecordEncoding.accepted_excludes_original r.cell
      (B.weights ⟨r,hr⟩) ((zeroCellsCheck_iff B).mp hc ⟨r,hr⟩) ⟨y,hy⟩)

/-- The existing CONNECT evidence form still accepts the legal physical
zero-isomorphism case within the SAME independent V/E caps. -/
theorem zero_iso_connect_checked {g h : Data}
    (hg : LegalSymmetricWords.legalB g = true) (hh : LegalSymmetricWords.legalB h = true)
    (i : WeightedIso g h) (V E : ℕ)
    (caps : (GraphAcceptance.nodes g).length ≤ V ∧ g.weighted_edges.length ≤ E) :
    PhysicalPathChecker.boundedCheck g h ⟨[]⟩ 0 V E = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨(PhysicalPathChecker.nil_check_iff g h).mpr ⟨hg,hh,⟨i⟩⟩,?_⟩
  apply (PhysicalPathChecker.boundsCheck_iff g ⟨[]⟩ 0 V E).mpr
  refine ⟨Nat.le_refl 0,?_⟩
  intro v hv
  have he : v = g := by
    change v ∈ ([g] : List Data) at hv
    exact List.mem_singleton.mp hv
  simpa only [he] using caps

/-- Checked negative evidence stores only endpoint legalities, actual rational
multiplier DATA and the finite checker result. Completeness and physical
exclusion are theorems above, never input fields. -/
structure ZeroNegativeEvidence (g h : Data) (V E : ℕ) where
  initialLegal : LegalSymmetricWords.legalB g = true
  targetLegal : LegalSymmetricWords.legalB h = true
  multipliers : AllZeroCellMultipliers g h V E
  checked : zeroCellsCheck multipliers = true

def nonisoEvidence {g h : Data}
    (hg : LegalSymmetricWords.legalB g = true) (hh : LegalSymmetricWords.legalB h = true)
    (V E : ℕ) (hiso : weightedIsoB g h = false) : ZeroNegativeEvidence g h V E :=
  ⟨hg,hh,nonisoMultipliers g h V E hiso,nonisoMultipliers_checked g h V E hiso⟩

/-- Concrete integration interface. The P4530 Decision constructor requiring
RAW AllCellMultipliers remains unchanged; filtered evidence is represented
explicitly instead of pretending it inhabits that constructor. Both branches
use the SAME four Tag values and the SAME original per-status meanings. -/
inductive IntegratedDecision (g h : Data) : Type (u+1) where
  | existing (decision : PhysicalBoundedDecision.Decision.{u} g h)
  | zeroNegative (V E : ℕ) (evidence : ZeroNegativeEvidence g h V E)

def IntegratedDecision.tag {g h : Data} : IntegratedDecision g h → PhysicalBoundedDecision.Tag
  | .existing d => d.tag
  | .zeroNegative _ _ _ => .SEPARATE_WITHIN_BOUNDS

def IntegratedSound {g h : Data} : IntegratedDecision g h → Prop
  | .existing d => PhysicalBoundedDecision.Sound d
  | .zeroNegative V E _ => PhysicalBoundedDecision.BoundedSeparation g h 0 V E

theorem integrated_sound {g h : Data} (d : IntegratedDecision g h) : IntegratedSound d := by
  cases d with
  | existing d => exact PhysicalBoundedDecision.sound d
  | zeroNegative V E evidence =>
    exact checked_zero_bounded_separation evidence.initialLegal evidence.targetLegal V E
      evidence.multipliers evidence.checked

def nonisoDecision {g h : Data}
    (hg : LegalSymmetricWords.legalB g = true) (hh : LegalSymmetricWords.legalB h = true)
    (V E : ℕ) (hiso : weightedIsoB g h = false) : IntegratedDecision g h :=
  .zeroNegative V E (nonisoEvidence hg hh V E hiso)

end SixBirdsQGGR.Moves.ZeroPhysicalCertificates
