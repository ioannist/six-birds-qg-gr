import SixBirdsQGGR.Moves.RealSignatureCells
import SixBirdsQGGR.Moves.SourceFingerprintCells

/-!
P4276 SOURCE ONLY. Actual zeroColumnB/inseparableB dictionaries at the ORIGINAL
cast source point. The chosen full-cut pattern is arbitrary data, not copied
from the source selector. Uniqueness proves source selectedCut = chosen.
The source's strict String ordering is retained in the inseparable block.
-/
noncomputable section
open scoped Classical

namespace SixBirdsQGGR.Moves.SourceSignatureCells
open SixBirdsQGGR
open SixBirdsQGGR.Moves SourceGraphDecoding AffineWordCells TemplateSizeCaps
open SourceFingerprintCells RealSignatureCells

def query (g : Data) (labels : List String)
    (i : Fin (properLabels labels).length) : Finset (Vertex g) :=
  GraphAcceptance.region g ((properLabels labels).get i)

abbrev SourcePattern (g : Data) (labels : List String) := Pattern (boundary g) (query g labels)

/-- Query completeness for the exact source protocol is earned by List.get.
No reduced region family or reference query is introduced. -/
theorem proper_query_coverage (g : Data) (labels : List String) (hl : g.boundaries = labels)
    (R : List String) :
    R ∈ GraphAcceptance.regions g ↔ ∃ i : Fin (properLabels labels).length,
      (properLabels labels).get i = R := by
  rw [regions_eq_proper g labels hl]
  exact List.mem_iff_get

def SourceNativeAgree (g : Data) (c : Fin g.weighted_edges.length → ℝ)
    (u v : Vertex g) : Prop :=
  ∀ R ∈ GraphAcceptance.regions g,
    ∀ s : CutGraph.Cut (boundary g) (GraphAcceptance.region g R),
      DeltaStar.IsMinimum (graph g) c s → s.val u = s.val v

/-- Arbitrary REAL capacities, all original declared proper source queries. -/
theorem indexed_iff_sourceNative (g : Data) (labels : List String)
    (hl : g.boundaries = labels) (c : Fin g.weighted_edges.length → ℝ) (u v : Vertex g) :
    NativeAgree (graph g) (boundary g) (query g labels) c u v ↔ SourceNativeAgree g c u v := by
  constructor
  · intro hn R hR s hs
    obtain ⟨i,hi⟩ := (proper_query_coverage g labels hl R).mp hR
    subst R
    exact hn i s hs
  · intro hn i s hs
    exact hn _ ((proper_query_coverage g labels hl _).mpr ⟨i,rfl⟩) s hs

/-- The actual positive/full-unique source data earns an enumerated pattern;
it is not supplied as a carrier completeness field. -/
theorem source_pattern_exists (g : Data) (labels : List String)
    (hl : g.boundaries = labels) (hp : Positive g)
    (hu : GraphAcceptance.uniqueB (GraphAcceptance.analyze g) = true) :
    ∃ p ∈ patterns (boundary g) (query g labels),
      Motzkin.RealSolution (ActiveCutCells.cell (graph g) (boundary g) (query g labels) p)
        (capacity g) := by
  apply (exists_pattern_chamber_iff (graph g) (boundary g) (query g labels) (capacity g)).mpr
  refine ⟨SourceGraphDecoding.capacity_positive g hp,?_⟩
  intro i
  exact (GraphAcceptance.uniqueB_iff g).mp hu ((properLabels labels).get i)
    ((proper_query_coverage g labels hl _).mpr ⟨i,rfl⟩)

section Coordinates
variable {g : Data} {labels : List String} {N : ℕ}
variable (hl : g.boundaries = labels) (p : SourcePattern g labels)
variable (F : Affine N g.weighted_edges.length) (q : Fin N → ℚ)
variable (hcoord : F.evalReal (realPoint q) = capacity g)

include hcoord in
/-- This is the equality of original FULL assignments. Endpoint-side equality
is extracted only after this uniqueness theorem has identified the selector. -/
theorem source_selected_eq
    (hc : Motzkin.RealSolution (ActiveCutCells.cell (graph g) (boundary g) (query g labels) p)
      (F.evalReal (realPoint q))) (i : Fin (properLabels labels).length) :
    GraphAcceptance.selectedCut g ((properLabels labels).get i) = p i := by
  apply chamber_minimum_eq (graph g) (boundary g) (query g labels) p
    (F.evalReal (realPoint q)) hc i
  rw [hcoord]
  exact GraphAcceptance.selectedCut_minimum g _

include hl hcoord in
theorem patternAgree_iff_sourceSignature
    (hc : Motzkin.RealSolution (ActiveCutCells.cell (graph g) (boundary g) (query g labels) p)
      (F.evalReal (realPoint q))) (u v : Vertex g) :
    PatternAgree p u v ↔ FreshEquivariantGenerators.SignatureAgree g u.val v.val := by
  constructor
  · intro hp R hR
    obtain ⟨i,hi⟩ := (proper_query_coverage g labels hl R).mp hR
    rw [← hi]
    change (GraphAcceptance.selectedCut g ((properLabels labels).get i)).val u =
      (GraphAcceptance.selectedCut g ((properLabels labels).get i)).val v
    rw [source_selected_eq p F q hcoord hc i]
    exact hp i
  · intro hs i
    have hb := hs ((properLabels labels).get i)
      ((proper_query_coverage g labels hl _).mpr ⟨i,rfl⟩)
    change (GraphAcceptance.selectedCut g ((properLabels labels).get i)).val u =
      (GraphAcceptance.selectedCut g ((properLabels labels).get i)).val v at hb
    rw [source_selected_eq p F q hcoord hc i] at hb
    exact hb

include hl hcoord in
theorem zeroColumnB_iff_pattern
    (hc : Motzkin.RealSolution (ActiveCutCells.cell (graph g) (boundary g) (query g labels) p)
      (F.evalReal (realPoint q))) (row : Row) (u v : Vertex g)
    (hu : u.val = row.left) (hv : v.val = row.right) :
    GraphAcceptance.zeroColumnB g row = true ↔ PatternAgree p u v := by
  rw [FreshEquivariantGenerators.zeroColumnB_iff,
    ← hu,← hv,← patternAgree_iff_sourceSignature hl p F q hcoord hc u v]

include hl hcoord in
/-- The source endpoints are not implicitly present: this wrapper constructs
the two native vertices from an actual source row occurrence. -/
theorem row_zeroColumnB_iff_pattern
    (hc : Motzkin.RealSolution (ActiveCutCells.cell (graph g) (boundary g) (query g labels) p)
      (F.evalReal (realPoint q))) (row : Row) (hrow : row ∈ g.weighted_edges) :
    GraphAcceptance.zeroColumnB g row = true ↔
      PatternAgree p
        ⟨row.left,(TerminalFixedWeightedKey.row_endpoint_mem g row hrow).1⟩
        ⟨row.right,(TerminalFixedWeightedKey.row_endpoint_mem g row hrow).2⟩ :=
  zeroColumnB_iff_pattern hl p F q hcoord hc row _ _ rfl rfl

theorem source_inseparable_shape (u v : Vertex g) (huv : u.val < v.val) :
    InseparableShape (boundary g) u v ↔
      u.val ∉ GraphAcceptance.terminalNodes g ∧ v.val ∉ GraphAcceptance.terminalNodes g := by
  constructor
  · rintro ⟨_,hu,hv⟩
    exact ⟨fun h => hu ((GraphAcceptance.boundary_mem g u).mpr h),
      fun h => hv ((GraphAcceptance.boundary_mem g v).mpr h)⟩
  · rintro ⟨hu,hv⟩
    refine ⟨?_,fun h => hu ((GraphAcceptance.boundary_mem g u).mp h),
      fun h => hv ((GraphAcceptance.boundary_mem g v).mp h)⟩
    intro he
    have he' : u.val = v.val := congrArg Subtype.val he
    exact (ne_of_lt huv) he'

include hl hcoord in
/-- Exact source condition includes strict ordering, support (earned by the
Vertex carrier), both nonterminal tests and every proper-query side signature. -/
theorem inseparableB_iff_pattern
    (hc : Motzkin.RealSolution (ActiveCutCells.cell (graph g) (boundary g) (query g labels) p)
      (F.evalReal (realPoint q))) (u v : Vertex g) :
    GraphAcceptance.inseparableB g u.val v.val = true ↔
      u.val < v.val ∧ InseparableShape (boundary g) u v ∧ PatternAgree p u v := by
  rw [FreshEquivariantGenerators.inseparableB_iff]
  constructor
  · rintro ⟨huv,_,_,hu,hv,hs⟩
    exact ⟨huv,(source_inseparable_shape u v huv).mpr ⟨hu,hv⟩,
      (patternAgree_iff_sourceSignature hl p F q hcoord hc u v).mpr hs⟩
  · rintro ⟨huv,hshape,hp⟩
    obtain ⟨hu,hv⟩ := (source_inseparable_shape u v huv).mp hshape
    exact ⟨huv,u.property,v.property,hu,hv,
      (patternAgree_iff_sourceSignature hl p F q hcoord hc u v).mp hp⟩

def zeroCell (u v : Vertex g) :=
  zeroColumnCell (graph g) (boundary g) (query g labels) p F u v

/-- Strict String order is an additional constant structural gate. Mere
inequality would be too weak for the actual source Boolean. -/
def inseparableSourceCell (u v : Vertex g) :=
  appendGate (inseparableCell (graph g) (boundary g) (query g labels) p F u v) (u.val < v.val)

include hl in
/-- Full source-query semantics are also exact at arbitrary REAL x. The
coordinate specialization to rational source data is confined to later lemmas. -/
theorem zeroCell_iff_sourceNative (u v : Vertex g) (x : Fin N → ℝ) :
    Motzkin.RealSolution (zeroCell p F u v) x ↔
      ActiveCutCells.PositiveStrictRealization (graph g) (boundary g) (query g labels) p (F.evalReal x) ∧
        SourceNativeAgree g (F.evalReal x) u v := by
  rw [zeroCell,zeroColumnCell_iff]
  exact and_congr_right (fun _ => indexed_iff_sourceNative g labels hl (F.evalReal x) u v)

include hl in
theorem inseparableSourceCell_iff_sourceNative (u v : Vertex g) (x : Fin N → ℝ) :
    Motzkin.RealSolution (inseparableSourceCell p F u v) x ↔
      ActiveCutCells.PositiveStrictRealization (graph g) (boundary g) (query g labels) p (F.evalReal x) ∧
        u.val < v.val ∧ InseparableShape (boundary g) u v ∧ SourceNativeAgree g (F.evalReal x) u v := by
  rw [inseparableSourceCell,appendGate_iff,inseparableCell_iff]
  constructor
  · rintro ⟨⟨hc,hshape,hn⟩,huv⟩
    exact ⟨hc,huv,hshape,(indexed_iff_sourceNative g labels hl (F.evalReal x) u v).mp hn⟩
  · rintro ⟨hc,huv,hshape,hn⟩
    exact ⟨⟨hc,hshape,(indexed_iff_sourceNative g labels hl (F.evalReal x) u v).mpr hn⟩,huv⟩

include hl hcoord in
theorem zeroCell_iff_sourceBool (row : Row) (u v : Vertex g)
    (hu : u.val = row.left) (hv : v.val = row.right) :
    Motzkin.RealSolution (zeroCell p F u v) (realPoint q) ↔
      Motzkin.RealSolution (ActiveCutCells.cell (graph g) (boundary g) (query g labels) p)
        (F.evalReal (realPoint q)) ∧ GraphAcceptance.zeroColumnB g row = true := by
  rw [zeroCell,zeroColumnCell,appendGate_iff,pullback_realSolution_iff]
  constructor
  · rintro ⟨hc,hp⟩
    exact ⟨hc,(zeroColumnB_iff_pattern hl p F q hcoord hc row u v hu hv).mpr hp⟩
  · rintro ⟨hc,hb⟩
    exact ⟨hc,(zeroColumnB_iff_pattern hl p F q hcoord hc row u v hu hv).mp hb⟩

include hl hcoord in
theorem inseparableSourceCell_iff_sourceBool (u v : Vertex g) :
    Motzkin.RealSolution (inseparableSourceCell p F u v) (realPoint q) ↔
      Motzkin.RealSolution (ActiveCutCells.cell (graph g) (boundary g) (query g labels) p)
        (F.evalReal (realPoint q)) ∧ GraphAcceptance.inseparableB g u.val v.val = true := by
  rw [inseparableSourceCell,appendGate_iff,inseparableCell,appendGate_iff,pullback_realSolution_iff]
  constructor
  · rintro ⟨⟨hc,hshape,hp⟩,huv⟩
    exact ⟨hc,(inseparableB_iff_pattern hl p F q hcoord hc u v).mpr ⟨huv,hshape,hp⟩⟩
  · rintro ⟨hc,hb⟩
    obtain ⟨huv,hshape,hp⟩ := (inseparableB_iff_pattern hl p F q hcoord hc u v).mp hb
    exact ⟨⟨hc,hshape,hp⟩,huv⟩

end Coordinates
end SixBirdsQGGR.Moves.SourceSignatureCells
