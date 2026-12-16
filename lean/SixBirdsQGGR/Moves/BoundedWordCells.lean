import SixBirdsQGGR.Moves.FreshPrimitiveAffineExtraction
import SixBirdsQGGR.Moves.SourceFingerprintCells

/-!
P4252 SOURCE ONLY. One synchronized rational affine word cell, with arbitrary
REAL same-vector semantics. Input fields are finite combinatorial/affine data;
there are no feasibility, native, execution or desired-output law fields.
Actual-source return is a separate original-rational-point specialization.
Declared finite inverse IDs are protocol data, never an exhaustive census.
-/
noncomputable section
open scoped BigOperators Classical

namespace SixBirdsQGGR.Moves.BoundedWordCells
open SixBirdsQGGR.Moves SourceGraphDecoding
open AffineWordCells ConcreteAffineMoves ModuleUniqueBranches TemplateSizeCaps
open TerminalIsoCells FreshAffineSchema

def stageTemplate (g : Data) : Template g.weighted_edges.length g.boundary_nodes.length where
  frame := actualFrame g
  orderedLabels := g.boundaries
  terminalLabel := fun i => (g.boundary_nodes.get i).1
  terminalNode := fun i => (g.boundary_nodes.get i).2

theorem stage_presents (g : Data) : (stageTemplate g).Presents g (actualWeights g) := by
  refine ⟨rfl,?_,(actualFrame_rows g).symm⟩
  exact (List.ofFn_get g.boundary_nodes).symm

/-- A raw choice has only schema data and a full key-retention pattern. -/
structure RawChoice (g : Data) where
  schema : FreshAffineSchema.Schema g
  retained : Fin (sourceKeys schema.rawFrame).length → Bool

namespace RawChoice
variable {g : Data}
def map (a : RawChoice g) :=
  NormalizedSourceCells.outputMap a.schema.rawMap a.schema.rawFrame a.retained
def template (a : RawChoice g) : Template (kept a.retained).length
    (sourceOutputMapping g a.schema.mapping).length where
  frame := NormalizedSourceCells.outputFrame a.schema.rawFrame a.retained
  orderedLabels := g.boundaries
  terminalLabel := fun i => ((sourceOutputMapping g a.schema.mapping).get i).1
  terminalNode := fun i => ((sourceOutputMapping g a.schema.mapping).get i).2

theorem presents_output (a : RawChoice g) (q : Fin g.weighted_edges.length → ℚ) :
    a.template.Presents
      (NormalizedSourceCells.outputData g a.schema.suffix a.schema.mapping
        a.schema.rawMap a.schema.rawFrame a.retained q) (rationalEval a.map q) := by
  refine ⟨rfl,?_,rfl⟩
  exact (List.ofFn_get (sourceOutputMapping g a.schema.mapping)).symm
end RawChoice

/-- This matching's domain is DERIVED from this exact schema and retention.
It supplies only endpoint/terminal/occurrence bijections, never weight laws. -/
structure Step (g h : Data) where
  raw : RawChoice g
  matching : Matching raw.template (stageTemplate h)

theorem matching_counts {n t m u : ℕ} {T : Template n t} {U : Template m u}
    (c : Matching T U) : totalVertices T = totalVertices U ∧ n = m := by
  constructor
  · change T.nodes.card = U.nodes.card
    simpa only [Template.Vertex,Fintype.card_coe] using Fintype.card_congr c.val.1
  · simpa only [Fintype.card_fin] using Fintype.card_congr c.val.2.1

def forwardSource {depth : ℕ} (reverse : Fin depth → Bool) (j : Fin depth) : Fin (depth+1) :=
  if reverse j then j.succ else j.castSucc
def forwardTarget {depth : ℕ} (reverse : Fin depth → Bool) (j : Fin depth) : Fin (depth+1) :=
  if reverse j then j.castSucc else j.succ

theorem converse_endpoints {depth : ℕ} (reverse : Fin depth → Bool) (j : Fin depth)
    (hj : reverse j = true) : forwardSource reverse j = j.succ ∧ forwardTarget reverse j = j.castSucc := by
  constructor <;> simp only [forwardSource,forwardTarget,hj,if_true]

/-- Positive weighted normalized templates may have zero edges. The nonempty
edge-list condition of actual source admission is kept in source specialization. -/
def NormalShape (g : Data) : Prop := TerminalValid g ∧
  (∀ row ∈ g.weighted_edges, row.left < row.right) ∧
  (g.weighted_edges.map (fun row => (row.left,row.right))).Nodup

structure Word (N depth : ℕ) (ID : Type*) [Fintype ID] where
  graph : Fin (depth+1) → Data
  labels : List String
  coordinates : ∀ s, Affine N (graph s).weighted_edges.length
  chosen : ∀ s i, CutGraph.Cut (boundary (graph s))
    (SourceFingerprintCells.regionAt graph labels s i)
  reverse : Fin depth → Bool
  step : ∀ j, Step (graph (forwardSource reverse j)) (graph (forwardTarget reverse j))
  target : Data
  targetCoordinates : Affine N target.weighted_edges.length
  endpoint : Matching (stageTemplate (graph (Fin.last depth))) (stageTemplate target)
  maxDepth : ℕ
  maxVertices : ℕ
  maxEdges : ℕ
  inverseIDs : Finset ID
  inverseID : Fin depth → ID
  inverseRegistry : ∀ j, ID → RawChoice (graph (forwardSource reverse j))

namespace Word
variable {N depth : ℕ} {ID : Type*} [Fintype ID]

def src (D : Word N depth ID) := forwardSource D.reverse
def dst (D : Word N depth ID) := forwardTarget D.reverse
def regions (D : Word N depth ID) := SourceFingerprintCells.regionAt D.graph D.labels
def comparisons (D : Word N depth ID) :=
  Fin (depth+1) × Fin (depth+1) × Fin (SourceFingerprintCells.regionCount D.labels)
instance comparisonsFintype (D : Word N depth ID) : Fintype D.comparisons := by
  unfold comparisons; infer_instance

def nativeCell (D : Word N depth ID) := NativeFingerprintCells.cell
  (fun s => SourceGraphDecoding.graph (D.graph s)) (fun s => boundary (D.graph s)) D.regions D.chosen D.coordinates
  (fun b : D.comparisons => b.1) (fun b => b.2.1) (fun b => b.2.2) (fun b => b.2.2)
def branchCell (D : Word N depth ID) (j : Fin depth) :=
  pullback (D.coordinates (D.src j)) (D.step j).raw.schema.branch
def normalizationCell (D : Word N depth ID) (j : Fin depth) :=
  NormalizedSourceCells.cell
    (((D.step j).raw.schema.rawMap).comp (D.coordinates (D.src j)))
    (D.step j).raw.schema.rawFrame (D.step j).raw.retained
def moveCell (D : Word N depth ID) (j : Fin depth) :=
  TerminalIsoCells.cell (D.step j).matching
    (((D.step j).raw.map).comp (D.coordinates (D.src j))) (D.coordinates (D.dst j))
def endpointCell (D : Word N depth ID) := TerminalIsoCells.cell D.endpoint
  (D.coordinates (Fin.last depth)) D.targetCoordinates
def capsCell (D : Word N depth ID) := wordCapCell (fun s => stageTemplate (D.graph s))
  D.maxVertices D.maxEdges D.coordinates
def Protocol (D : Word N depth ID) : Prop :=
  (∀ s, (D.graph s).boundaries = D.labels ∧ NormalShape (D.graph s)) ∧
  NormalShape D.target ∧ depth ≤ D.maxDepth ∧ ∀ j, D.reverse j = true →
    D.inverseID j ∈ D.inverseIDs ∧ D.inverseRegistry j (D.inverseID j) = (D.step j).raw
def protocolCell (D : Word N depth ID) := gateCell N D.Protocol

/-- Rational row data with heterogeneous row counts, without any law field. -/
structure Rows (N : ℕ) where
  weak : ℕ
  strict : ℕ
  equal : ℕ
  cell : Motzkin.Cell N weak strict equal
def pack {m k e : ℕ} (C : Motzkin.Cell N m k e) : Rows N := ⟨m,k,e,C⟩
/-- native; branch/normalization/matching for every step; endpoint/caps/protocol. -/
abbrev Tag (depth : ℕ) := Unit ⊕ ((Fin 3 × Fin depth) ⊕ Fin 3)
def blocks (D : Word N depth ID) : Tag depth → Rows N
  | .inl _ => pack D.nativeCell
  | .inr (.inl (k,j)) => match k with
      | 0 => pack (D.branchCell j)
      | 1 => pack (D.normalizationCell j)
      | 2 => pack (D.moveCell j)
  | .inr (.inr k) => match k with
      | 0 => pack D.endpointCell
      | 1 => pack D.capsCell
      | 2 => pack D.protocolCell

/-- THE assembled cell: one shared Fin N vector; all rows retained exactly. -/
def cell (D : Word N depth ID) := stack (fun b => (D.blocks b).cell)
  (fun _ => Affine.identity N)

def Chambers (D : Word N depth ID) (x : Fin N → ℝ) : Prop := ∀ s,
  ActiveCutCells.PositiveStrictRealization (SourceGraphDecoding.graph (D.graph s)) (boundary (D.graph s))
    (D.regions s) (D.chosen s) ((D.coordinates s).evalReal x)
def Native (D : Word N depth ID) (x : Fin N → ℝ) : Prop := ∀ s t i,
  CutGraph.minCut (SourceGraphDecoding.graph (D.graph s)) (boundary (D.graph s)) (D.regions s i) ((D.coordinates s).evalReal x) =
  CutGraph.minCut (SourceGraphDecoding.graph (D.graph t)) (boundary (D.graph t)) (D.regions t i) ((D.coordinates t).evalReal x)
def Branches (D : Word N depth ID) (x : Fin N → ℝ) : Prop := ∀ j,
  (D.step j).raw.schema.branchMeaning ((D.coordinates (D.src j)).evalReal x)
def Signs (D : Word N depth ID) (x : Fin N → ℝ) : Prop := ∀ j,
  let a := (D.step j).raw
  (∀ k, if a.retained k then
    0 < ∑ i, if a.schema.rawFrame.key i = (sourceKeys a.schema.rawFrame).get k then
      (a.schema.rawMap.comp (D.coordinates (D.src j))).evalReal x i else 0
  else (∑ i, if a.schema.rawFrame.key i = (sourceKeys a.schema.rawFrame).get k then
      (a.schema.rawMap.comp (D.coordinates (D.src j))).evalReal x i else 0) ≤ 0) ∧
    NormalizedSourceCells.NoLoops a.schema.rawFrame
def Moves (D : Word N depth ID) (x : Fin N → ℝ) : Prop := ∀ j i,
  (D.step j).raw.map.evalReal ((D.coordinates (D.src j)).evalReal x) i =
    (D.coordinates (D.dst j)).evalReal x ((D.step j).matching.val.2.1 i)
def Endpoint (D : Word N depth ID) (x : Fin N → ℝ) : Prop := ∀ i,
  (D.coordinates (Fin.last depth)).evalReal x i =
    D.targetCoordinates.evalReal x (D.endpoint.val.2.1 i)
def Caps (D : Word N depth ID) : Prop := ∀ s,
  totalVertices (stageTemplate (D.graph s)) ≤ D.maxVertices ∧
    (D.graph s).weighted_edges.length ≤ D.maxEdges
def Meaning (D : Word N depth ID) (x : Fin N → ℝ) : Prop :=
  D.Chambers x ∧ D.Native x ∧ D.Branches x ∧ D.Signs x ∧ D.Moves x ∧
    D.Endpoint x ∧ D.Caps ∧ D.Protocol

theorem nativeCell_iff (D : Word N depth ID) (x : Fin N → ℝ) :
    Motzkin.RealSolution D.nativeCell x ↔ D.Chambers x ∧ D.Native x := by
  rw [nativeCell,NativeFingerprintCells.cell_iff_native]
  constructor
  · rintro ⟨hc,hn⟩; exact ⟨hc,fun s t i => hn (s,t,i)⟩
  · rintro ⟨hc,hn⟩; exact ⟨hc,fun ⟨s,t,i⟩ => hn s t i⟩

/-- Exact conjunction iff, both directions, on the SAME arbitrary real x.
No source Boolean is interpreted as a real executor/cache at another x. -/
theorem cell_iff (D : Word N depth ID) (x : Fin N → ℝ) :
    Motzkin.RealSolution D.cell x ↔ D.Meaning x := by
  have hstack : Motzkin.RealSolution D.cell x ↔
      ∀ b, Motzkin.RealSolution (D.blocks b).cell x := by
    simp only [cell,stack_realSolution_iff,Affine.evalReal_identity]
  rw [hstack]
  constructor
  · intro h
    have hn := (nativeCell_iff D x).mp (h (.inl ()))
    refine ⟨hn.1,hn.2,?_,?_,?_,?_,?_,?_⟩
    · intro j
      exact ((D.step j).raw.schema.branch_iff _).mp
        ((pullback_realSolution_iff _ _ x).mp (h (.inr (.inl (0,j)))))
    · intro j
      exact (NormalizedSourceCells.cell_iff _ _ _ x).mp (h (.inr (.inl (1,j))))
    · intro j i
      have he := (TerminalIsoCells.cell_realSolution_iff _ _ _ x).mp (h (.inr (.inl (2,j)))) i
      simpa only [Affine.evalReal_comp] using he
    · exact (TerminalIsoCells.cell_realSolution_iff _ _ _ x).mp (h (.inr (.inr 0)))
    · exact (wordCapCell_iff (fun s : Fin (depth+1) => stageTemplate (D.graph s))
        D.maxVertices D.maxEdges D.coordinates x).mp (h (.inr (.inr 1)))
    · exact (gateCell_iff N D.Protocol x).mp (h (.inr (.inr 2)))
  · rintro ⟨hc,hn,hb,hs,hm,he,hcap,hp⟩ b
    rcases b with _ | (⟨k,j⟩ | k)
    · exact (nativeCell_iff D x).mpr ⟨hc,hn⟩
    · fin_cases k
      · exact (pullback_realSolution_iff _ _ x).mpr
          (((D.step j).raw.schema.branch_iff _).mpr (hb j))
      · exact (NormalizedSourceCells.cell_iff _ _ _ x).mpr (hs j)
      · apply (TerminalIsoCells.cell_realSolution_iff _ _ _ x).mpr
        simpa only [Affine.evalReal_comp] using hm j
    · fin_cases k
      · exact (TerminalIsoCells.cell_realSolution_iff _ _ _ x).mpr he
      · exact (wordCapCell_iff (fun s : Fin (depth+1) => stageTemplate (D.graph s))
        D.maxVertices D.maxEdges D.coordinates x).mpr hcap
      · exact (gateCell_iff N D.Protocol x).mpr hp

theorem rejects_stage_cap (D : Word N depth ID) (x : Fin N → ℝ) (s : Fin (depth+1))
    (hbad : ¬ Within (stageTemplate (D.graph s)) D.maxVertices D.maxEdges) :
    ¬ Motzkin.RealSolution D.cell x := by
  intro hc
  exact hbad (((cell_iff D x).mp hc).2.2.2.2.2.2.1 s)

/-- Cap synchronization is structural, not a supplied output-size law: the
actual normalized template uses the SAME raw frame, retention and terminal map.
-/
theorem normalized_output_caps (D : Word N depth ID) (x : Fin N → ℝ)
    (hc : Motzkin.RealSolution D.cell x) (j : Fin depth) :
    Within (D.step j).raw.template D.maxVertices D.maxEdges := by
  have hcap := ((cell_iff D x).mp hc).2.2.2.2.2.2.1 (D.dst j)
  have hcount := matching_counts (D.step j).matching
  change totalVertices (D.step j).raw.template ≤ D.maxVertices ∧
    (kept (D.step j).raw.retained).length ≤ D.maxEdges
  rw [hcount.1,hcount.2]
  exact hcap

theorem terminal_target_caps (D : Word N depth ID) (x : Fin N → ℝ)
    (hc : Motzkin.RealSolution D.cell x) : Within (stageTemplate D.target) D.maxVertices D.maxEdges := by
  have hcap := ((cell_iff D x).mp hc).2.2.2.2.2.2.1 (Fin.last depth)
  have hcount := matching_counts D.endpoint
  change totalVertices (stageTemplate D.target) ≤ D.maxVertices ∧
    D.target.weighted_edges.length ≤ D.maxEdges
  rw [← hcount.1,← hcount.2]
  exact hcap

theorem rejects_move_mismatch (D : Word N depth ID) (x : Fin N → ℝ) (j : Fin depth)
    (i : Fin (kept (D.step j).raw.retained).length)
    (hne : (D.step j).raw.map.evalReal ((D.coordinates (D.src j)).evalReal x) i ≠
      (D.coordinates (D.dst j)).evalReal x ((D.step j).matching.val.2.1 i)) :
    ¬ Motzkin.RealSolution D.cell x := by
  intro hc
  exact hne (((cell_iff D x).mp hc).2.2.2.2.1 j i)

/-- Even if endpoints meet their caps, an overlarge middle stage rejects the
FULL assembled depth-two cell. Neither endpoint checks nor depth imply this. -/
theorem rejects_intermediate_edges (D : Word N 2 ID) (x : Fin N → ℝ)
    (hbig : D.maxEdges < (D.graph 1).weighted_edges.length) :
    ¬ Motzkin.RealSolution D.cell x := by
  apply rejects_stage_cap D x 1
  intro hc
  exact (not_le_of_gt hbig) hc.2

theorem inverse_registry_return (D : Word N depth ID) (x : Fin N → ℝ)
    (hc : Motzkin.RealSolution D.cell x) (j : Fin depth) (hj : D.reverse j = true) :
    D.inverseID j ∈ D.inverseIDs ∧ D.inverseRegistry j (D.inverseID j) = (D.step j).raw := by
  obtain ⟨_,_,_,_,_,_,_,hp⟩ := (cell_iff D x).mp hc
  exact hp.2.2.2 j hj

/-- A reverse chronological arrow retains the forward equation from successor
to predecessor. No functional inverse, cancellation or reciprocal map appears. -/
theorem converse_equation (D : Word N depth ID) (x : Fin N → ℝ)
    (hc : Motzkin.RealSolution D.cell x) (j : Fin depth) (hj : D.reverse j = true) :
    D.src j = j.succ ∧ D.dst j = j.castSucc ∧
      ∀ i, (D.step j).raw.map.evalReal ((D.coordinates (D.src j)).evalReal x) i =
        (D.coordinates (D.dst j)).evalReal x ((D.step j).matching.val.2.1 i) := by
  have hm := ((cell_iff D x).mp hc).2.2.2.2.1 j
  exact ⟨(converse_endpoints D.reverse j hj).1,(converse_endpoints D.reverse j hj).2,hm⟩

theorem depth_zero_iff (D : Word N 0 ID) (x : Fin N → ℝ) :
    Motzkin.RealSolution D.cell x ↔
      D.Chambers x ∧ D.Native x ∧ D.Endpoint x ∧ D.Caps ∧ D.Protocol := by
  rw [cell_iff]
  constructor
  · rintro ⟨hc,hn,_,_,_,he,hcap,hp⟩; exact ⟨hc,hn,he,hcap,hp⟩
  · rintro ⟨hc,hn,he,hcap,hp⟩
    exact ⟨hc,hn,(fun j => Fin.elim0 j),(fun j => Fin.elim0 j),
      (fun j => Fin.elim0 j),he,hcap,hp⟩

/-- Original-rational-source return. Coordinates and chosen assignments are
ordinary presentations. Positivity, uniqueness, native guard, endpoint weighted
isomorphism/key and EVERY actual stage cap are earned from the assembled rows.
The nonempty-list premise is the original source guard's structural condition,
not a restriction on generic cells or their zero-dimensional carriers. -/
theorem source_return (D : Word N depth ID) (q : Fin N → ℚ)
    (hcoord : ∀ s, (D.coordinates s).evalReal (SourceFingerprintCells.realPoint q) = capacity (D.graph s))
    (htarget : D.targetCoordinates.evalReal (SourceFingerprintCells.realPoint q) = capacity D.target)
    (hchosen : D.chosen = SourceFingerprintCells.chosenAt D.graph D.labels)
    (hne : ∀ s, (D.graph s).weighted_edges ≠ [])
    (hcell : Motzkin.RealSolution D.cell (SourceFingerprintCells.realPoint q)) :
    (∀ s t, FreshEquivariantGenerators.semanticGuardB (D.graph s) (D.graph t) = true) ∧
      Nonempty (TerminalFixedWeightedKey.WeightedIso (D.graph (Fin.last depth)) D.target) ∧
      TerminalFixedWeightedKey.literalSourceKey (D.graph (Fin.last depth)) =
        TerminalFixedWeightedKey.literalSourceKey D.target ∧
      ∀ s, (GraphAcceptance.nodes (D.graph s)).length ≤ D.maxVertices ∧
        (D.graph s).weighted_edges.length ≤ D.maxEdges := by
  obtain ⟨hch,hn,_,_,_,he,hcap,hp⟩ := (cell_iff D _).mp hcell
  have hl : ∀ s, (D.graph s).boundaries = D.labels := fun s => (hp.1 s).1
  have hs : ∀ s, SourceFingerprintCells.OrdinaryStructure (D.graph s) := by
    intro s
    obtain ⟨ht,hcanonical,hnd⟩ := (hp.1 s).2
    exact ⟨ht,hcanonical,hnd,hne s⟩
  have hf : Motzkin.RealSolution (SourceFingerprintCells.cell D.graph D.labels D.coordinates)
      (SourceFingerprintCells.realPoint q) := by
    apply (SourceFingerprintCells.cell_iff_native D.graph D.labels D.coordinates _).mpr
    refine ⟨?_,hn⟩
    simpa only [Chambers,regions,hchosen] using hch
  have hw : ∀ i, actualWeights (D.graph (Fin.last depth)) i =
      actualWeights D.target (D.endpoint.val.2.1 i) := by
    intro i
    apply Rat.cast_injective (α := ℝ)
    have hi := he i
    rw [hcoord (Fin.last depth),htarget] at hi
    exact hi
  have hj := (source_weights_iff D.endpoint (actualWeights (D.graph (Fin.last depth)))
    (actualWeights D.target)).mpr hw
  refine ⟨SourceFingerprintCells.source_semanticGuard D.graph D.labels hl D.coordinates q
    hcoord hs hf,⟨sourceIso D.endpoint _ _ _ _ (stage_presents _) (stage_presents _) hj⟩,?_,?_⟩
  · exact source_key_return D.endpoint _ _ _ _ (stage_presents _) (stage_presents _)
      (hp.1 (Fin.last depth)).2.1 hp.2.1.1 hj
  · intro s
    exact (source_caps_iff (stageTemplate (D.graph s)) (D.graph s) (actualWeights (D.graph s))
      (stage_presents _) D.maxVertices D.maxEdges).mp (hcap s)

end Word

/-- Extract a synchronized step from an ACTUAL accepted primitive. Neither
the schema, retention pattern, structural output matching, raw equations nor
output return is a supplied premise. Both coordinate equations are ordinary
original-source presentations at the same rational global q. -/
theorem primitive_step {N : ℕ} {g h : Data} (p : FreshEquivariantGenerators.Primitive g h)
    (input : Affine N g.weighted_edges.length) (output : Affine N h.weighted_edges.length)
    (q : Fin N → ℚ)
    (hin : input.evalReal (NormalizedSourceCells.realPoint q) = capacity g)
    (hout : output.evalReal (NormalizedSourceCells.realPoint q) = capacity h) :
    ∃ a : Step g h, a.raw.schema.move = p.move ∧ a.raw.schema.Selectors ∧
      Motzkin.RealSolution (pullback input a.raw.schema.branch) (NormalizedSourceCells.realPoint q) ∧
      Motzkin.RealSolution (NormalizedSourceCells.cell (a.raw.schema.rawMap.comp input)
        a.raw.schema.rawFrame a.raw.retained) (NormalizedSourceCells.realPoint q) ∧
      Motzkin.RealSolution (TerminalIsoCells.cell a.matching (a.raw.map.comp input) output)
        (NormalizedSourceCells.realPoint q) ∧
      h = NormalizedSourceCells.outputData g a.raw.schema.suffix a.raw.schema.mapping
        a.raw.schema.rawMap a.raw.schema.rawFrame a.raw.retained (actualWeights g) := by
  obtain ⟨s,hm,hsel,hb,hpost,hraw,hex,hc,hh,hrows⟩ := primitive_affine_extraction p
  let a : RawChoice g := ⟨s,s.retained⟩
  have hpa : a.template.Presents h (rationalEval a.map (actualWeights g)) := by
    rw [hh]
    exact a.presents_output (actualWeights g)
  obtain ⟨c,hjoint⟩ := sourceIso_covered h h (rationalEval a.map (actualWeights g))
    (actualWeights h) hpa (stage_presents h) (TerminalFixedWeightedKey.WeightedIso.refl h)
  have hw := (source_weights_iff c _ _).mp hjoint
  change input.evalReal (NormalizedSourceCells.realPoint q) = actualRealPoint g at hin
  refine ⟨⟨a,c⟩,hm,hsel,?_,?_,?_,hh⟩
  · exact (pullback_realSolution_iff input s.branch _).mpr (by rw [hin]; exact hb)
  · apply (NormalizedSourceCells.cell_iff _ _ _ _).mpr
    have hl := (NormalizedSourceCells.cell_iff s.rawMap s.rawFrame s.retained (actualRealPoint g)).mp hc
    simpa only [Affine.evalReal_comp,hin] using hl
  · apply (TerminalIsoCells.cell_realSolution_iff _ _ _ _).mpr
    intro i
    rw [Affine.evalReal_comp,hin,hout]
    calc
      a.map.evalReal (actualRealPoint g) i = (rationalEval a.map (actualWeights g) i : ℝ) :=
        (rationalEval_cast _ _ i).symm
      _ = (actualWeights h (c.val.2.1 i) : ℝ) := congrArg (fun v : ℚ => (v : ℝ)) (hw i)

/-- Pure structural identity matching; no capacity law is its premise. -/
def identityMatching {n t : ℕ} (T : Template n t) : Matching T T := by
  have he : ∀ x, TerminalIsoCells.extend (Equiv.refl T.Vertex) x = x := by
    intro x
    dsimp only [TerminalIsoCells.extend]
    split <;> rfl
  refine ⟨(Equiv.refl _,Equiv.refl _,Equiv.refl _),rfl,?_,?_⟩
  · intro j; exact ⟨rfl,he _⟩
  · intro i
    exact ⟨congrArg₂ min (he (T.frame.left i)) (he (T.frame.right i)),
      congrArg₂ max (he (T.frame.left i)) (he (T.frame.right i))⟩

def emptyGraph : Data := ⟨"empty-word-control","P4252",[],[],[]⟩
def emptyWord : Word 0 0 (Fin 0) where
  graph := fun _ => emptyGraph
  labels := []
  coordinates := fun _ => Affine.identity 0
  chosen := SourceFingerprintCells.chosenAt (fun _ : Fin 1 => emptyGraph) []
  reverse := fun j => Fin.elim0 j
  step := fun j => Fin.elim0 j
  target := emptyGraph
  targetCoordinates := Affine.identity 0
  endpoint := identityMatching (stageTemplate emptyGraph)
  maxDepth := 0
  maxVertices := 0
  maxEdges := 0
  inverseIDs := ∅
  inverseID := fun j => Fin.elim0 j
  inverseRegistry := fun j => Fin.elim0 j

/-- A constructed nonvacuous solution of THE assembled cell with global,
edge, proper-region, step and inverse-ID dimensions zero. It is an analytic
template control, not an admitted source graph (which requires a nonempty list).
-/
theorem empty_word_feasible : Motzkin.RealSolution emptyWord.cell (fun i => Fin.elim0 i) := by
  apply (Word.depth_zero_iff emptyWord _).mpr
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro s
    exact ⟨(fun i => Fin.elim0 i),(fun i => Fin.elim0 i)⟩
  · intro s t i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · intro s
    constructor
    · simp [emptyWord,stageTemplate,totalVertices,Template.nodes,emptyGraph]
    · exact Nat.le_refl 0
  · refine ⟨?_,?_,Nat.le_refl 0,fun j => Fin.elim0 j⟩
    · intro s
      refine ⟨rfl,?_⟩
      change NormalShape emptyGraph
      dsimp only [NormalShape,emptyGraph,TerminalValid] <;> simp
    · change NormalShape emptyGraph
      dsimp only [NormalShape,emptyGraph,TerminalValid] <;> simp

end SixBirdsQGGR.Moves.BoundedWordCells
