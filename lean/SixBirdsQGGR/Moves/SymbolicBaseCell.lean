import SixBirdsQGGR.Moves.FiniteSymbolicWordCensus

/-!
P4416 SOURCE ONLY. Original T7.COVERAGE, canonical padded BASE coordinates and
an actual whole-word UniformWordCells return by explicit affine pullback.

P4406 Syntax omits arbitrary input coordinate charts. Therefore an arbitrary
chart's SAME-Fin-N solution set cannot be a function of that syntax alone.
This stronger statement is NOT original COVERAGE. The repair below constructs
independent stage/target occurrence coordinates with fixed dimension (K+2)*E,
packs the actual original affine coordinates, and EARNS the full-cell iff at
EVERY same original real x. No semantic-return law is a data field.

Remaining code-only boundary: decode synchronized structural data from Syntax,
prove it represents this canonical base word/cell, and preserve fixed template,
cut, mask, matching and name dictionaries. The canonical base cell here still
receives original structural word data, explicitly; it is not falsely presented
as a completed Syntax-only decoder. No Lean/lake/object/test/audit/review run.
-/
noncomputable section
open scoped BigOperators Classical
namespace SixBirdsQGGR.Moves.SymbolicBaseCell
open SixBirdsQGGR SourceGraphDecoding TerminalFixedWeightedKey
open AffineWordCells ConcreteAffineMoves ModuleUniqueBranches FreshAffineSchema
open TerminalIsoCells TemplateSizeCaps FixedInverseTemplates
open FiniteSymbolicWordCensus

/-- Change ONLY affine coordinate charts. All actual structural fields,
including fixed-ID observations, masks, full cuts and matchings, are copied. -/
def withCoordinates {N M depth : ℕ} {ID : Type*} [Fintype ID]
    (D : BoundedWordCells.Word N depth ID)
    (F : ∀ s, Affine M (D.graph s).weighted_edges.length)
    (T : Affine M D.target.weighted_edges.length) : BoundedWordCells.Word M depth ID where
  graph := D.graph
  labels := D.labels
  coordinates := F
  chosen := D.chosen
  reverse := D.reverse
  step := D.step
  target := D.target
  targetCoordinates := T
  endpoint := D.endpoint
  maxDepth := D.maxDepth
  maxVertices := D.maxVertices
  maxEdges := D.maxEdges
  inverseIDs := D.inverseIDs
  inverseID := D.inverseID
  inverseRegistry := D.inverseRegistry

/-- Whole-word naturality for the ACTUAL UniformWordCells cell, including
eligibility, complete native/cut dictionaries, all chosen masks, normalized
rows, terminal-target equations, fixed protocol and EVERY-stage V/E caps.
The premises are ordinary coordinate value equalities at the two inputs;
the base packing below proves them rather than assuming the desired iff. -/
theorem withCoordinates_cell_iff {N M depth : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID))
    (p : UniformWordCells.Patterns D)
    (F : ∀ s, Affine M (D.graph s).weighted_edges.length)
    (T : Affine M D.target.weighted_edges.length) (x : Fin N → ℝ) (y : Fin M → ℝ)
    (hF : ∀ s, (F s).evalReal y = (D.coordinates s).evalReal x)
    (hT : T.evalReal y = D.targetCoordinates.evalReal x) :
    Motzkin.RealSolution (UniformWordCells.cell P (withCoordinates D F T) p) y ↔
      Motzkin.RealSolution (UniformWordCells.cell P D p) x := by
  rw [UniformWordCells.cell_iff,UniformWordCells.cell_iff]
  dsimp only [FixedInverseWordCells.Carried,FixedInverseWordCells.Structure,
    FixedInverseWordCells.GlobalTest,FixedInverseWordCells.observation,
    BoundedWordCells.Word.Chambers,BoundedWordCells.Word.Native,
    BoundedWordCells.Word.Branches,BoundedWordCells.Word.Signs,
    BoundedWordCells.Word.Moves,BoundedWordCells.Word.Endpoint,BoundedWordCells.Word.Caps,
    BoundedWordCells.Word.src,BoundedWordCells.Word.dst,BoundedWordCells.Word.regions,
    UniformWordCells.Eligible,UniformWordCells.NormalizedRows,UniformWordCells.Alignment,withCoordinates]
  simp only [Affine.evalReal_comp,hF,hT]

/-- The P4406 finite symbol deliberately does not encode the arbitrary chart.
This is exact concrete encoder equality, not a nominal selector invariance. -/
theorem withCoordinates_symbol {N M depth K V E : ℕ} {ID : Type*} [Fintype ID]
    (D : BoundedWordCells.Word N depth (Option ID)) (p : UniformWordCells.Patterns D)
    (F : ∀ s, Affine M (D.graph s).weighted_edges.length)
    (T : Affine M D.target.weighted_edges.length)
    (hd : depth ≤ K)
    (hg : ∀ s, (D.graph s).boundaries = D.labels ∧ TerminalValid (D.graph s))
    (hb : ∀ s, (GraphAcceptance.nodes (D.graph s)).length ≤ V ∧ (D.graph s).weighted_edges.length ≤ E)
    (hs : ∀ j, (D.step j).raw.schema.Selectors) (ht : TerminalValid D.target) :
    wordSymbol (withCoordinates D F T) p hd hg hb hs ht = wordSymbol D p hd hg hb hs ht := rfl

/-- Canonical BASE carrier: K+1 chronological stage slots plus ONE separate
external-target slot. Every slot has E independent edge-occurrence variables. -/
abbrev Slot (K E : ℕ) := Fin (K+2) × Fin E
def dimension (K E : ℕ) : ℕ := Fintype.card (Slot K E)
theorem dimension_eq (K E : ℕ) : dimension K E = (K+2)*E := by
  simp only [dimension,Slot,Fintype.card_prod,Fintype.card_fin]

def slotIndex {K E : ℕ} (s : Fin (K+2)) (j : Fin E) : Fin (dimension K E) :=
  (enum (Slot K E)).symm (s,j)

def stageSlot {depth K : ℕ} (hd : depth ≤ K) (s : Fin (depth+1)) : Fin (K+2) :=
  ⟨s.val,by omega⟩
def targetSlot (K : ℕ) : Fin (K+2) := ⟨K+1,by omega⟩

def projection {K E n : ℕ} (s : Fin (K+2)) (he : n ≤ E) : Affine (dimension K E) n :=
  linear (fun j => unitRow (slotIndex s ⟨j.val,lt_of_lt_of_le j.isLt he⟩))

theorem projection_eval {K E n : ℕ} (s : Fin (K+2)) (he : n ≤ E)
    (y : Fin (dimension K E) → ℝ) (j : Fin n) :
    (projection s he).evalReal y j = y (slotIndex s ⟨j.val,lt_of_lt_of_le j.isLt he⟩) := by
  simp only [projection,linear_eval,unitRow_eval]

/-- Packed actual affine rows. Unused stage slots and padding edges are zero.
No rational source point, graph weights or semantic feasibility is supplied. -/
def packCoordinates {N depth : ℕ} {ID : Type*} [Fintype ID]
    (D : BoundedWordCells.Word N depth ID) (K E : ℕ) : Affine N (dimension K E) where
  coeff := fun q l =>
    let s := (enum (Slot K E) q).1
    let j := (enum (Slot K E) q).2
    if hs : s.val < depth+1 then
      if he : j.val < (D.graph ⟨s.val,hs⟩).weighted_edges.length then
        (D.coordinates ⟨s.val,hs⟩).coeff ⟨j.val,he⟩ l else 0
    else if s.val = K+1 then
      if he : j.val < D.target.weighted_edges.length then D.targetCoordinates.coeff ⟨j.val,he⟩ l else 0
    else 0
  bias := fun q =>
    let s := (enum (Slot K E) q).1
    let j := (enum (Slot K E) q).2
    if hs : s.val < depth+1 then
      if he : j.val < (D.graph ⟨s.val,hs⟩).weighted_edges.length then
        (D.coordinates ⟨s.val,hs⟩).bias ⟨j.val,he⟩ else 0
    else if s.val = K+1 then
      if he : j.val < D.target.weighted_edges.length then D.targetCoordinates.bias ⟨j.val,he⟩ else 0
    else 0

theorem pack_stage_coeff {N depth K E : ℕ} {ID : Type*} [Fintype ID]
    (D : BoundedWordCells.Word N depth ID) (hd : depth ≤ K) (s : Fin (depth+1))
    (he : (D.graph s).weighted_edges.length ≤ E) (j : Occurrence (D.graph s)) (l : Fin N) :
    (packCoordinates D K E).coeff
      (slotIndex (stageSlot hd s) ⟨j.val,lt_of_lt_of_le j.isLt he⟩) l = (D.coordinates s).coeff j l := by
  dsimp only [packCoordinates,slotIndex]
  erw [(enum (Slot K E)).apply_symm_apply
    (stageSlot hd s, (⟨j.val,lt_of_lt_of_le j.isLt he⟩ : Fin E))]
  simp only [stageSlot,dif_pos s.isLt,dif_pos j.isLt,Fin.eta]

theorem pack_stage_bias {N depth K E : ℕ} {ID : Type*} [Fintype ID]
    (D : BoundedWordCells.Word N depth ID) (hd : depth ≤ K) (s : Fin (depth+1))
    (he : (D.graph s).weighted_edges.length ≤ E) (j : Occurrence (D.graph s)) :
    (packCoordinates D K E).bias
      (slotIndex (stageSlot hd s) ⟨j.val,lt_of_lt_of_le j.isLt he⟩) = (D.coordinates s).bias j := by
  dsimp only [packCoordinates,slotIndex]
  erw [(enum (Slot K E)).apply_symm_apply
    (stageSlot hd s, (⟨j.val,lt_of_lt_of_le j.isLt he⟩ : Fin E))]
  simp only [stageSlot,dif_pos s.isLt,dif_pos j.isLt,Fin.eta]

theorem pack_target_coeff {N depth K E : ℕ} {ID : Type*} [Fintype ID]
    (D : BoundedWordCells.Word N depth ID) (hd : depth ≤ K)
    (he : D.target.weighted_edges.length ≤ E) (j : Occurrence D.target) (l : Fin N) :
    (packCoordinates D K E).coeff
      (slotIndex (targetSlot K) ⟨j.val,lt_of_lt_of_le j.isLt he⟩) l = D.targetCoordinates.coeff j l := by
  have hs : ¬ K+1 < depth+1 := by omega
  simp only [packCoordinates,slotIndex,Equiv.apply_symm_apply,targetSlot,dif_neg hs,eq_self_iff_true,ite_true,
    dif_pos j.isLt,Fin.eta]

theorem pack_target_bias {N depth K E : ℕ} {ID : Type*} [Fintype ID]
    (D : BoundedWordCells.Word N depth ID) (hd : depth ≤ K)
    (he : D.target.weighted_edges.length ≤ E) (j : Occurrence D.target) :
    (packCoordinates D K E).bias
      (slotIndex (targetSlot K) ⟨j.val,lt_of_lt_of_le j.isLt he⟩) = D.targetCoordinates.bias j := by
  have hs : ¬ K+1 < depth+1 := by omega
  simp only [packCoordinates,slotIndex,Equiv.apply_symm_apply,targetSlot,dif_neg hs,eq_self_iff_true,ite_true,
    dif_pos j.isLt,Fin.eta]

theorem projection_pack_stage {N depth K E : ℕ} {ID : Type*} [Fintype ID]
    (D : BoundedWordCells.Word N depth ID) (hd : depth ≤ K) (s : Fin (depth+1))
    (he : (D.graph s).weighted_edges.length ≤ E) (x : Fin N → ℝ) :
    (projection (stageSlot hd s) he).evalReal ((packCoordinates D K E).evalReal x) =
      (D.coordinates s).evalReal x := by
  funext j
  rw [projection_eval]
  simp only [Affine.evalReal,Motzkin.rowValue,pack_stage_coeff D hd s he j,pack_stage_bias D hd s he j]

theorem projection_pack_target {N depth K E : ℕ} {ID : Type*} [Fintype ID]
    (D : BoundedWordCells.Word N depth ID) (hd : depth ≤ K)
    (he : D.target.weighted_edges.length ≤ E) (x : Fin N → ℝ) :
    (projection (targetSlot K) he).evalReal ((packCoordinates D K E).evalReal x) =
      D.targetCoordinates.evalReal x := by
  funext j
  rw [projection_eval]
  simp only [Affine.evalReal,Motzkin.rowValue,pack_target_coeff D hd he j,pack_target_bias D hd he j]

/-- External target edge cap is EARNED from the final-stage cap and actual
endpoint occurrence equivalence. Depth contributes no graph-size estimate. -/
theorem target_edge_cap {N depth E : ℕ} {ID : Type*} [Fintype ID]
    (D : BoundedWordCells.Word N depth ID)
    (he : ∀ s, (D.graph s).weighted_edges.length ≤ E) : D.target.weighted_edges.length ≤ E := by
  have hn := (BoundedWordCells.matching_counts D.endpoint).2
  rw [← hn]
  exact he (Fin.last depth)

/-- Structural canonical base word: receives no original coordinate matrix.
The remaining Syntax-only decoder must reconstruct these structural fields. -/
def baseWord {N depth K E : ℕ} {ID : Type*} [Fintype ID]
    (D : BoundedWordCells.Word N depth ID) (hd : depth ≤ K)
    (he : ∀ s, (D.graph s).weighted_edges.length ≤ E) :
    BoundedWordCells.Word (dimension K E) depth ID :=
  withCoordinates D (fun s => projection (stageSlot hd s) (he s))
    (projection (targetSlot K) (target_edge_cap D he))

def baseCell {N depth K E : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID))
    (p : UniformWordCells.Patterns D) (hd : depth ≤ K)
    (he : ∀ s, (D.graph s).weighted_edges.length ≤ E) :=
  UniformWordCells.cell P (baseWord D hd he) p

/-- ACTUAL synchronized whole-word/base-cell return on EVERY SAME original x.
All old native/competitor/branch/mask/normalization/move/endpoint/cap/protocol
constraints are retained by the accepted complete uniform-cell readout. -/
theorem baseCell_return {N depth K E : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID))
    (p : UniformWordCells.Patterns D) (hd : depth ≤ K)
    (he : ∀ s, (D.graph s).weighted_edges.length ≤ E) (x : Fin N → ℝ) :
    Motzkin.RealSolution (baseCell P D p hd he) ((packCoordinates D K E).evalReal x) ↔
      Motzkin.RealSolution (UniformWordCells.cell P D p) x :=
  withCoordinates_cell_iff P D p _ _ x _
    (fun s => projection_pack_stage D hd s (he s) x)
    (projection_pack_target D hd (target_edge_cap D he) x)

/-- Exact Motzkin pullback, retaining original global variables and bias terms.
The finite family would be BASE cells; arbitrary affine pullbacks are not
asserted to form a finite set. -/
theorem baseCell_pullback_return {N depth K E : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID))
    (p : UniformWordCells.Patterns D) (hd : depth ≤ K)
    (he : ∀ s, (D.graph s).weighted_edges.length ≤ E) (x : Fin N → ℝ) :
    Motzkin.RealSolution (pullback (packCoordinates D K E) (baseCell P D p hd he)) x ↔
      Motzkin.RealSolution (UniformWordCells.cell P D p) x := by
  rw [pullback_realSolution_iff]
  exact baseCell_return P D p hd he x

/-- The actual finite symbol survives replacing the arbitrary original chart
by the canonical independent padded base-coordinate projections. -/
theorem baseWord_symbol {N depth K V E : ℕ} {ID : Type*} [Fintype ID]
    (D : BoundedWordCells.Word N depth (Option ID)) (p : UniformWordCells.Patterns D)
    (hd : depth ≤ K)
    (hg : ∀ s, (D.graph s).boundaries = D.labels ∧ TerminalValid (D.graph s))
    (hb : ∀ s, (GraphAcceptance.nodes (D.graph s)).length ≤ V ∧ (D.graph s).weighted_edges.length ≤ E)
    (hs : ∀ j, (D.step j).raw.schema.Selectors) (ht : TerminalValid D.target) :
    wordSymbol (baseWord D hd (fun s => (hb s).2)) p hd hg hb hs ht =
      wordSymbol D p hd hg hb hs ht := rfl

/-- The finite original trace is also the trace of its actual canonical BASE
word. This does not yet assert that a Syntax-only decoder reconstructs it. -/
theorem baseWord_isTrace {N depth K V E : ℕ} {ID : Type*} [Fintype ID]
    (D : BoundedWordCells.Word N depth (Option ID)) (p : UniformWordCells.Patterns D)
    (hd : depth ≤ K) (he : ∀ s, (D.graph s).weighted_edges.length ≤ E)
    (c : Syntax D.labels K V E ID) (hc : IsTrace D p c) :
    IsTrace (baseWord D hd he) p c := by
  obtain ⟨hd',hg,hb,hs,ht,hcode⟩ := hc
  refine ⟨hd',hg,hb,hs,ht,?_⟩
  rw [hcode]
  exact (withCoordinates_symbol D p (fun s => projection (stageSlot hd s) (he s))
    (projection (targetSlot K) (target_edge_cap D he)) hd' hg hb hs ht).symm

/-- Actual-source entry: the ORIGINAL q pays ordinary source presentation,
selectors and independent caps through P4406. The canonical base point is the
actual concatenated affine stage/target capacities, and the all-real pullback
iff is derived separately for EVERY original global x. -/
theorem actual_source_base_return {N depth : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID))
    (p : UniformWordCells.Patterns D) (q : Fin N → ℚ)
    (hcoord : ∀ s, (D.coordinates s).evalReal (SourceFingerprintCells.realPoint q) = capacity (D.graph s))
    (htcoord : D.targetCoordinates.evalReal (SourceFingerprintCells.realPoint q) = capacity D.target)
    (hne : ∀ s, (D.graph s).weighted_edges ≠ [])
    (hc : Motzkin.RealSolution (UniformWordCells.cell P D p) (SourceFingerprintCells.realPoint q)) :
    ∃ (hd : depth ≤ D.maxDepth)
      (he : ∀ s, (D.graph s).weighted_edges.length ≤ D.maxEdges)
      (c : Syntax D.labels D.maxDepth D.maxVertices D.maxEdges ID),
      c ∈ census D.labels D.maxDepth D.maxVertices D.maxEdges ID ∧
      IsTrace (baseWord D hd he) p c ∧
      Motzkin.RealSolution (baseCell P D p hd he)
        ((packCoordinates D D.maxDepth D.maxEdges).evalReal (SourceFingerprintCells.realPoint q)) ∧
      (∀ s, (projection (stageSlot hd s) (he s)).evalReal
        ((packCoordinates D D.maxDepth D.maxEdges).evalReal (SourceFingerprintCells.realPoint q)) =
          capacity (D.graph s)) ∧
      (projection (targetSlot D.maxDepth) (target_edge_cap D he)).evalReal
        ((packCoordinates D D.maxDepth D.maxEdges).evalReal (SourceFingerprintCells.realPoint q)) =
          capacity D.target ∧
      ∀ x : Fin N → ℝ,
        Motzkin.RealSolution (pullback (packCoordinates D D.maxDepth D.maxEdges) (baseCell P D p hd he)) x ↔
          Motzkin.RealSolution (UniformWordCells.cell P D p) x := by
  obtain ⟨c,hcensus,htrace,hdepth,_,hcap,_,_⟩ :=
    actual_source_word_trace P D p q hcoord htcoord hne hc
  have hd : depth ≤ D.maxDepth := by
    have h := c.1.isLt
    rw [hdepth] at h
    omega
  let he : ∀ s, (D.graph s).weighted_edges.length ≤ D.maxEdges := fun s => (hcap s).2
  refine ⟨hd,he,c,hcensus,baseWord_isTrace D p hd he c htrace,
    (baseCell_return P D p hd he _).mpr hc,?_,?_,?_⟩
  · intro s
    exact (projection_pack_stage D hd s (he s) _).trans (hcoord s)
  · exact (projection_pack_target D hd (target_edge_cap D he) _).trans htcoord
  · intro x
    exact baseCell_pullback_return P D p hd he x

/-! Scoped obstruction to the STRONGER arbitrary-chart SAME-x factorization.
It is not a no-go result for original COVERAGE or for the base/pullback repair. -/
def reparameterize {N M depth : ℕ} {ID : Type*} [Fintype ID]
    (D : BoundedWordCells.Word N depth ID) (A : Affine M N) : BoundedWordCells.Word M depth ID :=
  withCoordinates D (fun s => (D.coordinates s).comp A) (D.targetCoordinates.comp A)

theorem reparameterize_cell_iff {N M depth : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID))
    (p : UniformWordCells.Patterns D) (A : Affine M N) (x : Fin M → ℝ) :
    Motzkin.RealSolution (UniformWordCells.cell P (reparameterize D A) p) x ↔
      Motzkin.RealSolution (UniformWordCells.cell P D p) (A.evalReal x) :=
  withCoordinates_cell_iff P D p _ _ _ x
    (fun s => Affine.evalReal_comp (D.coordinates s) A x)
    (Affine.evalReal_comp D.targetCoordinates A x)

def negateInput (N : ℕ) : Affine N N := linear (fun j l => -unitRow j l)

theorem negateInput_eval (N : ℕ) (x : Fin N → ℝ) :
    (negateInput N).evalReal x = fun j => -x j := by
  funext j
  simp only [negateInput,linear_eval,neg_rowValue,unitRow_eval]

theorem homogeneous_row_negate {N n : ℕ} (A : Affine N n) (e : Fin n)
    (hb : A.bias e = 0) (x : Fin N → ℝ) :
    A.evalReal (fun j => -x j) e = -A.evalReal x e := by
  simp only [Affine.evalReal,Motzkin.rowValue,hb,Rat.cast_zero,add_zero,mul_neg,Finset.sum_neg_distrib]

/-- Every feasible word with one homogeneous stage-edge row separates its
original and sign-reparameterized solution sets at that SAME original x. -/
theorem negative_chart_rejects_same_point {N depth : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID))
    (p : UniformWordCells.Patterns D) (x : Fin N → ℝ)
    (hc : Motzkin.RealSolution (UniformWordCells.cell P D p) x)
    (s : Fin (depth+1)) (e : Occurrence (D.graph s)) (hb : (D.coordinates s).bias e = 0) :
    ¬ Motzkin.RealSolution (UniformWordCells.cell P (reparameterize D (negateInput N)) p) x := by
  intro hn
  have hp := (((UniformWordCells.cell_iff P D p x).mp hc).1.1 s).1 e
  have hm := (((UniformWordCells.cell_iff P (reparameterize D (negateInput N)) p x).mp hn).1.1 s).1 e
  change 0 < ((D.coordinates s).comp (negateInput N)).evalReal x e at hm
  rw [Affine.evalReal_comp,negateInput_eval,homogeneous_row_negate _ e hb x] at hm
  linarith

/-- Sign reparameterization retains an ordinary original rational presentation:
q becomes -q. This uses affine composition and double negation, not a rational
surrogate for the preceding arbitrary-real whole-cell statements. -/
theorem negative_chart_source_return {N depth : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID))
    (p : UniformWordCells.Patterns D) (q : Fin N → ℚ)
    (hc : Motzkin.RealSolution (UniformWordCells.cell P D p) (SourceFingerprintCells.realPoint q))
    (hF : ∀ s, (D.coordinates s).evalReal (SourceFingerprintCells.realPoint q) = capacity (D.graph s))
    (hT : D.targetCoordinates.evalReal (SourceFingerprintCells.realPoint q) = capacity D.target) :
    Motzkin.RealSolution (UniformWordCells.cell P (reparameterize D (negateInput N)) p)
      (SourceFingerprintCells.realPoint (fun j => -q j)) ∧
    (∀ s, ((reparameterize D (negateInput N)).coordinates s).evalReal
      (SourceFingerprintCells.realPoint (fun j => -q j)) = capacity (D.graph s)) ∧
    (reparameterize D (negateInput N)).targetCoordinates.evalReal
      (SourceFingerprintCells.realPoint (fun j => -q j)) = capacity D.target := by
  have hneg : (negateInput N).evalReal (SourceFingerprintCells.realPoint (fun j => -q j)) =
      SourceFingerprintCells.realPoint q := by
    rw [negateInput_eval]
    funext j
    dsimp only [SourceFingerprintCells.realPoint]
    simp only [Rat.cast_neg,neg_neg]
  refine ⟨(reparameterize_cell_iff P D p _ _).mpr (hneg.symm ▸ hc),?_,?_⟩
  · intro s
    simpa only [reparameterize,withCoordinates,Affine.evalReal_comp,hneg] using hF s
  · simpa only [reparameterize,withCoordinates,Affine.evalReal_comp,hneg] using hT

/-- A same-code, SAME-global-chart decoder cannot satisfy both iff statements.
This refutes ONLY that stronger requested interface, not the original finite
BASE-cell criterion. The positive construction is baseCell_pullback_return. -/
theorem no_same_chart_factorization {N depth K V E : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID))
    (p : UniformWordCells.Patterns D) (hd : depth ≤ K)
    (hg : ∀ s, (D.graph s).boundaries = D.labels ∧ TerminalValid (D.graph s))
    (hcap : ∀ s, (GraphAcceptance.nodes (D.graph s)).length ≤ V ∧ (D.graph s).weighted_edges.length ≤ E)
    (hsel : ∀ j, (D.step j).raw.schema.Selectors) (ht : TerminalValid D.target)
    (x : Fin N → ℝ) (hc : Motzkin.RealSolution (UniformWordCells.cell P D p) x)
    (s : Fin (depth+1)) (e : Occurrence (D.graph s)) (hb : (D.coordinates s).bias e = 0)
    (decode : Syntax D.labels K V E ID → (Fin N → ℝ) → Prop) :
    ¬ ((∀ y, decode (wordSymbol D p hd hg hcap hsel ht) y ↔
          Motzkin.RealSolution (UniformWordCells.cell P D p) y) ∧
       (∀ y, decode (wordSymbol (reparameterize D (negateInput N)) p hd hg hcap hsel ht) y ↔
          Motzkin.RealSolution (UniformWordCells.cell P (reparameterize D (negateInput N)) p) y)) := by
  rintro ⟨hD,hMinus⟩
  have hcode : wordSymbol (reparameterize D (negateInput N)) p hd hg hcap hsel ht =
      wordSymbol D p hd hg hcap hsel ht := rfl
  have hp := (hD x).mpr hc
  have hn := (hMinus x).mp (hcode.symm ▸ hp)
  exact negative_chart_rejects_same_point P D p x hc s e hb hn

/-- A CONSTRUCTED witness family for the scoped chart obstruction. Any actual
feasible bounded word with one stored edge first enters its homogeneous base
chart by the earned return, then its sign chart separates the same base point.
No existence of an unproved special coordinate presentation is assumed. -/
theorem constructed_base_chart_obstruction {N depth K V E : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID))
    (p : UniformWordCells.Patterns D) (hd : depth ≤ K)
    (hg : ∀ s, (D.graph s).boundaries = D.labels ∧ TerminalValid (D.graph s))
    (hcap : ∀ s, (GraphAcceptance.nodes (D.graph s)).length ≤ V ∧ (D.graph s).weighted_edges.length ≤ E)
    (hsel : ∀ j, (D.step j).raw.schema.Selectors) (ht : TerminalValid D.target)
    (x : Fin N → ℝ) (hc : Motzkin.RealSolution (UniformWordCells.cell P D p) x)
    (s : Fin (depth+1)) (e : Occurrence (D.graph s)) :
    let B := baseWord D hd (fun t => (hcap t).2)
    ¬ ∃ decode : Syntax D.labels K V E ID → (Fin (dimension K E) → ℝ) → Prop,
      (∀ y, decode (wordSymbol B p hd hg hcap hsel ht) y ↔
        Motzkin.RealSolution (UniformWordCells.cell P B p) y) ∧
      (∀ y, decode (wordSymbol (reparameterize B (negateInput (dimension K E))) p hd hg hcap hsel ht) y ↔
        Motzkin.RealSolution
          (UniformWordCells.cell P (reparameterize B (negateInput (dimension K E))) p) y) := by
  let B := baseWord D hd (fun t => (hcap t).2)
  have hB : Motzkin.RealSolution (UniformWordCells.cell P B p)
      ((packCoordinates D K E).evalReal x) :=
    (baseCell_return P D p hd (fun t => (hcap t).2) x).mpr hc
  dsimp only
  rintro ⟨decode,hdecode⟩
  exact no_same_chart_factorization P B p hd hg hcap hsel ht _ hB s e rfl decode hdecode

/-! Exact remaining original-COVERAGE boundary: Syntax-only structural decoding
must reconstruct a canonical base cell with the SAME padded slot convention,
and prove its base-coordinate RealSolution iff baseCell P D p hd he for every
concrete IsTrace. This is a statement on the finite base-cell family. Once
proved, baseCell_pullback_return supplies the original SAME-x return without
pretending arbitrary affine charts or their pullbacks are finite. The raw
admitted-path -> existing Word/cut presentation remains separate. -/
end SixBirdsQGGR.Moves.SymbolicBaseCell
