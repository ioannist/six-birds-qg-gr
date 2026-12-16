import SixBirdsQGGR.Moves.BoundedCoverage

/-!
P4452 SOURCE ONLY, UNQUALIFIED pending root compilation/axiom checks.
The frozen P4445 source is unchanged. This packet earns the fixed-g/fixed-h
query bridge: finite endpoint-dictionary filtering plus affine capacity pinning.

Carrier: actual FreshPath g h, both fresh admitted Primitive directions,
arbitrary old String labels. Protocol remains the ONE BankID V E bank. Bounds
remain independent K/V/E and caps at every chronological vertex. Comparison
readout is the SAME full Uniform/decoded-cell readout of P4445, now evaluated
after pinning initial slot 0 to g and external-target slot K+1 to h. All stored
edge occurrences and terminal tuples are retained in the endpoint filter.
The source and target are fixed rational Data parameters, not enumerated
unbounded weight variables. A fixed query has a finite family of pinned cells.

The bank remains an overapproximation. No RuleValid/reverse candidate
realization, CONNECT converse, external axiom or target-law record is used.
Pinned query semantics do not assert P4445's unrestricted SAME-x equivalence
away from the endpoint slice; that stronger existing theorem remains separate.
-/
noncomputable section
open scoped BigOperators Classical
namespace SixBirdsQGGR.Moves.BoundedCoverageQuery
open SixBirdsQGGR SourceGraphDecoding TerminalFixedWeightedKey
open AffineWordCells ConcreteAffineMoves ModuleUniqueBranches FreshAffineSchema
open FiniteSymbolicWordCensus SymbolicBaseCell RuleBaseDecoder
open LegalPathWordPresentation BoundedCoverage
attribute [local instance] LegalPathWordPresentation.freshQuiver

/-- Actual finite endpoint dictionary, or NONE when the requested fixed
endpoint is outside this label/V/E carrier. Weights are pinned separately.
StageCode includes topology key AND ordered edge endpoints AND terminal tuples. -/
def endpointCode (g : Data) (labels : List String) (V E : ℕ) :
    Option (StageCode labels V E) :=
  if h : TerminalValid g ∧ g.boundaries = labels ∧
      (GraphAcceptance.nodes g).length ≤ V ∧ g.weighted_edges.length ≤ E then
    some (stageCode g labels h.1 h.2.1 h.2.2.1 h.2.2.2)
  else none

theorem endpointCode_return (g : Data) (labels : List String) (V E : ℕ)
    (hg : TerminalValid g) (hl : g.boundaries = labels)
    (hv : (GraphAcceptance.nodes g).length ≤ V) (he : g.weighted_edges.length ≤ E) :
    endpointCode g labels V E = some (stageCode g labels hg hl hv he) := by
  exact dif_pos ⟨hg,hl,hv,he⟩

/-- Exact finite initial/EXTERNAL-target observations, using the actual
ordered occurrence and terminal dictionaries, not ordered labels alone. -/
def EndpointFits {labels : List String} {K V E : ℕ} {ID : Type*}
    (g h : Data) (C : Enriched labels K V E ID) : Prop :=
  endpointCode g labels V E = some (C.1.2.1 0) ∧
    endpointCode h labels V E = some C.1.2.2.1

/-- Every actual extracted IsTrace supplies endpoint filter membership. All
TerminalValid/label/V/E hypotheses are extracted from the trace, including the
external target caps through the actual endpoint occurrence equivalence. -/
theorem trace_endpointFits {N depth K V E : ℕ} {ID : Type*} [Fintype ID]
    (D : BoundedWordCells.Word N depth (Option ID)) (cuts : UniformWordCells.Patterns D)
    (C : Enriched D.labels K V E ID) (hc : IsTrace D cuts C.1) :
    EndpointFits (D.graph 0) D.target C := by
  obtain ⟨hd,hg,hb,hs,ht,hcode⟩ := hc
  change endpointCode (D.graph 0) D.labels V E = some (C.1.2.1 0) ∧
    endpointCode D.target D.labels V E = some C.1.2.2.1
  rw [hcode]
  exact ⟨endpointCode_return (D.graph 0) D.labels V E (hg 0).2 (hg 0).1 (hb 0).1 (hb 0).2,
    endpointCode_return D.target D.labels V E ht (target_labels D hg)
      (target_caps D hb).1 (target_caps D hb).2⟩

def conditionedCodes (g h : Data) (labels : List String) (K V E : ℕ)
    (ID : Type*) [Fintype ID] : Finset (Enriched labels K V E ID) :=
  (enrichedCensus labels K V E ID).filter (EndpointFits g h)

/-- ONE fixed graph-pair query family, with the original capacity-free protocol. -/
def queryCodes (g h : Data) (K V E : ℕ) :=
  conditionedCodes g h g.boundaries K V E (BankID V E)

theorem mem_conditionedCodes_iff {labels : List String} {K V E : ℕ}
    {ID : Type*} [Fintype ID] (g h : Data) (C : Enriched labels K V E ID) :
    C ∈ conditionedCodes g h labels K V E ID ↔
      C ∈ enrichedCensus labels K V E ID ∧ EndpointFits g h C := by
  exact Finset.mem_filter

/-- Actual rational capacities in occurrence order, with ZERO padding. This
definition works when E=0 and never drops/reorders a stored occurrence. -/
def paddedWeight (g : Data) {E : ℕ} (j : Fin E) : ℚ :=
  if hj : j.val < g.weighted_edges.length then actualWeights g ⟨j.val,hj⟩ else 0

/-- An explicit rational affine endomorphism of the fixed base carrier.
Only the initial and separate external-target slots are pinned; every other
coordinate remains its own independent variable. Slots 0 and K+1 are distinct
also when K=0. Empty E gives the unique empty-dimensional map. -/
def pin (g h : Data) (K E : ℕ) : Affine (dimension K E) (dimension K E) where
  coeff := fun q j =>
    if (enum (Slot K E) q).1.val = 0 then 0
    else if (enum (Slot K E) q).1.val = K+1 then 0 else unitRow q j
  bias := fun q =>
    if (enum (Slot K E) q).1.val = 0 then paddedWeight g (enum (Slot K E) q).2
    else if (enum (Slot K E) q).1.val = K+1 then paddedWeight h (enum (Slot K E) q).2 else 0

theorem pin_eval_slot (g h : Data) (K E : ℕ)
    (y : Fin (dimension K E) → ℝ) (s : Fin (K+2)) (j : Fin E) :
    (pin g h K E).evalReal y (slotIndex s j) =
      if s.val = 0 then (paddedWeight g j : ℝ)
      else if s.val = K+1 then (paddedWeight h j : ℝ) else y (slotIndex s j) := by
  have hslot : enum (Slot K E) (slotIndex s j) = (s,j) :=
    (enum (Slot K E)).apply_symm_apply (s,j)
  dsimp only [Affine.evalReal,pin]
  simp only [hslot]
  by_cases h0 : s.val = 0
  · simp only [h0,if_true,Motzkin.rowValue,Rat.cast_zero,zero_mul,Finset.sum_const_zero,zero_add]
  · by_cases ht : s.val = K+1
    · have hn : K+1 ≠ 0 := by omega
      simp only [h0,ht,hn,if_false,if_true,Motzkin.rowValue,Rat.cast_zero,zero_mul,Finset.sum_const_zero,zero_add]
    · simp only [h0,ht,if_false,Rat.cast_zero,add_zero,unitRow_eval]

theorem pin_initial (g h : Data) (K E : ℕ) (y : Fin (dimension K E) → ℝ) (j : Fin E) :
    (pin g h K E).evalReal y (slotIndex (0 : Fin (K+2)) j) = (paddedWeight g j : ℝ) := by
  simp only [pin_eval_slot,Fin.val_zero,if_true]

theorem pin_target (g h : Data) (K E : ℕ) (y : Fin (dimension K E) → ℝ) (j : Fin E) :
    (pin g h K E).evalReal y (slotIndex (targetSlot K) j) = (paddedWeight h j : ℝ) := by
  have hn : K+1 ≠ 0 := by omega
  simp only [pin_eval_slot,targetSlot,hn,if_false,if_true]

theorem pin_fixed_of_endpoints (g h : Data) (K E : ℕ) (y : Fin (dimension K E) → ℝ)
    (h0 : ∀ j, y (slotIndex (0 : Fin (K+2)) j) = (paddedWeight g j : ℝ))
    (ht : ∀ j, y (slotIndex (targetSlot K) j) = (paddedWeight h j : ℝ)) :
    (pin g h K E).evalReal y = y := by
  funext q
  obtain ⟨⟨s,j⟩,rfl⟩ := (enum (Slot K E)).symm.surjective q
  change (pin g h K E).evalReal y (slotIndex s j) = y (slotIndex s j)
  rw [pin_eval_slot]
  by_cases hs : s.val = 0
  · have he : s = (0 : Fin (K+2)) := Fin.ext hs
    subst s
    simpa only [Fin.val_zero,if_true] using (h0 j).symm
  · by_cases hlast : s.val = K+1
    · have he : s = targetSlot K := Fin.ext hlast
      subst s
      simpa only [targetSlot,hs,if_false,if_true] using (ht j).symm
    · simp only [hs,hlast,if_false]

/-- Total padded packed-coordinate formula, including all unused occurrences.
It is an affine formula for EVERY real x, not a cached source-point observation. -/
theorem pack_slot_eval {N depth : ℕ} {ID : Type*} [Fintype ID]
    (D : BoundedWordCells.Word N depth ID) (K E : ℕ) (x : Fin N → ℝ)
    (s : Fin (K+2)) (j : Fin E) :
    (packCoordinates D K E).evalReal x (slotIndex s j) =
      if hs : s.val < depth+1 then
        if he : j.val < (D.graph ⟨s.val,hs⟩).weighted_edges.length then
          (D.coordinates ⟨s.val,hs⟩).evalReal x ⟨j.val,he⟩ else 0
      else if s.val = K+1 then
        if he : j.val < D.target.weighted_edges.length then D.targetCoordinates.evalReal x ⟨j.val,he⟩ else 0
      else 0 := by
  have hslot : enum (Slot K E) (slotIndex s j) = (s,j) :=
    (enum (Slot K E)).apply_symm_apply (s,j)
  dsimp only [Affine.evalReal,packCoordinates]
  erw [hslot]
  split_ifs <;> simp only [Motzkin.rowValue,Rat.cast_zero,zero_mul,Finset.sum_const_zero,zero_add]

/-- The actual packed SOURCE point is a fixed point of endpoint pinning.
Depth pays only separation of stage and external-target slots. All occurrence
values, including padding, follow from the ordinary actual point presentation. -/
theorem pin_actual_pack_fixed {N depth : ℕ} {ID : Type*} [Fintype ID]
    (D : BoundedWordCells.Word N depth ID) (K E : ℕ) (hd : depth ≤ K) (q : Fin N → ℚ)
    (hcoord : ∀ s, (D.coordinates s).evalReal (SourceFingerprintCells.realPoint q) = capacity (D.graph s))
    (htcoord : D.targetCoordinates.evalReal (SourceFingerprintCells.realPoint q) = capacity D.target) :
    (pin (D.graph 0) D.target K E).evalReal
        ((packCoordinates D K E).evalReal (SourceFingerprintCells.realPoint q)) =
      (packCoordinates D K E).evalReal (SourceFingerprintCells.realPoint q) := by
  apply pin_fixed_of_endpoints
  · intro j
    have eval_padded (i : Fin (depth+1)) :
        (if he : j.val < (D.graph i).weighted_edges.length then
          (D.coordinates i).evalReal (SourceFingerprintCells.realPoint q) ⟨j.val,he⟩ else 0) =
        (paddedWeight (D.graph i) j : ℝ) := by
      by_cases he : j.val < (D.graph i).weighted_edges.length
      · simp only [dif_pos he,paddedWeight,dif_pos he]
        exact congrFun (hcoord i) ⟨j.val,he⟩
      · simp only [dif_neg he,paddedWeight,dif_neg he,Rat.cast_zero]
    rw [pack_slot_eval]
    have hs : (0 : Fin (K+2)).val < depth+1 := by
      simpa only [Fin.val_zero] using Nat.zero_lt_succ depth
    rw [dif_pos hs]
    have hz : (⟨(0 : Fin (K+2)).val,hs⟩ : Fin (depth+1)) = 0 :=
      Fin.ext (by simp only [Fin.val_zero])
    exact (eval_padded _).trans (congrArg (fun i : Fin (depth+1) => (paddedWeight (D.graph i) j : ℝ)) hz)
  · intro j
    rw [pack_slot_eval]
    have hs : ¬ K+1 < depth+1 := by omega
    simp only [targetSlot,dif_neg hs,if_true]
    by_cases he : j.val < D.target.weighted_edges.length
    · simp only [dif_pos he,paddedWeight,dif_pos he]
      exact congrFun htcoord ⟨j.val,he⟩
    · simp only [dif_neg he,paddedWeight,dif_neg he,Rat.cast_zero]

/-- The query cell is the explicit affine pullback by endpoint pinning. -/
def pinnedDecode {labels : List String} {K V E : ℕ} {ID : Type*}
    (g h : Data) (C : Enriched labels K V E ID) :=
  pullback (pin g h K E) C.decode

def pinnedRows {labels : List String} {K V E : ℕ} {ID : Type*}
    (g h : Data) (C : Enriched labels K V E ID) : BoundedWordCells.Word.Rows (dimension K E) :=
  BoundedWordCells.Word.pack (pinnedDecode g h C)

/-- Finite for EACH fixed rational endpoint pair and independent K/V/E.
The rational constants of g/h enter the affine pin, not a globally finite
enumeration of arbitrary endpoint weights or arbitrary affine charts. -/
def queryCells (g h : Data) (K V E : ℕ) :=
  (queryCodes g h K V E).image (pinnedRows g h)

theorem pinned_decode_semantics {labels : List String} {K V E : ℕ} {ID : Type*}
    (g h : Data) (C : Enriched labels K V E ID) (y : Fin (dimension K E) → ℝ) :
    Motzkin.RealSolution (pinnedDecode g h C) y ↔
      Motzkin.RealSolution C.decode ((pin g h K E).evalReal y) :=
  pullback_realSolution_iff _ _ _

theorem queryCells_card_le (g h : Data) (K V E : ℕ) :
    (queryCells g h K V E).card ≤ Fintype.card (Enriched g.boundaries K V E (BankID V E)) := by
  unfold queryCells queryCodes conditionedCodes
  exact Finset.card_image_le.trans
    ((Finset.card_filter_le _ _).trans (by
      dsimp only [enrichedCensus]
      exact le_of_eq Finset.card_univ))

/-- ORIGINAL fixed-source/fixed-target coverage. No endpoint/trace/filter law,
pin fixed-point law, cell feasibility, RuleValid, or inverse Covers premise is
supplied. They are EARNED from the actual P4445 path landing and IsTrace.
The same actual packed point both survives pinning and solves the query cell. -/
theorem every_bounded_fresh_path_query {g h : Data} (p : FreshPath g h)
    (hg : LegalSymmetricWords.legalB g = true) (K V E : ℕ) (hd : p.length ≤ K)
    (caps : ∀ v ∈ p.vertices, (GraphAcceptance.nodes v).length ≤ V ∧ v.weighted_edges.length ≤ E) :
    ∃ C ∈ queryCodes g h K V E,
      ∃ y : Fin (dimension K E) → ℝ,
        (pin g h K E).evalReal y = y ∧ Motzkin.RealSolution (pinnedDecode g h C) y := by
  obtain ⟨G,edge,D,cuts,hpath,hdata,hpresent,hcell,hland,hsource,hcharts,hkeys,hstage,hletters⟩ :=
    bounded_fresh_path_coverage p hg K V E hd caps
  obtain ⟨hg0,_,_,_⟩ := hpath
  obtain ⟨hG,hr,ht,hlabels,hK,hV,hE⟩ := hdata
  obtain ⟨hcoord,htcoord,_⟩ := hpresent
  obtain ⟨C,hC,htrace,hbank,hbase,hfeasible,hpull⟩ := hland
  have hzero : D.graph 0 = g := (congrFun hG 0).trans hg0
  have hfits : EndpointFits g h C := by
    simpa only [hzero,ht] using trace_endpointFits D cuts C htrace
  let y := (packCoordinates D D.maxDepth D.maxEdges).evalReal (SourceFingerprintCells.realPoint zeroPoint)
  have hfixed : (pin g h D.maxDepth D.maxEdges).evalReal y = y := by
    simpa only [hzero,ht] using pin_actual_pack_fixed D D.maxDepth D.maxEdges
      hsource.1.2.2 zeroPoint hcoord htcoord
  have hquery : Motzkin.RealSolution (pinnedDecode g h C) y := by
    apply (pinned_decode_semantics g h C y).mpr
    rw [hfixed]
    exact hfeasible
  have hh : ∃ C ∈ conditionedCodes g h D.labels D.maxDepth D.maxVertices D.maxEdges (BankID V E),
      ∃ y : Fin (dimension D.maxDepth D.maxEdges) → ℝ,
        (pin g h D.maxDepth D.maxEdges).evalReal y = y ∧ Motzkin.RealSolution (pinnedDecode g h C) y :=
    ⟨C,(mem_conditionedCodes_iff g h C).mpr ⟨hC,hfits⟩,y,hfixed,hquery⟩
  erw [hlabels,hK,hV,hE] at hh
  exact hh

theorem every_bounded_fresh_path_query_cell {g h : Data} (p : FreshPath g h)
    (hg : LegalSymmetricWords.legalB g = true) (K V E : ℕ) (hd : p.length ≤ K)
    (caps : ∀ v ∈ p.vertices, (GraphAcceptance.nodes v).length ≤ V ∧ v.weighted_edges.length ≤ E) :
    ∃ r ∈ queryCells g h K V E,
      ∃ y : Fin (dimension K E) → ℝ, Motzkin.RealSolution r.cell y := by
  obtain ⟨C,hC,y,hfixed,hy⟩ := every_bounded_fresh_path_query p hg K V E hd caps
  exact ⟨pinnedRows g h C,Finset.mem_image.mpr ⟨C,hC,rfl⟩,y,hy⟩

/-- Pair-specific negative certification over the endpoint-filtered, endpoint-
capacity-pinned finite cell family. Unlike the labels-only bank this family
actually depends on BOTH graph dictionaries and BOTH rational capacity lists.
It is still one-way coverage; no arbitrary feasible-code CONNECT claim follows. -/
theorem query_all_cells_negative_excludes_path {g h : Data}
    (hg : LegalSymmetricWords.legalB g = true) (K V E : ℕ)
    (negative : ∀ r ∈ queryCells g h K V E,
      ∀ y : Fin (dimension K E) → ℝ, ¬ Motzkin.RealSolution r.cell y) :
    ¬ ∃ p : FreshPath g h, p.length ≤ K ∧
      ∀ v ∈ p.vertices, (GraphAcceptance.nodes v).length ≤ V ∧ v.weighted_edges.length ≤ E := by
  rintro ⟨p,hd,hcaps⟩
  obtain ⟨r,hr,y,hy⟩ := every_bounded_fresh_path_query_cell p hg K V E hd hcaps
  exact negative r hr y hy

end SixBirdsQGGR.Moves.BoundedCoverageQuery
