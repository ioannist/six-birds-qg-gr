import SixBirdsQGGR.Moves.BoundedCoverageQuery
import SixBirdsQGGR.Moves.RuleValidationSourcePass
import SixBirdsQGGR.Certificates.MotzkinRecordEncoding

/-!
P4527 ORIGINAL T7.DECISION/T7.RUNS depth-zero endpoint certificate route.
SOURCE ONLY, UNQUALIFIED pending primary compiler/export/axiom checks.

The frozen enriched census is an overapproximation. We reuse endpointMatch,
then recompute the finite structural matching dictionary and endpoint occurrence
slot map from one and the SAME actual finite Template Matching. This check uses
only support/terminal/occurrence combinatorics and indices, never capacities,
feasibility, an admission law or a candidate-to-Word converse. An actual source
extraction passes with its existing D.endpoint. No accepted code is rewritten.

For K=0, both E-slot blocks are pinned. Every coefficient of the SAME original
pinnedDecode is therefore zero. Failure of the exact weightedIsoB endpoint
comparison forces a nonzero constant in an ACTUAL endpoint equality row of each
retained code. Its equality multiplier is minus that bound, all other weights
are zero: balance=0 and boundary=-(bound)^2<0. Existing Motzkin/record encoding
theorems supply checker acceptance and original-real soundness.

Independent V/E bounds remain universal; there are no frozen numerical tier
caps or 19-pair run claims. No positive-depth realization, byte/CPython, global
separation, unrestricted P1 or manuscript claim occurs.
-/
noncomputable section
open scoped BigOperators Classical
namespace SixBirdsQGGR.Moves.EndpointCodeCertificates
open SixBirdsQGGR SourceGraphDecoding TerminalFixedWeightedKey
open AffineWordCells ConcreteAffineMoves ModuleUniqueBranches TerminalIsoCells TemplateSizeCaps
open FiniteSymbolicWordCensus SymbolicBaseCell RuleBaseDecoder
open LegalPathWordPresentation BoundedCoverageQuery RuleCodeValidation
open SixBirdsQGGR.Certificate

/-- Re-serialize an ACTUAL finite combinatorial matching, or reject dimensions.
No weight appears in Template, Matching or matchingCode. -/
def matchingCode? {labels : List String} {V E : ℕ} {g h : Data}
    (c : Matching (BoundedWordCells.stageTemplate g) (BoundedWordCells.stageTemplate h)) :
    Option (MatchingCode V E labels.length) :=
  if H : Fintype.card (BoundedWordCells.stageTemplate h).Vertex ≤ V ∧
      h.weighted_edges.length ≤ E ∧ h.boundary_nodes.length ≤ labels.length then
    some (matchingCode c H.1 H.2.1 H.2.2)
  else none

/-- Small endpoint-only filter. The existing finite checker is reused. The new
condition is a finite dictionary PREIMAGE test and exact slot recomputation,
not a supplied semantic/reconstruction law or a weighted-isomorphism test.
All three bijections, their inverse tables and every occurrence are retained.
For all-depth source extraction g is the final chronological graph; at K=0 it
is the initial graph too. -/
def EndpointRecomputed {labels : List String} {K V E : ℕ} {ID : Type*}
    (g h : Data) (C : Enriched labels K V E ID) : Prop :=
  endpointMatch C ∧
  endpointCode g labels V E = some (Code.stage C (Fin.last C.1.1.val)) ∧
  endpointCode h labels V E = some (Code.target C) ∧
  ∃ c : Matching (BoundedWordCells.stageTemplate g) (BoundedWordCells.stageTemplate h),
    matchingCode? (labels := labels) (V := V) (E := E) c = some C.1.2.2.2.2.2 ∧
    ∀ (a : Fin (C.stageCount (Fin.last C.1.1.val)).val) (i : Occurrence g),
      a.val = i.val → (C.2.2.2.1 a).val = (c.val.2.1 i).val

def endpointCodes (g h : Data) (labels : List String) (K V E : ℕ)
    (ID : Type*) [Fintype ID] : Finset (Enriched labels K V E ID) :=
  (conditionedCodes g h labels K V E ID).filter (EndpointRecomputed g h)

/-- The literal fixed-endpoint, capacity-free bounded protocol at depth zero. -/
def zeroQueryCodes (g h : Data) (V E : ℕ) :=
  endpointCodes g h g.boundaries 0 V E (BankID V E)

private theorem template_vertex_bound (g : Data) {V : ℕ}
    (hv : (GraphAcceptance.nodes g).length ≤ V) :
    Fintype.card (BoundedWordCells.stageTemplate g).Vertex ≤ V := by
  rw [template_vertex_count]
  exact ((source_counts _ g _ (BoundedWordCells.stage_presents g)).1).symm.le.trans hv

/-- Every ACTUAL extraction passes this endpoint-only filter, at every depth.
The hypotheses are the ordinary source shape/caps/selectors plus normal target
and nonempty final graph required by the EXISTING endpoint_match_source proof.
In an actual legal source word the original Uniform structure earns them. -/
theorem extract_endpoint_recomputed {N depth K V E : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID)
    (D : BoundedWordCells.Word N depth (Option ID)) (p : UniformWordCells.Patterns D)
    (hd : depth ≤ K)
    (hg : ∀ s, (D.graph s).boundaries = D.labels ∧ TerminalValid (D.graph s))
    (hb : ∀ s, (GraphAcceptance.nodes (D.graph s)).length ≤ V ∧
      (D.graph s).weighted_edges.length ≤ E)
    (hs : ∀ j, (D.step j).raw.schema.Selectors) (ht : TerminalValid D.target)
    (hn : BoundedWordCells.NormalShape D.target)
    (hne : (D.graph (Fin.last depth)).weighted_edges ≠ []) :
    EndpointRecomputed (D.graph (Fin.last depth)) D.target (extract P D p hd hg hb hs ht) := by
  refine ⟨RuleValidationSourcePass.endpoint_match_source P D p hd hg hb hs ht hn hne,
    ?_,?_,D.endpoint,?_,?_⟩
  · exact endpointCode_return (D.graph (Fin.last depth)) D.labels V E
      (hg _).2 (hg _).1 (hb _).1 (hb _).2
  · exact endpointCode_return D.target D.labels V E ht (target_labels D hg)
      (target_caps D hb).1 (target_caps D hb).2
  · dsimp only [matchingCode?]
    have hterm : D.target.boundary_nodes.length ≤ D.labels.length :=
      ((FiniteTopologyKey.terminal_tuple_length D.target ht).trans
        (congrArg List.length (target_labels D hg))).le
    rw [dif_pos ⟨template_vertex_bound D.target (target_caps D hb).1,
      (target_caps D hb).2,hterm⟩]
    rfl
  · intro a i hai
    have hai' : a = i := Fin.ext hai
    subst a
    rfl

/-- Filtered-family source coverage, with actual SAME pinned decoded cell
feasibility. No arbitrary code-to-Word implication is used. K=0 is separate
from the independent source V/E caps. This theorem is the Word bridge for the
physical endpoint-path consumer, rather than a metadata-sensitive comparison. -/
theorem zero_source_hits_filtered_query {N V E : ℕ}
    (D : BoundedWordCells.Word N 0 (Option (BankID V E))) (p : UniformWordCells.Patterns D)
    (hg : ∀ s, (D.graph s).boundaries = D.labels ∧ TerminalValid (D.graph s))
    (hb : ∀ s, (GraphAcceptance.nodes (D.graph s)).length ≤ V ∧
      (D.graph s).weighted_edges.length ≤ E)
    (hs : ∀ j, (D.step j).raw.schema.Selectors) (ht : TerminalValid D.target)
    (hn : BoundedWordCells.NormalShape D.target) (hne : (D.graph 0).weighted_edges ≠ [])
    (q : Fin N → ℚ)
    (hcoord : ∀ s, (D.coordinates s).evalReal (SourceFingerprintCells.realPoint q) = capacity (D.graph s))
    (htcoord : D.targetCoordinates.evalReal (SourceFingerprintCells.realPoint q) = capacity D.target)
    (hc : Motzkin.RealSolution (UniformWordCells.cell (boundedProtocol V E) D p)
      (SourceFingerprintCells.realPoint q)) :
    ∃ C ∈ zeroQueryCodes (D.graph 0) D.target V E,
      ∃ y : Fin (dimension 0 E) → ℝ,
        Motzkin.RealSolution (pinnedDecode (D.graph 0) D.target C) y := by
  let P := boundedProtocol V E
  let C := extract P D p (Nat.le_refl 0) hg hb hs ht
  have htrace : IsTrace D p C.1 :=
    wordSymbol_isTrace D p (Nat.le_refl 0) hg hb hs ht
  have hmem : C ∈ endpointCodes (D.graph 0) D.target D.labels 0 V E (BankID V E) := by
    apply Finset.mem_filter.mpr
    refine ⟨(mem_conditionedCodes_iff _ _ C).mpr
      ⟨extract_mem P D p (Nat.le_refl 0) hg hb hs ht,trace_endpointFits D p C htrace⟩,?_⟩
    exact extract_endpoint_recomputed P D p (Nat.le_refl 0) hg hb hs ht hn hne
  let y := (packCoordinates D 0 E).evalReal (SourceFingerprintCells.realPoint q)
  have hf : Motzkin.RealSolution C.decode y :=
    (pullback_realSolution_iff _ _ _).mp
      ((decode_extract_pullback P D p (Nat.le_refl 0) hg hb hs ht _).mpr hc)
  have hp : (pin (D.graph 0) D.target 0 E).evalReal y = y :=
    pin_actual_pack_fixed D 0 E (Nat.le_refl 0) q hcoord htcoord
  have hpinned : Motzkin.RealSolution (pinnedDecode (D.graph 0) D.target C) y := by
    apply (pinned_decode_semantics _ _ C y).mpr
    rw [hp]
    exact hf
  have hh : ∃ C ∈ endpointCodes (D.graph 0) D.target D.labels 0 V E (BankID V E),
      ∃ y : Fin (dimension 0 E) → ℝ,
        Motzkin.RealSolution (pinnedDecode (D.graph 0) D.target C) y := ⟨C,hmem,y,hpinned⟩
  let Answer (labels : List String) : Prop :=
    ∃ C ∈ endpointCodes (D.graph 0) D.target labels 0 V E (BankID V E),
      ∃ y : Fin (dimension 0 E) → ℝ,
        Motzkin.RealSolution (pinnedDecode (D.graph 0) D.target C) y
  change Answer (D.graph 0).boundaries
  exact Eq.mpr (congrArg Answer (hg 0).1) hh

private theorem endpointCode_count {labels : List String} {V E : ℕ}
    (g : Data) (S : StageCode labels V E)
    (h : endpointCode g labels V E = some S) : S.2.1.1.val = g.weighted_edges.length := by
  dsimp only [endpointCode] at h
  by_cases H : TerminalValid g ∧ g.boundaries = labels ∧
      (GraphAcceptance.nodes g).length ≤ V ∧ g.weighted_edges.length ≤ E
  · rw [dif_pos H] at h
    have he := Option.some.inj h
    exact (congrArg (fun T : StageCode labels V E => T.2.1.1.val) he).symm
  · rw [dif_neg H] at h
    cases h

/-- Structural matching plus ALL matching weights would construct the actual
WeightedIso. Thus failed weightedIsoB EARNS a concrete occurrence mismatch,
including empty-dimensional cases (an inhabited Fin 0 cannot be manufactured). -/
theorem noniso_matching_mismatch (g h : Data) (hiso : weightedIsoB g h = false)
    (c : Matching (BoundedWordCells.stageTemplate g) (BoundedWordCells.stageTemplate h)) :
    ∃ i : Occurrence g, actualWeights g i ≠ actualWeights h (c.val.2.1 i) := by
  by_contra hn
  have hw : ∀ i, actualWeights g i = actualWeights h (c.val.2.1 i) := by
    intro i
    by_contra hi
    exact hn ⟨i,hi⟩
  have hc := (source_weights_iff c (actualWeights g) (actualWeights h)).mpr hw
  have wi := sourceIso c g h (actualWeights g) (actualWeights h)
    (BoundedWordCells.stage_presents g) (BoundedWordCells.stage_presents h) hc
  have ht := (weightedIsoB_iff g h).mpr ⟨wi⟩
  rw [hiso] at ht
  cases ht

/-- The exact local affine maps already used by Enriched.endpoint. -/
def endpointLeft {labels : List String} {K V E : ℕ} {ID : Type*}
    (C : Enriched labels K V E ID) :=
  (linear (fun i : Fin (C.stageCount (Fin.last C.1.1.val)).val =>
    unitRow (liftIndex (Nat.le_of_lt_succ (C.stageCount _).isLt) i))).comp
      (C.input (Fin.last C.1.1.val))

def endpointRight {labels : List String} {K V E : ℕ} {ID : Type*}
    (C : Enriched labels K V E ID) :=
  (linear (fun i : Fin (C.stageCount (Fin.last C.1.1.val)).val => unitRow (C.2.2.2.1 i))).comp C.targetInput

def endpointLocalRow {labels : List String} {K V E : ℕ} {ID : Type*}
    (C : Enriched labels K V E ID) (i : Fin (C.stageCount (Fin.last C.1.1.val)).val) :=
  (enum (StageRow (fun _ : Unit => (C.stageCount (Fin.last C.1.1.val)).val))).symm ⟨(),i⟩

/-- The actual nested enum inverse inserts this endpoint row in decode's
existing equality list. No new row or surrogate cell is introduced. -/
def endpointRow {labels : List String} {K V E : ℕ} {ID : Type*}
    (C : Enriched labels K V E ID) (i : Fin (C.stageCount (Fin.last C.1.1.val)).val) :
    Fin C.decodedRows.equal :=
  (enum (StageRow (fun b : Enriched.Tag C.1.1.val => (C.blocks b).equal))).symm
    ⟨Sum.inl (2 : Fin 4),endpointLocalRow C i⟩

private theorem decode_endpoint_coeff {labels : List String} {K V E : ℕ} {ID : Type*}
    (C : Enriched labels K V E ID) (i : Fin (C.stageCount (Fin.last C.1.1.val)).val)
    (l : Fin (dimension K E)) :
    C.decode.eqCoeffs (endpointRow C i) l = C.endpoint.eqCoeffs (endpointLocalRow C i) l := by
  have hrow : (enum (StageRow (fun b : Enriched.Tag C.1.1.val => (C.blocks b).equal)))
      (endpointRow C i) = ⟨Sum.inl (2 : Fin 4),endpointLocalRow C i⟩ :=
    (enum (StageRow (fun b : Enriched.Tag C.1.1.val => (C.blocks b).equal))).apply_symm_apply _
  dsimp only [Enriched.decode,stack]
  erw [hrow]
  change (pullback (Affine.identity _) C.endpoint).eqCoeffs (endpointLocalRow C i) l = _
  dsimp only [pullback,pullCoeffs,Affine.identity]
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

private theorem decode_endpoint_bound {labels : List String} {K V E : ℕ} {ID : Type*}
    (C : Enriched labels K V E ID) (i : Fin (C.stageCount (Fin.last C.1.1.val)).val) :
    C.decode.eqBounds (endpointRow C i) = C.endpoint.eqBounds (endpointLocalRow C i) := by
  have hrow : (enum (StageRow (fun b : Enriched.Tag C.1.1.val => (C.blocks b).equal)))
      (endpointRow C i) = ⟨Sum.inl (2 : Fin 4),endpointLocalRow C i⟩ :=
    (enum (StageRow (fun b : Enriched.Tag C.1.1.val => (C.blocks b).equal))).apply_symm_apply _
  dsimp only [Enriched.decode,stack]
  erw [hrow]
  change (pullback (Affine.identity _) C.endpoint).eqBounds (endpointLocalRow C i) = _
  dsimp only [pullback,pullBound,Affine.identity,Motzkin.rowValueQ]
  simp only [mul_zero,Finset.sum_const_zero,sub_zero]

private theorem pin_zero_coeff (g h : Data) (E : ℕ) (q l : Fin (dimension 0 E)) :
    (pin g h 0 E).coeff q l = 0 := by
  have hs := (enum (Slot 0 E) q).1.isLt
  dsimp only [pin]
  by_cases hz : (enum (Slot 0 E) q).1.val = 0
  · rw [if_pos hz]
  · have ht : (enum (Slot 0 E) q).1.val = 0 + 1 := by omega
    rw [if_neg hz,if_pos ht]

private theorem pin_bias_slot (g h : Data) (K E : ℕ) (s : Fin (K+2)) (j : Fin E) :
    (pin g h K E).bias (slotIndex s j) =
      if s.val = 0 then paddedWeight g j
      else if s.val = K+1 then paddedWeight h j else 0 := by
  dsimp only [pin,slotIndex]
  simp only [Equiv.apply_symm_apply]

/-- Literal all-row coefficient return, including dimension0: K0 pinning
annihilates every coefficient of the ORIGINAL pinned decoded cell. -/
theorem pinned_zero_coefficients {labels : List String} {V E : ℕ} {ID : Type*}
    (g h : Data) (C : Enriched labels 0 V E ID)
    (r : Fin C.decodedRows.equal) (l : Fin (dimension 0 E)) :
    (pinnedDecode g h C).eqCoeffs r l = 0 := by
  dsimp only [pinnedDecode]
  simp only [pullback_eq_coeff,pin_zero_coeff,mul_zero,Finset.sum_const_zero]

private theorem left_projection {labels : List String} {K V E : ℕ} {ID : Type*}
    (C : Enriched labels K V E ID) :
    endpointLeft C = projection (stageSlot (Nat.le_of_lt_succ C.1.1.isLt) (Fin.last C.1.1.val))
      (Nat.le_of_lt_succ (C.stageCount _).isLt) := by
  apply Affine.ext_of_evalReal
  intro y
  funext i
  dsimp only [endpointLeft,Enriched.input]
  rw [Affine.evalReal_comp,linear_eval,unitRow_eval,projection_eval,projection_eval] <;> rfl

private theorem right_projection {labels : List String} {K V E : ℕ} {ID : Type*}
    (C : Enriched labels K V E ID) :
    endpointRight C = linear (fun i => unitRow (slotIndex (targetSlot K) (C.2.2.2.1 i))) := by
  apply Affine.ext_of_evalReal
  intro y
  funext i
  dsimp only [endpointRight,Enriched.targetInput]
  rw [Affine.evalReal_comp,linear_eval,unitRow_eval,projection_eval,linear_eval,unitRow_eval] <;> rfl

private theorem pinned_endpoint_bias_formula {labels : List String} {K V E : ℕ} {ID : Type*}
    (g h : Data) (C : Enriched labels K V E ID)
    (i : Fin (C.stageCount (Fin.last C.1.1.val)).val) :
    (pinnedDecode g h C).eqBounds (endpointRow C i) =
      ((endpointRight C).comp (pin g h K E)).bias i -
      ((endpointLeft C).comp (pin g h K E)).bias i := by
  dsimp only [pinnedDecode]
  rw [pullback_eq_bound,decode_endpoint_bound]
  have he : C.decode.eqCoeffs (endpointRow C i) = C.endpoint.eqCoeffs (endpointLocalRow C i) :=
    funext (decode_endpoint_coeff C i)
  rw [he]
  change C.endpoint.eqBounds (endpointLocalRow C i) -
    Motzkin.rowValueQ (C.endpoint.eqCoeffs (endpointLocalRow C i)) (pin g h K E).bias = _
  dsimp only [Enriched.endpoint,equationCell,endpointLocalRow]
  simp only [Equiv.apply_symm_apply]
  change (endpointRight C).bias i - (endpointLeft C).bias i -
    (∑ j, ((endpointLeft C).coeff i j - (endpointRight C).coeff i j) * (pin g h K E).bias j) = _
  dsimp only [Affine.comp,Motzkin.rowValueQ]
  simp only [sub_mul,Finset.sum_sub_distrib]
  ring

/-- Exact rational bound on the selected ORIGINAL row after depth-zero pinning.
This is a row identity, stronger than infeasibility or evaluation at one point. -/
theorem pinned_endpoint_bound_zero {labels : List String} {V E : ℕ} {ID : Type*}
    (g h : Data) (C : Enriched labels 0 V E ID)
    (i : Fin (C.stageCount (Fin.last C.1.1.val)).val) :
    (pinnedDecode g h C).eqBounds (endpointRow C i) =
      paddedWeight h (C.2.2.2.1 i) -
      paddedWeight g (liftIndex (Nat.le_of_lt_succ (C.stageCount _).isLt) i) := by
  have hd : C.1.1.val = 0 := by have h := C.1.1.isLt; omega
  have hslot : stageSlot (Nat.le_of_lt_succ C.1.1.isLt) (Fin.last C.1.1.val) =
      (0 : Fin 2) := by apply Fin.ext; simp only [stageSlot,Fin.val_last,Fin.val_zero]; exact hd
  rw [pinned_endpoint_bias_formula,left_projection,right_projection]
  dsimp only [Affine.comp,linear,SymbolicBaseCell.projection]
  rw [unitRow_evalQ,unitRow_evalQ]
  rw [hslot,pin_bias_slot,pin_bias_slot]
  dsimp only [liftIndex]
  simp only [targetSlot,Fin.val_zero,zero_add,add_zero,one_ne_zero,if_false,if_true]

/-- Main endpoint bridge: a retained K0 code at nonisomorphic physical endpoints
has an earned nonzero constant equality row. No mismatch or infeasibility is a
premise. All dimensions and unused padded coordinates are retained. -/
theorem retained_noniso_constant_row {labels : List String} {V E : ℕ} {ID : Type*}
    (g h : Data) (hiso : weightedIsoB g h = false) (C : Enriched labels 0 V E ID)
    (hc : EndpointRecomputed g h C) :
    ∃ r : Fin C.decodedRows.equal,
      (∀ l, (pinnedDecode g h C).eqCoeffs r l = 0) ∧
      (pinnedDecode g h C).eqBounds r ≠ 0 := by
  obtain ⟨_,hg,_,c,_,hslots⟩ := hc
  have hn : (C.stageCount (Fin.last C.1.1.val)).val = g.weighted_edges.length :=
    endpointCode_count g _ hg
  obtain ⟨i,hi⟩ := noniso_matching_mismatch g h hiso c
  let a : Fin (C.stageCount (Fin.last C.1.1.val)).val := Fin.cast hn.symm i
  have ha : a.val = i.val := rfl
  have hmap := hslots a i ha
  have hgpad : paddedWeight g (liftIndex (Nat.le_of_lt_succ (C.stageCount _).isLt) a) = actualWeights g i := by
    have hil : (liftIndex (Nat.le_of_lt_succ (C.stageCount _).isLt) a).val < g.weighted_edges.length := by
      simpa only [liftIndex,ha] using i.isLt
    simp only [paddedWeight,dif_pos hil]
    congr 1
  have hhpad : paddedWeight h (C.2.2.2.1 a) = actualWeights h (c.val.2.1 i) := by
    have hil : (C.2.2.2.1 a).val < h.weighted_edges.length := by
      rw [hmap]
      exact (c.val.2.1 i).isLt
    simp only [paddedWeight,dif_pos hil]
    congr 1
    exact Fin.ext hmap
  refine ⟨endpointRow C a,pinned_zero_coefficients g h C _,?_⟩
  rw [pinned_endpoint_bound_zero,hgpad,hhpad]
  exact sub_ne_zero.mpr hi.symm

/-- Explicit one-row signed equality weights; weak/strict weights vanish. -/
def equalityWeights {n m k e : ℕ} (A : Motzkin.Cell n m k e) (r : Fin e) :
    Motzkin.Multipliers m k e :=
  ⟨fun _ => 0,fun _ => 0,fun j => if j = r then -A.eqBounds r else 0⟩

private theorem equalityWeights_checked {n m k e : ℕ} (A : Motzkin.Cell n m k e)
    (r : Fin e) (hzero : ∀ l, A.eqCoeffs r l = 0) (hne : A.eqBounds r ≠ 0) :
    Motzkin.certificateCheck A (equalityWeights A r) = true := by
  have hb : Motzkin.boundary A (equalityWeights A r) = -(A.eqBounds r)^2 := by
    simp [Motzkin.boundary,equalityWeights,ite_mul,pow_two]
  have hneg : Motzkin.boundary A (equalityWeights A r) < 0 := by
    rw [hb]
    nlinarith [sq_pos_of_ne_zero hne]
  apply (Motzkin.certificateCheck_iff _ _).mpr
  refine ⟨fun _ => le_refl 0,fun _ => le_refl 0,?_,le_of_lt hneg,Or.inl hneg⟩
  intro l
  simp [Motzkin.balance,equalityWeights,ite_mul,hzero l]

/-- Exact certificate endpoint for EVERY retained K0 fixed-endpoint code.
The same original pinnedRows.cell is checked, encoded and excluded over REALS.
No whole census is executed and no endpoint-isomorphism failure is assumed for
the frozen 19 pairs until their actual data/checks are supplied by the runner. -/
theorem zero_query_exact_certificates (g h : Data) (V E : ℕ)
    (hiso : weightedIsoB g h = false)
    (C : Enriched g.boundaries 0 V E (BankID V E))
    (hC : C ∈ zeroQueryCodes g h V E) :
    let R := pinnedRows g h C
    ∃ r : Fin R.equal,
      (∀ l, R.cell.eqCoeffs r l = 0) ∧ R.cell.eqBounds r ≠ 0 ∧
      Motzkin.certificateCheck R.cell (equalityWeights R.cell r) = true ∧
      SixBirdsQGGR.Certificate.MotzkinRecord.accepts
        (MotzkinRecordEncoding.encode R.cell (equalityWeights R.cell r)) = true ∧
      ¬ ∃ y : Fin (dimension 0 E) → ℝ, Motzkin.RealSolution R.cell y := by
  have hc : EndpointRecomputed g h C := (Finset.mem_filter.mp hC).2
  obtain ⟨r,hz,hn⟩ := retained_noniso_constant_row g h hiso C hc
  have hcheck := equalityWeights_checked (pinnedDecode g h C) r hz hn
  have hencoded := MotzkinRecordEncoding.checked_original_encodes (pinnedDecode g h C)
    (equalityWeights (pinnedDecode g h C) r) hcheck
  exact ⟨r,hz,hn,hcheck,hencoded.1,hencoded.2⟩

end SixBirdsQGGR.Moves.EndpointCodeCertificates
