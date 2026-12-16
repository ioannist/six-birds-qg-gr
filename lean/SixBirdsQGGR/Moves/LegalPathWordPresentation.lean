import SixBirdsQGGR.Moves.UniformWordCells
import SixBirdsQGGR.Moves.SymbolicBaseCell
import SixBirdsQGGR.Moves.InverseFootprintSizeBounds
import Mathlib.Data.Fin.Tuple.Basic

/-!
P4420 SOURCE ONLY. Original T7.COVERAGE: actual fresh-Primitive chronological
paths -> actual Word data -> accepted Uniform cell at its rational source
point. Both directions use the actual admitted forward action in its source
orientation; no inverse affine function is invented. Reverse protocol coverage
is an explicit capacity-free matcher condition, not assumed cell feasibility.

The historical literal-name Quiver.Path is linked separately under SourceFresh;
this is NOT the main science premise or a restriction on old String labels.
P4416 supplies padded base coordinates; no decoding or coordinate proof is
reimplemented. No Lean/lake/objects/tests/reviews/subagents/canonical edits.
-/
noncomputable section
open scoped BigOperators Classical
namespace SixBirdsQGGR.Moves.LegalPathWordPresentation
open SixBirdsQGGR SourceGraphDecoding TerminalFixedWeightedKey
open AffineWordCells ConcreteAffineMoves ModuleUniqueBranches FreshAffineSchema
open TemplateSizeCaps TerminalIsoCells FixedInverseTemplates
variable {g h k : Data} {ID : Type*} [Fintype ID]

def zeroPoint : Fin 0 → ℚ := fun j => Fin.elim0 j
def coordinate (g : Data) : Affine 0 g.weighted_edges.length := FixedInverseWordCells.constantCoordinates g
theorem coordinate_eval (g : Data) (x : Fin 0 → ℝ) : (coordinate g).evalReal x = capacity g :=
  FixedInverseWordCells.constantCoordinates_eval g x

/-- Pure fixed-template condition for reverse letters. No real vector, cut,
retained mask, Word or cell law occurs here. Forward letters require none. -/
def Covers (P : FixedInverseWordCells.Protocol ID) (p : FreshEquivariantGenerators.Primitive g h) : Prop :=
  ∀ s : Schema g, s.move = p.move → s.Selectors →
    ∃ id ∈ P.allowed, Matches (P.templates id) (erase g) (eraseSchema s)

/-- Actual compatible-schema erasure is independent of cost branch and full
assignment choice. No String-order restriction is imposed on old names. -/
theorem erasure_invariant (vg : GraphAcceptance.Valid g) (s t : Schema g)
    (hm : s.move = t.move) (hs : s.Selectors) (ht : t.Selectors) : eraseSchema s = eraseSchema t := by
  cases s <;> cases t <;> dsimp only [Schema.move] at hm <;> try (solve | cases hm)
  case series.series z a b c z' a' b' c' =>
    have hz : z = z' := by injection hm with he
    subst z'
    have hl := hs.2.2.symm.trans ht.2.2
    have inj : Function.Injective g.weighted_edges.get :=
      (List.Nodup.of_map _ vg.2.2.2.1).injective_get
    have ha : a = a' := inj (List.cons.inj hl).1
    have hb : b = b' := inj (List.cons.inj (List.cons.inj hl).2).1
    subst a'
    subst b'
    rfl
  case module.module M u v j M' u' v' j' =>
    have hM : M = M' := by injection hm with he
    subst M'
    have hl := hs.2.2.2.1.symm.trans ht.2.2.2.1
    have hu : u = u' := (List.cons.inj hl).1
    have hv : v = v' := (List.cons.inj (List.cons.inj hl).2).1
    subst u'
    subst v'
    rfl
  case zeroColumn.zeroColumn a z a' z' =>
    injection hm with ha hz
    dsimp only [eraseSchema]
    rw [ha,hz]
  case inseparable.inseparable u v z u' v' z' =>
    cases hm
    rfl
  case delta.delta u v w z a b c u' v' w' z' a' b' c' =>
    cases hm
    rfl
  case star.star z u v w a b c z' u' v' w' a' b' c' =>
    have hz : z = z' := by injection hm with he
    subst z'
    have hl := congrArg (List.map Prod.fst) (hs.2.2.1.symm.trans ht.2.2.1)
    simp only [List.map_cons,List.map_nil] at hl
    have hu : u = u' := (List.cons.inj hl).1
    have hv : v = v' := (List.cons.inj (List.cons.inj hl).2).1
    have hw : w = w' := (List.cons.inj (List.cons.inj (List.cons.inj hl).2).2).1
    subst u'
    subst v'
    subst w'
    rfl

/-- Existence of an allowed fixed template at an actual compatible schema.
The source schema existence itself is earned from the primitive below. -/
def ReverseEligible (P : FixedInverseWordCells.Protocol ID)
    (p : FreshEquivariantGenerators.Primitive g h) : Prop :=
  ∃ s : Schema g, s.move = p.move ∧ s.Selectors ∧
    ∃ id ∈ P.allowed, Matches (P.templates id) (erase g) (eraseSchema s)

theorem covers_iff_reverseEligible (P : FixedInverseWordCells.Protocol ID)
    (p : FreshEquivariantGenerators.Primitive g h) : Covers P p ↔ ReverseEligible P p := by
  constructor
  · intro hc
    obtain ⟨s,hm,hs,bs,hpost,hraw,hbuild,hcell,hout,hrows⟩ := primitive_affine_extraction p
    exact ⟨s,hm,hs,hc s hm hs⟩
  · rintro ⟨s,hm,hs,id,hi,hmatch⟩ t htm ht
    refine ⟨id,hi,?_⟩
    rw [erasure_invariant p.structural.1 t s (htm.trans hm.symm) ht hs]
    exact hmatch

/-- Exact comparison with the existing global protocol gate at ANY actual
compatible selected schema; erasure invariance pays the forall strength. -/
theorem allowed_reverse_iff (P : FixedInverseWordCells.Protocol ID)
    (p : FreshEquivariantGenerators.Primitive g h) (s : Schema g)
    (hm : s.move = p.move) (hs : s.Selectors) :
    (∃ id : Option ID, FixedInverseWordCells.AllowedAt P (true,id,erase g,eraseSchema s)) ↔ ReverseEligible P p := by
  constructor
  · rintro ⟨id,hid⟩
    change ∃ i, id = some i ∧ i ∈ P.allowed ∧ Matches (P.templates i) (erase g) (eraseSchema s) at hid
    obtain ⟨i,_,hi,hmatch⟩ := hid
    exact ⟨s,hm,hs,i,hi,hmatch⟩
  · intro he
    obtain ⟨i,hi,hmatch⟩ := ((covers_iff_reverseEligible P p).mpr he) s hm hs
    exact ⟨some i,i,rfl,hi,hmatch⟩

/-- ONE actual finite capacity-free protocol, fixed from independent V/E alone. -/
abbrev BankID (V E : ℕ) := ↥(BoundedInverseTemplateBank.bank (V+4) E (max E 3))
def boundedProtocol (V E : ℕ) : FixedInverseWordCells.Protocol (BankID V E) where
  allowed := Finset.univ
  templates := fun id => id.val

theorem bounded_covers (V E : ℕ) (p : FreshEquivariantGenerators.Primitive g h)
    (hv : (GraphAcceptance.nodes g).length ≤ V) (he : g.weighted_edges.length ≤ E) :
    Covers (boundedProtocol V E) p := by
  intro s _ hs
  obtain ⟨patch,hpatch,T,hT,hmatch⟩ := InverseFootprintSizeBounds.schema_covered V E g s hs hv he
  exact ⟨⟨T,hT⟩,Finset.mem_univ _,patch,hpatch,hmatch⟩

theorem primitive_legal (p : FreshEquivariantGenerators.Primitive g h) :
    LegalSymmetricWords.legalB g = true ∧ LegalSymmetricWords.legalB h = true := by
  constructor
  · exact (LegalSymmetricWords.legalB_iff g).mpr ⟨(GraphAcceptance.structuralB_iff g).mpr p.structural.1,p.unique.1⟩
  · exact (LegalSymmetricWords.legalB_iff h).mpr ⟨(GraphAcceptance.structuralB_iff h).mpr p.structural.2,p.unique.2⟩

/-- Actual extraction: all source selectors, raw branch/normalization, output
matching and eligibility are EARNED from the primitive, not supplied fields. -/
theorem primitive_letter (p : FreshEquivariantGenerators.Primitive g h) :
    ∃ (a : BoundedWordCells.Step g h) (cut : UniformSchemaEligibility.Cuts g),
      a.raw.schema.move = p.move ∧ a.raw.schema.Selectors ∧
      Motzkin.RealSolution (pullback (coordinate g) a.raw.schema.branch) (SourceFingerprintCells.realPoint zeroPoint) ∧
      Motzkin.RealSolution (NormalizedSourceCells.cell (a.raw.schema.rawMap.comp (coordinate g))
        a.raw.schema.rawFrame a.raw.retained) (SourceFingerprintCells.realPoint zeroPoint) ∧
      Motzkin.RealSolution (TerminalIsoCells.cell a.matching (a.raw.map.comp (coordinate g)) (coordinate h))
        (SourceFingerprintCells.realPoint zeroPoint) ∧
      Motzkin.RealSolution (UniformSchemaEligibility.cell a.raw.schema cut (coordinate g) a.raw.retained)
        (SourceFingerprintCells.realPoint zeroPoint) := by
  obtain ⟨s,hm,hs,bs,hpost,hraw,hbuild,hcell,hout,hrows⟩ := primitive_affine_extraction p
  let raw : BoundedWordCells.RawChoice g := ⟨s,s.retained⟩
  have hpresent : raw.template.Presents h (rationalEval raw.map (actualWeights g)) := by
    rw [hout]
    exact raw.presents_output (actualWeights g)
  obtain ⟨c,hc⟩ := sourceIso_covered h h (rationalEval raw.map (actualWeights g)) (actualWeights h)
    hpresent (BoundedWordCells.stage_presents h) (WeightedIso.refl h)
  obtain ⟨cut,_,hcut⟩ := SourceSignatureCells.source_pattern_exists g g.boundaries rfl p.structural.1.2.1 p.unique.1
  refine ⟨⟨raw,c⟩,cut,hm,hs,?_,?_,?_,?_⟩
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
      (congrArg (fun q : ℚ => (q : ℝ)) ((source_weights_iff c _ _).mp hc j))
  · apply (UniformSchemaEligibility.source_cell_iff s cut (coordinate g) s.retained zeroPoint
      (coordinate_eval _ _) p.structural.1.2.2.2.1).mpr
    refine ⟨hcut,bs,hcell,hs,?_⟩
    change s.postcheck s.normalizedData
    exact hout ▸ hpost

section Sequence
variable {n : ℕ} (G : Fin (n+1) → Data) (reverse : Fin n → Bool)
  (act : ∀ j, FreshEquivariantGenerators.Primitive
    (G (BoundedWordCells.forwardSource reverse j)) (G (BoundedWordCells.forwardTarget reverse j)))

include reverse act

theorem adjacent_legal (j : Fin n) :
    LegalSymmetricWords.legalB (G j.castSucc) = true ∧ LegalSymmetricWords.legalB (G j.succ) = true := by
  have hh := primitive_legal (act j)
  cases hr : reverse j
  · simpa only [BoundedWordCells.forwardSource,BoundedWordCells.forwardTarget,hr,Bool.false_eq_true,if_false] using hh
  · simpa only [BoundedWordCells.forwardSource,BoundedWordCells.forwardTarget,hr,if_true] using hh.symm

theorem adjacent_labels (j : Fin n) : (G j.castSucc).boundaries = (G j.succ).boundaries := by
  have hh := (act j).labels
  cases hr : reverse j
  · simpa only [BoundedWordCells.forwardSource,BoundedWordCells.forwardTarget,hr,Bool.false_eq_true,if_false] using hh
  · simpa only [BoundedWordCells.forwardSource,BoundedWordCells.forwardTarget,hr,if_true] using hh.symm

theorem adjacent_fingerprint (j : Fin n) :
    GraphAcceptance.fingerprint (GraphAcceptance.analyze (G j.castSucc)) =
      GraphAcceptance.fingerprint (GraphAcceptance.analyze (G j.succ)) := by
  have hh := ((FreshEquivariantGenerators.guardB_iff _ _).mp (act j).guard).2.2
  cases hr : reverse j
  · simpa only [BoundedWordCells.forwardSource,BoundedWordCells.forwardTarget,hr,Bool.false_eq_true,if_false] using hh
  · simpa only [BoundedWordCells.forwardSource,BoundedWordCells.forwardTarget,hr,if_true] using hh.symm

theorem stage_legal (h0 : LegalSymmetricWords.legalB (G 0) = true) :
    ∀ s, LegalSymmetricWords.legalB (G s) = true :=
  Fin.cases h0 (fun j => (adjacent_legal G reverse act j).2)

theorem stage_labels : ∀ s, (G 0).boundaries = (G s).boundaries := by
  intro s
  induction s using Fin.induction with
  | zero => rfl
  | succ j ih => exact ih.trans (adjacent_labels G reverse act j)

theorem stage_fingerprint : ∀ s,
    GraphAcceptance.fingerprint (GraphAcceptance.analyze (G 0)) = GraphAcceptance.fingerprint (GraphAcceptance.analyze (G s)) := by
  intro s
  induction s using Fin.induction with
  | zero => rfl
  | succ j ih => exact ih.trans (adjacent_fingerprint G reverse act j)

theorem all_guards (h0 : LegalSymmetricWords.legalB (G 0) = true) :
    ∀ s t, FreshEquivariantGenerators.semanticGuardB (G s) (G t) = true := by
  intro s t
  have ls := stage_legal G reverse act h0 s
  have lt := stage_legal G reverse act h0 t
  dsimp only [FreshEquivariantGenerators.semanticGuardB]
  simp only [Bool.and_eq_true,GraphAcceptance.structuralB_iff]
  exact ⟨⟨LegalSymmetricWords.legal_valid _ ls,LegalSymmetricWords.legal_valid _ lt⟩,
    (FreshEquivariantGenerators.guardB_iff _ _).mpr
      ⟨LegalSymmetricWords.legal_analysis_unique _ ls,LegalSymmetricWords.legal_analysis_unique _ lt,
        (stage_fingerprint G reverse act s).symm.trans (stage_fingerprint G reverse act t)⟩⟩

/-- Main actual action-sequence return. The input carries only original graph
data and actual accepted primitives, NEVER Word/source/cell realization laws.
V/E caps are independent at EVERY chronological vertex, including both ends. -/
theorem sequence_word (P : FixedInverseWordCells.Protocol ID)
    (h0 : LegalSymmetricWords.legalB (G 0) = true) (K V E : ℕ) (hd : n ≤ K)
    (caps : ∀ s, (GraphAcceptance.nodes (G s)).length ≤ V ∧ (G s).weighted_edges.length ≤ E)
    (covered : ∀ j, reverse j = true → Covers P (act j)) :
    ∃ (D : BoundedWordCells.Word 0 n (Option ID)) (cuts : UniformWordCells.Patterns D),
      D.graph = G ∧ D.reverse = reverse ∧ D.target = G (Fin.last n) ∧
      D.maxDepth = K ∧ D.maxVertices = V ∧ D.maxEdges = E ∧
      (∀ s, (D.coordinates s).evalReal (SourceFingerprintCells.realPoint zeroPoint) = capacity (D.graph s)) ∧
      D.targetCoordinates.evalReal (SourceFingerprintCells.realPoint zeroPoint) = capacity D.target ∧
      (∀ j, (D.step j).raw.schema.move = (act j).move) ∧
      Motzkin.RealSolution (UniformWordCells.cell P D cuts) (SourceFingerprintCells.realPoint zeroPoint) := by
  let a (j : Fin n) := Classical.choose (primitive_letter (act j))
  let cut (j : Fin n) := Classical.choose (Classical.choose_spec (primitive_letter (act j)))
  have props (j : Fin n) := Classical.choose_spec (Classical.choose_spec (primitive_letter (act j)))
  have hmove (j : Fin n) := (props j).1
  have hsel (j : Fin n) := (props j).2.1
  have hb (j : Fin n) := (props j).2.2.1
  have hn (j : Fin n) := (props j).2.2.2.1
  have hm (j : Fin n) := (props j).2.2.2.2.1
  have he (j : Fin n) := (props j).2.2.2.2.2
  have id_exists : ∀ j, ∃ id : Option ID, FixedInverseWordCells.AllowedAt P
      (reverse j,id,erase (G (BoundedWordCells.forwardSource reverse j)),eraseSchema (a j).raw.schema) := by
    intro j
    cases hr : reverse j
    · refine ⟨none,?_⟩
      rfl
    · obtain ⟨id,hi,hmatch⟩ := covered j hr (a j).raw.schema (hmove j) (hsel j)
      refine ⟨some id,?_⟩
      exact ⟨id,rfl,hi,hmatch⟩
  let ids (j : Fin n) : Option ID := Classical.choose (id_exists j)
  have hids (j : Fin n) := Classical.choose_spec (id_exists j)
  let D : BoundedWordCells.Word 0 n (Option ID) :=
    { graph := G, labels := (G 0).boundaries, coordinates := fun s => coordinate (G s)
      chosen := SourceFingerprintCells.chosenAt G (G 0).boundaries
      reverse := reverse, step := a, target := G (Fin.last n), targetCoordinates := coordinate (G (Fin.last n))
      endpoint := BoundedWordCells.identityMatching (BoundedWordCells.stageTemplate (G (Fin.last n)))
      maxDepth := K, maxVertices := V, maxEdges := E
      inverseIDs := Finset.univ, inverseID := ids, inverseRegistry := fun j _ => (a j).raw }
  have hlegal := stage_legal G reverse act h0
  have hshape : ∀ s, SourceFingerprintCells.OrdinaryStructure (G s) := by
    intro s
    have vs := LegalSymmetricWords.legal_valid _ (hlegal s)
    exact ⟨vs.1,vs.2.2.1,vs.2.2.2.1,vs.2.2.2.2⟩
  have hsource : Motzkin.RealSolution (SourceFingerprintCells.cell G (G 0).boundaries
      (fun s => coordinate (G s))) (SourceFingerprintCells.realPoint zeroPoint) :=
    (SourceFingerprintCells.source_semanticGuard_iff G (G 0).boundaries
      (fun s => (stage_labels G reverse act s).symm) (fun s => coordinate (G s)) zeroPoint
      (fun s => coordinate_eval _ _) hshape).mpr (all_guards G reverse act h0)
  have hnative := (SourceFingerprintCells.cell_iff_native _ _ _ _).mp hsource
  have hstruct : FixedInverseWordCells.Structure D := by
    refine ⟨?_,?_,hd⟩
    · intro s
      exact ⟨(stage_labels G reverse act s).symm,(hshape s).1,(hshape s).2.1,(hshape s).2.2.1⟩
    · exact ⟨(hshape (Fin.last n)).1,(hshape (Fin.last n)).2.1,(hshape (Fin.last n)).2.2.1⟩
  have hbase : Motzkin.RealSolution (FixedInverseWordCells.cell P D) (SourceFingerprintCells.realPoint zeroPoint) := by
    apply (FixedInverseWordCells.cell_iff P D _).mpr
    refine ⟨⟨hnative.1,hnative.2,?_,?_,?_,?_,?_,hstruct⟩,hids⟩
    · intro j
      exact ((a j).raw.schema.branch_iff _).mp ((pullback_realSolution_iff _ _ _).mp (hb j))
    · intro j
      exact (NormalizedSourceCells.cell_iff _ _ _ _).mp (hn j)
    · intro j
      have hj := (TerminalIsoCells.cell_realSolution_iff _ _ _ _).mp (hm j)
      simpa only [Affine.evalReal_comp] using hj
    · intro j
      rfl
    · intro s
      exact (source_caps_iff (BoundedWordCells.stageTemplate (G s)) (G s) (actualWeights (G s))
        (BoundedWordCells.stage_presents _) V E).mpr (caps s)
  refine ⟨D,cut,rfl,rfl,rfl,rfl,rfl,rfl,fun s => coordinate_eval _ _,coordinate_eval _ _,hmove,?_⟩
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

/-- Empty inverse IDs retain arbitrary positive-depth all-forward behavior.
Every raw map is still an actual six-family map; no inverse ID is fabricated. -/
theorem empty_inverse_forward {n : ℕ} (G : Fin (n+1) → Data)
    (act : ∀ j : Fin n, FreshEquivariantGenerators.Primitive (G j.castSucc) (G j.succ))
    (h0 : LegalSymmetricWords.legalB (G 0) = true) (K V E : ℕ) (hd : n ≤ K)
    (caps : ∀ s, (GraphAcceptance.nodes (G s)).length ≤ V ∧ (G s).weighted_edges.length ≤ E) :
    ∃ (D : BoundedWordCells.Word 0 n (Option (Fin 0))) (cuts : UniformWordCells.Patterns D),
      D.reverse = (fun _ => false) ∧
      Motzkin.RealSolution (UniformWordCells.cell FixedInverseWordCells.emptyProtocol D cuts)
        (SourceFingerprintCells.realPoint zeroPoint) := by
  obtain ⟨D,cut,hG,hr,ht,hK,hV,hE,hcoord,htcoord,hm,hcell⟩ :=
    sequence_word G (fun _ => false) act FixedInverseWordCells.emptyProtocol h0 K V E hd caps
      (fun _ h => Bool.noConfusion h)
  exact ⟨D,cut,hr,hcell⟩

/-- A constructed rational point in P4416's fixed padded base chart. This is a
conclusion predicate, never an assumed source/cell law on a path. -/
def BaseReturn {n : ℕ} (P : FixedInverseWordCells.Protocol ID)
    (D : BoundedWordCells.Word 0 n (Option ID)) (cuts : UniformWordCells.Patterns D) : Prop :=
  ∃ (hd : n ≤ D.maxDepth) (he : ∀ s, (D.graph s).weighted_edges.length ≤ D.maxEdges)
      (q : Fin (SymbolicBaseCell.dimension D.maxDepth D.maxEdges) → ℚ),
    Motzkin.RealSolution (SymbolicBaseCell.baseCell P D cuts hd he) (SourceFingerprintCells.realPoint q) ∧
    (∀ s, (SymbolicBaseCell.projection (SymbolicBaseCell.stageSlot hd s) (he s)).evalReal
      (SourceFingerprintCells.realPoint q) = capacity (D.graph s)) ∧
    (SymbolicBaseCell.projection (SymbolicBaseCell.targetSlot D.maxDepth)
      (SymbolicBaseCell.target_edge_cap D he)).evalReal (SourceFingerprintCells.realPoint q) = capacity D.target ∧
    ∀ x : Fin 0 → ℝ,
      Motzkin.RealSolution (pullback (SymbolicBaseCell.packCoordinates D D.maxDepth D.maxEdges)
        (SymbolicBaseCell.baseCell P D cuts hd he)) x ↔
      Motzkin.RealSolution (UniformWordCells.cell P D cuts) x

theorem base_point_return {n : ℕ} (P : FixedInverseWordCells.Protocol ID)
    (D : BoundedWordCells.Word 0 n (Option ID)) (cuts : UniformWordCells.Patterns D)
    (hs : ∀ s, (D.coordinates s).evalReal (SourceFingerprintCells.realPoint zeroPoint) = capacity (D.graph s))
    (ht : D.targetCoordinates.evalReal (SourceFingerprintCells.realPoint zeroPoint) = capacity D.target)
    (hne : ∀ s, (D.graph s).weighted_edges ≠ [])
    (hc : Motzkin.RealSolution (UniformWordCells.cell P D cuts) (SourceFingerprintCells.realPoint zeroPoint)) :
    BaseReturn P D cuts := by
  obtain ⟨hd,he,c,hcensus,htrace,hbase,hstage,htarget,hpull⟩ :=
    SymbolicBaseCell.actual_source_base_return P D cuts zeroPoint hs ht hne hc
  let A := SymbolicBaseCell.packCoordinates D D.maxDepth D.maxEdges
  let q := rationalEval A zeroPoint
  have hq : SourceFingerprintCells.realPoint q = A.evalReal (SourceFingerprintCells.realPoint zeroPoint) := by
    funext j
    exact rationalEval_cast A zeroPoint j
  refine ⟨hd,he,q,?_,?_,?_,hpull⟩
  · rw [hq]
    exact hbase
  · intro s
    rw [hq]
    exact hstage s
  · rw [hq]
    exact htarget

/-! ACTUAL PATH CARRIER. FreshPath is a Quiver.Path whose letters carry actual
Primitive/admitB computations, not Word realization fields. -/
def freshQuiver : Quiver Data := ⟨fun g h => FreshEquivariantGenerators.Primitive g h ⊕
  FreshEquivariantGenerators.Primitive h g⟩
attribute [local instance] freshQuiver
abbrev FreshPath (g h : Data) := @Quiver.Path Data freshQuiver g h

abbrev EdgeCode (A : Type*) [Quiver A] := Σ a b : A, (a ⟶ b)
def pathLetters {A : Type*} [Quiver A] {a : A} : {b : A} → Quiver.Path a b → List (EdgeCode A) := by
  intro b p
  induction p with
  | nil => exact []
  | @cons b c p e ih => exact ih ++ [⟨b,c,e⟩]

/-- Generic path linearization retains the actual complete ordered vertex
list AND the actual complete ordered letter list, not just adjacency existence. -/
theorem path_linearize {A : Type*} [Quiver A] {a b : A} (p : Quiver.Path a b) :
    ∃ (G : Fin (p.length+1) → A) (edge : ∀ j : Fin p.length, G j.castSucc ⟶ G j.succ),
      G 0 = a ∧ G (Fin.last p.length) = b ∧ List.ofFn G = p.vertices ∧
      List.ofFn (fun j => (⟨G j.castSucc,G j.succ,edge j⟩ : EdgeCode A)) = pathLetters p := by
  induction p with
  | nil => exact ⟨fun _ => a,fun j => Fin.elim0 j,rfl,rfl,rfl,rfl⟩
  | @cons b c p e ih =>
    obtain ⟨G,edge,hg0,hgl,hgv,hge⟩ := ih
    let G' : Fin (p.length+2) → A := Fin.snoc (α := fun _ => A) G c
    have hi (i : Fin (p.length+1)) : G' i.castSucc = G i :=
      Fin.snoc_castSucc (α := fun _ => A) (x := c) (p := G) (i := i)
    have he : G' (Fin.last (p.length+1)) = c :=
      Fin.snoc_last (α := fun _ => A) (x := c) (p := G)
    let castEdge (u v u' v' : A) (hu : u' = u) (hv : v' = v) (e : u ⟶ v) : u' ⟶ v' := by
      cases hu
      cases hv
      exact e
    have cast_return (u v u' v' : A) (hu : u' = u) (hv : v' = v) (e : u ⟶ v) :
        (⟨u',v',castEdge u v u' v' hu hv e⟩ : EdgeCode A) = ⟨u,v,e⟩ := by
      cases hu
      cases hv
      rfl
    have ht (j : Fin p.length) : G' j.castSucc.succ = G j.succ := by
      rw [← Fin.castSucc_succ]
      exact hi j.succ
    have hlastsrc : G' (Fin.last p.length).castSucc = b := (hi (Fin.last p.length)).trans hgl
    have hlastdst : G' (Fin.last p.length).succ = c := by
      rw [Fin.succ_last]
      exact he
    let edge' : ∀ j : Fin (p.length+1), G' j.castSucc ⟶ G' j.succ := fun j =>
      Fin.lastCases (castEdge b c _ _ hlastsrc hlastdst e)
        (fun k => castEdge (G k.castSucc) (G k.succ) _ _ (hi k.castSucc) (ht k) (edge k)) j
    refine ⟨G',edge',?_,he,?_,?_⟩
    · exact (hi 0).trans hg0
    · rw [Quiver.Path.vertices_cons,← hgv]
      change List.ofFn G' = (List.ofFn G).concat c
      rw [List.ofFn_succ_last]
      simp only [hi,he,List.concat_eq_append]
    · have hold : (fun j : Fin p.length =>
          (⟨G' j.castSucc.castSucc,G' j.castSucc.succ,edge' j.castSucc⟩ : EdgeCode A)) =
          (fun j => (⟨G j.castSucc,G j.succ,edge j⟩ : EdgeCode A)) := by
        funext j
        dsimp only [edge']
        rw [Fin.lastCases_castSucc]
        exact cast_return _ _ _ _ (hi j.castSucc) (ht j) (edge j)
      have hlast : (⟨G' (Fin.last p.length).castSucc,G' (Fin.last p.length).succ,
          edge' (Fin.last p.length)⟩ : EdgeCode A) = ⟨b,c,e⟩ := by
        dsimp only [edge']
        rw [Fin.lastCases_last]
        exact cast_return _ _ _ _ hlastsrc hlastdst e
      change List.ofFn (fun j : Fin (p.length+1) =>
        (⟨G' j.castSucc,G' j.succ,edge' j⟩ : EdgeCode A)) = pathLetters p ++ [⟨b,c,e⟩]
      rw [List.ofFn_succ_last,hold,hlast,hge]

def letterReverse {a b : Data} : (a ⟶ b) → Bool
  | .inl _ => false
  | .inr _ => true

def orientedPrimitive {n : ℕ} (G : Fin (n+1) → Data)
    (edge : ∀ j : Fin n, G j.castSucc ⟶ G j.succ) (j : Fin n) :
    FreshEquivariantGenerators.Primitive
      (G (BoundedWordCells.forwardSource (fun j => letterReverse (edge j)) j))
      (G (BoundedWordCells.forwardTarget (fun j => letterReverse (edge j)) j)) := by
  have pick (e : FreshEquivariantGenerators.Primitive (G j.castSucc) (G j.succ) ⊕
      FreshEquivariantGenerators.Primitive (G j.succ) (G j.castSucc)) :
      FreshEquivariantGenerators.Primitive
        (G (if letterReverse (a := G j.castSucc) (b := G j.succ) e = true then j.succ else j.castSucc))
        (G (if letterReverse (a := G j.castSucc) (b := G j.succ) e = true then j.castSucc else j.succ)) := by
    cases e with
    | inl p => exact p
    | inr p => exact p
  exact pick (edge j)

/-- Full actual fresh-path source/word return. Protocol coverage remains an
explicit structural boundary at its extracted actual oriented letters. -/
theorem fresh_path_presentation (P : FixedInverseWordCells.Protocol ID) (p : FreshPath g h)
    (hg : LegalSymmetricWords.legalB g = true) (K V E : ℕ) (hd : p.length ≤ K)
    (caps : ∀ v ∈ p.vertices, (GraphAcceptance.nodes v).length ≤ V ∧ v.weighted_edges.length ≤ E) :
    ∃ (G : Fin (p.length+1) → Data) (edge : ∀ j : Fin p.length, G j.castSucc ⟶ G j.succ),
      G 0 = g ∧ G (Fin.last p.length) = h ∧ List.ofFn G = p.vertices ∧
      List.ofFn (fun j => (⟨G j.castSucc,G j.succ,edge j⟩ : EdgeCode Data)) = pathLetters p ∧
      ((∀ j, letterReverse (edge j) = true → ReverseEligible P (orientedPrimitive G edge j)) →
        ∃ (D : BoundedWordCells.Word 0 p.length (Option ID)) (cuts : UniformWordCells.Patterns D),
          D.graph = G ∧ D.reverse = (fun j => letterReverse (edge j)) ∧ D.target = h ∧
          D.maxDepth = K ∧ D.maxVertices = V ∧ D.maxEdges = E ∧
          (∀ s, (D.coordinates s).evalReal (SourceFingerprintCells.realPoint zeroPoint) = capacity (D.graph s)) ∧
          D.targetCoordinates.evalReal (SourceFingerprintCells.realPoint zeroPoint) = capacity D.target ∧
          (∀ j, (D.step j).raw.schema.move = (orientedPrimitive G edge j).move) ∧
          Motzkin.RealSolution (UniformWordCells.cell P D cuts) (SourceFingerprintCells.realPoint zeroPoint) ∧
          BaseReturn P D cuts) := by
  obtain ⟨G,edge,hg0,hgl,hgv,hge⟩ := path_linearize p
  refine ⟨G,edge,hg0,hgl,hgv,hge,?_⟩
  intro eligible
  have covered : ∀ j, letterReverse (edge j) = true → Covers P (orientedPrimitive G edge j) :=
    fun j hr => (covers_iff_reverseEligible P (orientedPrimitive G edge j)).mpr (eligible j hr)
  obtain ⟨D,cut,hG,hr,ht,hK,hV,hE,hcoord,htcoord,hmove,hcell⟩ :=
    sequence_word G (fun j => letterReverse (edge j)) (orientedPrimitive G edge) P
      (hg0.symm ▸ hg) K V E hd
      (fun s => caps (G s) (hgv ▸ List.mem_ofFn.mpr ⟨s,rfl⟩)) covered
  have hne : ∀ s, (D.graph s).weighted_edges ≠ [] := by
    intro s
    rw [hG]
    exact (LegalSymmetricWords.legal_valid _
      (stage_legal G (fun j => letterReverse (edge j)) (orientedPrimitive G edge)
        (hg0.symm ▸ hg) s)).2.2.2.2
  refine ⟨D,cut,hG,hr,ht.trans hgl,hK,hV,hE,hcoord,?_,hmove,hcell,
    base_point_return P D cut hcoord htcoord hne hcell⟩
  exact htcoord

/-- Unconditional fixed-bank return for EVERY actual fresh admitted path under
independent every-vertex bounds. Inverse eligibility is EARNED from the accepted
complete finite bank and source selectors, not assumed as a path/Word law. -/
theorem bounded_fresh_path (p : FreshPath g h) (hg : LegalSymmetricWords.legalB g = true)
    (K V E : ℕ) (hd : p.length ≤ K)
    (caps : ∀ v ∈ p.vertices, (GraphAcceptance.nodes v).length ≤ V ∧ v.weighted_edges.length ≤ E) :
    ∃ (G : Fin (p.length+1) → Data) (edge : ∀ j : Fin p.length, G j.castSucc ⟶ G j.succ)
      (D : BoundedWordCells.Word 0 p.length (Option (BankID V E))) (cuts : UniformWordCells.Patterns D),
      G 0 = g ∧ G (Fin.last p.length) = h ∧ List.ofFn G = p.vertices ∧
      List.ofFn (fun j => (⟨G j.castSucc,G j.succ,edge j⟩ : EdgeCode Data)) = pathLetters p ∧
      D.graph = G ∧ D.reverse = (fun j => letterReverse (edge j)) ∧ D.target = h ∧
      D.maxDepth = K ∧ D.maxVertices = V ∧ D.maxEdges = E ∧
      (∀ s, (D.coordinates s).evalReal (SourceFingerprintCells.realPoint zeroPoint) = capacity (D.graph s)) ∧
      D.targetCoordinates.evalReal (SourceFingerprintCells.realPoint zeroPoint) = capacity D.target ∧
      (∀ j, (D.step j).raw.schema.move = (orientedPrimitive G edge j).move) ∧
      Motzkin.RealSolution (UniformWordCells.cell (boundedProtocol V E) D cuts)
        (SourceFingerprintCells.realPoint zeroPoint) ∧ BaseReturn (boundedProtocol V E) D cuts := by
  obtain ⟨G,edge,hg0,hgl,hgv,hge,hpresent⟩ :=
    fresh_path_presentation (boundedProtocol V E) p hg K V E hd caps
  have heligible : ∀ j, letterReverse (edge j) = true →
      ReverseEligible (boundedProtocol V E) (orientedPrimitive G edge j) := by
    intro j _
    apply (covers_iff_reverseEligible (boundedProtocol V E) (orientedPrimitive G edge j)).mp
    apply bounded_covers V E (orientedPrimitive G edge j)
    · exact (caps _ (hgv ▸ List.mem_ofFn.mpr ⟨_,rfl⟩)).1
    · exact (caps _ (hgv ▸ List.mem_ofFn.mpr ⟨_,rfl⟩)).2
  obtain ⟨D,cut,hG,hr,ht,hK,hV,hE,hcoord,htcoord,hm,hcell,hbase⟩ := hpresent heligible
  exact ⟨G,edge,D,cut,hg0,hgl,hgv,hge,hG,hr,ht,hK,hV,hE,hcoord,htcoord,hm,hcell,hbase⟩

/-! Historical literal-name bridge, explicitly SEPARATE from original science.
The E13 SourceFresh condition is not inferred from unsafe historical admitB. -/
def forwardFresh {a b : Data} (f : LegalSymmetricWords.Forward a b) : Prop :=
  FreshEquivariantGenerators.SourceFresh a f.move

section HistoricalFreshDefinition
attribute [local instance 2000] LegalSymmetricWords.sourceDataQuiver

def historicalFresh : {g h : Data} → LegalSymmetricWords.RawWord g h → Prop := by
  intro g h p
  induction p with
  | nil => exact True
  | @cons b c p e ih =>
    exact ih ∧ Sum.elim (fun f : LegalSymmetricWords.Forward b c => forwardFresh f)
      (fun f : LegalSymmetricWords.Forward c b => forwardFresh f) e

end HistoricalFreshDefinition

def freshEvents : {g h : Data} → FreshPath g h → List (Bool × GraphAcceptance.Move) := by
  intro g h p
  induction p with
  | nil => exact []
  | @cons b c p e ih =>
    exact ih ++ [Sum.elim
      (fun a : FreshEquivariantGenerators.Primitive b c => (false,FreshEquivariantGenerators.historicalShape a.move))
      (fun a : FreshEquivariantGenerators.Primitive c b => (true,FreshEquivariantGenerators.historicalShape a.move)) e]

section HistoricalEventsDefinition
attribute [local instance 2000] LegalSymmetricWords.sourceDataQuiver

def historicalEvents : {g h : Data} → LegalSymmetricWords.RawWord g h → List (Bool × GraphAcceptance.Move) := by
  intro g h p
  induction p with
  | nil => exact []
  | @cons b c p e ih =>
    exact ih ++ [Sum.elim (fun f : LegalSymmetricWords.Forward b c => (false,f.move))
      (fun f : LegalSymmetricWords.Forward c b => (true,f.move)) e]

end HistoricalEventsDefinition

theorem historical_primitive (f : LegalSymmetricWords.Forward g h)
    (hf : FreshEquivariantGenerators.SourceFresh g f.move) :
    ∃ p : FreshEquivariantGenerators.Primitive g h,
      FreshEquivariantGenerators.historicalShape p.move = f.move := by
  have lift (m : GraphAcceptance.Move) (m' : FreshEquivariantGenerators.Move)
      (hshape : FreshEquivariantGenerators.historicalShape m' = m)
      (he : FreshEquivariantGenerators.execute? g m' = GraphAcceptance.execute? g m)
      (ha : GraphAcceptance.admitB g (GraphAcceptance.analyze g) m h = true) :
      ∃ p : FreshEquivariantGenerators.Primitive g h,
        FreshEquivariantGenerators.historicalShape p.move = m := by
    obtain ⟨vg,vh,hc,hx,hg⟩ := (GraphAcceptance.admitB_iff g h (GraphAcceptance.analyze g) m).mp ha
    refine ⟨⟨m',hshape.symm ▸ hc,he.trans hx,?_⟩,hshape⟩
    dsimp only [FreshEquivariantGenerators.semanticGuardB]
    rw [Bool.and_eq_true,Bool.and_eq_true,GraphAcceptance.structuralB_iff,GraphAcceptance.structuralB_iff]
    exact ⟨⟨vg,vh⟩,hg⟩
  cases hm : f.move with
  | series z => exact lift (.series z) (.series z) rfl rfl (hm ▸ f.admitted)
  | module M => exact lift (.module M) (.module M) rfl rfl (hm ▸ f.admitted)
  | star z => exact lift (.star z) (.star z) rfl rfl (hm ▸ f.admitted)
  | inseparable u v =>
    have hff : FreshEquivariantGenerators.SourceFresh g (.inseparable u v) := hm ▸ hf
    exact lift (.inseparable u v) (.inseparable u v (GraphAcceptance.mergedName u v)) rfl
      (FreshEquivariantGenerators.inseparable_historical g u v hff) (hm ▸ f.admitted)
  | delta u v w =>
    exact lift (.delta u v w) (.delta u v w (GraphAcceptance.deltaCenter u v w)) rfl
      (FreshEquivariantGenerators.delta_historical g u v w) (hm ▸ f.admitted)
  | zeroColumn j =>
    have hx := f.executed
    rw [hm] at hx
    cases hr : g.weighted_edges[j]? with
    | none =>
      change (g.weighted_edges[j]?).bind _ = some h at hx
      rw [hr] at hx
      cases hx
    | some r =>
      have hff : FreshEquivariantGenerators.SourceFresh g (.zeroColumn j) := hm ▸ hf
      exact lift (.zeroColumn j) (.zeroColumn j (GraphAcceptance.mergedName r.left r.right)) rfl
        (FreshEquivariantGenerators.zero_historical g j r hr (hff r hr)) (hm ▸ f.admitted)

theorem historical_path_link (p : LegalSymmetricWords.RawWord g h) (hf : historicalFresh p) :
    ∃ q : FreshPath g h, q.length = p.length ∧ q.vertices = LegalSymmetricWords.RawWord.vertices p ∧
      freshEvents q = historicalEvents p := by
  induction p with
  | nil =>
    refine ⟨.nil,rfl,rfl,?_⟩
    rw [freshEvents,historicalEvents]
  | @cons b c p e ih =>
    change LegalSymmetricWords.Forward b c ⊕ LegalSymmetricWords.Forward c b at e
    cases e with
    | inl f =>
      change historicalFresh p ∧ forwardFresh f at hf
      obtain ⟨q,hl,hv,hev⟩ := ih hf.1
      obtain ⟨a,ha⟩ := historical_primitive f hf.2
      refine ⟨q.cons (.inl a),congrArg Nat.succ hl,
        ?_,?_⟩
      · change (Quiver.Path.vertices q).concat c = (LegalSymmetricWords.RawWord.vertices p).concat c
        exact congrArg (fun xs : List Data => xs.concat c) hv
      · change freshEvents q ++ [(false,FreshEquivariantGenerators.historicalShape a.move)] =
          historicalEvents p ++ [(false,f.move)]
        rw [hev,ha]
    | inr f =>
      change historicalFresh p ∧ forwardFresh f at hf
      obtain ⟨q,hl,hv,hev⟩ := ih hf.1
      obtain ⟨a,ha⟩ := historical_primitive f hf.2
      refine ⟨q.cons (.inr a),congrArg Nat.succ hl,
        ?_,?_⟩
      · change (Quiver.Path.vertices q).concat c = (LegalSymmetricWords.RawWord.vertices p).concat c
        exact congrArg (fun xs : List Data => xs.concat c) hv
      · change freshEvents q ++ [(true,FreshEquivariantGenerators.historicalShape a.move)] =
          historicalEvents p ++ [(true,f.move)]
        rw [hev,ha]

end SixBirdsQGGR.Moves.LegalPathWordPresentation
