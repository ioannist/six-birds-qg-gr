import SixBirdsQGGR.Moves.FixedInverseWordCells
import SixBirdsQGGR.Moves.UniformSchemaEligibility

/-!
P4303 SOURCE ONLY. The fixed inverse-protocol word cell plus every uniform
REAL eligibility leaf, stacked on ONE arbitrary global REAL vector. Independent
source full-cut patterns are DATA; query coverage/alignment are earned below.
No inverse census, bounded coverage, uniform real dispatcher or T7 acceptance.
-/
noncomputable section
open scoped BigOperators Classical
namespace SixBirdsQGGR.Moves.UniformWordCells
open SixBirdsQGGR.Moves SourceGraphDecoding
open AffineWordCells ConcreteAffineMoves ModuleUniqueBranches TemplateSizeCaps
open TerminalIsoCells FreshAffineSchema

variable {N depth : ℕ} {ID : Type*} [Fintype ID]
abbrev Word := BoundedWordCells.Word N depth (Option ID)
abbrev Patterns (D : BoundedWordCells.Word N depth (Option ID)) := ∀ j, UniformSchemaEligibility.Cuts (D.graph (D.src j))

def leaf (D : BoundedWordCells.Word N depth (Option ID)) (p : Patterns D) (j : Fin depth) :=
  UniformSchemaEligibility.cell (D.step j).raw.schema (p j)
    (D.coordinates (D.src j)) (D.step j).raw.retained
def blocks (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID)) (p : Patterns D) :
    Unit ⊕ Fin depth → BoundedWordCells.Word.Rows N
  | .inl _ => BoundedWordCells.Word.pack (FixedInverseWordCells.cell P D)
  | .inr j => BoundedWordCells.Word.pack (leaf D p j)
def cell (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID)) (p : Patterns D) :=
  stack (fun b => (blocks P D p b).cell) (fun _ => Affine.identity N)

private theorem stack_iff (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID)) (p : Patterns D)
    (x : Fin N → ℝ) : Motzkin.RealSolution (cell P D p) x ↔
      Motzkin.RealSolution (FixedInverseWordCells.cell P D) x ∧
      ∀ j, Motzkin.RealSolution (leaf D p j) x := by
  simp only [cell,stack_realSolution_iff,Affine.evalReal_identity]
  constructor
  · intro h
    exact ⟨h (.inl ()),fun j => h (.inr j)⟩
  · rintro ⟨hb,hl⟩ (u | j)
    · exact hb
    · exact hl j

/-- Exact P4283 real readout per step, without reimplementing its rows. -/
def Eligible (D : BoundedWordCells.Word N depth (Option ID)) (p : Patterns D) (x : Fin N → ℝ) : Prop := ∀ j,
  let g := D.graph (D.src j)
  let a := (D.step j).raw
  let y := (D.coordinates (D.src j)).evalReal x
  ActiveCutCells.PositiveStrictRealization (graph g) (boundary g)
    (SourceSignatureCells.query g g.boundaries) (p j) y ∧
  a.schema.branchMeaning y ∧
  (UniformSchemaEligibility.Signs a.schema a.retained y ∧
    NormalizedSourceCells.NoLoops a.schema.rawFrame) ∧
  UniformSchemaEligibility.Structural a.schema ∧
  UniformSchemaEligibility.NativeTest y a.schema ∧
  UniformSchemaEligibility.OutputCount a.schema a.retained

def NormalizedRows (D : BoundedWordCells.Word N depth (Option ID)) (x : Fin N → ℝ) : Prop := ∀ j,
  let a := (D.step j).raw
  let y := (D.coordinates (D.src j)).evalReal x
  NormalizedSourceCells.realNormalize a.schema.rawMap a.schema.rawFrame y =
    List.ofFn (fun i : Fin (kept a.retained).length =>
      (((NormalizedSourceCells.outputFrame a.schema.rawFrame a.retained).left i,
        (NormalizedSourceCells.outputFrame a.schema.rawFrame a.retained).right i),a.map.evalReal y i))

/-- Coverage and whole-assignment side alignment, not a field assuming the two
patterns agree. Each original proper query is represented on BOTH label lists. -/
def Alignment (D : BoundedWordCells.Word N depth (Option ID)) (p : Patterns D) : Prop := ∀ j R,
  R ∈ GraphAcceptance.regions (D.graph (D.src j)) →
  ∃ i k,
    (SourceFingerprintCells.properLabels (D.graph (D.src j)).boundaries).get i = R ∧
    (SourceFingerprintCells.properLabels D.labels).get k = R ∧
    ∀ v, (p j i).val v = (D.chosen (D.src j) k).val v

private theorem strict_minimum_sides {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : CutGraph.Graph V (Fin n)) (c : Fin n → ℝ) {T A B : Finset V}
    (s : CutGraph.Cut T A) (t : CutGraph.Cut T B) (hAB : A = B)
    (hs : DeltaStar.IsStrictMinimum G c s) (ht : DeltaStar.IsMinimum G c t) : s.val = t.val := by
  subst B
  exact congrArg Subtype.val (((DeltaStar.strict_iff_unique_minimum G c s).mp hs).2 t ht).symm

theorem patterns_align (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID)) (p : Patterns D)
    (x : Fin N → ℝ) (hc : Motzkin.RealSolution (cell P D p) x) : Alignment D p := by
  obtain ⟨hb,hl⟩ := (stack_iff P D p x).mp hc
  have hbase := (FixedInverseWordCells.cell_iff P D x).mp hb
  intro j R hR
  let g := D.graph (D.src j)
  obtain ⟨i,hi⟩ := (SourceSignatureCells.proper_query_coverage g g.boundaries rfl R).mp hR
  have hlabels : g.boundaries = D.labels := (hbase.1.2.2.2.2.2.2.2.1 (D.src j)).1
  have hR' : R ∈ SourceFingerprintCells.properLabels D.labels := by
    have hr : R ∈ GraphAcceptance.regions g := hR
    rw [SourceFingerprintCells.regions_eq_proper g D.labels hlabels] at hr
    exact hr
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp hR'
  change (SourceFingerprintCells.properLabels D.labels).get k = R at hk
  have hlocal := ((UniformSchemaEligibility.cell_iff _ _ _ _ x).mp (hl j)).1
  have hglobal := hbase.1.1 (D.src j)
  have hls := ((NativeFingerprintCells.chamber_iff_positive_strict_native _ _ _ _ _).mp
    ((ActiveCutCells.realSolution_iff_original _ _ _ _ _).mpr hlocal)).2 i
  have hgs := ((NativeFingerprintCells.chamber_iff_positive_strict_native _ _ _ _ _).mp
    ((ActiveCutCells.realSolution_iff_original _ _ _ _ _).mpr hglobal)).2 k
  have he := strict_minimum_sides (graph g) ((D.coordinates (D.src j)).evalReal x)
    (p j i) (D.chosen (D.src j) k)
    (congrArg (GraphAcceptance.region g) (hi.trans hk.symm)) hls
    (DeltaStar.strict_is_minimum _ _ _ hgs)
  exact ⟨i,k,hi,hk,fun v => congrFun he v⟩

/-- Exact iff on arbitrary REAL x. Carried retains ALL native chambers/values,
oriented move and normalization equations, external terminal target, EVERY-stage
N/E caps, and depth/shape. GlobalTest retains the fixed capacity-free protocol.
The new clauses earn real selectors/sides, mask counts, ordered output rows and
proper-query pattern alignment. No scientific alignment premise is supplied. -/
theorem cell_iff (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID)) (p : Patterns D)
    (x : Fin N → ℝ) : Motzkin.RealSolution (cell P D p) x ↔
      FixedInverseWordCells.Carried D x ∧ FixedInverseWordCells.GlobalTest P D ∧
      Eligible D p x ∧ NormalizedRows D x ∧ Alignment D p := by
  constructor
  · intro hc
    obtain ⟨hb,hl⟩ := (stack_iff P D p x).mp hc
    have hbase := (FixedInverseWordCells.cell_iff P D x).mp hb
    refine ⟨hbase.1,hbase.2,fun j => (UniformSchemaEligibility.cell_iff _ _ _ _ x).mp (hl j),?_,
      patterns_align P D p x hc⟩
    intro j
    exact UniformSchemaEligibility.real_normalized_return _ _ _ _ x (hl j)
  · rintro ⟨hb,hp,he,_,_⟩
    apply (stack_iff P D p x).mpr
    exact ⟨(FixedInverseWordCells.cell_iff P D x).mpr ⟨hb,hp⟩,
      fun j => (UniformSchemaEligibility.cell_iff _ _ _ _ x).mpr (he j)⟩

/-- Reverse chronology swaps actual source/destination and retains the forward
equation successor->predecessor plus fixed-template match. No inverse function,
reciprocal affine map or cancellation law follows. -/
theorem reverse_return (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID)) (p : Patterns D)
    (x : Fin N → ℝ) (hc : Motzkin.RealSolution (cell P D p) x)
    (j : Fin depth) (hj : D.reverse j = true) :
    D.src j = j.succ ∧ D.dst j = j.castSucc ∧
    (∃ i ∈ P.allowed, D.inverseID j = some i ∧
      FixedInverseTemplates.Matches (P.templates i) (FixedInverseTemplates.erase (D.graph j.succ))
        (FixedInverseTemplates.eraseSchema (D.step j).raw.schema)) ∧
    ∀ i, (D.step j).raw.map.evalReal ((D.coordinates (D.src j)).evalReal x) i =
      (D.coordinates (D.dst j)).evalReal x ((D.step j).matching.val.2.1 i) := by
  have hbase := (stack_iff P D p x).mp hc |>.1
  have he := BoundedWordCells.converse_endpoints D.reverse j hj
  have hsrc : D.src j = j.succ := he.1
  refine ⟨he.1,he.2,?_,((FixedInverseWordCells.cell_iff P D x).mp hbase).1.2.2.2.2.1 j⟩
  simpa only [hsrc] using FixedInverseWordCells.reverse_return P D x hbase j hj

theorem empty_id_forward_iff (D : BoundedWordCells.Word N depth (Option (Fin 0)))
    (p : Patterns D) (hf : ∀ j, D.reverse j = false) (x : Fin N → ℝ) :
    Motzkin.RealSolution (cell FixedInverseWordCells.emptyProtocol D p) x ↔
      FixedInverseWordCells.Carried D x ∧ Eligible D p x := by
  rw [stack_iff,FixedInverseWordCells.empty_id_forward_iff D hf x]
  apply and_congr_right
  intro _
  exact forall_congr' (fun j => UniformSchemaEligibility.cell_iff _ _ _ _ x)

theorem depth_zero_iff (P : FixedInverseWordCells.Protocol ID)
    (D : BoundedWordCells.Word N 0 (Option ID)) (p : Patterns D) (x : Fin N → ℝ) :
    Motzkin.RealSolution (cell P D p) x ↔ Motzkin.RealSolution (FixedInverseWordCells.cell P D) x := by
  rw [stack_iff]
  exact and_iff_left (fun j => Fin.elim0 j)

/-- At q, full strict chambers earn the actual source-selected full cuts.
The old source_return's hchosen premise is DERIVED here, never caller data. -/
private theorem source_chosen (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID)) (p : Patterns D)
    (q : Fin N → ℚ)
    (hcoord : ∀ s, (D.coordinates s).evalReal (SourceFingerprintCells.realPoint q) = capacity (D.graph s))
    (hc : Motzkin.RealSolution (cell P D p) (SourceFingerprintCells.realPoint q)) :
    D.chosen = SourceFingerprintCells.chosenAt D.graph D.labels := by
  have hb := (FixedInverseWordCells.cell_iff P D _).mp ((stack_iff P D p _).mp hc).1
  funext s i
  have hch := (ActiveCutCells.realSolution_iff_original _ _ _ _ _).mpr (hb.1.1 s)
  have he := RealSignatureCells.chamber_minimum_eq (graph (D.graph s)) (boundary (D.graph s))
    (D.regions s) (D.chosen s) ((D.coordinates s).evalReal (SourceFingerprintCells.realPoint q))
    hch i (GraphAcceptance.selectedCut (D.graph s) ((SourceFingerprintCells.properLabels D.labels).get i))
    (by rw [hcoord s]; exact GraphAcceptance.selectedCut_minimum _ _)
  exact he.symm

def output (D : BoundedWordCells.Word N depth (Option ID)) (j : Fin depth) : Data :=
  UniformSchemaEligibility.sourceOutput (D.step j).raw.schema (D.step j).raw.retained

/-- Actual rational-source return from ordinary coordinate/nonempty-source
presentations. Every step earns actual execution and admission to its COMPUTED
normalized output, then a WeightedIso and admitted Span to the correctly oriented
stage destination using the SAME matching equations. The external target remains
separate. No source selector/native/output-law proof is a supplied field. -/
theorem source_return (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID)) (p : Patterns D)
    (q : Fin N → ℚ)
    (hcoord : ∀ s, (D.coordinates s).evalReal (SourceFingerprintCells.realPoint q) = capacity (D.graph s))
    (htarget : D.targetCoordinates.evalReal (SourceFingerprintCells.realPoint q) = capacity D.target)
    (hne : ∀ s, (D.graph s).weighted_edges ≠ [])
    (hc : Motzkin.RealSolution (cell P D p) (SourceFingerprintCells.realPoint q)) :
    (∀ s t, FreshEquivariantGenerators.semanticGuardB (D.graph s) (D.graph t) = true) ∧
    Nonempty (TerminalFixedWeightedKey.WeightedIso (D.graph (Fin.last depth)) D.target) ∧
    TerminalFixedWeightedKey.literalSourceKey (D.graph (Fin.last depth)) =
      TerminalFixedWeightedKey.literalSourceKey D.target ∧
    (∀ s, (GraphAcceptance.nodes (D.graph s)).length ≤ D.maxVertices ∧
      (D.graph s).weighted_edges.length ≤ D.maxEdges) ∧
    ∀ j, (D.step j).raw.retained = (D.step j).raw.schema.retained ∧
      (D.step j).raw.schema.Selectors ∧ (D.step j).raw.schema.postcheck (output D j) ∧
      ∃ a : FreshEquivariantGenerators.Primitive (D.graph (D.src j)) (output D j),
        a.move = (D.step j).raw.schema.move ∧
        FreshEquivariantGenerators.execute? (D.graph (D.src j)) a.move = some (output D j) ∧
        FreshEquivariantGenerators.admitB (D.graph (D.src j)) a.move (output D j) = true ∧
        Nonempty (TerminalFixedWeightedKey.WeightedIso (output D j) (D.graph (D.dst j))) ∧
        Nonempty (FreshEquivariantGenerators.Span (D.graph (D.src j)) (D.graph (D.dst j))) := by
  obtain ⟨hb,hl⟩ := (stack_iff P D p _).mp hc
  have hbase := (FixedInverseWordCells.cell_iff P D _).mp hb
  have hcarry : Motzkin.RealSolution (FixedInverseWordCells.carry D).cell
      (SourceFingerprintCells.realPoint q) := ((appendGate_iff _ _ _).mp hb).1
  obtain ⟨hguard,hend,hkey,hcaps⟩ := BoundedWordCells.Word.source_return
    (FixedInverseWordCells.carry D) q hcoord htarget (source_chosen P D p q hcoord hc) hne hcarry
  refine ⟨hguard,hend,hkey,hcaps,?_⟩
  intro j
  let g := D.graph (D.src j)
  let h := D.graph (D.dst j)
  let raw := (D.step j).raw
  have hnd : UniformSchemaEligibility.NoParallel g :=
    (hbase.1.2.2.2.2.2.2.2.1 (D.src j)).2.2.2
  obtain ⟨hr,hsel,hpost,hex⟩ := UniformSchemaEligibility.source_execution raw.schema (p j)
    (D.coordinates (D.src j)) raw.retained q (hcoord (D.src j)) hnd (hl j)
  have hw : ∀ i, rationalEval raw.map (actualWeights g) i =
      actualWeights h ((D.step j).matching.val.2.1 i) := by
    intro i
    apply Rat.cast_injective (α := ℝ)
    have he := hbase.1.2.2.2.2.1 j i
    rw [hcoord (D.src j),hcoord (D.dst j)] at he
    exact (rationalEval_cast raw.map (actualWeights g) i).trans he
  let iso : TerminalFixedWeightedKey.WeightedIso (output D j) h :=
    sourceIso (D.step j).matching (output D j) h (rationalEval raw.map (actualWeights g))
      (actualWeights h) (raw.presents_output (actualWeights g)) (BoundedWordCells.stage_presents h)
      ((source_weights_iff (D.step j).matching _ _).mpr hw)
  have hnative := (FreshEquivariantGenerators.semanticGuard_native_iff g h
    ((hbase.1.2.2.2.2.2.2.2.1 (D.src j)).1.trans
      (hbase.1.2.2.2.2.2.2.2.1 (D.dst j)).1.symm)).mp (hguard (D.src j) (D.dst j))
  have vg := hnative.1
  have vh := hnative.2.1
  have hpat := (FreshEquivariantGenerators.execute_iff_pattern g (output D j) raw.schema.move).mp hex
  have vk := FreshEquivariantGenerators.valid_transport iso.symm vh
    (FreshEquivariantGenerators.pattern_canonical g (output D j) raw.schema.move hpat)
  have hgk : FreshEquivariantGenerators.semanticGuardB g (output D j) = true :=
    (FreshEquivariantGenerators.semanticGuard_transport (TerminalFixedWeightedKey.WeightedIso.refl g)
      iso.symm vg vh vg vk).mp (hguard (D.src j) (D.dst j))
  let a : FreshEquivariantGenerators.Primitive g (output D j) :=
    ⟨raw.schema.move,raw.schema.selectors_choice hsel,hex,hgk⟩
  have hs : Nonempty (FreshEquivariantGenerators.Span g h) :=
    (FreshEquivariantGenerators.span_primitive_dictionary g h vg).mpr ⟨output D j,⟨a⟩,⟨iso⟩⟩
  exact ⟨hr,hsel,hpost,a,rfl,hex,a.admission,⟨iso⟩,hs⟩

end SixBirdsQGGR.Moves.UniformWordCells
