import SixBirdsQGGR.Moves.ActualSchemaExecution
import SixBirdsQGGR.Moves.SourceFingerprintCells

/-!
P4274 SOURCE ONLY. Actual same-g/same-h/same-move admission converse.
NativeAdmission is an explicit SEPARATE intermediate gate, not a cell encoding.
The source-fingerprint entry point below earns that gate from independently
constructed rational rows and ordinary structural/capacity presentations.
All generic fingerprint semantics continue to quantify arbitrary REAL vectors.
-/
noncomputable section
open scoped BigOperators Classical

namespace SixBirdsQGGR.Moves.FreshAffineSchema
open SixBirdsQGGR.Moves SourceGraphDecoding
open AffineWordCells ConcreteAffineMoves ModuleUniqueBranches TemplateSizeCaps
namespace Schema
variable {g h : Data}

/-- Source selectors/branches/normalizer earn choice and execution. Only the
independent semantic guard is supplied at this intermediate interface. -/
theorem admit_of_sourceRealization_guard (s : Schema g)
    (hs : s.SourceRealization h)
    (hg : FreshEquivariantGenerators.semanticGuardB g h = true) :
    FreshEquivariantGenerators.admitB g s.move h = true := by
  dsimp only [FreshEquivariantGenerators.admitB,FreshEquivariantGenerators.choiceB]
  simp only [Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq]
  exact ⟨⟨s.sourceRealization_choice h hs,s.sourceRealization_execute h hs⟩,hg⟩

def primitiveOfSourceRealizationGuard (s : Schema g) (hs : s.SourceRealization h)
    (hg : FreshEquivariantGenerators.semanticGuardB g h = true) :
    FreshEquivariantGenerators.Primitive g h :=
  FreshEquivariantGenerators.Primitive.ofAdmission s.move
    (s.admit_of_sourceRealization_guard hs hg)

theorem admit_of_sourceRealization_native (s : Schema g) (hs : s.SourceRealization h)
    (hn : FreshEquivariantGenerators.NativeAdmission g h) :
    FreshEquivariantGenerators.admitB g s.move h = true :=
  s.admit_of_sourceRealization_guard hs
    ((FreshEquivariantGenerators.semanticGuard_native_iff g h
      (s.sourceRealization_labels h hs)).mpr hn)

/-- Existential schema coverage, NOT a fixed-schema iff. Different legal
series tie choices, occurrences or module branches must not be fixed by fiat. -/
theorem admission_iff_exists_sourceRealization (g h : Data)
    (m : FreshEquivariantGenerators.Move) :
    FreshEquivariantGenerators.admitB g m h = true ↔
      ∃ s : Schema g, s.move = m ∧ s.SourceRealization h ∧
        FreshEquivariantGenerators.NativeAdmission g h := by
  constructor
  · intro ha
    have parts := ha
    dsimp only [FreshEquivariantGenerators.admitB,FreshEquivariantGenerators.choiceB] at parts
    simp only [Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at parts
    let p : FreshEquivariantGenerators.Primitive g h := ⟨m,parts.1.1,parts.1.2,parts.2⟩
    obtain ⟨s,hm,hs⟩ := primitive_sourceRealization p
    exact ⟨s,hm,hs,(FreshEquivariantGenerators.semanticGuard_native_iff g h p.labels).mp p.accepted⟩
  · rintro ⟨s,hm,hs,hn⟩
    rw [← hm]
    exact s.admit_of_sourceRealization_native hs hn

theorem primitive_move_iff_exists_sourceRealization (g h : Data)
    (m : FreshEquivariantGenerators.Move) :
    (∃ p : FreshEquivariantGenerators.Primitive g h, p.move = m) ↔
      ∃ s : Schema g, s.move = m ∧ s.SourceRealization h ∧
        FreshEquivariantGenerators.NativeAdmission g h := by
  rw [← admission_iff_exists_sourceRealization]
  constructor
  · rintro ⟨p,hm⟩
    rw [← hm]
    exact p.admission
  · intro ha
    have parts := ha
    dsimp only [FreshEquivariantGenerators.admitB,FreshEquivariantGenerators.choiceB] at parts
    simp only [Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at parts
    exact ⟨⟨m,parts.1.1,parts.1.2,parts.2⟩,rfl⟩

/-! Ordinary multi-stage entry point, reusable by bounded-word assembly. These
hypotheses are finite structure and capacity presentation only. Native equality,
positive capacities, strict minimizing cuts and the actual guard are earned
from SourceFingerprintCells.cell; no NativeAdmission input is present. -/
section StageEntry
variable {S : Type*} [Fintype S] {N : ℕ}
variable (G : S → Data) (labels : List String)
variable (hl : ∀ a, (G a).boundaries = labels)
variable (F : ∀ a, Affine N (G a).weighted_edges.length) (q : Fin N → ℚ)
variable (hcoord : ∀ a, (F a).evalReal (SourceFingerprintCells.realPoint q) = capacity (G a))
variable (hshape : ∀ a, SourceFingerprintCells.OrdinaryStructure (G a))

include hl hcoord hshape in
theorem admit_of_sourceFingerprint (a b : S) (s : Schema (G a))
    (hs : s.SourceRealization (G b))
    (hc : Motzkin.RealSolution (SourceFingerprintCells.cell G labels F)
      (SourceFingerprintCells.realPoint q)) :
    FreshEquivariantGenerators.admitB (G a) s.move (G b) = true :=
  s.admit_of_sourceRealization_guard hs
    (SourceFingerprintCells.source_semanticGuard G labels hl F q hcoord hshape hc a b)

def primitiveOfSourceFingerprint (a b : S) (s : Schema (G a))
    (hs : s.SourceRealization (G b))
    (hc : Motzkin.RealSolution (SourceFingerprintCells.cell G labels F)
      (SourceFingerprintCells.realPoint q)) :
    FreshEquivariantGenerators.Primitive (G a) (G b) :=
  FreshEquivariantGenerators.Primitive.ofAdmission s.move
    (admit_of_sourceFingerprint G labels hl F q hcoord hshape a b s hs hc)

end StageEntry
end Schema

/-! Two-stage exact source-fingerprint equivalence. This exhibits a genuine
cell entry point in the SAME global coordinates, rather than naming a supplied
NativeAdmission proof a cell. All ordered stage pairs and all proper boundary
label queries occur in the reused SourceFingerprintCells construction. -/
namespace PairFingerprint

def graphs (g h : Data) : Bool → Data
  | false => g
  | true => h

def coordinates {N : ℕ} {g h : Data}
    (input : Affine N g.weighted_edges.length) (output : Affine N h.weighted_edges.length) :
    ∀ b, Affine N ((graphs g h b).weighted_edges.length)
  | false => input
  | true => output

def cell {N : ℕ} (g h : Data) (input : Affine N g.weighted_edges.length)
    (output : Affine N h.weighted_edges.length) :=
  SourceFingerprintCells.cell (graphs g h) g.boundaries (coordinates input output)

theorem all_guards_of_guard (g h : Data) (hl : g.boundaries = h.boundaries)
    (hg : FreshEquivariantGenerators.semanticGuardB g h = true) :
    ∀ a b, FreshEquivariantGenerators.semanticGuardB (graphs g h a) (graphs g h b) = true := by
  obtain ⟨vg,vh,ug,uh,he⟩ := (FreshEquivariantGenerators.semanticGuard_native_iff g h hl).mp hg
  have gg : FreshEquivariantGenerators.semanticGuardB g g = true :=
    (FreshEquivariantGenerators.semanticGuard_native_iff g g rfl).mpr
      ⟨vg,vg,ug,ug,fun _ _ => rfl⟩
  have hh : FreshEquivariantGenerators.semanticGuardB h h = true :=
    (FreshEquivariantGenerators.semanticGuard_native_iff h h rfl).mpr
      ⟨vh,vh,uh,uh,fun _ _ => rfl⟩
  have hr : GraphAcceptance.regions h = GraphAcceptance.regions g := by
    dsimp only [GraphAcceptance.regions]
    rw [hl]
  have hg' : FreshEquivariantGenerators.semanticGuardB h g = true := by
    apply (FreshEquivariantGenerators.semanticGuard_native_iff h g hl.symm).mpr
    refine ⟨vh,vg,uh,ug,?_⟩
    intro R hR
    exact (he R (hr ▸ hR)).symm
  intro a b
  cases a <;> cases b
  · exact gg
  · exact hg
  · exact hg'
  · exact hh

/-- Same arbitrary real global x semantics are inherited directly from the
independent fingerprint owner; no rational-only feasibility surrogate. -/
theorem cell_iff_native {N : ℕ} (g h : Data) (input : Affine N g.weighted_edges.length)
    (output : Affine N h.weighted_edges.length) (x : Fin N → ℝ) :
    Motzkin.RealSolution (cell g h input output) x ↔
      (∀ b, ActiveCutCells.PositiveStrictRealization (graph (graphs g h b))
        (boundary (graphs g h b)) (SourceFingerprintCells.regionAt (graphs g h) g.boundaries b)
        (SourceFingerprintCells.chosenAt (graphs g h) g.boundaries b)
        ((coordinates input output b).evalReal x)) ∧
      ∀ a b i,
        CutGraph.minCut (graph (graphs g h a)) (boundary (graphs g h a))
          (SourceFingerprintCells.regionAt (graphs g h) g.boundaries a i)
          ((coordinates input output a).evalReal x) =
        CutGraph.minCut (graph (graphs g h b)) (boundary (graphs g h b))
          (SourceFingerprintCells.regionAt (graphs g h) g.boundaries b i)
          ((coordinates input output b).evalReal x) :=
  SourceFingerprintCells.cell_iff_native (graphs g h) g.boundaries (coordinates input output) x

theorem source_cell_iff_guard {N : ℕ} (g h : Data) (hl : g.boundaries = h.boundaries)
    (input : Affine N g.weighted_edges.length) (output : Affine N h.weighted_edges.length)
    (q : Fin N → ℚ)
    (hi : input.evalReal (SourceFingerprintCells.realPoint q) = capacity g)
    (ho : output.evalReal (SourceFingerprintCells.realPoint q) = capacity h)
    (sg : SourceFingerprintCells.OrdinaryStructure g)
    (sh : SourceFingerprintCells.OrdinaryStructure h) :
    Motzkin.RealSolution (cell g h input output) (SourceFingerprintCells.realPoint q) ↔
      FreshEquivariantGenerators.semanticGuardB g h = true := by
  have hl' : ∀ b, (graphs g h b).boundaries = g.boundaries := by
    intro b
    cases b
    · rfl
    · exact hl.symm
  have hcoord : ∀ b, (coordinates input output b).evalReal (SourceFingerprintCells.realPoint q) =
      capacity (graphs g h b) := by
    intro b
    cases b
    · exact hi
    · exact ho
  have hs : ∀ b, SourceFingerprintCells.OrdinaryStructure (graphs g h b) := by
    intro b
    cases b
    · exact sg
    · exact sh
  rw [cell,SourceFingerprintCells.source_semanticGuard_iff (graphs g h) g.boundaries
    hl' (coordinates input output) q hcoord hs]
  constructor
  · intro hg
    exact hg false true
  · exact all_guards_of_guard g h hl

/-- Actual same-move admission is EXACTLY existential source realization plus
the independently constructed fingerprint cell at the SAME global point.
Shape/capacity presentations are ordinary inputs, not native/output-law fields. -/
theorem admission_iff_schema_cell {N : ℕ} (g h : Data)
    (m : FreshEquivariantGenerators.Move) (hl : g.boundaries = h.boundaries)
    (input : Affine N g.weighted_edges.length) (output : Affine N h.weighted_edges.length)
    (q : Fin N → ℚ)
    (hi : input.evalReal (SourceFingerprintCells.realPoint q) = capacity g)
    (ho : output.evalReal (SourceFingerprintCells.realPoint q) = capacity h)
    (sg : SourceFingerprintCells.OrdinaryStructure g)
    (sh : SourceFingerprintCells.OrdinaryStructure h) :
    FreshEquivariantGenerators.admitB g m h = true ↔
      ∃ s : Schema g, s.move = m ∧ s.SourceRealization h ∧
        Motzkin.RealSolution (cell g h input output) (SourceFingerprintCells.realPoint q) := by
  constructor
  · intro ha
    have parts := ha
    dsimp only [FreshEquivariantGenerators.admitB,FreshEquivariantGenerators.choiceB] at parts
    simp only [Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at parts
    let p : FreshEquivariantGenerators.Primitive g h := ⟨m,parts.1.1,parts.1.2,parts.2⟩
    obtain ⟨s,hm,hs⟩ := Schema.primitive_sourceRealization p
    exact ⟨s,hm,hs,(source_cell_iff_guard g h hl input output q hi ho sg sh).mpr p.accepted⟩
  · rintro ⟨s,hm,hs,hc⟩
    rw [← hm]
    exact s.admit_of_sourceRealization_guard hs
      ((source_cell_iff_guard g h hl input output q hi ho sg sh).mp hc)

end PairFingerprint
end SixBirdsQGGR.Moves.FreshAffineSchema
