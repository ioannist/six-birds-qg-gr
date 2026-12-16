import SixBirdsQGGR.Moves.UniformWordCells
import SixBirdsQGGR.Moves.FiniteTopologyKey
import SixBirdsQGGR.Moves.InverseFootprintSizeBounds
import Mathlib.Data.Fintype.EquivFin

/-!
P4406 SOURCE ONLY. Original T7.COVERAGE, finite SYMBOLIC whole-word trace.
The census contains no weighted Data, arbitrary rational affine matrix, names,
or desired semantic law fields. All bounds are independent explicit parameters.
An actual bounded word supplies a capacity-free trace with exact original-carrier
readouts. Its SAME arbitrary-real UniformWordCells.cell is carried separately.
The final code-only canonical cell decoder/semantic transport remains unpaid;
finite trace membership by itself is NOT original T7.COVERAGE.
-/
noncomputable section
open scoped BigOperators Classical
namespace SixBirdsQGGR.Moves.FiniteSymbolicWordCensus
open SixBirdsQGGR SourceGraphDecoding
open AffineWordCells ConcreteAffineMoves ModuleUniqueBranches FreshAffineSchema
open TerminalIsoCells TemplateSizeCaps FixedInverseTemplates TerminalFixedWeightedKey

/-- A genuinely finite bounded ordered list; repeated positions are retained. -/
abbrev Seq (α : Type*) (B : ℕ) := Σ k : Fin (B+1), Fin k.val → α
instance seqFintype (α : Type*) [Fintype α] (B : ℕ) : Fintype (Seq α B) := by
  unfold Seq; infer_instance

def Seq.list {α : Type*} {B : ℕ} (s : Seq α B) := List.ofFn s.2

def sequence {α β : Type*} (xs : List α) {B : ℕ} (h : xs.length ≤ B) (f : α → β) : Seq β B :=
  ⟨⟨xs.length,Nat.lt_succ_of_le h⟩,fun j => f (xs.get j)⟩

theorem sequence_list {α β : Type*} (xs : List α) {B : ℕ} (h : xs.length ≤ B) (f : α → β) :
    (sequence xs h f).list = xs.map f := by
  change List.ofFn (f ∘ xs.get) = _
  rw [← List.map_ofFn,List.ofFn_get]

/-- Padding uses NONE outside the actual carrier. No element is identified. -/
def index {α : Type*} [Fintype α] {B : ℕ} (h : Fintype.card α ≤ B) (a : α) : Fin B :=
  ⟨(Fintype.equivFin α a).val,lt_of_lt_of_le (Fintype.equivFin α a).isLt h⟩

def unindex {α : Type*} [Fintype α] {B : ℕ} (_h : Fintype.card α ≤ B) (j : Fin B) : Option α :=
  if hj : j.val < Fintype.card α then some ((Fintype.equivFin α).symm ⟨j.val,hj⟩) else none

@[simp] theorem unindex_index {α : Type*} [Fintype α] {B : ℕ}
    (h : Fintype.card α ≤ B) (a : α) : unindex h (index h a) = some a := by
  simp only [unindex,index,dif_pos (Fintype.equivFin α a).isLt,Fin.eta,Equiv.symm_apply_apply]

theorem index_injective {α : Type*} [Fintype α] {B : ℕ} (h : Fintype.card α ≤ B) :
    Function.Injective (index h) := by
  intro a b hab
  have hh := congrArg (unindex h) hab
  simpa only [unindex_index,Option.some.injEq] using hh

/-- Full assignments include isolated vertices and all unused-cut bits. -/
def sideCode {α : Type*} [Fintype α] {V : ℕ} (h : Fintype.card α ≤ V)
    (s : α → Bool) : Fin V → Bool := fun j => (unindex h j).elim false s

@[simp] theorem sideCode_at {α : Type*} [Fintype α] {V : ℕ}
    (h : Fintype.card α ≤ V) (s : α → Bool) (a : α) : sideCode h s (index h a) = s a := by
  simp only [sideCode,unindex_index,Option.elim_some]

theorem sideCode_injective {α : Type*} [Fintype α] {V : ℕ} (h : Fintype.card α ≤ V) :
    Function.Injective (sideCode h) := by
  intro s t he
  funext a
  simpa only [sideCode_at] using congrFun he (index h a)

def allSides (V : ℕ) : Finset (Fin V → Bool) := Finset.univ

theorem every_full_cut_covered {g : Data} {V : ℕ} (hv : Fintype.card (Vertex g) ≤ V)
    (R : List String) (s : CutGraph.Cut (boundary g) (GraphAcceptance.region g R)) :
    sideCode hv s.val ∈ allSides V ∧ ∀ v, sideCode hv s.val (index hv v) = s.val v :=
  ⟨Finset.mem_univ _,fun v => sideCode_at hv s.val v⟩

/-- The actual complete competitor dictionary, without full-assignment quotient. -/
def competitorCodes {g : Data} {V : ℕ} (hv : Fintype.card (Vertex g) ≤ V) (R : List String) :
    Finset (Fin V → Bool) :=
  Finset.univ.image (fun s : CutGraph.Cut (boundary g) (GraphAcceptance.region g R) => sideCode hv s.val)

theorem mem_competitorCodes_iff {g : Data} {V : ℕ} (hv : Fintype.card (Vertex g) ≤ V)
    (R : List String) (c : Fin V → Bool) : c ∈ competitorCodes hv R ↔
      ∃ s : CutGraph.Cut (boundary g) (GraphAcceptance.region g R), sideCode hv s.val = c := by
  simp only [competitorCodes,Finset.mem_image,Finset.mem_univ,true_and]

/-- Full function and inverse tables, including padding and every occurrence. -/
abbrev BijectionCode (B : ℕ) :=
  (Fin B → Option (Fin B)) × (Fin B → Option (Fin B))

def equivCode {α β : Type*} [Fintype α] [Fintype β] {B : ℕ}
    (e : α ≃ β) (hA : Fintype.card α ≤ B) (hB : Fintype.card β ≤ B) : BijectionCode B :=
  (fun j => (unindex hA j).map (fun a => index hB (e a)),
   fun j => (unindex hB j).map (fun b => index hA (e.symm b)))

@[simp] theorem equivCode_forward {α β : Type*} [Fintype α] [Fintype β] {B : ℕ}
    (e : α ≃ β) (hA : Fintype.card α ≤ B) (hB : Fintype.card β ≤ B) (a : α) :
    (equivCode e hA hB).1 (index hA a) = some (index hB (e a)) := by
  simp only [equivCode,unindex_index,Option.map_some]
@[simp] theorem equivCode_inverse {α β : Type*} [Fintype α] [Fintype β] {B : ℕ}
    (e : α ≃ β) (hA : Fintype.card α ≤ B) (hB : Fintype.card β ≤ B) (b : β) :
    (equivCode e hA hB).2 (index hB b) = some (index hA (e.symm b)) := by
  simp only [equivCode,unindex_index,Option.map_some]

/-- Cross-palette equality is stored explicitly. Separate finite enumerations
must not silently forget where schema names sit in the source/output graph. -/
def aliasCode {α β : Type*} [Fintype α] [Fintype β] {A B : ℕ}
    (hα : Fintype.card α ≤ A) (hβ : Fintype.card β ≤ B)
    (left : α → String) (right : β → String) : Fin A → Fin B → Bool := fun i j =>
  match unindex hα i,unindex hβ j with
  | some a,some b => decide (left a = right b)
  | _,_ => false

@[simp] theorem aliasCode_at {α β : Type*} [Fintype α] [Fintype β] {A B : ℕ}
    (hα : Fintype.card α ≤ A) (hβ : Fintype.card β ≤ B)
    (left : α → String) (right : β → String) (a : α) (b : β) :
    aliasCode hα hβ left right (index hα a) (index hβ b) = decide (left a = right b) := by
  simp only [aliasCode,unindex_index]

abbrev MatchingCode (V E T : ℕ) := BijectionCode V × BijectionCode E × BijectionCode T

def matchingCode {n t m u V E T : ℕ} {A : TerminalIsoCells.Template n t}
    {B : TerminalIsoCells.Template m u} (c : Matching A B)
    (hv : Fintype.card B.Vertex ≤ V) (he : m ≤ E) (ht : u ≤ T) : MatchingCode V E T :=
  (equivCode c.val.1 ((Fintype.card_congr c.val.1).le.trans hv) hv,
   equivCode c.val.2.1 (by
      have hn : n = m := by simpa only [Fintype.card_fin] using Fintype.card_congr c.val.2.1
      simpa only [Fintype.card_fin,hn] using he) (by simpa only [Fintype.card_fin] using he),
   equivCode c.val.2.2 (by
      have hn : t = u := by simpa only [Fintype.card_fin] using Fintype.card_congr c.val.2.2
      simpa only [Fintype.card_fin,hn] using ht) (by simpa only [Fintype.card_fin] using ht))

theorem template_vertex_count {n t : ℕ} (T : TerminalIsoCells.Template n t) :
    Fintype.card T.Vertex = totalVertices T := by rw [Fintype.card_coe]; rfl

theorem vertex_count (g : Data) : Fintype.card (Vertex g) = (GraphAcceptance.nodes g).length := by
  have hp := (BoundedWordCells.stageTemplate g).support_of_presents g (actualWeights g)
    (BoundedWordCells.stage_presents g)
  calc
    Fintype.card (Vertex g) = totalVertices (BoundedWordCells.stageTemplate g) := by
      rw [Fintype.card_coe,hp]
      rfl
    _ = (GraphAcceptance.nodes g).length :=
      (source_counts _ g _ (BoundedWordCells.stage_presents g)).1.symm

def vertexBound (g : Data) {V : ℕ} (hv : (GraphAcceptance.nodes g).length ≤ V) :
    Fintype.card (Vertex g) ≤ V := (vertex_count g).le.trans hv

abbrev StageCode (labels : List String) (V E : ℕ) :=
  (FiniteTopologyKey.bank labels V E) ×
  Seq (Fin V × Fin V) E × Seq (Fin labels.length × Fin V) labels.length
instance stageCodeFintype (labels : List String) (V E : ℕ) : Fintype (StageCode labels V E) := by
  unfold StageCode; infer_instance

def stageCode (g : Data) (labels : List String) {V E : ℕ} (hg : TerminalValid g)
    (hl : g.boundaries = labels) (hv : (GraphAcceptance.nodes g).length ≤ V)
    (he : g.weighted_edges.length ≤ E) : StageCode labels V E :=
  (⟨FiniteTopologyKey.topologyKey g,FiniteTopologyKey.topologyKey_mem_bank g hg labels hl V E hv he⟩,
   ⟨⟨g.weighted_edges.length,Nat.lt_succ_of_le he⟩,fun j =>
     (index (vertexBound g hv) ⟨(g.weighted_edges.get j).left,(row_endpoint_mem g _ (List.get_mem _ _)).1⟩,
      index (vertexBound g hv) ⟨(g.weighted_edges.get j).right,(row_endpoint_mem g _ (List.get_mem _ _)).2⟩)⟩,
   ⟨⟨g.boundary_nodes.length,by rw [FiniteTopologyKey.terminal_tuple_length g hg,hl]; omega⟩,fun j =>
       (⟨labels.idxOf (g.boundary_nodes.get j).1,List.idxOf_lt_length_iff.mpr
          (hl ▸ FiniteTopologyKey.tuple_label_mem g hg _ (List.get_mem _ _))⟩,
        index (vertexBound g hv) ⟨(g.boundary_nodes.get j).2,terminal_endpoint_mem g _ (List.get_mem _ _)⟩)⟩)

/-- Full ordered endpoint occurrences, before any normalization or quotient. -/
theorem stageCode_edges (g : Data) (labels : List String) {V E : ℕ} (hg : TerminalValid g)
    (hl : g.boundaries = labels) (hv : (GraphAcceptance.nodes g).length ≤ V)
    (he : g.weighted_edges.length ≤ E) (j : Occurrence g) :
    unindex (vertexBound g hv) ((stageCode g labels hg hl hv he).2.1.2 j).1 =
      some ⟨(g.weighted_edges.get j).left,(row_endpoint_mem g _ (List.get_mem _ _)).1⟩ ∧
    unindex (vertexBound g hv) ((stageCode g labels hg hl hv he).2.1.2 j).2 =
      some ⟨(g.weighted_edges.get j).right,(row_endpoint_mem g _ (List.get_mem _ _)).2⟩ := by
  simp only [stageCode,unindex_index,and_self]

theorem stageCode_terminals (g : Data) (labels : List String) {V E : ℕ} (hg : TerminalValid g)
    (hl : g.boundaries = labels) (hv : (GraphAcceptance.nodes g).length ≤ V)
    (he : g.weighted_edges.length ≤ E) (j : Fin g.boundary_nodes.length) :
    labels.get ((stageCode g labels hg hl hv he).2.2.2 j).1 = (g.boundary_nodes.get j).1 ∧
    unindex (vertexBound g hv) ((stageCode g labels hg hl hv he).2.2.2 j).2 =
      some ⟨(g.boundary_nodes.get j).2,terminal_endpoint_mem g _ (List.get_mem _ _)⟩ := by
  constructor
  · exact List.idxOf_get _
  · exact unindex_index _ _

/-- Every actual mask and raw-to-group incidence, with both counts bounded. -/
abbrev GroupingCode (R : ℕ) := Σ r : Fin (R+1), Σ k : Fin (R+1),
  (Fin r.val → Fin k.val) × (Fin k.val → Bool)
instance groupingCodeFintype (R : ℕ) : Fintype (GroupingCode R) := by
  unfold GroupingCode; infer_instance

theorem finRange_filter_length {n : ℕ} (P : Fin n → Bool) :
    ((List.finRange n).filter P).length ≤ n := by
  simpa only [List.length_finRange] using List.length_filter_le P (List.finRange n)

theorem rawSize_le {g : Data} (s : Schema g) : s.rawSize ≤ g.weighted_edges.length + 3 := by
  cases s <;> dsimp only [Schema.rawSize,Frame.outside,Frame.moduleOutside,Frame.deltaOutside,contractionKeep]
  all_goals first
    | exact Nat.add_le_add_right (finRange_filter_length _) 3
    | exact (Nat.add_le_add_right (finRange_filter_length _) 1).trans (by omega)
    | exact (finRange_filter_length _).trans (by omega)

theorem sourceKeys_length_le {n : ℕ} (f : Frame n) : (sourceKeys f).length ≤ n := by
  dsimp only [sourceKeys]
  rw [List.length_mergeSort]
  exact ((List.dedup_sublist _).length_le).trans (by simpa only [List.length_ofFn] using (le_refl n))

def groupIndex {n : ℕ} (f : Frame n) (j : Fin n) : Fin (sourceKeys f).length :=
  ⟨(sourceKeys f).idxOf (f.key j),List.idxOf_lt_length_iff.mpr (by
    dsimp only [sourceKeys]
    simp only [List.mem_mergeSort,List.mem_dedup,List.mem_ofFn]
    exact ⟨j,rfl⟩)⟩

theorem groupIndex_get {n : ℕ} (f : Frame n) (j : Fin n) :
    (sourceKeys f).get (groupIndex f j) = f.key j := by
  exact List.idxOf_get _

def groupingCode {g : Data} (s : Schema g)
    (mask : Fin (sourceKeys s.rawFrame).length → Bool) {E : ℕ}
    (he : g.weighted_edges.length ≤ E) : GroupingCode (E+3) :=
  ⟨⟨s.rawSize,Nat.lt_succ_of_le ((rawSize_le s).trans (Nat.add_le_add_right he 3))⟩,
   ⟨(sourceKeys s.rawFrame).length,Nat.lt_succ_of_le ((sourceKeys_length_le s.rawFrame).trans
     ((rawSize_le s).trans (Nat.add_le_add_right he 3)))⟩,groupIndex s.rawFrame,mask⟩

theorem groupingCode_mask {g : Data} (s : Schema g) (mask : Fin (sourceKeys s.rawFrame).length → Bool)
    {E : ℕ} (he : g.weighted_edges.length ≤ E) (j : Fin (sourceKeys s.rawFrame).length) :
    (groupingCode s mask he).2.2.2 j = mask j := rfl

theorem groupingCode_group {g : Data} (s : Schema g) (mask : Fin (sourceKeys s.rawFrame).length → Bool)
    {E : ℕ} (he : g.weighted_edges.length ≤ E) (j : Fin s.rawSize) :
    (sourceKeys s.rawFrame).get ((groupingCode s mask he).2.2.1 j) = s.rawFrame.key j :=
  groupIndex_get s.rawFrame j

/-- Every literal schema parameter, including ordered M and its full assignment
position, survives this readout. It contains no target or scalar law. -/
def parameterNames {g : Data} : Schema g → List String
  | .series z _ _ _ => [z] | .module _ u v _ => [u,v]
  | .zeroColumn _ z => [z] | .inseparable u v z => [u,v,z]
  | .delta u v w z _ _ _ => [u,v,w,z] | .star z u v w _ _ _ => [z,u,v,w]
def parameterEdges {g : Data} : Schema g → List (Occurrence g)
  | .series _ a b _ => [a,b] | .module .. => []
  | .zeroColumn a _ => [a] | .inseparable .. => []
  | .delta _ _ _ _ a b c | .star _ _ _ _ a b c => [a,b,c]
def interior {g : Data} : Schema g → List String | .module M _ _ _ => M | _ => []
def chooseSecond {g : Data} : Schema g → Bool | .series _ _ _ b => b | _ => false
def chosenPosition {g : Data} : Schema g → ℕ | .module _ _ _ j => j.val | _ => 0

def localNames {g : Data} (s : Schema g) :=
  InverseFootprintSizeBounds.sourceCover g (InverseFootprintSizeBounds.extraNames s)
abbrev LocalName {g : Data} (s : Schema g) := {x : String // x ∈ localNames s}

theorem localNames_bound {g : Data} (s : Schema g) {V : ℕ}
    (hv : (GraphAcceptance.nodes g).length ≤ V) : Fintype.card (LocalName s) ≤ V+4 := by
  rw [Fintype.card_coe]
  exact (InverseFootprintSizeBounds.sourceCover_card_le g _).trans
    (Nat.add_le_add hv (InverseFootprintSizeBounds.extraNames_length_le s))

theorem parameterNames_mem {g : Data} (s : Schema g) (x : String) (hx : x ∈ parameterNames s) :
    x ∈ localNames s := by
  have hm : x ∈ InverseFootprintSizeBounds.extraNames s := by
    cases s <;> dsimp only [parameterNames,InverseFootprintSizeBounds.extraNames] at hx ⊢
    all_goals simp only [List.mem_cons,List.mem_singleton] at hx ⊢
    all_goals tauto
  exact Finset.mem_union_right _ (List.mem_toFinset.mpr hm)

theorem interior_mem {g : Data} (s : Schema g) (hs : s.Selectors)
    (x : String) (hx : x ∈ interior s) : x ∈ localNames s := by
  cases s <;> simp only [interior,List.not_mem_nil] at hx
  case module M u v j =>
    exact Finset.mem_union_left _ (InverseFootprintSizeBounds.module_interior_subset_nodes g M hs.1
      (List.mem_toFinset.mpr hx))

theorem interior_length_le {g : Data} (s : Schema g) (hs : s.Selectors) {V : ℕ}
    (hv : (GraphAcceptance.nodes g).length ≤ V) : (interior s).length ≤ V := by
  cases s <;> simp only [interior,List.length_nil,Nat.zero_le]
  case module M u v j =>
    exact ((GraphAcceptance.subsets_mem _ _).mp hs.1).length_le.trans
      ((List.length_filter_le _ _).trans hv)

theorem chosenPosition_lt {g : Data} (s : Schema g) (hs : s.Selectors) {V : ℕ}
    (hv : (GraphAcceptance.nodes g).length ≤ V) : chosenPosition s < 2^V := by
  cases s <;> simp only [chosenPosition]
  case module M u v j =>
    have hM := interior_length_le (Schema.module (g := g) M u v j) hs hv
    have hj : j.val < 2^M.length := by
      have hj := j.isLt
      change j.val < (GraphAcceptance.subsets M).length at hj
      rw [GraphAcceptance.subsets_count] at hj
      exact hj
    exact hj.trans_le (Nat.pow_le_pow_right (by decide) hM)
  all_goals exact Nat.two_pow_pos V

def schemaFamily {g : Data} : Schema g → Family
  | .series .. => .series | .module .. => .module | .zeroColumn .. => .zeroColumn
  | .inseparable .. => .inseparable | .delta .. => .delta | .star .. => .star

/-- Bounded name and occurrence lists, min Boolean, COMPLETE ordered interior,
and actual full assignment index. All six family tags are explicit. -/
abbrev SchemaCode (V E : ℕ) :=
  Fin 6 × Seq (Fin (V+4)) 4 × Seq (Fin E) 3 × Bool × Seq (Fin (V+4)) V × Fin (2^V)
instance schemaCodeFintype (V E : ℕ) : Fintype (SchemaCode V E) := by
  unfold SchemaCode; infer_instance

def schemaCode {g : Data} (s : Schema g) (hs : s.Selectors) {V E : ℕ}
    (hv : (GraphAcceptance.nodes g).length ≤ V) (he : g.weighted_edges.length ≤ E) : SchemaCode V E :=
  (BoundedInverseTemplateBank.encodeFamily (schemaFamily s),
   ⟨⟨(parameterNames s).length,by cases s <;> dsimp only [parameterNames] <;> simp only [List.length_cons,List.length_nil] <;> decide⟩,
     fun j => index (localNames_bound s hv) ⟨(parameterNames s).get j,
       parameterNames_mem s _ (List.get_mem _ _)⟩⟩,
   sequence (parameterEdges s) (by cases s <;> dsimp only [parameterEdges] <;> simp only [List.length_cons,List.length_nil] <;> decide)
     (fun a => (⟨a.val,lt_of_lt_of_le a.isLt he⟩ : Fin E)),
   chooseSecond s,
   ⟨⟨(interior s).length,Nat.lt_succ_of_le (interior_length_le s hs hv)⟩,
     fun j => index (localNames_bound s hv) ⟨(interior s).get j,interior_mem s hs _ (List.get_mem _ _)⟩⟩,
   ⟨chosenPosition s,chosenPosition_lt s hs hv⟩)

/-- Exact source name interpretation is external to the finite symbol. This
readout is NOT a postulated canonical affine/cell transport. -/
theorem schemaCode_names {g : Data} (s : Schema g) (hs : s.Selectors) {V E : ℕ}
    (hv : (GraphAcceptance.nodes g).length ≤ V) (he : g.weighted_edges.length ≤ E) :
    ((schemaCode s hs hv he).2.1.list.map (fun j =>
      (unindex (localNames_bound s hv) j).map Subtype.val)) = (parameterNames s).map some := by
  simp only [schemaCode,Seq.list,List.map_ofFn,Function.comp_def,unindex_index,Option.map_some]
  exact FiniteTopologyKey.ofFn_get_map (parameterNames s) some

theorem schemaCode_interior {g : Data} (s : Schema g) (hs : s.Selectors) {V E : ℕ}
    (hv : (GraphAcceptance.nodes g).length ≤ V) (he : g.weighted_edges.length ≤ E) :
    ((schemaCode s hs hv he).2.2.2.2.1.list.map (fun j =>
      (unindex (localNames_bound s hv) j).map Subtype.val)) = (interior s).map some := by
  simp only [schemaCode,Seq.list,List.map_ofFn,Function.comp_def,unindex_index,Option.map_some]
  exact FiniteTopologyKey.ofFn_get_map (interior s) some

theorem schemaCode_occurrences {g : Data} (s : Schema g) (hs : s.Selectors) {V E : ℕ}
    (hv : (GraphAcceptance.nodes g).length ≤ V) (he : g.weighted_edges.length ≤ E) :
    (schemaCode s hs hv he).2.2.1.list.map Fin.val = (parameterEdges s).map Fin.val := by
  rw [schemaCode,sequence_list,List.map_map]
  rfl

theorem schemaCode_branch {g : Data} (s : Schema g) (hs : s.Selectors) {V E : ℕ}
    (hv : (GraphAcceptance.nodes g).length ≤ V) (he : g.weighted_edges.length ≤ E) :
    (schemaCode s hs hv he).2.2.2.1 = chooseSecond s ∧
      (schemaCode s hs hv he).2.2.2.2.2.val = chosenPosition s := ⟨rfl,rfl⟩

/-- Local-template coverage is earned from the actual source schema, its ordinary
selectors, and the independent stage V/E caps. It is not inverse admission. -/
theorem footprintSymbol_exists {g : Data} (s : Schema g) (hs : s.Selectors) {V E : ℕ}
    (hv : (GraphAcceptance.nodes g).length ≤ V) (he : g.weighted_edges.length ≤ E) :
    ∃ c : BoundedInverseTemplateBank.Syntax (V+4) E (max E 3),
      ∃ p, footprint (erase g) (eraseSchema s) = some p ∧
        MatchesPatch (BoundedInverseTemplateBank.decode c) p := by
  obtain ⟨p,hp,T,hT,hm⟩ := InverseFootprintSizeBounds.schema_covered V E g s hs hv he
  obtain ⟨hTv,hTi,hTo⟩ := (BoundedInverseTemplateBank.mem_bank_iff _ _ _ T).mp hT
  refine ⟨BoundedInverseTemplateBank.encode T hTv hTi hTo,p,hp,?_⟩
  rw [BoundedInverseTemplateBank.decode_encode]
  exact hm

def footprintSymbol {g : Data} (s : Schema g) (hs : s.Selectors) {V E : ℕ}
    (hv : (GraphAcceptance.nodes g).length ≤ V) (he : g.weighted_edges.length ≤ E) :=
  (footprintSymbol_exists s hs hv he).choose

theorem footprintSymbol_return {g : Data} (s : Schema g) (hs : s.Selectors) {V E : ℕ}
    (hv : (GraphAcceptance.nodes g).length ≤ V) (he : g.weighted_edges.length ≤ E) :
    ∃ p, footprint (erase g) (eraseSchema s) = some p ∧
      MatchesPatch (BoundedInverseTemplateBank.decode (footprintSymbol s hs hv he)) p :=
  (footprintSymbol_exists s hs hv he).choose_spec

abbrev CutsCode (labels : List String) (V : ℕ) :=
  Fin (SourceFingerprintCells.regionCount labels) → Fin V → Bool

def chosenCode {g : Data} (labels : List String) {V : ℕ}
    (hv : (GraphAcceptance.nodes g).length ≤ V)
    (p : SourceSignatureCells.SourcePattern g labels) : CutsCode labels V :=
  fun j => sideCode (vertexBound g hv) (p j).val

def localChosenCode {g : Data} (labels : List String) {V : ℕ}
    (hl : g.boundaries = labels) (hv : (GraphAcceptance.nodes g).length ≤ V)
    (p : UniformSchemaEligibility.Cuts g) : CutsCode labels V :=
  fun j => sideCode (vertexBound g hv)
    (p (Fin.cast (congrArg SourceFingerprintCells.regionCount hl).symm j)).val

theorem localChosenCode_at {g : Data} (labels : List String) {V : ℕ}
    (hl : g.boundaries = labels) (hv : (GraphAcceptance.nodes g).length ≤ V)
    (p : UniformSchemaEligibility.Cuts g) (j : Fin (SourceFingerprintCells.regionCount labels))
    (v : Vertex g) : localChosenCode labels hl hv p j (index (vertexBound g hv) v) =
      (p (Fin.cast (congrArg SourceFingerprintCells.regionCount hl).symm j)).val v :=
  sideCode_at _ _ _

abbrev StepCode (labels : List String) (V E : ℕ) (ID : Type*) :=
  SchemaCode V E × BoundedInverseTemplateBank.Syntax (V+4) E (max E 3) ×
  GroupingCode (E+3) × MatchingCode V E labels.length × Bool × Option ID ×
  (CutsCode labels V × (Fin V → Fin (V+4) → Bool) × (Fin V → Fin (V+4) → Bool))
abbrev Body (labels : List String) (V E depth : ℕ) (ID : Type*) :=
  (Fin (depth+1) → StageCode labels V E) × StageCode labels V E ×
  (Fin (depth+1) → CutsCode labels V) × (Fin depth → StepCode labels V E ID) ×
  MatchingCode V E labels.length
abbrev Syntax (labels : List String) (K V E : ℕ) (ID : Type*) :=
  Σ d : Fin (K+1), Body labels V E d.val ID
instance stepCodeFintype (labels : List String) (V E : ℕ) (ID : Type*) [Fintype ID] :
    Fintype (StepCode labels V E ID) := by unfold StepCode MatchingCode BijectionCode CutsCode; infer_instance
instance bodyFintype (labels : List String) (V E depth : ℕ) (ID : Type*) [Fintype ID] :
    Fintype (Body labels V E depth ID) := by unfold Body MatchingCode BijectionCode CutsCode; infer_instance
instance syntaxFintype (labels : List String) (K V E : ℕ) (ID : Type*) [Fintype ID] :
    Fintype (Syntax labels K V E ID) := by unfold Syntax; infer_instance

def census (labels : List String) (K V E : ℕ) (ID : Type*) [Fintype ID] :
    Finset (Syntax labels K V E ID) := Finset.univ

section Words
variable {N depth : ℕ} {ID : Type*} [Fintype ID]
variable (D : BoundedWordCells.Word N depth (Option ID)) (p : UniformWordCells.Patterns D)
variable {K V E : ℕ}
variable (hdepth : depth ≤ K)
variable (hshape : ∀ s, (D.graph s).boundaries = D.labels ∧ TerminalValid (D.graph s))
variable (hcaps : ∀ s, (GraphAcceptance.nodes (D.graph s)).length ≤ V ∧ (D.graph s).weighted_edges.length ≤ E)
variable (hsel : ∀ j, (D.step j).raw.schema.Selectors)
variable (htarget : TerminalValid D.target)

include hshape in
theorem target_labels : D.target.boundaries = D.labels :=
  D.endpoint.property.1.symm.trans (hshape (Fin.last depth)).1

include hcaps in
theorem target_caps : (GraphAcceptance.nodes D.target).length ≤ V ∧ D.target.weighted_edges.length ≤ E := by
  have hm := BoundedWordCells.matching_counts D.endpoint
  have hs := (source_counts (BoundedWordCells.stageTemplate (D.graph (Fin.last depth))) _ _
    (BoundedWordCells.stage_presents _)).1
  have ht := (source_counts (BoundedWordCells.stageTemplate D.target) _ _ (BoundedWordCells.stage_presents _)).1
  constructor
  · rw [ht,← hm.1,← hs]
    exact (hcaps (Fin.last depth)).1
  · rw [← hm.2]
    exact (hcaps (Fin.last depth)).2

def stepSymbol (j : Fin depth) : StepCode D.labels V E ID :=
  let g := D.graph (D.src j)
  let dst := D.graph (D.dst j)
  let s := (D.step j).raw.schema
  let hv := (hcaps (D.src j)).1
  let he := (hcaps (D.src j)).2
  let hbV : Fintype.card (BoundedWordCells.stageTemplate dst).Vertex ≤ V := by
    rw [template_vertex_count,← (source_counts _ dst _ (BoundedWordCells.stage_presents dst)).1]
    exact (hcaps (D.dst j)).1
  (schemaCode s (hsel j) hv he,footprintSymbol s (hsel j) hv he,
   groupingCode s (D.step j).raw.retained he,
   matchingCode (D.step j).matching hbV (hcaps (D.dst j)).2
      (by
        change dst.boundary_nodes.length ≤ D.labels.length
        exact ((FiniteTopologyKey.terminal_tuple_length dst (hshape (D.dst j)).2).trans
          (congrArg List.length (hshape (D.dst j)).1)).le),
   D.reverse j,D.inverseID j,
   localChosenCode D.labels (hshape (D.src j)).1 hv (p j),
   aliasCode (vertexBound g hv) (localNames_bound s hv) Subtype.val Subtype.val,
   aliasCode ((Fintype.card_congr (D.step j).matching.val.1).le.trans hbV)
      (localNames_bound s hv) Subtype.val Subtype.val)

def wordSymbol : Syntax D.labels K V E ID :=
  ⟨⟨depth,Nat.lt_succ_of_le hdepth⟩,
    (fun s => stageCode (D.graph s) D.labels (hshape s).2 (hshape s).1 (hcaps s).1 (hcaps s).2),
    stageCode D.target D.labels htarget (target_labels D hshape)
      (target_caps D hcaps).1 (target_caps D hcaps).2,
    (fun s => chosenCode D.labels (hcaps s).1 (D.chosen s)),
    stepSymbol D p hshape hcaps hsel,
    matchingCode D.endpoint
      (by
        rw [template_vertex_count]
        rw [← (source_counts _ D.target _ (BoundedWordCells.stage_presents _)).1]
        exact (target_caps D hcaps).1)
      (target_caps D hcaps).2
      (by rw [FiniteTopologyKey.terminal_tuple_length D.target htarget,target_labels D hshape])⟩

theorem wordSymbol_mem : wordSymbol D p hdepth hshape hcaps hsel htarget ∈ census D.labels K V E ID :=
  Finset.mem_univ _

theorem wordSymbol_depth : (wordSymbol D p hdepth hshape hcaps hsel htarget).1.val = depth := rfl

theorem wordSymbol_keys (s : Fin (depth+1)) :
    ((wordSymbol D p hdepth hshape hcaps hsel htarget).2.1 s).1.val =
      FiniteTopologyKey.topologyKey (D.graph s) := rfl

theorem wordSymbol_chosen (s : Fin (depth+1))
    (j : Fin (SourceFingerprintCells.regionCount D.labels)) (v : Vertex (D.graph s)) :
    ((wordSymbol D p hdepth hshape hcaps hsel htarget).2.2.2.1 s) j
      (index (vertexBound (D.graph s) (hcaps s).1) v) = (D.chosen s j).val v :=
  sideCode_at _ _ _

theorem wordSymbol_step_protocol (j : Fin depth) :
    (stepSymbol D p hshape hcaps hsel j).2.2.2.2.1 = D.reverse j ∧
      (stepSymbol D p hshape hcaps hsel j).2.2.2.2.2.1 = D.inverseID j := ⟨rfl,rfl⟩

theorem wordSymbol_step_mask (j : Fin depth)
    (k : Fin (sourceKeys (D.step j).raw.schema.rawFrame).length) :
    (stepSymbol D p hshape hcaps hsel j).2.2.1.2.2.2 k = (D.step j).raw.retained k := rfl

theorem wordSymbol_local_chosen (j : Fin depth)
    (i : Fin (SourceFingerprintCells.regionCount D.labels)) (v : Vertex (D.graph (D.src j))) :
    (stepSymbol D p hshape hcaps hsel j).2.2.2.2.2.2.1 i
      (index (vertexBound (D.graph (D.src j)) (hcaps (D.src j)).1) v) =
      (p j (Fin.cast (congrArg SourceFingerprintCells.regionCount (hshape (D.src j)).1).symm i)).val v :=
  sideCode_at _ _ _

theorem wordSymbol_source_alias (j : Fin depth) (v : Vertex (D.graph (D.src j)))
    (a : LocalName (D.step j).raw.schema) :
    (stepSymbol D p hshape hcaps hsel j).2.2.2.2.2.2.2.1
      (index (vertexBound _ (hcaps (D.src j)).1) v)
      (index (localNames_bound _ (hcaps (D.src j)).1) a) = decide (v.val = a.val) :=
  aliasCode_at _ _ _ _ _ _

theorem wordSymbol_step_footprint (j : Fin depth) :
    ∃ patch, footprint (erase (D.graph (D.src j))) (eraseSchema (D.step j).raw.schema) = some patch ∧
      MatchesPatch (BoundedInverseTemplateBank.decode (stepSymbol D p hshape hcaps hsel j).2.1) patch :=
  footprintSymbol_return _ (hsel j) (hcaps (D.src j)).1 (hcaps (D.src j)).2

/-- Concrete syntactic encoding relation, used only as a conclusion. Its sole
code equation is to the explicit finite encoder above, not to a desired cell,
execution, cost or coverage law. Proof arguments carry original hypotheses. -/
def IsTrace (c : Syntax D.labels K V E ID) : Prop :=
  ∃ (hd : depth ≤ K)
    (hg : ∀ s, (D.graph s).boundaries = D.labels ∧ TerminalValid (D.graph s))
    (hb : ∀ s, (GraphAcceptance.nodes (D.graph s)).length ≤ V ∧ (D.graph s).weighted_edges.length ≤ E)
    (hs : ∀ j, (D.step j).raw.schema.Selectors) (ht : TerminalValid D.target),
      c = wordSymbol D p hd hg hb hs ht

theorem wordSymbol_isTrace : IsTrace D p (wordSymbol D p hdepth hshape hcaps hsel htarget) :=
  ⟨hdepth,hshape,hcaps,hsel,htarget,rfl⟩

end Words

/-- ACTUAL existing-word source return: selectors and every-stage caps are
earned from accepted UniformWordCells.source_return at its ordinary original
rational presentation. The extracted finite symbol never stores that rational
point or the arbitrary rational stage matrices. The original SAME-global REAL
cell semantics are carried verbatim, not attributed to a code-only decoder. -/
theorem actual_source_word_trace {N depth : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID))
    (p : UniformWordCells.Patterns D) (q : Fin N → ℚ)
    (hcoord : ∀ s, (D.coordinates s).evalReal (SourceFingerprintCells.realPoint q) = capacity (D.graph s))
    (htcoord : D.targetCoordinates.evalReal (SourceFingerprintCells.realPoint q) = capacity D.target)
    (hne : ∀ s, (D.graph s).weighted_edges ≠ [])
    (hc : Motzkin.RealSolution (UniformWordCells.cell P D p) (SourceFingerprintCells.realPoint q)) :
    ∃ c ∈ census D.labels D.maxDepth D.maxVertices D.maxEdges ID,
      IsTrace D p c ∧ c.1.val = depth ∧
      FixedInverseWordCells.GlobalTest P D ∧
      (∀ s, (GraphAcceptance.nodes (D.graph s)).length ≤ D.maxVertices ∧
        (D.graph s).weighted_edges.length ≤ D.maxEdges) ∧
      (∀ j, (D.step j).raw.schema.Selectors) ∧
      (∀ x : Fin N → ℝ, Motzkin.RealSolution (UniformWordCells.cell P D p) x ↔
        FixedInverseWordCells.Carried D x ∧ FixedInverseWordCells.GlobalTest P D ∧
        UniformWordCells.Eligible D p x ∧ UniformWordCells.NormalizedRows D x ∧ UniformWordCells.Alignment D p) := by
  obtain ⟨_,_,_,hcap,hstep⟩ := UniformWordCells.source_return P D p q hcoord htcoord hne hc
  have hread := (UniformWordCells.cell_iff P D p _).mp hc
  have hstruct : FixedInverseWordCells.Structure D := by
    obtain ⟨_,_,_,_,_,_,_,h⟩ := hread.1
    exact h
  have hs : ∀ j, (D.step j).raw.schema.Selectors := fun j => (hstep j).2.1
  have hshape : ∀ s, (D.graph s).boundaries = D.labels ∧ TerminalValid (D.graph s) :=
    fun s => ⟨(hstruct.1 s).1,(hstruct.1 s).2.1⟩
  let c := wordSymbol D p hstruct.2.2 hshape hcap hs hstruct.2.1.1
  exact ⟨c,wordSymbol_mem D p hstruct.2.2 hshape hcap hs hstruct.2.1.1,
    wordSymbol_isTrace D p hstruct.2.2 hshape hcap hs hstruct.2.1.1,
    rfl,hread.2.1,hcap,hs,fun x => UniformWordCells.cell_iff P D p x⟩

/-! UNPAID EXACT RETURN: construct a code-only semantic decoder, synchronize
its canonical stage/target representatives and fixed inverse-template matches,
and prove its generated cell iff UniformWordCells.cell P D p for EVERY same
arbitrary-real global x under explicit coordinate reindexing. P4405's local
CompleteReturn supplies all-six raw/branch/chosen-mask normalizer transport;
it does not itself assemble this whole-word decoder. No such law is assumed
here. A raw Primitive-path-to-Word presentation remains explicit when a caller
starts before the existing bounded-word carrier. No full COVERAGE is claimed. -/
end SixBirdsQGGR.Moves.FiniteSymbolicWordCensus
