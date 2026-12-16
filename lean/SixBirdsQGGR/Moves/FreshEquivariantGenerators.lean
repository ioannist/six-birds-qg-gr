import SixBirdsQGGR.Moves.TerminalFixedWeightedKey
import Mathlib.Combinatorics.Quiver.Symmetric
import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.CategoryTheory.Category.Basic

/-!
P4165 SOURCE CONSTRUCTION. This is not a compiler/axiom receipt.

Six concrete families, with fresh merged-node / Delta-center parameters. The
historical literal-name executors remain imported and unchanged. Acceptance
is recomputed by CommonGraphGuard; no native preservation goal is a field.
The six concrete sorted fresh executors and the intrinsic weighted-row frames
are related in BOTH directions, with output weighted isomorphism where metadata
or presentation order differ. Primitive transport is constructed before the
isomorphism-span and actual canonical-key quotient categories are defined.
-/
namespace SixBirdsQGGR.Moves.FreshEquivariantGenerators
open CutGraph SourceGraphDecoding
open scoped BigOperators List

def freshB (g : Data) (z : String) : Bool := !((GraphAcceptance.nodes g).contains z)
def mergeAt (u v z x : String) : String := if x = u ∨ x = v then z else x
def mergeRows (g : Data) (u v z : String) : List Row :=
  (g.weighted_edges.map (fun r => (⟨mergeAt u v z r.left,mergeAt u v z r.right,r.weight⟩ : Row))).filter
    (fun r => r.left != r.right)
def mergeTerminals (g : Data) (u v z : String) : List (String × String) :=
  g.boundary_nodes.map (fun p => (p.1,mergeAt u v z p.2))
def mergeAction? (g : Data) (u v z suffix : String) : Option Data :=
  if freshB g z then GraphAcceptance.makeGraph? g suffix (mergeRows g u v z) (mergeTerminals g u v z)
  else none

def zeroAt? (g : Data) (i : Nat) (z : String) : Option Data := do
  let r ← g.weighted_edges[i]?
  if GraphAcceptance.zeroColumnB g r then
    let suffix := if (GraphAcceptance.terminalNodes g).contains r.left ||
      (GraphAcceptance.terminalNodes g).contains r.right then "_saturated" else "_zero"
    mergeAction? g r.left r.right z suffix
  else none

def inseparableAt? (g : Data) (u v z : String) : Option Data :=
  if GraphAcceptance.inseparableB g u v then mergeAction? g u v z "_inseparable" else none

def deltaRows (g : Data) (u v w z : String) (a b c : ℚ) : List Row :=
  g.weighted_edges.filter (fun e => !(GraphAcceptance.rowKey e == (u,v) ||
    GraphAcceptance.rowKey e == (u,w) || GraphAcceptance.rowKey e == (v,w))) ++
    [⟨u,z,a+b⟩,⟨v,z,a+c⟩,⟨w,z,b+c⟩]
def deltaAt? (g : Data) (u v w z : String) : Option Data := do
  if !(decide (u < v ∧ v < w)) then none else
    let r ← GraphAcceptance.pairRow? g u v
    let s ← GraphAcceptance.pairRow? g u w
    let t ← GraphAcceptance.pairRow? g v w
    if freshB g z then
      GraphAcceptance.makeGraph? g "_delta_y"
        (deltaRows g u v w z r.weight s.weight t.weight) g.boundary_nodes
    else none

/-- All six dispatcher cases. Inverse arrows below are converses, never a
finite list purporting to enumerate arbitrary inverse modules/splits. -/
inductive Move where
  | series (center : String)
  | module (interior : List String)
  | zeroColumn (occurrence : Nat) (merged : String)
  | inseparable (left right merged : String)
  | delta (first second third center : String)
  | star (center : String)
  deriving DecidableEq, Repr

def historicalShape : Move → GraphAcceptance.Move
  | .series v => .series v
  | .module M => .module M
  | .zeroColumn i _ => .zeroColumn i
  | .inseparable u v _ => .inseparable u v
  | .delta u v w _ => .delta u v w
  | .star z => .star z

def execute? (g : Data) : Move → Option Data
  | .series v => GraphAcceptance.seriesAction? g v
  | .module M => GraphAcceptance.moduleAction? g M
  | .zeroColumn i z => zeroAt? g i z
  | .inseparable u v z => inseparableAt? g u v z
  | .delta u v w z => deltaAt? g u v w z
  | .star z => GraphAcceptance.starAction? g z

def choiceB (g : Data) (m : Move) : Bool := (GraphAcceptance.potentialMoves g).contains (historicalShape m)
def semanticGuardB (g h : Data) : Bool :=
  GraphAcceptance.structuralB g && GraphAcceptance.structuralB h && GraphAcceptance.guardB g h
def admitB (g : Data) (m : Move) (h : Data) : Bool :=
  choiceB g m && (execute? g m == some h) && semanticGuardB g h

theorem freshB_iff (g : Data) (z : String) : freshB g z = true ↔ z ∉ support g := by
  simp only [freshB,Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not]
  exact not_congr (GraphAcceptance.mem_nodes g z)

theorem admitB_iff (g h : Data) (m : Move) : admitB g m h = true ↔
    historicalShape m ∈ GraphAcceptance.potentialMoves g ∧ execute? g m = some h ∧
    GraphAcceptance.Valid g ∧ GraphAcceptance.Valid h ∧ GraphAcceptance.guardB g h = true := by
  simp only [admitB,choiceB,semanticGuardB,Bool.and_eq_true,List.contains_iff_mem,
    beq_iff_eq,GraphAcceptance.structuralB_iff,and_assoc]

theorem mergeAt_historical (u v x : String) : mergeAt u v (GraphAcceptance.mergedName u v) x =
    GraphAcceptance.contractName u v x := rfl

theorem mergeAction_historical (g : Data) (u v suffix : String)
    (hf : freshB g (GraphAcceptance.mergedName u v) = true) :
    mergeAction? g u v (GraphAcceptance.mergedName u v) suffix =
      GraphAcceptance.contractionAction? g u v suffix := by
  rw [mergeAction?,hf]
  rfl

theorem zero_historical (g : Data) (i : Nat) (r : Row) (hr : g.weighted_edges[i]? = some r)
    (hf : freshB g (GraphAcceptance.mergedName r.left r.right) = true) :
    zeroAt? g i (GraphAcceptance.mergedName r.left r.right) = GraphAcceptance.zeroColumnAction? g i := by
  change (g.weighted_edges[i]?).bind _ = (g.weighted_edges[i]?).bind _
  rw [hr]
  change (if GraphAcceptance.zeroColumnB g r then _ else none) =
    (if GraphAcceptance.zeroColumnB g r then _ else none)
  split
  · exact mergeAction_historical _ _ _ _ hf
  · rfl

theorem inseparable_historical (g : Data) (u v : String)
    (hf : freshB g (GraphAcceptance.mergedName u v) = true) :
    inseparableAt? g u v (GraphAcceptance.mergedName u v) = GraphAcceptance.inseparableAction? g u v := by
  change (if GraphAcceptance.inseparableB g u v then _ else none) =
    (if GraphAcceptance.inseparableB g u v then _ else none)
  split
  · exact mergeAction_historical _ _ _ _ hf
  · rfl

theorem delta_historical (g : Data) (u v w : String) :
    deltaAt? g u v w (GraphAcceptance.deltaCenter u v w) = GraphAcceptance.deltaAction? g u v w := by
  let z := GraphAcceptance.deltaCenter u v w
  let k : Row → Row → Row → Option Data := fun r s t =>
    GraphAcceptance.makeGraph? g "_delta_y" (deltaRows g u v w z r.weight s.weight t.weight) g.boundary_nodes
  change (if !(decide (u<v ∧ v<w)) then none else
    (GraphAcceptance.pairRow? g u v).bind (fun r =>
      (GraphAcceptance.pairRow? g u w).bind (fun s =>
        (GraphAcceptance.pairRow? g v w).bind (fun t =>
          if !((GraphAcceptance.nodes g).contains z) then k r s t else none)))) =
    (if !(decide (u<v ∧ v<w)) then none else
      (GraphAcceptance.pairRow? g u v).bind (fun r =>
        (GraphAcceptance.pairRow? g u w).bind (fun s =>
          (GraphAcceptance.pairRow? g v w).bind (fun t =>
            if (GraphAcceptance.nodes g).contains z then none else k r s t))))
  cases ho : decide (u<v ∧ v<w) <;>
    simp only [ho,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false]
  apply congrArg (Option.bind (GraphAcceptance.pairRow? g u v))
  funext r
  apply congrArg (Option.bind (GraphAcceptance.pairRow? g u w))
  funext s
  apply congrArg (Option.bind (GraphAcceptance.pairRow? g v w))
  funext t
  cases (GraphAcceptance.nodes g).contains z <;> rfl

/-! Freshness is substantive, not a cosmetic name substitution. The accepted
fresh-pair quotient's fiber law supplies the arbitrary-label fiber law. -/
noncomputable section
open scoped Classical

theorem exists_fresh (g : Data) (u v : String) : ∃ z, freshB g z = true :=
  ⟨FreshContractionEncoding.freshLabel (support g) u v,
    (freshB_iff g _).mpr (FreshContractionEncoding.freshLabel_not_old _ _ _)⟩

theorem swap_fresh_fixes_old (old : Finset String) (u v z x : String)
    (hz : z ∉ old) (hx : x ∈ old) :
    Equiv.swap (FreshContractionEncoding.freshLabel old u v) z x = x := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro he; exact FreshContractionEncoding.freshLabel_not_old old u v (he ▸ hx)
  · intro he; exact hz (he ▸ hx)

theorem mergeAt_from_accepted (old : Finset String) (u v z x : String)
    (hz : z ∉ old) (hx : x ∈ old) :
    mergeAt u v z x = Equiv.swap (FreshContractionEncoding.freshLabel old u v) z
      (FreshContractionEncoding.mapLabel old u v x) := by
  by_cases hp : x = u ∨ x = v
  · rw [mergeAt,if_pos hp,FreshContractionEncoding.mapLabel_of_pair old u v x hp]
    exact (Equiv.swap_apply_left _ _).symm
  · rw [mergeAt,if_neg hp,FreshContractionEncoding.mapLabel_of_other old u v x hp,
      swap_fresh_fixes_old old u v z x hz hx]

/-- Exactly the contracted pair, and no accidental third-node merges. -/
theorem mergeAt_fiber (old : Finset String) (u v z : String) (hz : z ∉ old)
    (x y : FreshContractionEncoding.Old old) : mergeAt u v z x.val = mergeAt u v z y.val ↔
      x = y ∨ ((x.val = u ∨ x.val = v) ∧ (y.val = u ∨ y.val = v)) := by
  rw [mergeAt_from_accepted old u v z x.val hz x.property,
    mergeAt_from_accepted old u v z y.val hz y.property]
  rw [(Equiv.swap _ _).injective.eq_iff]
  change (FreshContractionEncoding.vertexMap old u v x).val =
    (FreshContractionEncoding.vertexMap old u v y).val ↔ _
  rw [Subtype.val_inj]
  exact FreshContractionEncoding.vertexMap_fiber old u v x y

theorem accepted_delta_fresh {n m nt : Nat} (I : TriangleStarProgram.Input n m nt)
    (hI : TriangleStarProgram.CoreDomain I) : freshB (TriangleStarProgram.source I) (TriangleStarProgram.center I) = true :=
  (freshB_iff _ _).mpr (TriangleStarProgram.literal_fresh_guard I hI)

end

/-! A branch-by-branch logical dictionary, independent of execute?. These are
literal structural/applicability/row-constructor facts; no preservation is a
Pattern field. All six source families, including full module enumeration and
independent inverse stars with ambient edges, occur here. -/
def Builds (g h : Data) (suffix : String) (rs : List Row) (mapping : List (String × String)) : Prop :=
  GraphAcceptance.makeGraph? g suffix rs mapping = some h
def mergeSuffix (g : Data) (r : Row) : String :=
  if (GraphAcceptance.terminalNodes g).contains r.left || (GraphAcceptance.terminalNodes g).contains r.right
  then "_saturated" else "_zero"

def Pattern (g h : Data) : Move → Prop
  | .series z =>
      (GraphAcceptance.nodes g).contains z = true ∧ GraphAcceptance.nonterminalB g z = true ∧
      ∃ r s, GraphAcceptance.incident g z = [r,s] ∧ Builds g h ("_series_" ++ z)
        (GraphAcceptance.outside g z ++ [⟨GraphAcceptance.other z r,GraphAcceptance.other z s,min r.weight s.weight⟩])
        g.boundary_nodes
  | .module M =>
      M ∈ GraphAcceptance.subsets (GraphAcceptance.freeNodes g) ∧ M ≠ [] ∧
      GraphAcceptance.internalEdgeB g M = true ∧ ∃ u v, GraphAcceptance.moduleGateways g M = [u,v] ∧
      GraphAcceptance.moduleUniqueB g M u v = true ∧ Builds g h "_two_terminal"
        (g.weighted_edges.filter (fun r => !M.contains r.left && !M.contains r.right) ++
          [⟨u,v,GraphAcceptance.moduleMinimum g M u v⟩]) g.boundary_nodes ∧
        h.weighted_edges.length < g.weighted_edges.length
  | .zeroColumn i z => ∃ r, g.weighted_edges[i]? = some r ∧ GraphAcceptance.zeroColumnB g r = true ∧
      freshB g z = true ∧ Builds g h (mergeSuffix g r) (mergeRows g r.left r.right z)
        (mergeTerminals g r.left r.right z)
  | .inseparable u v z => GraphAcceptance.inseparableB g u v = true ∧ freshB g z = true ∧
      Builds g h "_inseparable" (mergeRows g u v z) (mergeTerminals g u v z)
  | .delta u v w z => u < v ∧ v < w ∧ ∃ r s t,
      GraphAcceptance.pairRow? g u v = some r ∧ GraphAcceptance.pairRow? g u w = some s ∧
      GraphAcceptance.pairRow? g v w = some t ∧ freshB g z = true ∧
      Builds g h "_delta_y" (deltaRows g u v w z r.weight s.weight t.weight) g.boundary_nodes
  | .star z => (GraphAcceptance.nodes g).contains z = true ∧ GraphAcceptance.nonterminalB g z = true ∧
      ∃ u a v b w c,
      ((GraphAcceptance.incident g z).map (fun r => (GraphAcceptance.other z r,r.weight))).mergeSort
        (fun p q => decide (p.1 ≤ q.1)) = [(u,a),(v,b),(w,c)] ∧
      0 < (a+b-c)/2 ∧ 0 < (a+c-b)/2 ∧ 0 < (b+c-a)/2 ∧
      Builds g h "_y_delta" (GraphAcceptance.outside g z ++
        [⟨u,v,(a+b-c)/2⟩,⟨u,w,(a+c-b)/2⟩,⟨v,w,(b+c-a)/2⟩]) g.boundary_nodes

theorem mergeAction_iff (g h : Data) (u v z suffix : String) :
    mergeAction? g u v z suffix = some h ↔ freshB g z = true ∧
      Builds g h suffix (mergeRows g u v z) (mergeTerminals g u v z) := by
  unfold mergeAction? Builds
  cases hf : freshB g z <;> simp only [hf,Bool.false_eq_true,if_false,if_true,reduceCtorEq,false_and,true_and]

theorem zeroAt_iff (g h : Data) (i : Nat) (z : String) : zeroAt? g i z = some h ↔ Pattern g h (.zeroColumn i z) := by
  change ((g.weighted_edges[i]?).bind (fun r =>
    if GraphAcceptance.zeroColumnB g r then
      mergeAction? g r.left r.right z (mergeSuffix g r) else none)) = some h ↔
    ∃ r, g.weighted_edges[i]?=some r ∧ GraphAcceptance.zeroColumnB g r=true ∧
      freshB g z=true ∧ Builds g h (mergeSuffix g r) (mergeRows g r.left r.right z)
        (mergeTerminals g r.left r.right z)
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨r,hr,he⟩
    split_ifs at he with hc
    exact ⟨r,hr,hc,(mergeAction_iff _ _ _ _ _ _).mp he⟩
  · rintro ⟨r,hr,hc,hf,hb⟩
    exact ⟨r,hr,by rw [if_pos hc]; exact (mergeAction_iff _ _ _ _ _ _).mpr ⟨hf,hb⟩⟩

theorem inseparableAt_iff (g h : Data) (u v z : String) :
    inseparableAt? g u v z = some h ↔ Pattern g h (.inseparable u v z) := by
  unfold inseparableAt? Pattern
  cases hc : GraphAcceptance.inseparableB g u v <;> simp only [hc,if_false,if_true,
    Bool.false_eq_true,reduceCtorEq,false_and,true_and,mergeAction_iff]

theorem deltaAt_iff (g h : Data) (u v w z : String) :
    deltaAt? g u v w z = some h ↔ Pattern g h (.delta u v w z) := by
  let f : Row → Option Data := fun r =>
    (GraphAcceptance.pairRow? g u w).bind (fun s =>
      (GraphAcceptance.pairRow? g v w).bind (fun t =>
        if freshB g z then GraphAcceptance.makeGraph? g "_delta_y"
          (deltaRows g u v w z r.weight s.weight t.weight) g.boundary_nodes else none))
  change (if !(decide (u<v ∧ v<w)) then none else
    (GraphAcceptance.pairRow? g u v).bind f) = some h ↔
    u<v ∧ v<w ∧ ∃ r s t,
      GraphAcceptance.pairRow? g u v=some r ∧ GraphAcceptance.pairRow? g u w=some s ∧
      GraphAcceptance.pairRow? g v w=some t ∧ freshB g z=true ∧
      Builds g h "_delta_y" (deltaRows g u v w z r.weight s.weight t.weight) g.boundary_nodes
  by_cases ho : u<v ∧ v<w
  · have hnot : Bool.not (decide (u<v ∧ v<w))=false := by rw [decide_eq_true ho]; rfl
    rw [hnot]
    change (GraphAcceptance.pairRow? g u v).bind f=some h ↔ _
    rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨r,hr,he⟩
      obtain ⟨s,hs,he⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨t,ht,he⟩ := Option.bind_eq_some_iff.mp he
      by_cases hf : freshB g z=true
      · exact ⟨ho.1,ho.2,r,s,t,hr,hs,ht,hf,by simpa only [if_pos hf] using he⟩
      · simp only [if_neg hf,reduceCtorEq] at he
    · rintro ⟨_,_,r,s,t,hr,hs,ht,hf,hb⟩
      refine ⟨r,hr,?_⟩
      apply Option.bind_eq_some_iff.mpr
      refine ⟨s,hs,?_⟩
      apply Option.bind_eq_some_iff.mpr
      exact ⟨t,ht,by simpa only [if_pos hf] using hb⟩
  · have hnot : Bool.not (decide (u<v ∧ v<w))=true := by rw [decide_eq_false ho]; rfl
    rw [hnot]
    simp only [if_true,reduceCtorEq]
    tauto

/-- Imported executors are exposed with change, so no foreign science eq_1
declarations are requested merely by unfolding their implementation. -/
theorem series_iff (g h : Data) (z : String) :
    GraphAcceptance.seriesAction? g z = some h ↔ Pattern g h (.series z) := by
  change (if !((GraphAcceptance.nodes g).contains z) || !GraphAcceptance.nonterminalB g z then none else
    match GraphAcceptance.incident g z with
    | [r,s] => GraphAcceptance.makeGraph? g ("_series_" ++ z)
      (GraphAcceptance.outside g z ++ [⟨GraphAcceptance.other z r,GraphAcceptance.other z s,min r.weight s.weight⟩])
      g.boundary_nodes
    | _ => none) = some h ↔ _
  unfold Pattern Builds
  cases hn : (GraphAcceptance.nodes g).contains z <;>
    cases ht : GraphAcceptance.nonterminalB g z <;> simp only [hn,ht,Bool.not_true,Bool.not_false,
      Bool.true_or,Bool.false_or,if_true,if_false,reduceCtorEq,Bool.false_eq_true,false_and,true_and]
  cases he : GraphAcceptance.incident g z with
  | nil => simp
  | cons r rs =>
    cases rs with
    | nil => simp
    | cons s ss => cases ss <;> simp

theorem module_iff (g h : Data) (M : List String) :
    GraphAcceptance.moduleAction? g M = some h ↔ Pattern g h (.module M) := by
  change (if !((GraphAcceptance.subsets (GraphAcceptance.freeNodes g)).contains M) || M.isEmpty ||
    !GraphAcceptance.internalEdgeB g M then none else
      match GraphAcceptance.moduleGateways g M with
      | [u,v] => if GraphAcceptance.moduleUniqueB g M u v then
        (GraphAcceptance.makeGraph? g "_two_terminal"
          (g.weighted_edges.filter (fun r => !M.contains r.left && !M.contains r.right) ++
            [⟨u,v,GraphAcceptance.moduleMinimum g M u v⟩]) g.boundary_nodes).bind (fun t =>
              if t.weighted_edges.length < g.weighted_edges.length then some t else none)
        else none
      | _ => none) = some h ↔ _
  unfold Pattern Builds
  by_cases hM : M=[]
  · subst M
    simp only [List.isEmpty_nil,Bool.or_true,Bool.true_or,if_true,reduceCtorEq,ne_eq,not_true_eq_false,false_and,and_false]
  have he : M.isEmpty=false := List.isEmpty_eq_false_iff.mpr hM
  cases hm : (GraphAcceptance.subsets (GraphAcceptance.freeNodes g)).contains M <;>
    cases hi : GraphAcceptance.internalEdgeB g M <;>
    simp only [he,hi,Bool.not_true,Bool.not_false,Bool.true_or,Bool.false_or,
      Bool.or_true,Bool.or_false,if_true,if_false,reduceCtorEq,Bool.false_eq_true,false_and,true_and,
      ← List.contains_iff_mem,hm,ne_eq,hM,not_false_eq_true]
  cases hg : GraphAcceptance.moduleGateways g M with
  | nil => simp
  | cons u us =>
    cases us with
    | nil => simp
    | cons v vs =>
      cases vs with
      | cons w ws => simp
      | nil =>
        simp only [List.cons.injEq,and_true,and_assoc,exists_and_left,exists_eq_left,exists_eq_right,exists_eq_left',exists_eq_right']
        cases hu : GraphAcceptance.moduleUniqueB g M u v <;> simp only [hu,if_true,if_false,
          Bool.false_eq_true,reduceCtorEq,false_and,true_and,Option.bind_eq_some_iff]
        constructor
        · rintro ⟨t,ht,he⟩
          split_ifs at he with hlen
          cases he
          exact ⟨ht,hlen⟩
        · rintro ⟨ht,hlen⟩; exact ⟨h,ht,by rw [if_pos hlen]⟩

theorem star_iff (g h : Data) (z : String) :
    GraphAcceptance.starAction? g z = some h ↔ Pattern g h (.star z) := by
  change (if !((GraphAcceptance.nodes g).contains z) || !GraphAcceptance.nonterminalB g z then none else
    match ((GraphAcceptance.incident g z).map (fun r => (GraphAcceptance.other z r,r.weight))).mergeSort
      (fun p q => decide (p.1 ≤ q.1)) with
    | [(u,a),(v,b),(w,c)] =>
      if 0 < (a+b-c)/2 && 0 < (a+c-b)/2 && 0 < (b+c-a)/2 then
        GraphAcceptance.makeGraph? g "_y_delta" (GraphAcceptance.outside g z ++
          [⟨u,v,(a+b-c)/2⟩,⟨u,w,(a+c-b)/2⟩,⟨v,w,(b+c-a)/2⟩]) g.boundary_nodes
      else none
    | _ => none) = some h ↔ _
  unfold Pattern Builds
  cases hn : (GraphAcceptance.nodes g).contains z <;>
    cases ht : GraphAcceptance.nonterminalB g z <;> simp only [hn,ht,Bool.not_true,Bool.not_false,
      Bool.true_or,Bool.false_or,if_true,if_false,reduceCtorEq,Bool.false_eq_true,false_and,true_and]
  generalize ((GraphAcceptance.incident g z).map (fun r => (GraphAcceptance.other z r,r.weight))).mergeSort
      (fun p q => decide (p.1 ≤ q.1)) = ns
  cases ns with
  | nil => simp
  | cons p ps =>
    cases ps with
    | nil => simp
    | cons q qs =>
      cases qs with
      | nil => simp
      | cons r rs =>
        cases rs with
        | cons s ss => simp
        | nil =>
          rcases p with ⟨u,a⟩; rcases q with ⟨v,b⟩; rcases r with ⟨w,c⟩
          simp only [List.cons.injEq,Prod.mk.injEq,and_true,and_assoc,exists_and_left,exists_eq_left,exists_eq_right,exists_eq_left',exists_eq_right']
          split_ifs with hp
          · simp only [Bool.and_eq_true,decide_eq_true_eq] at hp
            tauto
          · simp only [Bool.and_eq_true,decide_eq_true_eq] at hp
            tauto

theorem execute_iff_pattern (g h : Data) (m : Move) : execute? g m = some h ↔ Pattern g h m := by
  cases m with
  | series z => exact series_iff g h z
  | module M => exact module_iff g h M
  | zeroColumn i z => exact zeroAt_iff g h i z
  | inseparable u v z => exact inseparableAt_iff g h u v z
  | delta u v w z => exact deltaAt_iff g h u v w z
  | star z => exact star_iff g h z

theorem pattern_boundaries (g h : Data) (m : Move) (hp : Pattern g h m) : h.boundaries = g.boundaries := by
  cases m with
  | series z =>
    obtain ⟨_,_,r,s,_,hb⟩ := hp
    exact GraphAcceptance.makeGraph_boundaries _ _ _ _ _ hb
  | module M =>
    obtain ⟨_,_,_,u,v,_,_,hb,_⟩ := hp
    exact GraphAcceptance.makeGraph_boundaries _ _ _ _ _ hb
  | zeroColumn i z =>
    obtain ⟨r,_,_,_,hb⟩ := hp
    exact GraphAcceptance.makeGraph_boundaries _ _ _ _ _ hb
  | inseparable u v z => exact GraphAcceptance.makeGraph_boundaries _ _ _ _ _ hp.2.2
  | delta u v w z =>
    obtain ⟨_,_,r,s,t,_,_,_,_,hb⟩ := hp
    exact GraphAcceptance.makeGraph_boundaries _ _ _ _ _ hb
  | star z =>
    obtain ⟨_,_,u,a,v,b,w,c,_,_,_,_,hb⟩ := hp
    exact GraphAcceptance.makeGraph_boundaries _ _ _ _ _ hb

structure Primitive (g h : Data) where
  move : Move
  choice : historicalShape move ∈ GraphAcceptance.potentialMoves g
  executed : execute? g move = some h
  accepted : semanticGuardB g h = true

namespace Primitive
variable {g h : Data}

def ofAdmission (m : Move) (ha : admitB g m h = true) : Primitive g h := by
  obtain ⟨hc,he,vg,vh,hg⟩ := (admitB_iff g h m).mp ha
  exact ⟨m,hc,he,by simp only [semanticGuardB,Bool.and_eq_true,GraphAcceptance.structuralB_iff]; exact ⟨⟨vg,vh⟩,hg⟩⟩

theorem admission (f : Primitive g h) : admitB g f.move h = true := by
  simp only [admitB,choiceB,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq]
  exact ⟨⟨f.choice,f.executed⟩,f.accepted⟩

theorem structural (f : Primitive g h) : GraphAcceptance.Valid g ∧ GraphAcceptance.Valid h := by
  obtain ⟨_,_,vg,vh,_⟩ := (admitB_iff g h f.move).mp f.admission
  exact ⟨vg,vh⟩
theorem guard (f : Primitive g h) : GraphAcceptance.guardB g h = true :=
  ((admitB_iff g h f.move).mp f.admission).2.2.2.2
theorem labels (f : Primitive g h) : g.boundaries = h.boundaries :=
  (pattern_boundaries g h f.move ((execute_iff_pattern g h f.move).mp f.executed)).symm
theorem unique (f : Primitive g h) : GraphAcceptance.uniqueB (GraphAcceptance.analyze g) = true ∧
    GraphAcceptance.uniqueB (GraphAcceptance.analyze h) = true := by
  have hc := GraphAcceptance.cachedGuardB_earns g h (GraphAcceptance.analyze g) f.guard
  exact ⟨hc.2.1,hc.2.2.1⟩

end Primitive

theorem primitive_dictionary (g h : Data) : Nonempty (Primitive g h) ↔
    ∃ m, historicalShape m ∈ GraphAcceptance.potentialMoves g ∧ Pattern g h m ∧ semanticGuardB g h = true := by
  constructor
  · rintro ⟨f⟩; exact ⟨f.move,f.choice,(execute_iff_pattern g h f.move).mp f.executed,f.accepted⟩
  · rintro ⟨m,hc,hp,ha⟩; exact ⟨⟨m,hc,(execute_iff_pattern g h m).mpr hp,ha⟩⟩

noncomputable section
open scoped Classical

def native (g : Data) (R : List String) : ℝ :=
  CutGraph.minCut (graph g) (boundary g) (GraphAcceptance.region g R) (capacity g)

theorem Primitive.native {g h : Data} (f : Primitive g h) (R : List String) (hR : R <+ g.boundaries) :
    native g R = native h R :=
  GraphAcceptance.guard_native_all_labels g h (GraphAcceptance.analyze g) f.structural.1 f.structural.2
    f.labels f.guard R hR

theorem fingerprint_regions (a : List GraphAcceptance.RegionResult) :
    (GraphAcceptance.fingerprint a).map Prod.fst = a.map GraphAcceptance.RegionResult.region := by
  change (a.map (fun r => (r.region,r.value))).map Prod.fst = _
  rw [List.map_map]
  rfl

theorem fingerprint_values (a : List GraphAcceptance.RegionResult) :
    (GraphAcceptance.fingerprint a).map Prod.snd = a.map GraphAcceptance.RegionResult.value := by
  change (a.map (fun r => (r.region,r.value))).map Prod.snd = _
  rw [List.map_map]
  rfl

/-- A proved computation-level characterization, rather than a cache record
whose fields assume native correctness. This is also the missing converse to
the imported cachedGuardB_earns needed for representative acceptance. -/
theorem guardB_iff (g h : Data) : GraphAcceptance.guardB g h = true ↔
    GraphAcceptance.uniqueB (GraphAcceptance.analyze g) = true ∧
    GraphAcceptance.uniqueB (GraphAcceptance.analyze h) = true ∧
    GraphAcceptance.fingerprint (GraphAcceptance.analyze g) =
      GraphAcceptance.fingerprint (GraphAcceptance.analyze h) := by
  constructor
  · intro ha
    obtain ⟨_,ug,uh,hr,hv⟩ := GraphAcceptance.cachedGuardB_earns g h (GraphAcceptance.analyze g) ha
    exact ⟨ug,uh,(GraphAcceptance.fingerprint_of_components _ _ hr hv).symm⟩
  · rintro ⟨ug,uh,hf⟩
    have hr := congrArg (List.map Prod.fst) hf
    have hv := congrArg (List.map Prod.snd) hf
    rw [fingerprint_regions,fingerprint_regions] at hr
    rw [fingerprint_values,fingerprint_values] at hv
    have he := (GraphAcceptance.sameFingerprintUnique_iff (GraphAcceptance.analyze g) h
      (GraphAcceptance.analyze h)).mpr ⟨rfl,uh,hr.symm,hv.symm⟩
    change ((GraphAcceptance.analyze g == GraphAcceptance.analyze g) &&
      GraphAcceptance.uniqueB (GraphAcceptance.analyze g) &&
      (GraphAcceptance.sameFingerprintUnique (GraphAcceptance.analyze g) h).isSome) = true
    rw [he]
    simp only [beq_self_eq_true,ug,Option.isSome_some,Bool.true_and]

theorem guard_transport {g h g' h' : Data}
    (i : TerminalFixedWeightedKey.WeightedIso g g') (j : TerminalFixedWeightedKey.WeightedIso h h') :
    GraphAcceptance.guardB g h = true ↔ GraphAcceptance.guardB g' h' = true := by
  rw [guardB_iff,guardB_iff]
  rw [← i.uniqueB_iff,← j.uniqueB_iff,← i.fingerprint,← j.fingerprint]

/-- This earns acceptance on another checked structural presentation. It
does not pretend to earn the still-separate family proposal equation. -/
theorem semanticGuard_transport {g h g' h' : Data}
    (i : TerminalFixedWeightedKey.WeightedIso g g') (j : TerminalFixedWeightedKey.WeightedIso h h')
    (vg : GraphAcceptance.Valid g) (vh : GraphAcceptance.Valid h)
    (vg' : GraphAcceptance.Valid g') (vh' : GraphAcceptance.Valid h') :
    semanticGuardB g h = true ↔ semanticGuardB g' h' = true := by
  simp only [semanticGuardB,Bool.and_eq_true,GraphAcceptance.structuralB_iff,
    vg,vh,vg',vh',true_and]
  exact guard_transport i j

/-- Original mathematical admission criterion. This proposition is used ONLY
as the comparison target of an iff theorem; it is never a primitive, frame,
span, cache or category-record field. The algorithms earn all its returns. -/
def NativeAdmission (g h : Data) : Prop :=
  GraphAcceptance.Valid g ∧ GraphAcceptance.Valid h ∧
  (∀ R ∈ GraphAcceptance.regions g, ∃! s : Cut (boundary g) (GraphAcceptance.region g R),
    DeltaStar.IsMinimum (graph g) (capacity g) s) ∧
  (∀ R ∈ GraphAcceptance.regions h, ∃! s : Cut (boundary h) (GraphAcceptance.region h R),
    DeltaStar.IsMinimum (graph h) (capacity h) s) ∧
  ∀ R ∈ GraphAcceptance.regions g, native g R = native h R

theorem semanticGuard_native_iff (g h : Data) (hlabels : g.boundaries = h.boundaries) :
    semanticGuardB g h = true ↔ NativeAdmission g h := by
  constructor
  · intro ha
    have hs := ha
    simp only [semanticGuardB,Bool.and_eq_true,GraphAcceptance.structuralB_iff] at hs
    obtain ⟨⟨vg,vh⟩,hg⟩ := hs
    obtain ⟨ug,uh,_⟩ := (guardB_iff g h).mp hg
    refine ⟨vg,vh,(GraphAcceptance.uniqueB_iff g).mp ug,(GraphAcceptance.uniqueB_iff h).mp uh,?_⟩
    intro R hR
    exact (GraphAcceptance.guard_native_proper g h (GraphAcceptance.analyze g) hg R hR).1
  · rintro ⟨vg,vh,ug,uh,he⟩
    have hregions : GraphAcceptance.regions g = GraphAcceptance.regions h := by
      change ((g.boundaries.sublists).filter _) = ((h.boundaries.sublists).filter _)
      rw [hlabels]
    have hf : GraphAcceptance.fingerprint (GraphAcceptance.analyze g) =
        GraphAcceptance.fingerprint (GraphAcceptance.analyze h) := by
      rw [GraphAcceptance.fingerprint_analyze,GraphAcceptance.fingerprint_analyze,← hregions]
      apply List.map_congr_left
      intro R hR
      have hq := he R hR
      change CutGraph.minCut (graph g) (boundary g) (GraphAcceptance.region g R) (capacity g) =
        CutGraph.minCut (graph h) (boundary h) (GraphAcceptance.region h R) (capacity h) at hq
      rw [GraphAcceptance.native_value,GraphAcceptance.native_value] at hq
      exact Prod.ext rfl (by exact_mod_cast hq)
    have hg := (guardB_iff g h).mpr ⟨(GraphAcceptance.uniqueB_iff g).mpr ug,(GraphAcceptance.uniqueB_iff h).mpr uh,hf⟩
    simp only [semanticGuardB,Bool.and_eq_true,GraphAcceptance.structuralB_iff]
    exact ⟨⟨vg,vh⟩,hg⟩

/-- Same proper terminal-label query on the two original native carriers. -/
def labelCuts {g h : Data} (i : TerminalFixedWeightedKey.WeightedIso g h) (R : List String) :
    Cut (boundary g) (GraphAcceptance.region g R) ≃ Cut (boundary h) (GraphAcceptance.region h R) where
  toFun s := ⟨fun y => s.val (i.vertex.symm y),by
    intro y hy
    have hb : i.vertex.symm y ∈ boundary g := by
      rw [← i.boundary_image,Finset.mem_image] at hy
      rcases hy with ⟨x,hx,rfl⟩
      simpa only [Equiv.symm_apply_apply] using hx
    have hm : i.vertex.symm y ∈ GraphAcceptance.region g R ↔ y ∈ GraphAcceptance.region h R := by
      rw [← i.region_image,Finset.mem_image]
      constructor
      · intro hx
        exact ⟨i.vertex.symm y,hx,i.vertex.apply_symm_apply y⟩
      · rintro ⟨x,hx,rfl⟩
        simpa only [Equiv.symm_apply_apply] using hx
    simpa only [hm] using s.property (i.vertex.symm y) hb⟩
  invFun t := ⟨fun x => t.val (i.vertex x),by
    intro x hx
    have hb : i.vertex x ∈ boundary h := by rw [← i.boundary_image,Finset.mem_image]; exact ⟨x,hx,rfl⟩
    have hm : i.vertex x ∈ GraphAcceptance.region h R ↔ x ∈ GraphAcceptance.region g R := by
      rw [← i.region_image,Finset.mem_image]
      constructor
      · rintro ⟨a,ha,he⟩
        exact i.vertex.injective he ▸ ha
      · intro hx
        exact ⟨x,hx,rfl⟩
    simpa only [hm] using t.property (i.vertex x) hb⟩
  left_inv s := by apply Subtype.ext; funext x; simp
  right_inv t := by apply Subtype.ext; funext y; simp

theorem labelCuts_apply {g h : Data} (i : TerminalFixedWeightedKey.WeightedIso g h) (R : List String)
    (s : Cut (boundary g) (GraphAcceptance.region g R)) (x : Vertex g) :
    (labelCuts i R s).val (i.vertex x) = s.val x := by
  change s.val (i.vertex.symm (i.vertex x)) = s.val x
  rw [i.vertex.symm_apply_apply]

theorem labelCuts_cost {g h : Data} (i : TerminalFixedWeightedKey.WeightedIso g h) (R : List String)
    (s : Cut (boundary g) (GraphAcceptance.region g R)) :
    DeltaStar.cost (graph h) (capacity h) (labelCuts i R s).val =
      DeltaStar.cost (graph g) (capacity g) s.val := i.cost s.val

theorem labelCuts_minimum {g h : Data} (i : TerminalFixedWeightedKey.WeightedIso g h) (R : List String)
    (s : Cut (boundary g) (GraphAcceptance.region g R)) :
    DeltaStar.IsMinimum (graph h) (capacity h) (labelCuts i R s) ↔
      DeltaStar.IsMinimum (graph g) (capacity g) s := by
  constructor
  · intro hs t
    have he := hs (labelCuts i R t)
    rw [labelCuts_cost,labelCuts_cost] at he
    exact he
  · intro hs t
    obtain ⟨u,rfl⟩ := (labelCuts i R).surjective t
    rw [labelCuts_cost,labelCuts_cost]
    exact hs u

/-- The computed selected source side signatures, not only values, transport
because the computed legal query has exactly one full native minimizing cut. -/
theorem selectedCut_transport {g h : Data} (i : TerminalFixedWeightedKey.WeightedIso g h)
    (ug : GraphAcceptance.uniqueB (GraphAcceptance.analyze g) = true)
    (R : List String) (hR : R ∈ GraphAcceptance.regions g) :
    labelCuts i R (GraphAcceptance.selectedCut g R) = GraphAcceptance.selectedCut h R := by
  have uh := i.uniqueB_iff.mp ug
  obtain ⟨t,_,ht⟩ := (GraphAcceptance.uniqueB_iff h).mp uh R (i.regions_eq ▸ hR)
  exact (ht _ ((labelCuts_minimum i R _).mpr (GraphAcceptance.selectedCut_minimum g R))).trans
    (ht _ (GraphAcceptance.selectedCut_minimum h R)).symm

theorem selectedBits_transport {g h : Data} (i : TerminalFixedWeightedKey.WeightedIso g h)
    (ug : GraphAcceptance.uniqueB (GraphAcceptance.analyze g) = true)
    (R : List String) (hR : R ∈ GraphAcceptance.regions g) (x : Vertex g) :
    GraphAcceptance.bits h R (GraphAcceptance.selected h R) (i.map x.val) =
      GraphAcceptance.bits g R (GraphAcceptance.selected g R) x.val := by
  have he := congrArg (fun s : Cut (boundary h) (GraphAcceptance.region h R) => s.val (i.vertex x))
    (selectedCut_transport i ug R hR)
  change (labelCuts i R (GraphAcceptance.selectedCut g R)).val (i.vertex x) =
    (GraphAcceptance.selectedCut h R).val (i.vertex x) at he
  rw [labelCuts_apply] at he
  change (GraphAcceptance.selectedCut h R).val (i.vertex x) = (GraphAcceptance.selectedCut g R).val x
  exact he.symm

def SignatureAgree (g : Data) (u v : String) : Prop := ∀ R ∈ GraphAcceptance.regions g,
  GraphAcceptance.bits g R (GraphAcceptance.selected g R) u =
    GraphAcceptance.bits g R (GraphAcceptance.selected g R) v

theorem signature_transport {g h : Data} (i : TerminalFixedWeightedKey.WeightedIso g h)
    (ug : GraphAcceptance.uniqueB (GraphAcceptance.analyze g) = true)
    (x y : Vertex g) : SignatureAgree g x.val y.val ↔ SignatureAgree h (i.map x.val) (i.map y.val) := by
  constructor
  · intro hs R hR
    have hgR := i.regions_eq.symm ▸ hR
    rw [selectedBits_transport i ug R hgR x,selectedBits_transport i ug R hgR y]
    exact hs R hgR
  · intro hs R hR
    have hhR := i.regions_eq ▸ hR
    have he := hs R hhR
    rw [selectedBits_transport i ug R hR x,selectedBits_transport i ug R hR y] at he
    exact he

theorem zeroColumnB_iff (g : Data) (r : Row) : GraphAcceptance.zeroColumnB g r = true ↔
    SignatureAgree g r.left r.right := by
  change ((GraphAcceptance.regions g).all (fun R =>
    GraphAcceptance.bits g R (GraphAcceptance.selected g R) r.left ==
      GraphAcceptance.bits g R (GraphAcceptance.selected g R) r.right)) = true ↔ _
  simp only [List.all_eq_true,beq_iff_eq,SignatureAgree]

theorem zero_signature_transport {g h : Data} (i : TerminalFixedWeightedKey.WeightedIso g h)
    (ug : GraphAcceptance.uniqueB (GraphAcceptance.analyze g) = true) (r : Row) (hr : r ∈ g.weighted_edges) :
    GraphAcceptance.zeroColumnB g r = true ↔ SignatureAgree h (i.map r.left) (i.map r.right) := by
  rw [zeroColumnB_iff]
  exact signature_transport i ug
    ⟨r.left,(TerminalFixedWeightedKey.row_endpoint_mem g r hr).1⟩
    ⟨r.right,(TerminalFixedWeightedKey.row_endpoint_mem g r hr).2⟩

theorem inseparableB_iff (g : Data) (u v : String) : GraphAcceptance.inseparableB g u v = true ↔
    u < v ∧ u ∈ support g ∧ v ∈ support g ∧ u ∉ GraphAcceptance.terminalNodes g ∧
    v ∉ GraphAcceptance.terminalNodes g ∧ SignatureAgree g u v := by
  change (decide (u < v) && (GraphAcceptance.nodes g).contains u && (GraphAcceptance.nodes g).contains v &&
    GraphAcceptance.nonterminalB g u && GraphAcceptance.nonterminalB g v &&
      (GraphAcceptance.regions g).all (fun R =>
        GraphAcceptance.bits g R (GraphAcceptance.selected g R) u ==
          GraphAcceptance.bits g R (GraphAcceptance.selected g R) v)) = true ↔ _
  have hn (x : String) : GraphAcceptance.nonterminalB g x = true ↔ x ∉ GraphAcceptance.terminalNodes g := by
    change (!((GraphAcceptance.terminalNodes g).contains x)) = true ↔ _
    simp
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem,GraphAcceptance.mem_nodes,
    hn,List.all_eq_true,beq_iff_eq,SignatureAgree,and_assoc]

theorem inseparable_applicability_transport {g h : Data}
    (i : TerminalFixedWeightedKey.WeightedIso g h)
    (ug : GraphAcceptance.uniqueB (GraphAcceptance.analyze g) = true)
    (u v : String) (hb : GraphAcceptance.inseparableB g u v = true) :
    GraphAcceptance.inseparableB h (min (i.map u) (i.map v)) (max (i.map u) (i.map v)) = true := by
  obtain ⟨huv,hu,hv,hut,hvt,hs⟩ := (inseparableB_iff g u v).mp hb
  have hne : i.map u ≠ i.map v := fun he => huv.ne (i.map_inj hu hv he)
  have hmU := i.map_mem u hu
  have hmV := i.map_mem v hv
  have htU : i.map u ∉ GraphAcceptance.terminalNodes h := fun he => hut ((i.terminal_iff u hu).mp he)
  have htV : i.map v ∉ GraphAcceptance.terminalNodes h := fun he => hvt ((i.terminal_iff v hv).mp he)
  have hsig := (signature_transport i ug ⟨u,hu⟩ ⟨v,hv⟩).mp hs
  apply (inseparableB_iff h _ _).mpr
  rcases le_total (i.map u) (i.map v) with hle | hle
  · simpa [min_eq_left hle,max_eq_right hle] using
      (show i.map u < i.map v ∧ _ from ⟨lt_of_le_of_ne hle hne,hmU,hmV,htU,htV,hsig⟩)
  · have hsig' : SignatureAgree h (i.map v) (i.map u) := fun R hR => (hsig R hR).symm
    simpa [min_eq_right hle,max_eq_left hle] using
      (show i.map v < i.map u ∧ _ from ⟨lt_of_le_of_ne hle hne.symm,hmV,hmU,htV,htU,hsig'⟩)

/-! A source constructor certificate for every output row. This is needed
for the remaining normalized-row covariance clause and retains ALL parallel
input occurrences, including exact sums and the strict positive filter. -/
theorem normalized_row_iff (rs : List Row) (r : Row) : r ∈ GraphAcceptance.normalizeRows rs ↔
    ∃ p ∈ rs.map GraphAcceptance.rowKey, 0 < GraphAcceptance.sumFor rs p ∧
      r = ⟨p.1,p.2,GraphAcceptance.sumFor rs p⟩ := by
  change r ∈ ((rs.map GraphAcceptance.rowKey).dedup.mergeSort GraphAcceptance.pairLe).filterMap
    (fun p => if 0 < GraphAcceptance.sumFor rs p then
      some (⟨p.1,p.2,GraphAcceptance.sumFor rs p⟩ : Row) else none) ↔ _
  simp only [List.mem_filterMap,List.mem_mergeSort,List.mem_dedup]
  constructor
  · rintro ⟨p,hp,he⟩
    split_ifs at he with hpos
    exact ⟨p,hp,hpos,(Option.some.inj he).symm⟩
  · rintro ⟨p,hp,hpos,rfl⟩
    exact ⟨p,hp,by rw [if_pos hpos]⟩

theorem normalized_rows_nodup (rs : List Row) : (GraphAcceptance.normalizeRows rs).Nodup := by
  change (((rs.map GraphAcceptance.rowKey).dedup.mergeSort GraphAcceptance.pairLe).filterMap
    (fun p => if 0 < GraphAcceptance.sumFor rs p then
      some (⟨p.1,p.2,GraphAcceptance.sumFor rs p⟩ : Row) else none)).Nodup
  apply List.Nodup.filterMap
  · intro p q r hp hq
    split_ifs at hp hq with hp' hq' <;> simp only [Option.mem_some_iff,Option.not_mem_none] at hp hq
    · have he : (⟨p.1,p.2,GraphAcceptance.sumFor rs p⟩ : Row) =
          ⟨q.1,q.2,GraphAcceptance.sumFor rs q⟩ := hp.trans hq.symm
      exact Prod.ext (congrArg Row.left he) (congrArg Row.right he)
    all_goals contradiction
  · exact (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _)

def sortPair (p : String × String) : String × String := (min p.1 p.2,max p.1 p.2)
def keyMap (e : String ≃ String) (p : String × String) : String × String := sortPair (e p.1,e p.2)
theorem rowKey_fields (r : Row) : GraphAcceptance.rowKey r = (min r.left r.right,max r.left r.right) := rfl
theorem mapRow_fields (f : String → String) (r : Row) : TerminalFixedWeightedKey.mapRow f r =
    ⟨min (f r.left) (f r.right),max (f r.left) (f r.right),r.weight⟩ := rfl

theorem sortPair_sym (p : String × String) : Sym2.mk (sortPair p) = Sym2.mk p := by
  rcases le_total p.1 p.2 with h | h
  · simp only [sortPair,min_eq_left h,max_eq_right h]
  · simp only [sortPair,min_eq_right h,max_eq_left h]
    exact Sym2.eq_swap

theorem canonical_pair_eq (p q : String × String) (hp : p.1 ≤ p.2) (hq : q.1 ≤ q.2)
    (he : Sym2.mk p = Sym2.mk q) : p = q := by
  rcases Sym2.mk_eq_mk_iff.mp he with he | he
  · exact he
  · have h₁ : p.1 = q.2 := congrArg Prod.fst he
    have h₂ : p.2 = q.1 := congrArg Prod.snd he
    have hl : p.1 = q.1 := le_antisymm (by simpa [h₂] using hp) (by simpa [h₁] using hq)
    exact Prod.ext hl (h₂.trans (hl.symm.trans h₁))

theorem keyMap_injective (e : String ≃ String) (p q : String × String)
    (hp : p.1 ≤ p.2) (hq : q.1 ≤ q.2) (he : keyMap e p = keyMap e q) : p = q := by
  have hsym : Sym2.map e (Sym2.mk p) = Sym2.map e (Sym2.mk q) := by
    have he' := congrArg Sym2.mk he
    simpa only [keyMap,sortPair_sym,Sym2.map_mk,Prod.map] using he'
  exact canonical_pair_eq p q hp hq (Sym2.map.injective e.injective hsym)

theorem rowKey_canonical (r : Row) : (GraphAcceptance.rowKey r).1 ≤ (GraphAcceptance.rowKey r).2 := min_le_max

theorem rowKey_map (e : String ≃ String) (r : Row) :
    GraphAcceptance.rowKey (TerminalFixedWeightedKey.mapRow e r) = keyMap e (GraphAcceptance.rowKey r) := by
  apply canonical_pair_eq _ _ (rowKey_canonical _) min_le_max
  rw [rowKey_fields,mapRow_fields]
  change Sym2.mk (sortPair (sortPair (e r.left,e r.right))) =
    Sym2.mk (sortPair (e (min r.left r.right),e (max r.left r.right)))
  rw [sortPair_sym,sortPair_sym,sortPair_sym]
  exact congrArg (Sym2.map e) (sortPair_sym (r.left,r.right)).symm

/-- Exact rational canonical-fiber-sum transport. No sign hypothesis and no
deletion of any input occurrence is used in this identity. -/
theorem sumFor_map (e : String ≃ String) (rs : List Row) (p : String × String) (hp : p.1 ≤ p.2) :
    GraphAcceptance.sumFor (rs.map (TerminalFixedWeightedKey.mapRow e)) (keyMap e p) =
      GraphAcceptance.sumFor rs p := by
  change (((rs.map (TerminalFixedWeightedKey.mapRow e)).map (fun r =>
    if GraphAcceptance.rowKey r = keyMap e p then r.weight else 0)).sum) =
    ((rs.map (fun r => if GraphAcceptance.rowKey r = p then r.weight else 0)).sum)
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  change (if GraphAcceptance.rowKey (TerminalFixedWeightedKey.mapRow e r)=keyMap e p
    then (TerminalFixedWeightedKey.mapRow e r).weight else 0) =
    (if GraphAcceptance.rowKey r=p then r.weight else 0)
  have he : GraphAcceptance.rowKey (TerminalFixedWeightedKey.mapRow e r) = keyMap e p ↔
      GraphAcceptance.rowKey r = p := by
    rw [rowKey_map]
    exact ⟨keyMap_injective e _ p (rowKey_canonical r) hp,fun h => congrArg (keyMap e) h⟩
  by_cases hm : GraphAcceptance.rowKey r = p
  · have him := he.mpr hm
    simp only [hm,him,if_true]
    rfl
  · have him : GraphAcceptance.rowKey (TerminalFixedWeightedKey.mapRow e r) ≠ keyMap e p := fun h => hm (he.mp h)
    simp only [hm,him,if_false]

theorem normalized_row_canonical (rs : List Row) (r : Row) (hr : r ∈ GraphAcceptance.normalizeRows rs) :
    r.left ≤ r.right := by
  obtain ⟨p,hp,_,rfl⟩ := (normalized_row_iff rs r).mp hr
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hp
  exact rowKey_canonical s

theorem mapRow_injective_canonical (e : String ≃ String) (r s : Row)
    (hr : r.left ≤ r.right) (hs : s.left ≤ s.right)
    (he : TerminalFixedWeightedKey.mapRow e r = TerminalFixedWeightedKey.mapRow e s) : r = s := by
  have hp : (r.left,r.right) = (s.left,s.right) := keyMap_injective e _ _ hr hs
    (congrArg (fun r : Row => (r.left,r.right)) he)
  have hw := congrArg Row.weight he
  have hl := congrArg Prod.fst hp
  have ht := congrArg Prod.snd hp
  cases r; cases s; cases hl; cases ht; cases hw; rfl

/-- Full normalizeRows covariance under a vertex permutation. This is the
source grouping/sorting/positive-filter return, not only cost preservation.
It retains arbitrary signed parallel occurrences and arbitrary row order. -/
theorem normalizeRows_covariant (e : String ≃ String) (rs : List Row) :
    ((GraphAcceptance.normalizeRows rs).map (TerminalFixedWeightedKey.mapRow e)).Perm
      (GraphAcceptance.normalizeRows (rs.map (TerminalFixedWeightedKey.mapRow e))) := by
  apply (List.perm_ext_iff_of_nodup
    (List.Nodup.map_on (fun r hr s hs he => mapRow_injective_canonical e r s
      (normalized_row_canonical rs r hr) (normalized_row_canonical rs s hs) he)
      (normalized_rows_nodup rs))
    (normalized_rows_nodup _)).mpr
  intro r
  constructor
  · rintro hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    obtain ⟨p,hp,hpos,rfl⟩ := (normalized_row_iff rs s).mp hs
    obtain ⟨t,ht,htp⟩ := List.mem_map.mp hp
    have hpc : p.1 ≤ p.2 := htp ▸ rowKey_canonical t
    have hsum := sumFor_map e rs p hpc
    apply (normalized_row_iff _ _).mpr
    refine ⟨keyMap e p,?_,by simpa only [hsum] using hpos,?_⟩
    · exact List.mem_map.mpr ⟨TerminalFixedWeightedKey.mapRow e t,
        List.mem_map.mpr ⟨t,ht,rfl⟩,(rowKey_map e t).trans (congrArg (keyMap e) htp)⟩
    · rw [mapRow_fields,hsum]
      rfl
  · intro hr
    obtain ⟨q,hq,hpos,he⟩ := (normalized_row_iff _ r).mp hr
    obtain ⟨s,hs,hsp⟩ := List.mem_map.mp hq
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    let p := GraphAcceptance.rowKey t
    have hq' : q = keyMap e p := hsp.symm.trans (rowKey_map e t)
    have hsum := sumFor_map e rs p (rowKey_canonical t)
    have hp : p ∈ rs.map GraphAcceptance.rowKey := List.mem_map.mpr ⟨t,ht,rfl⟩
    let old : Row := ⟨p.1,p.2,GraphAcceptance.sumFor rs p⟩
    have hold : old ∈ GraphAcceptance.normalizeRows rs := (normalized_row_iff _ _).mpr
      ⟨p,hp,by simpa only [hq',hsum] using hpos,rfl⟩
    refine List.mem_map.mpr ⟨old,hold,?_⟩
    rw [he,hq',hsum,mapRow_fields]
    rfl

/-- Extend a finite-support isomorphism through the finite union of its two
supports, then fix the complement in String. String itself is NOT assumed
finite. The extension is used only in proofs, never as an executable checker. -/
def globalExtension {g h : Data} (i : TerminalFixedWeightedKey.WeightedIso g h) : String ≃ String := by
  let U := support g ∪ support h
  let e : {x : FreshContractionEncoding.Old U // x.val ∈ support g} ≃
      {x : FreshContractionEncoding.Old U // x.val ∈ support h} :=
    { toFun := fun x => ⟨⟨i.map x.val.val,Finset.mem_union_right _ (i.map_mem _ x.property)⟩,
        i.map_mem _ x.property⟩
      invFun := fun y => ⟨⟨i.inv y.val.val,Finset.mem_union_left _ (i.inv_mem _ y.property)⟩,
        i.inv_mem _ y.property⟩
      left_inv := by intro x; apply Subtype.ext; apply Subtype.ext; exact i.left_inv _ x.property
      right_inv := by intro y; apply Subtype.ext; apply Subtype.ext; exact i.right_inv _ y.property }
  exact (Equiv.extendSubtype e).extendDomain (Equiv.refl (FreshContractionEncoding.Old U))

theorem globalExtension_apply {g h : Data} (i : TerminalFixedWeightedKey.WeightedIso g h)
    (x : String) (hx : x ∈ support g) : globalExtension i x = i.map x := by
  change ((Equiv.extendSubtype _).extendDomain (Equiv.refl _)) x = _
  rw [Equiv.Perm.extendDomain_apply_subtype _ _ (Finset.mem_union_left _ hx)]
  simp only [Equiv.refl_symm,Equiv.refl_apply]
  rw [Equiv.extendSubtype_apply_of_mem
    (α := FreshContractionEncoding.Old (support g ∪ support h)) _
    ⟨x,Finset.mem_union_left _ hx⟩ hx]
  rfl

theorem globalExtension_symm_apply {g h : Data} (i : TerminalFixedWeightedKey.WeightedIso g h)
    (y : String) (hy : y ∈ support h) : (globalExtension i).symm y = i.inv y := by
  apply (globalExtension i).injective
  rw [(globalExtension i).apply_symm_apply,globalExtension_apply i _ (i.inv_mem _ hy),i.right_inv _ hy]

theorem rows_norm_idempotent (rs : List Row) :
    (rs.map TerminalFixedWeightedKey.normRow).map TerminalFixedWeightedKey.normRow =
      rs.map TerminalFixedWeightedKey.normRow := by
  rw [List.map_map]
  exact List.map_congr_left (fun r hr => TerminalFixedWeightedKey.normRow_idempotent r)

/-- Structural output isomorphism from exact weighted-row and terminal tuple
permutations. Support surjectivity is earned from the accepted full codec
coverage law; it is not another assumption. -/
def isoOfRowPerm (g h : Data) (e : String ≃ String) (hl : g.boundaries = h.boundaries)
    (ht : (TerminalFixedWeightedKey.mapTerminals g e).Perm h.boundary_nodes)
    (hr : (TerminalFixedWeightedKey.mapRows g e).Perm (TerminalFixedWeightedKey.rows h)) :
    TerminalFixedWeightedKey.WeightedIso g h := by
  have he : TerminalFixedWeightedKey.encode g e = TerminalFixedWeightedKey.encode h id := by
    apply (TerminalFixedWeightedKey.encode_eq_iff _ _ _ _).mpr
    exact ⟨hl,by simpa [TerminalFixedWeightedKey.mapTerminals] using ht,hr⟩
  have hs : ∀ z, (∃ x ∈ support g, e x = z) ↔ z ∈ support h := by
    intro z
    simpa using TerminalFixedWeightedKey.encode_support_eq g h e id he z
  exact ⟨e,e.symm,fun x hx => (hs _).mp ⟨x,hx,rfl⟩,
    fun y hy => by
      obtain ⟨x,hx,hxy⟩ := (hs y).mpr hy
      simpa [← hxy] using hx,
    fun _ _ => e.symm_apply_apply _,fun _ _ => e.apply_symm_apply _,hl,ht,hr⟩

def relabel (g : Data) (e : String ≃ String) : Data :=
  ⟨g.name,g.family,g.boundaries,TerminalFixedWeightedKey.mapTerminals g e,
    TerminalFixedWeightedKey.mapRows g e⟩

theorem normRow_mapRow (f : String → String) (r : Row) :
    TerminalFixedWeightedKey.normRow (TerminalFixedWeightedKey.mapRow f r) =
      TerminalFixedWeightedKey.mapRow f r := by
  exact TerminalFixedWeightedKey.normRow_idempotent ⟨f r.left,f r.right,r.weight⟩

def relabelIso (g : Data) (e : String ≃ String) : TerminalFixedWeightedKey.WeightedIso g (relabel g e) :=
  isoOfRowPerm g (relabel g e) e rfl (List.Perm.refl _) (by
    apply List.Perm.of_eq
    change TerminalFixedWeightedKey.mapRows g e =
      (TerminalFixedWeightedKey.mapRows g e).map TerminalFixedWeightedKey.normRow
    simp only [TerminalFixedWeightedKey.mapRows,List.map_map,normRow_mapRow,Function.comp_def])

theorem normalizeRows_norm (rs : List Row) :
    GraphAcceptance.normalizeRows (rs.map TerminalFixedWeightedKey.normRow) = GraphAcceptance.normalizeRows rs := by
  have hk : (rs.map TerminalFixedWeightedKey.normRow).map GraphAcceptance.rowKey = rs.map GraphAcceptance.rowKey := by
    rw [List.map_map]
    apply List.map_congr_left
    intro r hr
    rw [rowKey_fields]
    change (min (min r.left r.right) (max r.left r.right),max (min r.left r.right) (max r.left r.right)) = _
    rw [min_eq_left min_le_max,max_eq_right min_le_max]
  have hw : ∀ p, GraphAcceptance.sumFor (rs.map TerminalFixedWeightedKey.normRow) p = GraphAcceptance.sumFor rs p := by
    intro p
    change (((rs.map TerminalFixedWeightedKey.normRow).map (fun r =>
      if GraphAcceptance.rowKey r = p then r.weight else 0)).sum) = _
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r hr
    have hk' : GraphAcceptance.rowKey (TerminalFixedWeightedKey.normRow r) = GraphAcceptance.rowKey r := by
      rw [rowKey_fields]
      change (min (min r.left r.right) (max r.left r.right),max (min r.left r.right) (max r.left r.right)) = _
      rw [min_eq_left min_le_max,max_eq_right min_le_max]
      rfl
    change (if GraphAcceptance.rowKey (TerminalFixedWeightedKey.normRow r)=p
      then (TerminalFixedWeightedKey.normRow r).weight else 0) = _
    rw [hk']
    rfl
  change (((rs.map TerminalFixedWeightedKey.normRow).map GraphAcceptance.rowKey).dedup.mergeSort
    GraphAcceptance.pairLe).filterMap _ = ((rs.map GraphAcceptance.rowKey).dedup.mergeSort GraphAcceptance.pairLe).filterMap _
  rw [hk]
  congr 1
  funext p
  rw [hw]

theorem Builds_payload (g h : Data) (suffix : String) (rs : List Row) (mapping : List (String × String))
    (hb : Builds g h suffix rs mapping) :
    rs.any (fun r => r.left == r.right) = false ∧ h.boundaries = g.boundaries ∧
    h.boundary_nodes.Perm (if mapping.isEmpty then g.boundaries.map (fun s => (s,s)) else mapping) ∧
    h.weighted_edges = GraphAcceptance.normalizeRows rs := by
  change (if rs.any (fun r => r.left == r.right) then none else some
    (⟨g.name ++ suffix,g.family,g.boundaries,
      (if mapping.isEmpty then g.boundaries.map (fun s => (s,s)) else mapping).mergeSort
        (fun p q => decide (p.1 ≤ q.1)),GraphAcceptance.normalizeRows rs⟩ : Data)) = some h at hb
  cases hl : rs.any (fun r => r.left == r.right) with
  | false =>
    simp only [hl,Bool.false_eq_true,if_false,Option.some.injEq] at hb
    subst h
    exact ⟨rfl,rfl,List.mergeSort_perm _ _,rfl⟩
  | true => simp only [hl,if_true,reduceCtorEq] at hb

theorem Builds_exists (g : Data) (suffix : String) (rs : List Row) (mapping : List (String × String))
    (hn : rs.any (fun r => r.left == r.right) = false) : ∃ h, Builds g h suffix rs mapping := by
  change ∃ h, (if rs.any (fun r => r.left == r.right) then none else some _) = some h
  rw [hn]
  exact ⟨_,rfl⟩

/-- Exact source constructor transport, including positive filtering and all
parallel sums. The empty-map fallback condition is explicit: in an actual
valid terminal map, empty mapping implies empty declared labels. -/
theorem Builds_covariant (g g' h : Data) (e : String ≃ String) (suffix suffix' : String)
    (rs : List Row) (mapping : List (String × String))
    (hb : Builds g h suffix rs mapping) (hlabels : g'.boundaries = g.boundaries)
    (hmap : mapping ≠ [] ∨ g.boundaries = []) :
    ∃ h', Builds g' h' suffix' (rs.map (TerminalFixedWeightedKey.mapRow e))
        (mapping.map (fun p => (p.1,e p.2))) ∧
      Nonempty (TerminalFixedWeightedKey.WeightedIso h h') := by
  obtain ⟨hn,hbnd,ht,hr⟩ := Builds_payload g h suffix rs mapping hb
  have hn' : (rs.map (TerminalFixedWeightedKey.mapRow e)).any (fun r => r.left == r.right) = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨r,hm,he⟩ := List.any_eq_true.mp he
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hm
    have hne : s.left ≠ s.right := by
      intro hs'
      have hyes : rs.any (fun r => r.left == r.right)=true := List.any_eq_true.mpr ⟨s,hs,by simpa [hs']⟩
      rw [hn] at hyes
      cases hyes
    have himg : e s.left ≠ e s.right := fun h => hne (e.injective h)
    have hlt := min_lt_max.mpr himg
    have he' : min (e s.left) (e s.right) = max (e s.left) (e s.right) := by
      simpa only [mapRow_fields,beq_iff_eq] using he
    exact hlt.ne he'
  obtain ⟨h',hb'⟩ := Builds_exists g' suffix' _ _ hn'
  obtain ⟨_,hbnd',ht',hr'⟩ := Builds_payload g' h' suffix' _ _ hb'
  refine ⟨h',hb',⟨isoOfRowPerm h h' e (hbnd.trans (hlabels.symm.trans hbnd'.symm)) ?_ ?_⟩⟩
  · have hp := ht.map (fun p : String × String => (p.1,e p.2))
    have heff : (if mapping.isEmpty then g.boundaries.map (fun s => (s,s)) else mapping).map
        (fun p => (p.1,e p.2)) =
        (if (mapping.map (fun p => (p.1,e p.2))).isEmpty then
          g'.boundaries.map (fun s => (s,s)) else mapping.map (fun p => (p.1,e p.2))) := by
      rcases hmap with hmap | hnil
      · simp only [List.isEmpty_eq_false_iff.mpr hmap,List.isEmpty_map,Bool.false_eq_true,if_false]
      · have hnil' : g'.boundaries=[] := hlabels.trans hnil
        simp only [hnil,hnil',List.map_nil,List.isEmpty_map]
        split <;> rfl
    rw [heff] at hp
    exact hp.trans ht'.symm
  · change (h.weighted_edges.map (TerminalFixedWeightedKey.mapRow e)).Perm
      (h'.weighted_edges.map TerminalFixedWeightedKey.normRow)
    rw [hr,hr']
    have hcan : (GraphAcceptance.normalizeRows (rs.map (TerminalFixedWeightedKey.mapRow e))).map
        TerminalFixedWeightedKey.normRow = GraphAcceptance.normalizeRows (rs.map (TerminalFixedWeightedKey.mapRow e)) := by
      conv_rhs => rw [← List.map_id (GraphAcceptance.normalizeRows (rs.map (TerminalFixedWeightedKey.mapRow e)))]
      apply List.map_congr_left
      intro r hr
      have hc := normalized_row_canonical _ r hr
      change (⟨min r.left r.right,max r.left r.right,r.weight⟩ : Row) = r
      rw [min_eq_left hc,max_eq_right hc] <;> cases r <;> rfl
    rw [hcan]
    exact normalizeRows_covariant e rs

/-! Actual two-terminal module extraction for applicability transport. The
module carrier retains every original M vertex and precisely its two ports;
there is no omitted isolated-bit assignment or bounded module enumeration. -/
structure ModuleDomain (g : Data) (M : List String) (u v : String) : Prop where
  sublist : M <+ GraphAcceptance.freeNodes g
  nonempty : M ≠ []
  internal : GraphAcceptance.internalEdgeB g M = true
  gateways : (GraphAcceptance.moduleGateways g M).Perm [u,v]

def moduleGraph (g : Data) (M : List String) (u v : String) : Data :=
  ⟨g.name ++ "_module_patch",g.family,["left","right"],[("left",u),("right",v)],
    GraphAcceptance.moduleRows g M⟩

theorem moduleRows_mem (g : Data) (M : List String) (r : Row) :
    r ∈ GraphAcceptance.moduleRows g M ↔ r ∈ g.weighted_edges ∧ (r.left ∈ M ∨ r.right ∈ M) := by
  change r ∈ g.weighted_edges.filter (fun r => M.contains r.left || M.contains r.right) ↔ _
  simp only [List.mem_filter,Bool.or_eq_true,List.contains_iff_mem]

theorem moduleGateways_mem (g : Data) (M : List String) (x : String) :
    x ∈ GraphAcceptance.moduleGateways g M ↔ x ∉ M ∧ ∃ r ∈ g.weighted_edges,
      (r.left ∈ M ∨ r.right ∈ M) ∧ (r.left = x ∨ r.right = x) := by
  change x ∈ (g.weighted_edges.flatMap (fun r =>
    if M.contains r.left && !M.contains r.right then [r.right]
    else if M.contains r.right && !M.contains r.left then [r.left] else [])).dedup.mergeSort (· ≤ ·) ↔ _
  simp only [List.mem_mergeSort,List.mem_dedup,List.mem_flatMap]
  constructor
  · rintro ⟨r,hr,hx⟩
    by_cases hl : r.left ∈ M <;> by_cases ht : r.right ∈ M <;> simp [hl,ht] at hx
    · subst x; exact ⟨ht,r,hr,Or.inl hl,Or.inr rfl⟩
    · subst x; exact ⟨hl,r,hr,Or.inr ht,Or.inl rfl⟩
  · rintro ⟨hx,r,hr,hi,he⟩
    refine ⟨r,hr,?_⟩
    by_cases hl : r.left ∈ M <;> by_cases ht : r.right ∈ M <;> simp [hl,ht] <;> aesop

theorem moduleGateways_nodup (g : Data) (M : List String) : (GraphAcceptance.moduleGateways g M).Nodup := by
  change ((g.weighted_edges.flatMap _).dedup.mergeSort (fun a b : String => decide (a ≤ b))).Nodup
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _)

theorem nodes_sorted (g : Data) : (GraphAcceptance.nodes g).Pairwise (· ≤ ·) := by
  change ((GraphAcceptance.terminalNodes g ++ g.weighted_edges.flatMap (fun r => [r.left,r.right])).dedup.mergeSort
    (· ≤ ·)).Pairwise (· ≤ ·)
  exact List.pairwise_mergeSort' (· ≤ ·) _

theorem freeNodes_sorted (g : Data) : (GraphAcceptance.freeNodes g).Pairwise (· ≤ ·) :=
  (nodes_sorted g).filter _

theorem module_ports (g : Data) (M : List String) (u v : String) (hd : ModuleDomain g M u v) :
    u ∉ M ∧ v ∉ M ∧ u ≠ v := by
  have hu : u ∈ GraphAcceptance.moduleGateways g M := hd.gateways.symm.subset (by simp)
  have hv : v ∈ GraphAcceptance.moduleGateways g M := hd.gateways.symm.subset (by simp)
  have hn := hd.gateways.nodup_iff.mp (moduleGateways_nodup g M)
  exact ⟨((moduleGateways_mem g M u).mp hu).1,((moduleGateways_mem g M v).mp hv).1,
    by simpa using hn⟩

/-- Complete local assignment carrier: equality of whole ordered node lists,
not merely an assumed assignment-count equality. -/
theorem moduleGraph_freeNodes (g : Data) (M : List String) (u v : String) (hd : ModuleDomain g M u v) :
    GraphAcceptance.freeNodes (moduleGraph g M u v) = M := by
  obtain ⟨hu,hv,hne⟩ := module_ports g M u v hd
  have hm : ∀ x, x ∈ GraphAcceptance.freeNodes (moduleGraph g M u v) ↔ x ∈ M := by
    intro x
    rw [GraphAcceptance.free_mem]
    have ht : x ∈ GraphAcceptance.terminalNodes (moduleGraph g M u v) ↔ x = u ∨ x = v := by
      change x ∈ [u,v] ↔ _
      simp
    rw [ht]
    constructor
    · rintro ⟨hx,hnt⟩
      rcases (SourceGraphDecoding.mem_support (moduleGraph g M u v) x).mp hx with hp | hr
      · obtain ⟨p,hp,hpx⟩ := hp
        have ht' : x = u ∨ x = v := by
          change p ∈ [("left",u),("right",v)] at hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl | rfl <;> simp_all
        exact (hnt ht').elim
      · obtain ⟨r,hr,he⟩ := hr
        change r ∈ GraphAcceptance.moduleRows g M at hr
        obtain ⟨hr,hi⟩ := (moduleRows_mem g M r).mp hr
        by_contra hxM
        have hgx := (moduleGateways_mem g M x).mpr ⟨hxM,r,hr,hi,he⟩
        exact hnt (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hd.gateways.subset hgx)
    · intro hx
      have hxg := (GraphAcceptance.free_mem g x).mp (hd.sublist.subset hx)
      have hs : x ∈ support (moduleGraph g M u v) := by
        rcases SourceGraphDecoding.source_node_coverage g ⟨x,hxg.1⟩ with hb | ⟨j,hj⟩
        · exact (hxg.2 ((GraphAcceptance.boundary_mem g _).mp hb)).elim
        · let r := g.weighted_edges.get j
          have hr : r ∈ g.weighted_edges := List.get_mem _ _
          have he : r.left = x ∨ r.right = x := by
            change (graph g).source j = _ ∨ (graph g).target j = _ at hj
            rcases hj with he | he
            · exact Or.inl (congrArg Subtype.val he)
            · exact Or.inr (congrArg Subtype.val he)
          have hi : r.left ∈ M ∨ r.right ∈ M := by rcases he with he | he <;> simp [he,hx]
          exact (SourceGraphDecoding.mem_support _ _).mpr (Or.inr
            ⟨r,(moduleRows_mem g M r).mpr ⟨hr,hi⟩,he⟩)
      exact ⟨hs,by rintro (rfl | rfl); exact hu hx; exact hv hx⟩
  have hp : (GraphAcceptance.freeNodes (moduleGraph g M u v)).Perm M :=
    (List.perm_ext_iff_of_nodup (GraphAcceptance.free_nodup _) (hd.sublist.nodup (GraphAcceptance.free_nodup g))).mpr hm
  exact hp.eq_of_pairwise' (freeNodes_sorted _) ((freeNodes_sorted g).sublist hd.sublist)

theorem moduleGraph_costs (g : Data) (M : List String) (u v : String) (hd : ModuleDomain g M u v) :
    GraphAcceptance.costs (moduleGraph g M u v) ["right"] = GraphAcceptance.moduleCosts g M u v := by
  change (GraphAcceptance.subsets (GraphAcceptance.freeNodes (moduleGraph g M u v))).map
    (fun U => GraphAcceptance.qrowCost (GraphAcceptance.moduleRows g M)
      (fun x => (GraphAcceptance.fixedNodes (moduleGraph g M u v) ["right"]).contains x || U.contains x)) =
    (GraphAcceptance.subsets M).map (GraphAcceptance.moduleCost g M u v)
  rw [moduleGraph_freeNodes g M u v hd]
  have hf : GraphAcceptance.fixedNodes (moduleGraph g M u v) ["right"] = [v] := rfl
  rw [hf]
  apply List.map_congr_left
  intro U hU
  apply congrArg (GraphAcceptance.qrowCost (GraphAcceptance.moduleRows g M))
  funext x
  change ([v].contains x || U.contains x) = (x == v || U.contains x)
  simp only [List.contains_cons,List.contains_nil,Bool.or_false,BEq.comm]

theorem moduleMinimum_analyzer (g : Data) (M : List String) (u v : String) (hd : ModuleDomain g M u v) :
    GraphAcceptance.moduleMinimum g M u v = GraphAcceptance.qminimum (moduleGraph g M u v) ["right"] := by
  change ((GraphAcceptance.moduleCosts g M u v).mergeSort (· ≤ ·)).headD 0 = _
  rw [← moduleGraph_costs g M u v hd]
  exact GraphAcceptance.source_sorted_value _ _

/-- The source's strict first/second sorted-cost test earns the COMPLETE
native unique minimizing-cut predicate. Duplicate equal minimum costs count
as different assignments and are rejected. No assignment-count premise. -/
theorem sorted_cost_unique_iff (g : Data) (R : List String) :
    (match (GraphAcceptance.costs g R).mergeSort (· ≤ ·) with
      | [] => false | [_] => true | a :: b :: _ => decide (a < b)) = true ↔
      ∃! s : Cut (boundary g) (GraphAcceptance.region g R), DeltaStar.IsMinimum (graph g) (capacity g) s := by
  rw [← GraphAcceptance.singleton_active_iff]
  have hc : ((GraphAcceptance.costs g R).filter (fun q => q == GraphAcceptance.qminimum g R)).length =
      (GraphAcceptance.active g R).length := by
    change (((GraphAcceptance.freeSubsets g).map (GraphAcceptance.qcost g R)).filter
      (fun q => q == GraphAcceptance.qminimum g R)).length =
      ((GraphAcceptance.freeSubsets g).filter (fun U =>
        GraphAcceptance.qcost g R U == GraphAcceptance.qminimum g R)).length
    rw [List.filter_map,List.length_map]
    rfl
  have hp := List.mergeSort_perm (GraphAcceptance.costs g R) (· ≤ ·)
  have hl := ((hp.filter (fun q => q == GraphAcceptance.qminimum g R)).length_eq).trans hc
  have hs := List.pairwise_mergeSort' (fun a b : ℚ => a ≤ b) (GraphAcceptance.costs g R)
  have hv := GraphAcceptance.source_sorted_value g R
  cases he : (GraphAcceptance.costs g R).mergeSort (· ≤ ·) with
  | nil =>
    rw [he] at hp
    exact (GraphAcceptance.costs_ne_nil g R (List.Perm.eq_nil hp.symm)).elim
  | cons a as =>
    rw [he] at hl hs hv
    simp only [List.headD_cons] at hv
    cases as with
    | nil =>
      have hn : (GraphAcceptance.active g R).length = 1 := by simpa [← hv] using hl.symm
      simp only [hn]
    | cons b bs =>
      have hab : a ≤ b := (List.pairwise_cons.mp hs).1 b (by simp)
      have hbc : ∀ c ∈ bs, b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1
      change decide (a < b) = true ↔ _
      rw [decide_eq_true_eq]
      constructor
      · intro hab'
        have hf : bs.filter (fun q => q == a) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro c hc hca
          have hca' : c = a := by simpa only [beq_iff_eq] using hca
          exact (lt_of_lt_of_le hab' (hbc c hc)).ne hca'.symm
        have hba : b ≠ a := hab'.ne.symm
        simpa [← hv,hf,hba] using hl.symm
      · intro hlen
        have hba : b ≠ a := by
          intro heq
          subst b
          have hx := hl.trans hlen
          simp only [← hv,List.filter_cons,beq_self_eq_true,if_true,List.length_cons] at hx
          omega
        exact lt_of_le_of_ne hab hba.symm

theorem moduleUnique_analyzer (g : Data) (M : List String) (u v : String) (hd : ModuleDomain g M u v) :
    GraphAcceptance.moduleUniqueB g M u v = true ↔
      ∃! s : Cut (boundary (moduleGraph g M u v)) (GraphAcceptance.region (moduleGraph g M u v) ["right"]),
        DeltaStar.IsMinimum (graph (moduleGraph g M u v)) (capacity (moduleGraph g M u v)) s := by
  have he := sorted_cost_unique_iff (moduleGraph g M u v) ["right"]
  rw [moduleGraph_costs g M u v hd] at he
  exact he

theorem valid_rows_norm (g : Data) (vg : GraphAcceptance.Valid g) :
    TerminalFixedWeightedKey.rows g = g.weighted_edges := by
  change g.weighted_edges.map TerminalFixedWeightedKey.normRow = g.weighted_edges
  conv_rhs => rw [← List.map_id g.weighted_edges]
  apply List.map_congr_left
  intro r hr
  have hc := (vg.2.2.1 r hr).le
  change (⟨min r.left r.right,max r.left r.right,r.weight⟩ : Row) = r
  rw [min_eq_left hc,max_eq_right hc] <;> cases r <;> rfl

/-- Filtering incident rows is covariant before any module minimization.
The entire original weighted occurrence list is retained and permuted. -/
theorem module_filter_map (rs : List Row) (e : String ≃ String) (M N : List String)
    (hN : ∀ x, x ∈ N ↔ ∃ y ∈ M, e y = x) :
    ((rs.map (TerminalFixedWeightedKey.mapRow e)).filter (fun r => N.contains r.left || N.contains r.right)) =
      (rs.filter (fun r => M.contains r.left || M.contains r.right)).map (TerminalFixedWeightedKey.mapRow e) := by
  have hm : ∀ x, e x ∈ N ↔ x ∈ M := by
    intro x
    rw [hN]
    exact ⟨by rintro ⟨y,hy,he⟩; simpa [e.injective he] using hy,fun hx => ⟨x,hx,rfl⟩⟩
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro r hr
  change (N.contains (TerminalFixedWeightedKey.mapRow e r).left ||
    N.contains (TerminalFixedWeightedKey.mapRow e r).right) =
    (M.contains r.left || M.contains r.right)
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,List.contains_iff_mem,mapRow_fields]
  rcases le_total (e r.left) (e r.right) with hl | hl
  · simp only [min_eq_left hl,max_eq_right hl,hm]
  · simp only [min_eq_right hl,max_eq_left hl,hm,or_comm]

/-- Restrict the full original support isomorphism to the ACTUAL two-port
module subgraphs. N is specified by memberwise image, not by a presumed
assignment-count equality. Port labels left/right stay fixed pointwise. -/
def moduleGraphIso {g h : Data} (i : TerminalFixedWeightedKey.WeightedIso g h)
    (vg : GraphAcceptance.Valid g) (vh : GraphAcceptance.Valid h)
    (M N : List String) (u v : String) (hu : u ∈ support g) (hv : v ∈ support g)
    (hM : ∀ x ∈ M, x ∈ support g)
    (hN : ∀ x, x ∈ N ↔ ∃ y ∈ M, i.map y = x) :
    TerminalFixedWeightedKey.WeightedIso (moduleGraph g M u v) (moduleGraph h N (i.map u) (i.map v)) := by
  let e := globalExtension i
  have hN' : ∀ x, x ∈ N ↔ ∃ y ∈ M, e y = x := by
    intro x
    rw [hN]
    apply exists_congr
    intro y
    constructor <;> rintro ⟨hy,he⟩
    · exact ⟨hy,by simpa only [e,globalExtension_apply i y (hM y hy)] using he⟩
    · exact ⟨hy,by simpa only [e,globalExtension_apply i y (hM y hy)] using he⟩
  have hp : (g.weighted_edges.map (TerminalFixedWeightedKey.mapRow e)).Perm h.weighted_edges := by
    rw [← valid_rows_norm h vh]
    convert i.edge_rows using 1
    change g.weighted_edges.map (TerminalFixedWeightedKey.mapRow (globalExtension i)) =
      g.weighted_edges.map (TerminalFixedWeightedKey.mapRow i.map)
    apply List.map_congr_left
    intro r hr
    obtain ⟨hl,ht⟩ := TerminalFixedWeightedKey.row_endpoint_mem g r hr
    rw [mapRow_fields,mapRow_fields,globalExtension_apply i r.left hl,globalExtension_apply i r.right ht]
  have hp' := hp.filter (fun r => N.contains r.left || N.contains r.right)
  rw [module_filter_map g.weighted_edges e M N hN'] at hp'
  refine isoOfRowPerm (moduleGraph g M u v) (moduleGraph h N (i.map u) (i.map v)) e rfl ?_ ?_
  · change [("left",e u),("right",e v)].Perm [("left",i.map u),("right",i.map v)]
    rw [globalExtension_apply i u hu,globalExtension_apply i v hv]
  · have hn : (GraphAcceptance.moduleRows h N).map TerminalFixedWeightedKey.normRow = GraphAcceptance.moduleRows h N := by
      conv_rhs => rw [← List.map_id (GraphAcceptance.moduleRows h N)]
      apply List.map_congr_left
      intro r hr
      have hc := (vh.2.2.1 r ((moduleRows_mem h N r).mp hr).1).le
      change (⟨min r.left r.right,max r.left r.right,r.weight⟩ : Row) = r
      rw [min_eq_left hc,max_eq_right hc] <;> cases r <;> rfl
    change ((GraphAcceptance.moduleRows g M).map (TerminalFixedWeightedKey.mapRow e)).Perm
      ((GraphAcceptance.moduleRows h N).map TerminalFixedWeightedKey.normRow)
    rw [hn]
    exact hp'

theorem module_applicability_native {g h : Data} (i : TerminalFixedWeightedKey.WeightedIso g h)
    (vg : GraphAcceptance.Valid g) (vh : GraphAcceptance.Valid h)
    (M N : List String) (u v : String) (dg : ModuleDomain g M u v)
    (dh : ModuleDomain h N (i.map u) (i.map v))
    (hN : ∀ x, x ∈ N ↔ ∃ y ∈ M, i.map y = x) :
    GraphAcceptance.moduleMinimum g M u v = GraphAcceptance.moduleMinimum h N (i.map u) (i.map v) ∧
      (GraphAcceptance.moduleUniqueB g M u v = true ↔
        GraphAcceptance.moduleUniqueB h N (i.map u) (i.map v) = true) := by
  have huG : u ∈ GraphAcceptance.moduleGateways g M := dg.gateways.symm.subset (by simp)
  have hvG : v ∈ GraphAcceptance.moduleGateways g M := dg.gateways.symm.subset (by simp)
  obtain ⟨_,r,hr,_,her⟩ := (moduleGateways_mem g M u).mp huG
  obtain ⟨_,s,hs,_,hes⟩ := (moduleGateways_mem g M v).mp hvG
  have hu : u ∈ support g := (SourceGraphDecoding.mem_support g u).mpr (Or.inr ⟨r,hr,her⟩)
  have hv : v ∈ support g := (SourceGraphDecoding.mem_support g v).mpr (Or.inr ⟨s,hs,hes⟩)
  have hM : ∀ x ∈ M, x ∈ support g := fun x hx =>
    ((GraphAcceptance.free_mem g x).mp (dg.sublist.subset hx)).1
  let j := moduleGraphIso i vg vh M N u v hu hv hM hN
  constructor
  · rw [moduleMinimum_analyzer g M u v dg,moduleMinimum_analyzer h N (i.map u) (i.map v) dh]
    exact j.qminimum ["right"]
  · rw [moduleUnique_analyzer g M u v dg,moduleUnique_analyzer h N (i.map u) (i.map v) dh]
    have he := (j.unique (boundary (moduleGraph g M u v))
      (GraphAcceptance.region (moduleGraph g M u v) ["right"])).symm
    rw [j.boundary_image,j.region_image] at he
    exact he

theorem extended_rows_perm {g h : Data} (i : TerminalFixedWeightedKey.WeightedIso g h)
    (vh : GraphAcceptance.Valid h) :
    (g.weighted_edges.map (TerminalFixedWeightedKey.mapRow (globalExtension i))).Perm h.weighted_edges := by
  rw [← valid_rows_norm h vh]
  convert i.edge_rows using 1
  change g.weighted_edges.map (TerminalFixedWeightedKey.mapRow (globalExtension i)) =
    g.weighted_edges.map (TerminalFixedWeightedKey.mapRow i.map)
  apply List.map_congr_left
  intro r hr
  obtain ⟨hl,ht⟩ := TerminalFixedWeightedKey.row_endpoint_mem g r hr
  rw [mapRow_fields,mapRow_fields,globalExtension_apply i r.left hl,globalExtension_apply i r.right ht]

def imageModule {g h : Data} (i : TerminalFixedWeightedKey.WeightedIso g h) (M : List String) : List String :=
  (GraphAcceptance.freeNodes h).filter (fun x => (M.map i.map).contains x)

theorem imageModule_mem {g h : Data} (i : TerminalFixedWeightedKey.WeightedIso g h)
    (M : List String) (hM : M <+ GraphAcceptance.freeNodes g) (x : String) :
    x ∈ imageModule i M ↔ ∃ y ∈ M, i.map y = x := by
  have him : ∀ y ∈ M, i.map y ∈ GraphAcceptance.freeNodes h := fun y hy =>
    i.free_perm.subset (List.mem_map.mpr ⟨y,hM.subset hy,rfl⟩)
  change x ∈ (GraphAcceptance.freeNodes h).filter (fun x => (M.map i.map).contains x) ↔ _
  simp only [List.mem_filter,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨_,y,hy,he⟩; exact ⟨y,hy,he⟩
  · rintro ⟨y,hy,rfl⟩; exact ⟨him y hy,y,hy,rfl⟩

theorem imageModule_perm {g h : Data} (i : TerminalFixedWeightedKey.WeightedIso g h)
    (M : List String) (hM : M <+ GraphAcceptance.freeNodes g) :
    (imageModule i M).Perm (M.map i.map) := by
  apply (List.perm_ext_iff_of_nodup ((GraphAcceptance.free_nodup h).filter _)
    (List.Nodup.map_on (fun x hx y hy he => i.map_inj
      ((GraphAcceptance.free_mem g x).mp (hM.subset hx)).1
      ((GraphAcceptance.free_mem g y).mp (hM.subset hy)).1 he)
      (hM.nodup (GraphAcceptance.free_nodup g)))).mpr
  intro x
  simpa only [List.mem_map] using imageModule_mem i M hM x

theorem internalEdgeB_iff (g : Data) (M : List String) : GraphAcceptance.internalEdgeB g M = true ↔
    ∃ r ∈ g.weighted_edges, r.left ∈ M ∧ r.right ∈ M := by
  change (g.weighted_edges.any (fun r => M.contains r.left && M.contains r.right)) = true ↔ _
  simp only [List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem]

theorem mapped_row_incident (e : String ≃ String) (M N : List String)
    (hN : ∀ x, x ∈ N ↔ ∃ y ∈ M, e y = x) (r : Row) :
    ((TerminalFixedWeightedKey.mapRow e r).left ∈ N ∨ (TerminalFixedWeightedKey.mapRow e r).right ∈ N) ↔
      r.left ∈ M ∨ r.right ∈ M := by
  have hm : ∀ x, e x ∈ N ↔ x ∈ M := by
    intro x; rw [hN]
    exact ⟨by rintro ⟨y,hy,he⟩; simpa [e.injective he] using hy,fun hx => ⟨x,hx,rfl⟩⟩
  rw [mapRow_fields]
  rcases le_total (e r.left) (e r.right) with hl | hl
  · simp only [min_eq_left hl,max_eq_right hl,hm]
  · simp only [min_eq_right hl,max_eq_left hl,hm,or_comm]

theorem mapped_row_endpoint (e : String ≃ String) (r : Row) (x : String) :
    (TerminalFixedWeightedKey.mapRow e r).left = x ∨ (TerminalFixedWeightedKey.mapRow e r).right = x ↔
      e r.left = x ∨ e r.right = x := by
  rw [mapRow_fields]
  exact TerminalFixedWeightedKey.minmax_endpoint _ _ _

theorem moduleGateways_covariant (g h : Data) (e : String ≃ String) (M N : List String)
    (hr : (g.weighted_edges.map (TerminalFixedWeightedKey.mapRow e)).Perm h.weighted_edges)
    (hN : ∀ x, x ∈ N ↔ ∃ y ∈ M, e y = x) :
    (GraphAcceptance.moduleGateways h N).Perm ((GraphAcceptance.moduleGateways g M).map e) := by
  have hm : ∀ x, e x ∈ N ↔ x ∈ M := by
    intro x; rw [hN]
    exact ⟨by rintro ⟨y,hy,he⟩; simpa [e.injective he] using hy,fun hx => ⟨x,hx,rfl⟩⟩
  apply (List.perm_ext_iff_of_nodup (moduleGateways_nodup h N)
    ((moduleGateways_nodup g M).map e.injective)).mpr
  intro x
  rw [moduleGateways_mem]
  simp only [List.mem_map]
  constructor
  · rintro ⟨hx,r,hrh,hi,he⟩
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (hr.symm.subset hrh)
    have hinc := (mapped_row_incident e M N hN s).mp hi
    have hend := (mapped_row_endpoint e s x).mp he
    refine ⟨e.symm x,(moduleGateways_mem g M _).mpr ⟨?_,s,hs,hinc,?_⟩,e.apply_symm_apply x⟩
    · intro hmem
      exact hx ((hN x).mpr ⟨e.symm x,hmem,e.apply_symm_apply x⟩)
    · rcases hend with he | he
      · exact Or.inl (by rw [← he,e.symm_apply_apply])
      · exact Or.inr (by rw [← he,e.symm_apply_apply])
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨hyM,r,hrr,hi,he⟩ := (moduleGateways_mem g M y).mp hy
    refine ⟨fun h => hyM ((hm y).mp h),TerminalFixedWeightedKey.mapRow e r,
      hr.subset (List.mem_map.mpr ⟨r,hrr,rfl⟩),(mapped_row_incident e M N hN r).mpr hi,?_⟩
    exact (mapped_row_endpoint e r (e y)).mpr (he.imp (congrArg e) (congrArg e))

/-- Every module source applicability premise is earned on the canonical
target member list. There is no target local-minimum or assignment-count field. -/
def imageModule_domain {g h : Data} (i : TerminalFixedWeightedKey.WeightedIso g h)
    (vg : GraphAcceptance.Valid g) (vh : GraphAcceptance.Valid h)
    (M : List String) (u v : String) (dg : ModuleDomain g M u v) :
    ModuleDomain h (imageModule i M) (i.map u) (i.map v) := by
  let e := globalExtension i
  have hM : ∀ x ∈ M, x ∈ support g := fun x hx =>
    ((GraphAcceptance.free_mem g x).mp (dg.sublist.subset hx)).1
  have hN : ∀ x, x ∈ imageModule i M ↔ ∃ y ∈ M, e y = x := by
    intro x
    rw [imageModule_mem i M dg.sublist x]
    apply exists_congr
    intro y
    constructor <;> rintro ⟨hy,he⟩ <;>
      exact ⟨hy,by simpa only [e,globalExtension_apply i y (hM y hy)] using he⟩
  have hp := extended_rows_perm i vh
  have hports : u ∈ support g ∧ v ∈ support g := by
    constructor
    · obtain ⟨_,r,hr,_,he⟩ := (moduleGateways_mem g M u).mp (dg.gateways.symm.subset (by simp))
      exact (SourceGraphDecoding.mem_support g u).mpr (Or.inr ⟨r,hr,he⟩)
    · obtain ⟨_,r,hr,_,he⟩ := (moduleGateways_mem g M v).mp (dg.gateways.symm.subset (by simp))
      exact (SourceGraphDecoding.mem_support g v).mpr (Or.inr ⟨r,hr,he⟩)
  refine ⟨List.filter_sublist,?_,?_,?_⟩
  · intro he
    have hl := (imageModule_perm i M dg.sublist).length_eq
    rw [he,List.length_nil,List.length_map] at hl
    exact dg.nonempty (List.length_eq_zero_iff.mp hl.symm)
  · obtain ⟨r,hr,hl,ht⟩ := (internalEdgeB_iff g M).mp dg.internal
    apply (internalEdgeB_iff h _).mpr
    refine ⟨TerminalFixedWeightedKey.mapRow e r,hp.subset (List.mem_map.mpr ⟨r,hr,rfl⟩),?_⟩
    have hEl := (hN (e r.left)).mpr ⟨r.left,hl,rfl⟩
    have hEt := (hN (e r.right)).mpr ⟨r.right,ht,rfl⟩
    rw [mapRow_fields]
    rcases le_total (e r.left) (e r.right) with he | he <;>
      simp [min_eq_left he,max_eq_right he,min_eq_right he,max_eq_left he,hEl,hEt]
  · have hgate := (moduleGateways_covariant g h e M (imageModule i M) hp hN).trans (dg.gateways.map e)
    simpa only [List.map_cons,List.map_nil,e,globalExtension_apply i u hports.1,
      globalExtension_apply i v hports.2] using hgate

theorem module_guard_transport {g h : Data} (i : TerminalFixedWeightedKey.WeightedIso g h)
    (vg : GraphAcceptance.Valid g) (vh : GraphAcceptance.Valid h)
    (M : List String) (u v : String) (dg : ModuleDomain g M u v) :
    GraphAcceptance.moduleMinimum g M u v =
      GraphAcceptance.moduleMinimum h (imageModule i M) (i.map u) (i.map v) ∧
    (GraphAcceptance.moduleUniqueB g M u v = true ↔
      GraphAcceptance.moduleUniqueB h (imageModule i M) (i.map u) (i.map v) = true) :=
  module_applicability_native i vg vh M (imageModule i M) u v dg (imageModule_domain i vg vh M u v dg)
    (imageModule_mem i M dg.sublist)

theorem iso_edge_count {g h : Data} (i : TerminalFixedWeightedKey.WeightedIso g h) :
    g.weighted_edges.length = h.weighted_edges.length := by
  simpa only [TerminalFixedWeightedKey.mapRows,TerminalFixedWeightedKey.rows,List.length_map] using i.edge_rows.length_eq

theorem strict_edge_decrease_transport {g h g' h' : Data}
    (i : TerminalFixedWeightedKey.WeightedIso g g') (j : TerminalFixedWeightedKey.WeightedIso h h')
    (hd : h.weighted_edges.length < g.weighted_edges.length) : h'.weighted_edges.length < g'.weighted_edges.length := by
  simpa only [← iso_edge_count i,← iso_edge_count j] using hd

def complementCuts {V : Type*} [Fintype V] [DecidableEq V] (T A : Finset V) : Cut T A ≃ Cut T (T \ A) where
  toFun s := ⟨fun x => !s.val x,by
    intro x hx
    change (!s.val x) = decide (x ∈ T \ A)
    rw [s.property x hx]
    by_cases ha : x ∈ A <;> simp [Finset.mem_sdiff,hx,ha]⟩
  invFun t := ⟨fun x => !t.val x,by
    intro x hx
    change (!t.val x) = decide (x ∈ A)
    rw [t.property x hx]
    by_cases ha : x ∈ A <;> simp [Finset.mem_sdiff,hx,ha]⟩
  left_inv s := by apply Subtype.ext; funext x; exact Bool.not_not _
  right_inv t := by apply Subtype.ext; funext x; exact Bool.not_not _

/-- One generic undirected-row complement identity, for arbitrary signed
real capacities and full assignments. No positivity/strictness is weakened. -/
theorem complement_cost {V E : Type*} [Fintype E] (G : CutGraph.Graph V E) (c : E → ℝ) (s : V → Bool) :
    DeltaStar.cost G c (fun x => !s x) = DeltaStar.cost G c s := by
  change (∑ e, if (!s (G.source e)) ≠ (!s (G.target e)) then c e else 0) =
    ∑ e, if s (G.source e) ≠ s (G.target e) then c e else 0
  apply Finset.sum_congr rfl
  intro e he
  cases hs : s (G.source e) <;> cases ht : s (G.target e) <;> rfl

theorem complement_minimum {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : CutGraph.Graph V E) (c : E → ℝ) (T A : Finset V) (s : Cut T A) :
    DeltaStar.IsMinimum G c (complementCuts T A s) ↔ DeltaStar.IsMinimum G c s := by
  constructor
  · intro hs t
    have he := hs (complementCuts T A t)
    change DeltaStar.cost G c (fun x => !s.val x) ≤ DeltaStar.cost G c (fun x => !t.val x) at he
    simpa only [complement_cost] using he
  · intro hs t
    obtain ⟨u,rfl⟩ := (complementCuts T A).surjective t
    change DeltaStar.cost G c (fun x => !s.val x) ≤ DeltaStar.cost G c (fun x => !u.val x)
    simpa only [complement_cost] using hs u

theorem complement_minCut {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : CutGraph.Graph V E) (c : E → ℝ) (T A : Finset V) :
    CutGraph.minCut G T (T \ A) c = CutGraph.minCut G T A c := by
  obtain ⟨s,hs⟩ := FreshContractionEncoding.exists_minimum G c T A
  have hs' : DeltaStar.IsMinimum G c s := hs
  have ht := (complement_minimum G c T A s).mpr hs'
  exact (DeltaStar.minimum_cost_eq_minCut G c (complementCuts T A s) ht).symm.trans
    ((complement_cost G c s.val).trans (DeltaStar.minimum_cost_eq_minCut G c s hs'))

theorem complement_unique {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : CutGraph.Graph V E) (c : E → ℝ) (T A : Finset V) :
    (∃! t : Cut T (T \ A), DeltaStar.IsMinimum G c t) ↔
      ∃! s : Cut T A, DeltaStar.IsMinimum G c s := by
  constructor
  · rintro ⟨t,ht,hu⟩
    refine ⟨(complementCuts T A).symm t,?_,?_⟩
    · exact (complement_minimum G c T A _).mp (by simpa using ht)
    · intro s hs
      apply (complementCuts T A).injective
      simpa using hu _ ((complement_minimum G c T A s).mpr hs)
  · rintro ⟨s,hs,hu⟩
    refine ⟨complementCuts T A s,(complement_minimum G c T A s).mpr hs,?_⟩
    intro t ht
    obtain ⟨u,rfl⟩ := (complementCuts T A).surjective t
    exact congrArg (complementCuts T A) (hu u ((complement_minimum G c T A u).mp ht))

theorem moduleGraph_costs_left (g : Data) (M : List String) (u v : String) (hd : ModuleDomain g M u v) :
    GraphAcceptance.costs (moduleGraph g M u v) ["left"] = GraphAcceptance.moduleCosts g M v u := by
  change (GraphAcceptance.subsets (GraphAcceptance.freeNodes (moduleGraph g M u v))).map
    (fun U => GraphAcceptance.qrowCost (GraphAcceptance.moduleRows g M)
      (fun x => (GraphAcceptance.fixedNodes (moduleGraph g M u v) ["left"]).contains x || U.contains x)) =
    (GraphAcceptance.subsets M).map (GraphAcceptance.moduleCost g M v u)
  rw [moduleGraph_freeNodes g M u v hd]
  have hf : GraphAcceptance.fixedNodes (moduleGraph g M u v) ["left"] = [u] := rfl
  rw [hf]
  apply List.map_congr_left
  intro U hU
  apply congrArg (GraphAcceptance.qrowCost (GraphAcceptance.moduleRows g M))
  funext x
  change ([u].contains x || U.contains x) = (x == u || U.contains x)
  simp only [List.contains_cons,List.contains_nil,Bool.or_false,BEq.comm]

theorem module_region_complement (g : Data) (M : List String) (u v : String) (hd : ModuleDomain g M u v) :
    GraphAcceptance.region (moduleGraph g M u v) ["left"] =
      boundary (moduleGraph g M u v) \ GraphAcceptance.region (moduleGraph g M u v) ["right"] := by
  have huv := (module_ports g M u v hd).2.2
  ext x
  rw [Finset.mem_sdiff,GraphAcceptance.region_mem,GraphAcceptance.region_mem,
    GraphAcceptance.boundary_mem]
  have hl : x.val ∈ GraphAcceptance.fixedNodes (moduleGraph g M u v) ["left"] ↔ x.val = u := by
    change x.val ∈ [u] ↔ _; simp
  have hr : x.val ∈ GraphAcceptance.fixedNodes (moduleGraph g M u v) ["right"] ↔ x.val = v := by
    change x.val ∈ [v] ↔ _; simp
  have ht : x.val ∈ GraphAcceptance.terminalNodes (moduleGraph g M u v) ↔ x.val = u ∨ x.val = v := by
    change x.val ∈ [u,v] ↔ _; simp
  rw [hl,hr,ht]
  aesop

/-- Canonical target gateway sorting can exchange transported ports. Both
local min value and the actual complete unique-minimizer test survive that
exchange, by full native cut complementation. -/
theorem module_ports_swap (g : Data) (M : List String) (u v : String) (hd : ModuleDomain g M u v) :
    GraphAcceptance.moduleMinimum g M u v = GraphAcceptance.moduleMinimum g M v u ∧
      (GraphAcceptance.moduleUniqueB g M u v = true ↔ GraphAcceptance.moduleUniqueB g M v u = true) := by
  let L := moduleGraph g M u v
  have hc := module_region_complement g M u v hd
  constructor
  · have he := complement_minCut (graph L) (capacity L) (boundary L) (GraphAcceptance.region L ["right"])
    rw [← hc,GraphAcceptance.native_value,GraphAcceptance.native_value] at he
    have hmR := moduleMinimum_analyzer g M u v hd
    have hmL : GraphAcceptance.moduleMinimum g M v u = GraphAcceptance.qminimum L ["left"] := by
      change ((GraphAcceptance.moduleCosts g M v u).mergeSort (· ≤ ·)).headD 0 = _
      rw [← moduleGraph_costs_left g M u v hd]
      exact GraphAcceptance.source_sorted_value _ _
    rw [hmR,hmL]
    exact_mod_cast he.symm
  · have he := complement_unique (graph L) (capacity L) (boundary L) (GraphAcceptance.region L ["right"])
    rw [← hc] at he
    rw [moduleUnique_analyzer g M u v hd]
    have hleft := sorted_cost_unique_iff L ["left"]
    rw [moduleGraph_costs_left g M u v hd] at hleft
    exact he.symm.trans hleft.symm

theorem rows_norm_of_lt (g : Data) (hc : ∀ r ∈ g.weighted_edges, r.left < r.right) :
    TerminalFixedWeightedKey.rows g = g.weighted_edges := by
  change g.weighted_edges.map TerminalFixedWeightedKey.normRow = g.weighted_edges
  conv_rhs => rw [← List.map_id g.weighted_edges]
  apply List.map_congr_left
  intro r hr
  change (⟨min r.left r.right,max r.left r.right,r.weight⟩ : Row) = r
  rw [min_eq_left (hc r hr).le,max_eq_right (hc r hr).le] <;> cases r <;> rfl

theorem terminal_valid_transport {g h : Data} (i : TerminalFixedWeightedKey.WeightedIso g h)
    (hg : TerminalValid g) : TerminalValid h := by
  obtain ⟨hb,hk,hcover,hv⟩ := (terminal_valid_iff g).mp hg
  have hp : (g.boundary_nodes.map Prod.fst).Perm (h.boundary_nodes.map Prod.fst) := by
    simpa only [TerminalFixedWeightedKey.mapTerminals,List.map_map] using i.terminal_rows.map Prod.fst
  have hq : ((g.boundary_nodes.map Prod.snd).map i.map).Perm (h.boundary_nodes.map Prod.snd) := by
    simpa only [TerminalFixedWeightedKey.mapTerminals,List.map_map] using i.terminal_rows.map Prod.snd
  have hvi : ((g.boundary_nodes.map Prod.snd).map i.map).Nodup := by
    apply List.Nodup.map_on _ hv
    intro x hx y hy he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    exact i.map_inj (TerminalFixedWeightedKey.terminal_endpoint_mem g p hp)
      (TerminalFixedWeightedKey.terminal_endpoint_mem g q hq) he
  apply (terminal_valid_iff h).mpr
  refine ⟨i.ordered_labels ▸ hb,hp.nodup_iff.mp hk,?_,hq.nodup_iff.mp hvi⟩
  calc
    (h.boundary_nodes.map Prod.fst).toFinset = (g.boundary_nodes.map Prod.fst).toFinset := by
      ext x
      simp only [List.mem_toFinset]
      exact ⟨fun hx => hp.symm.subset hx,fun hx => hp.subset hx⟩
    _ = g.boundaries.toFinset := hcover
    _ = h.boundaries.toFinset := congrArg List.toFinset i.ordered_labels

/-- Target legality is derived from source legality, structural isomorphism
and the literal constructor's canonical orientation. No target minCut or
target uniqueness is supplied here. -/
theorem valid_transport {g h : Data} (i : TerminalFixedWeightedKey.WeightedIso g h)
    (vg : GraphAcceptance.Valid g) (hc : ∀ r ∈ h.weighted_edges, r.left < r.right) : GraphAcceptance.Valid h := by
  have ht := terminal_valid_transport i vg.1
  have hp : Positive h := by
    intro r hr
    have hm : TerminalFixedWeightedKey.normRow r ∈ TerminalFixedWeightedKey.rows h := List.mem_map.mpr ⟨r,hr,rfl⟩
    obtain ⟨s,hs,he⟩ := List.mem_map.mp (i.edge_rows.symm.subset hm)
    have hw := congrArg Row.weight he
    change s.weight = r.weight at hw
    rw [← hw]
    exact vg.2.1 s hs
  let e := globalExtension i
  have hrows : (g.weighted_edges.map (TerminalFixedWeightedKey.mapRow e)).Perm h.weighted_edges := by
    rw [← rows_norm_of_lt h hc]
    convert i.edge_rows using 1
    change g.weighted_edges.map (TerminalFixedWeightedKey.mapRow (globalExtension i)) =
      g.weighted_edges.map (TerminalFixedWeightedKey.mapRow i.map)
    apply List.map_congr_left
    intro r hr
    obtain ⟨hl,ht⟩ := TerminalFixedWeightedKey.row_endpoint_mem g r hr
    rw [mapRow_fields,mapRow_fields,globalExtension_apply i r.left hl,globalExtension_apply i r.right ht]
  have hkeys : ((g.weighted_edges.map (fun r => (r.left,r.right))).map (keyMap e)).Nodup := by
    apply List.Nodup.map_on _ vg.2.2.2.1
    intro p hp q hq he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hq
    exact keyMap_injective e _ _ (vg.2.2.1 r hr).le (vg.2.2.1 s hs).le he
  have hn : (h.weighted_edges.map (fun r => (r.left,r.right))).Nodup := by
    have hperm := hrows.map (fun r : Row => (r.left,r.right))
    apply hperm.nodup_iff.mp
    simpa only [List.map_map,mapRow_fields,keyMap,sortPair,Function.comp_def] using hkeys
  have hne : h.weighted_edges ≠ [] := by
    intro he
    have hz : g.weighted_edges.length = 0 := by rw [iso_edge_count i,he]; rfl
    exact vg.2.2.2.2 (List.length_eq_zero_iff.mp hz)
  exact ⟨ht,hp,hc,hn,hne⟩

theorem Builds_canonical (g h : Data) (suffix : String) (rs : List Row) (mapping : List (String × String))
    (hb : Builds g h suffix rs mapping) : ∀ r ∈ h.weighted_edges, r.left < r.right := by
  obtain ⟨hn,_,_,he⟩ := Builds_payload g h suffix rs mapping hb
  intro r hr
  rw [he] at hr
  obtain ⟨p,hp,_,rfl⟩ := (normalized_row_iff rs r).mp hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
  apply min_lt_max.mpr
  intro hl
  have hy : rs.any (fun r => r.left == r.right)=true := List.any_eq_true.mpr ⟨s,hs,by simpa only [hl,beq_self_eq_true]⟩
  rw [hn] at hy
  cases hy

theorem Builds_covariant_legal {g g' h : Data} (i : TerminalFixedWeightedKey.WeightedIso g g')
    (vg : GraphAcceptance.Valid g) (vg' : GraphAcceptance.Valid g') (vh : GraphAcceptance.Valid h)
    (suffix suffix' : String) (rs : List Row) (mapping : List (String × String))
    (hb : Builds g h suffix rs mapping) (hm : mapping ≠ [] ∨ g.boundaries = [])
    (ha : semanticGuardB g h = true) :
    ∃ h', Builds g' h' suffix' (rs.map (TerminalFixedWeightedKey.mapRow (globalExtension i)))
        (mapping.map (fun p => (p.1,globalExtension i p.2))) ∧
      ∃ j : TerminalFixedWeightedKey.WeightedIso h h', GraphAcceptance.Valid h' ∧ semanticGuardB g' h' = true := by
  obtain ⟨h',hb',⟨j⟩⟩ := Builds_covariant g g' h (globalExtension i) suffix suffix' rs mapping hb i.ordered_labels.symm hm
  have vh' := valid_transport j vh (Builds_canonical _ _ _ _ _ hb')
  exact ⟨h',hb',j,vh',(semanticGuard_transport i j vg vh vg' vh').mp ha⟩

theorem fresh_extension {g h : Data} (i : TerminalFixedWeightedKey.WeightedIso g h)
    (z : String) (hz : freshB g z = true) : freshB h (globalExtension i z) = true := by
  apply (freshB_iff h _).mpr
  intro hm
  have hi := globalExtension_symm_apply i (globalExtension i z) hm
  have hmem := i.inv_mem _ hm
  rw [← hi,(globalExtension i).symm_apply_apply] at hmem
  exact (freshB_iff g z).mp hz hmem

theorem map_mergeAt (e : String ≃ String) (u v z x : String) :
    e (mergeAt u v z x) = mergeAt (e u) (e v) (e z) (e x) := by
  have he : e x = e u ∨ e x = e v ↔ x = u ∨ x = v := by simp only [e.injective.eq_iff]
  by_cases hx : x=u ∨ x=v
  · simp only [mergeAt,if_pos hx,if_pos (he.mpr hx)]
  · have hx' : ¬(e x=e u ∨ e x=e v) := fun h => hx (he.mp h)
    simp only [mergeAt,if_neg hx,if_neg hx']

def quotientRows (rs : List Row) (u v z : String) : List Row :=
  (rs.map (TerminalFixedWeightedKey.mapRow (mergeAt u v z))).filter (fun r => r.left != r.right)

theorem mapRow_nonloop (e : String ≃ String) (r : Row) :
    (TerminalFixedWeightedKey.mapRow e r).left ≠ (TerminalFixedWeightedKey.mapRow e r).right ↔ r.left ≠ r.right := by
  rw [mapRow_fields]
  constructor
  · intro hn he
    rw [he,min_self,max_self] at hn
    exact hn rfl
  · intro hn he
    have hi : e r.left ≠ e r.right := fun h => hn (e.injective h)
    exact (min_lt_max.mpr hi).ne he

/-- Exact raw quotient-row conjugacy, including removal of precisely the
quotient loops. This is stronger than a cut-cost or response identity. -/
theorem quotientRows_covariant (e : String ≃ String) (rs : List Row) (u v z : String) :
    (quotientRows rs u v z).map (TerminalFixedWeightedKey.mapRow e) =
      quotientRows (rs.map (TerminalFixedWeightedKey.mapRow e)) (e u) (e v) (e z) := by
  have hf : e ∘ mergeAt u v z = mergeAt (e u) (e v) (e z) ∘ e := by
    funext x; exact map_mergeAt e u v z x
  unfold quotientRows
  rw [List.filter_map,List.map_map,List.map_map]
  simp only [Function.comp_def]
  have hrows : (fun r => TerminalFixedWeightedKey.mapRow e (TerminalFixedWeightedKey.mapRow (mergeAt u v z) r)) =
      (fun r => TerminalFixedWeightedKey.mapRow (mergeAt (e u) (e v) (e z)) (TerminalFixedWeightedKey.mapRow e r)) := by
    funext r
    rw [TerminalFixedWeightedKey.mapRow_comp,TerminalFixedWeightedKey.mapRow_comp,hf]
  rw [← hrows]
  rw [List.filter_map]
  apply congrArg (List.map _)
  apply List.filter_congr
  intro r hr
  apply Bool.eq_iff_iff.mpr
  simpa only [Function.comp_def,bne_iff_ne] using
    (mapRow_nonloop e (TerminalFixedWeightedKey.mapRow (mergeAt u v z) r)).symm

theorem row_map (e : String ≃ String) (u v : String) (q : ℚ) :
    TerminalFixedWeightedKey.mapRow e (TriangleStarProgram.row u v q) = TriangleStarProgram.row (e u) (e v) q := by
  change TerminalFixedWeightedKey.mapRow e (TerminalFixedWeightedKey.normRow ⟨u,v,q⟩) = _
  rw [TerminalFixedWeightedKey.mapRow_norm]
  rfl

def NoTerminal (mapping : List (String × String)) (z : String) : Prop := ∀ p ∈ mapping, p.2 ≠ z
def Avoid (rs : List Row) (z : String) : Prop := ∀ r ∈ rs, r.left ≠ z ∧ r.right ≠ z

theorem avoid_map (e : String ≃ String) (rs : List Row) (z : String) (hz : Avoid rs z) :
    Avoid (rs.map (TerminalFixedWeightedKey.mapRow e)) (e z) := by
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  have hL := (hz s hs).1
  have hR := (hz s hs).2
  constructor <;> intro he
  all_goals
    have hm := (mapped_row_endpoint e s (e z)).mp (by aesop)
    exact hm.elim (fun h => hL (e.injective h)) (fun h => hR (e.injective h))

theorem noTerminal_map (e : String ≃ String) (mapping : List (String × String)) (z : String)
    (hz : NoTerminal mapping z) : NoTerminal (mapping.map (fun p => (p.1,e p.2))) (e z) := by
  intro p hp he
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact hz q hq (e.injective he)

/-! Intrinsic order-free row frames. These are concrete mathematical fresh
rewrites, not isomorphism saturation or tags on unconstrained candidates.
The source algorithms' port sorting is deliberately kept in Pattern above.
The reverse dictionary below constructs all six sorted executor branches. -/
inductive Frame (g : Data) (rs : List Row) (mapping : List (String × String)) : Type where
  | series (H : List Row) (u z v : String) (a b : ℚ)
      (decomposition : rs.Perm (H ++ [TriangleStarProgram.row u z a,TriangleStarProgram.row z v b]))
      (ambient : Avoid H z) (nonterminal : NoTerminal mapping z)
      (ports : u ≠ v) (left : u ≠ z) (right : v ≠ z) (positive : 0 < a ∧ 0 < b)
  | module (H : List Row) (M : List String) (u v : String)
      (domain : ModuleDomain g M u v) (unique : GraphAcceptance.moduleUniqueB g M u v = true)
      (outside : H.Perm (rs.filter (fun r => !M.contains r.left && !M.contains r.right)))
  | zeroColumn (u v z : String) (q : ℚ)
      (edge : TriangleStarProgram.row u v q ∈ rs) (distinct : u ≠ v)
      (positive : 0 < q) (fresh : freshB g z = true) (agree : SignatureAgree g u v)
  | inseparable (u v z : String) (left : u ∈ support g) (right : v ∈ support g)
      (distinct : u ≠ v) (nonterminal : NoTerminal mapping u ∧ NoTerminal mapping v)
      (fresh : freshB g z = true) (agree : SignatureAgree g u v)
  | delta (H : List Row) (u v w z : String) (a b c : ℚ)
      (decomposition : rs.Perm (H ++ [TriangleStarProgram.row u v a,TriangleStarProgram.row u w b,TriangleStarProgram.row v w c]))
      (ports : u ≠ v ∧ u ≠ w ∧ v ≠ w) (positive : 0 < a ∧ 0 < b ∧ 0 < c) (fresh : freshB g z = true)
  | star (H : List Row) (u v w z : String) (a b c : ℚ)
      (decomposition : rs.Perm (H ++ [TriangleStarProgram.row u z a,TriangleStarProgram.row v z b,TriangleStarProgram.row w z c]))
      (ambient : Avoid H z) (nonterminal : NoTerminal mapping z)
      (ports : u ≠ v ∧ u ≠ w ∧ v ≠ w) (positive : 0 < a ∧ 0 < b ∧ 0 < c)
      (branch : 0 < (a+b-c)/2 ∧ 0 < (a+c-b)/2 ∧ 0 < (b+c-a)/2)

def Frame.outputRows {g : Data} {rs : List Row} {mapping : List (String × String)} : Frame g rs mapping → List Row
  | .series H u _ v a b .. => H ++ [TriangleStarProgram.row u v (min a b)]
  | .module H M u v .. => H ++ [TriangleStarProgram.row u v (GraphAcceptance.moduleMinimum g M u v)]
  | .zeroColumn u v z .. => quotientRows rs u v z
  | .inseparable u v z .. => quotientRows rs u v z
  | .delta H u v w z a b c .. => H ++ [TriangleStarProgram.row u z (a+b),TriangleStarProgram.row v z (a+c),TriangleStarProgram.row w z (b+c)]
  | .star H u v w _ a b c .. => H ++ [TriangleStarProgram.row u v ((a+b-c)/2),TriangleStarProgram.row u w ((a+c-b)/2),TriangleStarProgram.row v w ((b+c-a)/2)]

def Frame.outputMapping {g : Data} {rs : List Row} {mapping : List (String × String)} : Frame g rs mapping → List (String × String)
  | .zeroColumn u v z .. => mapping.map (fun p => (p.1,mergeAt u v z p.2))
  | .inseparable u v z .. => mapping.map (fun p => (p.1,mergeAt u v z p.2))
  | _ => mapping

def Frame.edgeDecrease {g : Data} {rs : List Row} {mapping : List (String × String)} (F : Frame g rs mapping) (h : Data) : Prop :=
  match F with | .module .. => h.weighted_edges.length < g.weighted_edges.length | _ => True

structure Intrinsic (g h : Data) where
  rows : List Row
  mapping : List (String × String)
  rows_present : rows.Perm g.weighted_edges
  terminals_present : mapping.Perm g.boundary_nodes
  frame : Frame g rows mapping
  suffix : String
  constructed : Builds g h suffix frame.outputRows frame.outputMapping
  accepted : semanticGuardB g h = true
  decrease : frame.edgeDecrease h

theorem Intrinsic.labels {g h : Data} (f : Intrinsic g h) : g.boundaries = h.boundaries :=
  ((Builds_payload g h f.suffix _ _ f.constructed).2.1).symm

theorem Intrinsic.structural {g h : Data} (f : Intrinsic g h) : GraphAcceptance.Valid g ∧ GraphAcceptance.Valid h := by
  have h := f.accepted
  simp only [semanticGuardB,Bool.and_eq_true,GraphAcceptance.structuralB_iff] at h
  exact h.1

theorem Intrinsic.native {g h : Data} (f : Intrinsic g h) (R : List String) (hR : R <+ g.boundaries) :
    native g R = native h R := by
  have ha := f.accepted
  simp only [semanticGuardB,Bool.and_eq_true] at ha
  exact GraphAcceptance.guard_native_all_labels g h (GraphAcceptance.analyze g) f.structural.1 f.structural.2
    f.labels ha.2 R hR

theorem Intrinsic.unique {g h : Data} (f : Intrinsic g h) :
    GraphAcceptance.uniqueB (GraphAcceptance.analyze g) = true ∧ GraphAcceptance.uniqueB (GraphAcceptance.analyze h) = true := by
  have ha := f.accepted
  simp only [semanticGuardB,Bool.and_eq_true] at ha
  obtain ⟨ug,uh,_⟩ := (guardB_iff g h).mp ha.2
  exact ⟨ug,uh⟩

theorem Intrinsic.capacity_positive {g h : Data} (f : Intrinsic g h) :
    (∀ e, 0 < capacity g e) ∧ (∀ e, 0 < capacity h e) :=
  ⟨SourceGraphDecoding.capacity_positive g f.structural.1.2.1,
   SourceGraphDecoding.capacity_positive h f.structural.2.2.1⟩

/-- Explicit original mathematical fresh-repertoire dictionary: one of the
six concrete row/port rewrites, strict positive/structural legal graphs, every
proper full native query and unique minimizing cuts. The native criterion is
the comparison target here, never a stored primitive preservation field. -/
theorem intrinsic_iff_original (g h : Data) : Nonempty (Intrinsic g h) ↔
    ∃ (rs : List Row) (mp : List (String × String)) (F : Frame g rs mp) (suffix : String),
      rs.Perm g.weighted_edges ∧ mp.Perm g.boundary_nodes ∧
      Builds g h suffix F.outputRows F.outputMapping ∧ NativeAdmission g h ∧ F.edgeDecrease h := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f.rows,f.mapping,f.frame,f.suffix,f.rows_present,f.terminals_present,f.constructed,
      (semanticGuard_native_iff g h f.labels).mp f.accepted,f.decrease⟩
  · rintro ⟨rs,mp,F,suffix,hr,ht,hb,ha,hd⟩
    have hlabels := ((Builds_payload g h suffix _ _ hb).2.1).symm
    exact ⟨⟨rs,mp,hr,ht,F,suffix,hb,(semanticGuard_native_iff g h hlabels).mpr ha,hd⟩⟩

inductive Family where
  | series | module | zeroColumn | inseparable | delta | star
  deriving DecidableEq, Repr
def Frame.family {g : Data} {rs : List Row} {mp : List (String × String)} : Frame g rs mp → Family
  | .series .. => .series | .module .. => .module | .zeroColumn .. => .zeroColumn
  | .inseparable .. => .inseparable | .delta .. => .delta | .star .. => .star

theorem presented_port_support (g : Data) (rs : List Row) (hp : rs.Perm g.weighted_edges)
    (u v : String) (q : ℚ) (hr : TriangleStarProgram.row u v q ∈ rs) : u ∈ support g ∧ v ∈ support g := by
  have hm := hp.subset hr
  constructor <;> apply (SourceGraphDecoding.mem_support g _).mpr <;>
    apply Or.inr <;> refine ⟨TriangleStarProgram.row u v q,hm,?_⟩
  · exact (TriangleStarProgram.row_endpoints u v u q).mpr (Or.inl rfl)
  · exact (TriangleStarProgram.row_endpoints u v v q).mpr (Or.inr rfl)

theorem module_ports_support (g : Data) (M : List String) (u v : String) (d : ModuleDomain g M u v) :
    u ∈ support g ∧ v ∈ support g := by
  constructor
  · obtain ⟨_,r,hr,_,he⟩ := (moduleGateways_mem g M u).mp (d.gateways.symm.subset (by simp))
    exact (SourceGraphDecoding.mem_support g u).mpr (Or.inr ⟨r,hr,he⟩)
  · obtain ⟨_,r,hr,_,he⟩ := (moduleGateways_mem g M v).mp (d.gateways.symm.subset (by simp))
    exact (SourceGraphDecoding.mem_support g v).mpr (Or.inr ⟨r,hr,he⟩)

theorem imageModule_mem_global {g h : Data} (i : TerminalFixedWeightedKey.WeightedIso g h)
    (M : List String) (hM : M <+ GraphAcceptance.freeNodes g) (x : String) :
    x ∈ imageModule i M ↔ ∃ y ∈ M, globalExtension i y = x := by
  rw [imageModule_mem i M hM]
  apply exists_congr
  intro y
  constructor <;> rintro ⟨hy,he⟩
  all_goals
    have hys := ((GraphAcceptance.free_mem g y).mp (hM.subset hy)).1
    exact ⟨hy,by simpa only [globalExtension_apply i y hys] using he⟩

theorem outside_filter_map (rs : List Row) (e : String ≃ String) (M N : List String)
    (hN : ∀ x, x ∈ N ↔ ∃ y ∈ M, e y = x) :
    (rs.map (TerminalFixedWeightedKey.mapRow e)).filter (fun r => !N.contains r.left && !N.contains r.right) =
      (rs.filter (fun r => !M.contains r.left && !M.contains r.right)).map (TerminalFixedWeightedKey.mapRow e) := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro r hr
  change ((!N.contains (TerminalFixedWeightedKey.mapRow e r).left) &&
    (!N.contains (TerminalFixedWeightedKey.mapRow e r).right)) =
    ((!M.contains r.left) && (!M.contains r.right))
  apply Bool.eq_iff_iff.mpr
  have hm := mapped_row_incident e M N hN r
  simp only [Bool.and_eq_true,Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not]
  tauto

/-- Full six-family mathematical primitive transport at every legal input
representative. Explicit ports avoid mistaking String tuple sorting for an
intrinsic graph guard; local module values and side signatures are computed
and transported by the preceding native dictionaries. -/
theorem Frame.transport {g g' : Data} (i : TerminalFixedWeightedKey.WeightedIso g g')
    (vg : GraphAcceptance.Valid g) (vg' : GraphAcceptance.Valid g')
    (ug : GraphAcceptance.uniqueB (GraphAcceptance.analyze g) = true)
    (rs : List Row) (mp : List (String × String)) (hr : rs.Perm g.weighted_edges)
    (F : Frame g rs mp) :
    ∃ F' : Frame g' (rs.map (TerminalFixedWeightedKey.mapRow (globalExtension i)))
      (mp.map (fun p => (p.1,globalExtension i p.2))),
      F'.family = F.family ∧
      F'.outputRows = F.outputRows.map (TerminalFixedWeightedKey.mapRow (globalExtension i)) ∧
      F'.outputMapping = F.outputMapping.map (fun p => (p.1,globalExtension i p.2)) := by
  let e := globalExtension i
  cases F with
  | series H u z v a b hd ha hn huv huz hvz hp =>
    let F' := Frame.series (g := g') (rs := rs.map (TerminalFixedWeightedKey.mapRow e)) (mapping := mp.map (fun p => (p.1,e p.2))) (H.map (TerminalFixedWeightedKey.mapRow e)) (e u) (e z) (e v) a b
      (by simpa only [List.map_append,List.map_cons,List.map_nil,row_map] using hd.map (TerminalFixedWeightedKey.mapRow e))
      (avoid_map e H z ha) (noTerminal_map e mp z hn)
      (fun he => huv (e.injective he)) (fun he => huz (e.injective he)) (fun he => hvz (e.injective he)) hp
    exact ⟨F',rfl,by simp only [F',e,Frame.outputRows,List.map_append,List.map_cons,List.map_nil,row_map],rfl⟩
  | module H M u v hd hu hout =>
    let N := imageModule i M
    have hs := module_ports_support g M u v hd
    have hdc : ModuleDomain g' N (e u) (e v) := by
      simpa only [e,globalExtension_apply i u hs.1,globalExtension_apply i v hs.2] using imageModule_domain i vg vg' M u v hd
    have hvals := module_guard_transport i vg vg' M u v hd
    have hu' : GraphAcceptance.moduleUniqueB g' N (e u) (e v) = true := by
      simpa only [e,globalExtension_apply i u hs.1,globalExtension_apply i v hs.2] using hvals.2.mp hu
    have hout' : (H.map (TerminalFixedWeightedKey.mapRow e)).Perm
        ((rs.map (TerminalFixedWeightedKey.mapRow e)).filter (fun r => !N.contains r.left && !N.contains r.right)) := by
      rw [outside_filter_map rs e M N (imageModule_mem_global i M hd.sublist)]
      exact hout.map _
    let F' := Frame.module (g := g') (rs := rs.map (TerminalFixedWeightedKey.mapRow e)) (mapping := mp.map (fun p => (p.1,e p.2))) (H.map (TerminalFixedWeightedKey.mapRow e)) N (e u) (e v) hdc hu' hout'
    refine ⟨F',rfl,?_,rfl⟩
    simp only [F',Frame.outputRows,List.map_append,List.map_cons,List.map_nil,row_map]
    congr 2
    apply congrArg (TriangleStarProgram.row (e u) (e v))
    simpa only [N,e,globalExtension_apply i u hs.1,globalExtension_apply i v hs.2] using hvals.1.symm
  | zeroColumn u v z q hedge huv hq hz hs =>
    have hports := presented_port_support g rs hr u v q hedge
    have hsig := (signature_transport i ug ⟨u,hports.1⟩ ⟨v,hports.2⟩).mp hs
    have hs' : SignatureAgree g' (e u) (e v) := by
      simpa only [e,globalExtension_apply i u hports.1,globalExtension_apply i v hports.2] using hsig
    let F' := Frame.zeroColumn (g := g') (rs := rs.map (TerminalFixedWeightedKey.mapRow e)) (mapping := mp.map (fun p => (p.1,e p.2))) (e u) (e v) (e z) q
      (by
        have hm : TerminalFixedWeightedKey.mapRow e (TriangleStarProgram.row u v q) ∈
            rs.map (TerminalFixedWeightedKey.mapRow e) :=
          List.mem_map.mpr ⟨TriangleStarProgram.row u v q,hedge,rfl⟩
        simpa only [row_map] using hm)
      (fun he => huv (e.injective he)) hq (fresh_extension i z hz) hs'
    refine ⟨F',rfl,(quotientRows_covariant e rs u v z).symm,?_⟩
    simp only [F',Frame.outputMapping,List.map_map]
    apply List.map_congr_left
    intro p hp
    exact Prod.ext rfl (map_mergeAt e u v z p.2).symm
  | inseparable u v z hu hv huv hn hz hs =>
    have hs' : SignatureAgree g' (e u) (e v) := by
      simpa only [e,globalExtension_apply i u hu,globalExtension_apply i v hv] using
        (signature_transport i ug ⟨u,hu⟩ ⟨v,hv⟩).mp hs
    let F' := Frame.inseparable (g := g') (rs := rs.map (TerminalFixedWeightedKey.mapRow e)) (mapping := mp.map (fun p => (p.1,e p.2))) (e u) (e v) (e z)
      (by simpa only [e,globalExtension_apply i u hu] using i.map_mem u hu)
      (by simpa only [e,globalExtension_apply i v hv] using i.map_mem v hv)
      (fun he => huv (e.injective he)) ⟨noTerminal_map e mp u hn.1,noTerminal_map e mp v hn.2⟩
      (fresh_extension i z hz) hs'
    refine ⟨F',rfl,(quotientRows_covariant e rs u v z).symm,?_⟩
    simp only [F',Frame.outputMapping,List.map_map]
    apply List.map_congr_left
    intro p hp
    exact Prod.ext rfl (map_mergeAt e u v z p.2).symm
  | delta H u v w z a b c hd hports hp hz =>
    let F' := Frame.delta (g := g') (rs := rs.map (TerminalFixedWeightedKey.mapRow e)) (mapping := mp.map (fun p => (p.1,e p.2))) (H.map (TerminalFixedWeightedKey.mapRow e)) (e u) (e v) (e w) (e z) a b c
      (by simpa only [List.map_append,List.map_cons,List.map_nil,row_map] using hd.map (TerminalFixedWeightedKey.mapRow e))
      ⟨fun he => hports.1 (e.injective he),fun he => hports.2.1 (e.injective he),fun he => hports.2.2 (e.injective he)⟩
      hp (fresh_extension i z hz)
    exact ⟨F',rfl,by simp only [F',e,Frame.outputRows,List.map_append,List.map_cons,List.map_nil,row_map],rfl⟩
  | star H u v w z a b c hd ha hn hports hp hb =>
    let F' := Frame.star (g := g') (rs := rs.map (TerminalFixedWeightedKey.mapRow e)) (mapping := mp.map (fun p => (p.1,e p.2))) (H.map (TerminalFixedWeightedKey.mapRow e)) (e u) (e v) (e w) (e z) a b c
      (by simpa only [List.map_append,List.map_cons,List.map_nil,row_map] using hd.map (TerminalFixedWeightedKey.mapRow e))
      (avoid_map e H z ha) (noTerminal_map e mp z hn)
      ⟨fun he => hports.1 (e.injective he),fun he => hports.2.1 (e.injective he),fun he => hports.2.2 (e.injective he)⟩ hp hb
    exact ⟨F',rfl,by simp only [F',e,Frame.outputRows,List.map_append,List.map_cons,List.map_nil,row_map],rfl⟩

theorem Frame.decrease_transport {g g' h h' : Data} {rs rs' : List Row}
    {mp mp' : List (String × String)} (F : Frame g rs mp) (F' : Frame g' rs' mp')
    (hf : F'.family = F.family) (i : TerminalFixedWeightedKey.WeightedIso g g')
    (j : TerminalFixedWeightedKey.WeightedIso h h') : F.edgeDecrease h ↔ F'.edgeDecrease h' := by
  have he (G : Data) (ys : List Row) (ns : List (String × String)) (Q : Frame G ys ns) (H : Data) :
      Q.edgeDecrease H ↔ (Q.family = .module → H.weighted_edges.length < G.weighted_edges.length) := by
    cases Q <;> simp only [Frame.edgeDecrease,Frame.family,reduceCtorEq,false_implies,true_implies]
  rw [he,he,hf]
  rw [← iso_edge_count i,← iso_edge_count j]

theorem presented_mapping_nonempty (g : Data) (mp : List (String × String))
    (vg : GraphAcceptance.Valid g) (hp : mp.Perm g.boundary_nodes) : mp ≠ [] ∨ g.boundaries = [] := by
  by_cases hm : mp = []
  · right
    have hg : g.boundary_nodes = [] := by simpa [hm] using hp.symm
    have hc := ((terminal_valid_iff g).mp vg.1).2.2.1
    rw [hg] at hc
    have hf : g.boundaries.toFinset = ∅ := hc.symm
    simpa using hf
  · exact Or.inl hm

theorem Intrinsic.transport {g g' h : Data} (f : Intrinsic g h)
    (i : TerminalFixedWeightedKey.WeightedIso g g') (vg' : GraphAcceptance.Valid g') :
    ∃ (h' : Data) (_f' : Intrinsic g' h'), Nonempty (TerminalFixedWeightedKey.WeightedIso h h') := by
  have vg := f.structural.1
  have vh := f.structural.2
  have hguard := f.accepted
  simp only [semanticGuardB,Bool.and_eq_true] at hguard
  have ug := ((guardB_iff g h).mp hguard.2).1
  let e := globalExtension i
  obtain ⟨F',hfamily,hrows,hmap⟩ := f.frame.transport i vg vg' ug f.rows f.mapping f.rows_present
  have hpres : (f.rows.map (TerminalFixedWeightedKey.mapRow e)).Perm g'.weighted_edges :=
    (f.rows_present.map _).trans (extended_rows_perm i vg')
  have ht : (f.mapping.map (fun p => (p.1,e p.2))).Perm g'.boundary_nodes := by
    have hp := f.terminals_present.map (fun p : String × String => (p.1,e p.2))
    have hq : (g.boundary_nodes.map (fun p => (p.1,e p.2))).Perm g'.boundary_nodes := by
      convert i.terminal_rows using 1
      change g.boundary_nodes.map (fun p => (p.1,globalExtension i p.2)) =
        g.boundary_nodes.map (fun p => (p.1,i.map p.2))
      apply List.map_congr_left
      intro p hp
      exact Prod.ext rfl (globalExtension_apply i p.2 (TerminalFixedWeightedKey.terminal_endpoint_mem g p hp))
    exact hp.trans hq
  have heff : f.frame.outputMapping ≠ [] ∨ g.boundaries = [] := by
    have hm := presented_mapping_nonempty g f.mapping vg f.terminals_present
    cases f.frame <;> simpa only [Frame.outputMapping,ne_eq,List.map_eq_nil_iff] using hm
  obtain ⟨h',hb',j,vh',ha'⟩ := Builds_covariant_legal i vg vg' vh f.suffix f.suffix _ _ f.constructed heff f.accepted
  refine ⟨h',⟨f.rows.map (TerminalFixedWeightedKey.mapRow e),f.mapping.map (fun p => (p.1,e p.2)),
    hpres,ht,F',f.suffix,?_,ha',?_⟩,⟨j⟩⟩
  · simpa only [hrows,hmap] using hb'
  · exact (f.frame.decrease_transport F' hfamily i j).mp f.decrease

theorem row_comm (u v : String) (q : ℚ) : TriangleStarProgram.row u v q = TriangleStarProgram.row v u q := by
  change (⟨min u v,max u v,q⟩ : Row) = ⟨min v u,max v u,q⟩
  rw [min_comm,max_comm]

theorem normRow_nonloop (r : Row) :
    (TerminalFixedWeightedKey.normRow r).left ≠ (TerminalFixedWeightedKey.normRow r).right ↔ r.left ≠ r.right := by
  simpa only [mapRow_fields] using mapRow_nonloop (Equiv.refl String) r

theorem Builds_norm (g h : Data) (suffix : String) (rs : List Row) (mp : List (String × String))
    (hb : Builds g h suffix rs mp) : Builds g h suffix (rs.map TerminalFixedWeightedKey.normRow) mp := by
  have hloops : (rs.map TerminalFixedWeightedKey.normRow).any (fun r => r.left == r.right) =
      rs.any (fun r => r.left == r.right) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,List.mem_map]
    constructor
    · rintro ⟨r,⟨s,hs,rfl⟩,he⟩
      refine ⟨s,hs,?_⟩
      apply beq_iff_eq.mpr
      by_contra hne
      exact ((normRow_nonloop s).mpr hne) (beq_iff_eq.mp he)
    · rintro ⟨s,hs,he⟩
      refine ⟨TerminalFixedWeightedKey.normRow s,⟨s,hs,rfl⟩,?_⟩
      apply beq_iff_eq.mpr
      by_contra hne
      exact ((normRow_nonloop s).mp hne) (beq_iff_eq.mp he)
  change (if (rs.map TerminalFixedWeightedKey.normRow).any (fun r => r.left == r.right) then none else some
    (⟨g.name ++ suffix,g.family,g.boundaries,
      (if mp.isEmpty then g.boundaries.map (fun s => (s,s)) else mp).mergeSort
        (fun p q => decide (p.1 ≤ q.1)),GraphAcceptance.normalizeRows (rs.map TerminalFixedWeightedKey.normRow)⟩ : Data)) = some h
  rw [hloops,normalizeRows_norm]
  exact hb

theorem norm_rows_of_subset (g : Data) (vg : GraphAcceptance.Valid g) (H : List Row)
    (hH : ∀ r ∈ H, r ∈ g.weighted_edges) : H.map TerminalFixedWeightedKey.normRow = H := by
  conv_rhs => rw [← List.map_id H]
  apply List.map_congr_left
  intro r hr
  have hc := (vg.2.2.1 r (hH r hr)).le
  change (⟨min r.left r.right,max r.left r.right,r.weight⟩ : Row) = r
  rw [min_eq_left hc,max_eq_right hc] <;> cases r <;> rfl

theorem outside_subset (g : Data) (z : String) : ∀ r ∈ GraphAcceptance.outside g z, r ∈ g.weighted_edges := by
  intro r hr
  change r ∈ g.weighted_edges.filter _ at hr
  exact (List.mem_filter.mp hr).1

theorem outside_avoid (g : Data) (z : String) : Avoid (GraphAcceptance.outside g z) z := by
  intro r hr
  change r ∈ g.weighted_edges.filter (fun r => r.left != z && r.right != z) at hr
  simpa only [List.mem_filter,Bool.and_eq_true,bne_iff_ne] using (List.mem_filter.mp hr).2

theorem outside_incident_perm (g : Data) (z : String) :
    g.weighted_edges.Perm (GraphAcceptance.outside g z ++ GraphAcceptance.incident g z) := by
  have hp := (List.filter_append_perm (fun r : Row => r.left != z && r.right != z) g.weighted_edges).symm
  convert hp using 1
  congr 1
  apply List.filter_congr
  intro r hr
  change ((r.left == z) || (r.right == z)) =
    (!((!(r.left == z)) && (!(r.right == z))))
  cases hl : r.left == z <;> cases ht : r.right == z <;> rfl

theorem noTerminal_iff (g : Data) (z : String) : NoTerminal g.boundary_nodes z ↔
    GraphAcceptance.nonterminalB g z = true := by
  change (∀ p ∈ g.boundary_nodes, p.2 ≠ z) ↔ (!((g.boundary_nodes.map Prod.snd).contains z)) = true
  simp only [Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not,List.mem_map,not_exists,and_imp,NoTerminal]
  aesop

theorem incident_mem (g : Data) (z : String) (r : Row) : r ∈ GraphAcceptance.incident g z ↔
    r ∈ g.weighted_edges ∧ (r.left = z ∨ r.right = z) := by
  change r ∈ g.weighted_edges.filter (fun r => r.left == z || r.right == z) ↔ _
  simp only [List.mem_filter,Bool.or_eq_true,beq_iff_eq]

theorem incident_row (g : Data) (vg : GraphAcceptance.Valid g) (z : String) (r : Row)
    (hr : r ∈ GraphAcceptance.incident g z) : r = TriangleStarProgram.row (GraphAcceptance.other z r) z r.weight := by
  obtain ⟨hr,he⟩ := (incident_mem g z r).mp hr
  have hc := vg.2.2.1 r hr
  change r = ⟨min (if r.left = z then r.right else r.left) z,
    max (if r.left = z then r.right else r.left) z,r.weight⟩
  rcases he with he | he
  · rw [if_pos he,← he,min_eq_right hc.le,max_eq_left hc.le] <;> cases r <;> rfl
  · have hn : r.left ≠ z := by simpa [← he] using hc.ne
    rw [if_neg hn,← he,min_eq_left hc.le,max_eq_right hc.le] <;> cases r <;> rfl

theorem incident_other_ne (g : Data) (vg : GraphAcceptance.Valid g) (z : String) (r : Row)
    (hr : r ∈ GraphAcceptance.incident g z) : GraphAcceptance.other z r ≠ z := by
  obtain ⟨hm,he⟩ := (incident_mem g z r).mp hr
  have hc := vg.2.2.1 r hm
  change (if r.left = z then r.right else r.left) ≠ z
  rcases he with he | he
  · rw [if_pos he,← he]; exact hc.ne.symm
  · have hn : r.left ≠ z := by simpa [← he] using hc.ne
    rw [if_neg hn]; exact hn

theorem incident_neighbors_nodup (g : Data) (vg : GraphAcceptance.Valid g) (z : String) :
    ((GraphAcceptance.incident g z).map (GraphAcceptance.other z)).Nodup := by
  have hi : (GraphAcceptance.incident g z).Nodup :=
    (List.Nodup.of_map (fun r : Row => (r.left,r.right)) vg.2.2.2.1).filter _
  apply List.Nodup.map_on _ hi
  intro r hr s hs he
  have hrg := ((incident_mem g z r).mp hr).1
  have hsg := ((incident_mem g z s).mp hs).1
  apply List.inj_on_of_nodup_map vg.2.2.2.1 hrg hsg
  rw [incident_row g vg z r hr,incident_row g vg z s hs,he]
  rfl

theorem quotientRows_as_norm_merge (g : Data) (u v z : String) :
    quotientRows g.weighted_edges u v z = (mergeRows g u v z).map TerminalFixedWeightedKey.normRow := by
  let raw : Row → Row := fun r => ⟨mergeAt u v z r.left,mergeAt u v z r.right,r.weight⟩
  have hm : g.weighted_edges.map (TerminalFixedWeightedKey.mapRow (mergeAt u v z)) =
      (g.weighted_edges.map raw).map TerminalFixedWeightedKey.normRow := by
    rw [List.map_map]
    rfl
  change (g.weighted_edges.map (TerminalFixedWeightedKey.mapRow (mergeAt u v z))).filter
      (fun r => r.left != r.right) =
    ((g.weighted_edges.map raw).filter (fun r => r.left != r.right)).map TerminalFixedWeightedKey.normRow
  rw [hm,List.filter_map]
  apply congrArg (List.map TerminalFixedWeightedKey.normRow)
  apply List.filter_congr
  intro r hr
  apply Bool.eq_iff_iff.mpr
  simpa only [Function.comp_def,bne_iff_ne] using normRow_nonloop r

theorem pairRow_some (g : Data) (u v : String) (r : Row) (hr : GraphAcceptance.pairRow? g u v = some r) :
    r ∈ g.weighted_edges ∧ r.left = u ∧ r.right = v := by
  have hm : g.weighted_edges.find? (fun r => r.left == u && r.right == v) = some r := hr
  exact ⟨List.mem_of_find?_eq_some hm,by simpa only [Bool.and_eq_true,beq_iff_eq] using List.find?_some hm⟩

theorem canonical_row_eq (g : Data) (vg : GraphAcceptance.Valid g) (r : Row) (hr : r ∈ g.weighted_edges) :
    TriangleStarProgram.row r.left r.right r.weight = r := by
  change (⟨min r.left r.right,max r.left r.right,r.weight⟩ : Row) = r
  rw [min_eq_left (vg.2.2.1 r hr).le,max_eq_right (vg.2.2.1 r hr).le] <;> cases r <;> rfl

theorem star_incident_decomposition (g : Data) (vg : GraphAcceptance.Valid g) (z u v w : String) (a b c : ℚ)
    (hn : ((GraphAcceptance.incident g z).map (fun r => (GraphAcceptance.other z r,r.weight))).mergeSort
      (fun p q => decide (p.1 ≤ q.1)) = [(u,a),(v,b),(w,c)]) :
    (GraphAcceptance.incident g z).Perm [TriangleStarProgram.row u z a,TriangleStarProgram.row v z b,TriangleStarProgram.row w z c] ∧
    (u ≠ v ∧ u ≠ w ∧ v ≠ w) ∧ (0 < a ∧ 0 < b ∧ 0 < c) := by
  let ns := (GraphAcceptance.incident g z).map (fun r => (GraphAcceptance.other z r,r.weight))
  have hp := List.mergeSort_perm ns (fun p q => decide (p.1 ≤ q.1))
  have he : (ns.map (fun p => TriangleStarProgram.row p.1 z p.2)) = GraphAcceptance.incident g z := by
    change ((GraphAcceptance.incident g z).map (fun r => (GraphAcceptance.other z r,r.weight))).map _ = _
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (GraphAcceptance.incident g z)]
    exact List.map_congr_left (fun r hr => (incident_row g vg z r hr).symm)
  have hi : (GraphAcceptance.incident g z).Perm
      [TriangleStarProgram.row u z a,TriangleStarProgram.row v z b,TriangleStarProgram.row w z c] := by
    have hm := hp.map (fun p => TriangleStarProgram.row p.1 z p.2)
    rw [he,hn] at hm
    exact hm.symm
  have hnd : (ns.map Prod.fst).Nodup := by
    simpa only [ns,List.map_map,Function.comp_def] using incident_neighbors_nodup g vg z
  have hd := (hp.map Prod.fst).nodup_iff.mpr hnd
  rw [hn] at hd
  have hports : u ≠ v ∧ u ≠ w ∧ v ≠ w := by simpa [and_assoc] using hd
  have pos (x : String) (q : ℚ) (hx : TriangleStarProgram.row x z q ∈
      [TriangleStarProgram.row u z a,TriangleStarProgram.row v z b,TriangleStarProgram.row w z c]) : 0 < q := by
    have hr := ((incident_mem g z _).mp (hi.symm.subset hx)).1
    exact vg.2.1 _ hr
  exact ⟨hi,hports,pos u a (by simp),pos v b (by simp),pos w c (by simp)⟩

theorem triangle_decomposition (g : Data) (vg : GraphAcceptance.Valid g) (u v w : String)
    (huv : u < v) (hvw : v < w) (r s t : Row)
    (hr : GraphAcceptance.pairRow? g u v = some r) (hs : GraphAcceptance.pairRow? g u w = some s)
    (ht : GraphAcceptance.pairRow? g v w = some t) :
    g.weighted_edges.Perm (g.weighted_edges.filter (fun e => !(GraphAcceptance.rowKey e == (u,v) ||
      GraphAcceptance.rowKey e == (u,w) || GraphAcceptance.rowKey e == (v,w))) ++
      [TriangleStarProgram.row u v r.weight,TriangleStarProgram.row u w s.weight,TriangleStarProgram.row v w t.weight]) := by
  obtain ⟨hrg,hrl,hrr⟩ := pairRow_some g u v r hr
  obtain ⟨hsg,hsl,hsr⟩ := pairRow_some g u w s hs
  obtain ⟨htg,htl,htr⟩ := pairRow_some g v w t ht
  let p := fun e : Row => GraphAcceptance.rowKey e == (u,v) || GraphAcceptance.rowKey e == (u,w) || GraphAcceptance.rowKey e == (v,w)
  have hd : g.weighted_edges.Nodup := List.Nodup.of_map _ vg.2.2.2.1
  have hkey (a : Row) (ha : a ∈ g.weighted_edges) : GraphAcceptance.rowKey a = (a.left,a.right) := by
    rw [rowKey_fields,min_eq_left (vg.2.2.1 a ha).le,max_eq_right (vg.2.2.1 a ha).le]
  have hm : ∀ a, a ∈ g.weighted_edges.filter p ↔ a ∈ [r,s,t] := by
    intro a
    simp only [List.mem_filter,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨ha,hp⟩
      have hp' : (a.left,a.right) = (u,v) ∨ (a.left,a.right) = (u,w) ∨ (a.left,a.right) = (v,w) := by
        simpa only [p,Bool.or_eq_true,beq_iff_eq,hkey a ha,or_assoc] using hp
      rcases hp' with he | he | he
      · exact Or.inl (List.inj_on_of_nodup_map vg.2.2.2.1 ha hrg (by simpa [hrl,hrr] using he))
      · exact Or.inr (Or.inl (List.inj_on_of_nodup_map vg.2.2.2.1 ha hsg (by simpa [hsl,hsr] using he)))
      · exact Or.inr (Or.inr (List.inj_on_of_nodup_map vg.2.2.2.1 ha htg (by simpa [htl,htr] using he)))
    · rintro (rfl | rfl | rfl) <;> simp [p,hrg,hsg,htg,hkey,hrl,hrr,hsl,hsr,htl,htr]
  have hn : [r,s,t].Nodup := by
    have hrs : r ≠ s := fun he => hvw.ne (by simpa [hrr,hsr] using congrArg Row.right he)
    have hrt : r ≠ t := fun he => huv.ne (by simpa [hrl,htl] using congrArg Row.left he)
    have hst : s ≠ t := fun he => huv.ne (by simpa [hsl,htl] using congrArg Row.left he)
    simp [hrs,hrt,hst]
  have hp : (g.weighted_edges.filter p).Perm [r,s,t] := (List.perm_ext_iff_of_nodup (hd.filter _) hn).mpr hm
  have hsplit := (List.filter_append_perm (fun a => !p a) g.weighted_edges).symm
  have hsplit' : g.weighted_edges.Perm (g.weighted_edges.filter (fun a => !p a) ++ g.weighted_edges.filter p) := by
    simpa only [Bool.not_not] using hsplit
  have heR := canonical_row_eq g vg r hrg
  have heS := canonical_row_eq g vg s hsg
  have heT := canonical_row_eq g vg t htg
  have heR' : TriangleStarProgram.row u v r.weight = r := by simpa only [hrl,hrr] using heR
  have heS' : TriangleStarProgram.row u w s.weight = s := by simpa only [hsl,hsr] using heS
  have heT' : TriangleStarProgram.row v w t.weight = t := by simpa only [htl,htr] using heT
  simpa only [p,heR',heS',heT'] using hsplit'.trans (hp.append_left _)

/-- Every actual fresh executor family has a concrete intrinsic row frame
and the SAME original target Data. This is a program-to-mathematics theorem,
not a tag-to-unconstrained-target declaration. -/
theorem primitive_to_intrinsic {g h : Data} (f : Primitive g h) : Nonempty (Intrinsic g h) := by
  let vg := f.structural.1
  have hp := (execute_iff_pattern g h f.move).mp f.executed
  cases hm : f.move with
  | series z =>
    rw [hm] at hp
    obtain ⟨_,hnt,r,s,hi,hb⟩ := hp
    have hr : r ∈ GraphAcceptance.incident g z := by rw [hi]; simp
    have hs : s ∈ GraphAcceptance.incident g z := by rw [hi]; simp
    let u := GraphAcceptance.other z r
    let v := GraphAcceptance.other z s
    let H := GraphAcceptance.outside g z
    have hn := incident_neighbors_nodup g vg z
    rw [hi] at hn
    have huv : u ≠ v := by simpa [u,v] using hn
    have hd : g.weighted_edges.Perm (H ++ [TriangleStarProgram.row u z r.weight,TriangleStarProgram.row z v s.weight]) := by
      have hx := outside_incident_perm g z
      rw [hi,incident_row g vg z r hr,incident_row g vg z s hs,row_comm v z s.weight] at hx
      exact hx
    let F : Frame g g.weighted_edges g.boundary_nodes := Frame.series H u z v r.weight s.weight hd (outside_avoid g z) ((noTerminal_iff g z).mpr hnt)
      huv (incident_other_ne g vg z r hr) (incident_other_ne g vg z s hs)
      ⟨vg.2.1 r ((incident_mem g z r).mp hr).1,vg.2.1 s ((incident_mem g z s).mp hs).1⟩
    have hc := Builds_norm g h ("_series_" ++ z) _ _ hb
    have hH := norm_rows_of_subset g vg H (outside_subset g z)
    refine ⟨⟨g.weighted_edges,g.boundary_nodes,List.Perm.refl _,List.Perm.refl _,F,"_series_" ++ z,?_,f.accepted,True.intro⟩⟩
    change Builds g h ("_series_" ++ z)
      ((H ++ [(⟨u,v,min r.weight s.weight⟩ : Row)]).map TerminalFixedWeightedKey.normRow) g.boundary_nodes at hc
    rw [List.map_append,List.map_cons,List.map_nil,hH] at hc
    exact hc
  | module M =>
    rw [hm] at hp
    obtain ⟨hM,hne,hin,u,v,hgate,huniq,hb,hdec⟩ := hp
    let H := g.weighted_edges.filter (fun r => !M.contains r.left && !M.contains r.right)
    let D : ModuleDomain g M u v := ⟨(GraphAcceptance.subsets_mem _ _).mp hM,hne,hin,List.Perm.of_eq hgate⟩
    let F : Frame g g.weighted_edges g.boundary_nodes := Frame.module H M u v D huniq (List.Perm.refl _)
    have hc := Builds_norm g h "_two_terminal" _ _ hb
    have hH := norm_rows_of_subset g vg H (fun r hr => (List.mem_filter.mp hr).1)
    refine ⟨⟨g.weighted_edges,g.boundary_nodes,List.Perm.refl _,List.Perm.refl _,F,"_two_terminal",?_,f.accepted,hdec⟩⟩
    change Builds g h "_two_terminal"
      ((H ++ [(⟨u,v,GraphAcceptance.moduleMinimum g M u v⟩ : Row)]).map TerminalFixedWeightedKey.normRow) g.boundary_nodes at hc
    rw [List.map_append,List.map_cons,List.map_nil,hH] at hc
    exact hc
  | zeroColumn j z =>
    rw [hm] at hp
    obtain ⟨r,hr,hzero,hfresh,hb⟩ := hp
    have hrg := List.mem_of_getElem? hr
    have hcanon := canonical_row_eq g vg r hrg
    let F : Frame g g.weighted_edges g.boundary_nodes := Frame.zeroColumn r.left r.right z r.weight (hcanon.symm ▸ hrg)
      (vg.2.2.1 r hrg).ne (vg.2.1 r hrg) hfresh ((zeroColumnB_iff g r).mp hzero)
    have hc := Builds_norm g h (mergeSuffix g r) _ _ hb
    refine ⟨⟨g.weighted_edges,g.boundary_nodes,List.Perm.refl _,List.Perm.refl _,F,mergeSuffix g r,?_,f.accepted,True.intro⟩⟩
    simpa only [F,Frame.outputRows,Frame.outputMapping,quotientRows_as_norm_merge] using hc
  | inseparable u v z =>
    rw [hm] at hp
    obtain ⟨hin,hfresh,hb⟩ := hp
    obtain ⟨huv,hu,hv,hut,hvt,hagree⟩ := (inseparableB_iff g u v).mp hin
    have nont (x : String) (hx : x ∉ GraphAcceptance.terminalNodes g) : NoTerminal g.boundary_nodes x := by
      intro p hp he; exact hx (List.mem_map.mpr ⟨p,hp,he⟩)
    let F : Frame g g.weighted_edges g.boundary_nodes := Frame.inseparable u v z hu hv huv.ne ⟨nont u hut,nont v hvt⟩ hfresh hagree
    have hc := Builds_norm g h "_inseparable" _ _ hb
    refine ⟨⟨g.weighted_edges,g.boundary_nodes,List.Perm.refl _,List.Perm.refl _,F,"_inseparable",?_,f.accepted,True.intro⟩⟩
    simpa only [F,Frame.outputRows,Frame.outputMapping,quotientRows_as_norm_merge] using hc
  | delta u v w z =>
    rw [hm] at hp
    obtain ⟨huv,hvw,r,s,t,hr,hs,ht,hfresh,hb⟩ := hp
    let H := g.weighted_edges.filter (fun e => !(GraphAcceptance.rowKey e == (u,v) || GraphAcceptance.rowKey e == (u,w) || GraphAcceptance.rowKey e == (v,w)))
    have hpos : 0 < r.weight ∧ 0 < s.weight ∧ 0 < t.weight :=
      ⟨vg.2.1 r (pairRow_some g u v r hr).1,vg.2.1 s (pairRow_some g u w s hs).1,vg.2.1 t (pairRow_some g v w t ht).1⟩
    let F : Frame g g.weighted_edges g.boundary_nodes := Frame.delta H u v w z r.weight s.weight t.weight (triangle_decomposition g vg u v w huv hvw r s t hr hs ht)
      ⟨huv.ne,(huv.trans hvw).ne,hvw.ne⟩ hpos hfresh
    have hc := Builds_norm g h "_delta_y" _ _ hb
    have hH := norm_rows_of_subset g vg H (fun r hr => (List.mem_filter.mp hr).1)
    refine ⟨⟨g.weighted_edges,g.boundary_nodes,List.Perm.refl _,List.Perm.refl _,F,"_delta_y",?_,f.accepted,True.intro⟩⟩
    change Builds g h "_delta_y"
      ((H ++ [(⟨u,z,r.weight+s.weight⟩ : Row),⟨v,z,r.weight+t.weight⟩,⟨w,z,s.weight+t.weight⟩]).map
        TerminalFixedWeightedKey.normRow) g.boundary_nodes at hc
    rw [List.map_append,List.map_cons,List.map_cons,List.map_cons,List.map_nil,hH] at hc
    exact hc
  | star z =>
    rw [hm] at hp
    obtain ⟨_,hnt,u,a,v,b,w,c,hns,ha,hb,hc,hbuild⟩ := hp
    obtain ⟨hi,hports,hpositive⟩ := star_incident_decomposition g vg z u v w a b c hns
    let H := GraphAcceptance.outside g z
    let F : Frame g g.weighted_edges g.boundary_nodes := Frame.star H u v w z a b c ((outside_incident_perm g z).trans (hi.append_left H))
      (outside_avoid g z) ((noTerminal_iff g z).mpr hnt) hports hpositive ⟨ha,hb,hc⟩
    have hn := Builds_norm g h "_y_delta" _ _ hbuild
    have hH := norm_rows_of_subset g vg H (outside_subset g z)
    refine ⟨⟨g.weighted_edges,g.boundary_nodes,List.Perm.refl _,List.Perm.refl _,F,"_y_delta",?_,f.accepted,True.intro⟩⟩
    change Builds g h "_y_delta"
      ((H ++ [(⟨u,v,(a+b-c)/2⟩ : Row),⟨u,w,(a+c-b)/2⟩,⟨v,w,(b+c-a)/2⟩]).map
        TerminalFixedWeightedKey.normRow) g.boundary_nodes at hn
    rw [List.map_append,List.map_cons,List.map_cons,List.map_cons,List.map_nil,hH] at hn
    exact hn

/-- The literal historical contraction executor can collide with a third
old node. Its safe fresh dictionary therefore has this explicit source-side
condition; unsafe historical contractions are NOT silently called fresh. -/
def SourceFresh (g : Data) : GraphAcceptance.Move → Prop
  | .zeroColumn j => ∀ r, g.weighted_edges[j]? = some r → freshB g (GraphAcceptance.mergedName r.left r.right) = true
  | .inseparable u v => freshB g (GraphAcceptance.mergedName u v) = true
  | .delta u v w => freshB g (GraphAcceptance.deltaCenter u v w) = true
  | _ => True

def primitiveOfHistorical {g h : Data} (m : GraphAcceptance.Move) (m' : Move)
    (hshape : historicalShape m' = m) (he : execute? g m' = GraphAcceptance.execute? g m)
    (ha : GraphAcceptance.admitB g (GraphAcceptance.analyze g) m h = true) : Primitive g h := by
  obtain ⟨vg,vh,hc,hx,hg⟩ := (GraphAcceptance.admitB_iff g h (GraphAcceptance.analyze g) m).mp ha
  exact ⟨m',hshape.symm ▸ hc,he.trans hx,by
    simp only [semanticGuardB,Bool.and_eq_true,GraphAcceptance.structuralB_iff]
    exact ⟨⟨vg,vh⟩,hg⟩⟩

theorem historical_to_intrinsic (g h : Data) (m : GraphAcceptance.Move)
    (ha : GraphAcceptance.admitB g (GraphAcceptance.analyze g) m h = true)
    (hf : SourceFresh g m) : Nonempty (Intrinsic g h) := by
  cases m with
  | series z => exact primitive_to_intrinsic (primitiveOfHistorical (.series z) (.series z) rfl rfl ha)
  | module M => exact primitive_to_intrinsic (primitiveOfHistorical (.module M) (.module M) rfl rfl ha)
  | star z => exact primitive_to_intrinsic (primitiveOfHistorical (.star z) (.star z) rfl rfl ha)
  | inseparable u v =>
    exact primitive_to_intrinsic (primitiveOfHistorical (.inseparable u v)
      (.inseparable u v (GraphAcceptance.mergedName u v)) rfl (inseparable_historical g u v hf) ha)
  | delta u v w =>
    exact primitive_to_intrinsic (primitiveOfHistorical (.delta u v w)
      (.delta u v w (GraphAcceptance.deltaCenter u v w)) rfl (delta_historical g u v w) ha)
  | zeroColumn j =>
    have he := ((GraphAcceptance.admitB_iff g h (GraphAcceptance.analyze g) (.zeroColumn j)).mp ha).2.2.2.1
    cases hr : g.weighted_edges[j]? with
    | none =>
      change (g.weighted_edges[j]?).bind _ = some h at he
      rw [hr] at he
      cases he
    | some r =>
      exact primitive_to_intrinsic (primitiveOfHistorical (.zeroColumn j)
        (.zeroColumn j (GraphAcceptance.mergedName r.left r.right)) rfl
        (zero_historical g j r hr (hf r hr)) ha)

theorem normalizeRows_perm {rs ts : List Row} (hp : rs.Perm ts) :
    (GraphAcceptance.normalizeRows rs).Perm (GraphAcceptance.normalizeRows ts) := by
  have hs : ∀ p, GraphAcceptance.sumFor rs p = GraphAcceptance.sumFor ts p := by
    intro p
    change (rs.map (fun r => if GraphAcceptance.rowKey r = p then r.weight else 0)).sum =
      (ts.map (fun r => if GraphAcceptance.rowKey r = p then r.weight else 0)).sum
    exact (hp.map _).sum_eq
  apply (List.perm_ext_iff_of_nodup (normalized_rows_nodup rs) (normalized_rows_nodup ts)).mpr
  intro r
  rw [normalized_row_iff,normalized_row_iff]
  apply exists_congr
  intro p
  rw [hs]
  exact and_congr (hp.map GraphAcceptance.rowKey).mem_iff Iff.rfl

/-- Match an exact source constructor to a frame output using structural
permutations of normalized raw rows and map tuples. Metadata can differ. -/
theorem Intrinsic.match_constructor {g h : Data} (f : Intrinsic g h) (suffix : String)
    (raw : List Row) (mp : List (String × String))
    (hr : (raw.map TerminalFixedWeightedKey.normRow).Perm f.frame.outputRows)
    (ht : mp.Perm f.frame.outputMapping) :
    ∃ k, Builds g k suffix raw mp ∧ Nonempty (TerminalFixedWeightedKey.WeightedIso k h) := by
  obtain ⟨hn,hbound,hmap,hrows⟩ := Builds_payload g h f.suffix _ _ f.constructed
  have hn' : raw.any (fun r => r.left == r.right) = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨r,hrm,hloop⟩ := List.any_eq_true.mp he
    have hm := hr.subset (List.mem_map.mpr ⟨r,hrm,rfl⟩)
    have hloop' : (TerminalFixedWeightedKey.normRow r).left == (TerminalFixedWeightedKey.normRow r).right := by
      have hl : r.left = r.right := by simpa only [beq_iff_eq] using hloop
      change min r.left r.right == max r.left r.right
      simp [hl]
    have hy : f.frame.outputRows.any (fun r => r.left == r.right) = true :=
      List.any_eq_true.mpr ⟨TerminalFixedWeightedKey.normRow r,hm,hloop'⟩
    rw [hn] at hy
    cases hy
  obtain ⟨k,hk⟩ := Builds_exists g suffix raw mp hn'
  obtain ⟨_,kbound,kmap,krows⟩ := Builds_payload g k suffix raw mp hk
  have heff : (if mp.isEmpty then g.boundaries.map (fun s => (s,s)) else mp).Perm
      (if f.frame.outputMapping.isEmpty then g.boundaries.map (fun s => (s,s)) else f.frame.outputMapping) := by
    by_cases hm : mp = []
    · have hh : f.frame.outputMapping = [] := by simpa [hm] using ht.symm
      simp only [hm,hh,List.isEmpty_nil,if_true]
      exact List.Perm.refl _
    · have hh : f.frame.outputMapping ≠ [] := by intro he; exact hm (by simpa [he] using ht)
      simpa only [List.isEmpty_eq_false_iff.mpr hm,List.isEmpty_eq_false_iff.mpr hh,if_false] using ht
  refine ⟨k,hk,⟨isoOfRowPerm k h (Equiv.refl String) (kbound.trans hbound.symm) ?_ ?_⟩⟩
  · simpa only [TerminalFixedWeightedKey.mapTerminals,Equiv.refl_apply,List.map_id'] using
      kmap.trans (heff.trans hmap.symm)
  · change (TerminalFixedWeightedKey.rows k).Perm (TerminalFixedWeightedKey.rows h)
    rw [rows_norm_of_lt k (Builds_canonical _ _ _ _ _ hk),rows_norm_of_lt h (Builds_canonical _ _ _ _ _ f.constructed)]
    have hp := normalizeRows_perm hr
    rw [normalizeRows_norm,← krows,← hrows] at hp
    exact hp

theorem pair_perm_cases {α : Type*} {a b c d : α} (h : [c,d].Perm [a,b]) :
    (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  have hc := h.subset (show c ∈ [c,d] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with hca | hcb
  · subst c
    left
    have he := h.cons_inv
    exact ⟨rfl,by simpa using he⟩
  · subst c
    right
    have he := (h.trans (List.Perm.swap b a [])).cons_inv
    exact ⟨rfl,by simpa using he⟩

theorem swap12 {α : Type*} (a b c : α) : [a,b,c].Perm [b,a,c] := List.Perm.swap b a [c]
theorem swap23 {α : Type*} (a b c : α) : [a,b,c].Perm [a,c,b] := (List.Perm.swap c b []).cons a
theorem cycle3 {α : Type*} (a b c : α) : [a,b,c].Perm [b,c,a] := (swap12 a b c).trans (swap23 b a c)
theorem cycle3' {α : Type*} (a b c : α) : [a,b,c].Perm [c,a,b] := (cycle3 a b c).trans (cycle3 b c a)
theorem reverse3 {α : Type*} (a b c : α) : [a,b,c].Perm [c,b,a] := (swap12 a b c).trans (cycle3' b a c)

theorem triple_perm_cases {α : Type*} {a b c x y z : α} (hp : [x,y,z].Perm [a,b,c]) :
    (x = a ∧ y = b ∧ z = c) ∨ (x = a ∧ y = c ∧ z = b) ∨
    (x = b ∧ y = a ∧ z = c) ∨ (x = b ∧ y = c ∧ z = a) ∨
    (x = c ∧ y = a ∧ z = b) ∨ (x = c ∧ y = b ∧ z = a) := by
  have hx := hp.subset (show x ∈ [x,y,z] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with hxa | hxb | hxc
  · subst x
    have he := pair_perm_cases hp.cons_inv
    aesop
  · subst x
    have he := pair_perm_cases ((hp.trans (swap12 a b c)).cons_inv)
    aesop
  · subst x
    have he := pair_perm_cases ((hp.trans (cycle3' a b c)).cons_inv)
    aesop

theorem other_row (u z : String) (q : ℚ) (hu : u ≠ z) : GraphAcceptance.other z (TriangleStarProgram.row u z q) = u :=
  TriangleStarProgram.otherEndpoint_row u z q hu

theorem sorted_members_sublist (g : Data) (xs : List String) (hn : xs.Nodup)
    (hs : xs.Pairwise (· ≤ ·)) (hm : ∀ x ∈ xs, x ∈ support g) : xs <+ GraphAcceptance.nodes g := by
  apply List.sublist_of_subperm_of_pairwise _ hs (nodes_sorted g)
  apply List.subperm_of_subset hn
  intro x hx
  exact (GraphAcceptance.mem_nodes g x).mpr (hm x hx)

theorem noTerminal_present (g : Data) (mp : List (String × String)) (hp : mp.Perm g.boundary_nodes)
    (z : String) (hz : NoTerminal mp z) : GraphAcceptance.nonterminalB g z = true := by
  apply (noTerminal_iff g z).mp
  intro p hp' he
  exact hz p (hp.symm.subset hp') he

theorem filtered_decomposition (g : Data) (rs H L : List Row) (hr : rs.Perm g.weighted_edges)
    (hd : rs.Perm (H ++ L)) (z : String) (hH : Avoid H z)
    (hL : ∀ r ∈ L, r.left = z ∨ r.right = z) :
    (GraphAcceptance.outside g z).Perm H ∧ (GraphAcceptance.incident g z).Perm L := by
  have hp := hr.symm.trans hd
  have ho := hp.filter (fun r => r.left != z && r.right != z)
  have hi := hp.filter (fun r => r.left == z || r.right == z)
  have oH : H.filter (fun r => r.left != z && r.right != z) = H := by
    apply List.filter_eq_self.mpr
    intro r hr
    simpa only [Bool.and_eq_true,bne_iff_ne] using hH r hr
  have iH : H.filter (fun r => r.left == z || r.right == z) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr he
    have hx : r.left = z ∨ r.right = z := by simpa only [Bool.or_eq_true,beq_iff_eq] using he
    exact hx.elim (hH r hr).1 (hH r hr).2
  have oL : L.filter (fun r => r.left != z && r.right != z) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr he
    have hx : r.left ≠ z ∧ r.right ≠ z := by simpa only [Bool.and_eq_true,bne_iff_ne] using he
    exact (hL r hr).elim hx.1 hx.2
  have iL : L.filter (fun r => r.left == z || r.right == z) = L := by
    apply List.filter_eq_self.mpr
    intro r hr
    simpa only [Bool.or_eq_true,beq_iff_eq] using hL r hr
  exact ⟨by simpa only [List.filter_append,oH,oL,List.append_nil] using ho,
    by simpa only [List.filter_append,iH,iL,List.nil_append] using hi⟩

theorem pattern_canonical (g h : Data) (m : Move) (hp : Pattern g h m) :
    ∀ r ∈ h.weighted_edges, r.left < r.right := by
  cases m with
  | series z => obtain ⟨_,_,r,s,_,hb⟩ := hp; exact Builds_canonical _ _ _ _ _ hb
  | module M => obtain ⟨_,_,_,u,v,_,_,hb,_⟩ := hp; exact Builds_canonical _ _ _ _ _ hb
  | zeroColumn j z => obtain ⟨r,_,_,_,hb⟩ := hp; exact Builds_canonical _ _ _ _ _ hb
  | inseparable u v z => exact Builds_canonical _ _ _ _ _ hp.2.2
  | delta u v w z => obtain ⟨_,_,r,s,t,_,_,_,_,hb⟩ := hp; exact Builds_canonical _ _ _ _ _ hb
  | star z => obtain ⟨_,_,u,a,v,b,w,c,_,_,_,_,hb⟩ := hp; exact Builds_canonical _ _ _ _ _ hb

def primitiveOfMatchedPattern {g h k : Data} (f : Intrinsic g h) (m : Move)
    (hc : historicalShape m ∈ GraphAcceptance.potentialMoves g) (hp : Pattern g k m)
    (j : TerminalFixedWeightedKey.WeightedIso k h) : Primitive g k := by
  have vg := f.structural.1
  have vh := f.structural.2
  have vk := valid_transport j.symm vh (pattern_canonical g k m hp)
  have ha := (semanticGuard_transport (TerminalFixedWeightedKey.WeightedIso.refl g) j.symm vg vh vg vk).mp f.accepted
  exact ⟨m,hc,(execute_iff_pattern g k m).mpr hp,ha⟩

theorem row_weight (u v : String) (q : ℚ) : (TriangleStarProgram.row u v q).weight = q := rfl
theorem other_row' (z u : String) (q : ℚ) (hu : u ≠ z) : GraphAcceptance.other z (TriangleStarProgram.row z u q) = u := by
  rw [row_comm]
  exact other_row u z q hu

def starRows (p q r : String × ℚ) : List Row :=
  [TriangleStarProgram.row p.1 q.1 ((p.2+q.2-r.2)/2),
   TriangleStarProgram.row p.1 r.1 ((p.2+r.2-q.2)/2),
   TriangleStarProgram.row q.1 r.1 ((q.2+r.2-p.2)/2)]
def starBranch (p q r : String × ℚ) : Prop :=
  0 < (p.2+q.2-r.2)/2 ∧ 0 < (p.2+r.2-q.2)/2 ∧ 0 < (q.2+r.2-p.2)/2

/-!
P4216 SOURCE INSERTION FRAGMENT, bound to full FreshEquivariantGenerators021.
Insert INSIDE SixBirdsQGGR.Moves.FreshEquivariantGenerators immediately after
starBranch and before the existing starRows_permutation. No imports; not a
standalone module or compiler receipt. No P4214 source is used or changed.

The algebra is valid for arbitrary String/rat tuples, including repeated ports,
repeated weights, zero and signed weights. Strict source branch transport is
an equivalence, not a positivity assumption. Only oriented rewrites are used.
-/
namespace StarRealization021
open scoped BigOperators Classical List

theorem swap12_symmetry (p q r : String × ℚ) :
    (starRows q p r).Perm (starRows p q r) ∧
      (starBranch q p r ↔ starBranch p q r) := by
  constructor
  · unfold starRows
    rw [add_comm q.2 p.2, row_comm q.1 p.1 ((p.2+q.2-r.2)/2)]
    exact swap23 _ _ _
  · unfold starBranch
    rw [add_comm q.2 p.2]
    constructor
    · rintro ⟨h1,h2,h3⟩
      exact ⟨h1,h3,h2⟩
    · rintro ⟨h1,h2,h3⟩
      exact ⟨h1,h3,h2⟩

theorem swap23_symmetry (p q r : String × ℚ) :
    (starRows p r q).Perm (starRows p q r) ∧
      (starBranch p r q ↔ starBranch p q r) := by
  constructor
  · unfold starRows
    rw [add_comm r.2 q.2, row_comm r.1 q.1 ((q.2+r.2-p.2)/2)]
    exact swap12 _ _ _
  · unfold starBranch
    rw [add_comm r.2 q.2]
    constructor
    · rintro ⟨h1,h2,h3⟩
      exact ⟨h2,h1,h3⟩
    · rintro ⟨h1,h2,h3⟩
      exact ⟨h2,h1,h3⟩

/-- All SIX permutations of complete neighbor/weight pairs. Equality rewrites
keep the original variable names; no rfl-pattern substitution can erase them.
-/
theorem permutation (p q r p' q' r' : String × ℚ) (hp : [p',q',r'].Perm [p,q,r]) :
    (starRows p' q' r').Perm (starRows p q r) ∧
      (starBranch p' q' r' ↔ starBranch p q r) := by
  rcases triple_perm_cases hp with h | h | h | h | h | h
  · rcases h with ⟨hp',hq',hr'⟩
    rw [hp',hq',hr']
    exact ⟨List.Perm.refl _,Iff.rfl⟩
  · rcases h with ⟨hp',hq',hr'⟩
    rw [hp',hq',hr']
    exact swap23_symmetry p q r
  · rcases h with ⟨hp',hq',hr'⟩
    rw [hp',hq',hr']
    exact swap12_symmetry p q r
  · rcases h with ⟨hp',hq',hr'⟩
    rw [hp',hq',hr']
    exact ⟨(swap23_symmetry q p r).1.trans (swap12_symmetry p q r).1,
      (swap23_symmetry q p r).2.trans (swap12_symmetry p q r).2⟩
  · rcases h with ⟨hp',hq',hr'⟩
    rw [hp',hq',hr']
    exact ⟨(swap12_symmetry p r q).1.trans (swap23_symmetry p q r).1,
      (swap12_symmetry p r q).2.trans (swap23_symmetry p q r).2⟩
  · rcases h with ⟨hp',hq',hr'⟩
    rw [hp',hq',hr']
    exact ⟨(swap12_symmetry q r p).1.trans
        ((swap23_symmetry q p r).1.trans (swap12_symmetry p q r).1),
      (swap12_symmetry q r p).2.trans
        ((swap23_symmetry q p r).2.trans (swap12_symmetry p q r).2)⟩

end StarRealization021

/-- All six neighbor/Fraction orders, not an ordered-tail star subset. -/
theorem starRows_permutation (p q r p' q' r' : String × ℚ) (hp : [p',q',r'].Perm [p,q,r]) :
    (starRows p' q' r').Perm (starRows p q r) ∧ (starBranch p' q' r' ↔ starBranch p q r) := by
  exact StarRealization021.permutation p q r p' q' r' hp

def triangleRows (u v w : String) (a b c : ℚ) : List Row :=
  [TriangleStarProgram.row u v a,TriangleStarProgram.row u w b,TriangleStarProgram.row v w c]
def legRows (u v w z : String) (a b c : ℚ) : List Row :=
  [TriangleStarProgram.row u z (a+b),TriangleStarProgram.row v z (a+c),TriangleStarProgram.row w z (b+c)]

/-!
P4214 SOURCE INSERTION FRAGMENT, bound to FreshEquivariantGenerators015.lean.
Insert INSIDE namespace SixBirdsQGGR.Moves.FreshEquivariantGenerators immediately
after the existing legRows definition, before ordered_triangle. The signed
sorter can also repair ordered_triangle's proof without changing its statement.
This is not a standalone owner or compiler receipt. No existing file is edited.

The four oriented identities below construct the six port/weight orders without
a global simp rule for row_comm. Arbitrary source size and ambient H are kept.
Only the original frame hypotheses and the literal current Intrinsic are used.
All target construction/execution/admission/isomorphism conclusions are earned.
-/
namespace DeltaRealization015
open scoped BigOperators Classical List

theorem triangle_swap12 (u v w : String) (a b c : ℚ) :
    (triangleRows v u w a c b).Perm (triangleRows u v w a b c) := by
  unfold triangleRows
  rw [row_comm v u a]
  exact swap23 _ _ _

theorem triangle_swap23 (u v w : String) (a b c : ℚ) :
    (triangleRows u w v b a c).Perm (triangleRows u v w a b c) := by
  unfold triangleRows
  rw [row_comm w v c]
  exact swap12 _ _ _

theorem legs_swap12 (u v w z : String) (a b c : ℚ) :
    (legRows v u w z a c b).Perm (legRows u v w z a b c) := by
  unfold legRows
  rw [add_comm c b]
  exact swap12 _ _ _

theorem legs_swap23 (u v w z : String) (a b c : ℚ) :
    (legRows u w v z b a c).Perm (legRows u v w z a b c) := by
  unfold legRows
  rw [add_comm b a]
  exact swap23 _ _ _

/-- All six sorted port orders with the matching three EDGE-capacity orders.
The two extra scalar-list permutations expose the exact finite carrier change;
triangleRows couples each capacity to the correct unordered input port pair.
-/
theorem ordered_triangle_orders (u v w z : String) (a b c : ℚ)
    (hd : u ≠ v ∧ u ≠ w ∧ v ≠ w) :
    ∃ (U V W : String) (A B C : ℚ),
      U < V ∧ V < W ∧ [U,V,W].Perm [u,v,w] ∧ [A,B,C].Perm [a,b,c] ∧
      (triangleRows U V W A B C).Perm (triangleRows u v w a b c) ∧
      (legRows U V W z A B C).Perm (legRows u v w z a b c) := by
  rcases lt_or_gt_of_ne hd.1 with huv | hvu
  · rcases lt_or_gt_of_ne hd.2.2 with hvw | hwv
    · exact ⟨u,v,w,a,b,c,huv,hvw,List.Perm.refl _,List.Perm.refl _,
        List.Perm.refl _,List.Perm.refl _⟩
    · rcases lt_or_gt_of_ne hd.2.1 with huw | hwu
      · exact ⟨u,w,v,b,a,c,huw,hwv,swap23 u w v,swap12 b a c,
          triangle_swap23 u v w a b c,legs_swap23 u v w z a b c⟩
      · exact ⟨w,u,v,b,c,a,hwu,huv,cycle3 w u v,cycle3' b c a,
          (triangle_swap12 u w v b a c).trans (triangle_swap23 u v w a b c),
          (legs_swap12 u w v z b a c).trans (legs_swap23 u v w z a b c)⟩
  · rcases lt_or_gt_of_ne hd.2.1 with huw | hwu
    · exact ⟨v,u,w,a,c,b,hvu,huw,swap12 v u w,swap23 a c b,
        triangle_swap12 u v w a b c,legs_swap12 u v w z a b c⟩
    · rcases lt_or_gt_of_ne hd.2.2 with hvw | hwv
      · exact ⟨v,w,u,c,a,b,hvw,hwu,cycle3' v w u,cycle3 c a b,
          (triangle_swap23 v u w a c b).trans (triangle_swap12 u v w a b c),
          (legs_swap23 v u w z a c b).trans (legs_swap12 u v w z a b c)⟩
      · exact ⟨w,v,u,c,b,a,hwv,hvu,reverse3 w v u,reverse3 c b a,
          (triangle_swap12 v w u c a b).trans
            ((triangle_swap23 v u w a c b).trans (triangle_swap12 u v w a b c)),
          (legs_swap12 v w u z c a b).trans
            ((legs_swap23 v u w z a c b).trans (legs_swap12 u v w z a b c))⟩

/-- Positivity is transported through the exact weight permutation; the sorter
itself is valid for arbitrary signed/zero rational triples. -/
theorem ordered_triangle_full (u v w z : String) (a b c : ℚ)
    (hd : u ≠ v ∧ u ≠ w ∧ v ≠ w) (hpos : 0 < a ∧ 0 < b ∧ 0 < c) :
    ∃ (U V W : String) (A B C : ℚ),
      U < V ∧ V < W ∧ [U,V,W].Perm [u,v,w] ∧ [A,B,C].Perm [a,b,c] ∧
      (triangleRows U V W A B C).Perm (triangleRows u v w a b c) ∧
      (legRows U V W z A B C).Perm (legRows u v w z a b c) ∧
      (0 < A ∧ 0 < B ∧ 0 < C) := by
  obtain ⟨U,V,W,A,B,C,hUV,hVW,hports,hweights,htri,hlegs⟩ :=
    ordered_triangle_orders u v w z a b c hd
  have pos (q : ℚ) (hq : q ∈ [A,B,C]) : 0 < q := by
    have hm := hweights.subset hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact hpos.1
    · exact hpos.2.1
    · exact hpos.2.2
  exact ⟨U,V,W,A,B,C,hUV,hVW,hports,hweights,htri,hlegs,
    pos A (by simp),pos B (by simp),pos C (by simp)⟩


end DeltaRealization015

/-- Sorting arbitrary transported ports merely reindexes the same exact
triangle and star rows. The six capacity tables are constructed explicitly. -/
theorem ordered_triangle (u v w z : String) (a b c : ℚ) (hd : u ≠ v ∧ u ≠ w ∧ v ≠ w) :
    ∃ U V W A B C, U < V ∧ V < W ∧ (triangleRows U V W A B C).Perm (triangleRows u v w a b c) ∧
      (legRows U V W z A B C).Perm (legRows u v w z a b c) := by
  obtain ⟨U,V,W,A,B,C,hUV,hVW,hports,hweights,htri,hlegs⟩ :=
    DeltaRealization015.ordered_triangle_orders u v w z a b c hd
  exact ⟨U,V,W,A,B,C,hUV,hVW,htri,hlegs⟩

theorem find_unique {α : Type*} (xs : List α) (p : α → Bool) (a : α) (ha : a ∈ xs)
    (hpa : p a = true) (hu : ∀ b ∈ xs, p b = true → b = a) : xs.find? p = some a := by
  cases he : xs.find? p with
  | none => exact ((List.find?_eq_none.mp he) a ha hpa).elim
  | some b => simpa only [hu b (List.mem_of_find?_eq_some he) (List.find?_some he)] using he

theorem pairRow_of_mem (g : Data) (vg : GraphAcceptance.Valid g) (u v : String) (q : ℚ)
    (huv : u < v) (hr : TriangleStarProgram.row u v q ∈ g.weighted_edges) :
    GraphAcceptance.pairRow? g u v = some (TriangleStarProgram.row u v q) := by
  apply find_unique _ _ _ hr
  · change (min u v == u && max u v == v) = true
    simp only [min_eq_left huv.le,max_eq_right huv.le,beq_self_eq_true,Bool.and_self]
  · intro r hr hp
    have he : r.left = u ∧ r.right = v := by simpa only [Bool.and_eq_true,beq_iff_eq] using hp
    apply List.inj_on_of_nodup_map vg.2.2.2.1 hr ‹TriangleStarProgram.row u v q ∈ g.weighted_edges›
    change (r.left,r.right) = (min u v,max u v)
    rw [he.1,he.2,min_eq_left huv.le,max_eq_right huv.le]

theorem quotientRows_perm {rs ts : List Row} (hp : rs.Perm ts) (u v z : String) :
    (quotientRows rs u v z).Perm (quotientRows ts u v z) := (hp.map _).filter _
theorem mergeAt_swap (u v z x : String) : mergeAt u v z x = mergeAt v u z x := by
  simp only [mergeAt,or_comm]
theorem quotientRows_swap (rs : List Row) (u v z : String) : quotientRows rs u v z = quotientRows rs v u z := by
  have he : mergeAt u v z = mergeAt v u z := funext (mergeAt_swap u v z)
  rw [quotientRows,quotientRows,he]

theorem triangle_outside (g : Data) (vg : GraphAcceptance.Valid g) (H : List Row)
    (u v w : String) (a b c : ℚ) (huv : u < v) (hvw : v < w)
    (hp : g.weighted_edges.Perm (H ++ triangleRows u v w a b c)) :
    (g.weighted_edges.filter (fun r => !(GraphAcceptance.rowKey r == (u,v) || GraphAcceptance.rowKey r == (u,w) || GraphAcceptance.rowKey r == (v,w)))).Perm H := by
  let p := fun r : Row => GraphAcceptance.rowKey r == (u,v) || GraphAcceptance.rowKey r == (u,w) || GraphAcceptance.rowKey r == (v,w)
  have hkey (x y : String) (q : ℚ) (hxy : x < y) : GraphAcceptance.rowKey (TriangleStarProgram.row x y q) = (x,y) := by
    change (min (min x y) (max x y),max (min x y) (max x y)) = (x,y)
    simp only [min_eq_left hxy.le,max_eq_right hxy.le]
  have hL : ∀ r ∈ triangleRows u v w a b c, p r = true := by
    intro r hr
    simp only [triangleRows,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [p,hkey,huv,hvw,huv.trans hvw]
  have hnd : (H ++ triangleRows u v w a b c).Nodup := hp.nodup_iff.mp (List.Nodup.of_map _ vg.2.2.2.1)
  have hH : ∀ r ∈ H, p r = false := by
    intro r hr
    apply Bool.eq_false_iff.mpr
    intro hyes
    have hrg := hp.symm.subset (List.mem_append_left _ hr)
    have hc := vg.2.2.1 r hrg
    have hp' : (r.left,r.right) = (u,v) ∨ (r.left,r.right) = (u,w) ∨ (r.left,r.right) = (v,w) := by
      simpa only [p,rowKey_fields,min_eq_left hc.le,max_eq_right hc.le,Bool.or_eq_true,beq_iff_eq,or_assoc] using hyes
    have hin : r ∈ triangleRows u v w a b c := by
      have memUV : TriangleStarProgram.row u v a ∈ g.weighted_edges :=
        hp.symm.subset (List.mem_append_right _ (by simp [triangleRows]))
      have memUW : TriangleStarProgram.row u w b ∈ g.weighted_edges :=
        hp.symm.subset (List.mem_append_right _ (by simp [triangleRows]))
      have memVW : TriangleStarProgram.row v w c ∈ g.weighted_edges :=
        hp.symm.subset (List.mem_append_right _ (by simp [triangleRows]))
      rcases hp' with he | he | he
      · have heq : r = TriangleStarProgram.row u v a := by
          apply List.inj_on_of_nodup_map vg.2.2.2.1 hrg memUV
          change (r.left,r.right) = (min u v,max u v)
          simpa only [min_eq_left huv.le,max_eq_right huv.le] using he
        rw [heq]
        simp [triangleRows]
      · have heq : r = TriangleStarProgram.row u w b := by
          apply List.inj_on_of_nodup_map vg.2.2.2.1 hrg memUW
          change (r.left,r.right) = (min u w,max u w)
          simpa only [min_eq_left (huv.trans hvw).le,max_eq_right (huv.trans hvw).le] using he
        rw [heq]
        simp [triangleRows]
      · have heq : r = TriangleStarProgram.row v w c := by
          apply List.inj_on_of_nodup_map vg.2.2.2.1 hrg memVW
          change (r.left,r.right) = (min v w,max v w)
          simpa only [min_eq_left hvw.le,max_eq_right hvw.le] using he
        rw [heq]
        simp [triangleRows]
    exact (List.nodup_append.mp hnd).2.2 r hr r hin rfl
  have hf := hp.filter (fun r => !p r)
  have hkeep : H.filter (fun r => !p r) = H := List.filter_eq_self.mpr (fun r hr => by simp only [hH r hr,Bool.not_false])
  have hdrop : (triangleRows u v w a b c).filter (fun r => !p r) = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr => by simp only [hL r hr,Bool.not_true,Bool.false_eq_true,not_false_eq_true])
  simpa only [List.filter_append,hkeep,hdrop,List.append_nil] using hf

theorem pair_shape {α : Type*} (xs : List α) (hl : xs.length = 2) : ∃ a b, xs = [a,b] :=
  ⟨_,_,List.eq_getElem_of_length_eq_two xs hl⟩
theorem triple_shape {α : Type*} (xs : List α) (hl : xs.length = 3) : ∃ a b c, xs = [a,b,c] :=
  ⟨_,_,_,List.eq_getElem_of_length_eq_three xs hl⟩
theorem member_index {α : Type*} (xs : List α) (a : α) (ha : a ∈ xs) :
    ∃ j : Fin xs.length, xs[j.val]? = some a := by
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp ha
  refine ⟨j,?_⟩
  rw [List.getElem?_eq_getElem j.isLt]
  exact congrArg some hj

theorem node_true (g : Data) (x : String) (hx : x ∈ support g) : (GraphAcceptance.nodes g).contains x = true :=
  List.contains_iff_mem.mpr ((GraphAcceptance.mem_nodes g x).mpr hx)
theorem mergeAt_minmax (u v z x : String) : mergeAt (min u v) (max u v) z x = mergeAt u v z x := by
  rcases le_total u v with he | he
  · rw [min_eq_left he,max_eq_right he]
  · rw [min_eq_right he,max_eq_left he,mergeAt_swap]
theorem quotientRows_minmax (rs : List Row) (u v z : String) :
    quotientRows rs (min u v) (max u v) z = quotientRows rs u v z := by
  have he : mergeAt (min u v) (max u v) z = mergeAt u v z := funext (mergeAt_minmax u v z)
  rw [quotientRows,quotientRows,he]

/-!
P4214 SOURCE INSERTION FRAGMENT, bound to FreshEquivariantGenerators015.lean.
Insert INSIDE namespace SixBirdsQGGR.Moves.FreshEquivariantGenerators immediately
before intrinsic_to_primitive, after its existing shared helpers. First insert
DeltaOrder015.lean after the original legRows definition. This file has no
imports and is not a standalone owner or a compiler receipt.
-/
namespace DeltaRealization015
open scoped BigOperators Classical List

def rawLegRows (u v w z : String) (a b c : ℚ) : List Row :=
  [⟨u,z,a+b⟩,⟨v,z,a+c⟩,⟨w,z,b+c⟩]

/-- The source additions are raw oriented rows; the intrinsic additions are
canonical row constructors. This normalization step must not be omitted. -/
theorem rawLegRows_norm (u v w z : String) (a b c : ℚ) :
    (rawLegRows u v w z a b c).map TerminalFixedWeightedKey.normRow =
      legRows u v w z a b c := by
  rfl

theorem positive_legs (u v w z : String) (a b c : ℚ)
    (hpos : 0 < a ∧ 0 < b ∧ 0 < c) :
    ∀ r ∈ legRows u v w z a b c, 0 < r.weight := by
  intro r hr
  simp only [legRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact add_pos hpos.1 hpos.2.1
  · exact add_pos hpos.1 hpos.2.2
  · exact add_pos hpos.2.1 hpos.2.2

/-- Derive normalized raw output rows from the SAME source and a complete
source/ambient decomposition. triangle_outside uses canonical pair uniqueness
of the actual source, so no ambient occurrence is silently overwritten.
-/
theorem deltaRows_norm_perm (g : Data) (vg : GraphAcceptance.Valid g) (H : List Row)
    (U V W z : String) (A B C : ℚ) (hUV : U < V) (hVW : V < W)
    (hg : g.weighted_edges.Perm (H ++ triangleRows U V W A B C)) :
    ((deltaRows g U V W z A B C).map TerminalFixedWeightedKey.normRow).Perm
      (H ++ legRows U V W z A B C) := by
  change ((g.weighted_edges.filter (fun r =>
      !(GraphAcceptance.rowKey r == (U,V) || GraphAcceptance.rowKey r == (U,W) ||
        GraphAcceptance.rowKey r == (V,W))) ++ rawLegRows U V W z A B C).map
      TerminalFixedWeightedKey.normRow).Perm _
  rw [List.map_append,rawLegRows_norm]
  rw [norm_rows_of_subset g vg _ (fun r hr => (List.mem_filter.mp hr).1)]
  exact (triangle_outside g vg H U V W A B C hUV hVW hg).append (List.Perm.refl _)

/-- Strong delta realization: actual sorted lookup/execution/admission and the
actual structural target isomorphism are constructed, not supplied as fields.
The source remains exactly g, and the fresh center remains exactly z.
-/
theorem realize_execution {g h : Data} (f : Intrinsic g h)
    (H : List Row) (u v w z : String) (a b c : ℚ)
    (hd : f.rows.Perm (H ++ [TriangleStarProgram.row u v a,
      TriangleStarProgram.row u w b,TriangleStarProgram.row v w c]))
    (hports : u ≠ v ∧ u ≠ w ∧ v ≠ w) (hpos : 0 < a ∧ 0 < b ∧ 0 < c)
    (hz : freshB g z = true)
    (hf : f.frame = Frame.delta H u v w z a b c hd hports hpos hz) :
    ∃ (U V W : String) (A B C : ℚ) (k : Data),
      U < V ∧ V < W ∧ (0 < A ∧ 0 < B ∧ 0 < C) ∧
      (U ≠ z ∧ V ≠ z ∧ W ≠ z) ∧ freshB g z = true ∧
      GraphAcceptance.pairRow? g U V = some (TriangleStarProgram.row U V A) ∧
      GraphAcceptance.pairRow? g U W = some (TriangleStarProgram.row U W B) ∧
      GraphAcceptance.pairRow? g V W = some (TriangleStarProgram.row V W C) ∧
      execute? g (.delta U V W z) = some k ∧ admitB g (.delta U V W z) k = true ∧
      Nonempty (Primitive g k) ∧ Nonempty (TerminalFixedWeightedKey.WeightedIso k h) := by
  let vg : GraphAcceptance.Valid g := f.structural.1
  obtain ⟨U,V,W,A,B,C,hUV,hVW,hportperm,hweightperm,htri,hlegs,hABC⟩ :=
    ordered_triangle_full u v w z a b c hports hpos
  have hg : g.weighted_edges.Perm (H ++ triangleRows U V W A B C) :=
    f.rows_present.symm.trans (hd.trans (htri.symm.append_left H))
  have member (r : Row) (hr : r ∈ triangleRows U V W A B C) : r ∈ g.weighted_edges :=
    hg.symm.subset (List.mem_append_right _ hr)
  have hRU : TriangleStarProgram.row U V A ∈ g.weighted_edges := member _ (by simp [triangleRows])
  have hRW : TriangleStarProgram.row U W B ∈ g.weighted_edges := member _ (by simp [triangleRows])
  have hRV : TriangleStarProgram.row V W C ∈ g.weighted_edges := member _ (by simp [triangleRows])
  have hr := pairRow_of_mem g vg U V A hUV hRU
  have hs := pairRow_of_mem g vg U W B (hUV.trans hVW) hRW
  have ht := pairRow_of_mem g vg V W C hVW hRV
  have hUVsupport := presented_port_support g g.weighted_edges (List.Perm.refl _) U V A hRU
  have hWsupport := (presented_port_support g g.weighted_edges (List.Perm.refl _) U W B hRW).2
  have hnot := (freshB_iff g z).mp hz
  have hcenter : U ≠ z ∧ V ≠ z ∧ W ≠ z := by
    refine ⟨?_,?_,?_⟩
    · intro he
      exact hnot (he ▸ hUVsupport.1)
    · intro he
      exact hnot (he ▸ hUVsupport.2)
    · intro he
      exact hnot (he ▸ hWsupport)
  have hraw : ((deltaRows g U V W z A B C).map TerminalFixedWeightedKey.normRow).Perm
      f.frame.outputRows := by
    rw [hf]
    change ((deltaRows g U V W z A B C).map TerminalFixedWeightedKey.normRow).Perm
      (H ++ legRows u v w z a b c)
    exact (deltaRows_norm_perm g vg H U V W z A B C hUV hVW hg).trans
      (hlegs.append_left H)
  have hmap : g.boundary_nodes.Perm f.frame.outputMapping := by
    rw [hf]
    exact f.terminals_present.symm
  obtain ⟨k,hbuild,⟨j⟩⟩ := f.match_constructor "_delta_y"
    (deltaRows g U V W z A B C) g.boundary_nodes hraw hmap
  have hp : Pattern g k (.delta U V W z) := by
    refine ⟨hUV,hVW,TriangleStarProgram.row U V A,TriangleStarProgram.row U W B,
      TriangleStarProgram.row V W C,hr,hs,ht,hz,?_⟩
    simpa only [row_weight] using hbuild
  have hsub : [U,V,W] <+ GraphAcceptance.nodes g :=
    sorted_members_sublist g [U,V,W]
      (by simp [hUV.ne,hVW.ne,(hUV.trans hVW).ne])
      (by
        refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
        · intro x hx
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
          rcases hx with h | h
          · subst x; exact hUV.le
          · subst x; exact (hUV.trans hVW).le
        · intro x hx
          have he : x = W := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hx
          subst x
          exact hVW.le) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact hUVsupport.1
        · exact hUVsupport.2
        · exact hWsupport)
  have hchoice : historicalShape (.delta U V W z) ∈ GraphAcceptance.potentialMoves g :=
    GraphAcceptance.delta_choice g U V W hsub
  let p : Primitive g k := primitiveOfMatchedPattern f (.delta U V W z) hchoice hp j
  have hexecuted : execute? g (.delta U V W z) = some k :=
    (execute_iff_pattern g k (.delta U V W z)).mpr hp
  have hadmitted : admitB g (.delta U V W z) k = true := by
    change admitB g p.move k = true
    exact p.admission
  exact ⟨U,V,W,A,B,C,k,hUV,hVW,hABC,hcenter,hz,hr,hs,ht,hexecuted,hadmitted,⟨p⟩,⟨j⟩⟩

/-- Exact replacement target for only the delta case of intrinsic_to_primitive.
No full six-family converse or original milestone closure is inferred here. -/
theorem realize {g h : Data} (f : Intrinsic g h)
    (H : List Row) (u v w z : String) (a b c : ℚ)
    (hd : f.rows.Perm (H ++ [TriangleStarProgram.row u v a,
      TriangleStarProgram.row u w b,TriangleStarProgram.row v w c]))
    (hports : u ≠ v ∧ u ≠ w ∧ v ≠ w) (hpos : 0 < a ∧ 0 < b ∧ 0 < c)
    (hz : freshB g z = true)
    (hf : f.frame = Frame.delta H u v w z a b c hd hports hpos hz) :
    ∃ k, Nonempty (Primitive g k) ∧ Nonempty (TerminalFixedWeightedKey.WeightedIso k h) := by
  obtain ⟨U,V,W,A,B,C,k,hUV,hVW,hABC,hcenter,hfresh,hr,hs,ht,he,ha,hp,hj⟩ :=
    realize_execution f H u v w z a b c hd hports hpos hz hf
  exact ⟨k,hp,hj⟩

end DeltaRealization015

/-!
P4216 SOURCE INSERTION FRAGMENT, bound to FreshEquivariantGenerators021.
Insert INSIDE SixBirdsQGGR.Moves.FreshEquivariantGenerators immediately before
intrinsic_to_primitive, after the existing constructor and decomposition helpers.
First insert StarOrder021.lean after starBranch. No imports or checked evidence.

This source star removes an EXISTING nonterminal center; it has no fresh-name
guard or new vertex. The actual fresh-repertoire execute? case is exactly the
canonical GraphAcceptance.starAction?. All original Frame.star hypotheses,
arbitrary ambient H and the SAME arbitrary source g are retained.
-/
namespace StarRealization021
open scoped BigOperators Classical List

def rawStarRows (p q r : String × ℚ) : List Row :=
  [⟨p.1,q.1,(p.2+q.2-r.2)/2⟩,
   ⟨p.1,r.1,(p.2+r.2-q.2)/2⟩,
   ⟨q.1,r.1,(q.2+r.2-p.2)/2⟩]

def sourceRawRows (g : Data) (z : String) (p q r : String × ℚ) : List Row :=
  GraphAcceptance.outside g z ++ rawStarRows p q r

theorem rawStarRows_norm (p q r : String × ℚ) :
    (rawStarRows p q r).map TerminalFixedWeightedKey.normRow = starRows p q r := by
  rfl

/-- Keep all ambient rows, including existing port-pair edges. Actual source
makeGraph? will sum those parallel contributions with the new positive halves.
-/
theorem sourceRawRows_norm (g : Data) (vg : GraphAcceptance.Valid g) (z : String)
    (p q r : String × ℚ) :
    (sourceRawRows g z p q r).map TerminalFixedWeightedKey.normRow =
      GraphAcceptance.outside g z ++ starRows p q r := by
  rw [sourceRawRows,List.map_append,rawStarRows_norm,
    norm_rows_of_subset g vg _ (outside_subset g z)]

theorem sourceRawRows_perm (g : Data) (vg : GraphAcceptance.Valid g) (H : List Row)
    (z : String) (p q r p' q' r' : String × ℚ)
    (hout : (GraphAcceptance.outside g z).Perm H)
    (hp : [p',q',r'].Perm [p,q,r]) :
    ((sourceRawRows g z p' q' r').map TerminalFixedWeightedKey.normRow).Perm
      (H ++ starRows p q r) := by
  rw [sourceRawRows_norm g vg z p' q' r']
  exact hout.append (permutation p q r p' q' r' hp).1

/-- Construct the actual source-sorted degree-three star execution/admission,
including all neighbor/weight orders and the earned target weighted isomorphism.
-/
theorem realize_execution {g h : Data} (f : Intrinsic g h)
    (H : List Row) (u v w z : String) (a b c : ℚ)
    (hd : f.rows.Perm (H ++ [TriangleStarProgram.row u z a,
      TriangleStarProgram.row v z b,TriangleStarProgram.row w z c]))
    (hamb : Avoid H z) (hnt : NoTerminal f.mapping z)
    (hports : u ≠ v ∧ u ≠ w ∧ v ≠ w) (hpos : 0 < a ∧ 0 < b ∧ 0 < c)
    (hbranch : 0 < (a+b-c)/2 ∧ 0 < (a+c-b)/2 ∧ 0 < (b+c-a)/2)
    (hf : f.frame = Frame.star H u v w z a b c hd hamb hnt hports hpos hbranch) :
    ∃ (p q r : String × ℚ) (k : Data),
      ((GraphAcceptance.incident g z).map (fun e => (GraphAcceptance.other z e,e.weight))).mergeSort
        (fun s t => decide (s.1 ≤ t.1)) = [p,q,r] ∧
      [p,q,r].Perm [(u,a),(v,b),(w,c)] ∧ (0 < p.2 ∧ 0 < q.2 ∧ 0 < r.2) ∧
      starBranch p q r ∧ (GraphAcceptance.nodes g).contains z = true ∧
      GraphAcceptance.nonterminalB g z = true ∧
      GraphAcceptance.starAction? g z = some k ∧ execute? g (.star z) = some k ∧
      admitB g (.star z) k = true ∧ Nonempty (Primitive g k) ∧
      Nonempty (TerminalFixedWeightedKey.WeightedIso k h) := by
  let vg : GraphAcceptance.Valid g := f.structural.1
  have hL : ∀ e ∈ [TriangleStarProgram.row u z a,TriangleStarProgram.row v z b,
      TriangleStarProgram.row w z c], e.left = z ∨ e.right = z := by
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with he | he | he
    · rw [he]
      exact (TriangleStarProgram.row_endpoints u z z a).mpr (Or.inr rfl)
    · rw [he]
      exact (TriangleStarProgram.row_endpoints v z z b).mpr (Or.inr rfl)
    · rw [he]
      exact (TriangleStarProgram.row_endpoints w z z c).mpr (Or.inr rfl)
  obtain ⟨hout,hin⟩ := filtered_decomposition g f.rows H _ f.rows_present hd z hamb hL
  have member (x : String) (q : ℚ) (hx : TriangleStarProgram.row x z q ∈
      [TriangleStarProgram.row u z a,TriangleStarProgram.row v z b,TriangleStarProgram.row w z c]) :
      TriangleStarProgram.row x z q ∈ g.weighted_edges :=
    f.rows_present.subset (hd.symm.subset (List.mem_append_right _ hx))
  have ne_center (x : String) (q : ℚ) (hx : TriangleStarProgram.row x z q ∈
      [TriangleStarProgram.row u z a,TriangleStarProgram.row v z b,TriangleStarProgram.row w z c]) :
      x ≠ z := by
    have hlt : min x z < max x z := vg.2.2.1 _ (member x q hx)
    exact min_lt_max.mp hlt
  let ns := ((GraphAcceptance.incident g z).map (fun e => (GraphAcceptance.other z e,e.weight))).mergeSort
    (fun s t => decide (s.1 ≤ t.1))
  have hns : ns.Perm [(u,a),(v,b),(w,c)] := by
    have hm := hin.map (fun e : Row => (GraphAcceptance.other z e,e.weight))
    apply (List.mergeSort_perm _ _).trans
    simpa only [List.map_cons,List.map_nil,row_weight,
      other_row u z a (ne_center u a (by simp)),
      other_row v z b (ne_center v b (by simp)),
      other_row w z c (ne_center w c (by simp))] using hm
  obtain ⟨p,q,r,he⟩ := triple_shape ns (by simpa using hns.length_eq)
  have hpqr : [p,q,r].Perm [(u,a),(v,b),(w,c)] := by
    rw [← he]
    exact hns
  have hs := permutation (u,a) (v,b) (w,c) p q r hpqr
  have hbr : starBranch p q r := hs.2.mpr hbranch
  have pos (s : String × ℚ) (hm : s ∈ [p,q,r]) : 0 < s.2 := by
    have hm' := hpqr.subset hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm'
    rcases hm' with hs | hs | hs
    · rw [hs]
      exact hpos.1
    · rw [hs]
      exact hpos.2.1
    · rw [hs]
      exact hpos.2.2
  have hpositive : 0 < p.2 ∧ 0 < q.2 ∧ 0 < r.2 :=
    ⟨pos p (by simp),pos q (by simp),pos r (by simp)⟩
  have hraw : ((sourceRawRows g z p q r).map TerminalFixedWeightedKey.normRow).Perm
      f.frame.outputRows := by
    rw [hf]
    change ((sourceRawRows g z p q r).map TerminalFixedWeightedKey.normRow).Perm
      (H ++ starRows (u,a) (v,b) (w,c))
    exact sourceRawRows_perm g vg H z (u,a) (v,b) (w,c) p q r hout hpqr
  have hmap : g.boundary_nodes.Perm f.frame.outputMapping := by
    rw [hf]
    exact f.terminals_present.symm
  obtain ⟨k,hbuild,⟨j⟩⟩ := f.match_constructor "_y_delta"
    (sourceRawRows g z p q r) g.boundary_nodes hraw hmap
  have hzS : z ∈ support g :=
    (presented_port_support g g.weighted_edges (List.Perm.refl _) u z a
      (member u a (by simp))).2
  have hznode := node_true g z hzS
  have hznt := noTerminal_present g f.mapping f.terminals_present z hnt
  have hp : Pattern g k (.star z) := by
    refine ⟨hznode,hznt,p.1,p.2,q.1,q.2,r.1,r.2,?_,hbr.1,hbr.2.1,hbr.2.2,?_⟩
    · exact he
    · exact hbuild
  have hchoice : historicalShape (.star z) ∈ GraphAcceptance.potentialMoves g :=
    GraphAcceptance.star_choice g z ((GraphAcceptance.mem_nodes g z).mpr hzS)
  let action : Primitive g k := primitiveOfMatchedPattern f (.star z) hchoice hp j
  have hexecuted : execute? g (.star z) = some k := (execute_iff_pattern g k (.star z)).mpr hp
  have hactual : GraphAcceptance.starAction? g z = some k := hexecuted
  have hadmitted : admitB g (.star z) k = true := by
    change admitB g action.move k = true
    exact action.admission
  exact ⟨p,q,r,k,he,hpqr,hpositive,hbr,hznode,hznt,hactual,hexecuted,hadmitted,⟨action⟩,⟨j⟩⟩

theorem realize {g h : Data} (f : Intrinsic g h)
    (H : List Row) (u v w z : String) (a b c : ℚ)
    (hd : f.rows.Perm (H ++ [TriangleStarProgram.row u z a,
      TriangleStarProgram.row v z b,TriangleStarProgram.row w z c]))
    (hamb : Avoid H z) (hnt : NoTerminal f.mapping z)
    (hports : u ≠ v ∧ u ≠ w ∧ v ≠ w) (hpos : 0 < a ∧ 0 < b ∧ 0 < c)
    (hbranch : 0 < (a+b-c)/2 ∧ 0 < (a+c-b)/2 ∧ 0 < (b+c-a)/2)
    (hf : f.frame = Frame.star H u v w z a b c hd hamb hnt hports hpos hbranch) :
    ∃ k, Nonempty (Primitive g k) ∧ Nonempty (TerminalFixedWeightedKey.WeightedIso k h) := by
  obtain ⟨p,q,r,k,he,hperm,hpositive,hbr,hznode,hznt,hactual,hexecuted,hadmitted,hb,hj⟩ :=
    realize_execution f H u v w z a b c hd hamb hnt hports hpos hbranch hf
  exact ⟨k,hb,hj⟩

end StarRealization021

/-- Reverse source dictionary. Every concrete intrinsic fresh frame has a
sorted fresh-executor proposal on the SAME chosen legal input. Its actual
target is structurally weighted-isomorphic to the original frame target.
Name/family bookkeeping need not be equal. All six cases are included. -/
theorem intrinsic_to_primitive {g h : Data} (f : Intrinsic g h) :
    ∃ k, Nonempty (Primitive g k) ∧ Nonempty (TerminalFixedWeightedKey.WeightedIso k h) := by
  let vg := f.structural.1
  cases hf : f.frame with
  | series H u z v a b hd hamb hnt huv huz hvz hpos =>
    have hlegs : ∀ r ∈ [TriangleStarProgram.row u z a,TriangleStarProgram.row z v b], r.left = z ∨ r.right = z := by
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl
      · exact (TriangleStarProgram.row_endpoints u z z a).mpr (Or.inr rfl)
      · exact (TriangleStarProgram.row_endpoints z v z b).mpr (Or.inl rfl)
    obtain ⟨hout,hin⟩ := filtered_decomposition g f.rows H _ f.rows_present hd z hamb hlegs
    obtain ⟨r,s,his⟩ := pair_shape (GraphAcceptance.incident g z) (by simpa using hin.length_eq)
    have hpair := pair_perm_cases (his ▸ hin)
    have hzS : z ∈ support g := (presented_port_support g f.rows f.rows_present u z a
      (hd.symm.subset (by simp))).2
    let raw := GraphAcceptance.outside g z ++
      [(⟨GraphAcceptance.other z r,GraphAcceptance.other z s,min r.weight s.weight⟩ : Row)]
    have hraw : (raw.map TerminalFixedWeightedKey.normRow).Perm f.frame.outputRows := by
      rw [hf]
      change (raw.map TerminalFixedWeightedKey.normRow).Perm (H ++ [TriangleStarProgram.row u v (min a b)])
      rw [List.map_append,List.map_cons,List.map_nil,norm_rows_of_subset g vg _ (outside_subset g z)]
      apply List.Perm.append hout
      apply List.Perm.of_eq
      rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simp only [other_row u z a huz,other_row' z v b hvz,row_weight]
        rfl
      · simp only [other_row u z a huz,other_row' z v b hvz,row_weight]
        change [TriangleStarProgram.row v u (min b a)] = [TriangleStarProgram.row u v (min a b)]
        rw [min_comm b a,row_comm v u (min a b)]
    have hmap : g.boundary_nodes.Perm f.frame.outputMapping := by simpa only [hf,Frame.outputMapping] using f.terminals_present.symm
    obtain ⟨k,hb,⟨j⟩⟩ := f.match_constructor ("_series_" ++ z) raw g.boundary_nodes hraw hmap
    have hp : Pattern g k (.series z) := ⟨node_true g z hzS,noTerminal_present g f.mapping f.terminals_present z hnt,r,s,his,hb⟩
    exact ⟨k,⟨primitiveOfMatchedPattern f (.series z)
      (GraphAcceptance.series_choice g z ((GraphAcceptance.mem_nodes g z).mpr hzS)) hp j⟩,⟨j⟩⟩
  | module H M u v d hu hout =>
    obtain ⟨U,V,hgate⟩ := pair_shape (GraphAcceptance.moduleGateways g M) (by simpa using d.gateways.length_eq)
    have hpair := pair_perm_cases (hgate ▸ d.gateways)
    have hval : GraphAcceptance.moduleMinimum g M U V = GraphAcceptance.moduleMinimum g M u v := by
      rcases hpair with ⟨hU,hV⟩ | ⟨hU,hV⟩
      · rw [hU,hV]
      · simpa only [hU,hV] using (module_ports_swap g M u v d).1.symm
    have huniq : GraphAcceptance.moduleUniqueB g M U V = true := by
      rcases hpair with ⟨hU,hV⟩ | ⟨hU,hV⟩
      · simpa only [hU,hV] using hu
      · simpa only [hU,hV] using (module_ports_swap g M u v d).2.mp hu
    have hrow : TriangleStarProgram.row U V (GraphAcceptance.moduleMinimum g M U V) =
        TriangleStarProgram.row u v (GraphAcceptance.moduleMinimum g M u v) := by
      rw [hval]
      rcases hpair with ⟨hU,hV⟩ | ⟨hU,hV⟩
      · rw [hU,hV]
      · simpa only [hU,hV] using row_comm v u (GraphAcceptance.moduleMinimum g M u v)
    let outside := g.weighted_edges.filter (fun r => !M.contains r.left && !M.contains r.right)
    let raw := outside ++ [(⟨U,V,GraphAcceptance.moduleMinimum g M U V⟩ : Row)]
    have hraw : (raw.map TerminalFixedWeightedKey.normRow).Perm f.frame.outputRows := by
      rw [hf]
      change (raw.map TerminalFixedWeightedKey.normRow).Perm (H ++ [TriangleStarProgram.row u v (GraphAcceptance.moduleMinimum g M u v)])
      rw [List.map_append,List.map_cons,List.map_nil,norm_rows_of_subset g vg outside (fun r hr => (List.mem_filter.mp hr).1)]
      apply List.Perm.append (hout.trans (f.rows_present.filter _)).symm
      exact List.Perm.of_eq (congrArg (fun r : Row => [r]) hrow)
    have hmap : g.boundary_nodes.Perm f.frame.outputMapping := by simpa only [hf,Frame.outputMapping] using f.terminals_present.symm
    obtain ⟨k,hb,⟨j⟩⟩ := f.match_constructor "_two_terminal" raw g.boundary_nodes hraw hmap
    have hdec : k.weighted_edges.length < g.weighted_edges.length := by
      have hd' := f.decrease
      rw [hf] at hd'
      simpa only [Frame.edgeDecrease,iso_edge_count j] using hd'
    have hp : Pattern g k (.module M) := ⟨(GraphAcceptance.subsets_mem _ _).mpr d.sublist,d.nonempty,d.internal,
      U,V,hgate,huniq,hb,hdec⟩
    exact ⟨k,⟨primitiveOfMatchedPattern f (.module M) (GraphAcceptance.module_choice g M d.sublist d.nonempty) hp j⟩,⟨j⟩⟩
  | zeroColumn u v z q hedge huv hq hz hagree =>
    let r := TriangleStarProgram.row u v q
    obtain ⟨ix,hix⟩ := member_index g.weighted_edges r (f.rows_present.subset hedge)
    have hzero : GraphAcceptance.zeroColumnB g r = true := by
      apply (zeroColumnB_iff g r).mpr
      intro R hR
      change GraphAcceptance.bits g R (GraphAcceptance.selected g R) (min u v) =
        GraphAcceptance.bits g R (GraphAcceptance.selected g R) (max u v)
      rcases le_total u v with he | he
      · simpa only [min_eq_left he,max_eq_right he] using hagree R hR
      · simpa only [min_eq_right he,max_eq_left he] using (hagree R hR).symm
    have hraw : ((mergeRows g r.left r.right z).map TerminalFixedWeightedKey.normRow).Perm f.frame.outputRows := by
      rw [hf,← quotientRows_as_norm_merge]
      change (quotientRows g.weighted_edges (min u v) (max u v) z).Perm (quotientRows f.rows u v z)
      rw [quotientRows_minmax]
      exact (quotientRows_perm f.rows_present u v z).symm
    have hmap : (mergeTerminals g r.left r.right z).Perm f.frame.outputMapping := by
      rw [hf]
      have hp := f.terminals_present.symm.map (fun p : String × String => (p.1,mergeAt u v z p.2))
      change (g.boundary_nodes.map (fun p => (p.1,mergeAt (min u v) (max u v) z p.2))).Perm
        (f.mapping.map (fun p => (p.1,mergeAt u v z p.2)))
      simpa only [mergeAt_minmax] using hp
    obtain ⟨k,hb,⟨j⟩⟩ := f.match_constructor (mergeSuffix g r) (mergeRows g r.left r.right z)
      (mergeTerminals g r.left r.right z) hraw hmap
    have hp : Pattern g k (.zeroColumn ix.val z) := ⟨r,hix,hzero,hz,hb⟩
    exact ⟨k,⟨primitiveOfMatchedPattern f (.zeroColumn ix.val z) (GraphAcceptance.zero_column_choice g ix.val ix.isLt) hp j⟩,⟨j⟩⟩
  | inseparable u v z hu hv huv hn hz hagree =>
    let U := min u v
    let V := max u v
    have hnt (x : String) (hx : NoTerminal f.mapping x) : x ∉ GraphAcceptance.terminalNodes g := by
      have hh := noTerminal_present g f.mapping f.terminals_present x hx
      change (!((GraphAcceptance.terminalNodes g).contains x)) = true at hh
      simpa only [Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not] using hh
    have hb : GraphAcceptance.inseparableB g U V = true := by
      apply (inseparableB_iff g U V).mpr
      rcases le_total u v with he | he
      · simpa only [U,V,min_eq_left he,max_eq_right he] using
          (show u < v ∧ _ from ⟨lt_of_le_of_ne he huv,hu,hv,hnt u hn.1,hnt v hn.2,hagree⟩)
      · have hs : SignatureAgree g v u := fun R hR => (hagree R hR).symm
        simpa only [U,V,min_eq_right he,max_eq_left he] using
          (show v < u ∧ _ from ⟨lt_of_le_of_ne he huv.symm,hv,hu,hnt v hn.2,hnt u hn.1,hs⟩)
    have hraw : ((mergeRows g U V z).map TerminalFixedWeightedKey.normRow).Perm f.frame.outputRows := by
      rw [hf,← quotientRows_as_norm_merge,quotientRows_minmax]
      exact (quotientRows_perm f.rows_present u v z).symm
    have hmap : (mergeTerminals g U V z).Perm f.frame.outputMapping := by
      rw [hf]
      change (g.boundary_nodes.map (fun p => (p.1,mergeAt (min u v) (max u v) z p.2))).Perm
        (f.mapping.map (fun p => (p.1,mergeAt u v z p.2)))
      simpa only [mergeAt_minmax] using
        f.terminals_present.symm.map (fun p : String × String => (p.1,mergeAt u v z p.2))
    obtain ⟨k,hbuild,⟨j⟩⟩ := f.match_constructor "_inseparable" (mergeRows g U V z) (mergeTerminals g U V z) hraw hmap
    have hUV := (inseparableB_iff g U V).mp hb
    have hsub : [U,V] <+ GraphAcceptance.nodes g := sorted_members_sublist g [U,V]
      (by simp [hUV.1.ne]) (by
        refine List.Pairwise.cons ?_ (List.pairwise_singleton _ _)
        intro x hx
        have he : x = V := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hx
        subst x
        exact hUV.1.le)
      (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx; rcases hx with rfl | rfl; exact hUV.2.1; exact hUV.2.2.1)
    have hp : Pattern g k (.inseparable U V z) := ⟨hb,hz,hbuild⟩
    exact ⟨k,⟨primitiveOfMatchedPattern f (.inseparable U V z) (GraphAcceptance.inseparable_choice g U V hsub) hp j⟩,⟨j⟩⟩
  | delta H u v w z a b c hd hports hpos hz =>
    exact DeltaRealization015.realize f H u v w z a b c hd hports hpos hz hf
  | star H u v w z a b c hd hamb hnt hports hpos hbranch =>
    exact StarRealization021.realize f H u v w z a b c hd hamb hnt hports hpos hbranch hf

/-- Spans retain a concrete admitted intrinsic fresh action. Their dictionary
to actual sorted fresh primitives at every representative is proved below. -/
structure Span (g h : Data) where
  source : Data
  target : Data
  sourceIso : TerminalFixedWeightedKey.WeightedIso g source
  action : Intrinsic source target
  targetIso : TerminalFixedWeightedKey.WeightedIso target h

namespace Span
variable {g h g' h' : Data}

def ofIntrinsic (f : Intrinsic g h) : Span g h :=
  ⟨g,h,TerminalFixedWeightedKey.WeightedIso.refl g,f,TerminalFixedWeightedKey.WeightedIso.refl h⟩

def transport (f : Span g h) (i : TerminalFixedWeightedKey.WeightedIso g' g)
    (j : TerminalFixedWeightedKey.WeightedIso h h') : Span g' h' :=
  ⟨f.source,f.target,i.trans f.sourceIso,f.action,f.targetIso.trans j⟩

theorem labels (f : Span g h) : g.boundaries = h.boundaries :=
  f.sourceIso.ordered_labels.trans (f.action.labels.trans f.targetIso.ordered_labels)

theorem native (f : Span g h) (R : List String) (hR : R <+ g.boundaries) :
    FreshEquivariantGenerators.native g R = FreshEquivariantGenerators.native h R := by
  calc
    _ = FreshEquivariantGenerators.native f.source R := (f.sourceIso.all_label_minCut R).symm
    _ = FreshEquivariantGenerators.native f.target R := f.action.native R (by simpa [f.sourceIso.ordered_labels] using hR)
    _ = _ := (f.targetIso.all_label_minCut R).symm

theorem unique (f : Span g h) : GraphAcceptance.uniqueB (GraphAcceptance.analyze g) = true ∧
    GraphAcceptance.uniqueB (GraphAcceptance.analyze h) = true :=
  ⟨f.sourceIso.uniqueB_iff.mpr f.action.unique.1,f.targetIso.uniqueB_iff.mp f.action.unique.2⟩

end Span

/-- Non-definitional representative coverage: every span has an actual
six-family intrinsic primitive on the chosen input g. Intrinsic.transport
earns it, instead of treating isomorphism saturation as that theorem. -/
theorem span_intrinsic_dictionary (g h : Data) (vg : GraphAcceptance.Valid g) : Nonempty (Span g h) ↔
    ∃ k, Nonempty (Intrinsic g k) ∧ Nonempty (TerminalFixedWeightedKey.WeightedIso k h) := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨k,f',⟨j⟩⟩ := f.action.transport f.sourceIso.symm vg
    exact ⟨k,⟨f'⟩,⟨j.symm.trans f.targetIso⟩⟩
  · rintro ⟨k,⟨f⟩,⟨j⟩⟩
    exact ⟨⟨g,k,TerminalFixedWeightedKey.WeightedIso.refl g,f,j⟩⟩

/-- The full repertoire dictionary, not definitional iso saturation:
every span is realized by one of the SIX actual fresh executor families at
the chosen legal input, with computed admission and output isomorphism. -/
theorem span_primitive_dictionary (g h : Data) (vg : GraphAcceptance.Valid g) : Nonempty (Span g h) ↔
    ∃ k, Nonempty (Primitive g k) ∧ Nonempty (TerminalFixedWeightedKey.WeightedIso k h) := by
  constructor
  · intro hs
    obtain ⟨h₀,⟨a⟩,⟨j⟩⟩ := (span_intrinsic_dictionary g h vg).mp hs
    obtain ⟨k,⟨b⟩,⟨i⟩⟩ := intrinsic_to_primitive a
    exact ⟨k,⟨b⟩,⟨i.trans j⟩⟩
  · rintro ⟨k,⟨a⟩,⟨j⟩⟩
    obtain ⟨b⟩ := primitive_to_intrinsic a
    exact ⟨⟨g,k,TerminalFixedWeightedKey.WeightedIso.refl g,b,j⟩⟩

theorem primitive_at_every_representative {g g' h : Data} (a : Primitive g h)
    (i : TerminalFixedWeightedKey.WeightedIso g g') (vg' : GraphAcceptance.Valid g') :
    ∃ k, Nonempty (Primitive g' k) ∧ Nonempty (TerminalFixedWeightedKey.WeightedIso h k) := by
  obtain ⟨f⟩ := primitive_to_intrinsic a
  obtain ⟨h₀,b,⟨j⟩⟩ := f.transport i vg'
  obtain ⟨k,⟨c⟩,⟨l⟩⟩ := intrinsic_to_primitive b
  exact ⟨k,⟨c⟩,⟨j.trans l.symm⟩⟩

theorem decoded_fresh_return (raw : Lean.Json) (g h : Data) (m : Move)
    (hg : SourceGraphDecoding.graph? raw = some g) (ha : admitB g m h = true) :
    SourceGraphDecoding.GraphDenotes raw g ∧ Nonempty (Intrinsic g h) ∧
      ∀ R, R <+ g.boundaries → native g R = native h R := by
  let a := Primitive.ofAdmission m ha
  obtain ⟨f⟩ := primitive_to_intrinsic a
  exact ⟨SourceGraphDecoding.graph_sound hg,⟨f⟩,f.native⟩

/-- The full original inverse relation is the actual converse of a forward
fresh-family span. It has no finite inverse-search implementation claim. -/
abbrev Inverse (g h : Data) := Span h g
theorem inverse_iff_converse (g h : Data) : Nonempty (Inverse g h) ↔ Nonempty (Span h g) := Iff.rfl

abbrev Object (labels : List String) := TerminalFixedWeightedKey.Legal labels
abbrev Forward {labels : List String} (P Q : Object labels) := Span P.val Q.val
abbrev Step {labels : List String} (P Q : Object labels) := Forward P Q ⊕ Forward Q P

instance (labels : List String) : Quiver (Object labels) where Hom := Step
instance (labels : List String) : Quiver.HasInvolutiveReverse (Object labels) where
  toHasReverse := ⟨fun e => e.swap⟩
  inv' := by
    intro a b e
    change Step a b at e
    cases e <;> rfl

abbrev Word {labels : List String} (P Q : Object labels) := Quiver.Path P Q

instance (labels : List String) : CategoryTheory.Category.{0} (Object labels) where
  Hom := Word
  id _ := Quiver.Path.nil
  comp := Quiver.Path.comp
  id_comp := by intros; exact Quiver.Path.nil_comp _
  comp_id := by intros; exact Quiver.Path.comp_nil _
  assoc := by intros; exact Quiver.Path.comp_assoc _ _ _

def reverseWord {labels : List String} {P Q : Object labels} (w : Word P Q) : Word Q P := w.reverse
theorem reverseWord_reverse {labels : List String} {P Q : Object labels} (w : Word P Q) :
    reverseWord (reverseWord w) = w := Quiver.Path.reverse_reverse w
theorem reverseWord_comp {labels : List String} {P Q R : Object labels} (u : Word P Q) (v : Word Q R) :
    reverseWord (u.comp v) = (reverseWord v).comp (reverseWord u) := Quiver.Path.reverse_comp u v

theorem word_native {labels : List String} {P Q : Object labels} (w : Word P Q)
    (R : List String) (hR : R <+ labels) : native P.val R = native Q.val R := by
  induction w with
  | nil => rfl
  | @cons P' Q' w e ih =>
    apply ih.trans
    change Step P' Q' at e
    cases e with
    | inl f => exact f.native R (by simpa [P'.property.1] using hR)
    | inr f => exact (f.native R (by simpa [Q'.property.1] using hR)).symm

theorem object_unique_region {labels : List String} (P : Object labels) (R : List String)
    (hR : R ∈ GraphAcceptance.regions P.val) :
    ∃! s : Cut (boundary P.val) (GraphAcceptance.region P.val R),
      DeltaStar.IsMinimum (graph P.val) (capacity P.val) s :=
  (GraphAcceptance.uniqueB_iff P.val).mp P.property.2.2 R hR

theorem representative_coverage {labels : List String} {P Q P' Q' : Object labels}
    (f : Forward P Q) (hP : TerminalFixedWeightedKey.canonicalKey P'.val = TerminalFixedWeightedKey.canonicalKey P.val)
    (hQ : TerminalFixedWeightedKey.canonicalKey Q.val = TerminalFixedWeightedKey.canonicalKey Q'.val) :
    Nonempty (Forward P' Q') := by
  obtain ⟨i⟩ := (TerminalFixedWeightedKey.canonicalKey_eq_iff _ _
    ((GraphAcceptance.structuralB_iff _).mp P'.property.2.1).1
    ((GraphAcceptance.structuralB_iff _).mp P.property.2.1).1).mp hP
  obtain ⟨j⟩ := (TerminalFixedWeightedKey.canonicalKey_eq_iff _ _
    ((GraphAcceptance.structuralB_iff _).mp Q.property.2.1).1
    ((GraphAcceptance.structuralB_iff _).mp Q'.property.2.1).1).mp hQ
  exact ⟨f.transport i j⟩

theorem word_all_native_regions {labels : List String} {P Q : Object labels} (w : Word P Q)
    (A : Finset (Vertex P.val)) (hA : A ⊆ boundary P.val) :
    ∃ R, R <+ labels ∧ GraphAcceptance.region P.val R = A ∧
      CutGraph.minCut (graph P.val) (boundary P.val) A (capacity P.val) = native Q.val R := by
  obtain ⟨R,hR,he⟩ := GraphAcceptance.region_surjective P.val
    ((GraphAcceptance.structuralB_iff _).mp P.property.2.1).1 A hA
  have hR' : R <+ labels := by simpa only [P.property.1] using hR
  exact ⟨R,hR',he,he ▸ word_native w R hR'⟩

theorem object_unique_vertices {labels : List String} (P : Object labels)
    (A : Finset (Vertex P.val)) (hA : A ⊆ boundary P.val) (h0 : A ≠ ∅) (hf : A ≠ boundary P.val) :
    ∃! s : Cut (boundary P.val) A, DeltaStar.IsMinimum (graph P.val) (capacity P.val) s := by
  have vP := (GraphAcceptance.structuralB_iff _).mp P.property.2.1
  obtain ⟨R,hR,he⟩ := GraphAcceptance.region_surjective P.val vP.1 A hA
  have hn : R ≠ [] := by intro hr; rw [hr,GraphAcceptance.region_nil] at he; exact h0 he.symm
  have ht : R ≠ P.val.boundaries := by
    intro hr; rw [hr,GraphAcceptance.region_full P.val vP.1] at he; exact hf he.symm
  exact he ▸ object_unique_region P R ((GraphAcceptance.mem_regions P.val R).mpr ⟨hR,hn,ht⟩)

/-! The key quotient category has explicit representative/action witnesses in
each edge. Primitive coverage below is EARNED by Intrinsic.transport, not a
definition saying that iso saturation already is mathematical coverage. -/
abbrev Class (labels : List String) := TerminalFixedWeightedKey.KeyQuotient labels
def classOf {labels : List String} (P : Object labels) : Class labels := Quotient.mk _ P

structure ClassForward {labels : List String} (C D : Class labels) where
  source : Object labels
  target : Object labels
  source_class : classOf source = C
  target_class : classOf target = D
  action : Forward source target

abbrev ClassInverse {labels : List String} (C D : Class labels) := ClassForward D C
abbrev ClassStep {labels : List String} (C D : Class labels) := ClassForward C D ⊕ ClassForward D C

instance classQuiver (labels : List String) : Quiver (Class labels) where Hom := ClassStep
instance classReverse (labels : List String) : Quiver.HasInvolutiveReverse (Class labels) where
  toHasReverse := ⟨fun e => e.swap⟩
  inv' := by
    intro a b e
    change ClassStep a b at e
    cases e <;> rfl
abbrev ClassWord {labels : List String} (C D : Class labels) := Quiver.Path C D

instance classCategory (labels : List String) : CategoryTheory.Category.{0} (Class labels) where
  Hom := ClassWord
  id _ := Quiver.Path.nil
  comp := Quiver.Path.comp
  id_comp := by intros; exact Quiver.Path.nil_comp _
  comp_id := by intros; exact Quiver.Path.comp_nil _
  assoc := by intros; exact Quiver.Path.comp_assoc _ _ _

theorem ClassForward.native {labels : List String} {C D : Class labels} (f : ClassForward C D)
    (R : List String) (hR : R <+ labels) :
    TerminalFixedWeightedKey.quotientNative labels R C = TerminalFixedWeightedKey.quotientNative labels R D := by
  calc
    _ = TerminalFixedWeightedKey.quotientNative labels R (classOf f.source) :=
      congrArg (TerminalFixedWeightedKey.quotientNative labels R) f.source_class.symm
    _ = TerminalFixedWeightedKey.quotientNative labels R (classOf f.target) :=
      f.action.native R (by simpa only [f.source.property.1] using hR)
    _ = _ := congrArg (TerminalFixedWeightedKey.quotientNative labels R) f.target_class

/-- Every chosen legal representative of a key-class forward arrow supports
an actual six-family intrinsic primitive; the constructed target represents
the given target class. No preserving/minCut/unique theorem is a field. -/
theorem ClassForward.actual_at {labels : List String} {C D : Class labels} (f : ClassForward C D)
    (P : Object labels) (hP : classOf P = C) :
    ∃ Q : Object labels, classOf Q = D ∧ Nonempty (Intrinsic P.val Q.val) := by
  have hclass : classOf P = classOf f.source := hP.trans f.source_class.symm
  have hk : TerminalFixedWeightedKey.canonicalKey P.val = TerminalFixedWeightedKey.canonicalKey f.source.val :=
    Quotient.eq.mp hclass
  obtain ⟨i⟩ := (TerminalFixedWeightedKey.canonicalKey_eq_iff _ _
    ((GraphAcceptance.structuralB_iff _).mp P.property.2.1).1
    ((GraphAcceptance.structuralB_iff _).mp f.source.property.2.1).1).mp hk
  let sp := f.action.transport i (TerminalFixedWeightedKey.WeightedIso.refl f.target.val)
  obtain ⟨k,⟨a⟩,⟨j⟩⟩ := (span_intrinsic_dictionary P.val f.target.val
    ((GraphAcceptance.structuralB_iff _).mp P.property.2.1)).mp ⟨sp⟩
  let Q : Object labels := ⟨k,⟨a.labels.symm.trans P.property.1,
    (GraphAcceptance.structuralB_iff k).mpr a.structural.2,a.unique.2⟩⟩
  have hQ : classOf Q = classOf f.target := Quotient.sound
    (j.canonicalKey_eq a.structural.2.1 ((GraphAcceptance.structuralB_iff _).mp f.target.property.2.1).1)
  exact ⟨Q,hQ.trans f.target_class,⟨a⟩⟩

/-- Exact program-level quotient return: actual Move, execute equation and
computed fresh-admission equation on EVERY chosen legal representative.
The original ordered labels and full decoded carrier are retained. -/
theorem ClassForward.program_at {labels : List String} {C D : Class labels} (f : ClassForward C D)
    (P : Object labels) (hP : classOf P = C) :
    ∃ Q : Object labels, classOf Q = D ∧ ∃ a : Primitive P.val Q.val,
      execute? P.val a.move = some Q.val ∧ admitB P.val a.move Q.val = true := by
  obtain ⟨Q,hQ,⟨a⟩⟩ := f.actual_at P hP
  obtain ⟨k,⟨b⟩,⟨j⟩⟩ := intrinsic_to_primitive a
  let Q' : Object labels := ⟨k,⟨b.labels.symm.trans P.property.1,
    (GraphAcceptance.structuralB_iff k).mpr b.structural.2,b.unique.2⟩⟩
  have hk : classOf Q' = classOf Q := Quotient.sound
    (j.canonicalKey_eq b.structural.2.1 ((GraphAcceptance.structuralB_iff _).mp Q.property.2.1).1)
  exact ⟨Q',hk.trans hQ,b,b.executed,b.admission⟩

theorem classWord_native {labels : List String} {C D : Class labels} (w : ClassWord C D)
    (R : List String) (hR : R <+ labels) :
    TerminalFixedWeightedKey.quotientNative labels R C = TerminalFixedWeightedKey.quotientNative labels R D := by
  induction w with
  | nil => rfl
  | @cons C' D' w e ih =>
    apply ih.trans
    change ClassStep C' D' at e
    cases e with
    | inl f => exact f.native R hR
    | inr f => exact (f.native R hR).symm

def reverseClassWord {labels : List String} {C D : Class labels} (w : ClassWord C D) : ClassWord D C := w.reverse
theorem reverseClassWord_reverse {labels : List String} {C D : Class labels} (w : ClassWord C D) :
    reverseClassWord (reverseClassWord w) = w := Quiver.Path.reverse_reverse w
theorem reverseClassWord_comp {labels : List String} {C D E : Class labels} (u : ClassWord C D) (v : ClassWord D E) :
    reverseClassWord (u.comp v) = (reverseClassWord v).comp (reverseClassWord u) := Quiver.Path.reverse_comp u v

end
end SixBirdsQGGR.Moves.FreshEquivariantGenerators
