import SixBirdsQGGR.Moves.RuleBaseDecoder

/-!
P4425 SOURCE ONLY. Explicit finite code-local rule checks. Frozen P4406/P4418
are preserved. No source-word existence, real-solution iff or admission law is
a validity field. Soundness is proved below only at the stated component scopes;
full fresh-word/decision soundness must not be inferred from the name RuleValid.
-/
noncomputable section
open scoped BigOperators Classical List
namespace SixBirdsQGGR.Moves.RuleCodeValidation
open SixBirdsQGGR SourceGraphDecoding TerminalFixedWeightedKey
open AffineWordCells ConcreteAffineMoves ModuleUniqueBranches FreshAffineSchema
open TerminalIsoCells TemplateSizeCaps FixedInverseTemplates
open FiniteSymbolicWordCensus SymbolicBaseCell RuleBaseDecoder

abbrev Pair (A : ℕ) := Fin A × Fin A
abbrev InputRow (A E : ℕ) := Fin A × Fin A × Fin E
abbrev OutputRow (A E : ℕ) := Fin A × Fin A × RowVector E
abbrev Bounds (K V E : ℕ) := Fin (K+1) × Fin (V+1) × Fin (E+1)
abbrev OrderTable (A : ℕ) := Fin A → Fin A → Bool

def clippedBounds (K V E d v e : ℕ) : Bounds K V E :=
  (⟨min d K,by omega⟩,⟨min v V,by omega⟩,⟨min e E,by omega⟩)

theorem clipped_depth_iff {K d n : ℕ} (hn : n ≤ K) : n ≤ min d K ↔ n ≤ d := by omega
theorem clipped_vertex_iff {V v n : ℕ} (hn : n ≤ V) : n ≤ min v V ↔ n ≤ v := by omega
theorem clipped_edge_iff {E e n : ℕ} (hn : n ≤ E) : n ≤ min e E ↔ n ≤ e := by omega

/-- Active-only strict total order. Enum indices are NOT assumed to be ordered
like original String names. Inactive rows/columns are required false. -/
def OrderValid {A : ℕ} (active : Finset (Fin A)) (lt : OrderTable A) : Prop :=
  (∀ a, lt a a = false) ∧
  (∀ a b, lt a b = true → a ∈ active ∧ b ∈ active) ∧
  (∀ a ∈ active, ∀ b ∈ active, a ≠ b → (lt a b = true ∨ lt b a = true)) ∧
  (∀ a b, lt a b = true → lt b a = false) ∧
  ∀ a b c, lt a b = true → lt b c = true → lt a c = true

def normalizePair {A : ℕ} (lt : OrderTable A) (p : Pair A) : Pair A :=
  if lt p.2 p.1 then (p.2,p.1) else p
def pairLE {A : ℕ} (lt : OrderTable A) (p q : Pair A) : Bool :=
  lt p.1 q.1 || (p.1 == q.1 && (lt p.2 q.2 || p.2 == q.2))
def unordered {A : ℕ} (p q : Pair A) : Bool :=
  (p.1 == q.1 && p.2 == q.2) || (p.1 == q.2 && p.2 == q.1)

def unit {E : ℕ} (i : Fin E) : RowVector E := unitRow i
def zero {E : ℕ} : RowVector E := fun _ => 0
def rowEndpoints {A E : ℕ} (r : InputRow A E) : Pair A := (r.1,r.2.1)
def retainedRow {A E : ℕ} (r : InputRow A E) : OutputRow A E := (r.1,r.2.1,unit r.2.2)
def other {A E : ℕ} (z : Fin A) (r : InputRow A E) := if r.1 = z then r.2.1 else r.1
def incident {A E : ℕ} (z : Fin A) (r : InputRow A E) := r.1 == z || r.2.1 == z

def moduleVector {A E : ℕ} (L : List (InputRow A E)) (M : List (Fin A)) (v : Fin A)
    (U : List (Fin A)) : RowVector E := fun k =>
  if L.any (fun r => r.2.2 == k &&
      (M.contains r.1 || M.contains r.2.1) &&
      decide ((r.1 == v || U.contains r.1) ≠ (r.2.1 == v || U.contains r.2.1))) then 1 else 0

def merge {A : ℕ} (u v z x : Fin A) := if x = u ∨ x = v then z else x

def contractRows {A E : ℕ} (L : List (InputRow A E)) (u v z : Fin A) : List (OutputRow A E) :=
  (L.map (fun r => (merge u v z r.1,merge u v z r.2.1,unit r.2.2))).filter (fun r => r.1 != r.2.1)

/-- A finite recomputation result, not desired laws. The generated arithmetic
rows are compared extensionally over Fin E BEFORE evaluating capacities. -/
structure Compiled (A E : ℕ) where
  rows : List (OutputRow A E)
  weak : List (RowVector E)
  strict : List (RowVector E)
  family : Fin 6

def lookup {A E : ℕ} (L : List (InputRow A E)) (i : Fin E) : Option (InputRow A E) :=
  L.find? (fun r => r.2.2 == i)

/-- All SIX actual arithmetic rules, on finite local names and occurrence
indices. No original graph, nominal capacity, or source law is consulted. -/
def compile {V E : ℕ} (L : List (InputRow (V+4) E)) (S : SchemaCode V E) : Option (Compiled (V+4) E) := do
  let names := S.2.1.list
  let edges := S.2.2.1.list
  let M := S.2.2.2.2.1.list
  match S.1.val,names,edges with
  | 0,[z],[a,b] =>
    let ra ← lookup L a
    let rb ← lookup L b
    let chosen := if S.2.2.2.1 then b else a
    let competitor := if S.2.2.2.1 then a else b
    pure ⟨(L.filter (fun r => !incident z r)).map retainedRow ++
      [(other z ra,other z rb,unit chosen)],
      [subRow (unit chosen) (unit competitor)],[],0⟩
  | 1,[u,v],[] =>
    let assignments := M.sublists
    let U ← assignments[S.2.2.2.2.2.val]?
    let selected := moduleVector L M v U
    let others := ((List.finRange assignments.length).filter
      (fun j => j.val != S.2.2.2.2.2.val)).map
      (fun j => subRow selected (moduleVector L M v (assignments.get j)))
    pure ⟨(L.filter (fun r => !M.contains r.1 && !M.contains r.2.1)).map retainedRow ++ [(u,v,selected)],[],others,1⟩
  | 2,[z],[a] =>
    let ra ← lookup L a
    pure ⟨contractRows L ra.1 ra.2.1 z,[zero],[],2⟩
  | 3,[u,v,z],[] => pure ⟨contractRows L u v z,[zero],[],3⟩
  | 4,[u,v,w,z],[a,b,c] =>
    pure ⟨(L.filter (fun r => !(unordered (rowEndpoints r) (u,v) ||
      unordered (rowEndpoints r) (u,w) || unordered (rowEndpoints r) (v,w)))).map retainedRow ++
      [(u,z,addRow (unit a) (unit b)),(v,z,addRow (unit a) (unit c)),(w,z,addRow (unit b) (unit c))],
      [zero],[],4⟩
  | 5,[z,u,v,w],[a,b,c] =>
    let ab := halfRow (unit a) (unit b) (unit c)
    let ac := halfRow (unit a) (unit c) (unit b)
    let bc := halfRow (unit b) (unit c) (unit a)
    pure ⟨(L.filter (fun r => !incident z r)).map retainedRow ++ [(u,v,ab),(u,w,ac),(v,w,bc)],
      [],[fun k => -ab k,fun k => -ac k,fun k => -bc k],5⟩
  | _,_,_ => none

/-- Multiplicity is retained. Branch rows may be permuted because the source
Others enum need not be finRange-filter order; equality is of coefficient rows,
not equality of values at any nominal rational point. -/
def ArithmeticValid {labels : List String} {V E : ℕ}
    (L : List (InputRow (V+4) E)) (S : SchemaCode V E) (T : StepRule labels V E) : Prop :=
  match compile L S with
  | none => False
  | some R =>
    R.rows.length = T.1.1.val ∧
    (R.rows.map (fun r => r.2.2)) = List.ofFn (fun i k => (T.1.2 i k).val) ∧
    R.weak.Perm (List.ofFn (fun i k => (T.2.2.2.2.1.2.2.1 i k).val)) ∧
    R.strict.Perm (List.ofFn (fun i k => (T.2.2.2.2.1.2.2.2 i k).val))

def keys {A E : ℕ} (lt : OrderTable A) (rows : List (OutputRow A E)) : List (Pair A) :=
  ((rows.map (fun r => normalizePair lt (r.1,r.2.1))).dedup).mergeSort (pairLE lt)

def GroupingValid {labels : List String} {V E : ℕ} (lt : OrderTable (V+4))
    (R : Compiled (V+4) E) (T : StepRule labels V E) : Prop :=
  let ks := keys lt R.rows
  R.rows.length = T.1.1.val ∧ ks.length = T.2.1.val ∧
  ∀ i : Fin R.rows.length, ∀ a : Fin T.1.1.val, i.val = a.val →
    ∀ j : Fin ks.length, ∀ b : Fin T.2.1.val, j.val = b.val →
      (normalizePair lt ((R.rows.get i).1,(R.rows.get i).2.1) = ks.get j ↔ T.2.2.2.1 a = b)

/- Complete finite graph/cut validation below is independent of the local
arithmetic/compiler checks. It gives a proved real-model soundness component. -/
variable {labels : List String} {V E : ℕ}

def stageEdges (S : StageCode labels V E) : List (Pair V) := S.2.1.list
def stageTerms (S : StageCode labels V E) : List (Fin labels.length × Fin V) := S.2.2.list
def used (S : StageCode labels V E) : Finset (Fin V) :=
  ((stageEdges S).flatMap (fun p => [p.1,p.2]) ++ (stageTerms S).map Prod.snd).toFinset

def boundary (S : StageCode labels V E) : Finset (Fin V) :=
  ((stageTerms S).map Prod.snd).toFinset ∪ (Finset.univ \ used S)
def region (S : StageCode labels V E) (R : List String) : Finset (Fin V) :=
  ((stageTerms S).filter (fun p => R.contains (labels.get p.1))).map Prod.snd |>.toFinset

def graph (S : StageCode labels V E) : CutGraph.Graph (Fin V) (Fin S.2.1.1.val) where
  source := fun e => (S.2.1.2 e).1
  target := fun e => (S.2.1.2 e).2

def admissibleSides (S : StageCode labels V E) (R : List String) : Finset (Fin V → Bool) :=
  Finset.univ.filter (fun a => ∀ v ∈ boundary S, a v = decide (v ∈ region S R))

def CutValid (S : StageCode labels V E) (R : List String) (T : CutTable V E) : Prop :=
  (List.ofFn T.2.1).Nodup ∧
  (List.ofFn T.2.1).toFinset = admissibleSides S R ∧
  (∀ i e, T.2.2.1 i (liftIndex (Nat.le_of_lt_succ S.2.1.1.isLt) e) =
    decide (T.2.1 i ((S.2.1.2 e).1) ≠ T.2.1 i ((S.2.1.2 e).2))) ∧
  ∀ i e, S.2.1.1.val ≤ e.val → T.2.2.1 i e = false

def cutValidB (S : StageCode labels V E) (R : List String) (T : CutTable V E) : Bool := decide (CutValid S R T)
theorem cutValidB_iff (S : StageCode labels V E) (R : List String) (T : CutTable V E) :
    cutValidB S R T = true ↔ CutValid S R T := by simp only [cutValidB,decide_eq_true_eq]

def rowCut (S : StageCode labels V E) (R : List String) (T : CutTable V E)
    (h : CutValid S R T) (i : Fin T.1.val) : CutGraph.Cut (boundary S) (region S R) :=
  ⟨T.2.1 i,by
    have hm : T.2.1 i ∈ admissibleSides S R := by
      rw [← h.2.1]
      exact List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)
    exact (Finset.mem_filter.mp hm).2⟩

theorem rowCut_val (S : StageCode labels V E) (R : List String) (T : CutTable V E)
    (h : CutValid S R T) (i : Fin T.1.val) : (rowCut S R T h i).val = T.2.1 i := rfl

theorem rowCut_bijective (S : StageCode labels V E) (R : List String) (T : CutTable V E)
    (h : CutValid S R T) : Function.Bijective (rowCut S R T h) := by
  constructor
  · intro i j he
    apply (List.nodup_ofFn.mp h.1)
    exact congrArg Subtype.val he
  · intro t
    have hm : t.val ∈ admissibleSides S R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,t.property⟩
    rw [← h.2.1] at hm
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hm)
    exact ⟨i,Subtype.ext hi⟩

def cutEquiv (S : StageCode labels V E) (R : List String) (T : CutTable V E) (h : CutValid S R T) :
    Fin T.1.val ≃ CutGraph.Cut (boundary S) (region S R) :=
  Equiv.ofBijective (rowCut S R T h) (rowCut_bijective S R T h)

theorem cut_cost_sound (S : StageCode labels V E) (R : List String) (T : CutTable V E)
    (h : CutValid S R T) (i : Fin T.1.val) (x : Fin E → ℝ) :
    Motzkin.rowValue (cutRows T i) x =
      FiniteCuts.cost (CutGraph.incidence (graph S) (boundary S) (region S R) (rowCut S R T h i))
        («prefix» (Nat.le_of_lt_succ S.2.1.1.isLt) x) := by
  have hp : cutRows T i = pad (ActiveCutCells.incidenceQ (graph S) (rowCut S R T h i)) := by
    funext e
    by_cases he : e.val < S.2.1.1.val
    · have hh := h.2.2.1 i (⟨e.val,he⟩ : Fin S.2.1.1.val)
      simpa only [cutRows,pad,dif_pos he,liftIndex,Fin.eta,ActiveCutCells.incidenceQ,graph,rowCut,decide_eq_true_eq] using
        congrArg (fun b : Bool => if b then (1 : ℚ) else 0) hh
    · simp only [cutRows,pad,dif_neg he,h.2.2.2 i e (by omega),Bool.false_eq_true,ite_false]
  rw [hp,pad_value (Nat.le_of_lt_succ S.2.1.1.isLt)]
  simp only [Motzkin.rowValue,ActiveCutCells.incidenceQ_cast,FiniteCuts.cost_apply]

/-- Accepted code-local full-cut validation is enough for the TRUE complete
finite-cut strict-minimum meaning, for EVERY independent real capacity vector. -/
theorem cut_minimum_sound (S : StageCode labels V E) (R : List String) (T : CutTable V E)
    (h : CutValid S R T) (x : Fin E → ℝ) :
    Motzkin.RealSolution (cutMinimum T) x ↔
      ∀ t : CutGraph.Cut (boundary S) (region S R), t ≠ rowCut S R T h T.2.2.2 →
        FiniteCuts.cost (CutGraph.incidence (graph S) (boundary S) (region S R) (rowCut S R T h T.2.2.2))
          («prefix» (Nat.le_of_lt_succ S.2.1.1.isLt) x) <
        FiniteCuts.cost (CutGraph.incidence (graph S) (boundary S) (region S R) t)
          («prefix» (Nat.le_of_lt_succ S.2.1.1.isLt) x) := by
  dsimp only [cutMinimum]
  rw [strictMinBranch_iff]
  constructor
  · intro hc t ht
    obtain ⟨i,rfl⟩ := (cutEquiv S R T h).surjective t
    have hi : i ≠ T.2.2.2 := fun he => ht (congrArg (rowCut S R T h) he)
    simpa only [cut_cost_sound S R T h] using hc i hi
  · intro hc i hi
    have ht : rowCut S R T h i ≠ rowCut S R T h T.2.2.2 :=
      fun he => hi ((rowCut_bijective S R T h).1 he)
    simpa only [cut_cost_sound S R T h] using hc _ ht

theorem region_used (S : StageCode labels V E) (R : List String) : region S R ⊆ used S := by
  intro v hv
  simp only [region,List.mem_toFinset,List.mem_map,List.mem_filter] at hv
  obtain ⟨p,⟨hp,_⟩,rfl⟩ := hv
  apply List.mem_toFinset.mpr
  exact List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩)


section ActualCuts
variable (g : Data) (labels : List String) {V E : ℕ} (hg : TerminalValid g)
variable (hl : g.boundaries = labels) (hv : (GraphAcceptance.nodes g).length ≤ V)
variable (he : g.weighted_edges.length ≤ E)
include hg hl hv he

def sourceIndex : Vertex g → Fin V := index (vertexBound g hv)

/-- The active palette is derived from ALL actual endpoints and map tuples;
no unnamed isolated palette bit is silently made a competitor. -/
theorem used_actual : used (stageCode g labels hg hl hv he) = Finset.univ.image (sourceIndex g hv) := by
  ext v
  simp only [used,stageEdges,stageTerms,stageCode,Seq.list,List.mem_toFinset,List.mem_append,
    List.mem_flatMap,List.mem_map,List.mem_ofFn,List.mem_cons,List.not_mem_nil,or_false,
    Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro (⟨p,⟨i,rfl⟩,h⟩ | ⟨p,⟨i,rfl⟩,h⟩)
    · rcases h with rfl | rfl
      · exact ⟨⟨(g.weighted_edges.get i).left,(row_endpoint_mem g _ (List.get_mem _ _)).1⟩,rfl⟩
      · exact ⟨⟨(g.weighted_edges.get i).right,(row_endpoint_mem g _ (List.get_mem _ _)).2⟩,rfl⟩
    · subst v
      exact ⟨⟨(g.boundary_nodes.get i).2,terminal_endpoint_mem g _ (List.get_mem _ _)⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    rcases (SourceGraphDecoding.mem_support g x.val).mp x.property with
      ⟨p,hp,hx⟩ | ⟨r,hr,hx⟩
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hp
      right
      refine ⟨_,⟨i,rfl⟩,?_⟩
      apply congrArg (index (vertexBound g hv))
      apply Subtype.ext
      simpa only [hi] using hx
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hr
      left
      refine ⟨_,⟨i,rfl⟩,?_⟩
      rcases hx with hx | hx
      · left
        congr 1
        apply Subtype.ext
        simpa only [hi] using hx.symm
      · right
        congr 1
        apply Subtype.ext
        simpa only [hi] using hx.symm


theorem boundary_actual (x : Vertex g) :
    sourceIndex g hv x ∈ boundary (stageCode g labels hg hl hv he) ↔ x ∈ SourceGraphDecoding.boundary g := by
  let S := stageCode g labels hg hl hv he
  have hu : sourceIndex g hv x ∈ used S := by
    exact (used_actual g labels hg hl hv he).symm ▸
      (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
  constructor
  · intro hb
    have hterms : sourceIndex g hv x ∈ ((stageTerms S).map Prod.snd).toFinset := by
      rcases Finset.mem_union.mp hb with ht | hp
      · exact ht
      · exact False.elim ((Finset.mem_sdiff.mp hp).2 hu)
    obtain ⟨p,hp,hpx⟩ := List.mem_map.mp (List.mem_toFinset.mp hterms)
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hp
    have hi' : index (vertexBound g hv)
        ⟨(g.boundary_nodes.get i).2,terminal_endpoint_mem g _ (List.get_mem _ _)⟩ = sourceIndex g hv x :=
      (congrArg Prod.snd hi).trans hpx
    have hx := (index_injective (vertexBound g hv)) hi'
    apply (GraphAcceptance.boundary_mem g x).mpr
    exact List.mem_map.mpr ⟨g.boundary_nodes.get i,List.get_mem _ _,congrArg Subtype.val hx⟩
  · intro hb
    obtain ⟨p,hp,hpx⟩ := List.mem_map.mp ((GraphAcceptance.boundary_mem g x).mp hb)
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hp
    apply Finset.mem_union.mpr
    apply Or.inl
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨S.2.2.2 i,List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
    apply congrArg (index (vertexBound g hv))
    apply Subtype.ext
    simpa only [hi] using hpx


theorem region_actual (R : List String) (x : Vertex g) :
    sourceIndex g hv x ∈ region (stageCode g labels hg hl hv he) R ↔ x ∈ GraphAcceptance.region g R := by
  rw [GraphAcceptance.region_mem]
  have hh : sourceIndex g hv x ∈ region (stageCode g labels hg hl hv he) R ↔
      x.val ∈ GraphAcceptance.fixedNodes g R := by
    simp only [region,stageTerms,stageCode,Seq.list,List.mem_toFinset,List.mem_map,List.mem_filter,
      List.mem_ofFn,List.contains_iff_mem,GraphAcceptance.fixed_mem]
    constructor
    · rintro ⟨p,⟨⟨i,rfl⟩,hR⟩,hx⟩
      refine ⟨g.boundary_nodes.get i,List.get_mem _ _,?_,?_⟩
      · simpa only [List.idxOf_get] using hR
      · have hi := (index_injective (vertexBound g hv)).eq_iff.mp hx
        exact congrArg Subtype.val hi
    · rintro ⟨p,hp,hR,hx⟩
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hp
      refine ⟨_,⟨⟨i,rfl⟩,?_⟩,?_⟩
      · simpa only [List.idxOf_get,hi] using hR
      · apply congrArg (index (vertexBound g hv))
        apply Subtype.ext
        simpa only [hi] using hx
  rw [hh]
  exact ⟨fun h => ⟨(GraphAcceptance.boundary_mem g x).mpr (GraphAcceptance.fixed_terminal g R x.val h),h⟩,
    fun h => h.2⟩

theorem index_present (v : Fin V) : unindex (vertexBound g hv) v = none ↔
    v ∉ used (stageCode g labels hg hl hv he) := by
  rw [used_actual]
  constructor
  · intro hn hm
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hm
    simp only [sourceIndex,unindex_index,reduceCtorEq] at hn
  · intro hn
    cases hh : unindex (vertexBound g hv) v with
    | none => rfl
    | some x =>
      apply False.elim
      apply hn
      apply Finset.mem_image.mpr
      refine ⟨x,Finset.mem_univ _,?_⟩
      dsimp only [unindex] at hh
      split_ifs at hh
      cases hh
      apply Fin.ext
      simp only [sourceIndex,index,Equiv.apply_symm_apply]

def sourceCut (R : List String) (t : CutGraph.Cut (SourceGraphDecoding.boundary g) (GraphAcceptance.region g R)) :
    CutGraph.Cut (boundary (stageCode g labels hg hl hv he)) (region (stageCode g labels hg hl hv he) R) :=
  ⟨sideCode (vertexBound g hv) t.val,by
    intro v hboundary
    by_cases hu : v ∈ used (stageCode g labels hg hl hv he)
    · have hu' : v ∈ Finset.univ.image (sourceIndex g hv) :=
        (used_actual g labels hg hl hv he) ▸ hu
      obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hu'
      have hboundary' : sourceIndex g hv x ∈ boundary (stageCode g labels hg hl hv he) :=
        hx.symm ▸ hboundary
      have hh := t.property x ((boundary_actual g labels hg hl hv he x).mp hboundary')
      have hi := region_actual g labels hg hl hv he R x
      have hp : decide (x ∈ GraphAcceptance.region g R) =
          decide (sourceIndex g hv x ∈ region (stageCode g labels hg hl hv he) R) :=
        Bool.eq_iff_iff.mpr ⟨
          fun h => decide_eq_true (hi.mpr (of_decide_eq_true h)),
          fun h => decide_eq_true (hi.mp (of_decide_eq_true h))⟩
      exact (congrArg (sideCode (vertexBound g hv) t.val) hx).symm.trans
        (((sideCode_at _ _ x).trans (hh.trans hp)).trans
          (congrArg (fun y => decide (y ∈ region (stageCode g labels hg hl hv he) R)) hx))
    · have hh := (index_present g labels hg hl hv he v).mpr hu
      have hr : v ∉ region (stageCode g labels hg hl hv he) R := fun h => hu (region_used _ R h)
      exact (congrArg (fun z : Option (Vertex g) => z.elim false t.val) hh).trans
        (decide_eq_false hr).symm⟩

def originalCut (R : List String)
    (t : CutGraph.Cut (boundary (stageCode g labels hg hl hv he)) (region (stageCode g labels hg hl hv he) R)) :
    CutGraph.Cut (SourceGraphDecoding.boundary g) (GraphAcceptance.region g R) :=
  ⟨fun x => t.val (sourceIndex g hv x),by
    intro x hx
    have hh := t.property (sourceIndex g hv x) ((boundary_actual g labels hg hl hv he x).mpr hx)
    have hi := region_actual g labels hg hl hv he R x
    exact hh.trans (Bool.eq_iff_iff.mpr ⟨
      fun h => decide_eq_true (hi.mp (of_decide_eq_true h)),
      fun h => decide_eq_true (hi.mpr (of_decide_eq_true h))⟩)⟩

def sourceCutEquiv (R : List String) :
    CutGraph.Cut (SourceGraphDecoding.boundary g) (GraphAcceptance.region g R) ≃
      CutGraph.Cut (boundary (stageCode g labels hg hl hv he)) (region (stageCode g labels hg hl hv he) R) where
  toFun := sourceCut g labels hg hl hv he R
  invFun := originalCut g labels hg hl hv he R
  left_inv t := by
    apply Subtype.ext
    funext x
    exact sideCode_at _ _ x
  right_inv t := by
    apply Subtype.ext
    funext v
    by_cases hu : v ∈ used (stageCode g labels hg hl hv he)
    · have hu' : v ∈ Finset.univ.image (sourceIndex g hv) :=
        (used_actual g labels hg hl hv he) ▸ hu
      obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hu'
      exact (congrArg (sideCode (vertexBound g hv)
        (fun y => t.val (sourceIndex g hv y))) hx).symm.trans
          ((sideCode_at _ _ x).trans (congrArg t.val hx))
    · have hh := (index_present g labels hg hl hv he v).mpr hu
      have hb : v ∈ boundary (stageCode g labels hg hl hv he) := Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hu⟩)
      have hr : v ∉ region (stageCode g labels hg hl hv he) R := fun h => hu (region_used _ R h)
      exact (congrArg (fun z : Option (Vertex g) =>
        z.elim false (fun x => t.val (sourceIndex g hv x))) hh).trans
          ((t.property v hb).trans (decide_eq_false hr)).symm

/-- ACTUAL complete extraction pass for the code-local cut checker. It does not
rely on a nominal weighted-row equality or stored full-cell law. -/
theorem cutValid_actual (R : List String)
    (p : CutGraph.Cut (SourceGraphDecoding.boundary g) (GraphAcceptance.region g R)) :
    CutValid (stageCode g labels hg hl hv he) R (cutTable hv he R p) := by
  refine ⟨List.nodup_ofFn.mpr (cutTable_full_assignment_injective hv he R p),?_,?_,?_⟩
  · apply Finset.ext
    intro a
    constructor
    · intro ha
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp ha)
      subst a
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (sourceCut g labels hg hl hv he R (enum _ i)).property⟩
    · intro ha
      let t : CutGraph.Cut (boundary (stageCode g labels hg hl hv he))
          (region (stageCode g labels hg hl hv he) R) := ⟨a,(Finset.mem_filter.mp ha).2⟩
      let old := (sourceCutEquiv g labels hg hl hv he R).symm t
      apply List.mem_toFinset.mpr
      apply List.mem_ofFn.mpr
      refine ⟨(enum _).symm old,?_⟩
      exact (congrArg (fun z : CutGraph.Cut (SourceGraphDecoding.boundary g) (GraphAcceptance.region g R) =>
        sideCode (vertexBound g hv) z.val) ((enum _).apply_symm_apply old)).trans
          (congrArg Subtype.val ((sourceCutEquiv g labels hg hl hv he R).apply_symm_apply t))
  · intro i e
    have hlt : e.val < g.weighted_edges.length := e.isLt
    change (if hk : e.val < g.weighted_edges.length then
      decide ((enum _ i).val ((SourceGraphDecoding.graph g).source ⟨e.val,hk⟩) ≠
        (enum _ i).val ((SourceGraphDecoding.graph g).target ⟨e.val,hk⟩)) else false) =
      decide (sideCode (vertexBound g hv) (enum _ i).val
        (index (vertexBound g hv) ⟨(g.weighted_edges.get e).left,(row_endpoint_mem g _ (List.get_mem _ _)).1⟩) ≠
      sideCode (vertexBound g hv) (enum _ i).val
        (index (vertexBound g hv) ⟨(g.weighted_edges.get e).right,(row_endpoint_mem g _ (List.get_mem _ _)).2⟩))
    rw [dif_pos hlt]
    exact congrArg₂ (fun x y : Bool => decide (x≠y))
      (sideCode_at (vertexBound g hv) (enum _ i).val
        ⟨(g.weighted_edges.get e).left,(row_endpoint_mem g _ (List.get_mem _ _)).1⟩).symm
      (sideCode_at (vertexBound g hv) (enum _ i).val
        ⟨(g.weighted_edges.get e).right,(row_endpoint_mem g _ (List.get_mem _ _)).2⟩).symm
  · intro i e hpad
    change g.weighted_edges.length ≤ e.val at hpad
    change (if hk : e.val < g.weighted_edges.length then
      decide ((enum _ i).val ((SourceGraphDecoding.graph g).source ⟨e.val,hk⟩) ≠
        (enum _ i).val ((SourceGraphDecoding.graph g).target ⟨e.val,hk⟩)) else false) = false
    rw [dif_neg (not_lt_of_ge hpad)]

end ActualCuts

/-- Source and output aliases are checked as actual partial bijections. False
padding is enforced; no arbitrary true alias bit becomes a name equality. -/
def PartialBijection {A B : ℕ} (S : Finset (Fin A)) (T : Finset (Fin B))
    (f : Fin A → Option (Fin B)) (inv : Fin B → Option (Fin A)) : Prop :=
  (∀ x ∈ S, ∃ y ∈ T, f x = some y ∧ inv y = some x) ∧
  (∀ y ∈ T, ∃ x ∈ S, inv y = some x ∧ f x = some y) ∧
  (∀ x, x ∉ S → f x = none) ∧ ∀ y, y ∉ T → inv y = none

def aliasTargets {A B : ℕ} (a : Fin A → Fin B → Bool) : Finset (Fin B) :=
  Finset.univ.filter (fun y => ∃ x, a x y = true)
def aliasSources {A B : ℕ} (a : Fin A → Fin B → Bool) : Finset (Fin A) :=
  Finset.univ.filter (fun x => ∃ y, a x y = true)
def aliasLookup {A B : ℕ} (a : Fin A → Fin B → Bool) (x : Fin A) : Option (Fin B) :=
  (List.finRange B).find? (fun y => a x y)
def aliasInverse {A B : ℕ} (a : Fin A → Fin B → Bool) (y : Fin B) : Option (Fin A) :=
  (List.finRange A).find? (fun x => a x y)
def AliasValid {A B : ℕ} (S : Finset (Fin A)) (T : Finset (Fin B))
    (a : Fin A → Fin B → Bool) : Prop :=
  (∀ x y, a x y = true ↔ x ∈ S ∧ y ∈ T ∧ aliasLookup a x = some y) ∧
  PartialBijection S T (aliasLookup a) (aliasInverse a)

def genericIndices (n B : ℕ) : Finset (Fin B) := Finset.univ.filter (fun i => i.val < n)

def ordinalName {A : ℕ} (v : Fin A) : String :=
  "P4425:" ++ String.ofList (List.replicate v.val 'b' ++ ['a'])
def zeroRendering (S : StageCode labels V E) : Data :=
  ⟨"P4425-zero-topology","finite-shape-only",labels,
    (stageTerms S).map (fun p => (labels.get p.1,ordinalName p.2)),
    (stageEdges S).map (fun p => (⟨ordinalName p.1,ordinalName p.2,0⟩ : Row))⟩
def TopologyValid (S : StageCode labels V E) : Prop :=
  S.1.val = FiniteTopologyKey.topologyKey (zeroRendering S)

/-- Actual structural shape is recomputed; the order table is separately
validated and compared to aliases. Zero weights here are ONLY topology data. -/
def StageShape (S : StageCode labels V E) (lt : OrderTable V) : Prop :=
  labels.Nodup ∧
  ((stageTerms S).map Prod.fst).Nodup ∧
  ((stageTerms S).map Prod.fst).toFinset = Finset.univ ∧
  ((stageTerms S).map Prod.snd).Nodup ∧
  (∀ p ∈ stageEdges S, lt p.1 p.2 = true) ∧ (stageEdges S).Nodup

structure Local (A E L : ℕ) where
  input : List (InputRow A E)
  terminals : List (Fin L × Fin A)
  lt : OrderTable A

def Local.nodes {A E L : ℕ} (F : Local A E L) : Finset (Fin A) :=
  ((F.input.flatMap (fun r => [r.1,r.2.1])) ++ F.terminals.map Prod.snd).toFinset
def Local.terminalNodes {A E L : ℕ} (F : Local A E L) : Finset (Fin A) :=
  (F.terminals.map Prod.snd).toFinset
def Local.free {A E L : ℕ} (F : Local A E L) : List (Fin A) :=
  ((F.nodes \ F.terminalNodes).toList).mergeSort (fun a b => F.lt a b || a == b)
def Local.neighbors {A E L : ℕ} (F : Local A E L) (z : Fin A) : List (Fin A) :=
  ((F.input.filter (incident z)).map (other z)).mergeSort (fun a b => F.lt a b || a == b)
def Local.gateways {A E L : ℕ} (F : Local A E L) (M : List (Fin A)) : List (Fin A) :=
  ((((F.input.filter (fun r => M.contains r.1 || M.contains r.2.1)).flatMap
    (fun r => [r.1,r.2.1])).filter (fun a => !M.contains a)).dedup).mergeSort
    (fun a b => F.lt a b || a == b)

def Structural {V E L : ℕ} (F : Local (V+4) E L) (S : SchemaCode V E) : Prop :=
  let names := S.2.1.list
  let edges := S.2.2.1.list
  let M := S.2.2.2.2.1.list
  match S.1.val,names,edges with
  | 0,[z],[a,b] => z ∈ F.nodes ∧ z ∉ F.terminalNodes ∧
      ((F.input.filter (incident z)).map (fun r => r.2.2)) = [a,b]
  | 1,[u,v],[] => M <+ F.free ∧ M ≠ [] ∧
      F.input.any (fun r => M.contains r.1 && M.contains r.2.1) = true ∧ F.gateways M = [u,v]
  | 2,[z],[a] => z ∉ F.nodes ∧ (lookup F.input a).isSome = true
  | 3,[u,v,z],[] => F.lt u v = true ∧ u ∈ F.nodes ∧ v ∈ F.nodes ∧
      u ∉ F.terminalNodes ∧ v ∉ F.terminalNodes ∧ z ∉ F.nodes
  | 4,[u,v,w,z],[a,b,c] => F.lt u v = true ∧ F.lt v w = true ∧ z ∉ F.nodes ∧
      (lookup F.input a).map rowEndpoints = some (u,v) ∧
      (lookup F.input b).map rowEndpoints = some (u,w) ∧
      (lookup F.input c).map rowEndpoints = some (v,w)
  | 5,[z,u,v,w],[a,b,c] => z ∈ F.nodes ∧ z ∉ F.terminalNodes ∧ F.neighbors z = [u,v,w] ∧
      (lookup F.input a).map (other z) = some u ∧
      (lookup F.input b).map (other z) = some v ∧
      (lookup F.input c).map (other z) = some w ∧
      (lookup F.input a).any (incident z) = true ∧
      (lookup F.input b).any (incident z) = true ∧
      (lookup F.input c).any (incident z) = true ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w
  | _,_,_ => False

def renamedNode {V E : ℕ} (L : List (InputRow (V+4) E)) (S : SchemaCode V E) (x : Fin (V+4)) :=
  match S.1.val,S.2.1.list,S.2.2.1.list with
  | 2,[z],[a] => match lookup L a with | some r => merge r.1 r.2.1 z x | none => x
  | 3,[u,v,z],[] => merge u v z x
  | _,_,_ => x

def outputTerms {V E : ℕ} (F : Local (V+4) E labels.length) (S : SchemaCode V E) :=
  (F.terminals.map (fun p => (p.1,renamedNode F.input S p.2))).mergeSort
    (fun p q => decide (labels.get p.1 ≤ labels.get q.1))

structure FinitePatch (A : ℕ) where
  family : Family
  before : List (Pair A)
  after : List (Pair A)
  roles : Role → Finset (Fin A)
  terminalBefore : Finset (Fin A)
  terminalAfter : Finset (Fin A)
def FinitePatch.support {A : ℕ} (p : FinitePatch A) :=
  ((p.before ++ p.after).flatMap (fun e => [e.1,e.2])).toFinset ∪ Finset.univ.biUnion p.roles
abbrev FinitePatch.Vertex {A : ℕ} (p : FinitePatch A) := {a // a ∈ p.support}

def finiteRoles {A : ℕ} (c l r t z : Finset (Fin A)) (M : List (Fin A)) : Role → Finset (Fin A) :=
  ![c,l,r,t,z,M.toFinset]

def finitePatch {V E : ℕ} (F : Local (V+4) E labels.length) (S : SchemaCode V E) : Option (FinitePatch (V+4)) := do
  let tb := F.terminalNodes
  let ta := (outputTerms F S).map Prod.snd |>.toFinset
  match S.1.val,S.2.1.list,S.2.2.1.list with
  | 0,[z],[a,b] =>
    let ra ← lookup F.input a
    let rb ← lookup F.input b
    pure ⟨.series,(F.input.filter (incident z)).map rowEndpoints,[(other z ra,other z rb)],
      finiteRoles {z} {other z ra} {other z rb} ∅ ∅ [],tb,ta⟩
  | 1,[u,v],[] =>
    pure ⟨.module,(F.input.filter (fun r => S.2.2.2.2.1.list.contains r.1 ||
      S.2.2.2.2.1.list.contains r.2.1)).map rowEndpoints,[(u,v)],
      finiteRoles ∅ {u} {v} ∅ ∅ S.2.2.2.2.1.list,tb,ta⟩
  | 2,[z],[a] =>
    let r ← lookup F.input a
    let rs := F.input.filter (fun e => incident r.1 e || incident r.2.1 e)
    pure ⟨.zeroColumn,rs.map rowEndpoints,(contractRows rs r.1 r.2.1 z).map (fun e => (e.1,e.2.1)),
      finiteRoles ∅ {r.1} {r.2.1} ∅ {z} [],tb,ta⟩
  | 3,[u,v,z],[] =>
    let rs := F.input.filter (fun e => incident u e || incident v e)
    pure ⟨.inseparable,rs.map rowEndpoints,(contractRows rs u v z).map (fun e => (e.1,e.2.1)),
      finiteRoles ∅ {u} {v} ∅ {z} [],tb,ta⟩
  | 4,[u,v,w,z],_ =>
    pure ⟨.delta,(F.input.filter (fun r => unordered (rowEndpoints r) (u,v) ||
      unordered (rowEndpoints r) (u,w) || unordered (rowEndpoints r) (v,w))).map rowEndpoints,
      [(u,z),(v,z),(w,z)],finiteRoles {z} {u} {v} {w} ∅ [],tb,ta⟩
  | 5,[z,u,v,w],_ =>
    pure ⟨.star,(F.input.filter (incident z)).map rowEndpoints,[(u,v),(u,w),(v,w)],
      finiteRoles {z} {u} {v} {w} ∅ [],tb,ta⟩
  | _,_,_ => none

abbrev FiniteChoices {A : ℕ} (T : FixedInverseTemplates.Template) (p : FinitePatch A) :=
  (Role ≃ Role) × (Fin T.vertices ≃ p.Vertex) × (Fin T.inputs ≃ Fin p.before.length) ×
    (Fin T.outputs ≃ Fin p.after.length)
instance finiteChoicesFintype {A : ℕ} (T : FixedInverseTemplates.Template) (p : FinitePatch A) :
    Fintype (FiniteChoices T p) := by unfold FiniteChoices; infer_instance

def FiniteCompatible {A : ℕ} (T : FixedInverseTemplates.Template) (p : FinitePatch A)
    (c : FiniteChoices T p) : Prop :=
  T.family = p.family ∧ PortPermutation T.family c.1 ∧
  (∀ r v, v ∈ T.roles r ↔ (c.2.1 v).val ∈ p.roles (c.1 r)) ∧
  (∀ v, ColorMatch (T.terminalBefore v) (decide ((c.2.1 v).val ∈ p.terminalBefore)) ∧
    ColorMatch (T.terminalAfter v) (decide ((c.2.1 v).val ∈ p.terminalAfter))) ∧
  (∀ i, unordered ((c.2.1 (T.inputLeft i)).val,(c.2.1 (T.inputRight i)).val)
    (p.before.get (c.2.2.1 i)) = true) ∧
  ∀ i, unordered ((c.2.1 (T.outputLeft i)).val,(c.2.1 (T.outputRight i)).val)
    (p.after.get (c.2.2.2 i)) = true

def FiniteMatches {A : ℕ} (T : FixedInverseTemplates.Template) (p : FinitePatch A) : Prop :=
  ∃ c : FiniteChoices T p, FiniteCompatible T p c

namespace Code
variable {labels : List String} {K V E : ℕ} {ID : Type*}
def frozenStep (C : Enriched labels K V E ID) (j : Fin C.1.1.val) := C.1.2.2.2.2.1 j
def schema (C : Enriched labels K V E ID) (j : Fin C.1.1.val) : SchemaCode V E := (frozenStep C j).1
def sourceAlias (C : Enriched labels K V E ID) (j : Fin C.1.1.val) :=
  (frozenStep C j).2.2.2.2.2.2.2.1
def outputAlias (C : Enriched labels K V E ID) (j : Fin C.1.1.val) :=
  (frozenStep C j).2.2.2.2.2.2.2.2
def stepMatching (C : Enriched labels K V E ID) (j : Fin C.1.1.val) := (frozenStep C j).2.2.2.1
def stepID (C : Enriched labels K V E ID) (j : Fin C.1.1.val) := (frozenStep C j).2.2.2.2.2.1
def stage (C : Enriched labels K V E ID) (s : Fin (C.1.1.val+1)) := C.1.2.1 s
def target (C : Enriched labels K V E ID) := C.1.2.2.1

def readLocal (C : Enriched labels K V E ID) (lt : OrderTable (V+4)) (j : Fin C.1.1.val) :
    Option (Local (V+4) E labels.length) := do
  let S := stage C (C.src j)
  let L ← (List.finRange S.2.1.1.val).mapM (fun e => do
    let l ← aliasLookup (sourceAlias C j) (S.2.1.2 e).1
    let r ← aliasLookup (sourceAlias C j) (S.2.1.2 e).2
    pure (l,r,liftIndex (Nat.le_of_lt_succ S.2.1.1.isLt) e))
  let T ← (stageTerms S).mapM (fun p => do
    let a ← aliasLookup (sourceAlias C j) p.2
    pure (p.1,a))
  pure ⟨L,T,lt⟩

def localActive (C : Enriched labels K V E ID) (j : Fin C.1.1.val) : Finset (Fin (V+4)) :=
  aliasTargets (sourceAlias C j) ∪ (schema C j).2.1.list.toFinset ∪ (schema C j).2.2.2.2.1.list.toFinset

def localSide (C : Enriched labels K V E ID) (j : Fin C.1.1.val)
    (q : Fin (SourceFingerprintCells.regionCount labels)) (a : Fin (V+4)) : Option Bool := do
  let v ← aliasInverse (sourceAlias C j) a
  let T := (C.steps j).2.2.2.2.2.2.1 q
  pure (T.2.1 T.2.2.2 v)

def SideGate (C : Enriched labels K V E ID) (j : Fin C.1.1.val) (F : Local (V+4) E labels.length) : Prop :=
  let S := schema C j
  match S.1.val,S.2.1.list,S.2.2.1.list with
  | 2,_,[a] => match lookup F.input a with
      | none => False
      | some r => ∀ q, localSide C j q r.1 = localSide C j q r.2.1 ∧ (localSide C j q r.1).isSome = true
  | 3,[u,v,_],[] => ∀ q, localSide C j q u = localSide C j q v ∧ (localSide C j q u).isSome = true
  | _,_,_ => True
end Code

/-- Missing order/budget observations are finite and contain no source graph
or semantic law. Frozen Enriched remains untouched. -/
abbrev Annotation {labels : List String} {K V E : ℕ} {ID : Type*} (C : Enriched labels K V E ID) :=
  Bounds K V E × (Fin (C.1.1.val+1) → OrderTable V) × OrderTable V ×
    (Fin C.1.1.val → OrderTable (V+4))
instance annotationFintype {labels : List String} {K V E : ℕ} {ID : Type*}
    (C : Enriched labels K V E ID) : Fintype (Annotation C) := by unfold Annotation Bounds OrderTable; infer_instance

/-- Matching of literal finite frames; all three occurrence bijections and both
inverse tables are checked. No terminal tuple is reduced to a set here. -/
def mapIndex {B : ℕ} (f : Fin B → Option (Fin B)) (n m : ℕ) (i : Fin n) : Option (Fin m) :=
  if hn : n ≤ B then if hm : m ≤ B then
    (f (index (by simpa only [Fintype.card_fin] using hn) i)).bind
      (unindex (by simpa only [Fintype.card_fin] using hm)) else none else none

def FiniteFrameMatch {A : ℕ} (outEdges : List (Pair A))
    (outTerms : List (Fin labels.length × Fin A)) (outNames : Fin V → Fin A → Bool)
    (M : MatchingCode V E labels.length) (p : ℕ) (toEdge : Fin p → Fin E)
    (T : StageCode labels V E) : Prop :=
  let activeNames := ((outEdges.flatMap (fun q => [q.1,q.2])) ++ outTerms.map Prod.snd).toFinset
  let ids := aliasSources outNames
  let toVertex := fun a => (aliasInverse outNames a).bind M.1.1
  AliasValid ids activeNames outNames ∧
  ids = genericIndices ids.card V ∧
  PartialBijection ids (used T) M.1.1 M.1.2 ∧
  p = outEdges.length ∧ p ≤ E ∧
  PartialBijection (genericIndices p E) (genericIndices T.2.1.1.val E) M.2.1.1 M.2.1.2 ∧
  (∀ i, (toEdge i).val < T.2.1.1.val ∧
    (mapIndex M.2.1.1 p T.2.1.1.val i).map Fin.val = some (toEdge i).val) ∧
  (∀ i, match outEdges[i.val]?,(stageEdges T)[(toEdge i).val]? with
    | some e,some f => ∃ u v, toVertex e.1 = some u ∧ toVertex e.2 = some v ∧ unordered (u,v) f = true
    | _,_ => False) ∧
  outTerms.length ≤ labels.length ∧
  PartialBijection (genericIndices outTerms.length labels.length)
    (genericIndices T.2.2.1.val labels.length) M.2.2.1 M.2.2.2 ∧
  ∀ i : Fin outTerms.length, match mapIndex M.2.2.1 outTerms.length T.2.2.1.val i with
    | none => False
    | some j => let p := outTerms.get i; let q := T.2.2.2 j
      p.1 = q.1 ∧ toVertex p.2 = some q.2

def normalizedEdges {labels : List String} {V E : ℕ} (F : Local (V+4) E labels.length)
    (R : Compiled (V+4) E) (T : StepRule labels V E) : Option (List (Pair (V+4))) :=
  (kept T.2.2.1).mapM (fun i => (keys F.lt R.rows)[i.val]?)

def endpointAliases (S : StageCode labels V E) : Fin V → Fin V → Bool :=
  fun x y => decide (x ∈ used S ∧ x = y)

def endpointMatch {K : ℕ} {ID : Type*} (C : Enriched labels K V E ID) : Prop :=
  let S := Code.stage C (Fin.last C.1.1.val)
  FiniteFrameMatch (stageEdges S) (stageTerms S) (endpointAliases S) C.1.2.2.2.2.2
    S.2.1.1.val C.2.2.2.1 (Code.target C)

/-- Code-local optional-color/role/occurrence template matching. P is one FIXED
finite protocol argument. A forward step does not require an inhabited ID. -/
def ProtocolAt {K : ℕ} {ID : Type*} [Fintype ID] (P : FixedInverseWordCells.Protocol ID)
    (C : Enriched labels K V E ID) (j : Fin C.1.1.val) (p : FinitePatch (V+4)) : Prop :=
  if C.reverse j then ∃ id ∈ P.allowed, Code.stepID C j = some id ∧ FiniteMatches (P.templates id) p
  else Code.stepID C j = none

/-- Frozen and enriched grouping/mask observations must agree literally. The
chosen mask is NOT recomputed from nominal capacities; signs at a witness pay it. -/
def FrozenGroupsAgree {K : ℕ} {ID : Type*} (C : Enriched labels K V E ID) (j : Fin C.1.1.val) : Prop :=
  let old := (Code.frozenStep C j).2.2.1
  let new := C.steps j
  old.1.val = new.1.1.val ∧ old.2.1.val = new.2.1.val ∧
  (List.ofFn (fun i => (old.2.2.1 i).val)) = List.ofFn (fun i => (new.2.2.2.1 i).val) ∧
  (List.ofFn old.2.2.2) = List.ofFn new.2.2.1

def GlobalCutChecks {K : ℕ} {ID : Type*} (C : Enriched labels K V E ID) : Prop :=
  ∀ s q, CutValid (Code.stage C s) ((SourceFingerprintCells.properLabels labels).get q) (C.stages s q) ∧
    (C.stages s q).2.1 (C.stages s q).2.2.2 = C.1.2.2.2.1 s q

def LocalCutChecks {K : ℕ} {ID : Type*} (C : Enriched labels K V E ID) (j : Fin C.1.1.val) : Prop :=
  ∀ q, let T := (C.steps j).2.2.2.2.2.2.1 q
    CutValid (Code.stage C (C.src j)) ((SourceFingerprintCells.properLabels labels).get q) T ∧
    T.2.1 T.2.2.2 = (Code.frozenStep C j).2.2.2.2.2.2.1 q

def StepChecks {K : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (C : Enriched labels K V E ID) (A : Annotation C)
    (j : Fin C.1.1.val) : Prop :=
  let lt := A.2.2.2 j
  let S := Code.schema C j
  let T := C.steps j
  let gates := T.2.2.2.2.2.2.2
  OrderValid (Code.localActive C j) lt ∧
  AliasValid (used (Code.stage C (C.src j))) (aliasTargets (Code.sourceAlias C j)) (Code.sourceAlias C j) ∧
  (∀ v w a b, Code.sourceAlias C j v a = true → Code.sourceAlias C j w b = true →
    A.2.1 (C.src j) v w = lt a b) ∧
  LocalCutChecks C j ∧ FrozenGroupsAgree C j ∧
  match Code.readLocal C lt j with
  | none => False
  | some F => match compile F.input S,finitePatch F S with
    | some R,some patch =>
      ArithmeticValid F.input S T ∧ GroupingValid lt R T ∧
      FiniteMatches (BoundedInverseTemplateBank.decode (Code.frozenStep C j).2.1) patch ∧
      (gates.1 = decide (∀ r ∈ R.rows, r.1 ≠ r.2.1)) ∧
      (gates.2.1 = decide (Structural F S)) ∧
      (gates.2.2.1 = decide (Code.SideGate C j F)) ∧
      (gates.2.2.2.1 = decide (S.1 = 1 → (kept T.2.2.1).length < F.input.length)) ∧
      match normalizedEdges F R T with
      | none => False
      | some out =>
        gates.2.2.2.2 = decide (FiniteFrameMatch out (outputTerms F S) (Code.outputAlias C j)
          (Code.stepMatching C j) (kept T.2.2.1).length T.2.2.2.2.2.1 (Code.stage C (C.dst j))) ∧
        C.2.2.2.2.2.2.2.1 j = decide (ProtocolAt P C j patch)
    | _,_ => False

/-- A COMPLETE finite checklist definition. It is NOT labelled source-complete
or reverse-sound merely because it has this name. The component theorems below
state the earned scopes; the outstanding binding/soundness bridges are explicit. -/
def RuleValid {K : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (C : Enriched labels K V E ID) (A : Annotation C) : Prop :=
  let gates := C.2.2.2.2
  (∀ s, OrderValid (used (Code.stage C s)) (A.2.1 s) ∧ TopologyValid (Code.stage C s) ∧
    used (Code.stage C s) = genericIndices (used (Code.stage C s)).card V ∧
    (gates.1 s).1 = decide (StageShape (Code.stage C s) (A.2.1 s)) ∧
    (gates.1 s).2.1 = decide ((used (Code.stage C s)).card ≤ A.1.2.1.val) ∧
    (gates.1 s).2.2 = decide ((Code.stage C s).2.1.1.val ≤ A.1.2.2.val)) ∧
  OrderValid (used (Code.target C)) A.2.2.1 ∧ TopologyValid (Code.target C) ∧
  gates.2.1 = decide (StageShape (Code.target C) A.2.2.1) ∧
  gates.2.2.1 = decide (C.1.1.val ≤ A.1.1.val) ∧
  gates.2.2.2.2 = decide (endpointMatch C) ∧
  GlobalCutChecks C ∧ ∀ j, StepChecks P C A j

def ruleValidB {K : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (C : Enriched labels K V E ID) (A : Annotation C) : Bool :=
  decide (RuleValid P C A)

theorem ruleValidB_iff {K : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (C : Enriched labels K V E ID) (A : Annotation C) :
    ruleValidB P C A = true ↔ RuleValid P C A := by simp only [ruleValidB,decide_eq_true_eq]

/-- Passing arithmetic validation gives an ACTUAL all-real raw-row return,
not a nominal-weight test. This is a finite local-rule real-model theorem. -/
theorem arithmetic_rows_sound {labels : List String} {V E : ℕ}
    (L : List (InputRow (V+4) E)) (S : SchemaCode V E) (T : StepRule labels V E)
    (R : Compiled (V+4) E) (hcompile : compile L S = some R) (h : ArithmeticValid L S T)
    (x : Fin E → ℝ) :
    R.rows.map (fun r => Motzkin.rowValue r.2.2 x) = List.ofFn ((rawMap T.1).evalReal x) := by
  rw [ArithmeticValid,hcompile] at h
  have hh := congrArg (List.map (fun a : RowVector E => Motzkin.rowValue a x)) h.2.1
  have he : (rawMap T.1).evalReal x =
      (fun i => Motzkin.rowValue (fun k => (T.1.2 i k).val) x) := by
    funext i
    exact ConcreteAffineMoves.linear_eval _ x i
  rw [he]
  simpa only [List.map_map,Function.comp_def,List.map_ofFn] using hh

theorem arithmetic_branch_sound {labels : List String} {V E : ℕ}
    (L : List (InputRow (V+4) E)) (S : SchemaCode V E) (T : StepRule labels V E)
    (R : Compiled (V+4) E) (hcompile : compile L S = some R) (h : ArithmeticValid L S T)
    (x : Fin E → ℝ) :
    Motzkin.RealSolution (branchCell T.2.2.2.2.1) x ↔
      (∀ a ∈ R.weak, Motzkin.rowValue a x ≤ 0) ∧
      ∀ a ∈ R.strict, Motzkin.rowValue a x < 0 := by
  rw [ArithmeticValid,hcompile] at h
  dsimp only [Motzkin.RealSolution,branchCell]
  simp only [Rat.cast_zero,Fin.forall_fin_zero,and_true]
  constructor
  · rintro ⟨hw,hs⟩
    constructor
    · intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (h.2.2.1.subset ha)
      exact hw i
    · intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (h.2.2.2.subset ha)
      exact hs i
  · rintro ⟨hw,hs⟩
    exact ⟨fun i => hw _ (h.2.2.1.symm.subset (List.mem_ofFn.mpr ⟨i,rfl⟩)),
      fun i => hs _ (h.2.2.2.symm.subset (List.mem_ofFn.mpr ⟨i,rfl⟩))⟩

def modelPattern (S : StageCode labels V E) (T : PatternTable labels V E)
    (h : ∀ q, CutValid S ((SourceFingerprintCells.properLabels labels).get q) (T q))
    (q : Fin (SourceFingerprintCells.regionCount labels)) :
    CutGraph.Cut (boundary S) (region S ((SourceFingerprintCells.properLabels labels).get q)) :=
  rowCut S _ (T q) (h q) (T q).2.2.2

/-- Any passing pattern is a complete genuine finite-graph chamber. Unused
palette vertices are fixed false terminals; no fake isolated minimizer is added. -/
theorem checked_pattern_sound (S : StageCode labels V E) (T : PatternTable labels V E)
    (h : ∀ q, CutValid S ((SourceFingerprintCells.properLabels labels).get q) (T q)) (x : Fin E → ℝ) :
    Motzkin.RealSolution (patternCell S.2.1.1 T) x ↔
    ActiveCutCells.PositiveStrictRealization (graph S) (boundary S)
      (fun q => region S ((SourceFingerprintCells.properLabels labels).get q)) (modelPattern S T h)
      («prefix» (Nat.le_of_lt_succ S.2.1.1.isLt) x) := by
  simp only [patternCell,stack_realSolution_iff,Affine.evalReal_identity]
  constructor
  · intro hc
    refine ⟨?_,?_⟩
    · intro e
      have hp := (hc (.inl ())).2.1 e
      change Motzkin.rowValue (fun k => -(unitRow (liftIndex (Nat.le_of_lt_succ S.2.1.1.isLt) e) k)) x < ((0:ℚ):ℝ) at hp
      simpa only [Rat.cast_zero,neg_rowValue,unitRow_eval,neg_lt_zero,«prefix»] using hp
    · intro q
      exact (cut_minimum_sound S _ (T q) (h q) x).mp (hc (.inr q))
  · rintro ⟨hp,hc⟩ (u | q)
    · refine ⟨(fun i => Fin.elim0 i),?_,(fun i => Fin.elim0 i)⟩
      intro e
      change Motzkin.rowValue (fun k => -(unitRow (liftIndex (Nat.le_of_lt_succ S.2.1.1.isLt) e) k)) x < ((0:ℚ):ℝ)
      simpa only [Rat.cast_zero,neg_rowValue,unitRow_eval,neg_lt_zero,«prefix»] using hp e
    · exact (cut_minimum_sound S _ (T q) (h q) x).mpr (hc q)

/-- A genuine positive/unique finite real cut model follows from an accepted
code and decoded witness. This does NOT claim a fresh String-word realization. -/
theorem ruleValid_stage_chambers {K : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (C : Enriched labels K V E ID) (A : Annotation C)
    (hvalid : RuleValid P C A) (y : Fin (dimension K E) → ℝ)
    (hc : Motzkin.RealSolution C.decode y) :
    ∀ s, ∃ h : ∀ q, CutValid (Code.stage C s) ((SourceFingerprintCells.properLabels labels).get q) (C.stages s q),
      ActiveCutCells.PositiveStrictRealization (graph (Code.stage C s)) (boundary (Code.stage C s))
        (fun q => region (Code.stage C s) ((SourceFingerprintCells.properLabels labels).get q))
        (modelPattern (Code.stage C s) (C.stages s) h)
        («prefix» (Nat.le_of_lt_succ (C.stageCount s).isLt) ((C.input s).evalReal y)) := by
  obtain ⟨_,_,_,_,_,_,hcuts,_⟩ := hvalid
  have hn := (Enriched.decode_iff C y).mp hc |>.1
  rw [Enriched.nativeChambers,stack_realSolution_iff] at hn
  intro s
  exact ⟨(fun q => (hcuts s q).1),(checked_pattern_sound _ _ (fun q => (hcuts s q).1) _).mp (hn s)⟩

/-- Native equalities are also real-model sound at all original proper queries.
The actual minCut readout is recovered from the checked FULL cut chambers. -/
theorem ruleValid_native_equal {K : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (C : Enriched labels K V E ID) (A : Annotation C)
    (hvalid : RuleValid P C A) (y : Fin (dimension K E) → ℝ)
    (hc : Motzkin.RealSolution C.decode y) :
    ∀ s t q,
      CutGraph.minCut (graph (Code.stage C s)) (boundary (Code.stage C s))
        (region (Code.stage C s) ((SourceFingerprintCells.properLabels labels).get q))
        («prefix» (Nat.le_of_lt_succ (C.stageCount s).isLt) ((C.input s).evalReal y)) =
      CutGraph.minCut (graph (Code.stage C t)) (boundary (Code.stage C t))
        (region (Code.stage C t) ((SourceFingerprintCells.properLabels labels).get q))
        («prefix» (Nat.le_of_lt_succ (C.stageCount t).isLt) ((C.input t).evalReal y)) := by
  have hch := ruleValid_stage_chambers P C A hvalid y hc
  obtain ⟨_,_,_,_,_,_,hcuts,_⟩ := hvalid
  have hrows := (Enriched.decode_iff C y).mp hc |>.2.1
  rw [Enriched.nativeRows,equationCell_realSolution_iff] at hrows
  intro s t q
  have hs := (ActiveCutCells.realSolution_iff_original _ _ _ _ _).mpr (hch s).choose_spec
  have ht := (ActiveCutCells.realSolution_iff_original _ _ _ _ _).mpr (hch t).choose_spec
  rw [ActiveCutCells.original_minCut_return _ _ _ _ _ hs q,
    ActiveCutCells.original_minCut_return _ _ _ _ _ ht q]
  have hh := congrFun (hrows (s,t,q)) 0
  dsimp only [Enriched.selectedMap] at hh
  simpa only [Affine.evalReal_comp,linear_eval,
    cut_cost_sound _ _ _ ((hcuts s q).1),cut_cost_sound _ _ _ ((hcuts t q).1)] using hh

/-- Scope includes rational decoded witnesses by exact real cast, without using
rational feasibility as a surrogate for the all-real results above. -/
theorem rational_stage_chambers {K : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (C : Enriched labels K V E ID) (A : Annotation C)
    (hvalid : RuleValid P C A) (q : Fin (dimension K E) → ℚ)
    (hc : Motzkin.RealSolution C.decode (SourceFingerprintCells.realPoint q)) :
    ∀ s, ∃ h : ∀ i, CutValid (Code.stage C s) ((SourceFingerprintCells.properLabels labels).get i) (C.stages s i),
      ActiveCutCells.PositiveStrictRealization (graph (Code.stage C s)) (boundary (Code.stage C s))
        (fun i => region (Code.stage C s) ((SourceFingerprintCells.properLabels labels).get i))
        (modelPattern (Code.stage C s) (C.stages s) h)
        («prefix» (Nat.le_of_lt_succ (C.stageCount s).isLt) ((C.input s).evalReal (SourceFingerprintCells.realPoint q))) :=
  ruleValid_stage_chambers P C A hvalid _ hc

/-- Stored stage/cap/endpoint bits are not trusted: the witness makes them
true, and the checker identifies them with these concrete finite predicates. -/
theorem ruleValid_global_gates {K : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (C : Enriched labels K V E ID) (A : Annotation C)
    (hvalid : RuleValid P C A) (y : Fin (dimension K E) → ℝ)
    (hc : Motzkin.RealSolution C.decode y) :
    (∀ s, StageShape (Code.stage C s) (A.2.1 s) ∧
      (used (Code.stage C s)).card ≤ A.1.2.1.val ∧
      (Code.stage C s).2.1.1.val ≤ A.1.2.2.val) ∧
    StageShape (Code.target C) A.2.2.1 ∧
    C.1.1.val ≤ A.1.1.val ∧ endpointMatch C := by
  obtain ⟨hst,_,_,ht,hd,he,_,_⟩ := hvalid
  have hw := ((Enriched.decode_iff C y).mp hc).2.2.2.1
  dsimp only [Enriched.wordGate] at hw
  refine ⟨?_,?_,?_,?_⟩
  · intro s
    refine ⟨?_,?_,?_⟩
    · exact of_decide_eq_true ((hst s).2.2.2.1.symm.trans (hw.1 s).1)
    · exact of_decide_eq_true ((hst s).2.2.2.2.1.symm.trans (hw.1 s).2.1)
    · exact of_decide_eq_true ((hst s).2.2.2.2.2.symm.trans (hw.1 s).2.2)
  · exact of_decide_eq_true (ht.symm.trans hw.2.1)
  · exact of_decide_eq_true (hd.symm.trans hw.2.2.1)
  · exact of_decide_eq_true (he.symm.trans hw.2.2.2.2)

/-- A passing local checker and true decoded gate bits entail the recomputed
finite six-family structural, side, matching, and fixed-protocol predicates.
This is a finite model; it does not assert a nominal fresh-word realization. -/
theorem stepChecks_gates_sound {K : ℕ} {ID : Type*} [Fintype ID]
    (P : FixedInverseWordCells.Protocol ID) (C : Enriched labels K V E ID) (A : Annotation C)
    (j : Fin C.1.1.val) (hcheck : StepChecks P C A j)
    (hgate : C.stepGate j) (hprotocol : C.2.2.2.2.2.2.2.1 j = true) :
    ∃ (F : Local (V+4) E labels.length) (R : Compiled (V+4) E)
      (patch : FinitePatch (V+4)) (out : List (Pair (V+4))),
      Code.readLocal C (A.2.2.2 j) j = some F ∧
      compile F.input (Code.schema C j) = some R ∧
      finitePatch F (Code.schema C j) = some patch ∧
      normalizedEdges F R (C.steps j) = some out ∧
      ArithmeticValid F.input (Code.schema C j) (C.steps j) ∧
      GroupingValid (A.2.2.2 j) R (C.steps j) ∧
      (∀ r ∈ R.rows, r.1 ≠ r.2.1) ∧ Structural F (Code.schema C j) ∧
      Code.SideGate C j F ∧
      ((Code.schema C j).1 = 1 → (kept (C.steps j).2.2.1).length < F.input.length) ∧
      FiniteFrameMatch out (outputTerms F (Code.schema C j)) (Code.outputAlias C j)
        (Code.stepMatching C j) (kept (C.steps j).2.2.1).length
        (C.steps j).2.2.2.2.2.1 (Code.stage C (C.dst j)) ∧ ProtocolAt P C j patch := by
  dsimp only [StepChecks] at hcheck
  rcases hcheck with ⟨_,_,_,_,_,h⟩
  cases hF : Code.readLocal C (A.2.2.2 j) j with
  | none => simp only [hF] at h
  | some F =>
    cases hR : compile F.input (Code.schema C j) with
    | none => simp only [hF,hR] at h
    | some R =>
      cases hp : finitePatch F (Code.schema C j) with
      | none => simp only [hF,hR,hp] at h
      | some patch =>
        simp only [hF,hR,hp] at h
        rcases h with ⟨ha,hg,_,hn,hs,hside,hcount,hm⟩
        cases hout : normalizedEdges F R (C.steps j) with
        | none => simp only [hout] at hm
        | some out =>
          simp only [hout] at hm
          dsimp only [Enriched.stepGate] at hgate
          exact ⟨F,R,patch,out,rfl,hR,hp,hout,ha,hg,
            of_decide_eq_true (hn.symm.trans hgate.1),
            of_decide_eq_true (hs.symm.trans hgate.2.1),
            of_decide_eq_true (hside.symm.trans hgate.2.2.1),
            of_decide_eq_true (hcount.symm.trans hgate.2.2.2.1),
            of_decide_eq_true (hm.1.symm.trans hgate.2.2.2.2),
            of_decide_eq_true (hm.2.symm.trans hprotocol)⟩

theorem ordinalName_injective {A : ℕ} : Function.Injective (@ordinalName A) := by
  intro a b h
  have hh := congrArg String.length h
  simp only [ordinalName,String.length_append,String.length_ofList,List.length_append,
    List.length_replicate,List.length_cons,List.length_nil] at hh
  apply Fin.ext
  omega

def indexImage {α : Type*} [Fintype α] {B : ℕ} (h : Fintype.card α ≤ B) : Finset (Fin B) :=
  Finset.univ.image (index h)

theorem unindex_some_index {α : Type*} [Fintype α] {B : ℕ}
    (h : Fintype.card α ≤ B) (j : Fin B) (a : α) (ha : unindex h j = some a) : index h a = j := by
  dsimp only [unindex] at ha
  split_ifs at ha
  cases ha
  apply Fin.ext
  simp only [index,Equiv.apply_symm_apply]

theorem unindex_none_iff {α : Type*} [Fintype α] {B : ℕ}
    (h : Fintype.card α ≤ B) (j : Fin B) : unindex h j = none ↔ j ∉ indexImage h := by
  constructor
  · intro hn hm
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hm
    simp only [unindex_index,reduceCtorEq] at hn
  · intro hn
    cases hh : unindex h j with
    | none => rfl
    | some a =>
      exact False.elim (hn (Finset.mem_image.mpr
        ⟨a,Finset.mem_univ _,unindex_some_index h j a hh⟩))

theorem equivCode_partialBijection {α β : Type*} [Fintype α] [Fintype β] {B : ℕ}
    (e : α ≃ β) (hα : Fintype.card α ≤ B) (hβ : Fintype.card β ≤ B) :
    PartialBijection (indexImage hα) (indexImage hβ)
      (equivCode e hα hβ).1 (equivCode e hα hβ).2 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨index hβ (e a),Finset.mem_image.mpr ⟨e a,Finset.mem_univ _,rfl⟩,
      equivCode_forward e hα hβ a,
      (equivCode_inverse e hα hβ (e a)).trans
        (congrArg (fun z => some (index hα z)) (e.symm_apply_apply a))⟩
  · intro y hy
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨index hα (e.symm b),Finset.mem_image.mpr ⟨e.symm b,Finset.mem_univ _,rfl⟩,
      equivCode_inverse e hα hβ b,
      (equivCode_forward e hα hβ (e.symm b)).trans
        (congrArg (fun z => some (index hβ z)) (e.apply_symm_apply b))⟩
  · intro x hx
    change (unindex hα x).map (fun a => index hβ (e a))=none
    rw [(unindex_none_iff hα x).mpr hx]
    rfl
  · intro y hy
    change (unindex hβ y).map (fun b => index hα (e.symm b))=none
    rw [(unindex_none_iff hβ y).mpr hy]
    rfl

def indexedOrder {α : Type*} [Fintype α] {B : ℕ}
    (h : Fintype.card α ≤ B) (name : α → String) : OrderTable B := fun i j =>
  match unindex h i,unindex h j with
  | some a,some b => decide (name a < name b)
  | _,_ => false

@[simp] theorem indexedOrder_at {α : Type*} [Fintype α] {B : ℕ}
    (h : Fintype.card α ≤ B) (name : α → String) (a b : α) :
    indexedOrder h name (index h a) (index h b) = decide (name a < name b) := by
  simp only [indexedOrder,unindex_index]

theorem indexedOrder_valid {α : Type*} [Fintype α] {B : ℕ}
    (h : Fintype.card α ≤ B) (name : α → String) (hinj : Function.Injective name) :
    OrderValid (indexImage h) (indexedOrder h name) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    cases hi : unindex h i <;> simp [indexedOrder,hi]
  · intro i j hij
    cases hi : unindex h i with
    | none => simp only [indexedOrder,hi,Bool.false_eq_true] at hij
    | some a =>
      cases hj : unindex h j with
      | none => simp only [indexedOrder,hi,hj,Bool.false_eq_true] at hij
      | some b => exact ⟨Finset.mem_image.mpr ⟨a,Finset.mem_univ _,unindex_some_index h i a hi⟩,
          Finset.mem_image.mpr ⟨b,Finset.mem_univ _,unindex_some_index h j b hj⟩⟩
  · intro i hi j hj hne
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hj
    have hab : name a ≠ name b := fun he => hne (congrArg (index h) (hinj he))
    simpa only [indexedOrder_at,decide_eq_true_eq] using lt_or_gt_of_ne hab
  · intro i j hij
    cases hi : unindex h i <;> cases hj : unindex h j <;>
      simp only [indexedOrder,hi,hj,Bool.false_eq_true] at hij ⊢
    exact decide_eq_false (not_lt_of_ge (le_of_lt (of_decide_eq_true hij)))
  · intro i j k hij hjk
    cases hi : unindex h i <;> cases hj : unindex h j <;> cases hk : unindex h k <;>
      simp only [indexedOrder,hi,hj,hk,Bool.false_eq_true] at hij hjk ⊢
    exact decide_eq_true (lt_trans (of_decide_eq_true hij) (of_decide_eq_true hjk))

section ActualAnnotations
variable {N depth K V E : ℕ} {ID : Type*} [Fintype ID]
variable (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID))
variable (p : UniformWordCells.Patterns D) (hd : depth ≤ K)
variable (hg : ∀ s, (D.graph s).boundaries = D.labels ∧ TerminalValid (D.graph s))
variable (hb : ∀ s, (GraphAcceptance.nodes (D.graph s)).length ≤ V ∧ (D.graph s).weighted_edges.length ≤ E)
variable (hs : ∀ j, (D.step j).raw.schema.Selectors) (ht : TerminalValid D.target)
include hd hg hb hs ht

def annotate : Annotation (extract P D p hd hg hb hs ht) :=
  (clippedBounds K V E D.maxDepth D.maxVertices D.maxEdges,
   (fun s => indexedOrder (vertexBound (D.graph s) (hb s).1) Subtype.val),
   indexedOrder (vertexBound D.target (target_caps D hb).1) Subtype.val,
   (fun j => indexedOrder (localNames_bound (D.step j).raw.schema (hb (D.src j)).1) Subtype.val))

theorem actual_stage_order_pass : ∀ s,
    OrderValid (used (Code.stage (extract P D p hd hg hb hs ht) s))
      ((annotate P D p hd hg hb hs ht).2.1 s) := by
  intro s
  dsimp only [Code.stage,Code.target,extract,wordSymbol,annotate]
  rw [used_actual]
  exact indexedOrder_valid _ _ Subtype.val_injective

theorem actual_target_order_pass :
    OrderValid (used (Code.target (extract P D p hd hg hb hs ht)))
      (annotate P D p hd hg hb hs ht).2.2.1 := by
  dsimp only [Code.stage,Code.target,extract,wordSymbol,annotate]
  rw [used_actual]
  exact indexedOrder_valid _ _ Subtype.val_injective

/-- Actual local order passes on the actual local index image. Identifying
that image with Code.localActive is a separate binding proof, not assumed here. -/
theorem actual_local_order_image_pass (j : Fin depth) :
    OrderValid (indexImage (localNames_bound (D.step j).raw.schema (hb (D.src j)).1))
      ((annotate P D p hd hg hb hs ht).2.2.2 j) :=
  indexedOrder_valid _ _ Subtype.val_injective

theorem actual_global_cut_pass : GlobalCutChecks (extract P D p hd hg hb hs ht) := by
  intro s q
  refine ⟨cutValid_actual (D.graph s) D.labels (hg s).2 (hg s).1 (hb s).1 (hb s).2 _ _,?_⟩
  funext v
  dsimp only [extract,Enriched.stages,patternTable,cutTable,wordSymbol,chosenCode]
  simp only [Equiv.apply_symm_apply]

theorem actual_local_cut_pass (j : Fin depth) : LocalCutChecks (extract P D p hd hg hb hs ht) j := by
  have relabel_value : ∀ (g : Data) (labels : List String) (hl : g.boundaries=labels)
      (p : UniformSchemaEligibility.Cuts g) (q : Fin (SourceFingerprintCells.regionCount labels)),
      (relabelPattern labels hl p q).val =
        (p (Fin.cast (congrArg SourceFingerprintCells.regionCount hl).symm q)).val := by
    intro g labels hl p q
    subst labels
    rfl
  intro q
  refine ⟨cutValid_actual (D.graph (D.src j)) D.labels (hg (D.src j)).2 (hg (D.src j)).1
    (hb (D.src j)).1 (hb (D.src j)).2 _ _,?_⟩
  funext v
  dsimp only [extract,extractStep,Enriched.steps,Code.frozenStep,wordSymbol,stepSymbol,localChosenCode,
    patternTable,cutTable]
  exact (congrArg
    (fun t : CutGraph.Cut (SourceGraphDecoding.boundary (D.graph (D.src j)))
      (GraphAcceptance.region (D.graph (D.src j)) ((SourceFingerprintCells.properLabels D.labels).get q)) =>
      sideCode (vertexBound (D.graph (D.src j)) (hb (D.src j)).1) t.val v)
    ((enum _).apply_symm_apply (relabelPattern D.labels (hg (D.src j)).1 (p j) q))).trans
      (congrArg
        (fun f : Vertex (D.graph (D.src j)) → Bool =>
          sideCode (vertexBound (D.graph (D.src j)) (hb (D.src j)).1) f v)
        (relabel_value (D.graph (D.src j)) D.labels (hg (D.src j)).1 (p j) q))

theorem actual_frozen_groups_pass (j : Fin depth) : FrozenGroupsAgree (extract P D p hd hg hb hs ht) j :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem actual_used_card (s : Fin (depth+1)) :
    (used (Code.stage (extract P D p hd hg hb hs ht) s)).card = (GraphAcceptance.nodes (D.graph s)).length := by
  dsimp only [Code.stage,extract,wordSymbol]
  rw [used_actual]
  dsimp only [sourceIndex]
  rw [Finset.card_image_of_injective _ (index_injective (vertexBound _ (hb s).1)),
    Finset.card_univ,vertex_count]

theorem actual_budget_bits_pass :
    (∀ s,
      ((extract P D p hd hg hb hs ht).2.2.2.2.1 s).2.1 =
        decide ((used (Code.stage (extract P D p hd hg hb hs ht) s)).card ≤
          (annotate P D p hd hg hb hs ht).1.2.1.val) ∧
      ((extract P D p hd hg hb hs ht).2.2.2.2.1 s).2.2 =
        decide ((Code.stage (extract P D p hd hg hb hs ht) s).2.1.1.val ≤
          (annotate P D p hd hg hb hs ht).1.2.2.val)) ∧
    (extract P D p hd hg hb hs ht).2.2.2.2.2.2.1 =
      decide (depth ≤ (annotate P D p hd hg hb hs ht).1.1.val) := by
  constructor
  · intro s
    constructor
    · rw [actual_used_card P D p hd hg hb hs ht s]
      change decide (totalVertices (BoundedWordCells.stageTemplate (D.graph s)) ≤ D.maxVertices) =
        decide ((GraphAcceptance.nodes (D.graph s)).length ≤ min D.maxVertices V)
      rw [← (source_counts _ _ _ (BoundedWordCells.stage_presents _)).1]
      simp only [clipped_vertex_iff (hb s).1]
    · change decide ((D.graph s).weighted_edges.length ≤ D.maxEdges) =
        decide ((D.graph s).weighted_edges.length ≤ min D.maxEdges E)
      simp only [clipped_edge_iff (hb s).2]
  · change decide (depth ≤ D.maxDepth) = decide (depth ≤ min D.maxDepth K)
    simp only [clipped_depth_iff hd]
end ActualAnnotations

/-! PRECISE UNPAID BRIDGES. No theorem extract_passes_RuleValid is asserted.
The actual local/source/output alias bindings, finite name-order transport of
all six compiler branches/normalized key order, recomputed structural/side and
matching gates, finite optional-color/protocol correspondence, and canonical
zero-rendering key return remain to be proved for extraction. A later reverse
return must realize the checked finite models as an actual fresh legal word
and preserve the external endpoint; rational feasibility alone is not CONNECT.
P4420 already owns the forward fresh-path/Word presentation and bounded fixed
protocol coverage, and is not duplicated. No full COVERAGE/DECISION claim. -/
end SixBirdsQGGR.Moves.RuleCodeValidation
