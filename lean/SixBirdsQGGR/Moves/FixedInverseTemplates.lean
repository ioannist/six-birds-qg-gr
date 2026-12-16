import SixBirdsQGGR.Moves.BoundedWordCells

/-!
P4261 SOURCE ONLY. Globally fixed, scalar-free LOCAL inverse-template data.
Before/after lists are RAW LOCAL occurrences; ambient occurrences are omitted,
not restricted. Actual affine/min/sign/native/admission laws stay in P4252.
-/
noncomputable section
open scoped BigOperators Classical
namespace SixBirdsQGGR.Moves.FixedInverseTemplates
open SixBirdsQGGR.Moves SourceGraphDecoding
open ConcreteAffineMoves ModuleUniqueBranches FreshAffineSchema

inductive Family where
  | series | module | zeroColumn | inseparable | delta | star
  deriving DecidableEq
abbrev Role := Fin 6 -- center, left, right, third, merged, interior
abbrev Pair := String × String

/-- Ordered raw endpoints, ordered labels and all terminal tuples; no weights. -/
structure Shape where
  edges : List Pair
  labels : List String
  terminals : List Pair
def erase (g : Data) : Shape :=
  ⟨g.weighted_edges.map (fun r => (r.left,r.right)),g.boundaries,g.boundary_nodes⟩

/-- Full-assignment choices, series min Boolean, leg weight indices and group
retention are deliberately absent: those are separate affine/sign branches. -/
inductive Choice where
  | series (center : String) (first second : ℕ)
  | module (interior : List String) (left right : String)
  | zeroColumn (occurrence : ℕ) (merged : String)
  | inseparable (left right merged : String)
  | delta (first second third center : String)
  | star (center first second third : String)
  deriving DecidableEq
def eraseSchema {g : Data} : FreshAffineSchema.Schema g → Choice
  | .series z i j _ => .series z i.val j.val
  | .module M u v _ => .module M u v
  | .zeroColumn i z => .zeroColumn i.val z
  | .inseparable u v z => .inseparable u v z
  | .delta u v w z _ _ _ => .delta u v w z
  | .star z u v w _ _ _ => .star z u v w

structure Patch where
  family : Family
  before : List Pair
  after : List Pair
  roles : Role → Finset String
  terminalBefore : Finset String
  terminalAfter : Finset String
def endpoints (rs : List Pair) : Finset String := (rs.flatMap (fun p => [p.1,p.2])).toFinset
def Patch.support (p : Patch) : Finset String :=
  endpoints p.before ∪ endpoints p.after ∪ Finset.univ.biUnion p.roles
abbrev Patch.Vertex (p : Patch) := {x : String // x ∈ p.support}

def incident (z : String) (p : Pair) : Bool := p.1 == z || p.2 == z
def touches (M : List String) (p : Pair) : Bool := M.contains p.1 || M.contains p.2
def pairPatch (u v : String) (p : Pair) : Bool := incident u p || incident v p
def key (p : Pair) : Pair := (min p.1 p.2,max p.1 p.2)
def triangle (u v w : String) (p : Pair) : Bool :=
  key p == (u,v) || key p == (u,w) || key p == (v,w)
def other (z : String) (p : Pair) : String := if p.1 = z then p.2 else p.1
def rename (u v z x : String) : String := if x = u ∨ x = v then z else x
def renamed (rs : List Pair) (u v z : String) : List Pair :=
  (rs.map (fun p => (rename u v z p.1,rename u v z p.2))).filter (fun p => p.1 != p.2)
def terminalNodes (s : Shape) : Finset String := (s.terminals.map Prod.snd).toFinset
def outputTerminals (s : Shape) (f : String → String) : Finset String :=
  ((if s.terminals.isEmpty then s.labels.map (fun x => (x,x))
    else s.terminals.map (fun p => (p.1,f p.2))).map Prod.snd).toFinset
def roles (center left right third merged : Finset String) (interior : List String) : Role → Finset String :=
  ![center,left,right,third,merged,interior.toFinset]
def patch (s : Shape) (family : Family) (before after : List Pair)
    (r : Role → Finset String) (f : String → String := id) : Patch :=
  ⟨family,before,after,r,terminalNodes s,outputTerminals s f⟩
def splitPatch (s : Shape) (family : Family) (u v z : String) : Patch :=
  let rs := s.edges.filter (pairPatch u v)
  patch s family rs (renamed rs u v z) (roles ∅ {u} {v} ∅ {z} []) (rename u v z)

/-- Every edge meeting the local patch is retained, including parallel raw
occurrences. Ambient edges outside that filter remain arbitrary. -/
def footprint (s : Shape) : Choice → Option Patch
  | .series z i j => do
      let a ← s.edges[i]?
      let b ← s.edges[j]?
      pure (patch s .series (s.edges.filter (incident z)) [(other z a,other z b)]
        (roles {z} {other z a} {other z b} ∅ ∅ []))
  | .module M u v => some (patch s .module (s.edges.filter (touches M)) [(u,v)]
      (roles ∅ {u} {v} ∅ ∅ M))
  | .zeroColumn i z => do
      let a ← s.edges[i]?
      pure (splitPatch s .zeroColumn a.1 a.2 z)
  | .inseparable u v z => some (splitPatch s .inseparable u v z)
  | .delta u v w z => some (patch s .delta (s.edges.filter (triangle u v w))
      [(u,z),(v,z),(w,z)] (roles {z} {u} {v} {w} ∅ []))
  | .star z u v w => some (patch s .star (s.edges.filter (incident z))
      [(u,v),(u,w),(v,w)] (roles {z} {u} {v} {w} ∅ []))

/-- Finite local combinatorial DATA, fixed once for the entire protocol.
Optional terminal colors permit unrestricted gateway/port terminal status:
None is a wildcard; Some b explicitly declares that local structural color.
There are NO capacity, active-cut, sign, feasibility or admission fields. -/
structure Template where
  family : Family
  vertices : ℕ
  inputs : ℕ
  outputs : ℕ
  inputLeft : Fin inputs → Fin vertices
  inputRight : Fin inputs → Fin vertices
  outputLeft : Fin outputs → Fin vertices
  outputRight : Fin outputs → Fin vertices
  roles : Role → Finset (Fin vertices)
  terminalBefore : Fin vertices → Option Bool
  terminalAfter : Fin vertices → Option Bool

def ColorMatch (color : Option Bool) (actual : Bool) : Prop :=
  ∀ b, color = some b → actual = b
def PortPermutation (f : Family) (e : Role ≃ Role) : Prop :=
  e 0 = 0 ∧ e 4 = 4 ∧ e 5 = 5 ∧
    match f with | .delta | .star => True | _ => e 3 = 3
def Choices (T : Template) (p : Patch) :=
  (Role ≃ Role) × (Fin T.vertices ≃ p.Vertex) × (Fin T.inputs ≃ Fin p.before.length) ×
    (Fin T.outputs ≃ Fin p.after.length)
instance choicesFintype (T : Template) (p : Patch) : Fintype (Choices T p) := by
  unfold Choices
  infer_instance

/-- Whole local occurrence bijections, role-set membership transport and
optional terminal colors. No whole ambient graph or scalar is compared. -/
def Compatible (T : Template) (p : Patch) (c : Choices T p) : Prop :=
  T.family = p.family ∧ PortPermutation T.family c.1 ∧
  (∀ r v, v ∈ T.roles r ↔ (c.2.1 v).val ∈ p.roles (c.1 r)) ∧
  (∀ v, ColorMatch (T.terminalBefore v) (decide ((c.2.1 v).val ∈ p.terminalBefore)) ∧
    ColorMatch (T.terminalAfter v) (decide ((c.2.1 v).val ∈ p.terminalAfter))) ∧
  (∀ i, let a := p.before.get (c.2.2.1 i)
    (((c.2.1 (T.inputLeft i)).val = a.1 ∧ (c.2.1 (T.inputRight i)).val = a.2) ∨
      ((c.2.1 (T.inputLeft i)).val = a.2 ∧ (c.2.1 (T.inputRight i)).val = a.1))) ∧
  ∀ i, let a := p.after.get (c.2.2.2 i)
    (((c.2.1 (T.outputLeft i)).val = a.1 ∧ (c.2.1 (T.outputRight i)).val = a.2) ∨
      ((c.2.1 (T.outputLeft i)).val = a.2 ∧ (c.2.1 (T.outputRight i)).val = a.1))
def MatchesPatch (T : Template) (p : Patch) : Prop := ∃ c : Choices T p, Compatible T p c
def Matches (T : Template) (s : Shape) (q : Choice) : Prop :=
  ∃ p, footprint s q = some p ∧ MatchesPatch T p

theorem matches_iff_finite (T : Template) (p : Patch) :
    MatchesPatch T p ↔ ∃ c ∈ (Finset.univ : Finset (Choices T p)), Compatible T p c := by
  simp only [MatchesPatch,Finset.mem_univ,true_and]

theorem get_endpoints (rs : List Pair) (i : Fin rs.length) :
    (rs.get i).1 ∈ endpoints rs ∧ (rs.get i).2 ∈ endpoints rs := by
  constructor
  all_goals
    apply List.mem_toFinset.mpr
    apply List.mem_flatMap.mpr
    exact ⟨rs.get i,List.get_mem _ _,by simp⟩
def beforeLeft (p : Patch) (i : Fin p.before.length) : p.Vertex :=
  ⟨(p.before.get i).1,by
    simp only [Patch.support,Finset.mem_union]
    exact Or.inl (Or.inl (get_endpoints p.before i).1)⟩
def beforeRight (p : Patch) (i : Fin p.before.length) : p.Vertex :=
  ⟨(p.before.get i).2,by
    simp only [Patch.support,Finset.mem_union]
    exact Or.inl (Or.inl (get_endpoints p.before i).2)⟩
def afterLeft (p : Patch) (i : Fin p.after.length) : p.Vertex :=
  ⟨(p.after.get i).1,by
    simp only [Patch.support,Finset.mem_union]
    exact Or.inl (Or.inr (get_endpoints p.after i).1)⟩
def afterRight (p : Patch) (i : Fin p.after.length) : p.Vertex :=
  ⟨(p.after.get i).2,by
    simp only [Patch.support,Finset.mem_union]
    exact Or.inl (Or.inr (get_endpoints p.after i).2)⟩

/-- Every concrete local footprint has a scalar-free abstract finite template.
This is not a claim that a selected fixed protocol contains every such template.
-/
def abstractPatch (p : Patch) : Template where
  family := p.family
  vertices := Fintype.card p.Vertex
  inputs := p.before.length
  outputs := p.after.length
  inputLeft := fun i => (AffineWordCells.enum p.Vertex).symm (beforeLeft p i)
  inputRight := fun i => (AffineWordCells.enum p.Vertex).symm (beforeRight p i)
  outputLeft := fun i => (AffineWordCells.enum p.Vertex).symm (afterLeft p i)
  outputRight := fun i => (AffineWordCells.enum p.Vertex).symm (afterRight p i)
  roles := fun r => Finset.univ.filter (fun i => (AffineWordCells.enum p.Vertex i).val ∈ p.roles r)
  terminalBefore := fun i => some (decide ((AffineWordCells.enum p.Vertex i).val ∈ p.terminalBefore))
  terminalAfter := fun i => some (decide ((AffineWordCells.enum p.Vertex i).val ∈ p.terminalAfter))
theorem abstractPatch_matches (p : Patch) : MatchesPatch (abstractPatch p) p := by
  refine ⟨(Equiv.refl _,AffineWordCells.enum p.Vertex,Equiv.refl _,Equiv.refl _),rfl,?_,?_,?_,?_,?_⟩
  · refine ⟨rfl,rfl,rfl,?_⟩
    change (match p.family with | .delta | .star => True | _ => (3 : Role) = 3)
    cases p.family <;> trivial
  · intro r v
    simp only [abstractPatch,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.refl_apply]
  · intro v
    constructor <;> intro b hb
    all_goals exact Option.some.inj hb
  · intro i
    exact Or.inl ⟨congrArg Subtype.val ((AffineWordCells.enum p.Vertex).apply_symm_apply (beforeLeft p i)),
      congrArg Subtype.val ((AffineWordCells.enum p.Vertex).apply_symm_apply (beforeRight p i))⟩
  · intro i
    exact Or.inl ⟨congrArg Subtype.val ((AffineWordCells.enum p.Vertex).apply_symm_apply (afterLeft p i)),
      congrArg Subtype.val ((AffineWordCells.enum p.Vertex).apply_symm_apply (afterRight p i))⟩
theorem footprint_congr {s t : Shape} {q r : Choice} (hs : s = t) (hq : q = r) :
    footprint s q = footprint t r := by rw [hs,hq]
theorem matches_congr (T : Template) {s t : Shape} {q r : Choice} (hs : s = t) (hq : q = r) :
    Matches T s q ↔ Matches T t r := by rw [hs,hq]

def reweight (g : Data) (w : Occurrence g → ℚ) : Data :=
  { g with weighted_edges := (actualFrame g).rows w }
theorem erase_reweight (g : Data) (w : Occurrence g → ℚ) : erase (reweight g w) = erase g := by
  have he : ((actualFrame g).rows w).map (fun r => (r.left,r.right)) =
      g.weighted_edges.map (fun r => (r.left,r.right)) := by
    calc
      ((actualFrame g).rows w).map (fun r => (r.left,r.right)) =
          ((actualFrame g).rows (actualWeights g)).map (fun r => (r.left,r.right)) := by
        dsimp only [ConcreteAffineMoves.Frame.rows]
        simp only [List.map_ofFn,Function.comp_def]
      _ = g.weighted_edges.map (fun r => (r.left,r.right)) :=
        congrArg (List.map (fun r : Row => (r.left,r.right))) (actualFrame_rows g)
  exact congrArg (fun es => (⟨es,g.boundaries,g.boundary_nodes⟩ : Shape)) he

/-- Arbitrary rational reassignment, including negative/zero/tied values.
This is structural matching invariance, NOT preservation of source admission. -/
theorem matches_reweight (T : Template) (g : Data) (w : Occurrence g → ℚ) (q : Choice) :
    Matches T (erase (reweight g w)) q ↔ Matches T (erase g) q := by rw [erase_reweight]
theorem matches_weights_irrelevant (T : Template) (g h : Data)
    (hedges : g.weighted_edges.map (fun r => (r.left,r.right)) =
      h.weighted_edges.map (fun r => (r.left,r.right)))
    (hlabels : g.boundaries = h.boundaries) (hterm : g.boundary_nodes = h.boundary_nodes) (q : Choice) :
    Matches T (erase g) q ↔ Matches T (erase h) q := by
  have hs : erase g = erase h := by unfold erase; rw [hedges,hlabels,hterm]
  rw [hs]

theorem erase_lookup (g : Data) (i : Occurrence g) :
    (erase g).edges[i.val]? = some ((g.weighted_edges.get i).left,(g.weighted_edges.get i).right) := by
  simp only [erase,List.getElem?_map,List.getElem?_eq_getElem i.isLt,Option.map_some,List.get_eq_getElem]
theorem every_schema_footprint (g : Data) (s : FreshAffineSchema.Schema g) :
    ∃ p, footprint (erase g) (eraseSchema s) = some p := by
  cases s with
  | series z i j b =>
    simp only [eraseSchema,footprint,erase_lookup,Option.bind_some]
    exact ⟨_,rfl⟩
  | zeroColumn i z =>
    simp only [eraseSchema,footprint,erase_lookup,Option.bind_some]
    exact ⟨_,rfl⟩
  | module M u v j => exact ⟨_,rfl⟩
  | inseparable u v z => exact ⟨_,rfl⟩
  | delta u v w z a b c => exact ⟨_,rfl⟩
  | star z u v w a b c => exact ⟨_,rfl⟩

def addAmbient (s : Shape) (H : List Pair) : Shape := { s with edges := s.edges ++ H }
theorem filter_ambient (s : Shape) (H : List Pair) (p : Pair → Bool)
    (hH : ∀ a ∈ H, p a = false) : (addAmbient s H).edges.filter p = s.edges.filter p := by
  have he : H.filter p = [] := List.filter_eq_nil_iff.mpr (by
    intro a ha; simp only [hH a ha,Bool.false_eq_true,not_false_eq_true])
  simp only [addAmbient,List.filter_append,he,List.append_nil]

/-- Ambient port-pair edges ARE allowed for stars; only center-incident edges
are local. Thus these edges cannot silently become part of a fixed template. -/
theorem star_ambient (s : Shape) (H : List Pair) (z u v w : String)
    (hH : ∀ a ∈ H, incident z a = false) :
    footprint (addAmbient s H) (.star z u v w) = footprint s (.star z u v w) := by
  have hfilter : (s.edges ++ H).filter (incident z) = s.edges.filter (incident z) :=
    filter_ambient s H (incident z) hH
  simp only [footprint,patch,addAmbient,terminalNodes,outputTerminals,hfilter]
theorem module_ambient (s : Shape) (H : List Pair) (M : List String) (u v : String)
    (hH : ∀ a ∈ H, touches M a = false) :
    footprint (addAmbient s H) (.module M u v) = footprint s (.module M u v) := by
  have hfilter : (s.edges ++ H).filter (touches M) = s.edges.filter (touches M) :=
    filter_ambient s H (touches M) hH
  simp only [footprint,patch,addAmbient,terminalNodes,outputTerminals,hfilter]
theorem delta_ambient (s : Shape) (H : List Pair) (u v w z : String)
    (hH : ∀ a ∈ H, triangle u v w a = false) :
    footprint (addAmbient s H) (.delta u v w z) = footprint s (.delta u v w z) := by
  have hfilter : (s.edges ++ H).filter (triangle u v w) = s.edges.filter (triangle u v w) :=
    filter_ambient s H (triangle u v w) hH
  simp only [footprint,patch,addAmbient,terminalNodes,outputTerminals,hfilter]
theorem split_ambient (s : Shape) (H : List Pair) (f : Family) (u v z : String)
    (hH : ∀ a ∈ H, pairPatch u v a = false) :
    splitPatch (addAmbient s H) f u v z = splitPatch s f u v z := by
  have hfilter : (s.edges ++ H).filter (pairPatch u v) = s.edges.filter (pairPatch u v) :=
    filter_ambient s H (pairPatch u v) hH
  simp only [splitPatch,patch,addAmbient,terminalNodes,outputTerminals,hfilter]
theorem series_ambient (s : Shape) (H : List Pair) (z : String) (i j : ℕ)
    (hi : i < s.edges.length) (hj : j < s.edges.length)
    (hH : ∀ a ∈ H, incident z a = false) :
    footprint (addAmbient s H) (.series z i j) = footprint s (.series z i j) := by
  simp only [footprint,addAmbient,List.getElem?_append_left hi,List.getElem?_append_left hj]
  congr 1
  funext a
  congr 1
  funext b
  have hfilter : (s.edges ++ H).filter (incident z) = s.edges.filter (incident z) :=
    filter_ambient s H (incident z) hH
  simp only [hfilter,patch,addAmbient,terminalNodes,outputTerminals]

end SixBirdsQGGR.Moves.FixedInverseTemplates
