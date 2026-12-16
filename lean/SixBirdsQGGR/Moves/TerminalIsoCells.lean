import SixBirdsQGGR.Moves.ConcreteAffineMoves
import SixBirdsQGGR.Moves.TerminalFixedWeightedKey
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Basic

/-!
P4222 SOURCE ONLY, not compiler/axiom evidence or whole T7.CELLS acceptance.
Equality rows always use the SAME arbitrary real global vector. Source/key
specializations construct a real point from the original rational weights;
they never replace real feasibility by rational-witness feasibility.

Template endpoint/terminal/bijection data are finite combinatorial inputs.
No weighted-isomorphism law, native preservation, desired weight equality or
feasibility iff is a structural input field. Every occurrence is retained.
-/
noncomputable section
open scoped BigOperators Classical

namespace SixBirdsQGGR.Moves.TerminalIsoCells
open SixBirdsQGGR.Moves.AffineWordCells
open SixBirdsQGGR.Moves.ConcreteAffineMoves
open SixBirdsQGGR.Moves SourceGraphDecoding

/-- Endpoints of a fixed normalized branch, including every edge occurrence
and every terminal tuple. Normalized pair uniqueness/positivity is an application
condition, not a restriction needed for the affine encoding. -/
structure Template (n t : ℕ) where
  frame : ConcreteAffineMoves.Frame n
  orderedLabels : List String
  terminalLabel : Fin t → String
  terminalNode : Fin t → String

namespace Template
def terminalRows {n t : ℕ} (T : Template n t) : List (String × String) :=
  List.ofFn fun i => (T.terminalLabel i,T.terminalNode i)
def nodes {n t : ℕ} (T : Template n t) : Finset String :=
  (Finset.univ.image T.frame.left ∪ Finset.univ.image T.frame.right) ∪
    Finset.univ.image T.terminalNode
def terminalNodes {n t : ℕ} (T : Template n t) : Finset String :=
  Finset.univ.image T.terminalNode
abbrev Vertex {n t : ℕ} (T : Template n t) := {x : String // x ∈ T.nodes}

theorem mem_nodes {n t : ℕ} (T : Template n t) (x : String) : x ∈ T.nodes ↔
    (∃ i, T.frame.left i = x) ∨ (∃ i, T.frame.right i = x) ∨
      ∃ j, T.terminalNode j = x := by
  simp only [nodes,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
  tauto

def Presents {n t : ℕ} (T : Template n t) (g : Data) (w : Fin n → ℚ) : Prop :=
  g.boundaries = T.orderedLabels ∧ g.boundary_nodes = T.terminalRows ∧
    g.weighted_edges = T.frame.rows w

theorem support_of_presents {n t : ℕ} (T : Template n t) (g : Data) (w : Fin n → ℚ)
    (hg : T.Presents g w) : support g = T.nodes := by
  ext x
  rw [SourceGraphDecoding.mem_support,mem_nodes]
  simp only [hg.2.1,hg.2.2,terminalRows,ConcreteAffineMoves.Frame.rows,List.mem_ofFn]
  constructor
  · rintro (⟨p,⟨j,hj⟩,hp⟩ | ⟨r,⟨i,hi⟩,hr⟩)
    · exact Or.inr (Or.inr ⟨j,by simpa [← hj] using hp⟩)
    · rcases hr with hl | hr
      · exact Or.inl ⟨i,by simpa [← hi] using hl⟩
      · exact Or.inr (Or.inl ⟨i,by simpa [← hi] using hr⟩)
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩ | ⟨j,hj⟩)
    · exact Or.inr ⟨⟨T.frame.left i,T.frame.right i,w i⟩,⟨i,rfl⟩,Or.inl hi⟩
    · exact Or.inr ⟨⟨T.frame.left i,T.frame.right i,w i⟩,⟨i,rfl⟩,Or.inr hi⟩
    · exact Or.inl ⟨(T.terminalLabel j,T.terminalNode j),⟨j,rfl⟩,hj⟩
end Template

/-- Extend an ordinary finite support bijection to a total function only for
the String-based source interface. Outside support its arbitrary value is id.
The inverse is built from the inverse finite bijection, not an assumed law. -/
def extend {n t m u : ℕ} {T : Template n t} {U : Template m u}
    (e : T.Vertex ≃ U.Vertex) (x : String) : String :=
  if hx : x ∈ T.nodes then (e ⟨x,hx⟩).val else x

theorem extend_apply {n t m u : ℕ} {T : Template n t} {U : Template m u}
    (e : T.Vertex ≃ U.Vertex) (x : T.Vertex) : extend e x.val = (e x).val := by
  simp [extend,x.property]

def Choices {n t m u : ℕ} (T : Template n t) (U : Template m u) :=
  (T.Vertex ≃ U.Vertex) × (Fin n ≃ Fin m) × (Fin t ≃ Fin u)

instance choicesFintype {n t m u : ℕ} (T : Template n t) (U : Template m u) :
    Fintype (Choices T U) := by
  unfold Choices
  infer_instance

def Compatible {n t m u : ℕ} {T : Template n t} {U : Template m u}
    (c : Choices T U) : Prop :=
  T.orderedLabels = U.orderedLabels ∧
  (∀ j, T.terminalLabel j = U.terminalLabel (c.2.2 j) ∧
    extend c.1 (T.terminalNode j) = U.terminalNode (c.2.2 j)) ∧
  ∀ i,
    min (extend c.1 (T.frame.left i)) (extend c.1 (T.frame.right i)) =
      min (U.frame.left (c.2.1 i)) (U.frame.right (c.2.1 i)) ∧
    max (extend c.1 (T.frame.left i)) (extend c.1 (T.frame.right i)) =
      max (U.frame.left (c.2.1 i)) (U.frame.right (c.2.1 i))

def Matching {n t m u : ℕ} (T : Template n t) (U : Template m u) :=
  {c : Choices T U // Compatible c}
instance matchingFintype {n t m u : ℕ} (T : Template n t) (U : Template m u) :
    Fintype (Matching T U) := by
  unfold Matching
  infer_instance

/-- Every support/edge-occurrence/terminal-occurrence bijection occurs in this
finite carrier. Filtering is solely by endpoint/terminal combinatorics. -/
def allChoices {n t m u : ℕ} (T : Template n t) (U : Template m u) :
    Finset (Choices T U) := Finset.univ.filter Compatible

theorem mem_allChoices_iff {n t m u : ℕ} {T : Template n t} {U : Template m u}
    (c : Choices T U) : c ∈ allChoices T U ↔ Compatible c := by
  simp [allChoices]

theorem ordinary_bijections_covered {n t m u : ℕ} {T : Template n t} {U : Template m u}
    (v : T.Vertex ≃ U.Vertex) (e : Fin n ≃ Fin m) (a : Fin t ≃ Fin u)
    (hc : Compatible (T := T) (U := U) (v,e,a)) :
    ∃ c : Matching T U, c.val = (v,e,a) := ⟨⟨(v,e,a),hc⟩,rfl⟩

def reindex {N n m : ℕ} (e : Fin n ≃ Fin m) (A : Affine N m) : Affine N n where
  coeff := fun i => A.coeff (e i)
  bias := fun i => A.bias (e i)

@[simp] theorem reindex_eval {N n m : ℕ} (e : Fin n ≃ Fin m) (A : Affine N m)
    (x : Fin N → ℝ) (i : Fin n) : (reindex e A).evalReal x i = A.evalReal x (e i) := rfl

/-- Explicit equality rows L_i-R_edge(i), with bound bias(R_edge(i))-bias(L_i).
The cell introduces no new variables and does not drop repeated occurrences. -/
def cell {N n t m u : ℕ} {T : Template n t} {U : Template m u}
    (c : Matching T U) (L : Affine N n) (R : Affine N m) : Motzkin.Cell N 0 0 n where
  weakCoeffs := fun i => Fin.elim0 i
  weakBounds := fun i => Fin.elim0 i
  strictCoeffs := fun i => Fin.elim0 i
  strictBounds := fun i => Fin.elim0 i
  eqCoeffs := fun i l => L.coeff i l - R.coeff (c.val.2.1 i) l
  eqBounds := fun i => R.bias (c.val.2.1 i) - L.bias i

theorem cell_realSolution_iff {N n t m u : ℕ} {T : Template n t} {U : Template m u}
    (c : Matching T U) (L : Affine N n) (R : Affine N m) (x : Fin N → ℝ) :
    Motzkin.RealSolution (cell c L R) x ↔
      ∀ i, L.evalReal x i = R.evalReal x (c.val.2.1 i) := by
  constructor
  · rintro ⟨_,_,he⟩ i
    exact (affine_equation_row L (reindex c.val.2.1 R) i x).mp (he i)
  · intro h
    refine ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
    intro i
    exact (affine_equation_row L (reindex c.val.2.1 R) i x).mpr (h i)

theorem zero_edge_cell {N t m u : ℕ} {T : Template 0 t} {U : Template m u}
    (c : Matching T U) (L : Affine N 0) (R : Affine N m) (x : Fin N → ℝ) :
    Motzkin.RealSolution (cell c L R) x := by
  rw [cell_realSolution_iff]
  intro i
  exact Fin.elim0 i

theorem cell_equationCell_iff {N n t m u : ℕ} {T : Template n t} {U : Template m u}
    (c : Matching T U) (L : Affine N n) (R : Affine N m) (x : Fin N → ℝ) :
    Motzkin.RealSolution (cell c L R) x ↔
      Motzkin.RealSolution (equationCell (fun _ : Unit => L)
        (fun _ : Unit => reindex c.val.2.1 R)) x := by
  simp only [cell_realSolution_iff,equationCell_realSolution_iff]
  constructor
  · intro h _
    exact funext h
  · intro h i
    exact congrFun (h ()) i

theorem cell_coverage_iff {N n t m u : ℕ} {T : Template n t} {U : Template m u}
    (L : Affine N n) (R : Affine N m) (x : Fin N → ℝ) :
    (∃ c : Matching T U, Motzkin.RealSolution (cell c L R) x) ↔
      ∃ c : Choices T U, c ∈ allChoices T U ∧
        ∀ i, L.evalReal x i = R.evalReal x (c.2.1 i) := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c.val,(mem_allChoices_iff _).mpr c.property,(cell_realSolution_iff c L R x).mp hc⟩
  · rintro ⟨c,hc,he⟩
    exact ⟨⟨c,(mem_allChoices_iff _).mp hc⟩,(cell_realSolution_iff _ L R x).mpr he⟩

/-- Reindexing a complete finite tuple preserves every occurrence, including
repeated equal values. No nodup or positive dimension premise is used. -/
theorem ofFn_perm_of_equiv {α : Type*} {n m : ℕ} (e : Fin n ≃ Fin m)
    (a : Fin n → α) (b : Fin m → α) (he : ∀ i, a i = b (e i)) :
    (List.ofFn a).Perm (List.ofFn b) := by
  have hnm : n = m := by simpa using Fintype.card_congr e
  subst m
  have ha : a = b ∘ e := funext he
  rw [ha]
  exact Equiv.Perm.ofFn_comp_perm e b

def leftProjection (n m : ℕ) : Affine (n+m) n :=
  linear fun i => unitRow (finSumFinEquiv (Sum.inl i))
def rightProjection (n m : ℕ) : Affine (n+m) m :=
  linear fun j => unitRow (finSumFinEquiv (Sum.inr j))
def jointReal {n m : ℕ} (a : Fin n → ℚ) (b : Fin m → ℚ) : Fin (n+m) → ℝ :=
  fun l => (finSumFinEquiv.symm l).elim (fun i => (a i : ℝ)) (fun j => (b j : ℝ))

@[simp] theorem leftProjection_joint {n m : ℕ} (a : Fin n → ℚ) (b : Fin m → ℚ) (i : Fin n) :
    (leftProjection n m).evalReal (jointReal a b) i = (a i : ℝ) := by
  simp [leftProjection,jointReal]
@[simp] theorem rightProjection_joint {n m : ℕ} (a : Fin n → ℚ) (b : Fin m → ℚ) (j : Fin m) :
    (rightProjection n m).evalReal (jointReal a b) j = (b j : ℝ) := by
  simp [rightProjection,jointReal]

theorem source_weights_iff {n t m u : ℕ} {T : Template n t} {U : Template m u}
    (c : Matching T U) (a : Fin n → ℚ) (b : Fin m → ℚ) :
    Motzkin.RealSolution (cell c (leftProjection n m) (rightProjection n m)) (jointReal a b) ↔
      ∀ i, a i = b (c.val.2.1 i) := by
  rw [cell_realSolution_iff]
  simp only [leftProjection_joint,rightProjection_joint,Rat.cast_inj]

/-- Source soundness. The weight equality is DERIVED from the encoded rows at
the constructed original source point; the source presentation is merely the
input endpoint/terminal/weight data. -/
def sourceIso {n t m u : ℕ} {T : Template n t} {U : Template m u}
    (c : Matching T U) (g h : Data) (a : Fin n → ℚ) (b : Fin m → ℚ)
    (hg : T.Presents g a) (hh : U.Presents h b)
    (hcell : Motzkin.RealSolution (cell c (leftProjection n m) (rightProjection n m)) (jointReal a b)) :
    TerminalFixedWeightedKey.WeightedIso g h := by
  have hsG := T.support_of_presents g a hg
  have hsH := U.support_of_presents h b hh
  have hw := (source_weights_iff c a b).mp hcell
  let v := c.val.1
  have hterm : (TerminalFixedWeightedKey.mapTerminals g (extend v)).Perm h.boundary_nodes := by
    rw [TerminalFixedWeightedKey.mapTerminals,hg.2.1,hh.2.1]
    simp only [Template.terminalRows,List.map_ofFn]
    apply ofFn_perm_of_equiv c.val.2.2
    intro j
    exact Prod.ext (c.property.2.1 j).1 (c.property.2.1 j).2
  have hedges : (TerminalFixedWeightedKey.mapRows g (extend v)).Perm (TerminalFixedWeightedKey.rows h) := by
    rw [TerminalFixedWeightedKey.mapRows,TerminalFixedWeightedKey.rows,hg.2.2,hh.2.2]
    simp only [ConcreteAffineMoves.Frame.rows,List.map_ofFn]
    apply ofFn_perm_of_equiv c.val.2.1
    intro i
    change (⟨min (extend v (T.frame.left i)) (extend v (T.frame.right i)),
      max (extend v (T.frame.left i)) (extend v (T.frame.right i)),a i⟩ : Row) =
      ⟨min (U.frame.left (c.val.2.1 i)) (U.frame.right (c.val.2.1 i)),
       max (U.frame.left (c.val.2.1 i)) (U.frame.right (c.val.2.1 i)),b (c.val.2.1 i)⟩
    rw [(c.property.2.2 i).1,(c.property.2.2 i).2,hw i]
  refine ⟨extend v,extend v.symm,?_,?_,?_,?_,hg.1.trans (c.property.1.trans hh.1.symm),hterm,hedges⟩
  · intro x hx
    have hx' : x ∈ T.nodes := hsG ▸ hx
    rw [hsH]
    simpa only [extend,dif_pos hx'] using (v ⟨x,hx'⟩).property
  · intro y hy
    have hy' : y ∈ U.nodes := hsH ▸ hy
    rw [hsG]
    simpa only [extend,dif_pos hy'] using (v.symm ⟨y,hy'⟩).property
  · intro x hx
    have hx' : x ∈ T.nodes := hsG ▸ hx
    have he := congrArg Subtype.val (v.symm_apply_apply ⟨x,hx'⟩)
    change extend v.symm (extend v (⟨x,hx'⟩ : T.Vertex).val) = x
    rw [extend_apply,extend_apply]
    exact he
  · intro y hy
    have hy' : y ∈ U.nodes := hsH ▸ hy
    have he := congrArg Subtype.val (v.apply_symm_apply ⟨y,hy'⟩)
    change extend v (extend v.symm (⟨y,hy'⟩ : U.Vertex).val) = y
    rw [extend_apply,extend_apply]
    exact he

section OccurrenceCoverage
variable {α : Type*} [BEq α] [LawfulBEq α]

def permIndexEquiv {xs ys : List α} (hp : xs.Perm ys) : Fin xs.length ≃ Fin ys.length where
  toFun := hp.idxBij
  invFun := hp.symm.idxBij
  left_inv := fun i => hp.idxBij_symm_idxBij
  right_inv := fun j => hp.idxBij_idxBij_symm

def ofFnPermEquiv {n m : ℕ} {a : Fin n → α} {b : Fin m → α}
    (hp : (List.ofFn a).Perm (List.ofFn b)) : Fin n ≃ Fin m :=
  (finCongr (List.length_ofFn (f := a)).symm).trans
    ((permIndexEquiv hp).trans (finCongr (List.length_ofFn (f := b))))

theorem ofFnPermEquiv_value {n m : ℕ} {a : Fin n → α} {b : Fin m → α}
    (hp : (List.ofFn a).Perm (List.ofFn b)) (i : Fin n) :
    b (ofFnPermEquiv hp i) = a i := by
  have hv := hp.getElem_idxBij_eq_getElem (Fin.cast (List.length_ofFn (f := a)).symm i)
  simpa only [ofFnPermEquiv,permIndexEquiv,Equiv.trans_apply,finCongr_apply,
    List.getElem_ofFn] using hv
end OccurrenceCoverage

/-- Reverse coverage of the actual source relation. The target WeightedIso is
the premise of the reverse IMPLICATION only; it is not a Matching field.
Its support bijection and both occurrence permutations construct a finite
choice, then its actual scalar equalities prove the encoded rows. -/
theorem sourceIso_covered {n t m u : ℕ} {T : Template n t} {U : Template m u}
    (g h : Data) (a : Fin n → ℚ) (b : Fin m → ℚ)
    (hg : T.Presents g a) (hh : U.Presents h b)
    (i : TerminalFixedWeightedKey.WeightedIso g h) :
    ∃ c : Matching T U,
      Motzkin.RealSolution (cell c (leftProjection n m) (rightProjection n m)) (jointReal a b) := by
  have hsG := T.support_of_presents g a hg
  have hsH := U.support_of_presents h b hh
  let v : T.Vertex ≃ U.Vertex :=
    { toFun := fun x => ⟨i.map x.val,by rw [← hsH]; exact i.map_mem _ (hsG.symm ▸ x.property)⟩
      invFun := fun y => ⟨i.inv y.val,by rw [← hsG]; exact i.inv_mem _ (hsH.symm ▸ y.property)⟩
      left_inv := fun x => Subtype.ext (i.left_inv _ (hsG.symm ▸ x.property))
      right_inv := fun y => Subtype.ext (i.right_inv _ (hsH.symm ▸ y.property)) }
  have hv (x : String) (hx : x ∈ T.nodes) : extend v x = i.map x := by
    simpa only [extend,dif_pos hx] using
      (show (v ⟨x,hx⟩).val = i.map x from rfl)
  let ta : Fin t → String × String := fun j => (T.terminalLabel j,i.map (T.terminalNode j))
  let tb : Fin u → String × String := fun j => (U.terminalLabel j,U.terminalNode j)
  have hpT : (List.ofFn ta).Perm (List.ofFn tb) := by
    have ht := i.terminal_rows
    simpa only [TerminalFixedWeightedKey.mapTerminals,hg.2.1,hh.2.1,
      Template.terminalRows,List.map_ofFn,ta,tb] using ht
  let terminalEquiv := ofFnPermEquiv hpT
  let ea : Fin n → Row := fun k => TerminalFixedWeightedKey.mapRow i.map
    ⟨T.frame.left k,T.frame.right k,a k⟩
  let eb : Fin m → Row := fun k => TerminalFixedWeightedKey.normRow
    ⟨U.frame.left k,U.frame.right k,b k⟩
  have hpE : (List.ofFn ea).Perm (List.ofFn eb) := by
    have he := i.edge_rows
    simpa only [TerminalFixedWeightedKey.mapRows,TerminalFixedWeightedKey.rows,hg.2.2,hh.2.2,
      ConcreteAffineMoves.Frame.rows,List.map_ofFn,ea,eb] using he
  let ae := ofFnPermEquiv hpE
  let choice : Choices T U := (v,ae,terminalEquiv)
  have hc : Compatible choice := by
    refine ⟨hg.1.symm.trans (i.ordered_labels.trans hh.1),?_,?_⟩
    · intro j
      have ht := ofFnPermEquiv_value hpT j
      have hx : T.terminalNode j ∈ T.nodes :=
        (T.mem_nodes _).mpr (Or.inr (Or.inr ⟨j,rfl⟩))
      constructor
      · exact (congrArg Prod.fst ht).symm
      · change extend v (T.terminalNode j) = U.terminalNode (terminalEquiv j)
        rw [hv _ hx]
        exact (congrArg Prod.snd ht).symm
    · intro k
      have he := ofFnPermEquiv_value hpE k
      have hl : T.frame.left k ∈ T.nodes := (T.mem_nodes _).mpr (Or.inl ⟨k,rfl⟩)
      have hr : T.frame.right k ∈ T.nodes := (T.mem_nodes _).mpr (Or.inr (Or.inl ⟨k,rfl⟩))
      change min (extend v (T.frame.left k)) (extend v (T.frame.right k)) = _ ∧
        max (extend v (T.frame.left k)) (extend v (T.frame.right k)) = _
      rw [hv _ hl,hv _ hr]
      exact ⟨(congrArg Row.left he).symm,(congrArg Row.right he).symm⟩
  refine ⟨⟨choice,hc⟩,(source_weights_iff _ a b).mpr ?_⟩
  intro k
  exact (congrArg Row.weight (ofFnPermEquiv_value hpE k)).symm

theorem source_coverage_iff {n t m u : ℕ} {T : Template n t} {U : Template m u}
    (g h : Data) (a : Fin n → ℚ) (b : Fin m → ℚ)
    (hg : T.Presents g a) (hh : U.Presents h b) :
    (∃ c : Matching T U,
      Motzkin.RealSolution (cell c (leftProjection n m) (rightProjection n m)) (jointReal a b)) ↔
        Nonempty (TerminalFixedWeightedKey.WeightedIso g h) := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨sourceIso c g h a b hg hh hc⟩
  · rintro ⟨i⟩
    exact sourceIso_covered g h a b hg hh i

theorem source_key_return {n t m u : ℕ} {T : Template n t} {U : Template m u}
    (c : Matching T U) (g h : Data) (a : Fin n → ℚ) (b : Fin m → ℚ)
    (hg : T.Presents g a) (hh : U.Presents h b) (vg : TerminalValid g) (vh : TerminalValid h)
    (hcell : Motzkin.RealSolution (cell c (leftProjection n m) (rightProjection n m)) (jointReal a b)) :
    TerminalFixedWeightedKey.literalSourceKey g = TerminalFixedWeightedKey.literalSourceKey h := by
  exact (TerminalFixedWeightedKey.literal_key_eq_iff g h vg vh).mpr ⟨sourceIso c g h a b hg hh hcell⟩

theorem source_key_iff_cell_coverage {n t m u : ℕ} {T : Template n t} {U : Template m u}
    (g h : Data) (a : Fin n → ℚ) (b : Fin m → ℚ)
    (hg : T.Presents g a) (hh : U.Presents h b) (vg : TerminalValid g) (vh : TerminalValid h) :
    TerminalFixedWeightedKey.literalSourceKey g = TerminalFixedWeightedKey.literalSourceKey h ↔
      ∃ c : Matching T U,
        Motzkin.RealSolution (cell c (leftProjection n m) (rightProjection n m)) (jointReal a b) := by
  rw [TerminalFixedWeightedKey.literal_key_eq_iff g h vg vh]
  exact (source_coverage_iff g h a b hg hh).symm

end SixBirdsQGGR.Moves.TerminalIsoCells
