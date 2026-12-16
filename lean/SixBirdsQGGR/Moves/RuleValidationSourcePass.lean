import SixBirdsQGGR.Moves.RuleCodeValidation

/-!
Required endpoint source-matching slice of frozen P4430 for original T7.RUNS.
SOURCE ONLY / UNQUALIFIED until the complete owner and axiom checks pass.

P4527's actual endpoint certificate consumer calls ONLY endpoint_match_source
from P4430. The nineteen original theorem headers below are byte-identical to
that source, retaining the full all-depth/old-String carrier, quantifiers,
protocol and independent bounds. Only their actual prerequisites are factored.
The additional all-six compiler/validatedBank source candidate is preserved in
its frozen packet; it is not asserted or used here. No original139 criterion
is removed or weakened, and no arbitrary candidate-to-Word return is asserted.
-/
noncomputable section
open scoped BigOperators Classical List
namespace SixBirdsQGGR.Moves.RuleValidationSourcePass
open SixBirdsQGGR SourceGraphDecoding TerminalFixedWeightedKey
open AffineWordCells ConcreteAffineMoves ModuleUniqueBranches FreshAffineSchema
open TerminalIsoCells TemplateSizeCaps FixedInverseTemplates
open FiniteSymbolicWordCensus SymbolicBaseCell RuleBaseDecoder RuleCodeValidation

theorem find_unique {α : Type*} (xs : List α) (p : α → Bool) (a : α)
    (ha : a ∈ xs) (hp : p a = true) (hu : ∀ b ∈ xs, p b = true → b = a) :
    xs.find? p = some a := by
  induction xs with
  | nil => simp only [List.not_mem_nil] at ha
  | cons b bs ih =>
    by_cases hb : p b = true
    · have he := hu b (by simp) hb
      subst b
      simp only [List.find?_cons,hp,cond_true]
    · have hab : a ≠ b := by intro he; subst b; exact hb hp
      have ht : a ∈ bs := (List.mem_cons.mp ha).resolve_left hab
      simpa only [List.find?_cons,Bool.eq_false_iff.mpr hb,cond_false] using
        ih ht (fun c hc => hu c (List.mem_cons_of_mem b hc))

theorem aliasCode_true_iff {α β : Type*} [Fintype α] [Fintype β] {A B : ℕ}
    (hα : Fintype.card α ≤ A) (hβ : Fintype.card β ≤ B)
    (left : α → String) (right : β → String) (i : Fin A) (j : Fin B) :
    aliasCode hα hβ left right i j = true ↔
      ∃ a b, unindex hα i = some a ∧ unindex hβ j = some b ∧ left a = right b := by
  dsimp only [aliasCode]
  cases ha : unindex hα i <;> cases hb : unindex hβ j <;>
    simp only [ha,hb,Bool.false_eq_true,Option.some.injEq,decide_eq_true_eq,
      exists_false,and_false,false_and,exists_and_left,exists_eq_left,exists_eq_left',reduceCtorEq]

theorem aliasCode_lookup {α β : Type*} [Fintype α] [Fintype β] {A B : ℕ}
    (hα : Fintype.card α ≤ A) (hβ : Fintype.card β ≤ B)
    (left : α → String) (right : β → String) (hr : Function.Injective right)
    (a : α) (b : β) (he : left a = right b) :
    aliasLookup (aliasCode hα hβ left right) (index hα a) = some (index hβ b) := by
  apply find_unique
  · exact List.mem_finRange _
  · exact (aliasCode_at hα hβ left right a b).trans (decide_eq_true he)
  · intro k _ hk
    obtain ⟨a',b',ha,hb,he'⟩ := (aliasCode_true_iff hα hβ left right _ _).mp hk
    have haa : a' = a := by simpa only [unindex_index,Option.some.injEq] using ha.symm
    subst a'
    have hbb : b' = b := hr (he'.symm.trans he)
    subst b'
    exact (unindex_some_index hβ _ _ hb).symm

theorem aliasCode_inverse {α β : Type*} [Fintype α] [Fintype β] {A B : ℕ}
    (hα : Fintype.card α ≤ A) (hβ : Fintype.card β ≤ B)
    (left : α → String) (right : β → String) (hl : Function.Injective left)
    (a : α) (b : β) (he : left a = right b) :
    aliasInverse (aliasCode hα hβ left right) (index hβ b) = some (index hα a) := by
  apply find_unique
  · exact List.mem_finRange _
  · exact (aliasCode_at hα hβ left right a b).trans (decide_eq_true he)
  · intro k _ hk
    obtain ⟨a',b',ha,hb,he'⟩ := (aliasCode_true_iff hα hβ left right _ _).mp hk
    have hbb : b' = b := by simpa only [unindex_index,Option.some.injEq] using hb.symm
    subst b'
    have haa : a' = a := hl (he'.trans he.symm)
    subst a'
    exact (unindex_some_index hα _ _ ha).symm

theorem aliasCode_bit_functional {α β : Type*} [Fintype α] [Fintype β] {A B : ℕ}
    (hα : Fintype.card α ≤ A) (hβ : Fintype.card β ≤ B)
    (left : α → String) (right : β → String) (hl : Function.Injective left)
    (hr : Function.Injective right) (i : Fin A) (j : Fin B) :
    aliasCode hα hβ left right i j = true ↔
      aliasLookup (aliasCode hα hβ left right) i = some j ∧
      aliasInverse (aliasCode hα hβ left right) j = some i := by
  constructor
  · intro h
    obtain ⟨a,b,ha,hb,he⟩ := (aliasCode_true_iff hα hβ left right i j).mp h
    rw [← unindex_some_index hα _ _ ha,← unindex_some_index hβ _ _ hb]
    exact ⟨aliasCode_lookup hα hβ left right hr a b he,
      aliasCode_inverse hα hβ left right hl a b he⟩
  · rintro ⟨h,_⟩
    exact List.find?_some h

theorem find_none_of_false {α : Type*} (xs : List α) (p : α → Bool)
    (h : ∀ a ∈ xs, p a = false) : xs.find? p = none := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.find?_cons,h a (by simp),cond_false]
    exact ih (fun b hb => h b (List.mem_cons_of_mem a hb))

theorem aliasCode_valid {α β : Type*} [Fintype α] [Fintype β] {A B : ℕ}
    (hα : Fintype.card α ≤ A) (hβ : Fintype.card β ≤ B)
    (left : α → String) (right : β → String) (hl : Function.Injective left)
    (hr : Function.Injective right) (cover : ∀ a, ∃ b, left a = right b) :
    AliasValid (indexImage hα) (aliasTargets (aliasCode hα hβ left right)) (aliasCode hα hβ left right) := by
  let a := aliasCode hα hβ left right
  have hs : ∀ i j, a i j = true → i ∈ indexImage hα := by
    intro i j hij
    obtain ⟨x,y,hx,hy,he⟩ := (aliasCode_true_iff hα hβ left right i j).mp hij
    exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,unindex_some_index hα _ _ hx⟩
  have ht : ∀ i j, a i j = true → j ∈ aliasTargets a := by
    intro i j hij
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hij⟩
  have hbit := aliasCode_bit_functional hα hβ left right hl hr
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j
    exact ⟨fun hij => ⟨hs i j hij,ht i j hij,(hbit i j).mp hij |>.1⟩,
      fun h => List.find?_some h.2.2⟩
  · intro i hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y,hy⟩ := cover x
    have hb : a (index hα x) (index hβ y) = true := by
      exact (aliasCode_at hα hβ left right x y).trans (decide_eq_true hy)
    exact ⟨index hβ y,ht _ _ hb,(hbit _ _).mp hb⟩
  · intro j hj
    obtain ⟨_,i,hij⟩ := Finset.mem_filter.mp hj
    exact ⟨i,hs _ _ hij,((hbit i j).mp hij).2,((hbit i j).mp hij).1⟩
  · intro i hi
    apply find_none_of_false
    intro j _
    exact Bool.eq_false_iff.mpr (fun hij => hi (hs i j hij))
  · intro j hj
    apply find_none_of_false
    intro i _
    exact Bool.eq_false_iff.mpr (fun hij => hj (ht i j hij))

theorem minmax_eq_iff (x y u v : String) (huv : u < v) :
    (min x y,max x y) = (u,v) ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  rcases le_total x y with hxy | hyx
  · simp only [min_eq_left hxy,max_eq_right hxy,Prod.mk.injEq]
    constructor
    · exact Or.inl
    · rintro (h | ⟨rfl,rfl⟩)
      · exact h
      · exact (not_le_of_gt huv hxy).elim
  · simp only [min_eq_right hyx,max_eq_left hyx,Prod.mk.injEq]
    constructor
    · rintro ⟨hy,hx⟩
      exact Or.inr ⟨hx,hy⟩
    · rintro (⟨rfl,rfl⟩ | ⟨hx,hy⟩)
      · exact (not_le_of_gt huv hyx).elim
      · exact ⟨hy,hx⟩

theorem indexImage_prefix {α : Type*} [Fintype α] {B : ℕ} (h : Fintype.card α ≤ B) :
    indexImage h = genericIndices (Fintype.card α) B := by
  apply Finset.ext
  intro v
  dsimp only [indexImage,genericIndices]
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_filter]
  constructor
  · rintro ⟨a,rfl⟩
    exact (Fintype.equivFin α a).isLt
  · intro hv
    refine ⟨(Fintype.equivFin α).symm ⟨v.val,hv⟩,?_⟩
    apply Fin.ext
    simp only [index,Equiv.apply_symm_apply]

theorem mapIndex_equivCode {n m B : ℕ} (e : Fin n ≃ Fin m) (hn : n ≤ B) (hm : m ≤ B) (i : Fin n) :
    mapIndex (equivCode e (by simpa using hn) (by simpa using hm)).1 n m i = some (e i) := by
  dsimp only [mapIndex]
  rw [dif_pos hn,dif_pos hm]
  erw [equivCode_forward]
  exact unindex_index _ _

theorem subtype_index_congr {S T : Finset String} (he : S = T) {B : ℕ}
    (hS : Fintype.card ↥S ≤ B) (hT : Fintype.card ↥T ≤ B) (x : ↥S) :
    index hS x = index hT (⟨x.val,he ▸ x.property⟩ : ↥T) := by
  subst T
  rfl

theorem indexImage_subtype_congr {S T : Finset String} (he : S = T) {B : ℕ}
    (hS : Fintype.card ↥S ≤ B) (hT : Fintype.card ↥T ≤ B) : indexImage hS = indexImage hT := by
  subst T
  rfl

theorem aliasSources_image {α β : Type*} [Fintype α] [Fintype β] {A B : ℕ}
    (hα : Fintype.card α ≤ A) (hβ : Fintype.card β ≤ B)
    (left : α → String) (right : β → String) (cover : ∀ a, ∃ b, left a = right b) :
    aliasSources (aliasCode hα hβ left right) = indexImage hα := by
  apply Finset.ext
  intro i
  constructor
  · intro hi
    obtain ⟨_,j,hj⟩ := Finset.mem_filter.mp hi
    obtain ⟨a,b,ha,hb,he⟩ := (aliasCode_true_iff _ _ _ _ i j).mp hj
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,unindex_some_index _ _ _ ha⟩
  · rintro h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨b,hb⟩ := cover a
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,index hβ b,
      (aliasCode_at hα hβ left right a b).trans (decide_eq_true hb)⟩

theorem frameMatch_named {dst : Data} (labels : List String) {V E n t A : ℕ}
    {α : Type*} [Fintype α] (name : α → String) (hname : Function.Injective name)
    (hα : Fintype.card α ≤ A) (f : String → Fin A) (hf : ∀ a, f (name a) = index hα a)
    (hdst : TerminalValid dst) (hlabels : dst.boundaries = labels)
    (hvdst : (GraphAcceptance.nodes dst).length ≤ V) (hedst : dst.weighted_edges.length ≤ E)
    (hnormal : BoundedWordCells.NormalShape dst)
    (T : TerminalIsoCells.Template n t) (c : Matching T (BoundedWordCells.stageTemplate dst))
    (hT : ∀ x ∈ T.nodes, ∃ a, x = name a)
    (outEdges : List (Pair A)) (outTerms : List (Fin labels.length × Fin A))
    (hrows : outEdges = List.ofFn (fun i =>
      (f (T.frame.left i),f (T.frame.right i))))
    (hterms : outTerms.map (fun p => (labels.get p.1,p.2)) =
      T.terminalRows.map (fun p => (p.1,f p.2))) :
    FiniteFrameMatch outEdges outTerms
      (aliasCode ((Fintype.card_congr c.val.1).le.trans (by
        rw [template_vertex_count,← (source_counts _ dst _ (BoundedWordCells.stage_presents dst)).1]
        exact hvdst)) hα Subtype.val name)
      (matchingCode c (by
        rw [template_vertex_count,← (source_counts _ dst _ (BoundedWordCells.stage_presents dst)).1]
        exact hvdst) hedst
        (by rw [FiniteTopologyKey.terminal_tuple_length dst hdst,hlabels]))
      n (fun i => liftIndex hedst (c.val.2.1 i)) (stageCode dst labels hdst hlabels hvdst hedst) := by
  let hbV : Fintype.card (BoundedWordCells.stageTemplate dst).Vertex ≤ V := by
    rw [template_vertex_count,← (source_counts _ dst _ (BoundedWordCells.stage_presents dst)).1]
    exact hvdst
  let hTV : Fintype.card T.Vertex ≤ V := (Fintype.card_congr c.val.1).le.trans hbV
  let a := aliasCode hTV hα Subtype.val name
  let M := matchingCode c hbV hedst (by rw [FiniteTopologyKey.terminal_tuple_length dst hdst,hlabels])
  have cover (x : T.Vertex) : ∃ y : α, x.val = name y := hT x.val x.property
  let liftName (x : T.Vertex) : α := (cover x).choose
  have lift_eq (x : T.Vertex) : x.val = name (liftName x) := (cover x).choose_spec
  have hencode (x : T.Vertex) : f x.val = index hα (liftName x) := by rw [lift_eq x,hf]
  have hids : aliasSources a = indexImage hTV := aliasSources_image _ _ _ _ cover
  have hvertexSet : (BoundedWordCells.stageTemplate dst).nodes = support dst :=
    (TerminalIsoCells.Template.support_of_presents _ dst _ (BoundedWordCells.stage_presents dst)).symm
  have htarget : indexImage hbV = used (stageCode dst labels hdst hlabels hvdst hedst) := by
    rw [used_actual]
    exact indexImage_subtype_congr hvertexSet hbV (vertexBound dst hvdst)
  have ha : AliasValid (indexImage hTV) (aliasTargets a) a :=
    aliasCode_valid _ _ _ _ Subtype.val_injective hname cover
  have hactive : (((outEdges.flatMap (fun q => [q.1,q.2])) ++ outTerms.map Prod.snd).toFinset) = aliasTargets a := by
    have ht : outTerms.map Prod.snd = T.terminalRows.map (fun p => f p.2) := by
      simpa only [List.map_map,Function.comp_def] using congrArg (List.map Prod.snd) hterms
    rw [hrows,ht]
    apply Finset.ext
    intro v
    dsimp only [aliasTargets]
    simp only [List.mem_toFinset,List.mem_append,List.mem_flatMap,List.mem_ofFn,List.mem_cons,
      List.not_mem_nil,or_false,List.mem_map,Template.terminalRows,Finset.mem_filter,
      Finset.mem_univ,true_and]
    have bit (x : T.Vertex) : a (index hTV x) (f x.val) = true := by
      exact (aliasCode_true_iff hTV hα Subtype.val name _ _).mpr
        ⟨x,liftName x,unindex_index _ _,
          (congrArg (unindex hα) (hencode x)).trans (unindex_index _ _),lift_eq x⟩
    constructor
    · rintro (⟨_,⟨i,rfl⟩,rfl | rfl⟩ | ⟨_,⟨i,rfl⟩,rfl⟩)
      · have hx : T.frame.left i ∈ T.nodes :=
          (Template.mem_nodes T _).mpr (Or.inl ⟨i,rfl⟩)
        exact ⟨index hTV ⟨_,hx⟩,bit ⟨_,hx⟩⟩
      · have hx : T.frame.right i ∈ T.nodes :=
          (Template.mem_nodes T _).mpr (Or.inr (Or.inl ⟨i,rfl⟩))
        exact ⟨index hTV ⟨_,hx⟩,bit ⟨_,hx⟩⟩
      · have hx : T.terminalNode i ∈ T.nodes :=
          (Template.mem_nodes T _).mpr (Or.inr (Or.inr ⟨i,rfl⟩))
        exact ⟨index hTV ⟨_,hx⟩,bit ⟨_,hx⟩⟩
    · rintro ⟨i,hi⟩
      obtain ⟨x,y,hx,hy,he⟩ := (aliasCode_true_iff _ _ _ _ i v).mp hi
      have hv : f x.val = v := by
        rw [he,hf]
        exact unindex_some_index _ _ _ hy
      rcases (Template.mem_nodes T x.val).mp x.property with ⟨j,hj⟩ | ⟨j,hj⟩ | ⟨j,hj⟩
      · exact Or.inl ⟨_,⟨j,rfl⟩,Or.inl (by simpa only [hj] using hv.symm)⟩
      · exact Or.inl ⟨_,⟨j,rfl⟩,Or.inr (by simpa only [hj] using hv.symm)⟩
      · exact Or.inr ⟨_,⟨j,rfl⟩,by simpa only [hj] using hv⟩
  have hto (x : T.Vertex) :
      ((aliasInverse a (f x.val)).bind M.1.1) = some (index hbV (c.val.1 x)) := by
    have hinv : aliasInverse a (f x.val) = some (index hTV x) :=
      (congrArg (aliasInverse a) (hencode x)).trans
        (aliasCode_inverse hTV hα Subtype.val name Subtype.val_injective x (liftName x) (lift_eq x))
    exact (congrArg (fun o : Option (Fin V) => o.bind (equivCode c.val.1 hTV hbV).1) hinv).trans
      (equivCode_forward c.val.1 hTV hbV x)
  have hnt : n = dst.weighted_edges.length := by
    simpa only [Fintype.card_fin] using Fintype.card_congr c.val.2.1
  have htt : t = dst.boundary_nodes.length := by
    simpa only [Fintype.card_fin] using Fintype.card_congr c.val.2.2
  have htl : outTerms.length = t := by
    have hh := congrArg List.length hterms
    simpa only [List.length_map,Template.terminalRows,List.length_ofFn] using hh
  have htermLen : dst.boundary_nodes.length = labels.length :=
    (FiniteTopologyKey.terminal_tuple_length dst hdst).trans (congrArg List.length hlabels)
  have heSrc : n ≤ E := hnt.le.trans hedst
  have htSrc : t ≤ labels.length := (htt.trans htermLen).le
  have idx (x : T.Vertex) (y : SourceGraphDecoding.Vertex dst)
      (hxy : (c.val.1 x).val = y.val) :
      index hbV (c.val.1 x) = index (vertexBound dst hvdst) y :=
    (subtype_index_congr hvertexSet hbV (vertexBound dst hvdst) (c.val.1 x)).trans
      (congrArg (index (vertexBound dst hvdst)) (Subtype.ext hxy))
  have fin_image {q B : ℕ} (h : q ≤ B) :
      indexImage (α := Fin q) (by simpa only [Fintype.card_fin] using h) =
        genericIndices q B :=
    (indexImage_prefix _).trans
      (congrArg (fun k => genericIndices k B) (Fintype.card_fin q))
  have map_cast {p q m B : ℕ} (u : Fin B → Option (Fin B)) (h : p = q) (i : Fin p) :
      mapIndex u p m i = mapIndex u q m (Fin.cast h i) := by
    subst q
    rfl
  dsimp only [FiniteFrameMatch]
  erw [hactive,hids]
  refine ⟨ha,?_,?_,by simpa only [hrows,List.length_ofFn],by omega,?_,?_,?_,?_,?_,?_⟩
  · have hcard : (indexImage hTV).card = Fintype.card T.Vertex := by
      dsimp only [indexImage]
      rw [Finset.card_image_of_injective _ (index_injective _),Finset.card_univ]
    exact (indexImage_prefix hTV).trans (congrArg (fun k => genericIndices k V) hcard.symm)
  · erw [← htarget]
    exact equivCode_partialBijection c.val.1 hTV hbV
  · change PartialBijection (genericIndices n E) (genericIndices dst.weighted_edges.length E)
      (equivCode c.val.2.1 (by simpa only [Fintype.card_fin] using heSrc)
        (by simpa only [Fintype.card_fin] using hedst)).1
      (equivCode c.val.2.1 (by simpa only [Fintype.card_fin] using heSrc)
        (by simpa only [Fintype.card_fin] using hedst)).2
    have hp := equivCode_partialBijection c.val.2.1
      (by simpa only [Fintype.card_fin] using heSrc)
      (by simpa only [Fintype.card_fin] using hedst)
    rw [← fin_image heSrc,← fin_image hedst]
    exact hp
  · intro i
    have hm : mapIndex M.2.1.1 n dst.weighted_edges.length i = some (c.val.2.1 i) :=
      mapIndex_equivCode c.val.2.1 heSrc hedst i
    exact ⟨(c.val.2.1 i).isLt,congrArg (Option.map Fin.val) hm⟩
  · intro i
    have hget : outEdges[i.val]? = some (f (T.frame.left i),f (T.frame.right i)) := by
      rw [hrows,List.getElem?_ofFn,dif_pos i.isLt]
    have hstage : (stageEdges (stageCode dst labels hdst hlabels hvdst hedst))[(liftIndex hedst (c.val.2.1 i)).val]? =
        some (index (vertexBound dst hvdst)
          ⟨(dst.weighted_edges.get (c.val.2.1 i)).left,
            (TerminalFixedWeightedKey.row_endpoint_mem dst (dst.weighted_edges.get (c.val.2.1 i)) (List.get_mem dst.weighted_edges (c.val.2.1 i))).1⟩,
          index (vertexBound dst hvdst)
          ⟨(dst.weighted_edges.get (c.val.2.1 i)).right,
            (TerminalFixedWeightedKey.row_endpoint_mem dst (dst.weighted_edges.get (c.val.2.1 i)) (List.get_mem dst.weighted_edges (c.val.2.1 i))).2⟩) := by
      dsimp only [stageEdges,stageCode,Seq.list,liftIndex]
      rw [List.getElem?_ofFn,dif_pos (c.val.2.1 i).isLt]
    rw [hget,hstage]
    have hsrcL : T.frame.left i ∈ T.nodes := (Template.mem_nodes T _).mpr (Or.inl ⟨i,rfl⟩)
    have hsrcR : T.frame.right i ∈ T.nodes := (Template.mem_nodes T _).mpr (Or.inr (Or.inl ⟨i,rfl⟩))
    refine ⟨index hbV (c.val.1 ⟨_,hsrcL⟩),index hbV (c.val.1 ⟨_,hsrcR⟩),hto ⟨_,hsrcL⟩,hto ⟨_,hsrcR⟩,?_⟩
    have hh := c.property.2.2 i
    have hu : (dst.weighted_edges.get (c.val.2.1 i)).left < (dst.weighted_edges.get (c.val.2.1 i)).right :=
      hnormal.2.1 _ (List.get_mem _ _)
    have hh' : (min (TerminalIsoCells.extend c.val.1 (T.frame.left i))
          (TerminalIsoCells.extend c.val.1 (T.frame.right i)),
        max (TerminalIsoCells.extend c.val.1 (T.frame.left i))
          (TerminalIsoCells.extend c.val.1 (T.frame.right i))) =
        ((dst.weighted_edges.get (c.val.2.1 i)).left,
          (dst.weighted_edges.get (c.val.2.1 i)).right) := by
      have hleft := hh.1
      have hright := hh.2
      dsimp only [BoundedWordCells.stageTemplate,actualFrame] at hleft hright
      exact Prod.ext (hleft.trans (min_eq_left hu.le)) (hright.trans (max_eq_right hu.le))
    have hor := (minmax_eq_iff _ _ _ _ hu).mp hh'
    rcases hor with h | h
    · have hl := idx ⟨_,hsrcL⟩
        ⟨_,(TerminalFixedWeightedKey.row_endpoint_mem dst (dst.weighted_edges.get (c.val.2.1 i)) (List.get_mem dst.weighted_edges (c.val.2.1 i))).1⟩
        ((TerminalIsoCells.extend_apply c.val.1 ⟨_,hsrcL⟩).symm.trans h.1)
      have hr := idx ⟨_,hsrcR⟩
        ⟨_,(TerminalFixedWeightedKey.row_endpoint_mem dst (dst.weighted_edges.get (c.val.2.1 i)) (List.get_mem dst.weighted_edges (c.val.2.1 i))).2⟩
        ((TerminalIsoCells.extend_apply c.val.1 ⟨_,hsrcR⟩).symm.trans h.2)
      change (((index hbV (c.val.1 ⟨_,hsrcL⟩) == _) &&
        (index hbV (c.val.1 ⟨_,hsrcR⟩) == _)) || _) = true
      simp only [hl,hr,beq_self_eq_true,Bool.true_and,Bool.true_or]
    · have hl := idx ⟨_,hsrcL⟩
        ⟨_,(TerminalFixedWeightedKey.row_endpoint_mem dst (dst.weighted_edges.get (c.val.2.1 i)) (List.get_mem dst.weighted_edges (c.val.2.1 i))).2⟩
        ((TerminalIsoCells.extend_apply c.val.1 ⟨_,hsrcL⟩).symm.trans h.1)
      have hr := idx ⟨_,hsrcR⟩
        ⟨_,(TerminalFixedWeightedKey.row_endpoint_mem dst (dst.weighted_edges.get (c.val.2.1 i)) (List.get_mem dst.weighted_edges (c.val.2.1 i))).1⟩
        ((TerminalIsoCells.extend_apply c.val.1 ⟨_,hsrcR⟩).symm.trans h.2)
      change (_ || ((index hbV (c.val.1 ⟨_,hsrcL⟩) == _) &&
        (index hbV (c.val.1 ⟨_,hsrcR⟩) == _))) = true
      simp only [hl,hr,beq_self_eq_true,Bool.true_and,Bool.or_true]
  · exact htl.le.trans htSrc
  · have hp := equivCode_partialBijection c.val.2.2
      (by simpa only [Fintype.card_fin] using htSrc)
      (by simpa only [Fintype.card_fin] using htermLen.le)
    have hp' : PartialBijection (genericIndices t labels.length)
        (genericIndices dst.boundary_nodes.length labels.length) M.2.2.1 M.2.2.2 := by
      rw [← fin_image htSrc,← fin_image htermLen.le]
      exact hp
    exact (congrArg
      (fun k => PartialBijection (genericIndices k labels.length)
        (genericIndices dst.boundary_nodes.length labels.length) M.2.2.1 M.2.2.2) htl.symm) ▸ hp'
  · intro i
    let j : Fin t := Fin.cast htl i
    have hm : mapIndex M.2.2.1 outTerms.length dst.boundary_nodes.length i = some (c.val.2.2 j) :=
      (map_cast M.2.2.1 htl i).trans
        (mapIndex_equivCode c.val.2.2 htSrc htermLen.le j)
    erw [hm]
    have hit : i.val < t := j.isLt
    have hi0 := congrArg (fun L : List (String × Fin A) => L[i.val]?) hterms
    have hi : (labels.get (outTerms.get i).1,(outTerms.get i).2) =
        (T.terminalLabel j,f (T.terminalNode j)) := by
      simpa only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,Template.terminalRows,
        List.getElem?_ofFn,dif_pos hit,Option.map_some,Option.some.injEq] using hi0
    have hc := c.property.2.1 j
    refine ⟨?_,?_⟩
    · apply (hlabels ▸ hdst.1).injective_get
      exact (congrArg Prod.fst hi).trans (hc.1.trans
        (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr
          (hlabels ▸ FiniteTopologyKey.tuple_label_mem dst hdst
            (dst.boundary_nodes.get (c.val.2.2 j)) (List.get_mem _ _)))).symm)
    · have htmem : T.terminalNode j ∈ T.nodes :=
        (Template.mem_nodes T _).mpr (Or.inr (Or.inr ⟨j,rfl⟩))
      have he := idx ⟨_,htmem⟩
        ⟨_,terminal_endpoint_mem dst _ (List.get_mem dst.boundary_nodes (c.val.2.2 j))⟩
        ((TerminalIsoCells.extend_apply c.val.1 ⟨_,htmem⟩).symm.trans hc.2)
      exact (congrArg (fun z => (aliasInverse a z).bind M.1.1) (congrArg Prod.snd hi)).trans
        ((hto ⟨_,htmem⟩).trans (congrArg some he))


theorem aliasCode_diagonal {α : Type*} [Fintype α] {B : ℕ}
    (h : Fintype.card α ≤ B) (name : α → String) (hn : Function.Injective name) :
    aliasCode h h name name = fun i j => decide (i ∈ indexImage h ∧ i = j) := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [aliasCode_true_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,ha,hb,he⟩
    have hab := hn he
    subst b
    exact ⟨Finset.mem_image.mpr ⟨a,Finset.mem_univ _,unindex_some_index _ _ _ ha⟩,
      (unindex_some_index _ _ _ ha).symm.trans (unindex_some_index _ _ _ hb)⟩
  · rintro ⟨hi,rfl⟩
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨a,a,unindex_index _ _,unindex_index _ _,rfl⟩

theorem aliasCode_subtype_left {S T : Finset String} (he : S = T) {A B : ℕ}
    {β : Type*} [Fintype β] (hS : Fintype.card ↥S ≤ A) (hT : Fintype.card ↥T ≤ A)
    (hβ : Fintype.card β ≤ B) (name : β → String) :
    aliasCode hS hβ Subtype.val name = aliasCode hT hβ Subtype.val name := by
  subst T
  rfl

def stageEncode (g : Data) {V : ℕ} (hv : (GraphAcceptance.nodes g).length ≤ V) (hpos : 0 < V)
    (x : String) : Fin V := if hx : x ∈ support g then index (vertexBound g hv) ⟨x,hx⟩ else ⟨0,hpos⟩

theorem stageEncode_at (g : Data) {V : ℕ} (hv : (GraphAcceptance.nodes g).length ≤ V) (hpos : 0 < V)
    (x : Vertex g) : stageEncode g hv hpos x.val = index (vertexBound g hv) x := by
  simp only [stageEncode,dif_pos x.property]

theorem vertex_cap_positive (g : Data) {V : ℕ} (hv : (GraphAcceptance.nodes g).length ≤ V)
    (hne : g.weighted_edges ≠ []) : 0 < V := by
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil g.weighted_edges hne
  have hx : r.left ∈ GraphAcceptance.nodes g :=
    (GraphAcceptance.mem_nodes g r.left).mpr (TerminalFixedWeightedKey.row_endpoint_mem g r hr).1
  exact (List.length_pos_of_mem hx).trans_le hv

section ActualMatches
variable {N depth K V E : ℕ} {ID : Type*} [Fintype ID]
variable (P : FixedInverseWordCells.Protocol ID) (D : BoundedWordCells.Word N depth (Option ID))
variable (p : UniformWordCells.Patterns D) (hd : depth ≤ K)
variable (hg : ∀ s, (D.graph s).boundaries = D.labels ∧ TerminalValid (D.graph s))
variable (hb : ∀ s, (GraphAcceptance.nodes (D.graph s)).length ≤ V ∧ (D.graph s).weighted_edges.length ≤ E)
variable (hs : ∀ j, (D.step j).raw.schema.Selectors) (ht : TerminalValid D.target)
include hd hg hb hs ht


theorem endpoint_match_source (hn : BoundedWordCells.NormalShape D.target)
    (hne : (D.graph (Fin.last depth)).weighted_edges ≠ []) :
    endpointMatch (extract P D p hd hg hb hs ht) := by
  let g := D.graph (Fin.last depth)
  let hv := (hb (Fin.last depth)).1
  let he := (hb (Fin.last depth)).2
  let hpos := vertex_cap_positive g hv hne
  let f := stageEncode g hv hpos
  let S := stageCode g D.labels (hg (Fin.last depth)).2 (hg (Fin.last depth)).1 hv he
  have hset : (BoundedWordCells.stageTemplate g).nodes = support g :=
    (Template.support_of_presents _ g _ (BoundedWordCells.stage_presents g)).symm
  have hrows : stageEdges S = List.ofFn (fun i =>
      (f ((BoundedWordCells.stageTemplate g).frame.left i),f ((BoundedWordCells.stageTemplate g).frame.right i))) := by
    dsimp only [stageEdges,S,stageCode,Seq.list,f,stageEncode,BoundedWordCells.stageTemplate,actualFrame]
    simp only [dif_pos (TerminalFixedWeightedKey.row_endpoint_mem g _ (List.get_mem _ _)).1,
      dif_pos (TerminalFixedWeightedKey.row_endpoint_mem g _ (List.get_mem _ _)).2]
  have hterms : (stageTerms S).map (fun q => (D.labels.get q.1,q.2)) =
      (BoundedWordCells.stageTemplate g).terminalRows.map (fun q => (q.1,f q.2)) := by
    rw [← (BoundedWordCells.stage_presents g).2.1]
    conv_rhs => rw [← List.ofFn_get g.boundary_nodes,List.map_ofFn]
    simp only [stageTerms,S,stageCode,Seq.list,List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    exact Prod.ext
      (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr
        ((hg (Fin.last depth)).1 ▸ FiniteTopologyKey.tuple_label_mem g
          (hg (Fin.last depth)).2 (g.boundary_nodes.get i) (List.get_mem _ _))))
      (stageEncode_at g hv hpos ⟨_,terminal_endpoint_mem g _ (List.get_mem g.boundary_nodes i)⟩).symm
  have hm := frameMatch_named D.labels Subtype.val Subtype.val_injective (vertexBound g hv) f
    (stageEncode_at g hv hpos) ht (target_labels D hg)
    (target_caps D hb).1 (target_caps D hb).2 hn
    (BoundedWordCells.stageTemplate g) D.endpoint
    (fun x hx => ⟨⟨x,hset ▸ hx⟩,rfl⟩) (stageEdges S) (stageTerms S) hrows hterms
  have hTV : Fintype.card (BoundedWordCells.stageTemplate g).Vertex ≤ V := by
    rw [template_vertex_count,← (source_counts _ g _ (BoundedWordCells.stage_presents g)).1]
    exact hv
  have ha : aliasCode hTV (vertexBound g hv) Subtype.val Subtype.val = endpointAliases S := by
    erw [aliasCode_subtype_left hset hTV (vertexBound g hv) (vertexBound g hv) Subtype.val,
      aliasCode_diagonal (vertexBound g hv) Subtype.val Subtype.val_injective]
    funext i j
    change decide (i ∈ indexImage (vertexBound g hv) ∧ i = j) =
      decide (i ∈ used (stageCode g D.labels (hg (Fin.last depth)).2 (hg (Fin.last depth)).1 hv he) ∧ i = j)
    exact congrArg (fun U : Finset (Fin V) => decide (i ∈ U ∧ i = j))
      (used_actual g D.labels (hg (Fin.last depth)).2 (hg (Fin.last depth)).1 hv he).symm
  change FiniteFrameMatch (stageEdges S) (stageTerms S) (endpointAliases S)
    (extract P D p hd hg hb hs ht).1.2.2.2.2.2 S.2.1.1.val
    (extract P D p hd hg hb hs ht).2.2.2.1 (Code.target (extract P D p hd hg hb hs ht))
  rw [← ha]
  exact hm
end ActualMatches
end SixBirdsQGGR.Moves.RuleValidationSourcePass
