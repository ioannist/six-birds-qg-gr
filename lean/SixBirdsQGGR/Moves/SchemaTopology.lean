import SixBirdsQGGR.Moves.ActualSchemaExecution
import SixBirdsQGGR.Moves.SourceSignatureCells

/-!
P4283 SOURCE ONLY. Topological selector facts and chosen FULL-cut side tests.
No cached zeroColumnB/inseparableB/moduleUniqueB occurs in Structural or
PatternTest. Source Boolean dictionaries appear only in specialization proofs.
-/
noncomputable section
open scoped BigOperators Classical
namespace SixBirdsQGGR.Moves.UniformSchemaEligibility
open SixBirdsQGGR.Moves SourceGraphDecoding FreshAffineSchema
open AffineWordCells ConcreteAffineMoves ModuleUniqueBranches TemplateSizeCaps
open RealSignatureCells SourceSignatureCells

def ends (r : Row) : String × String := (r.left,r.right)
def touch (g : Data) (z : String) (i : Occurrence g) : Prop :=
  (g.weighted_edges.get i).left = z ∨ (g.weighted_edges.get i).right = z
def NoParallel (g : Data) : Prop := (g.weighted_edges.map ends).Nodup
abbrev Cuts (g : Data) := SourcePattern g g.boundaries

/-- Exact ordered occurrence/endpoints, with every weight erased. Sorted star
NAMES plus explicit leg bindings determine the full sorted pair data later. -/
def Structural {g : Data} : Schema g → Prop
  | .series z i j _ => (GraphAcceptance.nodes g).contains z = true ∧
      GraphAcceptance.nonterminalB g z = true ∧
      (GraphAcceptance.incident g z).map ends =
        [ends (g.weighted_edges.get i),ends (g.weighted_edges.get j)]
  | .module M u v _ => M ∈ GraphAcceptance.subsets (GraphAcceptance.freeNodes g) ∧
      M ≠ [] ∧ GraphAcceptance.internalEdgeB g M = true ∧ GraphAcceptance.moduleGateways g M = [u,v]
  | .zeroColumn _ z => FreshEquivariantGenerators.freshB g z = true
  | .inseparable u v z => u < v ∧ u ∈ support g ∧ v ∈ support g ∧
      u ∉ GraphAcceptance.terminalNodes g ∧ v ∉ GraphAcceptance.terminalNodes g ∧
      FreshEquivariantGenerators.freshB g z = true
  | .delta u v w z a b c => u < v ∧ v < w ∧
      ends (g.weighted_edges.get a) = (u,v) ∧ ends (g.weighted_edges.get b) = (u,w) ∧
      ends (g.weighted_edges.get c) = (v,w) ∧ FreshEquivariantGenerators.freshB g z = true
  | .star z u v w a b c => (GraphAcceptance.nodes g).contains z = true ∧
      GraphAcceptance.nonterminalB g z = true ∧
      ((GraphAcceptance.incident g z).map (GraphAcceptance.other z)).mergeSort
        (fun p q => decide (p ≤ q)) = [u,v,w] ∧
      GraphAcceptance.other z (g.weighted_edges.get a) = u ∧
      GraphAcceptance.other z (g.weighted_edges.get b) = v ∧
      GraphAcceptance.other z (g.weighted_edges.get c) = w ∧
      touch g z a ∧ touch g z b ∧ touch g z c ∧ (u ≠ v ∧ u ≠ w ∧ v ≠ w)

def NamesAgree {g : Data} (p : Cuts g) (u v : String) : Prop :=
  ∃ U V : Vertex g, U.val = u ∧ V.val = v ∧ PatternAgree p U V
def NamesNative {g : Data} (y : Fin g.weighted_edges.length → ℝ) (u v : String) : Prop :=
  ∃ U V : Vertex g, U.val = u ∧ V.val = v ∧ SourceNativeAgree g y U V
def PatternTest {g : Data} (p : Cuts g) : Schema g → Prop
  | .zeroColumn i _ => NamesAgree p (g.weighted_edges.get i).left (g.weighted_edges.get i).right
  | .inseparable u v _ => NamesAgree p u v
  | _ => True
def NativeTest {g : Data} (y : Fin g.weighted_edges.length → ℝ) : Schema g → Prop
  | .zeroColumn i _ => NamesNative y (g.weighted_edges.get i).left (g.weighted_edges.get i).right
  | .inseparable u v _ => NamesNative y u v
  | _ => True

private theorem rows_of_ends (g : Data) (hnd : NoParallel g) (xs ys : List Row)
    (hx : ∀ r ∈ xs, r ∈ g.weighted_edges) (hy : ∀ r ∈ ys, r ∈ g.weighted_edges)
    (he : xs.map ends = ys.map ends) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at he
    | cons b ys =>
      obtain ⟨hab,ht⟩ := List.cons.inj he
      have hh : a = b := List.inj_on_of_nodup_map hnd (hx a (by simp)) (hy b (by simp)) hab
      subst b
      exact congrArg (List.cons a) (ih ys (fun r hr => hx r (by simp [hr]))
        (fun r hr => hy r (by simp [hr])) ht)

private theorem pair_of_ends (g : Data) (hnd : NoParallel g) (u v : String)
    (i : Occurrence g) (hi : ends (g.weighted_edges.get i) = (u,v)) :
    GraphAcceptance.pairRow? g u v = some (g.weighted_edges.get i) := by
  apply FreshEquivariantGenerators.find_unique _ _ _ (List.get_mem _ _)
  · simpa only [ends,Prod.mk.injEq,Bool.and_eq_true,beq_iff_eq] using hi
  · intro r hr hp
    apply List.inj_on_of_nodup_map hnd hr (List.get_mem _ _)
    have hh : r.left = u ∧ r.right = v := by
      simpa only [Bool.and_eq_true,beq_iff_eq] using hp
    exact (Prod.ext hh.1 hh.2).trans hi.symm

private theorem triple_of_names (xs : List (String × ℚ)) (u v w : String) (a b c : ℚ)
    (hn : xs.map Prod.fst = [u,v,w]) (hd : u ≠ v ∧ u ≠ w ∧ v ≠ w)
    (ha : (u,a) ∈ xs) (hb : (v,b) ∈ xs) (hc : (w,c) ∈ xs) :
    xs = [(u,a),(v,b),(w,c)] := by
  cases xs with
  | nil => simp at hn
  | cons p ps =>
    cases ps with
    | nil => simp at hn
    | cons q qs =>
      cases qs with
      | nil => simp at hn
      | cons r rs =>
        have hrs : rs = [] := by
          have hh := congrArg List.length hn
          simp only [List.length_map,List.length_cons,List.length_nil] at hh
          exact List.length_eq_zero_iff.mp (by omega)
        subst rs
        have hpqr : p.1 = u ∧ q.1 = v ∧ r.1 = w := by simpa only
          [List.map_cons,List.map_nil,List.cons.injEq,and_true] using hn
        have hap : (u,a) = p := by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
          rcases ha with h | h | h
          · exact h
          · exact (hd.1 ((congrArg Prod.fst h).trans hpqr.2.1)).elim
          · exact (hd.2.1 ((congrArg Prod.fst h).trans hpqr.2.2)).elim
        have hbq : (v,b) = q := by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
          rcases hb with h | h | h
          · exact (hd.1 ((congrArg Prod.fst h).trans hpqr.1).symm).elim
          · exact h
          · exact (hd.2.2 ((congrArg Prod.fst h).trans hpqr.2.2)).elim
        have hcr : (w,c) = r := by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
          rcases hc with h | h | h
          · exact (hd.2.1 ((congrArg Prod.fst h).trans hpqr.1).symm).elim
          · exact (hd.2.2 ((congrArg Prod.fst h).trans hpqr.2.1).symm).elim
          · exact h
        rw [← hap,← hbq,← hcr]

private theorem star_names (g : Data) (z : String) :
    (((GraphAcceptance.incident g z).map (fun r => (GraphAcceptance.other z r,r.weight))).mergeSort
      (fun p q => decide (p.1 ≤ q.1))).map Prod.fst =
    ((GraphAcceptance.incident g z).map (GraphAcceptance.other z)).mergeSort
      (fun p q => decide (p ≤ q)) := by
  rw [List.map_mergeSort (s := fun p q : String => decide (p ≤ q)) (fun _ _ _ _ => rfl)]
  simp only [List.map_map,Function.comp_def]

/-- Real chambers turn chosen sides into original native minimizer sides.
Every actual proper source query occurs; capacities remain arbitrary REAL. -/
theorem patternTest_iff_native {g : Data} (s : Schema g) (p : Cuts g)
    (y : Fin g.weighted_edges.length → ℝ)
    (hc : Motzkin.RealSolution (ActiveCutCells.cell (graph g) (boundary g)
      (query g g.boundaries) p) y) : PatternTest p s ↔ NativeTest y s := by
  have hn (u v : String) : NamesAgree p u v ↔ NamesNative y u v := by
    unfold NamesAgree NamesNative
    apply exists_congr
    intro U
    apply exists_congr
    intro V
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    exact (patternAgree_iff_native (graph g) (boundary g) (query g g.boundaries) p y hc U V).trans
      (indexed_iff_sourceNative g g.boundaries rfl y U V)
  cases s <;> first | exact hn _ _ | exact Iff.rfl

private theorem names_source {g : Data} {N : ℕ} (p : Cuts g)
    (F : Affine N g.weighted_edges.length) (q : Fin N → ℚ)
    (hi : F.evalReal (SourceFingerprintCells.realPoint q) = capacity g)
    (hc : Motzkin.RealSolution (ActiveCutCells.cell (graph g) (boundary g)
      (query g g.boundaries) p) (F.evalReal (SourceFingerprintCells.realPoint q)))
    (u v : String) (hu : u ∈ support g) (hv : v ∈ support g) :
    NamesAgree p u v ↔ FreshEquivariantGenerators.SignatureAgree g u v := by
  have hn := patternAgree_iff_sourceSignature rfl p F q hi hc (⟨u,hu⟩ : Vertex g) (⟨v,hv⟩ : Vertex g)
  constructor
  · rintro ⟨U,V,hU,hV,hp⟩
    have heU : U = (⟨u,hu⟩ : Vertex g) := Subtype.ext hU
    have heV : V = (⟨v,hv⟩ : Vertex g) := Subtype.ext hV
    subst U
    subst V
    exact hn.mp hp
  · intro hs
    exact ⟨⟨u,hu⟩,⟨v,hv⟩,rfl,rfl,hn.mpr hs⟩

/-- Exact source selector dictionary, under the ordinary no-parallel topology,
the real chosen chamber, and the schema's selected branch at the source point.
Only this specialization reads the original weight-dependent source Booleans. -/
theorem source_selectors_iff {g : Data} {N : ℕ} (s : Schema g) (p : Cuts g)
    (F : Affine N g.weighted_edges.length) (q : Fin N → ℚ)
    (hi : F.evalReal (SourceFingerprintCells.realPoint q) = capacity g) (hnd : NoParallel g)
    (hc : Motzkin.RealSolution (ActiveCutCells.cell (graph g) (boundary g)
      (query g g.boundaries) p) (F.evalReal (SourceFingerprintCells.realPoint q)))
    (hb : Motzkin.RealSolution s.branch (actualRealPoint g)) :
    Structural s ∧ PatternTest p s ↔ s.Selectors := by
  cases s with
  | series z i j b =>
    constructor
    · rintro ⟨⟨hn,hnt,he⟩,_⟩
      refine ⟨hn,hnt,rows_of_ends g hnd _ _ ?_ ?_ he⟩
      · intro r hr
        exact ((FreshEquivariantGenerators.incident_mem g z r).mp hr).1
      · intro r hr
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl <;> exact List.get_mem _ _
    · rintro ⟨hn,hnt,he⟩
      exact ⟨⟨hn,hnt,congrArg (List.map ends) he⟩,True.intro⟩
  | module M u v j =>
    have hu : GraphAcceptance.moduleUniqueB g M u v = true :=
      (actual_moduleUniqueB_iff_branch g M u v).mpr ⟨j,hb⟩
    constructor
    · rintro ⟨⟨hM,hne,hin,hgate⟩,_⟩
      exact ⟨hM,hne,hin,hgate,hu⟩
    · rintro ⟨hM,hne,hin,hgate,_⟩
      exact ⟨⟨hM,hne,hin,hgate⟩,True.intro⟩
  | zeroColumn i z =>
    have he := TerminalFixedWeightedKey.row_endpoint_mem g (g.weighted_edges.get i) (List.get_mem _ _)
    have ha := names_source p F q hi hc _ _ he.1 he.2
    change (FreshEquivariantGenerators.freshB g z = true ∧
      NamesAgree p (g.weighted_edges.get i).left (g.weighted_edges.get i).right) ↔
      (GraphAcceptance.zeroColumnB g (g.weighted_edges.get i) = true ∧
        FreshEquivariantGenerators.freshB g z = true)
    rw [FreshEquivariantGenerators.zeroColumnB_iff]
    exact ⟨fun h => ⟨ha.mp h.2,h.1⟩,fun h => ⟨h.2,ha.mpr h.1⟩⟩
  | inseparable u v z =>
    constructor
    · rintro ⟨⟨huv,hu,hv,hut,hvt,hf⟩,hp⟩
      exact ⟨(FreshEquivariantGenerators.inseparableB_iff g u v).mpr
        ⟨huv,hu,hv,hut,hvt,(names_source p F q hi hc u v hu hv).mp hp⟩,hf⟩
    · rintro ⟨hin,hf⟩
      obtain ⟨huv,hu,hv,hut,hvt,hs⟩ := (FreshEquivariantGenerators.inseparableB_iff g u v).mp hin
      exact ⟨⟨huv,hu,hv,hut,hvt,hf⟩,(names_source p F q hi hc u v hu hv).mpr hs⟩
  | delta u v w z a b c =>
    constructor
    · rintro ⟨⟨huv,hvw,ha,hb,hc,hf⟩,_⟩
      exact ⟨huv,hvw,pair_of_ends g hnd u v a ha,pair_of_ends g hnd u w b hb,
        pair_of_ends g hnd v w c hc,hf⟩
    · rintro ⟨huv,hvw,ha,hb,hc,hf⟩
      have pairEnds (u v : String) (i : Occurrence g)
          (hh : GraphAcceptance.pairRow? g u v = some (g.weighted_edges.get i)) :
          ends (g.weighted_edges.get i) = (u,v) := by
        have h := FreshEquivariantGenerators.pairRow_some g u v (g.weighted_edges.get i) hh
        exact Prod.ext h.2.1 h.2.2
      exact ⟨⟨huv,hvw,pairEnds u v a ha,pairEnds u w b hb,pairEnds v w c hc,hf⟩,True.intro⟩
  | star z u v w a b c =>
    constructor
    · rintro ⟨⟨hn,hnt,hns,ha,hb,hc,hta,htb,htc,hd⟩,_⟩
      have memLeg (i : Occurrence g) (ht : touch g z i) : g.weighted_edges.get i ∈ GraphAcceptance.incident g z :=
        (FreshEquivariantGenerators.incident_mem g z _).mpr ⟨List.get_mem _ _,ht⟩
      have hia := memLeg a hta
      have hib := memLeg b htb
      have hic := memLeg c htc
      have pairMem (i : Occurrence g) (hi : g.weighted_edges.get i ∈ GraphAcceptance.incident g z)
          (port : String) (hport : GraphAcceptance.other z (g.weighted_edges.get i) = port) :
          (port,actualWeights g i) ∈ ((GraphAcceptance.incident g z).map
            (fun r => (GraphAcceptance.other z r,r.weight))).mergeSort (fun p q => decide (p.1 ≤ q.1)) := by
        apply List.mem_mergeSort.mpr
        exact List.mem_map.mpr ⟨g.weighted_edges.get i,hi,by dsimp only [actualWeights]; simp only [hport]⟩
      have hfull := triple_of_names _ u v w (actualWeights g a) (actualWeights g b) (actualWeights g c)
        ((star_names g z).trans hns) hd (pairMem a hia u ha) (pairMem b hib v hb) (pairMem c hic w hc)
      exact ⟨hn,hnt,hfull,ha,hb,hc,hia,hib,hic,hd⟩
    · rintro ⟨hn,hnt,hfull,ha,hb,hc,hia,hib,hic,hd⟩
      have hnames := congrArg (List.map Prod.fst) hfull
      rw [star_names] at hnames
      exact ⟨⟨hn,hnt,hnames,ha,hb,hc,
        ((FreshEquivariantGenerators.incident_mem g z _).mp hia).2,
        ((FreshEquivariantGenerators.incident_mem g z _).mp hib).2,
        ((FreshEquivariantGenerators.incident_mem g z _).mp hic).2,hd⟩,True.intro⟩

end SixBirdsQGGR.Moves.UniformSchemaEligibility
