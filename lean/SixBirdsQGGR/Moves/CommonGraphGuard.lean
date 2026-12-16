import SixBirdsQGGR.Moves.T7GraphProgramCompatibility
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Sort
import Mathlib.Data.Rat.BigOperators

open scoped List

/-!
P4144 COMPLETE SOURCE-ONLY CONSTRUCTION; NOT COMPILED OR AXIOM-CHECKED.
New owner: SixBirdsQGGR.Moves.CommonGraphGuard.
Scientific namespace: SixBirdsQGGR.Moves.GraphAcceptance.

One owner contains the executable finite rational analyzer, its full native-real
cut/minimizer/cache-guard return, and every actual pinned dispatcher family.
The three construction blocks are combined so proofs about newly defined
algorithms do not request equations under a foreign new-owner module.
The accepted T7GraphProgramCompatibility parent is imported unchanged.
No local series/module/triangle-star preservation law is reconstructed: actual
source-action output plus the computed common guard supplies preservation.
No handwritten executable recursion, axioms, sorry, native_decide, fixed-size
mask family or new resource override is introduced. Root owns compiler repairs,
actual export/type/axiom checks, and eventual integration.
-/

/- P4144 construction block: GraphAcceptance.lean -/
/-!
P4144 SOURCE-ONLY construction. No compiler/checker/model was run.
Computed exact rational projection of exact_engine.enumerate_terminal_cuts and
same_fingerprint_unique. All algorithms below use library list combinators;
there is no new handwritten runtime recursion, capacity cap or mask cutoff.
The complete same-owner native graph carrier comes from the accepted T7 owner.
Proofs use named imported laws/change/rfl, without unfolding imported science.
-/
namespace SixBirdsQGGR.Moves.GraphAcceptance
open CutGraph SourceGraphDecoding

def terminalNodes (g : Data) : List String := g.boundary_nodes.map Prod.snd
def nodes (g : Data) : List String :=
  (terminalNodes g ++ g.weighted_edges.flatMap (fun r => [r.left,r.right])).dedup.mergeSort (· ≤ ·)
def freeNodes (g : Data) : List String := (nodes g).filter (fun x => !((terminalNodes g).contains x))
def fixedNodes (g : Data) (R : List String) : List String :=
  (g.boundary_nodes.filter (fun p => R.contains p.1)).map Prod.snd
def subsets (xs : List String) : List (List String) := xs.sublists
def regions (g : Data) : List (List String) :=
  (subsets g.boundaries).filter (fun R => R != [] && R != g.boundaries)
def freeSubsets (g : Data) : List (List String) := subsets (freeNodes g)
def bits (g : Data) (R U : List String) (x : String) : Bool :=
  (fixedNodes g R).contains x || U.contains x
def qrowCost (rs : List Row) (s : String → Bool) : ℚ :=
  (rs.map (fun r => if s r.left ≠ s r.right then r.weight else 0)).sum
def qcost (g : Data) (R U : List String) : ℚ := qrowCost g.weighted_edges (bits g R U)
def costs (g : Data) (R : List String) : List ℚ := (freeSubsets g).map (qcost g R)

theorem nil_mem_freeSubsets (g : Data) : [] ∈ freeSubsets g :=
  List.mem_sublists.mpr (List.nil_sublist _)

theorem costs_ne_nil (g : Data) (R : List String) : costs g R ≠ [] := by
  exact List.ne_nil_of_mem (List.mem_map.mpr ⟨[],nil_mem_freeSubsets g,rfl⟩)

def qminimum (g : Data) (R : List String) : ℚ := (costs g R).min (costs_ne_nil g R)
def active (g : Data) (R : List String) : List (List String) :=
  (freeSubsets g).filter (fun U => qcost g R U == qminimum g R)
def selected (g : Data) (R : List String) : List String := (active g R).headD []
def incidenceRow (g : Data) (R U : List String) : List Bool :=
  g.weighted_edges.map (fun r => bits g R U r.left != bits g R U r.right)
def sideRow (g : Data) (R U : List String) : List Bool :=
  (nodes g).map (bits g R U)

structure RegionResult where
  region : List String
  value : ℚ
  activeFree : List (List String)
  deriving DecidableEq, Repr

def analyzeRegion (g : Data) (R : List String) : RegionResult :=
  ⟨R,qminimum g R,active g R⟩
def analyze (g : Data) : List RegionResult := (regions g).map (analyzeRegion g)
def uniqueB (a : List RegionResult) : Bool := a.all (fun r => r.activeFree.length == 1)
def fingerprint (a : List RegionResult) : List (List String × ℚ) :=
  a.map (fun r => (r.region,r.value))

/-- The actual source guard's compared projection. Rank, margins and nonactive
candidate ordering are not inputs of the source acceptance function. -/
def sameFingerprintUnique (before : List RegionResult) (candidate : Data) : Option (List RegionResult) :=
  let after := analyze candidate
  if uniqueB after && (after.map RegionResult.region == before.map RegionResult.region) &&
      (after.map RegionResult.value == before.map RegionResult.value) then some after else none

/-- Cache identity is checked against computation, not supplied as correctness
fields. Source uniqueness is the saturate_orbit state-admission precondition. -/
def cachedGuardB (source : Data) (cache : List RegionResult) (candidate : Data) : Bool :=
  (cache == analyze source) && uniqueB cache && (sameFingerprintUnique cache candidate).isSome
def guardB (source candidate : Data) : Bool := cachedGuardB source (analyze source) candidate

def structuralB (g : Data) : Bool :=
  SourceGraphDecoding.terminalCountGuardB g && SourceGraphDecoding.positiveB g &&
  g.weighted_edges.all (fun r => decide (r.left < r.right)) &&
  decide ((g.weighted_edges.map (fun r => (r.left,r.right))).Nodup) && !g.weighted_edges.isEmpty

/-- All domains are finite, with exact rational occurrence capacities. Empty
edge lists are rejected by the actual exact_engine Fraction-certification path.
No lower terminal-count or interior-count assumption is added. -/
def Valid (g : Data) : Prop :=
  TerminalValid g ∧ Positive g ∧
  (∀ r ∈ g.weighted_edges, r.left < r.right) ∧
  (g.weighted_edges.map (fun r => (r.left,r.right))).Nodup ∧ g.weighted_edges ≠ []

theorem structuralB_iff (g : Data) : structuralB g = true ↔ Valid g := by
  simp only [structuralB,Bool.and_eq_true,SourceGraphDecoding.terminalCountGuardB_iff,
    SourceGraphDecoding.terminal_count_guard_iff,SourceGraphDecoding.positiveB_iff,
    List.all_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.isEmpty_eq_false_iff,Valid,and_assoc]

theorem subsets_mem (xs U : List String) : U ∈ subsets xs ↔ U <+ xs := List.mem_sublists
theorem subsets_count (xs : List String) : (subsets xs).length = 2 ^ xs.length := List.length_sublists xs
theorem subsets_high_bit (xs : List String) (x : String) :
    subsets (xs ++ [x]) = subsets xs ++ (subsets xs).map (fun U => U ++ [x]) :=
  List.sublists_concat xs x

theorem mem_regions (g : Data) (R : List String) :
    R ∈ regions g ↔ R <+ g.boundaries ∧ R ≠ [] ∧ R ≠ g.boundaries := by
  simp only [regions,List.mem_filter,subsets_mem,Bool.and_eq_true,bne_iff_ne,and_assoc]

theorem min_mem_costs (g : Data) (R : List String) : qminimum g R ∈ costs g R :=
  List.min_mem (costs_ne_nil g R)

theorem sorted_head_minimum (qs : List ℚ) (hne : qs ≠ []) :
    (qs.mergeSort (· ≤ ·)).headD 0 = qs.min hne := by
  have hp := List.mergeSort_perm qs (· ≤ ·)
  have hs := List.pairwise_mergeSort' (fun a b : ℚ => a ≤ b) qs
  cases he : qs.mergeSort (· ≤ ·) with
  | nil =>
    rw [he] at hp
    have hz : qs.length = 0 := hp.length_eq.symm
    exact (hne (List.length_eq_zero_iff.mp hz)).elim
  | cons a as =>
    rw [he] at hp hs
    have ha : a ∈ qs := hp.mem_iff.mp List.mem_cons_self
    have hl : ∀ b ∈ qs, a ≤ b := by
      intro b hb
      rcases List.mem_cons.mp (hp.mem_iff.mpr hb) with hb | hb
      · exact hb ▸ le_rfl
      · exact (List.pairwise_cons.mp hs).1 b hb
    simp only [List.headD_cons]
    exact le_antisymm (hl _ (List.min_mem hne)) (List.min_le_of_mem ha)

theorem source_sorted_value (g : Data) (R : List String) :
    ((costs g R).mergeSort (· ≤ ·)).headD 0 = qminimum g R :=
  sorted_head_minimum _ (costs_ne_nil g R)

theorem minimum_le (g : Data) (R U : List String) (hU : U ∈ freeSubsets g) :
    qminimum g R ≤ qcost g R U :=
  List.min_le_of_mem (List.mem_map.mpr ⟨U,hU,rfl⟩)

theorem active_iff (g : Data) (R U : List String) :
    U ∈ active g R ↔ U ∈ freeSubsets g ∧ qcost g R U = qminimum g R := by
  simp only [active,List.mem_filter,beq_iff_eq]

theorem active_nonempty (g : Data) (R : List String) : active g R ≠ [] := by
  obtain ⟨U,hU,he⟩ := List.mem_map.mp (min_mem_costs g R)
  exact List.ne_nil_of_mem ((active_iff g R U).mpr ⟨hU,he⟩)

theorem selected_active (g : Data) (R : List String) : selected g R ∈ active g R := by
  cases ha : active g R with
  | nil => exact (active_nonempty g R ha).elim
  | cons U Us => simp only [selected,ha,List.headD_cons,List.mem_cons_self]

/-! The remaining definitions are proof-level native-real return maps. The
executed analyzer and all its cache/acceptance decisions above are computable. -/
noncomputable section
open scoped BigOperators Classical

theorem mem_nodes (g : Data) (x : String) : x ∈ nodes g ↔ x ∈ support g := by
  rw [SourceGraphDecoding.mem_support]
  simp only [nodes,terminalNodes,List.mem_mergeSort,List.mem_dedup,List.mem_append,
    List.mem_map,List.mem_flatMap,List.mem_cons,List.mem_singleton]
  aesop

theorem nodes_nodup (g : Data) : (nodes g).Nodup := by
  apply (List.mergeSort_perm _ _).nodup_iff.mpr
  exact List.nodup_dedup _

theorem free_nodup (g : Data) : (freeNodes g).Nodup := (nodes_nodup g).filter _
theorem free_mem (g : Data) (x : String) :
    x ∈ freeNodes g ↔ x ∈ support g ∧ x ∉ terminalNodes g := by
  simp only [freeNodes,List.mem_filter,mem_nodes,Bool.not_eq_true',List.contains_eq_mem,
    decide_eq_false_iff_not]

theorem boundary_mem (g : Data) (v : Vertex g) :
    v ∈ boundary g ↔ v.val ∈ terminalNodes g := by
  change v ∈ FreshContractionEncoding.liftSet (support g) (SourceGraphDecoding.terminals g) ↔ _
  rw [FreshContractionEncoding.mem_liftSet]
  change v.val ∈ (terminalNodes g).toFinset ↔ v.val ∈ terminalNodes g
  exact List.mem_toFinset

theorem fixed_mem (g : Data) (R : List String) (x : String) :
    x ∈ fixedNodes g R ↔ ∃ p ∈ g.boundary_nodes, p.1 ∈ R ∧ p.2 = x := by
  simp only [fixedNodes,List.mem_map,List.mem_filter,List.contains_iff_mem]
  aesop

theorem fixed_terminal (g : Data) (R : List String) (x : String)
    (hx : x ∈ fixedNodes g R) : x ∈ terminalNodes g := by
  obtain ⟨p,hp,_,rfl⟩ := (fixed_mem g R x).mp hx
  exact List.mem_map.mpr ⟨p,hp,rfl⟩

def region (g : Data) (R : List String) : Finset (Vertex g) :=
  (boundary g).filter (fun v => v.val ∈ fixedNodes g R)

theorem region_mem (g : Data) (R : List String) (v : Vertex g) :
    v ∈ region g R ↔ v ∈ boundary g ∧ v.val ∈ fixedNodes g R := Finset.mem_filter

theorem subset_free (g : Data) (U : List String) (hU : U ∈ freeSubsets g) : U ⊆ freeNodes g :=
  (List.mem_sublists.mp hU).subset

def cut (g : Data) (R U : List String) (hU : U ∈ freeSubsets g) : Cut (boundary g) (region g R) :=
  ⟨fun v => bits g R U v.val, by
    intro v hv
    have hn : v.val ∉ U := by
      intro hu
      exact ((free_mem g v.val).mp (subset_free g U hU hu)).2 ((boundary_mem g v).mp hv)
    simp only [bits,List.contains_eq_mem,hn,decide_false,Bool.or_false,
      region_mem,hv,true_and]⟩

def extract (g : Data) (R : List String) (s : Cut (boundary g) (region g R)) : List String :=
  (freeNodes g).filter (fun x => if hx : x ∈ support g then s.val ⟨x,hx⟩ else false)

theorem extract_mem (g : Data) (R : List String) (s : Cut (boundary g) (region g R)) :
    extract g R s ∈ freeSubsets g := List.mem_sublists.mpr List.filter_sublist

theorem cut_extract (g : Data) (R : List String) (s : Cut (boundary g) (region g R)) :
    cut g R (extract g R s) (extract_mem g R s) = s := by
  apply Subtype.ext
  funext v
  by_cases ht : v ∈ boundary g
  · have hn : v.val ∉ freeNodes g := by
      intro h
      exact ((free_mem g v.val).mp h).2 ((boundary_mem g v).mp ht)
    have he : v.val ∉ extract g R s := fun h => hn (List.mem_filter.mp h).1
    change bits g R (extract g R s) v.val = s.val v
    rw [s.property v ht]
    simp only [bits,List.contains_eq_mem,he,decide_false,Bool.or_false,region_mem,ht,true_and]
  · have ht' : v.val ∉ terminalNodes g := fun h => ht ((boundary_mem g v).mpr h)
    have hf : v.val ∈ freeNodes g := (free_mem g v.val).mpr ⟨v.property,ht'⟩
    have hn : v.val ∉ fixedNodes g R := fun h => ht' (fixed_terminal g R v.val h)
    change bits g R (extract g R s) v.val = s.val v
    simp only [bits,List.contains_eq_mem,hn,decide_false,Bool.false_or]
    cases hb : s.val v <;> simp [extract,hf,v.property,hb]

theorem rowCost_cast (rs : List Row) (s : String → Bool) :
    (qrowCost rs s : ℝ) = TriangleStarProgram.rowCost rs s := by
  change (((rs.map (fun r => if s r.left ≠ s r.right then r.weight else 0)).sum : ℚ) : ℝ) =
    (rs.map (fun r => if s r.left ≠ s r.right then (r.weight : ℝ) else 0)).sum
  rw [Rat.cast_list_sum,List.map_map]
  congr 1
  apply List.map_congr_left
  intro r _
  dsimp only [Function.comp_apply]
  split_ifs <;> simp only [Rat.cast_zero]

theorem cut_cost (g : Data) (R U : List String) (hU : U ∈ freeSubsets g) :
    DeltaStar.cost (SourceGraphDecoding.graph g) (SourceGraphDecoding.capacity g) (cut g R U hU).val =
      (qcost g R U : ℝ) := by
  exact (TriangleStarProgram.actual_rows_cost g (bits g R U)).trans (rowCost_cast _ _).symm

theorem cut_minimum (g : Data) (R U : List String) (hU : U ∈ active g R) :
    DeltaStar.IsMinimum (SourceGraphDecoding.graph g) (SourceGraphDecoding.capacity g)
      (cut g R U ((active_iff g R U).mp hU).1) := by
  intro t
  rw [← cut_extract g R t,cut_cost,cut_cost]
  have hm := minimum_le g R (extract g R t) (extract_mem g R t)
  rw [((active_iff g R U).mp hU).2]
  exact_mod_cast hm

theorem native_value (g : Data) (R : List String) :
    minCut (SourceGraphDecoding.graph g) (boundary g) (region g R) (SourceGraphDecoding.capacity g) =
      (qminimum g R : ℝ) := by
  let U := selected g R
  have hU := selected_active g R
  have hm := DeltaStar.minimum_cost_eq_minCut (SourceGraphDecoding.graph g)
    (SourceGraphDecoding.capacity g) (cut g R U ((active_iff g R U).mp hU).1) (cut_minimum g R U hU)
  rw [cut_cost,((active_iff g R U).mp hU).2] at hm
  exact hm.symm

theorem minimum_extract_active (g : Data) (R : List String) (s : Cut (boundary g) (region g R))
    (hs : DeltaStar.IsMinimum (SourceGraphDecoding.graph g) (SourceGraphDecoding.capacity g) s) :
    extract g R s ∈ active g R := by
  refine (active_iff g R _).mpr ⟨extract_mem g R s,?_⟩
  have h := DeltaStar.minimum_cost_eq_minCut (SourceGraphDecoding.graph g) (SourceGraphDecoding.capacity g) s hs
  rw [← cut_extract g R s,cut_cost,native_value] at h
  exact_mod_cast h

/-- Sublist order plus a nodup carrier gives an extensional subset encoding.
This induction is a proof, not a new executable recursive definition. -/
theorem filter_sublist_self {α : Type*} [DecidableEq α] {xs ys : List α}
    (h : xs <+ ys) (hn : ys.Nodup) : ys.filter (fun x => decide (x ∈ xs)) = xs := by
  induction h with
  | slnil => rfl
  | @cons xs ys a h ih =>
    have ha : a ∉ xs := fun hm => (List.nodup_cons.mp hn).1 (h.subset hm)
    simp only [List.filter_cons,decide_eq_false_iff_not.mpr ha,if_false]
    exact ih (List.nodup_cons.mp hn).2
  | @cons₂ xs ys a h ih =>
    have ht : ys.filter (fun x => decide (x ∈ a :: xs)) = ys.filter (fun x => decide (x ∈ xs)) := by
      apply List.filter_congr
      intro x hx
      have hxa : x ≠ a := fun he => (List.nodup_cons.mp hn).1 (he ▸ hx)
      simp [hxa]
    simp only [List.filter_cons,List.mem_cons_self,decide_true,if_true,ht]
    exact congrArg (List.cons a) (ih (List.nodup_cons.mp hn).2)

theorem cut_injective (g : Data) (R U V : List String)
    (hU : U ∈ freeSubsets g) (hV : V ∈ freeSubsets g)
    (he : cut g R U hU = cut g R V hV) : U = V := by
  have hm : ∀ x ∈ freeNodes g, x ∈ U ↔ x ∈ V := by
    intro x hx
    have hx' := (free_mem g x).mp hx
    have hn : x ∉ fixedNodes g R := fun h => hx'.2 (fixed_terminal g R x h)
    have hb := congrArg (fun s : Cut (boundary g) (region g R) => s.val ⟨x,hx'.1⟩) he
    change bits g R U x = bits g R V x at hb
    simpa only [bits,List.contains_eq_mem,hn,decide_false,Bool.false_or,decide_eq_decide] using hb
  rw [← filter_sublist_self (List.mem_sublists.mp hU) (free_nodup g),
    ← filter_sublist_self (List.mem_sublists.mp hV) (free_nodup g)]
  apply List.filter_congr
  intro x hx
  simp only [decide_eq_decide]
  exact hm x hx

/-- Complete minimizing-assignment dictionary, retaining ties. The algorithmic
active list has one element for each actual full native minimizing cut. -/
def minimizingCutEquiv (g : Data) (R : List String) :
    {U : List String // U ∈ active g R} ≃
      {s : Cut (boundary g) (region g R) //
        DeltaStar.IsMinimum (SourceGraphDecoding.graph g) (SourceGraphDecoding.capacity g) s} where
  toFun U := ⟨cut g R U.val ((active_iff g R U.val).mp U.property).1,
    cut_minimum g R U.val U.property⟩
  invFun s := ⟨extract g R s.val,minimum_extract_active g R s.val s.property⟩
  left_inv U := by
    apply Subtype.ext
    exact cut_injective g R _ _ (extract_mem g R _) ((active_iff g R U.val).mp U.property).1
      (cut_extract g R _)
  right_inv s := by
    apply Subtype.ext
    exact cut_extract g R s.val

theorem active_nodup (g : Data) (R : List String) : (active g R).Nodup :=
  (List.nodup_sublists.mpr (free_nodup g)).filter _

theorem singleton_active_iff (g : Data) (R : List String) :
    (active g R).length = 1 ↔
      ∃! s : Cut (boundary g) (region g R),
        DeltaStar.IsMinimum (SourceGraphDecoding.graph g) (SourceGraphDecoding.capacity g) s := by
  constructor
  · intro hn
    obtain ⟨U,hU⟩ := List.length_eq_one_iff.mp hn
    have hu : U ∈ active g R := by rw [hU]; exact List.mem_singleton.mpr rfl
    refine ⟨cut g R U ((active_iff g R U).mp hu).1,cut_minimum g R U hu,?_⟩
    intro t ht
    have he := minimum_extract_active g R t ht
    rw [hU,List.mem_singleton] at he
    simpa only [he] using (cut_extract g R t).symm
  · rintro ⟨s,hs,hu⟩
    have hall : ∀ U ∈ active g R, ∀ V ∈ active g R, U = V := by
      intro U hU V hV
      exact cut_injective g R U V ((active_iff g R U).mp hU).1 ((active_iff g R V).mp hV).1
        ((hu _ (cut_minimum g R U hU)).trans (hu _ (cut_minimum g R V hV)).symm)
    cases ha : active g R with
    | nil => exact (active_nonempty g R ha).elim
    | cons U Us =>
      have hn := active_nodup g R
      rw [ha] at hn
      have ht : Us = [] := by
        cases Us with
        | nil => rfl
        | cons V Vs =>
          have he : U = V := hall U (by simp [ha]) V (by simp [ha])
          exact ((List.nodup_cons.mp hn).1 (by simp [he])).elim
      simp only [ha,ht,List.length_cons,List.length_nil]

theorem uniqueB_iff (g : Data) : uniqueB (analyze g) = true ↔
    ∀ R ∈ regions g, ∃! s : Cut (boundary g) (region g R),
      DeltaStar.IsMinimum (SourceGraphDecoding.graph g) (SourceGraphDecoding.capacity g) s := by
  constructor
  · intro hu R hR
    have h := List.all_eq_true.mp hu (analyzeRegion g R) (List.mem_map.mpr ⟨R,hR,rfl⟩)
    exact (singleton_active_iff g R).mp (by simpa only [analyzeRegion,beq_iff_eq] using h)
  · intro hu
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨R,hR,rfl⟩ := List.mem_map.mp hr
    simpa only [analyzeRegion,beq_iff_eq] using (singleton_active_iff g R).mpr (hu R hR)

end
end SixBirdsQGGR.Moves.GraphAcceptance

/- P4144 construction block: NativeGraphGuard.lean -/
/-! P4144 SOURCE ONLY. Same computed rational guard, native-real return and
complete terminal-label coverage. No cached result assumes a native theorem. -/
namespace SixBirdsQGGR.Moves.GraphAcceptance
open CutGraph SourceGraphDecoding

theorem sameFingerprintUnique_iff (before : List RegionResult) (g : Data) (after : List RegionResult) :
    sameFingerprintUnique before g = some after ↔
      after = analyze g ∧ uniqueB after = true ∧
      after.map RegionResult.region = before.map RegionResult.region ∧
      after.map RegionResult.value = before.map RegionResult.value := by
  unfold sameFingerprintUnique
  dsimp only
  split_ifs with h
  · simp only [Option.some.injEq] at *
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    constructor
    · intro he
      subst after
      exact ⟨rfl,h.1.1,h.1.2,h.2⟩
    · exact fun h => h.1.symm
  · constructor
    · intro he
      cases he
    · rintro ⟨rfl,hu,hr,hv⟩
      exact (h (by simp only [Bool.and_eq_true,beq_iff_eq]; exact ⟨⟨hu,hr⟩,hv⟩)).elim

theorem cachedGuardB_earns (g h : Data) (cache : List RegionResult)
    (ha : cachedGuardB g cache h = true) :
    cache = analyze g ∧ uniqueB (analyze g) = true ∧
      uniqueB (analyze h) = true ∧
      (analyze h).map RegionResult.region = (analyze g).map RegionResult.region ∧
      (analyze h).map RegionResult.value = (analyze g).map RegionResult.value := by
  simp only [cachedGuardB,Bool.and_eq_true,beq_iff_eq] at ha
  obtain ⟨⟨hc,hu⟩,hs⟩ := ha
  subst cache
  cases he : sameFingerprintUnique (analyze g) h with
  | none => simp only [he,Option.isSome_none,Bool.false_eq_true] at hs
  | some a =>
    obtain ⟨rfl,hua,hr,hv⟩ := (sameFingerprintUnique_iff _ _ _).mp he
    exact ⟨rfl,hu,hua,hr,hv⟩

theorem fingerprint_of_components (a b : List RegionResult)
    (hr : a.map RegionResult.region = b.map RegionResult.region)
    (hv : a.map RegionResult.value = b.map RegionResult.value) : fingerprint a = fingerprint b := by
  induction a generalizing b with
  | nil =>
    cases b <;> simp_all [fingerprint]
  | cons x xs ih =>
    cases b with
    | nil => simp only [List.map_cons,List.map_nil,List.cons_ne_nil] at hr
    | cons y ys =>
      obtain ⟨hr0,hr1⟩ := List.cons.inj hr
      obtain ⟨hv0,hv1⟩ := List.cons.inj hv
      exact congrArg₂ List.cons (Prod.ext hr0 hv0) (ih ys hr1 hv1)

theorem fingerprint_analyze (g : Data) :
    fingerprint (analyze g) = (regions g).map (fun R => (R,qminimum g R)) := by
  simp only [fingerprint,analyze,List.map_map]
  rfl

theorem guard_matches (g h : Data) (cache : List RegionResult)
    (ha : cachedGuardB g cache h = true) (R : List String) (hR : R ∈ regions g) :
    R ∈ regions h ∧ qminimum g R = qminimum h R := by
  obtain ⟨_,_,_,hr,hv⟩ := cachedGuardB_earns g h cache ha
  have he := fingerprint_of_components (analyze h) (analyze g) hr hv
  have hm : (R,qminimum g R) ∈ fingerprint (analyze g) := by
    exact List.mem_map.mpr ⟨analyzeRegion g R,List.mem_map.mpr ⟨R,hR,rfl⟩,rfl⟩
  rw [← he] at hm
  rw [fingerprint_analyze] at hm
  obtain ⟨U,hU,hp⟩ := List.mem_map.mp hm
  have hUR : U = R := congrArg Prod.fst hp
  subst U
  exact ⟨hU,(congrArg Prod.snd hp).symm⟩

noncomputable section
open scoped Classical

theorem guard_native_proper (g h : Data) (cache : List RegionResult)
    (ha : cachedGuardB g cache h = true) (R : List String) (hR : R ∈ regions g) :
    minCut (SourceGraphDecoding.graph g) (boundary g) (region g R) (SourceGraphDecoding.capacity g) =
      minCut (SourceGraphDecoding.graph h) (boundary h) (region h R) (SourceGraphDecoding.capacity h) ∧
    ∃! s : Cut (boundary h) (region h R),
      DeltaStar.IsMinimum (SourceGraphDecoding.graph h) (SourceGraphDecoding.capacity h) s := by
  obtain ⟨hRh,he⟩ := guard_matches g h cache ha R hR
  have hu := ((uniqueB_iff h).mp (cachedGuardB_earns g h cache ha).2.2.1) R hRh
  refine ⟨?_,hu⟩
  rw [native_value,native_value,he]

theorem region_nil (g : Data) : region g [] = ∅ := by
  ext v
  simp only [region_mem,fixedNodes,List.contains_nil,List.filter_false,List.map_nil,
    List.not_mem_nil,and_false,Finset.notMem_empty]

theorem fixed_full (g : Data) (hg : TerminalValid g) (x : String) :
    x ∈ fixedNodes g g.boundaries ↔ x ∈ terminalNodes g := by
  constructor
  · exact fixed_terminal g g.boundaries x
  · intro hx
    obtain ⟨p,hp,hpx⟩ := List.mem_map.mp hx
    have hk : p.1 ∈ g.boundaries := by
      have hm : p.1 ∈ (g.boundary_nodes.map Prod.fst).toFinset :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)
      rw [((SourceGraphDecoding.terminal_valid_iff g).mp hg).2.2.1] at hm
      exact List.mem_toFinset.mp hm
    exact (fixed_mem g g.boundaries x).mpr ⟨p,hp,hk,hpx⟩

theorem region_full (g : Data) (hg : TerminalValid g) : region g g.boundaries = boundary g := by
  ext v
  simp only [region_mem,fixed_full g hg v.val,← boundary_mem g v,and_self]

theorem guard_native_all_labels (g h : Data) (cache : List RegionResult)
    (vg : Valid g) (vh : Valid h) (hb : g.boundaries = h.boundaries)
    (ha : cachedGuardB g cache h = true) (R : List String) (hR : R <+ g.boundaries) :
    minCut (SourceGraphDecoding.graph g) (boundary g) (region g R) (SourceGraphDecoding.capacity g) =
      minCut (SourceGraphDecoding.graph h) (boundary h) (region h R) (SourceGraphDecoding.capacity h) := by
  have pg := SourceGraphDecoding.capacity_positive g vg.2.1
  have ph := SourceGraphDecoding.capacity_positive h vh.2.1
  by_cases h0 : R = []
  · subst R
    rw [region_nil,region_nil,
      Contraction.empty_minCut _ _ (fun e => (pg e).le),
      Contraction.empty_minCut _ _ (fun e => (ph e).le)]
  by_cases hf : R = g.boundaries
  · subst R
    rw [region_full g vg.1,hb,region_full h vh.1,
      Contraction.full_minCut _ _ (fun e => (pg e).le),
      Contraction.full_minCut _ _ (fun e => (ph e).le)]
  exact (guard_native_proper g h cache ha R ((mem_regions g R).mpr ⟨hR,h0,hf⟩)).1

/-- A proof-level label list for ANY actual terminal vertex subset. Neither
the analyzer nor the cache contains this completeness fact as a field. -/
def labelsFor (g : Data) (A : Finset (Vertex g)) : List String :=
  g.boundaries.filter (fun label => ∃ p : Terminal g,
    terminalLabel g p = label ∧ terminalNode g p ∈ A)

theorem region_surjective (g : Data) (hg : TerminalValid g) (A : Finset (Vertex g))
    (hA : A ⊆ boundary g) :
    ∃ R : List String, R <+ g.boundaries ∧ region g R = A := by
  refine ⟨labelsFor g A,List.filter_sublist,?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨_,hf⟩ := (region_mem g _ v).mp hv
    obtain ⟨p,hp,hl,hpv⟩ := (fixed_mem g _ v.val).mp hf
    have hlabel := (List.mem_filter.mp hl).2
    simp only [decide_eq_true_eq] at hlabel
    obtain ⟨q,hql,hqA⟩ := hlabel
    let tp : Terminal g := ⟨p,List.mem_toFinset.mpr hp⟩
    have he : tp = q := (SourceGraphDecoding.terminalLabel_injective g hg)
      (show terminalLabel g tp = terminalLabel g q from hql.symm)
    have htv : terminalNode g tp = v := Subtype.ext hpv
    rw [← htv,he]
    exact hqA
  · intro hv
    have hbd := hA hv
    have hset : v ∈ FreshContractionEncoding.terminalSet (support g) (terminalNode g) := by
      rw [SourceGraphDecoding.terminalSet_eq_boundary]
      exact hbd
    obtain ⟨p,_,hpv⟩ := Finset.mem_image.mp hset
    have hpl : terminalLabel g p ∈ g.boundaries :=
      (SourceGraphDecoding.declared_label_coverage g hg _).mpr ⟨p,rfl⟩
    have hl : terminalLabel g p ∈ labelsFor g A := by
      apply List.mem_filter.mpr
      exact ⟨hpl,by simp only [decide_eq_true_eq]; exact ⟨p,rfl,hpv.symm ▸ hv⟩⟩
    apply (region_mem g _ v).mpr
    refine ⟨hbd,(fixed_mem g _ v.val).mpr ?_⟩
    exact ⟨p.val,List.mem_toFinset.mp p.property,hl,congrArg Subtype.val hpv⟩

theorem guard_complete_native (g h : Data) (cache : List RegionResult)
    (vg : Valid g) (vh : Valid h) (hb : g.boundaries = h.boundaries)
    (ha : cachedGuardB g cache h = true) (A : Finset (Vertex g)) (hA : A ⊆ boundary g) :
    ∃ R : List String, R <+ g.boundaries ∧ region g R = A ∧
      minCut (SourceGraphDecoding.graph g) (boundary g) A (SourceGraphDecoding.capacity g) =
        minCut (SourceGraphDecoding.graph h) (boundary h) (region h R) (SourceGraphDecoding.capacity h) := by
  obtain ⟨R,hR,he⟩ := region_surjective g vg.1 A hA
  exact ⟨R,hR,he,he ▸ guard_native_all_labels g h cache vg vh hb ha R hR⟩

/-- Proper-query uniqueness is exactly what the source guard earns. Empty/full
readout equality is earned separately; their uniqueness is NOT assumed. -/
theorem guard_target_unique (g h : Data) (cache : List RegionResult)
    (ha : cachedGuardB g cache h = true) :
    ∀ R ∈ regions h, ∃! s : Cut (boundary h) (region h R),
      DeltaStar.IsMinimum (SourceGraphDecoding.graph h) (SourceGraphDecoding.capacity h) s :=
  (uniqueB_iff h).mp (cachedGuardB_earns g h cache ha).2.2.1

theorem guard_target_unique_vertices (g h : Data) (cache : List RegionResult)
    (vh : Valid h) (ha : cachedGuardB g cache h = true)
    (A : Finset (Vertex h)) (hA : A ⊆ boundary h) (h0 : A ≠ ∅) (hf : A ≠ boundary h) :
    ∃! s : Cut (boundary h) A,
      DeltaStar.IsMinimum (SourceGraphDecoding.graph h) (SourceGraphDecoding.capacity h) s := by
  obtain ⟨R,hR,he⟩ := region_surjective h vh.1 A hA
  have hn : R ≠ [] := by
    intro hr
    apply h0
    rw [← he,hr,region_nil]
  have ht : R ≠ h.boundaries := by
    intro hr
    apply hf
    rw [← he,hr,region_full h vh.1]
  have hu := guard_target_unique g h cache ha R ((mem_regions h R).mpr ⟨hR,hn,ht⟩)
  rw [he] at hu
  exact hu

def selectedCut (g : Data) (R : List String) : Cut (boundary g) (region g R) :=
  cut g R (selected g R) ((active_iff g R _).mp (selected_active g R)).1

theorem selectedCut_minimum (g : Data) (R : List String) :
    DeltaStar.IsMinimum (SourceGraphDecoding.graph g) (SourceGraphDecoding.capacity g) (selectedCut g R) :=
  cut_minimum g R (selected g R) (selected_active g R)

/-- The cached incidence/sides selected by the dispatcher are the actual full
source minimizer once source cache identity and source uniqueness are checked. -/
theorem guard_source_selected (g h : Data) (cache : List RegionResult)
    (ha : cachedGuardB g cache h = true) (R : List String) (hR : R ∈ regions g)
    (s : Cut (boundary g) (region g R))
    (hs : DeltaStar.IsMinimum (SourceGraphDecoding.graph g) (SourceGraphDecoding.capacity g) s) :
    s = selectedCut g R := by
  obtain ⟨t,ht,hu⟩ := ((uniqueB_iff g).mp (cachedGuardB_earns g h cache ha).2.1) R hR
  exact (hu s hs).trans (hu _ (selectedCut_minimum g R)).symm

end
end SixBirdsQGGR.Moves.GraphAcceptance

/- P4144 construction block: GraphDispatcher.lean -/
/-!
P4144 SOURCE-ONLY dispatcher binding. These are the actual source family
actions, not tags attached to arbitrary graphs. Local laws are not reproved:
the computed common guard pays each accepted action's native semantic return.
Only library maps, folds, filters, sorts, finite combinations and exact rational
arithmetic occur in the executable definitions. No new runtime recursion.
-/
namespace SixBirdsQGGR.Moves.GraphAcceptance
open CutGraph SourceGraphDecoding

def rowKey (r : Row) : String × String := (min r.left r.right,max r.left r.right)
def pairLe (p q : String × String) : Bool :=
  decide (p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 ≤ q.2)
def sumFor (rs : List Row) (p : String × String) : ℚ :=
  (rs.map (fun r => if rowKey r = p then r.weight else 0)).sum
def normalizeRows (rs : List Row) : List Row :=
  ((rs.map rowKey).dedup.mergeSort pairLe).filterMap (fun p =>
    let q := sumFor rs p
    if 0 < q then some ⟨p.1,p.2,q⟩ else none)

/-- Actual make_graph: reject a self edge, group every unordered occurrence,
discard nonpositive sums, and sort map tuples. Typed inputs are Fraction-valued.
The original empty-dict fallback is retained, not silently omitted. -/
def makeGraph? (g : Data) (suffix : String) (rs : List Row)
    (mapping : List (String × String)) : Option Data :=
  if rs.any (fun r => r.left == r.right) then none else
    let mapping' := if mapping.isEmpty then g.boundaries.map (fun s => (s,s)) else mapping
    some ⟨g.name ++ suffix,g.family,g.boundaries,
      mapping'.mergeSort (fun p q => decide (p.1 ≤ q.1)),normalizeRows rs⟩

def incident (g : Data) (v : String) : List Row :=
  g.weighted_edges.filter (fun r => r.left == v || r.right == v)
def other (v : String) (r : Row) : String := if r.left = v then r.right else r.left
def outside (g : Data) (v : String) : List Row :=
  g.weighted_edges.filter (fun r => r.left != v && r.right != v)
def nonterminalB (g : Data) (v : String) : Bool := !((terminalNodes g).contains v)

def seriesAction? (g : Data) (v : String) : Option Data := do
  if !((nodes g).contains v) || !nonterminalB g v then none else
    match incident g v with
    | [r,s] =>
      makeGraph? g ("_series_" ++ v)
        (outside g v ++ [⟨other v r,other v s,min r.weight s.weight⟩]) g.boundary_nodes
    | _ => none

/-- The historical source uses the literal name <u+v>, including possible
collisions. No fresh-name restriction or FreshProgram substitute is imposed. -/
def mergedName (u v : String) : String := "<" ++ u ++ "+" ++ v ++ ">"
def contractName (u v x : String) : String := if x = u ∨ x = v then mergedName u v else x
def contractionAction? (g : Data) (u v suffix : String) : Option Data :=
  let rs := (g.weighted_edges.map (fun r =>
    (⟨contractName u v r.left,contractName u v r.right,r.weight⟩ : Row))).filter
      (fun r => r.left != r.right)
  let mapping := g.boundary_nodes.map (fun p => (p.1,contractName u v p.2))
  makeGraph? g suffix rs mapping

def zeroColumnB (g : Data) (r : Row) : Bool := (regions g).all (fun R =>
  bits g R (selected g R) r.left == bits g R (selected g R) r.right)
def zeroColumnAction? (g : Data) (i : ℕ) : Option Data := do
  let r ← g.weighted_edges[i]?
  if zeroColumnB g r then
    let suffix := if (terminalNodes g).contains r.left || (terminalNodes g).contains r.right
      then "_saturated" else "_zero"
    contractionAction? g r.left r.right suffix
  else none

def inseparableB (g : Data) (u v : String) : Bool :=
  decide (u < v) && (nodes g).contains u && (nodes g).contains v &&
  nonterminalB g u && nonterminalB g v &&
  (regions g).all (fun R => bits g R (selected g R) u == bits g R (selected g R) v)
def inseparableAction? (g : Data) (u v : String) : Option Data :=
  if inseparableB g u v then contractionAction? g u v "_inseparable" else none

def moduleRows (g : Data) (M : List String) : List Row :=
  g.weighted_edges.filter (fun r => M.contains r.left || M.contains r.right)
def moduleGateways (g : Data) (M : List String) : List String :=
  (g.weighted_edges.flatMap (fun r =>
    if M.contains r.left && !M.contains r.right then [r.right]
    else if M.contains r.right && !M.contains r.left then [r.left] else [])).dedup.mergeSort (· ≤ ·)
def internalEdgeB (g : Data) (M : List String) : Bool :=
  g.weighted_edges.any (fun r => M.contains r.left && M.contains r.right)
def moduleCost (g : Data) (M : List String) (u v : String) (U : List String) : ℚ :=
  qrowCost (moduleRows g M) (fun x => x == v || U.contains x)
def moduleCosts (g : Data) (M : List String) (u v : String) : List ℚ :=
  (subsets M).map (moduleCost g M u v)

theorem moduleCosts_ne_nil (g : Data) (M : List String) (u v : String) :
    moduleCosts g M u v ≠ [] :=
  List.ne_nil_of_mem (List.mem_map.mpr ⟨[],List.mem_sublists.mpr (List.nil_sublist _),rfl⟩)

def moduleMinimum (g : Data) (M : List String) (u v : String) : ℚ :=
  ((moduleCosts g M u v).mergeSort (· ≤ ·)).headD 0
def moduleUniqueB (g : Data) (M : List String) (u v : String) : Bool :=
  match (moduleCosts g M u v).mergeSort (· ≤ ·) with
  | [] => false
  | [_] => true
  | a :: b :: _ => decide (a < b)
def moduleAction? (g : Data) (M : List String) : Option Data := do
  if !((subsets (freeNodes g)).contains M) || M.isEmpty || !internalEdgeB g M then none else
    match moduleGateways g M with
    | [u,v] =>
      if moduleUniqueB g M u v then
        let h ← makeGraph? g "_two_terminal"
          (g.weighted_edges.filter (fun r => !M.contains r.left && !M.contains r.right) ++
            [⟨u,v,moduleMinimum g M u v⟩]) g.boundary_nodes
        if h.weighted_edges.length < g.weighted_edges.length then some h else none
      else none
    | _ => none

def pairRow? (g : Data) (u v : String) : Option Row :=
  g.weighted_edges.find? (fun r => r.left == u && r.right == v)
def deltaCenter (u v w : String) : String := "<Y:" ++ u ++ "+" ++ v ++ "+" ++ w ++ ">"
def deltaAction? (g : Data) (u v w : String) : Option Data := do
  if !(decide (u < v ∧ v < w)) then none else
    let r ← pairRow? g u v
    let s ← pairRow? g u w
    let t ← pairRow? g v w
    let z := deltaCenter u v w
    if (nodes g).contains z then none else
      makeGraph? g "_delta_y"
        (g.weighted_edges.filter (fun e =>
          !(rowKey e == (u,v) || rowKey e == (u,w) || rowKey e == (v,w))) ++
          [⟨u,z,r.weight+s.weight⟩,⟨v,z,r.weight+t.weight⟩,⟨w,z,s.weight+t.weight⟩]) g.boundary_nodes

def starAction? (g : Data) (z : String) : Option Data := do
  if !((nodes g).contains z) || !nonterminalB g z then none else
    let ns := ((incident g z).map (fun r => (other z r,r.weight))).mergeSort
      (fun p q => decide (p.1 ≤ q.1))
    match ns with
    | [(u,a),(v,b),(w,c)] =>
      let p := (a+b-c)/2
      let q := (a+c-b)/2
      let r := (b+c-a)/2
      if 0 < p && 0 < q && 0 < r then
        makeGraph? g "_y_delta" (outside g z ++ [⟨u,v,p⟩,⟨u,w,q⟩,⟨v,w,r⟩]) g.boundary_nodes
      else none
    | _ => none

inductive Move where
  | series (center : String)
  | module (interior : List String)
  | zeroColumn (occurrence : ℕ)
  | inseparable (left right : String)
  | delta (first second third : String)
  | star (center : String)
  deriving DecidableEq, Repr

def execute? (g : Data) : Move → Option Data
  | .series v => seriesAction? g v
  | .module M => moduleAction? g M
  | .zeroColumn i => zeroColumnAction? g i
  | .inseparable u v => inseparableAction? g u v
  | .delta u v w => deltaAction? g u v w
  | .star z => starAction? g z

/-- Library combinations reversed into itertools.combinations order. Every
module cardinality 1..|interior| is included. There is no size/degree cutoff. -/
def moduleChoices (g : Data) : List (List String) :=
  (List.range (freeNodes g).length).flatMap (fun k => (List.sublistsLen (k+1) (freeNodes g)).reverse)
def potentialMoves (g : Data) : List Move :=
  (nodes g).map Move.series ++
  (moduleChoices g).map Move.module ++
  (List.range g.weighted_edges.length).map Move.zeroColumn ++
  ((List.sublistsLen 2 (nodes g)).reverse.filterMap (fun U =>
    match U with | [u,v] => some (.inseparable u v) | _ => none)) ++
  ((List.sublistsLen 3 (nodes g)).reverse.filterMap (fun U =>
    match U with | [u,v,w] => some (.delta u v w) | _ => none)) ++
  (nodes g).map Move.star

def proposals (g : Data) : List (Move × Data) :=
  (potentialMoves g).filterMap (fun m => (execute? g m).map (fun h => (m,h)))

def admitB (g : Data) (cache : List RegionResult) (m : Move) (h : Data) : Bool :=
  structuralB g && structuralB h && (potentialMoves g).contains m &&
    (execute? g m == some h) && cachedGuardB g cache h

def SourceStep (g h : Data) : Prop := ∃ m, admitB g (analyze g) m h = true
def GuardedInverse (g h : Data) : Prop := SourceStep h g

/-- Actual action first, then the computed/validated common guard. The optional
cache is data checked against analyze source; no native correctness is trusted. -/
def checkedCachedMove? (raw : Lean.Json) (cache : List RegionResult) (m : Move) : Option Data := do
  let g ← SourceGraphDecoding.graph? raw
  let h ← execute? g m
  if admitB g cache m h then some h else none

def checkedMove? (raw : Lean.Json) (m : Move) : Option Data := do
  let g ← SourceGraphDecoding.graph? raw
  let h ← execute? g m
  if admitB g (analyze g) m h then some h else none

theorem moduleChoices_iff (g : Data) (M : List String) :
    M ∈ moduleChoices g ↔ M <+ freeNodes g ∧ M ≠ [] := by
  simp only [moduleChoices,List.mem_flatMap,List.mem_range,List.mem_reverse,List.mem_sublistsLen]
  constructor
  · rintro ⟨k,hk,hM,hlen⟩
    exact ⟨hM,fun he => by simp only [he,List.length_nil] at hlen; omega⟩
  · rintro ⟨hM,hne⟩
    have hpos : 0 < M.length := List.length_pos_iff.mpr hne
    have hlen := hM.length_le
    refine ⟨M.length-1,by omega,hM,by omega⟩

theorem series_choice (g : Data) (v : String) (hv : v ∈ nodes g) :
    Move.series v ∈ potentialMoves g := by
  simp only [potentialMoves,List.mem_append,or_assoc]
  exact Or.inl (List.mem_map.mpr ⟨v,hv,rfl⟩)

theorem module_choice (g : Data) (M : List String) (hM : M <+ freeNodes g) (hne : M ≠ []) :
    Move.module M ∈ potentialMoves g := by
  simp only [potentialMoves,List.mem_append,or_assoc]
  exact Or.inr (Or.inl (List.mem_map.mpr ⟨M,(moduleChoices_iff g M).mpr ⟨hM,hne⟩,rfl⟩))

theorem zero_column_choice (g : Data) (i : ℕ) (hi : i < g.weighted_edges.length) :
    Move.zeroColumn i ∈ potentialMoves g := by
  simp only [potentialMoves,List.mem_append,or_assoc]
  exact Or.inr (Or.inr (Or.inl (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)))

theorem inseparable_choice (g : Data) (u v : String) (hp : [u,v] <+ nodes g) :
    Move.inseparable u v ∈ potentialMoves g := by
  simp only [potentialMoves,List.mem_append,or_assoc]
  exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_filterMap.mpr ⟨[u,v],List.mem_reverse.mpr
    (List.mem_sublistsLen.mpr ⟨hp,rfl⟩),rfl⟩))))

theorem delta_choice (g : Data) (u v w : String) (hp : [u,v,w] <+ nodes g) :
    Move.delta u v w ∈ potentialMoves g := by
  simp only [potentialMoves,List.mem_append,or_assoc]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_filterMap.mpr
    ⟨[u,v,w],List.mem_reverse.mpr (List.mem_sublistsLen.mpr ⟨hp,rfl⟩),rfl⟩)))))

theorem star_choice (g : Data) (v : String) (hv : v ∈ nodes g) :
    Move.star v ∈ potentialMoves g := by
  simp only [potentialMoves,List.mem_append,or_assoc]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_map.mpr ⟨v,hv,rfl⟩)))))

theorem proposal_iff (g h : Data) (m : Move) :
    (m,h) ∈ proposals g ↔ m ∈ potentialMoves g ∧ execute? g m = some h := by
  simp only [proposals,List.mem_filterMap,Option.map_eq_some_iff]
  constructor
  · rintro ⟨m',hm',h',he,hpair⟩
    have hmk : m' = m := congrArg Prod.fst hpair
    have hhk : h' = h := congrArg Prod.snd hpair
    subst m'
    subst h'
    exact ⟨hm',he⟩
  · rintro ⟨hm,he⟩
    exact ⟨m,hm,h,he,rfl⟩

theorem admitB_iff (g h : Data) (cache : List RegionResult) (m : Move) :
    admitB g cache m h = true ↔
      Valid g ∧ Valid h ∧ m ∈ potentialMoves g ∧ execute? g m = some h ∧
      cachedGuardB g cache h = true := by
  simp only [admitB,Bool.and_eq_true,structuralB_iff,List.contains_iff_mem,beq_iff_eq,and_assoc]

theorem makeGraph_boundaries (g h : Data) (suffix : String) (rs : List Row) (mapping : List (String × String))
    (he : makeGraph? g suffix rs mapping = some h) : h.boundaries = g.boundaries := by
  unfold makeGraph? at he
  split_ifs at he <;> cases he <;> rfl

theorem execute_boundaries (g h : Data) (m : Move) (he : execute? g m = some h) :
    h.boundaries = g.boundaries := by
  cases m with
  | series z =>
    simp only [execute?,seriesAction?] at he
    split at he
    · cases he
    · split at he
      · exact makeGraph_boundaries _ _ _ _ _ he
      · cases he
  | module M =>
    simp only [execute?,moduleAction?] at he
    split at he
    · cases he
    · split at he
      · split at he
        · change Option.bind _ (fun a : Data => if a.weighted_edges.length < g.weighted_edges.length then some a else none) = some h at he
          obtain ⟨a,ha,hif⟩ := Option.bind_eq_some_iff.mp he
          split at hif
          · have ha' : a = h := Option.some.inj hif
            subst a
            exact makeGraph_boundaries _ _ _ _ _ ha
          · cases hif
        · cases he
      · cases he
  | zeroColumn i =>
    simp only [execute?] at he
    change Option.bind g.weighted_edges[i]? (fun r : Row =>
      if zeroColumnB g r then contractionAction? g r.left r.right
        (if (terminalNodes g).contains r.left || (terminalNodes g).contains r.right
          then "_saturated" else "_zero") else none) = some h at he
    rw [Option.bind_eq_some_iff] at he
    obtain ⟨r,_,he⟩ := he
    split at he
    · exact makeGraph_boundaries _ _ _ _ _ he
    · cases he
  | inseparable u v =>
    simp only [execute?,inseparableAction?] at he
    split at he
    · exact makeGraph_boundaries _ _ _ _ _ he
    · cases he
  | delta u v w =>
    simp only [execute?] at he
    change (if !(decide (u < v ∧ v < w)) then none else
      Option.bind (pairRow? g u v) (fun r =>
        Option.bind (pairRow? g u w) (fun s =>
          Option.bind (pairRow? g v w) (fun t =>
            if (nodes g).contains (deltaCenter u v w) then none else
              makeGraph? g "_delta_y"
                (g.weighted_edges.filter (fun e =>
                  !(rowKey e == (u,v) || rowKey e == (u,w) || rowKey e == (v,w))) ++
                  [⟨u,deltaCenter u v w,r.weight+s.weight⟩,
                   ⟨v,deltaCenter u v w,r.weight+t.weight⟩,
                   ⟨w,deltaCenter u v w,s.weight+t.weight⟩]) g.boundary_nodes)))) = some h at he
    split at he
    · cases he
    · simp only [Option.bind_eq_some_iff] at he
      obtain ⟨r,_,s,_,t,_,he⟩ := he
      split at he
      · cases he
      · exact makeGraph_boundaries _ _ _ _ _ he
  | star z =>
    simp only [execute?,starAction?] at he
    split at he
    · cases he
    · split at he
      · split at he
        · exact makeGraph_boundaries _ _ _ _ _ he
        · cases he
      · cases he

theorem admitted_structure (g h : Data) (cache : List RegionResult) (m : Move)
    (ha : admitB g cache m h = true) :
    Valid g ∧ Valid h ∧ h.boundaries = g.boundaries ∧ (m,h) ∈ proposals g := by
  obtain ⟨vg,vh,hm,he,_⟩ := (admitB_iff g h cache m).mp ha
  exact ⟨vg,vh,execute_boundaries g h m he,(proposal_iff g h m).mpr ⟨hm,he⟩⟩

theorem checkedCachedMove_iff (raw : Lean.Json) (cache : List RegionResult) (m : Move) (h : Data) :
    checkedCachedMove? raw cache m = some h ↔
      ∃ g, SourceGraphDecoding.graph? raw = some g ∧ admitB g cache m h = true := by
  change Option.bind (SourceGraphDecoding.graph? raw) (fun g =>
    Option.bind (execute? g m) (fun h => if admitB g cache m h then some h else none)) = some h ↔ _
  simp only [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨g,hg,h',he,hif⟩
    split_ifs at hif with ha
    · have hh : h' = h := Option.some.inj hif
      subst h'
      exact ⟨g,hg,ha⟩
  · rintro ⟨g,hg,ha⟩
    have he := ((admitB_iff g h cache m).mp ha).2.2.2.1
    exact ⟨g,hg,h,he,if_pos ha⟩

theorem checkedMove_iff (raw : Lean.Json) (m : Move) (h : Data) :
    checkedMove? raw m = some h ↔
      ∃ g, SourceGraphDecoding.graph? raw = some g ∧ admitB g (analyze g) m h = true := by
  change Option.bind (SourceGraphDecoding.graph? raw) (fun g =>
    Option.bind (execute? g m) (fun h => if admitB g (analyze g) m h then some h else none)) = some h ↔ _
  simp only [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨g,hg,h',he,hif⟩
    split_ifs at hif with ha
    · have hh : h' = h := Option.some.inj hif
      subst h'
      exact ⟨g,hg,ha⟩
  · rintro ⟨g,hg,ha⟩
    have he := ((admitB_iff g h (analyze g) m).mp ha).2.2.2.1
    exact ⟨g,hg,h,he,if_pos ha⟩

noncomputable section
open scoped Classical

theorem admitted_native_return (g h : Data) (cache : List RegionResult) (m : Move)
    (ha : admitB g cache m h = true) :
    (∀ R ∈ regions g,
      minCut (SourceGraphDecoding.graph g) (boundary g) (region g R) (SourceGraphDecoding.capacity g) =
        minCut (SourceGraphDecoding.graph h) (boundary h) (region h R) (SourceGraphDecoding.capacity h)) ∧
    (∀ R ∈ regions h, ∃! s : Cut (boundary h) (region h R),
      DeltaStar.IsMinimum (SourceGraphDecoding.graph h) (SourceGraphDecoding.capacity h) s) ∧
    ∀ A : Finset (Vertex g), A ⊆ boundary g →
      ∃ R : List String, R <+ g.boundaries ∧ region g R = A ∧
        minCut (SourceGraphDecoding.graph g) (boundary g) A (SourceGraphDecoding.capacity g) =
          minCut (SourceGraphDecoding.graph h) (boundary h) (region h R) (SourceGraphDecoding.capacity h) := by
  obtain ⟨vg,vh,_,he,hguard⟩ := (admitB_iff g h cache m).mp ha
  refine ⟨fun R hR => (guard_native_proper g h cache hguard R hR).1,
    guard_target_unique g h cache hguard,?_⟩
  intro A hA
  exact guard_complete_native g h cache vg vh (execute_boundaries g h m he).symm hguard A hA

theorem source_step_native (g h : Data) (hs : SourceStep g h) :
    ∀ R ∈ regions g,
      minCut (SourceGraphDecoding.graph g) (boundary g) (region g R) (SourceGraphDecoding.capacity g) =
        minCut (SourceGraphDecoding.graph h) (boundary h) (region h R) (SourceGraphDecoding.capacity h) := by
  obtain ⟨m,hm⟩ := hs
  exact (admitted_native_return g h (analyze g) m hm).1

theorem source_step_target_unique (g h : Data) (hs : SourceStep g h) :
    ∀ R ∈ regions h, ∃! s : Cut (boundary h) (region h R),
      DeltaStar.IsMinimum (SourceGraphDecoding.graph h) (SourceGraphDecoding.capacity h) s := by
  obtain ⟨m,hm⟩ := hs
  exact (admitted_native_return g h (analyze g) m hm).2.1

theorem admitted_target_unique_vertices (g h : Data) (cache : List RegionResult) (m : Move)
    (ha : admitB g cache m h = true) (A : Finset (Vertex h))
    (hA : A ⊆ boundary h) (h0 : A ≠ ∅) (hf : A ≠ boundary h) :
    ∃! s : Cut (boundary h) A,
      DeltaStar.IsMinimum (SourceGraphDecoding.graph h) (SourceGraphDecoding.capacity h) s := by
  obtain ⟨_,vh,_,_,hguard⟩ := (admitB_iff g h cache m).mp ha
  exact guard_target_unique_vertices g h cache vh hguard A hA h0 hf

theorem zero_column_native (g h : Data) (cache : List RegionResult)
    (hg : cachedGuardB g cache h = true) (e : Occurrence g)
    (hz : zeroColumnB g (g.weighted_edges.get e) = true)
    (R : List String) (hR : R ∈ regions g)
    (s : Cut (boundary g) (region g R))
    (hs : DeltaStar.IsMinimum (SourceGraphDecoding.graph g) (SourceGraphDecoding.capacity g) s) :
    CutGraph.incidence (SourceGraphDecoding.graph g) (boundary g) (region g R) s e = 0 := by
  rw [guard_source_selected g h cache hg R hR s hs]
  apply (Contraction.incidence_zero_iff _ _ _ _ e).mpr
  have hb := List.all_eq_true.mp hz R hR
  change bits g R (selected g R) (g.weighted_edges.get e).left =
    bits g R (selected g R) (g.weighted_edges.get e).right
  exact beq_iff_eq.mp hb

theorem inseparable_native (g h : Data) (cache : List RegionResult)
    (hg : cachedGuardB g cache h = true) (u v : String)
    (hu : u ∈ support g) (hv : v ∈ support g) (hi : inseparableB g u v = true)
    (R : List String) (hR : R ∈ regions g)
    (s : Cut (boundary g) (region g R))
    (hs : DeltaStar.IsMinimum (SourceGraphDecoding.graph g) (SourceGraphDecoding.capacity g) s) :
    s.val ⟨u,hu⟩ = s.val ⟨v,hv⟩ := by
  rw [guard_source_selected g h cache hg R hR s hs]
  have hall : (regions g).all (fun R => bits g R (selected g R) u == bits g R (selected g R) v) = true := by
    simp only [inseparableB,Bool.and_eq_true] at hi
    exact hi.2
  exact beq_iff_eq.mp (List.all_eq_true.mp hall R hR)

theorem checked_move_native (raw : Lean.Json) (m : Move) (h : Data)
    (hc : checkedMove? raw m = some h) :
    ∃ g, SourceGraphDecoding.GraphDenotes raw g ∧
      Valid g ∧ Valid h ∧ (m,h) ∈ proposals g ∧ h.boundaries = g.boundaries ∧
      (∀ A : Finset (Vertex g), A ⊆ boundary g →
        ∃ R : List String, R <+ g.boundaries ∧ region g R = A ∧
          minCut (SourceGraphDecoding.graph g) (boundary g) A (SourceGraphDecoding.capacity g) =
            minCut (SourceGraphDecoding.graph h) (boundary h) (region h R) (SourceGraphDecoding.capacity h)) ∧
      (∀ A : Finset (Vertex h), A ⊆ boundary h → A ≠ ∅ → A ≠ boundary h →
        ∃! s : Cut (boundary h) A,
          DeltaStar.IsMinimum (SourceGraphDecoding.graph h) (SourceGraphDecoding.capacity h) s) := by
  obtain ⟨g,hg,ha⟩ := (checkedMove_iff raw m h).mp hc
  obtain ⟨vg,vh,hb,hp⟩ := admitted_structure g h (analyze g) m ha
  exact ⟨g,SourceGraphDecoding.graph_sound hg,vg,vh,hp,hb,
    (admitted_native_return g h (analyze g) m ha).2.2,
    fun A hA h0 hf => admitted_target_unique_vertices g h (analyze g) m ha A hA h0 hf⟩

end
end SixBirdsQGGR.Moves.GraphAcceptance

