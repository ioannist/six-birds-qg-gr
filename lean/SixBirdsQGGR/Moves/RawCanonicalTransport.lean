import SixBirdsQGGR.Moves.FiniteTopologyKey
import SixBirdsQGGR.Moves.NativeReweightTransport
import SixBirdsQGGR.Moves.FreshPrimitiveAffineExtraction
import Mathlib.Data.List.FinRange

/-!
P4387 SOURCE ONLY. Original T7.COVERAGE, constructive repaired-representative
return and an explicit obstruction to nominal-selector transport.

The target snapshot is CONSTRUCTED: replay the original rational capacities
through the complete topology occurrence equivalence, then map normRow over
every stored row. No row is dropped or grouped, including zero occurrences.
The resulting actual WeightedIso/ordinary target validity and six-family
Frame/Primitive/schema applicability returns are earned below.

IMPORTANT UNPAID BRIDGE: these actual rational-source returns do not prove a
single choice of target FreshAffineSchema, input/output occurrence maps and
chosen module/port branches whose coefficients/evaluations commute for EVERY
independent REAL x. No such law is assumed or claimed. That exact raw-schema
bridge, name-change normalizer/word coverage and full T7.COVERAGE remain open.
No Lean/lake/object/audit/review/agents/canonical/sibling/frozen edit occurred.
-/
noncomputable section
open scoped Classical List
namespace SixBirdsQGGR.Moves.RawCanonicalTransport
open SixBirdsQGGR
open SourceGraphDecoding TerminalFixedWeightedKey FixedInverseTemplates FiniteTopologyKey
open AffineWordCells ConcreteAffineMoves ModuleUniqueBranches FreshAffineSchema
variable {g h : Data}

def replayWeights (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) : Occurrence h → ℚ :=
  fun k => actualWeights g ((topologyOccurrences i).symm k)

def replay (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) : Data := reweight h (replayWeights i)

def orient (d : Data) : Data := { d with weighted_edges := d.weighted_edges.map normRow }

/-- This is orientation ONLY, not GraphAcceptance.normalizeRows. -/
def representative (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) : Data := orient (replay i)

theorem representative_edges (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) :
    (representative i).weighted_edges = List.ofFn (fun k : Occurrence h =>
      normRow (⟨(h.weighted_edges.get k).left, (h.weighted_edges.get k).right, replayWeights i k⟩ : Row)) := by
  dsimp only [representative, orient, replay, reweight, Frame.rows, actualFrame]
  exact List.map_ofFn _ normRow

theorem representative_edgeCount (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) :
    (representative i).weighted_edges.length = h.weighted_edges.length := by
  rw [representative_edges, List.length_ofFn]

def targetOccurrences (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) :
    Occurrence h ≃ Occurrence (representative i) := finCongr (representative_edgeCount i).symm

def sourceOccurrences (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) :
    Occurrence g ≃ Occurrence (representative i) := (topologyOccurrences i).trans (targetOccurrences i)

theorem representative_get (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (k : Occurrence h) :
    (representative i).weighted_edges.get (targetOccurrences i k) =
      normRow (⟨(h.weighted_edges.get k).left, (h.weighted_edges.get k).right, replayWeights i k⟩ : Row) := by
  have hv := congrArg (fun rs : List Row => rs[k.val]?) (representative_edges i)
  have hl : k.val < (representative i).weighted_edges.length := by
    rw [representative_edgeCount]
    exact k.isLt
  have hr : k.val < (List.ofFn (fun p : Occurrence h =>
      normRow (⟨(h.weighted_edges.get p).left, (h.weighted_edges.get p).right,
        replayWeights i p⟩ : Row))).length := by
    simpa only [List.length_ofFn] using k.isLt
  dsimp only [] at hv
  rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr] at hv
  have hv' := Option.some.inj hv
  simp only [List.getElem_ofFn] at hv'
  exact hv'

theorem replay_at_occurrence (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (j : Occurrence g) :
    replayWeights i (topologyOccurrences i j) = actualWeights g j :=
  congrArg (actualWeights g) ((topologyOccurrences i).symm_apply_apply j)

/-- Full original capacity and unordered endpoint row, at an earned explicit
bijection of ALL occurrences. Original target nominal capacities are irrelevant. -/
theorem source_row_return (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (j : Occurrence g) :
    (representative i).weighted_edges.get (sourceOccurrences i j) = mapRow i.map (g.weighted_edges.get j) := by
  change (representative i).weighted_edges.get (targetOccurrences i (topologyOccurrences i j)) = _
  rw [representative_get]
  have hp := topologyOccurrence_endpoints i j
  dsimp only [normRow, mapRow]
  rw [replay_at_occurrence]
  exact congrArg (fun p : String × String =>
    (⟨p.1, p.2, actualWeights g j⟩ : Row)) hp

theorem orient_support (d : Data) : support (orient d) = support d := by
  ext x
  rw [mem_support, mem_support]
  constructor
  · rintro (ht | ⟨r, hr, hx⟩)
    · exact Or.inl ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      exact Or.inr ⟨s, hs, (minmax_endpoint s.left s.right x).mp hx⟩
  · rintro (ht | ⟨r, hr, hx⟩)
    · exact Or.inl ht
    · exact Or.inr ⟨normRow r, List.mem_map.mpr ⟨r, hr, rfl⟩,
        (minmax_endpoint r.left r.right x).mpr hx⟩

theorem representative_support (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) :
    support (representative i) = support h := by
  rw [representative, orient_support]
  exact NativeReweightTransport.support_reweight h (replayWeights i)

theorem ofFn_comp_equiv {α : Type*} {n m : ℕ} (e : Fin n ≃ Fin m) (f : Fin m → α) :
    (List.ofFn (fun j => f (e j))).Perm (List.ofFn f) := by
  have hn : n = m := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst m
  exact Equiv.Perm.ofFn_comp_perm e f

theorem representative_row_perm (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) :
    (mapRows g i.map).Perm (rows (representative i)) := by
  have hp := ofFn_comp_equiv (sourceOccurrences i)
    (fun k : Occurrence (representative i) => normRow ((representative i).weighted_edges.get k))
  have hv : (fun j : Occurrence g => normRow ((representative i).weighted_edges.get (sourceOccurrences i j))) =
      (fun j : Occurrence g => mapRow i.map (g.weighted_edges.get j)) := by
    funext j
    rw [source_row_return]
    exact normRow_idempotent _
  rw [hv, ofFn_get_map, ofFn_get_map] at hp
  exact hp

/-- The desired actual weighted isomorphism is EARNED from topology, full
capacity replay, row orientation and the complete occurrence bijection. -/
def representativeIso (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) : WeightedIso g (representative i) where
  map := i.map
  inv := i.inv
  map_mem := by
    intro x hx
    rw [representative_support]
    have hx0 : x ∈ support (zeroSnapshot g) := by
      rw [zeroSnapshot, NativeReweightTransport.support_reweight]
      exact hx
    have hy := i.map_mem x hx0
    simpa only [zeroSnapshot, NativeReweightTransport.support_reweight] using hy
  inv_mem := by
    intro x hx
    have hx0 : x ∈ support (zeroSnapshot h) := by
      rw [zeroSnapshot, NativeReweightTransport.support_reweight, ← representative_support i]
      exact hx
    have hy := i.inv_mem x hx0
    simpa only [zeroSnapshot, NativeReweightTransport.support_reweight] using hy
  left_inv := by
    intro x hx
    apply i.left_inv
    simpa only [zeroSnapshot, NativeReweightTransport.support_reweight] using hx
  right_inv := by
    intro x hx
    apply i.right_inv
    rw [zeroSnapshot, NativeReweightTransport.support_reweight, ← representative_support i]
    exact hx
  ordered_labels := i.ordered_labels
  terminal_rows := i.terminal_rows
  edge_rows := representative_row_perm i

theorem representative_canonical (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (hc : ∀ r ∈ g.weighted_edges, r.left < r.right) :
    ∀ r ∈ (representative i).weighted_edges, r.left < r.right := by
  intro r hr
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp hr
  let j := (sourceOccurrences i).symm k
  have he : (representative i).weighted_edges.get k = mapRow i.map (g.weighted_edges.get j) := by
    simpa only [j, Equiv.apply_symm_apply] using source_row_return i j
  rw [← hk, he]
  change min (i.map (g.weighted_edges.get j).left) (i.map (g.weighted_edges.get j).right) <
    max (i.map (g.weighted_edges.get j).left) (i.map (g.weighted_edges.get j).right)
  apply min_lt_max.mpr
  intro hm
  have hn := ne_of_lt (hc (g.weighted_edges.get j) (List.get_mem _ _))
  apply hn
  have hp := row_endpoint_mem g (g.weighted_edges.get j) (List.get_mem _ _)
  apply (representativeIso i).map_inj hp.1 hp.2 hm

theorem representative_valid (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (vg : GraphAcceptance.Valid g) :
    GraphAcceptance.Valid (representative i) :=
  FreshEquivariantGenerators.valid_transport (representativeIso i) vg (representative_canonical i vg.2.2.1)

/-- Full String equivalence, including an earned action on fresh names. -/
def nameEquiv (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) : String ≃ String :=
  FreshEquivariantGenerators.globalExtension (representativeIso i)

theorem nameEquiv_apply (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (x : String) (hx : x ∈ support g) :
    nameEquiv i x = i.map x := FreshEquivariantGenerators.globalExtension_apply (representativeIso i) x hx

theorem nameEquiv_fresh (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (z : String)
    (hz : FreshEquivariantGenerators.freshB g z = true) : FreshEquivariantGenerators.freshB (representative i) (nameEquiv i z) = true :=
  FreshEquivariantGenerators.fresh_extension (representativeIso i) z hz

/-- Actual target-free-node ORDER is used, rather than an arbitrary mapped M list. -/
def targetInterior (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (M : List String) : List String :=
  FreshEquivariantGenerators.imageModule (representativeIso i) M

theorem targetInterior_sublist (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (M : List String) :
    targetInterior i M <+ GraphAcceptance.freeNodes (representative i) := List.filter_sublist

theorem targetInterior_perm (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (M : List String)
    (hM : M <+ GraphAcceptance.freeNodes g) : (targetInterior i M).Perm (M.map i.map) :=
  FreshEquivariantGenerators.imageModule_perm (representativeIso i) M hM

theorem module_selector_interior_return (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (M : List String) (u v : String) (j : Fin (moduleAssignments M).length)
    (hs : (Schema.module (g := g) M u v j).Selectors) :
    targetInterior i M <+ GraphAcceptance.freeNodes (representative i) ∧
      (targetInterior i M).Perm (M.map i.map) := by
  exact ⟨targetInterior_sublist i M, targetInterior_perm i M
    ((GraphAcceptance.subsets_mem (GraphAcceptance.freeNodes g) M).mp hs.1)⟩

/-- Gateway reversal requires complementation of the FULL interior assignment.
This data construction handles either port orientation in the actual target order. -/
def targetAssignment (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (M U : List String)
    (swapGateways : Bool) : List String :=
  (targetInterior i M).filter (fun x =>
    if swapGateways then !((U.map i.map).contains x) else (U.map i.map).contains x)

theorem targetAssignment_index (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (M U : List String)
    (swapGateways : Bool) : ∃ j : Fin (moduleAssignments (targetInterior i M)).length,
      (moduleAssignments (targetInterior i M)).get j = targetAssignment i M U swapGateways := by
  have hm : targetAssignment i M U swapGateways ∈ moduleAssignments (targetInterior i M) :=
    List.mem_sublists.mpr List.filter_sublist
  exact List.mem_iff_get.mp hm

/-- Actual ALL-SIX-family intrinsic frame return, with family equality, ordinary
source hypotheses and fresh names earned on the constructed representative.
This is the accepted rational-source dictionary, not an arbitrary-real claim. -/
theorem frame_source_return (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (vg : GraphAcceptance.Valid g) (ug : GraphAcceptance.uniqueB (GraphAcceptance.analyze g) = true)
    (rs : List Row) (mp : List (String × String)) (hr : rs.Perm g.weighted_edges) (f : FreshEquivariantGenerators.Frame g rs mp) :
    ∃ f' : FreshEquivariantGenerators.Frame (representative i) (rs.map (mapRow (nameEquiv i)))
        (mp.map (fun p => (p.1, nameEquiv i p.2))),
      f'.family = f.family ∧ f'.outputRows = f.outputRows.map (mapRow (nameEquiv i)) ∧
      f'.outputMapping = f.outputMapping.map (fun p => (p.1, nameEquiv i p.2)) :=
  f.transport (representativeIso i) vg (representative_valid i vg) ug rs mp hr

/-- Every ACTUAL original primitive gets an actual canonical representative
primitive/schema and output isomorphism. No arbitrary-real raw-map identity is
inferred from this source-point/execution return. -/
theorem primitive_source_return {out : Data} (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (p : FreshEquivariantGenerators.Primitive g out) :
    ∃ k, ∃ p' : FreshEquivariantGenerators.Primitive (representative i) k, Nonempty (WeightedIso out k) ∧
      ∃ s : Schema (representative i), s.move = p'.move ∧ s.Selectors ∧
        Motzkin.RealSolution s.branch (actualRealPoint (representative i)) ∧ k = s.normalizedData := by
  obtain ⟨k, ⟨p'⟩, hj⟩ := FreshEquivariantGenerators.primitive_at_every_representative p (representativeIso i)
    (representative_valid i p.structural.1)
  obtain ⟨s, hm, hs, hb, hpost, hraw, hex, hcell, hk, hrows⟩ := primitive_affine_extraction p'
  exact ⟨k, p', hj, s, hm, hs, hb, hk⟩

/-! Exact nominal-selector obstruction, with canonical positive source/target rows. -/
namespace ModuleCounterexample
def source : Data :=
  ⟨"source", "control", ["left", "right"], [("left", "a"), ("right", "d")],
    [⟨"a", "b", 1⟩, ⟨"b", "c", 3⟩, ⟨"c", "d", 2⟩]⟩
def tied : Data :=
  ⟨"tied", "control", ["left", "right"], [("left", "a"), ("right", "d")],
    [⟨"a", "b", 1⟩, ⟨"b", "c", 1⟩, ⟨"c", "d", 1⟩]⟩

theorem source_valid : GraphAcceptance.Valid source := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply (terminal_valid_iff _).mpr
    change (["left", "right"] : List String).Nodup ∧ ["left", "right"].Nodup ∧
      (["left", "right"] : List String).toFinset = ["left", "right"].toFinset ∧ ["a", "d"].Nodup
    exact ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩
  · intro row hr
    change row ∈ source.weighted_edges at hr
    simp only [source, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num
  · intro row hr
    change row ∈ source.weighted_edges at hr
    simp only [source, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals apply String.lt_iff_toList_lt.mpr; decide +kernel
  · decide +kernel
  · exact List.cons_ne_nil _ _
theorem tied_valid : GraphAcceptance.Valid tied := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply (terminal_valid_iff _).mpr
    change (["left", "right"] : List String).Nodup ∧ ["left", "right"].Nodup ∧
      (["left", "right"] : List String).toFinset = ["left", "right"].toFinset ∧ ["a", "d"].Nodup
    exact ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩
  · intro row hr
    change row ∈ tied.weighted_edges at hr
    simp only [tied, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num
  · intro row hr
    change row ∈ tied.weighted_edges at hr
    simp only [tied, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals apply String.lt_iff_toList_lt.mpr; decide +kernel
  · decide +kernel
  · exact List.cons_ne_nil _ _

def zeroIso : WeightedIso (zeroSnapshot source) (zeroSnapshot tied) :=
  permutationIso _ _ rfl (List.Perm.refl _) (by decide +kernel)

theorem source_unique_module : GraphAcceptance.moduleUniqueB source ["b", "c"] "a" "d" = true := by
  have hc : GraphAcceptance.moduleCosts source ["b", "c"] "a" "d" = [2, 6, 3, 1] := by
    delta GraphAcceptance.moduleCosts GraphAcceptance.moduleCost GraphAcceptance.moduleRows
      GraphAcceptance.qrowCost GraphAcceptance.subsets
    have hsub : (["b", "c"] : List String).sublists = [[], ["b"], ["c"], ["b", "c"]] := rfl
    rw [hsub]
    norm_num [source] <;> decide +kernel
  have hp : ([2, 6, 3, 1] : List ℚ).Perm [1, 2, 3, 6] := by decide +kernel
  have hsort : ([2, 6, 3, 1] : List ℚ).mergeSort (fun a b => decide (a ≤ b)) = [1, 2, 3, 6] :=
    ((List.mergeSort_perm _ _).trans hp).eq_of_pairwise'
      (List.pairwise_mergeSort' (· ≤ ·) _) (by norm_num)
  dsimp only [GraphAcceptance.moduleUniqueB]
  rw [hc, hsort]
  norm_num
theorem tied_nonunique_module : GraphAcceptance.moduleUniqueB tied ["b", "c"] "a" "d" = false := by
  have hc : GraphAcceptance.moduleCosts tied ["b", "c"] "a" "d" = [1, 3, 1, 1] := by
    delta GraphAcceptance.moduleCosts GraphAcceptance.moduleCost GraphAcceptance.moduleRows
      GraphAcceptance.qrowCost GraphAcceptance.subsets
    have hsub : (["b", "c"] : List String).sublists = [[], ["b"], ["c"], ["b", "c"]] := rfl
    rw [hsub]
    norm_num [tied] <;> decide +kernel
  have hp : ([1, 3, 1, 1] : List ℚ).Perm [1, 1, 1, 3] := by decide +kernel
  have hsort : ([1, 3, 1, 1] : List ℚ).mergeSort (fun a b => decide (a ≤ b)) = [1, 1, 1, 3] :=
    ((List.mergeSort_perm _ _).trans hp).eq_of_pairwise'
      (List.pairwise_mergeSort' (· ≤ ·) _) (by norm_num)
  dsimp only [GraphAcceptance.moduleUniqueB]
  rw [hc, hsort]
  norm_num

theorem source_selectors (j : Fin (moduleAssignments ["b", "c"]).length) :
    (Schema.module (g := source) ["b", "c"] "a" "d" j).Selectors := by
  dsimp only [Schema.Selectors]
  refine ⟨?_, by decide +kernel, ?_, ?_, source_unique_module⟩
  · have hn : GraphAcceptance.nodes source = ["a", "b", "c", "d"] := by
      change (["a", "d"] ++ ["a", "b", "b", "c", "c", "d"]).dedup.mergeSort (· ≤ ·) = _
      have hd : (["a", "d"] ++ ["a", "b", "b", "c", "c", "d"]).dedup =
          (["a", "b", "c", "d"] : List String) := by decide +kernel
      rw [hd]
      apply List.mergeSort_eq_self
      simp [String.le_iff_toList_le] <;> decide +kernel
    have hf : GraphAcceptance.freeNodes source = ["b", "c"] := by
      change (GraphAcceptance.nodes source).filter
        (fun x => !(["a", "d"] : List String).contains x) = _
      rw [hn]
      decide +kernel
    rw [hf]
    decide +kernel
  · decide +kernel
  · change (["a", "d"] : List String).mergeSort (· ≤ ·) = _
    apply List.mergeSort_eq_self
    simp [String.le_iff_toList_le] <;> decide +kernel

theorem tied_no_selectors (j : Fin (moduleAssignments ["b", "c"]).length) :
    ¬ (Schema.module (g := tied) ["b", "c"] "a" "d" j).Selectors := by
  intro hs
  have ht := hs.2.2.2.2
  rw [tied_nonunique_module] at ht
  cases ht

/-- An actual selected minimum branch exists at the ORIGINAL source point;
this is not a fabricated schema with a contradictory selected branch. -/
theorem source_schema_branch : ∃ s : Schema source, s.Selectors ∧
    Motzkin.RealSolution s.branch (actualRealPoint source) := by
  obtain ⟨j, hj, hmin, hcapacity⟩ := actual_moduleUniqueB_coverage_return source ["b", "c"] "a" "d"
    source_unique_module
  exact ⟨.module ["b", "c"] "a" "d" j, source_selectors j, hj⟩
end ModuleCounterexample

end SixBirdsQGGR.Moves.RawCanonicalTransport
