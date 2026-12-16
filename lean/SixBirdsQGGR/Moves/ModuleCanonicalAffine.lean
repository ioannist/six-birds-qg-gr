import SixBirdsQGGR.Moves.RawCanonicalTransport
import SixBirdsQGGR.Moves.RawCanonicalIndexGeometry
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.NodupEquivFin

/-!
P4392 SOURCE ONLY. Original T7.COVERAGE, MODULE assignment/new-scalar and
strict-branch return on the actual repaired representative.
Every affine identity quantifies an independent arbitrary REAL capacity vector.
Full assignments, ties and unequal assignments are never quotiented.
Ambient/moduleOutside geometry is owned by P4393 and is not reimplemented.
No Lean/lake/object/audit/review/agents/canonical/sibling/frozen edit occurred.
-/
noncomputable section
open scoped BigOperators Classical List
namespace SixBirdsQGGR.Moves.ModuleCanonicalAffine
open SixBirdsQGGR SourceGraphDecoding TerminalFixedWeightedKey FixedInverseTemplates
open FiniteTopologyKey RawCanonicalTransport RawCanonicalIndexGeometry
open AffineWordCells ConcreteAffineMoves ModuleUniqueBranches FreshAffineSchema
variable {g h : Data}

def sourceDomain (M : List String) (u v : String) (j : Fin (moduleAssignments M).length)
    (hs : (Schema.module (g := g) M u v j).Selectors) :
    FreshEquivariantGenerators.ModuleDomain g M u v :=
  ⟨(GraphAcceptance.subsets_mem _ _).mp hs.1, hs.2.1, hs.2.2.1, List.Perm.of_eq hs.2.2.2.1⟩

theorem sublist_ext {M U V : List String} (hM : M.Pairwise (· ≤ ·)) (hn : M.Nodup)
    (hU : U <+ M) (hV : V <+ M) (hm : ∀ x, x ∈ U ↔ x ∈ V) : U = V :=
  ((List.perm_ext_iff_of_nodup (hU.nodup hn) (hV.nodup hn)).mpr hm).eq_of_pairwise'
    (hM.sublist hU) (hM.sublist hV)

theorem interior_mem (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (M : List String)
    (hM : M <+ GraphAcceptance.freeNodes g) (x : String) :
    nameEquiv i x ∈ targetInterior i M ↔ x ∈ M := by
  change FreshEquivariantGenerators.globalExtension (representativeIso i) x ∈
    FreshEquivariantGenerators.imageModule (representativeIso i) M ↔ _
  rw [FreshEquivariantGenerators.imageModule_mem_global (representativeIso i) M hM]
  constructor
  · rintro ⟨y, hy, he⟩
    exact (nameEquiv i).injective he ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem interior_contains (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (M : List String)
    (hM : M <+ GraphAcceptance.freeNodes g) (x : String) :
    (targetInterior i M).contains (nameEquiv i x) = M.contains x := by
  apply Bool.eq_iff_iff.mpr
  simpa only [List.contains_iff_mem] using interior_mem i M hM x

theorem mapped_assignment_mem (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (M U : List String) (hM : M <+ GraphAcceptance.freeNodes g) (hU : U <+ M) (x : String) :
    nameEquiv i x ∈ U.map i.map ↔ x ∈ U := by
  have he : U.map i.map = U.map (nameEquiv i) := by
    apply List.map_congr_left
    intro y hy
    exact (nameEquiv_apply i y ((GraphAcceptance.free_mem g y).mp (hM.subset (hU.subset hy))).1).symm
  rw [he, List.mem_map]
  constructor
  · rintro ⟨y, hy, he⟩
    exact (nameEquiv i).injective he ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem targetAssignment_mem (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (M U : List String) (hM : M <+ GraphAcceptance.freeNodes g) (hU : U <+ M)
    (swap : Bool) (x : String) :
    nameEquiv i x ∈ targetAssignment i M U swap ↔
      x ∈ M ∧ (if swap then x ∉ U else x ∈ U) := by
  cases swap
  · change nameEquiv i x ∈ (targetInterior i M).filter (fun y => (U.map i.map).contains y) ↔
      x ∈ M ∧ x ∈ U
    simp only [List.mem_filter, List.contains_iff_mem, interior_mem i M hM x,
      mapped_assignment_mem i M U hM hU x]
  · change nameEquiv i x ∈ (targetInterior i M).filter (fun y => !((U.map i.map).contains y)) ↔
      x ∈ M ∧ x ∉ U
    simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
      interior_mem i M hM x, mapped_assignment_mem i M U hM hU x]

def inverseAssignment (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (M V : List String)
    (swap : Bool) : List String :=
  M.filter (fun x => if swap then !(V.contains (nameEquiv i x)) else V.contains (nameEquiv i x))

theorem inverseAssignment_mem (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (M V : List String) (swap : Bool) (x : String) :
    x ∈ inverseAssignment i M V swap ↔
      x ∈ M ∧ (if swap then nameEquiv i x ∉ V else nameEquiv i x ∈ V) := by
  cases swap <;> simp [inverseAssignment]

theorem inverse_targetAssignment (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (M U : List String) (hM : M <+ GraphAcceptance.freeNodes g) (hU : U <+ M) (swap : Bool) :
    inverseAssignment i M (targetAssignment i M U swap) swap = U := by
  apply sublist_ext ((FreshEquivariantGenerators.freeNodes_sorted g).sublist hM)
    (hM.nodup (GraphAcceptance.free_nodup g)) List.filter_sublist hU
  intro x
  change x ∈ inverseAssignment i M (targetAssignment i M U swap) swap ↔ x ∈ U
  have hu : x ∈ U → x ∈ M := fun hx => hU.subset hx
  cases swap <;>
    simp only [inverseAssignment_mem, targetAssignment_mem i M U hM hU,
      Bool.false_eq_true, if_false, if_true] <;> tauto

theorem target_inverseAssignment (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (M V : List String) (hM : M <+ GraphAcceptance.freeNodes g)
    (hV : V <+ targetInterior i M) (swap : Bool) :
    targetAssignment i M (inverseAssignment i M V swap) swap = V := by
  apply sublist_ext
    ((FreshEquivariantGenerators.freeNodes_sorted (representative i)).sublist (targetInterior_sublist i M))
    ((targetInterior_sublist i M).nodup (GraphAcceptance.free_nodup (representative i))) List.filter_sublist hV
  intro y
  obtain ⟨x, rfl⟩ := (nameEquiv i).surjective y
  change nameEquiv i x ∈ targetAssignment i M (inverseAssignment i M V swap) swap ↔ nameEquiv i x ∈ V
  have hv : nameEquiv i x ∈ V → x ∈ M := fun hx => (interior_mem i M hM x).mp (hV.subset hx)
  have hsub : inverseAssignment i M V swap <+ M := List.filter_sublist
  rw [targetAssignment_mem i M (inverseAssignment i M V swap) hM hsub swap x]
  simp only [inverseAssignment_mem]
  cases swap <;> simp only [Bool.false_eq_true,if_false,if_true] <;> tauto

abbrev Assignment (M : List String) := {U : List String // U <+ M}

def assignmentEquiv (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (M : List String)
    (hM : M <+ GraphAcceptance.freeNodes g) (swap : Bool) : Assignment M ≃ Assignment (targetInterior i M) where
  toFun U := ⟨targetAssignment i M U.val swap, List.filter_sublist⟩
  invFun V := ⟨inverseAssignment i M V.val swap, List.filter_sublist⟩
  left_inv U := Subtype.ext (inverse_targetAssignment i M U.val hM U.property swap)
  right_inv V := Subtype.ext (target_inverseAssignment i M V.val hM V.property swap)

def membershipEquiv (M : List String) : {U : List String // U ∈ moduleAssignments M} ≃ Assignment M where
  toFun U := ⟨U.val, List.mem_sublists.mp U.property⟩
  invFun U := ⟨U.val, List.mem_sublists.mpr U.property⟩
  left_inv U := Subtype.ext rfl
  right_inv U := Subtype.ext rfl

def indexListEquiv (M : List String) (hn : M.Nodup) : Fin (moduleAssignments M).length ≃ Assignment M :=
  (List.Nodup.getEquiv (moduleAssignments M)
    (by
      dsimp only [moduleAssignments,GraphAcceptance.subsets]
      exact hn.sublists)).trans (membershipEquiv M)

def assignmentIndexEquiv (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (M : List String)
    (hM : M <+ GraphAcceptance.freeNodes g) (swap : Bool) :
    Fin (moduleAssignments M).length ≃ Fin (moduleAssignments (targetInterior i M)).length :=
  (indexListEquiv M (hM.nodup (GraphAcceptance.free_nodup g))).trans
    ((assignmentEquiv i M hM swap).trans
      (indexListEquiv (targetInterior i M)
        ((targetInterior_sublist i M).nodup (GraphAcceptance.free_nodup (representative i)))).symm)

theorem assignmentIndex_get (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (M : List String)
    (hM : M <+ GraphAcceptance.freeNodes g) (swap : Bool) (j : Fin (moduleAssignments M).length) :
    (moduleAssignments (targetInterior i M)).get (assignmentIndexEquiv i M hM swap j) =
      targetAssignment i M ((moduleAssignments M).get j) swap := by
  have he := (indexListEquiv (targetInterior i M)
    ((targetInterior_sublist i M).nodup (GraphAcceptance.free_nodup (representative i)))).apply_symm_apply
      (assignmentEquiv i M hM swap (indexListEquiv M (hM.nodup (GraphAcceptance.free_nodup g)) j))
  exact congrArg Subtype.val he

def rightPort (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (u v : String) (swap : Bool) : String :=
  if swap then nameEquiv i u else nameEquiv i v
def leftPort (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (u v : String) (swap : Bool) : String :=
  if swap then nameEquiv i v else nameEquiv i u
def swapGateways (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (u v : String) : Bool :=
  decide (nameEquiv i v < nameEquiv i u)

theorem module_endpoint_local (M : List String) (u v : String)
    (d : FreshEquivariantGenerators.ModuleDomain g M u v) (r : Row) (hr : r ∈ g.weighted_edges)
    (ht : r.left ∈ M ∨ r.right ∈ M) (x : String) (hx : r.left = x ∨ r.right = x) :
    x ∈ M ∨ x = u ∨ x = v := by
  by_cases hm : x ∈ M
  · exact Or.inl hm
  · right
    have hg := (FreshEquivariantGenerators.moduleGateways_mem g M x).mpr ⟨hm, r, hr, ht, hx⟩
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using d.gateways.subset hg

theorem moduleBits_local (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (M U : List String) (u v : String) (d : FreshEquivariantGenerators.ModuleDomain g M u v)
    (hU : U <+ M) (swap : Bool) (x : String) (hx : x ∈ M ∨ x = u ∨ x = v) :
    moduleBits (rightPort i u v swap) (targetAssignment i M U swap) (nameEquiv i x) =
      if swap then !(moduleBits v U x) else moduleBits v U x := by
  obtain ⟨hu, hv, huv⟩ := FreshEquivariantGenerators.module_ports g M u v d
  have huU : u ∉ U := fun hm => hu (hU.subset hm)
  have hvU : v ∉ U := fun hm => hv (hU.subset hm)
  dsimp only [moduleBits]
  apply Bool.eq_iff_iff.mpr
  rcases hx with hx | rfl | rfl
  · have hxu : x ≠ u := fun he => hu (he ▸ hx)
    have hxv : x ≠ v := fun he => hv (he ▸ hx)
    cases swap <;> simp [rightPort, beq_iff_eq, List.contains_iff_mem,
      targetAssignment_mem i M U d.sublist hU, (nameEquiv i).injective.eq_iff, hx, hxu, hxv]
  · cases swap <;> simp [rightPort, beq_iff_eq, List.contains_iff_mem,
      targetAssignment_mem i M U d.sublist hU, (nameEquiv i).injective.eq_iff, hu, huU, huv]
  · cases swap <;> simp [rightPort, beq_iff_eq, List.contains_iff_mem,
      targetAssignment_mem i M U d.sublist hU, (nameEquiv i).injective.eq_iff, hv, hvU, huv, Ne.symm huv]

/-- Actual rational module row coefficients. A common complement changes no
crossing, and source module applicability accounts for EVERY touching endpoint. -/
theorem moduleRow_coeff (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (M U : List String) (u v : String) (d : FreshEquivariantGenerators.ModuleDomain g M u v)
    (hU : U <+ M) (swap : Bool) (k : Occurrence g) :
    moduleRow (actualFrame (representative i)) (targetInterior i M) (rightPort i u v swap)
      (targetAssignment i M U swap) (sourceOccurrences i k) = moduleRow (actualFrame g) M v U k := by
  let H := representative_geometry i
  have hg : ((targetInterior i M).contains ((actualFrame (representative i)).left (sourceOccurrences i k)) ||
      (targetInterior i M).contains ((actualFrame (representative i)).right (sourceOccurrences i k))) =
      (M.contains ((actualFrame g).left k) || M.contains ((actualFrame g).right k)) := by
    rcases H k with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> simp only [hl, hr, interior_contains i M d.sublist, Bool.or_comm]
  dsimp only [moduleRow]
  rw [hg]
  by_cases ht : (M.contains ((actualFrame g).left k) || M.contains ((actualFrame g).right k)) = true
  · have hmem : (g.weighted_edges.get k).left ∈ M ∨ (g.weighted_edges.get k).right ∈ M := by
      have hh := ht
      dsimp only [actualFrame] at hh
      simpa only [Bool.or_eq_true,List.contains_iff_mem] using hh
    have hL := moduleBits_local i M U u v d hU swap (g.weighted_edges.get k).left
      (module_endpoint_local M u v d _ (List.get_mem _ _) hmem _ (Or.inl rfl))
    have hR := moduleBits_local i M U u v d hU swap (g.weighted_edges.get k).right
      (module_endpoint_local M u v d _ (List.get_mem _ _) hmem _ (Or.inr rfl))
    have hc : (moduleBits (rightPort i u v swap) (targetAssignment i M U swap)
        ((actualFrame (representative i)).left (sourceOccurrences i k)) ≠
      moduleBits (rightPort i u v swap) (targetAssignment i M U swap)
        ((actualFrame (representative i)).right (sourceOccurrences i k))) ↔
      moduleBits v U ((actualFrame g).left k) ≠ moduleBits v U ((actualFrame g).right k) := by
      rcases H k with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · rw [hl, hr]
        dsimp only [actualFrame]
        rw [hL, hR]
        cases swap <;> simp
      · rw [hl, hr]
        dsimp only [actualFrame]
        rw [hR, hL]
        cases swap <;> simp [ne_comm]
    simp only [hc]
  · have hf : (M.contains ((actualFrame g).left k) || M.contains ((actualFrame g).right k)) = false :=
      Bool.eq_false_iff.mpr ht
    simp only [hf, Bool.false_and, Bool.false_eq_true, if_false]

theorem moduleRows_coeff (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (M : List String)
    (u v : String) (d : FreshEquivariantGenerators.ModuleDomain g M u v) (swap : Bool)
    (j : Fin (moduleAssignments M).length) (k : Occurrence g) :
    moduleRows (actualFrame (representative i)) (targetInterior i M) (rightPort i u v swap)
      (assignmentIndexEquiv i M d.sublist swap j) (sourceOccurrences i k) =
    moduleRows (actualFrame g) M v j k := by
  dsimp only [moduleRows]
  rw [assignmentIndex_get]
  exact moduleRow_coeff i M _ u v d (List.mem_sublists.mp (List.get_mem _ _)) swap k

/-- EVERY independent REAL input, with no inference from the replayed rational
source point. This also preserves every equality/tie between distinct rows. -/
theorem moduleRows_value (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (M : List String)
    (u v : String) (d : FreshEquivariantGenerators.ModuleDomain g M u v) (swap : Bool)
    (j : Fin (moduleAssignments M).length) (x : Occurrence g → ℝ) :
    Motzkin.rowValue (moduleRows (actualFrame (representative i)) (targetInterior i M) (rightPort i u v swap)
      (assignmentIndexEquiv i M d.sublist swap j)) (vector (sourceOccurrences i) x) =
    Motzkin.rowValue (moduleRows (actualFrame g) M v j) x := by
  dsimp only [Motzkin.rowValue]
  rw [← (sourceOccurrences i).sum_comp (fun k =>
    (moduleRows (actualFrame (representative i)) (targetInterior i M) (rightPort i u v swap)
      (assignmentIndexEquiv i M d.sublist swap j) k : ℝ) * vector (sourceOccurrences i) x k)]
  apply Finset.sum_congr rfl
  intro k _
  rw [moduleRows_coeff i M u v d swap j k, vector_at]

theorem moduleBranch_transport (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (M : List String)
    (u v : String) (d : FreshEquivariantGenerators.ModuleDomain g M u v) (swap : Bool)
    (chosen : Fin (moduleAssignments M).length) (x : Occurrence g → ℝ) :
    Motzkin.RealSolution (moduleBranch (actualFrame (representative i)) (targetInterior i M) (rightPort i u v swap)
      (assignmentIndexEquiv i M d.sublist swap chosen)) (vector (sourceOccurrences i) x) ↔
    Motzkin.RealSolution (moduleBranch (actualFrame g) M v chosen) x := by
  dsimp only [moduleBranch]
  rw [strictMinBranch_iff, strictMinBranch_iff]
  constructor
  · intro ht j hj
    have hn : assignmentIndexEquiv i M d.sublist swap j ≠ assignmentIndexEquiv i M d.sublist swap chosen :=
      fun he => hj ((assignmentIndexEquiv i M d.sublist swap).injective he)
    simpa only [moduleRows_value i M u v d swap] using ht (assignmentIndexEquiv i M d.sublist swap j) hn
  · intro hs j hj
    obtain ⟨k, rfl⟩ := (assignmentIndexEquiv i M d.sublist swap).surjective j
    have hn : k ≠ chosen := fun he => hj (congrArg (assignmentIndexEquiv i M d.sublist swap) he)
    simpa only [moduleRows_value i M u v d swap] using hs k hn

/-- The newly constructed scalar in the ACTUAL moduleMap. Its retained ambient
block is deliberately left to the separate moduleOutside geometry helper. -/
theorem moduleMap_new_coeff_transport (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (M : List String)
    (u v : String) (d : FreshEquivariantGenerators.ModuleDomain g M u v) (swap : Bool)
    (chosen : Fin (moduleAssignments M).length) (k : Occurrence g) :
    (moduleMap (actualFrame (representative i)) (targetInterior i M) (rightPort i u v swap)
      (assignmentIndexEquiv i M d.sublist swap chosen)).coeff (finSumFinEquiv (Sum.inr 0)) (sourceOccurrences i k) =
    (moduleMap (actualFrame g) M v chosen).coeff (finSumFinEquiv (Sum.inr 0)) k := by
  dsimp only [moduleMap,replaceMap,linear]
  simpa only [Equiv.symm_apply_apply,Sum.elim_inr] using moduleRows_coeff i M u v d swap chosen k

theorem moduleMap_new_transport (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (M : List String)
    (u v : String) (d : FreshEquivariantGenerators.ModuleDomain g M u v) (swap : Bool)
    (chosen : Fin (moduleAssignments M).length) (x : Occurrence g → ℝ) :
    (moduleMap (actualFrame (representative i)) (targetInterior i M) (rightPort i u v swap)
      (assignmentIndexEquiv i M d.sublist swap chosen)).evalReal (vector (sourceOccurrences i) x)
        (finSumFinEquiv (Sum.inr 0)) =
    (moduleMap (actualFrame g) M v chosen).evalReal x (finSumFinEquiv (Sum.inr 0)) := by
  dsimp only [moduleMap]
  simp only [replaceMap_new]
  exact moduleRows_value i M u v d swap chosen x

def targetDomain (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (vg : GraphAcceptance.Valid g)
    (M : List String) (u v : String) (d : FreshEquivariantGenerators.ModuleDomain g M u v) :
    FreshEquivariantGenerators.ModuleDomain (representative i) (targetInterior i M)
      (nameEquiv i u) (nameEquiv i v) := by
  have hp := FreshEquivariantGenerators.module_ports_support g M u v d
  have hd := FreshEquivariantGenerators.imageModule_domain (representativeIso i) vg (representative_valid i vg) M u v d
  dsimp only [targetInterior]
  simpa only [nameEquiv_apply i u hp.1,nameEquiv_apply i v hp.2] using hd

theorem sorted_ports (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (u v : String) (hne : u ≠ v) :
    leftPort i u v (swapGateways i u v) < rightPort i u v (swapGateways i u v) := by
  have he : nameEquiv i u ≠ nameEquiv i v := fun hh => hne ((nameEquiv i).injective hh)
  rcases lt_or_gt_of_ne he with huv | hvu
  · simpa only [swapGateways, decide_eq_false (not_lt_of_ge huv.le), leftPort, rightPort,
      Bool.false_eq_true, if_false] using huv
  · simpa only [swapGateways, decide_eq_true hvu, leftPort, rightPort, if_true] using hvu

/-- Earn the exact sorted target gateway LIST from source module applicability. -/
theorem target_gateways (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (vg : GraphAcceptance.Valid g)
    (M : List String) (u v : String) (d : FreshEquivariantGenerators.ModuleDomain g M u v) :
    GraphAcceptance.moduleGateways (representative i) (targetInterior i M) =
      [leftPort i u v (swapGateways i u v), rightPort i u v (swapGateways i u v)] := by
  have hd := targetDomain i vg M u v d
  have hp : [nameEquiv i u, nameEquiv i v].Perm
      [leftPort i u v (swapGateways i u v), rightPort i u v (swapGateways i u v)] := by
    cases hb : swapGateways i u v
    · simpa only [leftPort, rightPort, hb, Bool.false_eq_true, if_false] using
        (List.Perm.refl [nameEquiv i u, nameEquiv i v])
    · simpa only [leftPort, rightPort, hb, if_true] using
        (List.Perm.swap (nameEquiv i v) (nameEquiv i u) [])
  have hs : (GraphAcceptance.moduleGateways (representative i) (targetInterior i M)).Pairwise (· ≤ ·) := by
    dsimp only [GraphAcceptance.moduleGateways]
    exact List.pairwise_mergeSort' (· ≤ ·) _
  have ht : [leftPort i u v (swapGateways i u v), rightPort i u v (swapGateways i u v)].Pairwise (· ≤ ·) := by
    exact List.pairwise_pair.mpr (sorted_ports i u v (FreshEquivariantGenerators.module_ports g M u v d).2.2).le
  exact (hd.gateways.trans hp).eq_of_pairwise' hs ht

def targetSchema (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (M : List String) (u v : String)
    (hM : M <+ GraphAcceptance.freeNodes g) (swap : Bool) (chosen : Fin (moduleAssignments M).length) :
    Schema (representative i) :=
  .module (targetInterior i M) (leftPort i u v swap) (rightPort i u v swap)
    (assignmentIndexEquiv i M hM swap chosen)

theorem targetSchema_selectors (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (vg : GraphAcceptance.Valid g) (M : List String) (u v : String) (chosen : Fin (moduleAssignments M).length)
    (hs : (Schema.module (g := g) M u v chosen).Selectors) :
    (targetSchema i M u v (sourceDomain M u v chosen hs).sublist (swapGateways i u v) chosen).Selectors := by
  let d := sourceDomain M u v chosen hs
  have hd := targetDomain i vg M u v d
  have hp := FreshEquivariantGenerators.module_ports_support g M u v d
  have hu0 := (FreshEquivariantGenerators.module_guard_transport (representativeIso i) vg
    (representative_valid i vg) M u v d).2.mp hs.2.2.2.2
  have hu : GraphAcceptance.moduleUniqueB (representative i) (targetInterior i M)
      (nameEquiv i u) (nameEquiv i v) = true := by
    dsimp only [targetInterior]
    simpa only [nameEquiv_apply i u hp.1,nameEquiv_apply i v hp.2] using hu0
  refine ⟨(GraphAcceptance.subsets_mem _ _).mpr hd.sublist, hd.nonempty, hd.internal,
    target_gateways i vg M u v d, ?_⟩
  cases hb : swapGateways i u v
  · simpa only [leftPort, rightPort, hb, Bool.false_eq_true, if_false] using hu
  · have hut := (FreshEquivariantGenerators.module_ports_swap (representative i) (targetInterior i M)
      (nameEquiv i u) (nameEquiv i v) hd).2.mp hu
    simpa only [leftPort, rightPort, hb, if_true] using hut

theorem branchMeaning_transport (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (M : List String) (u v : String) (d : FreshEquivariantGenerators.ModuleDomain g M u v)
    (swap : Bool) (chosen : Fin (moduleAssignments M).length) (x : Occurrence g → ℝ) :
    (targetSchema i M u v d.sublist swap chosen).branchMeaning (vector (sourceOccurrences i) x) ↔
      (Schema.module (g := g) M u v chosen).branchMeaning x := by
  exact ((Schema.branch_iff (targetSchema i M u v d.sublist swap chosen) _).symm.trans
    (moduleBranch_transport i M u v d swap chosen x)).trans
    (Schema.branch_iff (Schema.module (g := g) M u v chosen) x)

/-- ACTUAL source/canonical return: one fixed target schema, correct actual
gateway/sublist/index selectors, and uniform independent-real branch/new-scalar
identities. The target choice never depends on x or its minimizing assignment. -/
theorem actual_module_uniform_return (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (vg : GraphAcceptance.Valid g) (M : List String) (u v : String) (chosen : Fin (moduleAssignments M).length)
    (hs : (Schema.module (g := g) M u v chosen).Selectors) :
    let d := sourceDomain M u v chosen hs
    let swap := swapGateways i u v
    let t := targetSchema i M u v d.sublist swap chosen
    t.Selectors ∧
      (∀ x : Occurrence g → ℝ, t.branchMeaning (vector (sourceOccurrences i) x) ↔
        (Schema.module (g := g) M u v chosen).branchMeaning x) ∧
      ∀ x : Occurrence g → ℝ,
        t.rawMap.evalReal (vector (sourceOccurrences i) x) (finSumFinEquiv (Sum.inr 0)) =
          (Schema.module (g := g) M u v chosen).rawMap.evalReal x (finSumFinEquiv (Sum.inr 0)) := by
  dsimp only
  exact ⟨targetSchema_selectors i vg M u v chosen hs,
    branchMeaning_transport i M u v (sourceDomain M u v chosen hs) (swapGateways i u v) chosen,
    moduleMap_new_transport i M u v (sourceDomain M u v chosen hs) (swapGateways i u v) chosen⟩

end SixBirdsQGGR.Moves.ModuleCanonicalAffine
