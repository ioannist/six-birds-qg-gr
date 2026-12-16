import SixBirdsQGGR.Moves.BoundedInverseTemplateBank
import SixBirdsQGGR.Moves.FreshPrimitiveAffineExtraction

/-!
P4331 SOURCE ONLY. Original milestone T7.COVERAGE, size-bound-to-bank component.
For the actual source schema and its earned selectors, the complete erased
footprint support has cardinality <= GraphAcceptance.nodes.length + 4.

The proof derives the module interior inclusion from the source subsets/freeNodes
selector. The remaining support consists of source endpoints and <=4 explicit
names. Terminal colors never enter Patch.support. No local support-size law,
capacity/sign/native law, legality law or completeness law is assumed.

No Lean/lake, object build, axiom audit, review or delegation was performed for
this packet. Full bounded path/cell/sign enumeration and canonicalization are
separate from this source-only construction.
-/
noncomputable section
open scoped Classical
namespace SixBirdsQGGR.Moves.InverseFootprintSizeBounds
open SourceGraphDecoding FixedInverseTemplates FreshAffineSchema

theorem mem_endpoints_iff (x : String) (rs : List Pair) :
    x ∈ endpoints rs ↔ ∃ a ∈ rs, x = a.1 ∨ x = a.2 := by
  dsimp only [endpoints]
  simp only [List.mem_toFinset, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false]

theorem endpoints_subset_iff (rs : List Pair) (A : Finset String) :
    endpoints rs ⊆ A ↔ ∀ a ∈ rs, a.1 ∈ A ∧ a.2 ∈ A := by
  constructor
  · intro h a ha
    exact ⟨h ((mem_endpoints_iff a.1 rs).mpr ⟨a, ha, Or.inl rfl⟩),
      h ((mem_endpoints_iff a.2 rs).mpr ⟨a, ha, Or.inr rfl⟩)⟩
  · intro h x hx
    obtain ⟨a, ha, hx⟩ := (mem_endpoints_iff x rs).mp hx
    rcases hx with rfl | rfl
    · exact (h a ha).1
    · exact (h a ha).2

theorem endpoints_mono {rs ts : List Pair} (h : rs ⊆ ts) :
    endpoints rs ⊆ endpoints ts := by
  intro x hx
  obtain ⟨a, ha, he⟩ := (mem_endpoints_iff x rs).mp hx
  exact (mem_endpoints_iff x ts).mpr ⟨a, h ha, he⟩

theorem endpoints_filter_subset (rs : List Pair) (pred : Pair → Bool) :
    endpoints (rs.filter pred) ⊆ endpoints rs := by
  apply endpoints_mono
  intro a ha
  exact (List.mem_filter.mp ha).1

/-- The original source node list contains every original edge endpoint;
parallel occurrences and arbitrary terminal tuples need no extra hypothesis. -/
theorem erased_endpoints_subset_nodes (g : Data) :
    endpoints (erase g).edges ⊆ (GraphAcceptance.nodes g).toFinset := by
  intro x hx
  obtain ⟨a, ha, he⟩ := (mem_endpoints_iff x (erase g).edges).mp hx
  change a ∈ g.weighted_edges.map (fun r => (r.left, r.right)) at ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  apply List.mem_toFinset.mpr
  apply (GraphAcceptance.mem_nodes g x).mpr
  apply (SourceGraphDecoding.mem_support g x).mpr
  refine Or.inr ⟨r, hr, ?_⟩
  exact he.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)

theorem erased_filtered_endpoints_subset_nodes (g : Data) (pred : Pair → Bool) :
    endpoints ((erase g).edges.filter pred) ⊆ (GraphAcceptance.nodes g).toFinset :=
  (endpoints_filter_subset (erase g).edges pred).trans (erased_endpoints_subset_nodes g)

/-- The only potentially long role list is an actual selected sublist of the
source freeNodes list. Its inclusion is derived, not a new schema field. -/
theorem module_interior_subset_nodes (g : Data) (M : List String)
    (hM : M ∈ GraphAcceptance.subsets (GraphAcceptance.freeNodes g)) :
    M.toFinset ⊆ (GraphAcceptance.nodes g).toFinset := by
  intro x hx
  have hxM : x ∈ M := List.mem_toFinset.mp hx
  have hxF : x ∈ GraphAcceptance.freeNodes g :=
    ((GraphAcceptance.subsets_mem (GraphAcceptance.freeNodes g) M).mp hM).subset hxM
  exact List.mem_toFinset.mpr ((List.mem_filter.mp hxF).1)

theorem roles_subset {c l r t m A : Finset String} {M : List String}
    (hc : c ⊆ A) (hl : l ⊆ A) (hr : r ⊆ A) (ht : t ⊆ A) (hm : m ⊆ A)
    (hM : M.toFinset ⊆ A) : ∀ i, roles c l r t m M i ⊆ A := by
  intro i
  dsimp only [roles]
  fin_cases i
  · exact hc
  · exact hl
  · exact hr
  · exact ht
  · exact hm
  · exact hM

/-- TerminalBefore/After are deliberately absent from support; they remain
unchanged in the concrete patch and subsequently in its abstract colors. -/
theorem patch_support_subset {s : Shape} {f : Family} {rs ts : List Pair}
    {r : Role → Finset String} {mapping : String → String} {A : Finset String}
    (hb : endpoints rs ⊆ A) (ha : endpoints ts ⊆ A) (hr : ∀ i, r i ⊆ A) :
    (patch s f rs ts r mapping).support ⊆ A := by
  change endpoints rs ∪ endpoints ts ∪ Finset.univ.biUnion r ⊆ A
  exact Finset.union_subset (Finset.union_subset hb ha)
    (Finset.biUnion_subset.mpr (fun i _ => hr i))

theorem rename_mem {A : Finset String} (u v z x : String) (hx : x ∈ A) (hz : z ∈ A) :
    rename u v z x ∈ A := by
  dsimp only [rename]
  by_cases h : x = u ∨ x = v
  · simpa only [if_pos h] using hz
  · simpa only [if_neg h] using hx

theorem renamed_endpoints_subset (rs : List Pair) (u v z : String) (A : Finset String)
    (hrs : endpoints rs ⊆ A) (hz : z ∈ A) : endpoints (renamed rs u v z) ⊆ A := by
  apply (endpoints_subset_iff _ A).mpr
  intro a ha
  have hm := (List.mem_filter.mp ha).1
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
  have hA := (endpoints_subset_iff rs A).mp hrs b hb
  exact ⟨rename_mem u v z b.1 hA.1 hz, rename_mem u v z b.2 hA.2 hz⟩

theorem splitPatch_support_subset (s : Shape) (f : Family) (u v z : String)
    (A : Finset String) (he : endpoints (s.edges.filter (pairPatch u v)) ⊆ A)
    (hu : u ∈ A) (hv : v ∈ A) (hz : z ∈ A) :
    (splitPatch s f u v z).support ⊆ A := by
  apply patch_support_subset
  · exact he
  · exact renamed_endpoints_subset _ u v z A he hz
  · apply roles_subset
    · simp
    · simpa only [Finset.singleton_subset_iff] using hu
    · simpa only [Finset.singleton_subset_iff] using hv
    · simp
    · simpa only [Finset.singleton_subset_iff] using hz
    · simp

/-- At most four explicit role/output names, on the original schema. This
list has no weights, active-cut choices, feasibility or admission data. -/
def extraNames {g : Data} : Schema g → List String
  | .series z i j _ =>
    [z, other z ((g.weighted_edges.get i).left, (g.weighted_edges.get i).right),
      other z ((g.weighted_edges.get j).left, (g.weighted_edges.get j).right)]
  | .module _ u v _ => [u, v]
  | .zeroColumn i z => [(g.weighted_edges.get i).left, (g.weighted_edges.get i).right, z]
  | .inseparable u v z => [u, v, z]
  | .delta u v w z _ _ _ => [z, u, v, w]
  | .star z u v w _ _ _ => [z, u, v, w]

theorem extraNames_length_le {g : Data} (s : Schema g) : (extraNames s).length ≤ 4 := by
  cases s <;> simp [extraNames]

def sourceCover (g : Data) (xs : List String) : Finset String :=
  (GraphAcceptance.nodes g).toFinset ∪ xs.toFinset

theorem filtered_endpoints_subset_cover (g : Data) (xs : List String) (pred : Pair → Bool) :
    endpoints ((erase g).edges.filter pred) ⊆ sourceCover g xs :=
  (erased_filtered_endpoints_subset_nodes g pred).trans Finset.subset_union_left

/-- Full support inclusion for the SAME erased source/schema footprint.
Only the module sublist selector is needed; no other selector is weakened or
altered in the actual schema entry point. -/
theorem schema_footprint_support_subset (g : Data) (s : Schema g) (hs : s.Selectors)
    (p : Patch) (hp : footprint (erase g) (eraseSchema s) = some p) :
    p.support ⊆ sourceCover g (extraNames s) := by
  cases s with
  | series z i j b =>
    simp only [eraseSchema, footprint, erase_lookup, Option.bind_some] at hp
    injection hp with hpatch
    subst p
    apply patch_support_subset
    · exact filtered_endpoints_subset_cover g _ (incident z)
    · dsimp only [endpoints]
      simp [sourceCover, extraNames, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    · apply roles_subset <;> simp [sourceCover, extraNames]
  | module M u v j =>
    have hM := module_interior_subset_nodes g M hs.1
    simp only [eraseSchema, footprint] at hp
    injection hp with hpatch
    subst p
    apply patch_support_subset
    · exact filtered_endpoints_subset_cover g _ (touches M)
    · dsimp only [endpoints]
      simp [sourceCover, extraNames, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    · apply roles_subset
      · simp
      · simp [sourceCover, extraNames]
      · simp [sourceCover, extraNames]
      · simp
      · simp
      · exact hM.trans Finset.subset_union_left
  | zeroColumn i z =>
    simp only [eraseSchema, footprint, erase_lookup, Option.bind_some] at hp
    injection hp with hpatch
    subst p
    apply splitPatch_support_subset
    · exact filtered_endpoints_subset_cover g _ _
    · simp [sourceCover, extraNames]
    · simp [sourceCover, extraNames]
    · simp [sourceCover, extraNames]
  | inseparable u v z =>
    simp only [eraseSchema, footprint] at hp
    injection hp with hpatch
    subst p
    apply splitPatch_support_subset
    · exact filtered_endpoints_subset_cover g _ _
    · simp [sourceCover, extraNames]
    · simp [sourceCover, extraNames]
    · simp [sourceCover, extraNames]
  | delta u v w z a b c =>
    simp only [eraseSchema, footprint] at hp
    injection hp with hpatch
    subst p
    apply patch_support_subset
    · exact filtered_endpoints_subset_cover g _ (triangle u v w)
    · dsimp only [endpoints]
      simp [sourceCover, extraNames, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    · apply roles_subset <;> simp [sourceCover, extraNames]
  | star z u v w a b c =>
    simp only [eraseSchema, footprint] at hp
    injection hp with hpatch
    subst p
    apply patch_support_subset
    · exact filtered_endpoints_subset_cover g _ (incident z)
    · dsimp only [endpoints]
      simp [sourceCover, extraNames, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    · apply roles_subset <;> simp [sourceCover, extraNames]

theorem sourceCover_card_le (g : Data) (xs : List String) :
    (sourceCover g xs).card ≤ (GraphAcceptance.nodes g).length + xs.length := by
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add (GraphAcceptance.nodes g).toFinset_card_le xs.toFinset_card_le)

/-- Derived source-size law, without an externally supplied local support cap.
All source labels, tuples and repeated raw edge occurrences remain arbitrary. -/
theorem schema_footprint_support_card_le (g : Data) (s : Schema g) (hs : s.Selectors)
    (p : Patch) (hp : footprint (erase g) (eraseSchema s) = some p) :
    p.support.card ≤ (GraphAcceptance.nodes g).length + 4 := by
  exact (Finset.card_le_card (schema_footprint_support_subset g s hs p hp)).trans
    ((sourceCover_card_le g (extraNames s)).trans
      (Nat.add_le_add (le_refl _) (extraNames_length_le s)))

/-- Original source node/raw-edge caps now suffice for a fixed finite bank;
the footprint's support-size bound is earned by the preceding theorem. -/
theorem schema_footprint_covered (V E : ℕ) (g : Data) (s : Schema g) (hs : s.Selectors)
    (p : Patch) (hp : footprint (erase g) (eraseSchema s) = some p)
    (hv : (GraphAcceptance.nodes g).length ≤ V) (he : g.weighted_edges.length ≤ E) :
    ∃ T ∈ BoundedInverseTemplateBank.bank (V + 4) E (max E 3), MatchesPatch T p := by
  apply BoundedInverseTemplateBank.footprint_covered (V + 4) E (erase g) (eraseSchema s) p hp
  · exact (schema_footprint_support_card_le g s hs p hp).trans (Nat.add_le_add_right hv 4)
  · simpa only [erase, List.length_map] using he

theorem schema_covered (V E : ℕ) (g : Data) (s : Schema g) (hs : s.Selectors)
    (hv : (GraphAcceptance.nodes g).length ≤ V) (he : g.weighted_edges.length ≤ E) :
    ∃ p, footprint (erase g) (eraseSchema s) = some p ∧
      ∃ T ∈ BoundedInverseTemplateBank.bank (V + 4) E (max E 3), MatchesPatch T p := by
  obtain ⟨p, hp⟩ := every_schema_footprint g s
  exact ⟨p, hp, schema_footprint_covered V E g s hs p hp hv he⟩

/-- Every ACTUAL accepted primitive on the SAME source and target earns its
schema/selectors via the checked extraction theorem, then enters this one bank.
This assertion concerns its forward erased footprint, not inverse admission. -/
theorem primitive_footprint_covered (V E : ℕ) {g h : Data}
    (m : FreshEquivariantGenerators.Primitive g h)
    (hv : (GraphAcceptance.nodes g).length ≤ V) (he : g.weighted_edges.length ≤ E) :
    ∃ s : Schema g, s.move = m.move ∧ s.Selectors ∧ h = s.normalizedData ∧
      ∃ p, footprint (erase g) (eraseSchema s) = some p ∧
        ∃ T ∈ BoundedInverseTemplateBank.bank (V + 4) E (max E 3), MatchesPatch T p := by
  obtain ⟨s, hm, hsel, hb, hpost, hraw, hex, hcell, hh, hrows⟩ := primitive_affine_extraction m
  exact ⟨s, hm, hsel, hh, schema_covered V E g s hsel hv he⟩

end SixBirdsQGGR.Moves.InverseFootprintSizeBounds
