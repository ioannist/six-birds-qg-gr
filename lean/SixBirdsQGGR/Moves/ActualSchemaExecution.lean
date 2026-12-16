import SixBirdsQGGR.Moves.FreshPrimitiveAffineExtraction

/-!
P4274 SOURCE ONLY. Converse to the P4246 extraction, at the ORIGINAL actual
rational source point. Source selectors, branch, raw-loop success and the
module edge-decrease postcheck earn actual execution on the SAME g and target.
No output/execution law is a record field. Arbitrary-real algebraic cell
semantics remain separate from these rational source selector predicates.
-/
noncomputable section
open scoped BigOperators Classical

namespace SixBirdsQGGR.Moves.FreshAffineSchema
open SixBirdsQGGR.Moves SourceGraphDecoding
open AffineWordCells ConcreteAffineMoves ModuleUniqueBranches TemplateSizeCaps
namespace Schema
variable {g : Data}

/-- The retained pattern is computed from actual raw rational weights. Thus the
only remaining condition for this PARTICULAR normalization cell is raw loops.
This is not a claim about a fixed retained pattern at arbitrary real weights. -/
theorem actual_normalization_iff (s : Schema g) :
    Motzkin.RealSolution (NormalizedSourceCells.cell s.rawMap s.rawFrame s.retained)
      (actualRealPoint g) ↔ NormalizedSourceCells.NoLoops s.rawFrame := by
  change Motzkin.RealSolution (NormalizedSourceCells.cell s.rawMap s.rawFrame s.retained)
    (NormalizedSourceCells.realPoint (actualWeights g)) ↔ NormalizedSourceCells.NoLoops s.rawFrame
  rw [NormalizedSourceCells.source_cell_iff]
  exact and_iff_right rfl

/-- The raw dictionary and actual normalizer prove constructor success; no
supplied Builds or normalized output equation is used. -/
theorem builds_normalizedData (s : Schema g)
    (hb : Motzkin.RealSolution s.branch (actualRealPoint g))
    (hn : NormalizedSourceCells.NoLoops s.rawFrame) :
    FreshEquivariantGenerators.Builds g s.normalizedData s.suffix s.sourceRows s.mapping := by
  have hc := (s.actual_normalization_iff).mpr hn
  exact NormalizedSourceCells.normalize_raw_dictionary g s.suffix s.mapping s.rawMap
    s.rawFrame s.retained (actualWeights g) s.sourceRows (s.raw_dictionary hb) hc

/-- Reconstruct every actual dispatcher pattern from its selectors, at its
exact original occurrence positions and row order. Star uses the WHOLE sorted
neighbor/weight pairs. Its three strict rational tests are earned from the
real branch at the cast source point. -/
theorem pattern_normalizedData (s : Schema g) (hs : s.Selectors)
    (hb : Motzkin.RealSolution s.branch (actualRealPoint g))
    (hn : NormalizedSourceCells.NoLoops s.rawFrame)
    (hp : s.postcheck s.normalizedData) :
    FreshEquivariantGenerators.Pattern g s.normalizedData s.move := by
  have he := s.builds_normalizedData hb hn
  cases s with
  | series z i j b =>
    exact ⟨hs.1,hs.2.1,g.weighted_edges.get i,g.weighted_edges.get j,hs.2.2,he⟩
  | module M u v j =>
    obtain ⟨hM,hne,hin,hgate,huniq⟩ := hs
    exact ⟨hM,hne,hin,u,v,hgate,huniq,he,hp⟩
  | zeroColumn i z =>
    refine ⟨g.weighted_edges.get i,?_,hs.1,hs.2,he⟩
    simp only [List.getElem?_eq_getElem i.isLt]
    rfl
  | inseparable u v z => exact ⟨hs.1,hs.2,he⟩
  | delta u v w z a b c =>
    obtain ⟨huv,hvw,ha,hb,hc,hf⟩ := hs
    exact ⟨huv,hvw,g.weighted_edges.get a,g.weighted_edges.get b,g.weighted_edges.get c,
      ha,hb,hc,hf,he⟩
  | star z u v w a b c =>
    have hr := (starBranch_iff a b c (actualRealPoint g)).mp hb
    have hq : 0 < (actualWeights g a+actualWeights g b-actualWeights g c)/2 ∧
        0 < (actualWeights g a+actualWeights g c-actualWeights g b)/2 ∧
        0 < (actualWeights g b+actualWeights g c-actualWeights g a)/2 := by
      change 0 < ((actualWeights g a : ℝ)+(actualWeights g b : ℝ)-
          (actualWeights g c : ℝ))/2 ∧
        0 < ((actualWeights g a : ℝ)+(actualWeights g c : ℝ)-
          (actualWeights g b : ℝ))/2 ∧
        0 < ((actualWeights g b : ℝ)+(actualWeights g c : ℝ)-
          (actualWeights g a : ℝ))/2 at hr
      exact_mod_cast hr
    exact ⟨hs.1,hs.2.1,u,actualWeights g a,v,actualWeights g b,w,actualWeights g c,
      hs.2.2.1,hq.1,hq.2.1,hq.2.2,he⟩

theorem execute_normalizedData (s : Schema g) (hs : s.Selectors)
    (hb : Motzkin.RealSolution s.branch (actualRealPoint g))
    (hn : NormalizedSourceCells.NoLoops s.rawFrame)
    (hp : s.postcheck s.normalizedData) :
    FreshEquivariantGenerators.execute? g s.move = some s.normalizedData :=
  (FreshEquivariantGenerators.execute_iff_pattern g s.normalizedData s.move).mpr
    (s.pattern_normalizedData hs hb hn hp)

/-- All proposal membership is earned, including ordered 2/3-node sublists.
Fresh names are NOT substituted by historical concatenated names. -/
theorem selectors_choice (s : Schema g) (hs : s.Selectors) :
    FreshEquivariantGenerators.historicalShape s.move ∈ GraphAcceptance.potentialMoves g := by
  cases s with
  | series z i j b =>
    exact GraphAcceptance.series_choice g z (List.contains_iff_mem.mp hs.1)
  | module M u v j =>
    exact GraphAcceptance.module_choice g M ((GraphAcceptance.subsets_mem _ _).mp hs.1) hs.2.1
  | zeroColumn i z => exact GraphAcceptance.zero_column_choice g i.val i.isLt
  | inseparable u v z =>
    obtain ⟨huv,hu,hv,_,_,_⟩ := (FreshEquivariantGenerators.inseparableB_iff g u v).mp hs.1
    apply GraphAcceptance.inseparable_choice g u v
    apply FreshEquivariantGenerators.sorted_members_sublist g [u,v]
      (by simp [huv.ne]) (by
        refine List.Pairwise.cons ?_ (List.pairwise_singleton _ _)
        intro x hx
        have he : x = v := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hx
        subst x
        exact huv.le)
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact hu
    · exact hv
  | delta u v w z a b c =>
    obtain ⟨huv,hvw,ha,_,hc,_⟩ := hs
    have hrowA := FreshEquivariantGenerators.pairRow_some g u v (g.weighted_edges.get a) ha
    have hrowC := FreshEquivariantGenerators.pairRow_some g v w (g.weighted_edges.get c) hc
    have hu := (TerminalFixedWeightedKey.row_endpoint_mem g _ hrowA.1).1
    have hv := (TerminalFixedWeightedKey.row_endpoint_mem g _ hrowA.1).2
    have hw := (TerminalFixedWeightedKey.row_endpoint_mem g _ hrowC.1).2
    rw [hrowA.2.1] at hu
    rw [hrowA.2.2] at hv
    rw [hrowC.2.2] at hw
    apply GraphAcceptance.delta_choice g u v w
    apply FreshEquivariantGenerators.sorted_members_sublist g [u,v,w]
      (by simp [huv.ne,hvw.ne,(huv.trans hvw).ne])
      (by
        refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
        · intro x hx
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
          rcases hx with rfl | rfl
          · exact huv.le
          · exact (huv.trans hvw).le
        · intro x hx
          have he : x = w := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hx
          subst x
          exact hvw.le)
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hu
    · exact hv
    · exact hw
  | star z u v w a b c =>
    exact GraphAcceptance.star_choice g z (List.contains_iff_mem.mp hs.1)

/-- For modules the exact source Boolean follows from the all-assignment
strict branch. The empty-M domain rejection remains a SEPARATE selector. -/
theorem module_unique_of_branch (M : List String) (u v : String)
    (j : Fin (moduleAssignments M).length)
    (hb : Motzkin.RealSolution (Schema.module (g := g) M u v j).branch (actualRealPoint g)) :
    GraphAcceptance.moduleUniqueB g M u v = true :=
  (actual_moduleUniqueB_iff_branch g M u v).mpr ⟨j,hb⟩

/-- The missing source selector/postcheck gate is exposed separately. Its
decisions inspect fixed rational g and its computed normalizedData; a constant
gate row for it is NOT a uniform real-variable encoding of those decisions. -/
def SelectorPostcheck (s : Schema g) : Prop := s.Selectors ∧ s.postcheck s.normalizedData

def selectorPostcheckCell (s : Schema g) (N : ℕ) := gateCell N s.SelectorPostcheck

theorem selectorPostcheckCell_iff (s : Schema g) (N : ℕ) (x : Fin N → ℝ) :
    Motzkin.RealSolution (s.selectorPostcheckCell N) x ↔ s.SelectorPostcheck :=
  gateCell_iff N s.SelectorPostcheck x

/-- Actual source realization, with no assumed execution/output law. h equals
the deterministic affine normalizer OUTPUT, not an arbitrary desired row law. -/
def SourceRealization (s : Schema g) (h : Data) : Prop :=
  s.Selectors ∧ Motzkin.RealSolution s.branch (actualRealPoint g) ∧
    NormalizedSourceCells.NoLoops s.rawFrame ∧ s.postcheck h ∧ h = s.normalizedData

theorem sourceRealization_execute (s : Schema g) (h : Data) (hs : s.SourceRealization h) :
    FreshEquivariantGenerators.execute? g s.move = some h := by
  obtain ⟨hsel,hb,hn,hpost,hh⟩ := hs
  subst h
  exact s.execute_normalizedData hsel hb hn hpost

theorem sourceRealization_choice (s : Schema g) (h : Data) (hs : s.SourceRealization h) :
    FreshEquivariantGenerators.historicalShape s.move ∈ GraphAcceptance.potentialMoves g :=
  s.selectors_choice hs.1

theorem sourceRealization_labels (s : Schema g) (h : Data) (hs : s.SourceRealization h) :
    g.boundaries = h.boundaries :=
  (FreshEquivariantGenerators.pattern_boundaries g h s.move
    ((FreshEquivariantGenerators.execute_iff_pattern g h s.move).mp
      (s.sourceRealization_execute h hs))).symm

/-- Safe existential coverage direction: schema branch/occurrence choices may
differ, so no fixed-schema Primitive iff is asserted. -/
theorem primitive_sourceRealization {h : Data} (p : FreshEquivariantGenerators.Primitive g h) :
    ∃ s : Schema g, s.move = p.move ∧ s.SourceRealization h := by
  obtain ⟨s,hm,hsel,hb,hpost,hraw,hex,hcell,hh,hrows⟩ := primitive_affine_extraction p
  exact ⟨s,hm,hsel,hb,(s.actual_normalization_iff).mp hcell,hpost,hh⟩

end Schema
end SixBirdsQGGR.Moves.FreshAffineSchema
