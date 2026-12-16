import SixBirdsQGGR.Moves.ContractionSemantics
import SixBirdsQGGR.Moves.CanonicalEdges

/-! P340 SOURCE ONLY: compose the source-global contraction theorem with
actual nonloop-pair aggregation. Neither provider is rebuilt here. P293 has
checked evidence; P305 and this adapter still require elaboration and audits.
The target has a NEW canonical edge carrier, not the old edge labels.
String/JSON decoding and the complete source move repertoire remain separate.
-/
noncomputable section
namespace SixBirdsQGGR.Moves.ProgramContraction
open CutGraph

variable {V W E : Type*} [Fintype V] [LinearOrder V]
  [Fintype W] [LinearOrder W] [Fintype E]

/-- Apply the vertex quotient, remove its loops, and aggregate every old
occurrence with the same unordered pair, including reversed orientations. -/
def graph (G : CutGraph.Graph V E) (q : V → W) :
    CutGraph.Graph W (CanonicalEdges.Edge (Contraction.quotientGraph G q)) :=
  CanonicalEdges.graph (Contraction.quotientGraph G q)

/-- The new capacity is the full sum over the original occurrence fiber. -/
def capacity (G : CutGraph.Graph V E) (q : V → W) (c : E → ℝ) :
    CanonicalEdges.Edge (Contraction.quotientGraph G q) → ℝ :=
  CanonicalEdges.capacity (Contraction.quotientGraph G q) c

/-- Every target assignment has the exact quotient cost, for arbitrary signed
real capacities. Deleting nonpositive sums is not part of this statement. -/
theorem target_cost (G : CutGraph.Graph V E) (q : V → W) (c : E → ℝ)
    (T A : Finset W) (t : Cut T A) :
    Contraction.cutCost (graph G q) (capacity G q c) t =
      Contraction.cutCost (Contraction.quotientGraph G q) c t := by
  change CanonicalEdges.cutCost (CanonicalEdges.graph (Contraction.quotientGraph G q))
      (CanonicalEdges.capacity (Contraction.quotientGraph G q) c) t.val =
    CanonicalEdges.cutCost (Contraction.quotientGraph G q) c t.val
  exact CanonicalEdges.cutCost_eq (Contraction.quotientGraph G q) c t.val

/-- Strictness survives the canonical edge-carrier change because every
assignment cost is equal; no new uniqueness assumption is introduced. -/
theorem target_strict_iff (G : CutGraph.Graph V E) (q : V → W) (c : E → ℝ)
    {T A : Finset W} (t : Cut T A) :
    Contraction.IsStrictMinimum (graph G q) (capacity G q c) t ↔
      Contraction.IsStrictMinimum (Contraction.quotientGraph G q) c t := by
  change CanonicalEdges.IsStrictMinimum (CanonicalEdges.graph (Contraction.quotientGraph G q))
      (CanonicalEdges.capacity (Contraction.quotientGraph G q) c) t ↔
    CanonicalEdges.IsStrictMinimum (Contraction.quotientGraph G q) c t
  exact CanonicalEdges.strict_minimum_iff (Contraction.quotientGraph G q) c t

/-- Source-global minimum descent followed by actual canonicalization.
The minimum and fiber-constancy inputs refer to the source, not a selected
subfamily of source assignments or an assumed preservation conclusion. -/
theorem minCut_of_minimum_descends (G : CutGraph.Graph V E) (c : E → ℝ)
    (q : V → W) (hq : Function.Surjective q) (T A : Finset V)
    (hT : Set.InjOn q (↑T : Set V)) (hA : A ⊆ T)
    (s : Cut T A) (hs : Contraction.IsMinimum G c s) (hf : Contraction.FiberConstant q s.val) :
    minCut (graph G q) (T.image q) (A.image q) (capacity G q c) =
      minCut G T A c := by
  exact (CanonicalEdges.minCut_eq (Contraction.quotientGraph G q) c (T.image q) (A.image q)).trans
    (Contraction.minCut_preserved_of_minimum_descends G c q hq T A hT hA s hs hf)

/-- The complete strict return also pays the program's two representation
conditions: positive-sum filtering keeps every canonical edge and rebuilding
nodes from terminals and nonloop endpoints keeps every quotient vertex. -/
theorem strict_program_return (G : CutGraph.Graph V E) (c : E → ℝ)
    (hc : ∀ e, 0 < c e) (q : V → W) (hq : Function.Surjective q)
    (T A : Finset V) (hT : Set.InjOn q (↑T : Set V)) (hA : A ⊆ T)
    (s : Cut T A) (hs : Contraction.IsStrictMinimum G c s) (hf : Contraction.FiberConstant q s.val) :
    minCut (graph G q) (T.image q) (A.image q) (capacity G q c) =
        minCut G T A c ∧
      Contraction.IsStrictMinimum (graph G q) (capacity G q c)
        (Contraction.descendCut q hq T A hT hA s hf) ∧
      (∀ p, 0 < capacity G q c p) ∧
      CanonicalEdges.programNodes (Contraction.quotientGraph G q) (T.image q) = Finset.univ ∧
      CanonicalEdges.positivePairs (Contraction.quotientGraph G q) c = Finset.univ := by
  have hdesc := Contraction.strict_contraction_return G c q hq T A hT hA s hs hf
  have hstrict : CanonicalEdges.IsStrictMinimum (Contraction.quotientGraph G q) c
      (Contraction.descendCut q hq T A hT hA s hf) := hdesc.2
  exact ⟨minCut_of_minimum_descends G c q hq T A hT hA s
      (Contraction.strict_is_minimum G c s hs) hf,
    (target_strict_iff G q c _).mpr hdesc.2,
    CanonicalEdges.capacity_pos (Contraction.quotientGraph G q) c hc,
    CanonicalEdges.programNodes_eq_univ_of_strict (Contraction.quotientGraph G q) c _ hstrict,
    CanonicalEdges.positivePairs_eq_univ (Contraction.quotientGraph G q) c hc⟩

/-- Proper-region active data supplies EVERY terminal region. Nonnegative
capacities fill empty/full with zero rather than omitting those regions. -/
theorem complete_fingerprint_of_proper_active (G : CutGraph.Graph V E) (c : E → ℝ)
    (hc : ∀ e, 0 ≤ c e) (q : V → W) (hq : Function.Surjective q)
    (T : Finset V) (hT : Set.InjOn q (↑T : Set V))
    (hactive : ∀ A : Finset V, A ⊆ T → A ≠ ∅ → A ≠ T →
      ∃ s : Cut T A, Contraction.IsMinimum G c s ∧ Contraction.FiberConstant q s.val) :
    ∀ A : Finset V, A ⊆ T →
      minCut (graph G q) (T.image q) (A.image q) (capacity G q c) =
        minCut G T A c := by
  intro A hA
  exact (CanonicalEdges.minCut_eq (Contraction.quotientGraph G q) c (T.image q) (A.image q)).trans
    (Contraction.complete_fingerprint_of_proper_active G c hc q hq T hT hactive A hA)

/-- Region images cover every target terminal subset. Thus the all-region
return above cannot hide a missing target query behind an image restriction. -/
theorem every_target_region (q : V → W) (T : Finset V)
    (B : Finset W) (hB : B ⊆ T.image q) :
    ∃ A : Finset V, A ⊆ T ∧ A.image q = B := by
  refine ⟨Contraction.unimageRegion q T B, ?_, Contraction.image_unimageRegion q T B hB⟩
  intro v hv
  exact (Finset.mem_filter.mp hv).1

/-- The actual two-vertex quotient uses active equal signatures; lawful
terminal injectivity is derived by P293 rather than supplied independently. -/
theorem merge_fingerprint_of_active_signatures (G : CutGraph.Graph V E) (c : E → ℝ)
    (hc : ∀ e, 0 ≤ c e) (u v : V) (huv : u ≠ v) (T : Finset V)
    (hactive : ∀ A : Finset V, A ⊆ T → A ≠ ∅ → A ≠ T →
      ∃ s : Cut T A, Contraction.IsMinimum G c s ∧ s.val u = s.val v) :
    ∀ A : Finset V, A ⊆ T →
      minCut (graph G (Contraction.mergeMap u v huv)) (T.image (Contraction.mergeMap u v huv))
          (A.image (Contraction.mergeMap u v huv)) (capacity G (Contraction.mergeMap u v huv) c) =
        minCut G T A c := by
  intro A hA
  exact (CanonicalEdges.minCut_eq (Contraction.quotientGraph G (Contraction.mergeMap u v huv)) c
      (T.image (Contraction.mergeMap u v huv)) (A.image (Contraction.mergeMap u v huv))).trans
    (Contraction.merge_fingerprint_of_active_signatures G c hc u v huv T hactive A hA)

/-- A zero active incidence column is the sufficient contraction criterion
used by the source program. It now returns after loop removal and aggregation. -/
theorem merge_fingerprint_of_zero_active_column (G : CutGraph.Graph V E) (c : E → ℝ)
    (hc : ∀ e, 0 ≤ c e) (e : E) (hne : G.source e ≠ G.target e) (T : Finset V)
    (hactive : ∀ A : Finset V, A ⊆ T → A ≠ ∅ → A ≠ T →
      ∃ s : Cut T A, Contraction.IsMinimum G c s ∧ incidence G T A s e = 0) :
    ∀ A : Finset V, A ⊆ T →
      minCut (graph G (Contraction.mergeMap (G.source e) (G.target e) hne))
          (T.image (Contraction.mergeMap (G.source e) (G.target e) hne))
          (A.image (Contraction.mergeMap (G.source e) (G.target e) hne))
          (capacity G (Contraction.mergeMap (G.source e) (G.target e) hne) c) =
        minCut G T A c := by
  intro A hA
  exact (CanonicalEdges.minCut_eq
      (Contraction.quotientGraph G (Contraction.mergeMap (G.source e) (G.target e) hne)) c
      (T.image (Contraction.mergeMap (G.source e) (G.target e) hne))
      (A.image (Contraction.mergeMap (G.source e) (G.target e) hne))).trans
    (Contraction.merge_fingerprint_of_zero_active_column G c hc e hne T hactive A hA)

end SixBirdsQGGR.Moves.ProgramContraction
