import SixBirdsQGGR.Moves.ProgramContraction

/-! P360 SOURCE CANDIDATE, UNCOMPILED. This file is not in the owning Lean tree.
The imported P352 E002 providers are source-only. No runtime/axiom result is
claimed. The carrier is arbitrary finite labelled real-capacity multigraphs.
There is no field assuming preservation, minimum descent, or equal signatures.
-/
noncomputable section
open scoped BigOperators
open scoped Classical
namespace SixBirdsQGGR.Moves.SeriesReduction
open CutGraph

variable {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E]

/-- Exactly two distinct incident occurrences, with distinct other endpoints.
All other edges may have arbitrary endpoints, including loops and parallels,
provided neither endpoint is v. Endpoint orientation is immaterial. -/
structure Pair (G : CutGraph.Graph V E) where
  heavy : E
  light : E
  u : V
  v : V
  w : V
  edges_ne : heavy ≠ light
  uv_ne : u ≠ v
  wv_ne : w ≠ v
  uw_ne : u ≠ w
  heavy_ends : (G.source heavy = v ∧ G.target heavy = u) ∨
    (G.source heavy = u ∧ G.target heavy = v)
  light_ends : (G.source light = v ∧ G.target light = w) ∨
    (G.source light = w ∧ G.target light = v)
  other : ∀ e, e ≠ heavy → e ≠ light → G.source e ≠ v ∧ G.target e ≠ v

def term (G : CutGraph.Graph V E) (c : E → ℝ) (s : V → Bool) (e : E) : ℝ :=
  if s (G.source e) ≠ s (G.target e) then c e else 0

def restCost {G : CutGraph.Graph V E} (D : Pair G) (c : E → ℝ) (s : V → Bool) : ℝ := by
  classical
  exact ∑ e ∈ (Finset.univ.erase D.heavy).erase D.light, term G c s e

theorem two_term_sum (f : E → ℝ) (h l : E) (hne : h ≠ l) :
    (∑ e, f e) = (∑ e ∈ (Finset.univ.erase h).erase l, f e) + f h + f l := by
  classical
  have h0 := Finset.sum_erase_add Finset.univ f (Finset.mem_univ h)
  have hl : l ∈ Finset.univ.erase h := by simp [Ne.symm hne]
  have h1 := Finset.sum_erase_add (Finset.univ.erase h) f hl
  linarith only [h0, h1]

theorem heavy_term {G : CutGraph.Graph V E} (D : Pair G) (c : E → ℝ) (s : V → Bool) :
    term G c s D.heavy = if s D.v ≠ s D.u then c D.heavy else 0 := by
  rcases D.heavy_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [term, h1, h2]
  · simp only [term, h1, h2, ne_comm]

theorem light_term {G : CutGraph.Graph V E} (D : Pair G) (c : E → ℝ) (s : V → Bool) :
    term G c s D.light = if s D.v ≠ s D.w then c D.light else 0 := by
  rcases D.light_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [term, h1, h2]
  · simp only [term, h1, h2, ne_comm]

/-- The heavy occurrence is exactly a quotient loop, not a deleted cost field. -/
theorem heavy_quotient_loop {G : CutGraph.Graph V E} (D : Pair G) :
    Contraction.mergeMap D.u D.v D.uv_ne (G.source D.heavy) =
      Contraction.mergeMap D.u D.v D.uv_ne (G.target D.heavy) := by
  rcases D.heavy_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    exact (Contraction.mergeMap_pair_equal D.u D.v D.uv_ne).symm
  · rw [h1, h2]
    exact Contraction.mergeMap_pair_equal D.u D.v D.uv_ne

/-- The lighter occurrence survives at exactly the replacement endpoint pair.
Any old u-w occurrences are retained separately until canonical aggregation. -/
theorem light_quotient_endpoints {G : CutGraph.Graph V E} (D : Pair G) :
    let q := Contraction.mergeMap D.u D.v D.uv_ne
    (q (G.source D.light) = q D.u ∧ q (G.target D.light) = q D.w) ∨
      (q (G.source D.light) = q D.w ∧ q (G.target D.light) = q D.u) := by
  dsimp only
  rcases D.light_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [h1]; exact (Contraction.mergeMap_pair_equal D.u D.v D.uv_ne).symm,
      by rw [h2]⟩
  · exact Or.inr ⟨by rw [h1],
      by rw [h2]; exact (Contraction.mergeMap_pair_equal D.u D.v D.uv_ne).symm⟩

theorem light_capacity_is_min {G : CutGraph.Graph V E} (D : Pair G) (c : E → ℝ)
    (hab : c D.light ≤ c D.heavy) :
    c D.light = min (c D.heavy) (c D.light) := (min_eq_right hab).symm

/-- Derived sum decomposition, rather than an assumed local response law. -/
theorem cost_decomposition {G : CutGraph.Graph V E} (D : Pair G) (c : E → ℝ)
    (s : V → Bool) :
    CanonicalEdges.cutCost G c s = restCost D c s +
      (if s D.v ≠ s D.u then c D.heavy else 0) +
      (if s D.v ≠ s D.w then c D.light else 0) := by
  classical
  change (∑ e, term G c s e) = _
  simpa only [restCost, heavy_term D c s, light_term D c s] using
    (two_term_sum (term G c s) D.heavy D.light D.edges_ne)

theorem rest_flip {G : CutGraph.Graph V E} (D : Pair G) (c : E → ℝ)
    {T A : Finset V} (s : Cut T A) (hv : D.v ∉ T) :
    restCost D c (CanonicalEdges.flipCut s D.v hv).val = restCost D c s.val := by
  classical
  apply Finset.sum_congr rfl
  intro e he
  have heh : e ≠ D.heavy := by intro h; subst e; simp at he
  have hel : e ≠ D.light := by intro h; subst e; simp at he
  obtain ⟨h1, h2⟩ := D.other e heh hel
  simp only [term, CanonicalEdges.flipCut, if_neg h1, if_neg h2]

/-- Scalar law proved on all Boolean local assignments. No target readout. -/
theorem local_flip_le (a b : ℝ) (hab : b ≤ a) (hb : 0 ≤ b)
    (x y z : Bool) (hxy : x ≠ y) :
    (if !x ≠ y then a else 0) + (if !x ≠ z then b else 0) ≤
      (if x ≠ y then a else 0) + (if x ≠ z then b else 0) := by
  cases x <;> cases y <;> cases z <;> simp_all <;> linarith

theorem flip_cost_le {G : CutGraph.Graph V E} (D : Pair G) (c : E → ℝ)
    (hab : c D.light ≤ c D.heavy) (hb : 0 ≤ c D.light)
    {T A : Finset V} (s : Cut T A) (hv : D.v ∉ T)
    (hvu : s.val D.v ≠ s.val D.u) :
    Contraction.cutCost G c (CanonicalEdges.flipCut s D.v hv) ≤ Contraction.cutCost G c s := by
  change CanonicalEdges.cutCost G c (CanonicalEdges.flipCut s D.v hv).val ≤ CanonicalEdges.cutCost G c s.val
  rw [cost_decomposition D c (CanonicalEdges.flipCut s D.v hv).val,
    cost_decomposition D c s.val, rest_flip D c s hv]
  have hlocal := local_flip_le (c D.heavy) (c D.light) hab hb
    (s.val D.v) (s.val D.u) (s.val D.w) hvu
  cases hx : s.val D.v <;> cases hy : s.val D.u <;> cases hz : s.val D.w <;>
    simp_all [CanonicalEdges.flipCut, D.uv_ne, D.wv_ne] <;> linarith

/-- The substantive strict applicability bridge: equality of active signatures
is derived from the two incident labels and the scalar inequality. a=b allowed. -/
theorem strict_heavy_side {G : CutGraph.Graph V E} (D : Pair G) (c : E → ℝ)
    (hab : c D.light ≤ c D.heavy) (hb : 0 ≤ c D.light)
    {T A : Finset V} (s : Cut T A) (hv : D.v ∉ T)
    (hs : Contraction.IsStrictMinimum G c s) : s.val D.u = s.val D.v := by
  by_contra h
  have hle := flip_cost_le D c hab hb s hv (Ne.symm h)
  have hlt := hs (CanonicalEdges.flipCut s D.v hv) (CanonicalEdges.flipCut_ne s D.v hv)
  exact (not_lt_of_ge hle) hlt

/-- A deterministic cost-nonincreasing repair; valid for every source cut. -/
def repairCut {G : CutGraph.Graph V E} (D : Pair G)
    {T A : Finset V} (s : Cut T A) (hv : D.v ∉ T) : Cut T A :=
  if s.val D.v = s.val D.u then s else CanonicalEdges.flipCut s D.v hv

theorem repair_equal {G : CutGraph.Graph V E} (D : Pair G)
    {T A : Finset V} (s : Cut T A) (hv : D.v ∉ T) :
    (repairCut D s hv).val D.u = (repairCut D s hv).val D.v := by
  classical
  unfold repairCut
  split_ifs with h
  · exact h.symm
  · cases hx : s.val D.v <;> cases hy : s.val D.u <;>
      simp_all [CanonicalEdges.flipCut, D.uv_ne]

theorem repair_cost_le {G : CutGraph.Graph V E} (D : Pair G) (c : E → ℝ)
    (hab : c D.light ≤ c D.heavy) (hb : 0 ≤ c D.light)
    {T A : Finset V} (s : Cut T A) (hv : D.v ∉ T) :
    Contraction.cutCost G c (repairCut D s hv) ≤ Contraction.cutCost G c s := by
  classical
  unfold repairCut
  split_ifs with h
  · exact le_rfl
  · exact flip_cost_le D c hab hb s hv h

theorem repair_minimum {G : CutGraph.Graph V E} (D : Pair G) (c : E → ℝ)
    (hab : c D.light ≤ c D.heavy) (hb : 0 ≤ c D.light)
    {T A : Finset V} (s : Cut T A) (hv : D.v ∉ T) (hs : Contraction.IsMinimum G c s) :
    Contraction.IsMinimum G c (repairCut D s hv) := by
  intro t
  exact (repair_cost_le D c hab hb s hv).trans (hs t)

/-- The full finite compatible-cut carrier supplies a global minimum. -/
theorem exists_minimum (G : CutGraph.Graph V E) (c : E → ℝ) (T A : Finset V) :
    ∃ s : Cut T A, Contraction.IsMinimum G c s := by
  classical
  obtain ⟨s, _, hs⟩ := Finset.exists_min_image (Finset.univ : Finset (Cut T A))
    (fun t => Contraction.cutCost G c t) Finset.univ_nonempty
  exact ⟨s, fun t => hs t (Finset.mem_univ t)⟩

/-- Value preservation from ANY source minimum, without assuming it descends. -/
theorem minCut_return {G : CutGraph.Graph V E} (D : Pair G) (c : E → ℝ)
    (hab : c D.light ≤ c D.heavy) (hb : 0 ≤ c D.light)
    (T A : Finset V) (hv : D.v ∉ T) (hA : A ⊆ T)
    (s : Cut T A) (hs : Contraction.IsMinimum G c s) :
    minCut (ProgramContraction.graph G (Contraction.mergeMap D.u D.v D.uv_ne))
      (T.image (Contraction.mergeMap D.u D.v D.uv_ne))
      (A.image (Contraction.mergeMap D.u D.v D.uv_ne))
      (ProgramContraction.capacity G (Contraction.mergeMap D.u D.v D.uv_ne) c) = minCut G T A c := by
  exact ProgramContraction.minCut_of_minimum_descends G c (Contraction.mergeMap D.u D.v D.uv_ne)
    (Contraction.mergeMap_surjective D.u D.v D.uv_ne) T A
    (Contraction.mergeMap_terminal_injective D.u D.v D.uv_ne T (Or.inr hv)) hA
    (repairCut D s hv) (repair_minimum D c hab hb s hv hs)
    ((Contraction.fiber_constant_merge_iff D.u D.v D.uv_ne _).mpr (repair_equal D s hv))

/-- Every terminal region, with no uniqueness or preservation premise.
Only the local smaller capacity needs nonnegativity for this cost theorem;
full positivity is retained by strict_series_return for the literal program. -/
theorem complete_fingerprint {G : CutGraph.Graph V E} (D : Pair G) (c : E → ℝ)
    (hab : c D.light ≤ c D.heavy) (hb : 0 ≤ c D.light)
    (T : Finset V) (hv : D.v ∉ T) :
    ∀ A : Finset V, A ⊆ T →
      minCut (ProgramContraction.graph G (Contraction.mergeMap D.u D.v D.uv_ne))
        (T.image (Contraction.mergeMap D.u D.v D.uv_ne))
        (A.image (Contraction.mergeMap D.u D.v D.uv_ne))
        (ProgramContraction.capacity G (Contraction.mergeMap D.u D.v D.uv_ne) c) =
          minCut G T A c := by
  intro A hA
  obtain ⟨s, hs⟩ := exists_minimum G c T A
  exact minCut_return D c hab hb T A hv hA s hs

/-- Full positive canonical program return for a strict source minimizer.
The returned target uses the actual V\{v} subtype, not a renamed old V. -/
theorem strict_series_return {G : CutGraph.Graph V E} (D : Pair G) (c : E → ℝ)
    (hc : ∀ e, 0 < c e) (hab : c D.light ≤ c D.heavy)
    (T A : Finset V) (hv : D.v ∉ T) (hA : A ⊆ T)
    (s : Cut T A) (hs : Contraction.IsStrictMinimum G c s) :
    let q := Contraction.mergeMap D.u D.v D.uv_ne
    let hq := Contraction.mergeMap_surjective D.u D.v D.uv_ne
    let hT := Contraction.mergeMap_terminal_injective D.u D.v D.uv_ne T (Or.inr hv)
    let hf := (Contraction.fiber_constant_merge_iff D.u D.v D.uv_ne s.val).mpr
      (strict_heavy_side D c hab (hc D.light).le s hv hs)
    minCut (ProgramContraction.graph G q) (T.image q) (A.image q) (ProgramContraction.capacity G q c) = minCut G T A c ∧
      Contraction.IsStrictMinimum (ProgramContraction.graph G q) (ProgramContraction.capacity G q c)
        (Contraction.descendCut q hq T A hT hA s hf) ∧
      (∀ p, 0 < ProgramContraction.capacity G q c p) ∧
      CanonicalEdges.programNodes (Contraction.quotientGraph G q) (T.image q) = Finset.univ ∧
      CanonicalEdges.positivePairs (Contraction.quotientGraph G q) c = Finset.univ := by
  dsimp only
  exact ProgramContraction.strict_program_return G c hc (Contraction.mergeMap D.u D.v D.uv_ne)
    (Contraction.mergeMap_surjective D.u D.v D.uv_ne) T A
    (Contraction.mergeMap_terminal_injective D.u D.v D.uv_ne T (Or.inr hv)) hA s hs
    ((Contraction.fiber_constant_merge_iff D.u D.v D.uv_ne s.val).mpr
      (strict_heavy_side D c hab (hc D.light).le s hv hs))

/-- Every terminal subset, including empty/full; active strictness is required
only for proper nonempty source regions, matching the historical protocol. -/
theorem complete_fingerprint_of_strict_active {G : CutGraph.Graph V E}
    (D : Pair G) (c : E → ℝ) (hc : ∀ e, 0 < c e)
    (hab : c D.light ≤ c D.heavy) (T : Finset V) (hv : D.v ∉ T)
    (hactive : ∀ A : Finset V, A ⊆ T → A ≠ ∅ → A ≠ T →
      ∃ s : Cut T A, Contraction.IsStrictMinimum G c s) :
    ∀ A : Finset V, A ⊆ T →
      minCut (ProgramContraction.graph G (Contraction.mergeMap D.u D.v D.uv_ne))
        (T.image (Contraction.mergeMap D.u D.v D.uv_ne))
        (A.image (Contraction.mergeMap D.u D.v D.uv_ne))
        (ProgramContraction.capacity G (Contraction.mergeMap D.u D.v D.uv_ne) c) = minCut G T A c := by
  apply ProgramContraction.complete_fingerprint_of_proper_active G c (fun e => (hc e).le)
    (Contraction.mergeMap D.u D.v D.uv_ne) (Contraction.mergeMap_surjective D.u D.v D.uv_ne) T
    (Contraction.mergeMap_terminal_injective D.u D.v D.uv_ne T (Or.inr hv))
  intro A hA hne hfull
  obtain ⟨s, hs⟩ := hactive A hA hne hfull
  refine ⟨s, Contraction.strict_is_minimum G c s hs, ?_⟩
  exact (Contraction.fiber_constant_merge_iff D.u D.v D.uv_ne s.val).mpr
    (strict_heavy_side D c hab (hc D.light).le s hv hs)

end SixBirdsQGGR.Moves.SeriesReduction
