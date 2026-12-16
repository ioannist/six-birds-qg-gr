import SixBirdsQGGR.Cuts.Graph

/-! P305 SOURCE ONLY. Canonical simple edges on the SAME finite vertex carrier.
Each present unordered nonloop endpoint pair occurs once. Its real capacity is
an actual sum of every old occurrence in both orientations. No preservation
claim is an input field. The arbitrary-real cost law does not delete nonpositive
sums. For positive old capacities every target sum is positive, so the Python
make_graph positive-sum filter is inactive. Node coverage under a strict legal
minimum addresses Graph.nodes dropping isolated nonterminal vertices.
No compiler, axioms audit or original T7.GENERATORS completion is claimed. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Moves.CanonicalEdges
open CutGraph

section Ordered
variable {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E]

/-- Orientation-free sorted endpoint key; a loop has a diagonal key. -/
def key (G : CutGraph.Graph V E) (e : E) : V × V :=
  (min (G.source e) (G.target e), max (G.source e) (G.target e))

/-- Actual present, sorted, nonloop pairs, rather than retained old labels. -/
def Edge (G : CutGraph.Graph V E) :=
  {p : V × V // p.1 < p.2 ∧ ∃ e : E, key G e = p}

instance edgeFintype (G : CutGraph.Graph V E) : Fintype (Edge G) := by
  classical
  unfold Edge
  infer_instance

def graph (G : CutGraph.Graph V E) : CutGraph.Graph V (Edge G) where
  source p := p.val.1
  target p := p.val.2

/-- All old occurrences in this fiber, including reversed orientations. -/
def capacity (G : CutGraph.Graph V E) (c : E → ℝ) (p : Edge G) : ℝ :=
  ∑ e, if key G e = p.val then c e else 0

def edgeOf (G : CutGraph.Graph V E) (e : E) (he : G.source e ≠ G.target e) : Edge G :=
  ⟨key G e, (min_lt_max.mpr he), ⟨e, rfl⟩⟩

theorem key_endpoints (G : CutGraph.Graph V E) (e : E) :
    ((key G e).1 = G.source e ∧ (key G e).2 = G.target e) ∨
    ((key G e).1 = G.target e ∧ (key G e).2 = G.source e) := by
  rcases le_total (G.source e) (G.target e) with h | h
  · exact Or.inl ⟨min_eq_left h, max_eq_right h⟩
  · exact Or.inr ⟨min_eq_right h, max_eq_left h⟩

theorem key_reverse (u v : V) : (min u v, max u v) = (min v u, max v u) := by
  simp only [min_comm, max_comm]

theorem key_strict_iff (G : CutGraph.Graph V E) (e : E) :
    (key G e).1 < (key G e).2 ↔ G.source e ≠ G.target e := min_lt_max

theorem graph_no_loops (G : CutGraph.Graph V E) (p : Edge G) :
    (graph G).source p ≠ (graph G).target p := ne_of_lt p.property.1

theorem graph_pair_injective (G : CutGraph.Graph V E) :
    Function.Injective (fun p : Edge G => ((graph G).source p, (graph G).target p)) := by
  intro p q h
  exact Subtype.ext h

theorem fiber_nonempty (G : CutGraph.Graph V E) (p : Edge G) :
    ∃ e : E, key G e = p.val := p.property.2

theorem loop_key_ne (G : CutGraph.Graph V E) (e : E)
    (he : G.source e = G.target e) (p : Edge G) : key G e ≠ p.val := by
  intro h
  have hd : (key G e).1 = (key G e).2 := by simp [key, he]
  have hp : p.val.1 = p.val.2 := by simpa only [h] using hd
  exact (ne_of_lt p.property.1) hp

/-- Strict positivity is derived from an actual nonempty occurrence fiber. -/
theorem capacity_pos (G : CutGraph.Graph V E) (c : E → ℝ)
    (hc : ∀ e, 0 < c e) (p : Edge G) : 0 < capacity G c p := by
  classical
  unfold capacity
  apply Finset.sum_pos'
  · intro e _
    split_ifs
    · exact (hc e).le
    · exact le_rfl
  · obtain ⟨e, he⟩ := fiber_nonempty G p
    refine ⟨e, Finset.mem_univ e, ?_⟩
    simpa [he] using hc e

/-- Literal positive-sum filtering performed after grouping in make_graph. -/
def positivePairs (G : CutGraph.Graph V E) (c : E → ℝ) : Finset (Edge G) := by
  classical
  exact Finset.univ.filter (fun p => 0 < capacity G c p)

theorem positivePairs_eq_univ (G : CutGraph.Graph V E) (c : E → ℝ)
    (hc : ∀ e, 0 < c e) : positivePairs G c = Finset.univ := by
  classical
  ext p
  simp only [positivePairs, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact capacity_pos G c hc p

/-- Literal assignment cost; all assignments are allowed at this stage. -/
def cutCost (G : CutGraph.Graph V E) (c : E → ℝ) (s : V → Bool) : ℝ :=
  ∑ e, if s (G.source e) ≠ s (G.target e) then c e else 0

theorem key_cost (G : CutGraph.Graph V E) (e : E) (s : V → Bool) (r : ℝ) :
    (if s (key G e).1 ≠ s (key G e).2 then r else 0) =
      if s (G.source e) ≠ s (G.target e) then r else 0 := by
  rcases key_endpoints G e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    simp only [ne_comm]

/-- Each old occurrence contributes to exactly one canonical edge, or is a loop
and contributes zero. This is a derived finite reindexing identity. -/
theorem occurrence_cost (G : CutGraph.Graph V E) (c : E → ℝ) (s : V → Bool) (e : E) :
    (∑ p : Edge G, if s p.val.1 ≠ s p.val.2 then
      (if key G e = p.val then c e else 0) else 0) =
      if s (G.source e) ≠ s (G.target e) then c e else 0 := by
  classical
  by_cases he : G.source e = G.target e
  · have hz : (∑ p : Edge G, if s p.val.1 ≠ s p.val.2 then
        (if key G e = p.val then c e else 0) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      simp only [if_neg (loop_key_ne G e he p), ite_self]
    rw [hz]
    simp [he]
  · let p : Edge G := edgeOf G e he
    calc
      (∑ q : Edge G, if s q.val.1 ≠ s q.val.2 then
          (if key G e = q.val then c e else 0) else 0) =
          (if s p.val.1 ≠ s p.val.2 then
            (if key G e = p.val then c e else 0) else 0) := by
        apply Fintype.sum_eq_single p
        intro q hq
        have hk : key G e ≠ q.val := by
          intro h
          apply hq
          apply Subtype.ext
          exact h.symm
        simp only [if_neg hk, ite_self]
      _ = if s (G.source e) ≠ s (G.target e) then c e else 0 := by
        simpa [p, edgeOf] using key_cost G e s (c e)

/-- Main return: exact real cost equality for EVERY assignment on the same V.
No capacity-sign, terminal, active-minimum or preservation premise is used. -/
theorem cutCost_eq (G : CutGraph.Graph V E) (c : E → ℝ) (s : V → Bool) :
    cutCost (graph G) (capacity G c) s = cutCost G c s := by
  classical
  unfold cutCost graph capacity
  calc
    (∑ p : Edge G, if s p.val.1 ≠ s p.val.2 then
        (∑ e, if key G e = p.val then c e else 0) else 0) =
        ∑ p : Edge G, ∑ e : E, if s p.val.1 ≠ s p.val.2 then
          (if key G e = p.val then c e else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : s p.val.1 ≠ s p.val.2 <;> simp [h]
    _ = ∑ e : E, ∑ p : Edge G, if s p.val.1 ≠ s p.val.2 then
          (if key G e = p.val then c e else 0) else 0 := Finset.sum_comm
    _ = ∑ e : E, if s (G.source e) ≠ s (G.target e) then c e else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      exact occurrence_cost G c s e

theorem actual_cost (G : CutGraph.Graph V E) (c : E → ℝ)
    (T A : Finset V) (s : Cut T A) :
    FiniteCuts.cost (incidence G T A s) c = cutCost G c s.val := by
  classical
  simp only [FiniteCuts.cost_apply, incidence, cutCost, ite_mul, one_mul, zero_mul]

theorem compatible_cost_eq (G : CutGraph.Graph V E) (c : E → ℝ)
    (T A : Finset V) (s : Cut T A) :
    FiniteCuts.cost (incidence (graph G) T A s) (capacity G c) =
      FiniteCuts.cost (incidence G T A s) c := by
  rw [actual_cost, actual_cost, cutCost_eq]

/-- Actual CutGraph minimum, including empty/full T and A, all signed real c. -/
theorem minCut_eq (G : CutGraph.Graph V E) (c : E → ℝ) (T A : Finset V) :
    minCut (graph G) T A (capacity G c) = minCut G T A c := by
  classical
  unfold CutGraph.minCut FiniteCuts.value
  apply congrArg (fun f : Cut T A → ℝ => Finset.univ.inf' Finset.univ_nonempty f)
  funext s
  exact compatible_cost_eq G c T A s

def IsMinimum (G : CutGraph.Graph V E) (c : E → ℝ) {T A : Finset V} (s : Cut T A) : Prop :=
  ∀ t : Cut T A, cutCost G c s.val ≤ cutCost G c t.val

def IsStrictMinimum (G : CutGraph.Graph V E) (c : E → ℝ)
    {T A : Finset V} (s : Cut T A) : Prop :=
  ∀ t : Cut T A, t ≠ s → cutCost G c s.val < cutCost G c t.val

def IsUniqueMinimum (G : CutGraph.Graph V E) (c : E → ℝ)
    {T A : Finset V} (s : Cut T A) : Prop :=
  IsMinimum G c s ∧ ∀ t : Cut T A, cutCost G c t.val = cutCost G c s.val → t = s

theorem minimum_iff (G : CutGraph.Graph V E) (c : E → ℝ)
    {T A : Finset V} (s : Cut T A) :
    IsMinimum (graph G) (capacity G c) s ↔ IsMinimum G c s := by
  unfold IsMinimum
  simp only [cutCost_eq]

theorem strict_minimum_iff (G : CutGraph.Graph V E) (c : E → ℝ)
    {T A : Finset V} (s : Cut T A) :
    IsStrictMinimum (graph G) (capacity G c) s ↔ IsStrictMinimum G c s := by
  unfold IsStrictMinimum
  simp only [cutCost_eq]

theorem unique_minimum_iff (G : CutGraph.Graph V E) (c : E → ℝ)
    {T A : Finset V} (s : Cut T A) :
    IsUniqueMinimum (graph G) (capacity G c) s ↔ IsUniqueMinimum G c s := by
  unfold IsUniqueMinimum
  rw [minimum_iff]
  simp only [cutCost_eq]

theorem strict_minimum_chamber (G : CutGraph.Graph V E) (c : E → ℝ)
    {T A : Finset V} (s : Cut T A) :
    c ∈ FiniteCuts.chamber (incidence G T A) s ↔ IsStrictMinimum G c s := by
  unfold FiniteCuts.chamber IsStrictMinimum
  simp only [Set.mem_setOf_eq, actual_cost]

theorem chamber_iff (G : CutGraph.Graph V E) (c : E → ℝ)
    {T A : Finset V} (s : Cut T A) :
    capacity G c ∈ FiniteCuts.chamber (incidence (graph G) T A) s ↔
      c ∈ FiniteCuts.chamber (incidence G T A) s := by
  rw [strict_minimum_chamber, strict_minimum_chamber, strict_minimum_iff]

/-- All regions are retained; there is no proper-region-only restriction. -/
theorem complete_fingerprint (G : CutGraph.Graph V E) (c : E → ℝ) (T : Finset V) :
    (fun A : Finset V => minCut (graph G) T A (capacity G c)) =
      fun A : Finset V => minCut G T A c := by
  funext A
  exact minCut_eq G c T A

/-- A nonterminal bit may be flipped without changing any terminal condition. -/
def flipCut {T A : Finset V} (s : Cut T A) (v : V) (hv : v ∉ T) : Cut T A :=
  ⟨fun w => if w = v then !(s.val w) else s.val w, by
    intro w hw
    have h : w ≠ v := by intro h; subst w; exact hv hw
    simp only [if_neg h]
    exact s.property w hw⟩

theorem flipCut_ne {T A : Finset V} (s : Cut T A) (v : V) (hv : v ∉ T) :
    flipCut s v hv ≠ s := by
  intro h
  have he := congrArg (fun t : Cut T A => t.val v) h
  cases hb : s.val v <;> simp [flipCut, hb] at he

theorem isolated_flip_cost (G : CutGraph.Graph V E) (c : E → ℝ)
    {T A : Finset V} (s : Cut T A) (v : V) (hv : v ∉ T)
    (hn : ∀ e, G.source e ≠ G.target e → G.source e ≠ v ∧ G.target e ≠ v) :
    cutCost G c (flipCut s v hv).val = cutCost G c s.val := by
  classical
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : G.source e = G.target e
  · simp [he]
  · obtain ⟨h1, h2⟩ := hn e he
    simp only [flipCut, if_neg h1, if_neg h2]

/-- PRIMARY's constructive vertex-carrier return: a strict legal minimizer
excludes every isolated nonterminal, even if that vertex has loops. -/
theorem strict_vertex_coverage (G : CutGraph.Graph V E) (c : E → ℝ)
    {T A : Finset V} (s : Cut T A) (hs : IsStrictMinimum G c s) (v : V) :
    v ∈ T ∨ ∃ e : E, G.source e ≠ G.target e ∧ (G.source e = v ∨ G.target e = v) := by
  classical
  by_cases hv : v ∈ T
  · exact Or.inl hv
  · right
    by_contra h
    have hn : ∀ e, G.source e ≠ G.target e → G.source e ≠ v ∧ G.target e ≠ v := by
      intro e he
      exact ⟨fun h1 => h ⟨e, he, Or.inl h1⟩, fun h2 => h ⟨e, he, Or.inr h2⟩⟩
    have hlt := hs (flipCut s v hv) (flipCut_ne s v hv)
    rw [isolated_flip_cost G c s v hv hn] at hlt
    exact (lt_irrefl _) hlt

theorem nonloop_incident_iff (G : CutGraph.Graph V E) (v : V) :
    (∃ e : E, G.source e ≠ G.target e ∧ (G.source e = v ∨ G.target e = v)) ↔
      ∃ p : Edge G, (graph G).source p = v ∨ (graph G).target p = v := by
  constructor
  · rintro ⟨e, he, hv⟩
    refine ⟨edgeOf G e he, ?_⟩
    change (key G e).1 = v ∨ (key G e).2 = v
    rcases key_endpoints G e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa only [h1, h2] using hv
    · simpa only [h1, h2, or_comm] using hv
  · rintro ⟨p, hv⟩
    obtain ⟨e, he⟩ := p.property.2
    have hn : G.source e ≠ G.target e := (key_strict_iff G e).mp (by rw [he]; exact p.property.1)
    refine ⟨e, hn, ?_⟩
    change p.val.1 = v ∨ p.val.2 = v at hv
    rw [← he] at hv
    rcases key_endpoints G e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa only [h1, h2] using hv
    · simpa only [h1, h2, or_comm] using hv

/-- Semantic counterpart of Python Graph.nodes: boundary vertices plus endpoints
of present canonical nonloop edges. The order of its list is irrelevant here. -/
def programNodes (G : CutGraph.Graph V E) (T : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => v ∈ T ∨
    ∃ p : Edge G, (graph G).source p = v ∨ (graph G).target p = v)

theorem programNodes_eq_univ_of_strict (G : CutGraph.Graph V E) (c : E → ℝ)
    {T A : Finset V} (s : Cut T A) (hs : IsStrictMinimum G c s) :
    programNodes G T = Finset.univ := by
  classical
  ext v
  simp only [programNodes, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases strict_vertex_coverage G c s hs v with hv | hv
  · exact Or.inl hv
  · exact Or.inr ((nonloop_incident_iff G v).mp hv)

/-- Positive-capacity Python filtering and its node reconstruction are both
inactive under derived positivity and one actual strict legal minimizer. -/
theorem positive_program_return (G : CutGraph.Graph V E) (c : E → ℝ)
    (hc : ∀ e, 0 < c e) {T A : Finset V} (s : Cut T A)
    (hs : IsStrictMinimum G c s) :
    (∀ p : Edge G, 0 < capacity G c p) ∧ programNodes G T = Finset.univ ∧
      IsStrictMinimum (graph G) (capacity G c) s ∧
      (∀ B : Finset V, minCut (graph G) T B (capacity G c) = minCut G T B c) := by
  exact ⟨capacity_pos G c hc, programNodes_eq_univ_of_strict G c s hs,
    (strict_minimum_iff G c s).mpr hs, fun B => minCut_eq G c T B⟩
end Ordered

/-- Every finite vertex type can be ordered explicitly; no order is assumed
from external graph data and the empty vertex type is included. -/
def finiteOrder (V : Type*) [Fintype V] : LinearOrder V :=
  LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective

theorem minCut_eq_finite_order {V E : Type*} [Fintype V] [Fintype E]
    (G : CutGraph.Graph V E) (c : E → ℝ) (T A : Finset V) :
    letI : LinearOrder V := finiteOrder V
    minCut (graph G) T A (capacity G c) = minCut G T A c := by
  letI : LinearOrder V := finiteOrder V
  exact minCut_eq G c T A

section Fixture
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

def fixtureGraph : CutGraph.Graph (Fin 2) (Fin 3) where
  source := ![0, 0, 1]
  target := ![0, 1, 0]

def fixtureCapacity : Fin 3 → ℝ := ![3, 2, 1]

def fixtureEdge : Edge fixtureGraph :=
  ⟨(0, 1), by decide, ⟨1, by norm_num [key, fixtureGraph]⟩⟩

theorem fixture_capacity_positive : ∀ e, 0 < fixtureCapacity e := by
  intro e
  fin_cases e <;> norm_num [fixtureCapacity]

theorem fixture_edge_unique (p : Edge fixtureGraph) : p = fixtureEdge := by
  obtain ⟨e, he⟩ := p.property.2
  fin_cases e
  · have hp := p.property.1
    rw [← he] at hp
    norm_num [key, fixtureGraph] at hp
  · apply Subtype.ext
    norm_num [key, fixtureGraph, fixtureEdge] at he ⊢
    exact he.symm
  · apply Subtype.ext
    norm_num [key, fixtureGraph, fixtureEdge] at he ⊢
    exact he.symm

def fixtureEdgeEquiv : Edge fixtureGraph ≃ Fin 1 where
  toFun _ := 0
  invFun _ := fixtureEdge
  left_inv p := (fixture_edge_unique p).symm
  right_inv i := by fin_cases i; rfl

theorem fixture_counts : Fintype.card (Fin 3) = 3 ∧ Fintype.card (Edge fixtureGraph) = 1 := by
  refine ⟨Fintype.card_fin 3, ?_⟩
  simpa only [Fintype.card_fin] using Fintype.card_congr fixtureEdgeEquiv

theorem fixture_capacity_sum : capacity fixtureGraph fixtureCapacity fixtureEdge = 3 := by
  norm_num [capacity, Fin.sum_univ_succ, fixtureGraph, fixtureCapacity, fixtureEdge, key]

/-- The capacity3 loop vanishes; the two opposite occurrences contribute2+1. -/
theorem fixture_cost (s : Fin 2 → Bool) :
    cutCost (graph fixtureGraph) (capacity fixtureGraph fixtureCapacity) s =
      if s 0 ≠ s 1 then 3 else 0 := by
  rw [cutCost_eq]
  by_cases h : s 0 = s 1
  · norm_num [cutCost, Fin.sum_univ_succ, fixtureGraph, fixtureCapacity, h]
  · norm_num [cutCost, Fin.sum_univ_succ, fixtureGraph, fixtureCapacity, h, Ne.symm h]
end Fixture
end SixBirdsQGGR.Moves.CanonicalEdges
