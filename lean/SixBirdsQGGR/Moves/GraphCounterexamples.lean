import SixBirdsQGGR.Cuts.Graph

/-! Concrete T7 counterexamples. Every minimum below is the minimum over the
entire terminal-compatible `CutGraph.Cut` carrier, with real capacities. The
Boolean terminal word parametrizes all four/eight boundary regions. The only
moves represented here are the displayed series and tropical delta-to-Y
endpoints; this file makes no general generator or orbit claim. -/

noncomputable section
open scoped BigOperators

namespace SixBirdsQGGR.Moves.Counterexamples
open CutGraph

def pathGraph : CutGraph.Graph (Fin 3) (Fin 2) :=
  ⟨![0, 2], ![2, 1]⟩
def edgeGraph : CutGraph.Graph (Fin 2) (Fin 1) := ⟨![0], ![1]⟩
def triangleGraph : CutGraph.Graph (Fin 3) (Fin 3) := ⟨![0, 0, 1], ![1, 2, 2]⟩
def starGraph : CutGraph.Graph (Fin 4) (Fin 3) := ⟨![0, 1, 2], ![3, 3, 3]⟩

/-- One primitive rational capacity family supplies both the real cut model
and the rational electrical/cochain models in the companion files. -/
def pathCapacity : Fin 2 → ℚ := ![1, 2]
def edgeCapacity : Fin 1 → ℚ := ![1]
def triangleCapacity : Fin 3 → ℚ := ![1, 1, 1]
def starCapacity : Fin 3 → ℚ := ![2, 2, 2]
def realCapacity {E : Type*} (c : E → ℚ) : E → ℝ := fun e => c e

theorem capacities_positive :
    (∀ e, 0 < pathCapacity e) ∧ (∀ e, 0 < edgeCapacity e) ∧
    (∀ e, 0 < triangleCapacity e) ∧ (∀ e, 0 < starCapacity e) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> fin_cases e <;>
    norm_num [pathCapacity, edgeCapacity, triangleCapacity, starCapacity]

def pathBoundary : Finset (Fin 3) := {0, 1}
def starBoundary : Finset (Fin 4) := {0, 1, 2}
def pathRegion (b : Fin 2 → Bool) : Finset (Fin 3) :=
  pathBoundary.filter (fun v => ![b 0, b 1, false] v = true)
def edgeRegion (b : Fin 2 → Bool) : Finset (Fin 2) :=
  Finset.univ.filter (fun v => b v = true)
def triangleRegion (b : Fin 3 → Bool) : Finset (Fin 3) :=
  Finset.univ.filter (fun v => b v = true)
def starRegion (b : Fin 3 → Bool) : Finset (Fin 4) :=
  starBoundary.filter (fun v => ![b 0, b 1, b 2, false] v = true)

@[simp] theorem decide_bool_eq_true (b : Bool) : decide (b = true) = b := by
  cases b <;> rfl

def pathCut (b : Fin 2 → Bool) : Cut pathBoundary (pathRegion b) :=
  ⟨![b 0, b 1, b 1], by
    intro v hv
    simp only [pathBoundary, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [pathRegion, pathBoundary]⟩
def edgeCut (b : Fin 2 → Bool) : Cut Finset.univ (edgeRegion b) :=
  ⟨b, by intro v _; simp [edgeRegion]⟩
def triangleCut (b : Fin 3 → Bool) : Cut Finset.univ (triangleRegion b) :=
  ⟨b, by intro v _; simp [triangleRegion]⟩
def majority (b : Fin 3 → Bool) : Bool := if b 0 = b 1 then b 0 else b 2
def starCut (b : Fin 3 → Bool) : Cut starBoundary (starRegion b) :=
  ⟨![b 0, b 1, b 2, majority b], by
    intro v hv
    simp only [starBoundary, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [starRegion, starBoundary]⟩

def cutCost {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (G : CutGraph.Graph V E)
    (c : E → ℚ) {T A : Finset V} (s : Cut T A) : ℝ :=
  ∑ e, if s.val (G.source e) ≠ s.val (G.target e) then (c e : ℝ) else 0

def seriesFingerprint (b : Fin 2 → Bool) : ℝ := if b 0 = b 1 then 0 else 1
def deltaFingerprint (b : Fin 3 → Bool) : ℝ :=
  if b 0 = b 1 ∧ b 1 = b 2 then 0 else 2

theorem path_pins (b : Fin 2 → Bool) (s : Cut pathBoundary (pathRegion b)) :
    s.val 0 = b 0 ∧ s.val 1 = b 1 := by
  constructor
  · simpa [pathBoundary, pathRegion] using s.property 0 (by simp [pathBoundary])
  · simpa [pathBoundary, pathRegion] using s.property 1 (by simp [pathBoundary])
theorem star_pins (b : Fin 3 → Bool) (s : Cut starBoundary (starRegion b)) :
    s.val 0 = b 0 ∧ s.val 1 = b 1 ∧ s.val 2 = b 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [starBoundary, starRegion] using s.property 0 (by simp [starBoundary])
  · simpa [starBoundary, starRegion] using s.property 1 (by simp [starBoundary])
  · simpa [starBoundary, starRegion] using s.property 2 (by simp [starBoundary])

theorem edge_cut_unique (b : Fin 2 → Bool) (s : Cut Finset.univ (edgeRegion b)) :
    s = edgeCut b := by
  apply Subtype.ext
  funext v
  simpa [edgeCut, edgeRegion] using s.property v (Finset.mem_univ v)
theorem triangle_cut_unique (b : Fin 3 → Bool)
    (s : Cut Finset.univ (triangleRegion b)) : s = triangleCut b := by
  apply Subtype.ext
  funext v
  simpa [triangleCut, triangleRegion] using s.property v (Finset.mem_univ v)

theorem path_cut_cost (b : Fin 2 → Bool) :
    cutCost pathGraph pathCapacity (pathCut b) = seriesFingerprint b := by
  cases h0 : b 0 <;> cases h1 : b 1 <;>
    norm_num [cutCost, pathGraph, pathCapacity, pathCut, seriesFingerprint,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Fin.sum_univ_succ, h0, h1]
theorem edge_cut_cost (b : Fin 2 → Bool) :
    cutCost edgeGraph edgeCapacity (edgeCut b) = seriesFingerprint b := by
  cases h0 : b 0 <;> cases h1 : b 1 <;>
    norm_num [cutCost, edgeGraph, edgeCapacity, edgeCut, seriesFingerprint,
      Fin.sum_univ_succ, h0, h1]
theorem triangle_cut_cost (b : Fin 3 → Bool) :
    cutCost triangleGraph triangleCapacity (triangleCut b) = deltaFingerprint b := by
  cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
    norm_num [cutCost, triangleGraph, triangleCapacity, triangleCut,
      deltaFingerprint, Fin.sum_univ_succ, h0, h1, h2]
theorem star_cut_cost (b : Fin 3 → Bool) :
    cutCost starGraph starCapacity (starCut b) = deltaFingerprint b := by
  cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
    norm_num [cutCost, starGraph, starCapacity, starCut, majority,
      deltaFingerprint, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ, h0, h1, h2]

theorem path_lower (b : Fin 2 → Bool) (s : Cut pathBoundary (pathRegion b)) :
    seriesFingerprint b ≤ cutCost pathGraph pathCapacity s := by
  obtain ⟨h0, h1⟩ := path_pins b s
  cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases h2 : s.val 2 <;>
    norm_num [cutCost, pathGraph, pathCapacity, seriesFingerprint,
      Fin.sum_univ_succ, h0, h1, h2, hb0, hb1]
theorem star_lower (b : Fin 3 → Bool) (s : Cut starBoundary (starRegion b)) :
    deltaFingerprint b ≤ cutCost starGraph starCapacity s := by
  obtain ⟨h0, h1, h2⟩ := star_pins b s
  cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2 <;>
    cases h3 : s.val 3 <;>
    norm_num [cutCost, starGraph, starCapacity, deltaFingerprint,
      Fin.sum_univ_succ, h0, h1, h2, h3, hb0, hb1, hb2]

theorem path_strict (b : Fin 2 → Bool) (s : Cut pathBoundary (pathRegion b))
    (hne : s ≠ pathCut b) :
    cutCost pathGraph pathCapacity (pathCut b) < cutCost pathGraph pathCapacity s := by
  obtain ⟨h0, h1⟩ := path_pins b s
  have h2 : s.val 2 ≠ b 1 := by
    intro h
    apply hne
    apply Subtype.ext
    funext v
    fin_cases v <;> simp [pathCut, h0, h1, h]
  rw [path_cut_cost]
  cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hs2 : s.val 2 <;>
    simp_all [cutCost, pathGraph, pathCapacity, seriesFingerprint,
      Fin.sum_univ_succ] <;> norm_num
theorem star_strict (b : Fin 3 → Bool) (s : Cut starBoundary (starRegion b))
    (hne : s ≠ starCut b) :
    cutCost starGraph starCapacity (starCut b) < cutCost starGraph starCapacity s := by
  obtain ⟨h0, h1, h2⟩ := star_pins b s
  have h3 : s.val 3 ≠ majority b := by
    intro h
    apply hne
    apply Subtype.ext
    funext v
    fin_cases v <;> simp [starCut, h0, h1, h2, h]
  rw [star_cut_cost]
  cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2 <;>
    cases hs3 : s.val 3 <;>
    simp_all [cutCost, starGraph, starCapacity, deltaFingerprint, majority,
      Fin.sum_univ_succ] <;> norm_num

theorem minimum_of_cost {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : CutGraph.Graph V E) (c : E → ℚ) (T A : Finset V) (r : ℝ) (s : Cut T A)
    (hcost : cutCost G c s = r) (hlower : ∀ t : Cut T A, r ≤ cutCost G c t) :
    minCut G T A (realCapacity c) = r := by
  apply le_antisymm
  · calc
      minCut G T A (realCapacity c) ≤ cutCost G c s := by
        simpa [realCapacity, cutCost] using minCut_le G T A (realCapacity c) s
      _ = r := hcost
  · exact (le_minCut_iff G T A (realCapacity c) r).mpr hlower

theorem path_minCut (b : Fin 2 → Bool) :
    minCut pathGraph pathBoundary (pathRegion b) (realCapacity pathCapacity) =
      seriesFingerprint b :=
  minimum_of_cost _ _ _ _ _ (pathCut b) (path_cut_cost b) (path_lower b)
theorem edge_minCut (b : Fin 2 → Bool) :
    minCut edgeGraph Finset.univ (edgeRegion b) (realCapacity edgeCapacity) =
      seriesFingerprint b := by
  apply minimum_of_cost _ _ _ _ _ (edgeCut b) (edge_cut_cost b)
  intro s
  simpa only [edge_cut_unique b s, edge_cut_cost] using (le_refl (seriesFingerprint b))
theorem triangle_minCut (b : Fin 3 → Bool) :
    minCut triangleGraph Finset.univ (triangleRegion b) (realCapacity triangleCapacity) =
      deltaFingerprint b := by
  apply minimum_of_cost _ _ _ _ _ (triangleCut b) (triangle_cut_cost b)
  intro s
  simpa only [triangle_cut_unique b s, triangle_cut_cost] using (le_refl (deltaFingerprint b))
theorem star_minCut (b : Fin 3 → Bool) :
    minCut starGraph starBoundary (starRegion b) (realCapacity starCapacity) =
      deltaFingerprint b :=
  minimum_of_cost _ _ _ _ _ (starCut b) (star_cut_cost b) (star_lower b)

theorem series_complete_fingerprint (b : Fin 2 → Bool) :
    minCut pathGraph pathBoundary (pathRegion b) (realCapacity pathCapacity) =
    minCut edgeGraph Finset.univ (edgeRegion b) (realCapacity edgeCapacity) := by
  rw [path_minCut, edge_minCut]
theorem deltaY_complete_fingerprint (b : Fin 3 → Bool) :
    minCut triangleGraph Finset.univ (triangleRegion b) (realCapacity triangleCapacity) =
    minCut starGraph starBoundary (starRegion b) (realCapacity starCapacity) := by
  rw [triangle_minCut, star_minCut]

/-- Exact local endpoint laws, with the same primitive data as the cut proofs.
The triangle edge order is 01,02,12 and star spoke order is 0,1,2. -/
def SeriesEndpoint (a : Fin 2 → ℚ) (c : Fin 1 → ℚ) : Prop := c 0 = min (a 0) (a 1)
def TropicalDeltaYEndpoint (a c : Fin 3 → ℚ) : Prop :=
  c 0 = a 0 + a 1 ∧ c 1 = a 0 + a 2 ∧ c 2 = a 1 + a 2
theorem series_endpoint : SeriesEndpoint pathCapacity edgeCapacity := by
  norm_num [SeriesEndpoint, pathCapacity, edgeCapacity]
theorem deltaY_endpoint : TropicalDeltaYEndpoint triangleCapacity starCapacity := by
  change (2 : ℚ) = 1 + 1 ∧ (2 : ℚ) = 1 + 1 ∧ (2 : ℚ) = 1 + 1
  norm_num

/-- Concrete series topology adapter. Vertex 2 is the removed nonterminal;
the boundary order 0,1 is unchanged and no other edges are present. -/
def SeriesMoveAtTwo (G : CutGraph.Graph (Fin 3) (Fin 2)) (H : CutGraph.Graph (Fin 2) (Fin 1))
    (a : Fin 2 → ℚ) (c : Fin 1 → ℚ) : Prop :=
  G.source = ![0, 2] ∧ G.target = ![2, 1] ∧
  H.source = ![0] ∧ H.target = ![1] ∧
  (2 : Fin 3) ∉ pathBoundary ∧
  SeriesEndpoint a c ∧ (∀ e, 0 < a e) ∧ (∀ e, 0 < c e)
/-- Concrete tropical triangle-to-Y topology adapter. Vertex 3 is fresh and
nonterminal, the three old edges are removed, and there are exactly the three
displayed new spokes. The terminal order 0,1,2 is fixed. -/
def TropicalDeltaYMove (G : CutGraph.Graph (Fin 3) (Fin 3)) (H : CutGraph.Graph (Fin 4) (Fin 3))
    (a c : Fin 3 → ℚ) : Prop :=
  G.source = ![0, 0, 1] ∧ G.target = ![1, 2, 2] ∧
  H.source = ![0, 1, 2] ∧ H.target = ![3, 3, 3] ∧
  (3 : Fin 4) ∉ starBoundary ∧
  TropicalDeltaYEndpoint a c ∧ (∀ e, 0 < a e) ∧ (∀ e, 0 < c e)
theorem series_move : SeriesMoveAtTwo pathGraph edgeGraph pathCapacity edgeCapacity := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, series_endpoint,
    capacities_positive.1, capacities_positive.2.1⟩
  simp [pathBoundary]
theorem deltaY_move :
    TropicalDeltaYMove triangleGraph starGraph triangleCapacity starCapacity := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, deltaY_endpoint,
    capacities_positive.2.2.1, capacities_positive.2.2.2⟩
  simp [starBoundary]

theorem real_capacities_positive :
    (∀ e, 0 < realCapacity pathCapacity e) ∧
    (∀ e, 0 < realCapacity edgeCapacity e) ∧
    (∀ e, 0 < realCapacity triangleCapacity e) ∧
    (∀ e, 0 < realCapacity starCapacity e) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> fin_cases e <;>
    norm_num [realCapacity, pathCapacity, edgeCapacity, triangleCapacity, starCapacity]

theorem all_terminal_regions_exhaustive {n : ℕ} (A : Finset (Fin n)) :
    ∃ b : Fin n → Bool, Finset.univ.filter (fun v => b v = true) = A := by
  refine ⟨fun v => decide (v ∈ A), ?_⟩
  ext v
  simp

/-- Region families cover every subset of the declared terminal carriers. -/
theorem path_regions_exhaustive (A : Finset (Fin 3)) (hA : A ⊆ pathBoundary) :
    ∃ b, pathRegion b = A := by
  refine ⟨![decide (0 ∈ A), decide (1 ∈ A)], ?_⟩
  ext v
  fin_cases v <;> simp [pathRegion, pathBoundary]
  have h : (2 : Fin 3) ∉ A := fun hv => by simpa [pathBoundary] using hA hv
  simp [h]
theorem star_regions_exhaustive (A : Finset (Fin 4)) (hA : A ⊆ starBoundary) :
    ∃ b, starRegion b = A := by
  refine ⟨![decide (0 ∈ A), decide (1 ∈ A), decide (2 ∈ A)], ?_⟩
  ext v
  fin_cases v <;> simp [starRegion, starBoundary]
  have h : (3 : Fin 4) ∉ A := fun hv => by simpa [starBoundary] using hA hv
  simp [h]

end SixBirdsQGGR.Moves.Counterexamples
