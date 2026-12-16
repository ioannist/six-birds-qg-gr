import SixBirdsQGGR.Cuts.Chambers

/-! All terminal-compatible vertex bipartitions of a finite undirected
capacitated multigraph. Edge orientation only names endpoints; loops contribute
zero and parallel edges retain their separate capacities. -/

noncomputable section
open scoped BigOperators

namespace SixBirdsQGGR.CutGraph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

structure Graph (V E : Type*) where
  source : E → V
  target : E → V

/-- The boundary and region are declared vertex sets. For the usual terminal
interpretation take `A ⊆ T`; every compatible bipartition is retained. -/
def Cut (T A : Finset V) := {s : V → Bool // ∀ v ∈ T, s v=decide (v∈A)}

instance (T A : Finset V) : Fintype (Cut T A) := by
  classical
  unfold Cut
  infer_instance
instance (T A : Finset V) : Nonempty (Cut T A) :=
  ⟨⟨fun v => decide (v∈A),by intros; rfl⟩⟩

def incidence (G : Graph V E) (T A : Finset V) (s : Cut T A) (e : E) : ℝ :=
  if s.val (G.source e)≠s.val (G.target e) then 1 else 0

theorem incidence_binary (G : Graph V E) (T A : Finset V) (s : Cut T A) (e : E) :
    incidence G T A s e=0 ∨ incidence G T A s e=1 := by
  unfold incidence
  split_ifs <;> simp

def minCut (G : Graph V E) (T A : Finset V) (c : E → ℝ) : ℝ :=
  FiniteCuts.value (incidence G T A) c

theorem minCut_le (G : Graph V E) (T A : Finset V) (c : E → ℝ) (s : Cut T A) :
    minCut G T A c ≤ ∑ e, if s.val (G.source e)≠s.val (G.target e) then c e else 0 := by
  have h : minCut G T A c ≤ FiniteCuts.cost (incidence G T A s) c :=
    Finset.inf'_le _ (Finset.mem_univ s)
  simpa [incidence] using h

/-- Exact graph min-cut semantics, in both directions and over every legal cut. -/
theorem le_minCut_iff (G : Graph V E) (T A : Finset V) (c : E → ℝ) (r : ℝ) :
    r ≤ minCut G T A c ↔ ∀ s : Cut T A,
      r ≤ ∑ e, if s.val (G.source e)≠s.val (G.target e) then c e else 0 := by
  change r ≤ Finset.univ.inf' Finset.univ_nonempty _ ↔ _
  rw [Finset.le_inf'_iff]
  simp [incidence,FiniteCuts.cost_apply]

/-- A usual vertex subset with exactly the prescribed terminal intersection
constructs an actual member of the full cut carrier. -/
def ofVertexSet (T A S : Finset V) (hS : S∩T=A) : Cut T A :=
  ⟨fun v => decide (v∈S), by
    intro v hv
    have he : v∈S ↔ v∈A := by
      rw [← hS,Finset.mem_inter]
      exact ⟨fun h => ⟨h,hv⟩,fun h => h.1⟩
    simp only [he]⟩

def vertexSet (T A : Finset V) (s : Cut T A) : Finset V :=
  Finset.univ.filter (fun v => s.val v=true)

theorem vertexSet_boundary (T A : Finset V) (hA : A⊆T) (s : Cut T A) :
    vertexSet T A s ∩ T=A := by
  ext v
  by_cases hv : v∈T
  · simp [vertexSet,hv,s.property v hv]
  · have ha : v∉A := fun h => hv (hA h)
    simp [hv,ha]

theorem ofVertexSet_vertexSet (T A : Finset V) (hA : A⊆T) (s : Cut T A) :
    ofVertexSet T A (vertexSet T A s) (vertexSet_boundary T A hA s)=s := by
  apply Subtype.ext
  funext v
  simp [ofVertexSet,vertexSet]

theorem vertexSet_ofVertexSet (T A S : Finset V) (hS : S∩T=A) :
    vertexSet T A (ofVertexSet T A S hS)=S := by
  ext v
  simp [vertexSet,ofVertexSet]

end SixBirdsQGGR.CutGraph
