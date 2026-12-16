import SixBirdsQGGR.Replica.SoftMin.Gap
import SixBirdsQGGR.Cuts.Edges

/-! Return to the actual full finite boundary-compatible graph cut carrier.
Loops contribute zero; parallel edges retain their labels. Every declared
vertex cut is counted, including equal-cost and repeated-incidence cuts. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Replica.GraphSoftMin
open Real FiniteSoftMin
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

def cost (G : CutGraph.Graph V E) (T A : Finset V) (c : E → ℝ)
    (s : CutGraph.Cut T A) : ℝ := ∑ e : CutGraph.Edges G T A s,c e.val

def partition (G : CutGraph.Graph V E) (T A : Finset V) (c : E → ℝ) (ε : ℝ) : ℝ :=
  ∑ s : CutGraph.Cut T A,exp (-cost G T A c s/ε)

def freeEnergy (G : CutGraph.Graph V E) (T A : Finset V) (c : E → ℝ) (ε : ℝ) : ℝ :=
  -ε*log (partition G T A c ε)

theorem cost_incidence_return (G : CutGraph.Graph V E) (T A : Finset V) (c : E → ℝ)
    (s : CutGraph.Cut T A) : cost G T A c s=FiniteCuts.cost (CutGraph.incidence G T A s) c :=
  CutGraph.sum_edges G T A s c

theorem minimum_graph_return (G : CutGraph.Graph V E) (T A : Finset V) (c : E → ℝ) :
    FiniteSoftMin.minimum (cost G T A c)=CutGraph.minCut G T A c := by
  unfold FiniteSoftMin.minimum CutGraph.minCut FiniteCuts.value
  congr 1
  funext s
  exact cost_incidence_return G T A c s

theorem cost_nonnegative (G : CutGraph.Graph V E) (T A : Finset V) (c : E → ℝ)
    (hc : ∀ e,0 ≤ c e) (s : CutGraph.Cut T A) : 0 ≤ cost G T A c s :=
  Finset.sum_nonneg (fun e _ => hc e.val)

theorem minimum_nonnegative (G : CutGraph.Graph V E) (T A : Finset V) (c : E → ℝ)
    (hc : ∀ e,0 ≤ c e) : 0 ≤ CutGraph.minCut G T A c := by
  rw [← minimum_graph_return]
  exact Finset.le_inf' _ _ (fun s _ => cost_nonnegative G T A c hc s)

theorem partition_return (G : CutGraph.Graph V E) (T A : Finset V) (c : E → ℝ) (ε : ℝ) :
    partition G T A c ε=FiniteSoftMin.partition (cost G T A c) ε := rfl

theorem free_energy_return (G : CutGraph.Graph V E) (T A : Finset V) (c : E → ℝ) (ε : ℝ) :
    freeEnergy G T A c ε=FiniteSoftMin.freeEnergy (cost G T A c) ε := rfl

theorem graph_sandwich (G : CutGraph.Graph V E) (T A : Finset V) (c : E → ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    CutGraph.minCut G T A c-ε*log (Fintype.card (CutGraph.Cut T A)) ≤ freeEnergy G T A c ε ∧
    freeEnergy G T A c ε ≤ CutGraph.minCut G T A c := by
  simpa only [minimum_graph_return,free_energy_return] using global_sandwich (cost G T A c) ε hε

theorem graph_unique_gap (G : CutGraph.Graph V E) (T A : Finset V) (c : E → ℝ)
    (ε : ℝ) (hε : 0 < ε) (s : CutGraph.Cut T A) (hN : 1 < Fintype.card (CutGraph.Cut T A))
    (hu : ∀ t,t ≠ s → cost G T A c s < cost G T A c t) :
    0 < gap (cost G T A c) s hN ∧
    0 ≤ CutGraph.minCut G T A c-freeEnergy G T A c ε ∧
    CutGraph.minCut G T A c-freeEnergy G T A c ε ≤
      ε*log (1+((Fintype.card (CutGraph.Cut T A) : ℝ)-1)*exp (-gap (cost G T A c) s hN/ε)) ∧
    CutGraph.minCut G T A c-freeEnergy G T A c ε ≤
      ε*((Fintype.card (CutGraph.Cut T A) : ℝ)-1)*exp (-gap (cost G T A c) s hN/ε) := by
  have h := unique_minimum_gap_bounds (cost G T A c) ε hε s hN hu
  simpa only [deficit,minimum_graph_return,free_energy_return] using h.2

/-- Exact enumeration, chosen from the independently defined full cut carrier,
not a supplied assumption that a catalog happens to contain every cut. -/
def enumeration (T A : Finset V) : CutGraph.Cut T A ≃ Fin (Fintype.card (CutGraph.Cut T A)) :=
  Fintype.equivFin _

theorem enumerate_partition (G : CutGraph.Graph V E) (T A : Finset V) (c : E → ℝ) (ε : ℝ) :
    (∑ j : Fin (Fintype.card (CutGraph.Cut T A)),
      exp (-cost G T A c ((enumeration T A).symm j)/ε))=partition G T A c ε :=
  (enumeration T A).symm.sum_comp (fun s => exp (-cost G T A c s/ε))

theorem full_boundary_cardinality (A : Finset V) : Fintype.card (CutGraph.Cut Finset.univ A)=1 := by
  letI : Subsingleton (CutGraph.Cut Finset.univ A) := ⟨by
    intro s t
    apply Subtype.ext
    funext v
    exact (s.property v (Finset.mem_univ v)).trans (t.property v (Finset.mem_univ v)).symm⟩
  letI : Unique (CutGraph.Cut Finset.univ A) :=
    { default := Classical.arbitrary _
      uniq := fun s => Subsingleton.elim _ _ }
  exact Fintype.card_unique

theorem graph_singleton_exact (G : CutGraph.Graph V E) (A : Finset V) (c : E → ℝ)
    (ε : ℝ) (hε : 0 < ε) : freeEnergy G Finset.univ A c ε=CutGraph.minCut G Finset.univ A c := by
  simpa only [free_energy_return,minimum_graph_return] using
    singleton_exact_of_card (cost G Finset.univ A c) ε hε (full_boundary_cardinality A)

theorem zero_capacity_tie (G : CutGraph.Graph V E) (T A : Finset V) (ε : ℝ) (hε : 0 < ε) :
    CutGraph.minCut G T A (fun _ => 0)=0 ∧
    freeEnergy G T A (fun _ => 0) ε= -ε*log (Fintype.card (CutGraph.Cut T A)) := by
  have hc : cost G T A (fun _ => 0)=(fun _ => 0) := by funext s;simp [cost]
  constructor
  · rw [← minimum_graph_return,hc,constant_minimum]
  · rw [free_energy_return,hc,all_tied_exact _ _ hε]
    ring

end SixBirdsQGGR.Replica.GraphSoftMin
