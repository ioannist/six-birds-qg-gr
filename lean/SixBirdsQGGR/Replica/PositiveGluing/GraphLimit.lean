import SixBirdsQGGR.Replica.PositiveGluing.Tropical

noncomputable section
open scoped BigOperators
open Filter Topology
namespace SixBirdsQGGR.Replica.PositiveGluing
open Real FiniteSoftMin
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

def partitionQ (G : CutGraph.Graph V E) (T A : Finset V) (c : E→ℝ) (q : ℝ) : ℝ :=
  boundary G T (fun e => exp (-c e*log q)) (fun v => decide (v.val∈A))
def graphFreeQ (G : CutGraph.Graph V E) (T A : Finset V) (c : E→ℝ) (q : ℝ) : ℝ :=
  -log (partitionQ G T A c q)/log q

theorem partitionQ_positive (G : CutGraph.Graph V E) (T A : Finset V) (c : E→ℝ) (q : ℝ) :
    0<partitionQ G T A c q := boundary_pos G T _ (fun e => exp_pos _) _

theorem partitionQ_native (G : CutGraph.Graph V E) (T A : Finset V) (c : E→ℝ) (q : ℝ) :
    partitionQ G T A c q=GraphSoftMin.partition G T A c (log q)⁻¹ := by
  unfold partitionQ
  simpa [div_eq_mul_inv] using boundary_native_return G T A c (log q)⁻¹

theorem partitionQ_cut_sum (G : CutGraph.Graph V E) (T A : Finset V) (c : E→ℝ)
    (q : ℝ) (hq : 1<q) : partitionQ G T A c q=
      ∑ s : CutGraph.Cut T A,q^(-GraphSoftMin.cost G T A c s) := by
  rw [partitionQ_native,GraphSoftMin.partition]
  apply Finset.sum_congr rfl
  intro s _
  rw [rpow_def_of_pos (lt_trans zero_lt_one hq)]
  congr 1
  simp [div_eq_mul_inv,mul_comm]

theorem graph_freeQ_native (G : CutGraph.Graph V E) (T A : Finset V) (c : E→ℝ) (q : ℝ) :
    graphFreeQ G T A c q=GraphSoftMin.freeEnergy G T A c (log q)⁻¹ := by
  rw [graphFreeQ,partitionQ_native]
  unfold GraphSoftMin.freeEnergy
  ring

theorem graph_q_error (G : CutGraph.Graph V E) (T A : Finset V) (c : E→ℝ)
    (q : ℝ) (hq : 1<q) :
    |graphFreeQ G T A c q-CutGraph.minCut G T A c|≤
      log (Fintype.card (CutGraph.Cut T A))/log q := by
  have h := finite_q_error (GraphSoftMin.cost G T A c) q hq
  rw [freeQ_temperature,GraphSoftMin.minimum_graph_return] at h
  simpa only [graph_freeQ_native,GraphSoftMin.free_energy_return] using h

theorem graph_q_limit (G : CutGraph.Graph V E) (T A : Finset V) (c : E→ℝ) :
    Tendsto (graphFreeQ G T A c) atTop (𝓝 (CutGraph.minCut G T A c)) := by
  have h := valuation_limit (GraphSoftMin.cost G T A c)
  rw [GraphSoftMin.minimum_graph_return] at h
  convert h using 1
  funext q
  rw [graph_freeQ_native,freeQ_temperature]
  rfl

def regionOfMask (T : Finset V) (b : T→Bool) : Finset V :=
  Finset.univ.filter (fun v => assemble T b (fun _ => false) v=true)

theorem region_mask (T : Finset V) (b : T→Bool) :
    (fun v : T => decide (v.val∈regionOfMask T b))=b := by
  funext v
  cases hb : b v <;> simp [regionOfMask,assemble,v.property,hb]

theorem all_mask_limit (G : CutGraph.Graph V E) (T : Finset V) (b : T→Bool) (c : E→ℝ) :
    Tendsto (fun q : ℝ => -log (boundary G T (fun e => exp (-c e*log q)) b)/log q)
      atTop (𝓝 (CutGraph.minCut G T (regionOfMask T b) c)) := by
  have h := graph_q_limit G T (regionOfMask T b) c
  change Tendsto (fun q : ℝ => -log (partitionQ G T (regionOfMask T b) c q)/log q)
    atTop (𝓝 (CutGraph.minCut G T (regionOfMask T b) c)) at h
  simpa only [partitionQ,region_mask] using h

/-- The all-zero spin assignment is an actual empty-region extension. This is
a hard-minimum fact, not a moment identity or a ratio-level gluing theorem. -/
theorem empty_region_minimum (G : CutGraph.Graph V E) (T : Finset V) (c : E→ℝ)
    (hc : ∀ e,0≤c e) : CutGraph.minCut G T ∅ c=0 := by
  let s : CutGraph.Cut T (∅ : Finset V) := ⟨fun _ => false,by intros; simp⟩
  apply le_antisymm
  · simpa [s] using CutGraph.minCut_le G T ∅ c s
  · exact GraphSoftMin.minimum_nonnegative G T ∅ c hc
end SixBirdsQGGR.Replica.PositiveGluing
