import SixBirdsQGGR.Replica.Normalization.Basic

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Replica.Normalization
open Real PositiveGluing FiniteSoftMin
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- Optional sharper error when BOTH actual full cut families have supplied
strict minimizers. Each gap is the actual attained competitor gap. -/
theorem normalized_gap_two_sided (G : CutGraph.Graph V E) (T A : Finset V) (c : E→ℝ)
    (q : ℝ) (hq : 1<q) (sA : CutGraph.Cut T A) (s₀ : CutGraph.Cut T ∅)
    (hNA : 1<Fintype.card (CutGraph.Cut T A)) (hN₀ : 1<Fintype.card (CutGraph.Cut T ∅))
    (huA : ∀ t,t≠sA→GraphSoftMin.cost G T A c sA<GraphSoftMin.cost G T A c t)
    (hu₀ : ∀ t,t≠s₀→GraphSoftMin.cost G T ∅ c s₀<GraphSoftMin.cost G T ∅ c t) :
    -((log q)⁻¹*log (1+((Fintype.card (CutGraph.Cut T A) : ℝ)-1)*
      exp (-gap (GraphSoftMin.cost G T A c) sA hNA/(log q)⁻¹))) ≤
      normalizedPartition G T A c q-(CutGraph.minCut G T A c-CutGraph.minCut G T ∅ c) ∧
    normalizedPartition G T A c q-(CutGraph.minCut G T A c-CutGraph.minCut G T ∅ c) ≤
      (log q)⁻¹*log (1+((Fintype.card (CutGraph.Cut T ∅) : ℝ)-1)*
        exp (-gap (GraphSoftMin.cost G T ∅ c) s₀ hN₀/(log q)⁻¹)) := by
  have hA := GraphSoftMin.graph_unique_gap G T A c (log q)⁻¹
    (inv_pos.mpr (log_pos hq)) sA hNA huA
  have h₀ := GraphSoftMin.graph_unique_gap G T ∅ c (log q)⁻¹
    (inv_pos.mpr (log_pos hq)) s₀ hN₀ hu₀
  rw [← graph_freeQ_native] at hA h₀
  rw [normalized_difference]
  constructor <;> linarith [hA.2.1,hA.2.2.1,h₀.2.1,h₀.2.2.1]

end SixBirdsQGGR.Replica.Normalization
