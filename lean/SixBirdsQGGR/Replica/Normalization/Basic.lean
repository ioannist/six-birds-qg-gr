import SixBirdsQGGR.Replica.Moments

noncomputable section
open scoped BigOperators
open Filter Topology
namespace SixBirdsQGGR.Replica.Normalization
open Real PositiveGluing

/-- Ratio of actual averaged moments, followed by one declared logarithm base. -/
def annealed (q numerator denominator : ℝ) : ℝ := -log (numerator/denominator)/log q

/-- Both moment identities are inputs. The common positive factor can depend
on graph and q; it is never dropped from a single unnormalized moment. -/
theorem conditional_ratio (C P P₀ numerator denominator : ℝ)
    (hC : 0<C) (hP : 0<P) (hP₀ : 0<P₀)
    (hnum : numerator=C*P) (hden : denominator=C*P₀) :
    0<numerator ∧ 0<denominator ∧ numerator/denominator=P/P₀ := by
  subst numerator; subst denominator
  exact ⟨mul_pos hC hP,mul_pos hC hP₀,mul_div_mul_left P P₀ hC.ne'⟩

theorem conditional_annealed (q C P P₀ numerator denominator : ℝ)
    (hq : 1<q) (hC : 0<C) (hP : 0<P) (hP₀ : 0<P₀)
    (hnum : numerator=C*P) (hden : denominator=C*P₀) :
    0<log q ∧ 0<numerator/denominator ∧
    annealed q numerator denominator=(-log P/log q)-(-log P₀/log q) := by
  obtain ⟨hn,hd,hr⟩ := conditional_ratio C P P₀ numerator denominator hC hP hP₀ hnum hden
  refine ⟨log_pos hq,div_pos hn hd,?_⟩
  rw [annealed,hr,log_div hP.ne' hP₀.ne']
  ring

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

def normalizedPartition (G : CutGraph.Graph V E) (T A : Finset V) (c : E→ℝ) (q : ℝ) : ℝ :=
  annealed q (partitionQ G T A c q) (partitionQ G T ∅ c q)

theorem normalized_difference (G : CutGraph.Graph V E) (T A : Finset V) (c : E→ℝ) (q : ℝ) :
    normalizedPartition G T A c q=graphFreeQ G T A c q-graphFreeQ G T ∅ c q := by
  unfold normalizedPartition annealed graphFreeQ
  rw [log_div (partitionQ_positive G T A c q).ne' (partitionQ_positive G T ∅ c q).ne']
  ring

/-- The numerator and denominator sandwiches are applied separately. Their
signs give asymmetric cardinality errors even when the two counts coincide. -/
theorem normalized_two_sided (G : CutGraph.Graph V E) (T A : Finset V) (c : E→ℝ)
    (q : ℝ) (hq : 1<q) :
    -(log (Fintype.card (CutGraph.Cut T A))/log q) ≤
      normalizedPartition G T A c q-(CutGraph.minCut G T A c-CutGraph.minCut G T ∅ c) ∧
    normalizedPartition G T A c q-(CutGraph.minCut G T A c-CutGraph.minCut G T ∅ c) ≤
      log (Fintype.card (CutGraph.Cut T ∅))/log q := by
  have hA := GraphSoftMin.graph_sandwich G T A c (log q)⁻¹ (inv_pos.mpr (log_pos hq))
  have h₀ := GraphSoftMin.graph_sandwich G T ∅ c (log q)⁻¹ (inv_pos.mpr (log_pos hq))
  rw [← graph_freeQ_native] at hA h₀
  rw [normalized_difference]
  simp only [div_eq_mul_inv,mul_comm] at hA h₀ ⊢
  constructor <;> linarith [hA.1,hA.2,h₀.1,h₀.2]

theorem normalized_limit (G : CutGraph.Graph V E) (T A : Finset V) (c : E→ℝ) :
    Tendsto (normalizedPartition G T A c) atTop
      (𝓝 (CutGraph.minCut G T A c-CutGraph.minCut G T ∅ c)) := by
  convert (graph_q_limit G T A c).sub (graph_q_limit G T ∅ c) using 1
  funext q
  exact normalized_difference G T A c q

/-- Only the HARD empty-region minimum is zero. Its finite-q free energy is
retained in normalized_difference and both sides of the error bound. -/
theorem nonnegative_capacity_return (G : CutGraph.Graph V E) (T A : Finset V) (c : E→ℝ)
    (hc : ∀ e,0≤c e) : CutGraph.minCut G T ∅ c=0 ∧
    Tendsto (normalizedPartition G T A c) atTop (𝓝 (CutGraph.minCut G T A c)) := by
  refine ⟨empty_region_minimum G T c hc,?_⟩
  simpa [empty_region_minimum G T c hc] using normalized_limit G T A c

theorem conditional_graph_return (G : CutGraph.Graph V E) (T A : Finset V) (c : E→ℝ)
    (q C numerator denominator : ℝ) (hq : 1<q) (hC : 0<C)
    (hnum : numerator=C*partitionQ G T A c q)
    (hden : denominator=C*partitionQ G T ∅ c q) :
    annealed q numerator denominator=normalizedPartition G T A c q := by
  unfold annealed normalizedPartition
  rw [(conditional_ratio C _ _ _ _ hC (partitionQ_positive G T A c q)
    (partitionQ_positive G T ∅ c q) hnum hden).2.2]
  rfl

end SixBirdsQGGR.Replica.Normalization
