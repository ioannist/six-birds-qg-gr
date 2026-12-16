import SixBirdsQGGR.Tensors.Q5CutTies

/-! The two original bridge masks have unique mixed bulk minima. This closes
the exceptions needed to identify the complete 68-mask assignment-tie set. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Q5.Graph
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem leftBridge_minimizing_iff (b : Fin 5 → Bool) (h : Fin 3 → ℝ) (flat : ℝ)
    (hp : ∀ e,0 < h e) (hf : ∀ e,h e < flat) :
    actualCost leftBridge b h flat=CutGraph.minCut graph terminals (region leftBridge) (capacity h flat) ↔
      b=canonicalBits true false := by
  have hf0 : 0 < flat := (hp 0).trans (hf 0)
  have hH : ∑ e,h e < 4*flat := by
    have hs : ∑ e,h e=h 0+(h 1+h 2) := by simp [Fin.sum_univ_succ]
    rw [hs]
    linarith [hf 0,hf 1,hf 2]
  constructor
  · intro he
    have hb := minimizing_bits_canonical leftBridge b h flat hp hf he
    rw [(bridge_minCut h flat hp hf).1] at he
    cases h0 : b 0 <;> cases h1 : b 1
    all_goals
      first
      | simpa [h0,h1] using hb
      | exfalso
        rw [hb,h0,h1,canonical_cost_counts] at he
        norm_num [leftBridge,leftCount,rightCount] at he
        linarith
  · intro hb
    rw [hb,(bridge_minCut h flat hp hf).1,canonical_cost_counts]
    norm_num [leftBridge,leftCount,rightCount]

theorem rightBridge_minimizing_iff (b : Fin 5 → Bool) (h : Fin 3 → ℝ) (flat : ℝ)
    (hp : ∀ e,0 < h e) (hf : ∀ e,h e < flat) :
    actualCost rightBridge b h flat=CutGraph.minCut graph terminals (region rightBridge) (capacity h flat) ↔
      b=canonicalBits false true := by
  have hf0 : 0 < flat := (hp 0).trans (hf 0)
  have hH : ∑ e,h e < 4*flat := by
    have hs : ∑ e,h e=h 0+(h 1+h 2) := by simp [Fin.sum_univ_succ]
    rw [hs]
    linarith [hf 0,hf 1,hf 2]
  constructor
  · intro he
    have hb := minimizing_bits_canonical rightBridge b h flat hp hf he
    rw [(bridge_minCut h flat hp hf).2] at he
    cases h0 : b 0 <;> cases h1 : b 1
    all_goals
      first
      | simpa [h0,h1] using hb
      | exfalso
        rw [hb,h0,h1,canonical_cost_counts] at he
        norm_num [rightBridge,leftCount,rightCount] at he
        linarith
  · intro hb
    rw [hb,(bridge_minCut h flat hp hf).2,canonical_cost_counts]
    norm_num [rightBridge,leftCount,rightCount]

theorem two_minima_iff_tiedMask (A : Finset (Fin 8)) (h : Fin 3 → ℝ) (flat : ℝ)
    (hp : ∀ e,0 < h e) (hf : ∀ e,h e < flat) (hH : 2*flat < ∑ e,h e) :
    (∃ b c : Fin 5 → Bool,b≠c ∧
      actualCost A b h flat=CutGraph.minCut graph terminals (region A) (capacity h flat) ∧
      actualCost A c h flat=CutGraph.minCut graph terminals (region A) (capacity h flat)) ↔ A∈tiedMasks := by
  by_cases hL : A=leftBridge
  · subst A
    simp only [leftBridge_minimizing_iff _ h flat hp hf]
    simp [tiedMasks]
  · by_cases hR : A=rightBridge
    · subst A
      simp only [rightBridge_minimizing_iff _ h flat hp hf]
      simp [tiedMasks]
    · rw [nonbridge_two_minima_iff A hL hR h flat hp hf hH]
      simp [tiedMasks,hL,hR]

theorem actual_tied_region_count (h : Fin 3 → ℝ) (flat : ℝ)
    (hp : ∀ e,0 < h e) (hf : ∀ e,h e < flat) (hH : 2*flat < ∑ e,h e) :
    (Finset.univ.filter (fun A : Finset (Fin 8) => ∃ b c : Fin 5 → Bool,b≠c ∧
      actualCost A b h flat=CutGraph.minCut graph terminals (region A) (capacity h flat) ∧
      actualCost A c h flat=CutGraph.minCut graph terminals (region A) (capacity h flat))).card=68 := by
  have he : Finset.univ.filter (fun A : Finset (Fin 8) => ∃ b c : Fin 5 → Bool,b≠c ∧
      actualCost A b h flat=CutGraph.minCut graph terminals (region A) (capacity h flat) ∧
      actualCost A c h flat=CutGraph.minCut graph terminals (region A) (capacity h flat))=tiedMasks := by
    ext A
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,two_minima_iff_tiedMask A h flat hp hf hH]
  rw [he,tiedMasks_card]

end SixBirdsQGGR.Q5.Graph
