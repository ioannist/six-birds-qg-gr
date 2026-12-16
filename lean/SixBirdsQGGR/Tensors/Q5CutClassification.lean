import SixBirdsQGGR.Tensors.Q5CutCounts

/-! All-region original graph minima. Three strict edge bounds reduce the
32 cuts to four; the sum bound separates all nonbridge mixed candidates. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Q5.Graph
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def mismatchCount (A : Finset (Fin 8)) (l r : Bool) : ℕ :=
  (if l then 4-leftCount A else leftCount A)+(if r then 4-rightCount A else rightCount A)

def boundarySize (A : Finset (Fin 8)) : ℕ := min A.card (8-A.card)

theorem canonical_cost_mismatch (A : Finset (Fin 8)) (l r : Bool) (h : Fin 3 → ℝ) (flat : ℝ) :
    actualCost A (canonicalBits l r) h flat=
      (mismatchCount A l r : ℝ)*flat+(if l≠r then ∑ e,h e else 0) := by
  rw [canonical_cost_counts]
  rcases counts_le_four A with ⟨ha,hb⟩
  cases l  <;> cases r  <;> simp [mismatchCount,Nat.cast_sub ha,Nat.cast_sub hb]

theorem mismatch_same_counts (A : Finset (Fin 8)) :
    mismatchCount A false false=A.card ∧ mismatchCount A true true=8-A.card := by
  have hc : ∀ A : Finset (Fin 8),
      mismatchCount A false false=A.card ∧ mismatchCount A true true=8-A.card := by decide
  exact hc A

theorem nonbridge_mixed_count_bound (A : Finset (Fin 8)) (hL : A≠leftBridge) (hR : A≠rightBridge) :
    boundarySize A ≤ mismatchCount A false true+2 ∧ boundarySize A ≤ mismatchCount A true false+2 := by
  have hc : ∀ A : Finset (Fin 8),A≠leftBridge → A≠rightBridge →
      boundarySize A ≤ mismatchCount A false true+2 ∧ boundarySize A ≤ mismatchCount A true false+2 := by decide
  exact hc A hL hR

theorem nonbridge_mixed_cost_strict (A : Finset (Fin 8)) (hL : A≠leftBridge) (hR : A≠rightBridge)
    (h : Fin 3 → ℝ) (flat : ℝ) (hf : 0 ≤ flat) (hH : 2*flat < ∑ e,h e)
    (l r : Bool) (hlr : l≠r) :
    (boundarySize A : ℝ)*flat < actualCost A (canonicalBits l r) h flat := by
  have hc : boundarySize A ≤ mismatchCount A l r+2 := by
    have hb := nonbridge_mixed_count_bound A hL hR
    cases l  <;> cases r  <;> simp_all
  have hcr : (boundarySize A : ℝ) ≤ (mismatchCount A l r : ℝ)+2 := by exact_mod_cast hc
  have hm := mul_le_mul_of_nonneg_right hcr hf
  rw [canonical_cost_mismatch,if_pos hlr]
  nlinarith

theorem boundary_size_min_cost (A : Finset (Fin 8)) (flat : ℝ) (hf : 0 ≤ flat) :
    (boundarySize A : ℝ)*flat=min ((A.card : ℝ)*flat) ((8-(A.card : ℝ))*flat) := by
  have hh := counts_le_four A
  have hc : A.card ≤ 8 := by have he := counts_add A; omega
  rw [boundarySize,Nat.cast_min,Nat.cast_sub hc]
  push_cast
  exact min_mul_of_nonneg _ _ hf

theorem nonbridge_minCut (A : Finset (Fin 8)) (hL : A≠leftBridge) (hR : A≠rightBridge)
    (h : Fin 3 → ℝ) (flat : ℝ) (hp : ∀ e,0 < h e) (hf : ∀ e,h e < flat)
    (hH : 2*flat < ∑ e,h e) :
    CutGraph.minCut graph terminals (region A) (capacity h flat)=(boundarySize A : ℝ)*flat := by
  have hf0 : 0 ≤ flat := (hp 0).le.trans (hf 0).le
  have hm := boundary_size_min_cost A flat hf0
  have hft := nonbridge_mixed_cost_strict A hL hR h flat hf0 hH false true (by decide)
  have htf := nonbridge_mixed_cost_strict A hL hR h flat hf0 hH true false (by decide)
  rw [four_cost_minCut A h flat hp hf,false_false_cost,true_true_cost]
  rw [hm] at hft htf ⊢
  apply le_antisymm
  · exact le_min ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _))
  · exact le_min (le_min (min_le_left _ _) hft.le) (le_min htf.le (min_le_right _ _))

theorem bridge_minCut (h : Fin 3 → ℝ) (flat : ℝ) (hp : ∀ e,0 < h e) (hf : ∀ e,h e < flat) :
    CutGraph.minCut graph terminals (region leftBridge) (capacity h flat)=∑ e,h e ∧
      CutGraph.minCut graph terminals (region rightBridge) (capacity h flat)=∑ e,h e := by
  have hf0 : 0 < flat := (hp 0).trans (hf 0)
  have hH : ∑ e,h e < 3*flat := by
    simp [Fin.sum_univ_succ]
    linarith [hf 0,hf 1,hf 2]
  have hHs : h 0+(h 1+h 2) < 3*flat := by simpa [Fin.sum_univ_succ] using hH
  constructor
  all_goals
    rw [four_cost_minCut _ h flat hp hf]
    norm_num [canonical_cost_counts,leftBridge,rightBridge,leftCount,rightCount,Fin.sum_univ_succ]
    simp only [min_def]
    split_ifs <;> linarith

def predictedMinimum (A : Finset (Fin 8)) (h : Fin 3 → ℝ) (flat : ℝ) : ℝ :=
  if A=leftBridge ∨ A=rightBridge then ∑ e,h e else (boundarySize A : ℝ)*flat

theorem all_region_minCut (A : Finset (Fin 8)) (h : Fin 3 → ℝ) (flat : ℝ)
    (hp : ∀ e,0 < h e) (hf : ∀ e,h e < flat) (hH : 2*flat < ∑ e,h e) :
    CutGraph.minCut graph terminals (region A) (capacity h flat)=predictedMinimum A h flat := by
  unfold predictedMinimum
  by_cases hL : A=leftBridge
  · subst A
    rw [if_pos (Or.inl rfl)]
    exact (bridge_minCut h flat hp hf).1
  · by_cases hR : A=rightBridge
    · subst A
      rw [if_pos (Or.inr rfl)]
      exact (bridge_minCut h flat hp hf).2
    · rw [if_neg (not_or.mpr ⟨hL,hR⟩)]
      exact nonbridge_minCut A hL hR h flat hp hf hH

end SixBirdsQGGR.Q5.Graph
