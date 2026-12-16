import SixBirdsQGGR.Tensors.Q5CutClassification

/-! Exact minimizing assignments of the actual graph and all 68 nonbridge
ties. Assignment multiplicity is retained even when grouped capacities agree. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Q5.Graph
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem minimizing_bits_canonical (A : Finset (Fin 8)) (b : Fin 5 → Bool)
    (h : Fin 3 → ℝ) (flat : ℝ) (hp : ∀ e,0 < h e) (hf : ∀ e,h e < flat)
    (he : actualCost A b h flat=CutGraph.minCut graph terminals (region A) (capacity h flat)) :
    b=canonicalBits (b 0) (b 1) := by
  have hl := canonical_cost_le A b h flat hp hf
  have hu := CutGraph.minCut_le graph terminals (region A) (capacity h flat)
    (cutOfBits A (canonicalBits (b 0) (b 1)))
  change CutGraph.minCut graph terminals (region A) (capacity h flat) ≤
    actualCost A (canonicalBits (b 0) (b 1)) h flat at hu
  exact (canonical_cost_eq_iff A b h flat hp hf).mp (by linarith)

theorem false_minimizes_iff (A : Finset (Fin 8)) (hL : A≠leftBridge) (hR : A≠rightBridge)
    (h : Fin 3 → ℝ) (flat : ℝ) (hp : ∀ e,0 < h e) (hf : ∀ e,h e < flat)
    (hH : 2*flat < ∑ e,h e) :
    actualCost A (canonicalBits false false) h flat=
      CutGraph.minCut graph terminals (region A) (capacity h flat) ↔ A.card ≤ 4 := by
  have hf0 : 0 < flat := (hp 0).trans (hf 0)
  rw [nonbridge_minCut A hL hR h flat hp hf hH,false_false_cost,boundary_size_min_cost A flat hf0.le,
    eq_comm,min_eq_left_iff]
  constructor
  · intro he
    have hr : (A.card : ℝ) ≤ 4 := by nlinarith
    exact_mod_cast hr
  · intro hc
    have hr : (A.card : ℝ) ≤ 4 := by exact_mod_cast hc
    nlinarith

theorem true_minimizes_iff (A : Finset (Fin 8)) (hL : A≠leftBridge) (hR : A≠rightBridge)
    (h : Fin 3 → ℝ) (flat : ℝ) (hp : ∀ e,0 < h e) (hf : ∀ e,h e < flat)
    (hH : 2*flat < ∑ e,h e) :
    actualCost A (canonicalBits true true) h flat=
      CutGraph.minCut graph terminals (region A) (capacity h flat) ↔ 4 ≤ A.card := by
  have hf0 : 0 < flat := (hp 0).trans (hf 0)
  rw [nonbridge_minCut A hL hR h flat hp hf hH,true_true_cost,boundary_size_min_cost A flat hf0.le,
    eq_comm,min_eq_right_iff]
  constructor
  · intro he
    have hr : (4 : ℝ) ≤ A.card := by nlinarith
    exact_mod_cast hr
  · intro hc
    have hr : (4 : ℝ) ≤ A.card := by exact_mod_cast hc
    nlinarith

theorem nonbridge_minimizing_iff (A : Finset (Fin 8)) (hL : A≠leftBridge) (hR : A≠rightBridge)
    (b : Fin 5 → Bool) (h : Fin 3 → ℝ) (flat : ℝ) (hp : ∀ e,0 < h e) (hf : ∀ e,h e < flat)
    (hH : 2*flat < ∑ e,h e) :
    actualCost A b h flat=CutGraph.minCut graph terminals (region A) (capacity h flat) ↔
      (b=canonicalBits false false ∧ A.card ≤ 4) ∨ (b=canonicalBits true true ∧ 4 ≤ A.card) := by
  constructor
  · intro he
    have hb := minimizing_bits_canonical A b h flat hp hf he
    have hf0 : 0 ≤ flat := (hp 0).le.trans (hf 0).le
    cases h0 : b 0 <;> cases h1 : b 1
    · have hb' : b=canonicalBits false false := by simpa [h0,h1] using hb
      exact Or.inl ⟨hb',(false_minimizes_iff A hL hR h flat hp hf hH).mp (hb' ▸ he)⟩
    · have hb' : b=canonicalBits false true := by simpa [h0,h1] using hb
      have ht := nonbridge_mixed_cost_strict A hL hR h flat hf0 hH false true (by decide)
      rw [hb',nonbridge_minCut A hL hR h flat hp hf hH] at he
      exact False.elim ((ne_of_lt ht) he.symm)
    · have hb' : b=canonicalBits true false := by simpa [h0,h1] using hb
      have ht := nonbridge_mixed_cost_strict A hL hR h flat hf0 hH true false (by decide)
      rw [hb',nonbridge_minCut A hL hR h flat hp hf hH] at he
      exact False.elim ((ne_of_lt ht) he.symm)
    · have hb' : b=canonicalBits true true := by simpa [h0,h1] using hb
      exact Or.inr ⟨hb',(true_minimizes_iff A hL hR h flat hp hf hH).mp (hb' ▸ he)⟩
  · rintro (⟨rfl,hc⟩ | ⟨rfl,hc⟩)
    · exact (false_minimizes_iff A hL hR h flat hp hf hH).mpr hc
    · exact (true_minimizes_iff A hL hR h flat hp hf hH).mpr hc

def tiedMasks : Finset (Finset (Fin 8)) :=
  Finset.univ.filter (fun A => A.card=4 ∧ A≠leftBridge ∧ A≠rightBridge)

theorem tiedMasks_card : tiedMasks.card=68 := by decide

theorem canonical_constants_ne : canonicalBits false false≠canonicalBits true true := by
  intro he
  have h0 := congrFun he 0
  simp [canonicalBits] at h0

theorem nonbridge_two_minima_iff (A : Finset (Fin 8)) (hL : A≠leftBridge) (hR : A≠rightBridge)
    (h : Fin 3 → ℝ) (flat : ℝ) (hp : ∀ e,0 < h e) (hf : ∀ e,h e < flat)
    (hH : 2*flat < ∑ e,h e) :
    (∃ b c : Fin 5 → Bool,b≠c ∧
      actualCost A b h flat=CutGraph.minCut graph terminals (region A) (capacity h flat) ∧
      actualCost A c h flat=CutGraph.minCut graph terminals (region A) (capacity h flat)) ↔ A.card=4 := by
  constructor
  · rintro ⟨b,c,hbc,hb,hc⟩
    rw [nonbridge_minimizing_iff A hL hR b h flat hp hf hH] at hb
    rw [nonbridge_minimizing_iff A hL hR c h flat hp hf hH] at hc
    rcases hb with hb | hb <;> rcases hc with hc | hc
    · exact False.elim (hbc (hb.1.trans hc.1.symm))
    · omega
    · omega
    · exact False.elim (hbc (hb.1.trans hc.1.symm))
  · intro hc
    exact ⟨canonicalBits false false,canonicalBits true true,canonical_constants_ne,
      (false_minimizes_iff A hL hR h flat hp hf hH).mpr hc.le,
      (true_minimizes_iff A hL hR h flat hp hf hH).mpr hc.ge⟩

end SixBirdsQGGR.Q5.Graph
