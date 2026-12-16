import SixBirdsQGGR.Tensors.Q5Graph

/-! Reduction of every actual Q5 graph cut to four bulk assignments. The
strict hypotheses concern the original three nonflat real capacities. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Q5.Graph

def canonicalBits (l r : Bool) : Fin 5 → Bool := ![l,r,r,r,r]

theorem canonical_terminalCost (A : Finset (Fin 8)) (b : Fin 5 → Bool) (flat : ℝ) :
    terminalCost A (canonicalBits (b 0) (b 1)) flat=terminalCost A b flat := by
  simp [terminalCost,canonicalBits]

theorem canonical_actualCost (A : Finset (Fin 8)) (l r : Bool) (h : Fin 3 → ℝ) (flat : ℝ) :
    actualCost A (canonicalBits l r) h flat=
      terminalCost A (canonicalBits l r) flat+(if l≠r then ∑ e,h e else 0) := by
  rw [actualCost_decomposition]
  simp only [canonicalBits,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.tail_cons,Matrix.head_cons,path_canonical]
  by_cases hl : l=r <;> simp [hl,pathCost,Fin.sum_univ_succ] <;> ring

theorem canonical_cost_le (A : Finset (Fin 8)) (b : Fin 5 → Bool) (h : Fin 3 → ℝ) (flat : ℝ)
    (hp : ∀ e,0<h e) (hf : ∀ e,h e<flat) :
    actualCost A (canonicalBits (b 0) (b 1)) h flat≤actualCost A b h flat := by
  have h0 := path_lower (h 0) flat (hp 0) (hf 0) (b 0) (b 1) (b 2)
  have h1 := path_lower (h 1) flat (hp 1) (hf 1) (b 0) (b 1) (b 3)
  have h2 := path_lower (h 2) flat (hp 2) (hf 2) (b 0) (b 1) (b 4)
  rw [canonical_actualCost,canonical_terminalCost,actualCost_decomposition]
  by_cases he : b 0=b 1 <;> simp [he,Fin.sum_univ_succ] at * <;> linarith

theorem bits_eq_canonical_iff (b : Fin 5 → Bool) :
    b=canonicalBits (b 0) (b 1) ↔ b 2=b 1 ∧ b 3=b 1 ∧ b 4=b 1 := by
  constructor
  · intro hb
    have h2 := congrFun hb 2
    have h3 := congrFun hb 3
    have h4 := congrFun hb 4
    simpa [canonicalBits] using And.intro h2 (And.intro h3 h4)
  · rintro ⟨h2,h3,h4⟩
    funext i
    fin_cases i <;> simp [canonicalBits,h2,h3,h4]

theorem canonical_cost_lt_of_ne (A : Finset (Fin 8)) (b : Fin 5 → Bool)
    (h : Fin 3 → ℝ) (flat : ℝ) (hp : ∀ e,0<h e) (hf : ∀ e,h e<flat)
    (hb : b≠canonicalBits (b 0) (b 1)) :
    actualCost A (canonicalBits (b 0) (b 1)) h flat<actualCost A b h flat := by
  have h0 := path_lower (h 0) flat (hp 0) (hf 0) (b 0) (b 1) (b 2)
  have h1 := path_lower (h 1) flat (hp 1) (hf 1) (b 0) (b 1) (b 3)
  have h2 := path_lower (h 2) flat (hp 2) (hf 2) (b 0) (b 1) (b 4)
  have hs : (if b 0≠b 1 then h 0 else 0)+(if b 0≠b 1 then h 1 else 0)+
      (if b 0≠b 1 then h 2 else 0)<
      pathCost (h 0) flat (b 0) (b 1) (b 2)+pathCost (h 1) flat (b 0) (b 1) (b 3)+
        pathCost (h 2) flat (b 0) (b 1) (b 4) := by
    by_cases h2b : b 2=b 1
    · by_cases h3b : b 3=b 1
      · have h4b : b 4≠b 1 := fun he => hb ((bits_eq_canonical_iff b).mpr ⟨h2b,h3b,he⟩)
        have ht := path_wrong_strict (h 2) flat (hp 2) (hf 2) (b 0) (b 1) (b 4) h4b
        linarith
      · have ht := path_wrong_strict (h 1) flat (hp 1) (hf 1) (b 0) (b 1) (b 3) h3b
        linarith
    · have ht := path_wrong_strict (h 0) flat (hp 0) (hf 0) (b 0) (b 1) (b 2) h2b
      linarith
  rw [canonical_actualCost,canonical_terminalCost,actualCost_decomposition]
  by_cases he : b 0=b 1 <;> simp [he,Fin.sum_univ_succ] at hs ⊢ <;> linarith

theorem canonical_cost_eq_iff (A : Finset (Fin 8)) (b : Fin 5 → Bool)
    (h : Fin 3 → ℝ) (flat : ℝ) (hp : ∀ e,0<h e) (hf : ∀ e,h e<flat) :
    actualCost A (canonicalBits (b 0) (b 1)) h flat=actualCost A b h flat ↔
      b=canonicalBits (b 0) (b 1) := by
  constructor
  · intro he
    by_contra hb
    exact (ne_of_lt (canonical_cost_lt_of_ne A b h flat hp hf hb)) he
  · intro hb
    rw [← hb]

theorem four_cost_minCut (A : Finset (Fin 8)) (h : Fin 3 → ℝ) (flat : ℝ)
    (hp : ∀ e,0<h e) (hf : ∀ e,h e<flat) :
    CutGraph.minCut graph terminals (region A) (capacity h flat)=
      min (min (actualCost A (canonicalBits false false) h flat)
        (actualCost A (canonicalBits false true) h flat))
        (min (actualCost A (canonicalBits true false) h flat)
          (actualCost A (canonicalBits true true) h flat)) := by
  apply le_antisymm
  · have hu (l r : Bool) := CutGraph.minCut_le graph terminals (region A) (capacity h flat)
      (cutOfBits A (canonicalBits l r))
    exact le_min (le_min (hu false false) (hu false true)) (le_min (hu true false) (hu true true))
  · apply (CutGraph.le_minCut_iff graph terminals (region A) (capacity h flat) _).mpr
    intro s
    obtain ⟨b,rfl⟩ := all_cuts_covered A s
    have hl := canonical_cost_le A b h flat hp hf
    apply le_trans _ hl
    cases h0 : b 0 <;> cases h1 : b 1
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)

end SixBirdsQGGR.Q5.Graph
