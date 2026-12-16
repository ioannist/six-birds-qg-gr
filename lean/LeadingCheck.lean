import CoefficientReturn

/-! SOURCE ONLY: all-code lower bounds plus leading coefficient one. These
checks include empty/full terminal masks and keep all cost collisions. -/
namespace SixBirdsQGGR.CutPartition.Codes

def checkLeading {t i e : ℕ} (G : GraphCode t i e) (weights : Vector ℕ e)
    (mask : Fin t → Bool) (k : ℕ) : Bool :=
  decide ((∀ r : Fin (2 ^ i), k ≤ costCode G weights mask r) ∧
    coefficientCount G weights mask k = 1)

theorem checkLeading_degree {t i e : ℕ} (G : GraphCode t i e)
    (weights : Vector ℕ e) (mask : Fin t → Bool) (k : ℕ)
    (hc : checkLeading G weights mask k = true) :
    (polynomial G.graph (terminals t i) (region mask) weights.get).natTrailingDegree = k := by
  classical
  have h : (∀ r : Fin (2 ^ i), k ≤ costCode G weights mask r) ∧
      coefficientCount G weights mask k = 1 := of_decide_eq_true hc
  have hp : (polynomial G.graph (terminals t i) (region mask) weights.get).coeff k ≠ 0 := by
    rw [← coefficientCount_return, h.2]
    exact one_ne_zero
  apply le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hp)
  apply Polynomial.le_natTrailingDegree (nonzero G.graph (terminals t i) (region mask) weights.get)
  intro j hj
  rw [← coefficientCount_return]
  unfold coefficientCount
  apply Finset.sum_eq_zero
  intro r _
  exact if_neg (by have hr := h.1 r; omega)

theorem checkLeading_coefficient {t i e : ℕ} (G : GraphCode t i e)
    (weights : Vector ℕ e) (mask : Fin t → Bool) (k : ℕ)
    (hc : checkLeading G weights mask k = true) :
    (polynomial G.graph (terminals t i) (region mask) weights.get).coeff k = 1 := by
  have h : (∀ r : Fin (2 ^ i), k ≤ costCode G weights mask r) ∧
      coefficientCount G weights mask k = 1 := of_decide_eq_true hc
  rw [← coefficientCount_return]
  exact h.2

/-- Exactly one ORIGINAL compatible vertex assignment attains the minimum. -/
theorem checkLeading_unique_card {t i e : ℕ} (G : GraphCode t i e)
    (weights : Vector ℕ e) (mask : Fin t → Bool) (k : ℕ)
    (hc : checkLeading G weights mask k = true) :
    (Finset.univ.filter (fun s : CutGraph.Cut (terminals t i) (region mask) =>
      exponent G.graph (terminals t i) (region mask) weights.get s = k)).card = 1 := by
  classical
  rw [← coefficient_count]
  exact checkLeading_coefficient G weights mask k hc

theorem checkLeading_minCut {t i e : ℕ} (G : GraphCode t i e)
    (weights : Vector ℕ e) (mask : Fin t → Bool) (k L : ℕ) (hL : 0 < L)
    (capacity : Fin e → ℝ) (hs : ∀ a, capacity a = (weights.get a : ℝ) / L)
    (hc : checkLeading G weights mask k = true) :
    CutGraph.minCut G.graph (terminals t i) (region mask) capacity = (k : ℝ) / L := by
  rw [leading_cut_value G.graph (terminals t i) (region mask) capacity L weights.get hL hs,
    checkLeading_degree G weights mask k hc]

end SixBirdsQGGR.CutPartition.Codes
