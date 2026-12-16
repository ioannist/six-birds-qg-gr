import SixBirdsQGGR.Replica.PositiveGluing.Polynomial
import SixBirdsQGGR.Replica.PositiveGluing.Native
import SixBirdsQGGR.Replica.Normalization.Commensurate

/-! Owning T8 source staged from an accepted private proof epoch.
Only imports and this historical-preparation comment changed. This qualified
module still requires its own compilation, exported-axiom and production checks.
Exact source ancestry is recorded in archived-development-record
-/
noncomputable section
open scoped BigOperators

namespace SixBirdsQGGR.CutPartition
open Replica
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- Integer cost on the full terminal-compatible vertex assignment carrier.
Each indexed edge contributes separately; loops have zero contribution. -/
def exponent (G : CutGraph.Graph V E) (T A : Finset V) (n : E → ℕ)
    (s : CutGraph.Cut T A) : ℕ :=
  ∑ e, if s.val (G.source e) = s.val (G.target e) then 0 else n e

def polynomial (G : CutGraph.Graph V E) (T A : Finset V) (n : E → ℕ) :
    Polynomial ℕ :=
  ∑ s : CutGraph.Cut T A, Polynomial.monomial (exponent G T A n s) 1

/-- Complete bijection with the literal vertex-subset formulation S∩T=A.
The usual region premise A⊆T is explicit. -/
def vertexSetsEquiv (T A : Finset V) (hA : A ⊆ T) :
    CutGraph.Cut T A ≃ {S : Finset V // S ∩ T = A} where
  toFun s := ⟨CutGraph.vertexSet T A s, CutGraph.vertexSet_boundary T A hA s⟩
  invFun S := CutGraph.ofVertexSet T A S.val S.property
  left_inv s := CutGraph.ofVertexSet_vertexSet T A hA s
  right_inv S := Subtype.ext (CutGraph.vertexSet_ofVertexSet T A S.val S.property)

theorem assignment_count (T A : Finset V) :
    Fintype.card (CutGraph.Cut T A) = 2 ^ Fintype.card (PositiveGluing.Interior T) := by
  rw [← Fintype.card_congr (PositiveGluing.nativeEquiv T A)]
  simp

theorem coefficient (G : CutGraph.Graph V E) (T A : Finset V) (n : E → ℕ) (k : ℕ) :
    (polynomial G T A n).coeff k =
      ∑ s : CutGraph.Cut T A, if exponent G T A n s = k then 1 else 0 := by
  classical
  simp [polynomial, Polynomial.coeff_monomial]

/-- Equal exponents contribute once per assignment, including collisions. -/
theorem coefficient_count (G : CutGraph.Graph V E) (T A : Finset V) (n : E → ℕ) (k : ℕ) :
    (polynomial G T A n).coeff k =
      (Finset.univ.filter (fun s : CutGraph.Cut T A => exponent G T A n s = k)).card := by
  classical
  rw [coefficient]
  exact (Finset.card_filter (fun s : CutGraph.Cut T A => exponent G T A n s = k) Finset.univ).symm

theorem evaluation_one (G : CutGraph.Graph V E) (T A : Finset V) (n : E → ℕ) :
    (polynomial G T A n).eval 1 = Fintype.card (CutGraph.Cut T A) := by
  simp [polynomial, Polynomial.eval_finset_sum, Polynomial.eval_monomial]

theorem nonzero (G : CutGraph.Graph V E) (T A : Finset V) (n : E → ℕ) :
    polynomial G T A n ≠ 0 := by
  intro h
  have hz := evaluation_one G T A n
  rw [h] at hz
  have hcard : Fintype.card (CutGraph.Cut T A) = 0 := by simpa using hz.symm
  exact (Fintype.card_pos : 0 < Fintype.card (CutGraph.Cut T A)).ne' hcard

/-- The natural coefficient polynomial maps to the already proved real
positive labelled polynomial. This is a cast bridge, not a rational surrogate. -/
theorem map_real (G : CutGraph.Graph V E) (T A : Finset V) (n : E → ℕ) :
    (polynomial G T A n).map (Nat.castRingHom ℝ) =
      PositiveGluing.positivePolynomial (exponent G T A n) := by
  simp [polynomial, Polynomial.map_sum, PositiveGluing.positivePolynomial]

theorem energy_scaled (G : CutGraph.Graph V E) (T A : Finset V)
    (c : E → ℝ) (L : ℕ) (n : E → ℕ) (hc : ∀ e, c e = (n e : ℝ) / L)
    (s : CutGraph.Cut T A) :
    PositiveGluing.energy G c s.val = (exponent G T A n s : ℝ) / L := by
  simp only [PositiveGluing.energy, exponent, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs with h
  · simp
  · exact hc e

theorem cost_scaled (G : CutGraph.Graph V E) (T A : Finset V)
    (c : E → ℝ) (L : ℕ) (n : E → ℕ) (hc : ∀ e, c e = (n e : ℝ) / L)
    (s : CutGraph.Cut T A) :
    GraphSoftMin.cost G T A c s = (exponent G T A n s : ℝ) / L := by
  rw [← PositiveGluing.energy_native]
  exact energy_scaled G T A c L n hc s

/-- Actual evaluation returns to the native analytic partition, with the
common denominator in the exponent variable. All boundary masks are covered. -/
theorem evaluation_native (G : CutGraph.Graph V E) (T A : Finset V)
    (c : E → ℝ) (L : ℕ) (n : E → ℕ) (hc : ∀ e, c e = (n e : ℝ) / L) (ε : ℝ) :
    ((polynomial G T A n).map (Nat.castRingHom ℝ)).eval (Real.exp (-1 / ((L : ℝ) * ε))) =
      GraphSoftMin.partition G T A c ε := by
  rw [map_real, PositiveGluing.polynomial_evaluation]
  simp only [PositiveGluing.evaluate, GraphSoftMin.partition]
  apply Finset.sum_congr rfl
  intro s _
  rw [cost_scaled G T A c L n hc s]
  congr 1
  simp [div_mul_eq_div_div, neg_div]

/-- Two finite nonnegative rational capacity families share one positive
denominator. No comparison of different exponent variables is permitted. -/
theorem pair_common_denominator (left right : E → ℚ)
    (hl : ∀ e, 0 ≤ left e) (hr : ∀ e, 0 ≤ right e) :
    ∃ (L : ℕ) (nl nr : E → ℕ), 0 < L ∧
      (∀ e, (left e : ℝ) = (nl e : ℝ) / L) ∧
      (∀ e, (right e : ℝ) = (nr e : ℝ) / L) := by
  let c : Bool × E → ℚ := fun e => if e.1 then right e.2 else left e.2
  have hc : ∀ e, 0 ≤ c e := by
    intro e
    dsimp [c]
    split_ifs
    · exact hr e.2
    · exact hl e.2
  obtain ⟨L, n, hL, hn⟩ := Normalization.rational_common_denominator c hc
  exact ⟨L, (fun e => n (false, e)), (fun e => n (true, e)), hL,
    (fun e => by simpa [c] using hn (false, e)),
    (fun e => by simpa [c] using hn (true, e))⟩

/-- The actual trailing degree equals the minimum integer cut cost. -/
theorem leading_exponent (G : CutGraph.Graph V E) (T A : Finset V) (n : E → ℕ) :
    (polynomial G T A n).natTrailingDegree =
      Finset.univ.inf' Finset.univ_nonempty (exponent G T A n) := by
  classical
  let m := Finset.univ.inf' Finset.univ_nonempty (exponent G T A n)
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (exponent G T A n)
  change m = exponent G T A n s at hs
  have hm : ∀ t, m ≤ exponent G T A n t := fun t => Finset.inf'_le _ (Finset.mem_univ t)
  have hp : 0 < (polynomial G T A n).coeff m := by
    rw [coefficient]
    apply Finset.sum_pos'
    · intro t _
      split_ifs <;> omega
    · exact ⟨s, Finset.mem_univ _, by simp [← hs]⟩
  apply le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hp.ne')
  apply Polynomial.le_natTrailingDegree (nonzero G T A n)
  intro k hk
  rw [coefficient]
  apply Finset.sum_eq_zero
  intro t _
  have ht := hm t
  exact if_neg (by omega)

/-- After denominator clearing, the leading exponent returns to the original
real cut value. Empty/full regions are included, without a uniqueness premise. -/
theorem leading_cut_value (G : CutGraph.Graph V E) (T A : Finset V)
    (c : E → ℝ) (L : ℕ) (n : E → ℕ) (hL : 0 < L)
    (hc : ∀ e, c e = (n e : ℝ) / L) :
    CutGraph.minCut G T A c = ((polynomial G T A n).natTrailingDegree : ℝ) / L := by
  classical
  rw [leading_exponent]
  let m := Finset.univ.inf' Finset.univ_nonempty (exponent G T A n)
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (exponent G T A n)
  change m = exponent G T A n s at hs
  have hm : ∀ t, m ≤ exponent G T A n t := fun t => Finset.inf'_le _ (Finset.mem_univ t)
  have hmin : ∀ t, GraphSoftMin.cost G T A c s ≤ GraphSoftMin.cost G T A c t := by
    intro t
    rw [cost_scaled G T A c L n hc s, cost_scaled G T A c L n hc t]
    apply div_le_div_of_nonneg_right _ (by exact_mod_cast hL.le)
    exact_mod_cast (hs ▸ hm t : exponent G T A n s ≤ exponent G T A n t)
  rw [← GraphSoftMin.minimum_graph_return,
    FiniteSoftMin.minimum_eq_of_le _ s hmin, cost_scaled G T A c L n hc s]
  exact congrArg (fun k : ℕ => (k : ℝ) / L) hs.symm

/-- Unique minimum implies leading multiplicity one; equality of leading
exponents alone is not used to conclude equality of multiplicities. -/
theorem unique_leading_coefficient (G : CutGraph.Graph V E) (T A : Finset V)
    (n : E → ℕ) (s : CutGraph.Cut T A)
    (hu : ∀ t, t ≠ s → exponent G T A n s < exponent G T A n t) :
    (polynomial G T A n).coeff (exponent G T A n s) = 1 := by
  classical
  rw [coefficient]
  calc
    (∑ t : CutGraph.Cut T A, if exponent G T A n t = exponent G T A n s then 1 else 0) =
        (if exponent G T A n s = exponent G T A n s then 1 else 0) := by
      apply Finset.sum_eq_single s
      · intro t _ hts
        exact if_neg (ne_of_gt (hu t hts))
      · simp
    _ = 1 := by simp

end SixBirdsQGGR.CutPartition
