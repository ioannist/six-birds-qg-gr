import SixBirdsQGGR.Cuts.NormalizedRatio
import Mathlib.Data.Fintype.BigOperators

/-! Owning T8 source staged from an accepted private proof epoch.
Only imports and this historical-preparation comment changed. This qualified
module still requires its own compilation, exported-axiom and production checks.
Exact source ancestry is recorded in archived-development-record
-/
noncomputable section
open scoped BigOperators

namespace SixBirdsQGGR.CutPartition.DanglingControl

/-- Vertices B0,B1,I; edges B0--B1 and B0--I. -/
def graph : CutGraph.Graph (Fin 3) (Fin 2) where
  source := ![0, 0]
  target := ![1, 2]

def terminals : Finset (Fin 3) := {0, 1}
def weights (b : ℕ) : Fin 2 → ℕ := ![1, b]

def assign (A : Finset (Fin 3)) (leaf : Bool) : CutGraph.Cut terminals A :=
  ⟨![decide ((0 : Fin 3) ∈ A), decide ((1 : Fin 3) ∈ A), leaf], by
    intro v hv
    have hv' : v = 0 ∨ v = 1 := by
      simpa only [terminals, Finset.mem_insert, Finset.mem_singleton] using hv
    rcases hv' with rfl | rfl <;> rfl⟩

/-- Exhaustive legal assignments, including both choices of the free leaf. -/
def leafEquiv (A : Finset (Fin 3)) : Bool ≃ CutGraph.Cut terminals A where
  toFun := assign A
  invFun s := s.val 2
  left_inv _ := rfl
  right_inv s := by
    apply Subtype.ext
    funext i
    fin_cases i
    · simpa [assign] using (s.property 0 (by simp [terminals])).symm
    · simpa [assign] using (s.property 1 (by simp [terminals])).symm
    · rfl

def baseExponent (A : Finset (Fin 3)) : ℕ :=
  if decide ((0 : Fin 3) ∈ A) = decide ((1 : Fin 3) ∈ A) then 0 else 1

theorem exponent_assign (A : Finset (Fin 3)) (b : ℕ) (leaf : Bool) :
    exponent graph terminals A (weights b) (assign A leaf) =
      baseExponent A + if decide ((0 : Fin 3) ∈ A) = leaf then 0 else b := by
  simp [exponent, graph, weights, assign, baseExponent, Fin.sum_univ_succ]

/-- The common dangling factor is DERIVED from the two actual assignments. -/
theorem polynomial_factor (A : Finset (Fin 3)) (b : ℕ) :
    polynomial graph terminals A (weights b) =
      Polynomial.monomial (baseExponent A) 1 * (1 + Polynomial.monomial b 1) := by
  classical
  calc
    polynomial graph terminals A (weights b) =
      ∑ leaf : Bool, Polynomial.monomial
        (exponent graph terminals A (weights b) (assign A leaf)) 1 :=
      ((leafEquiv A).sum_comp _).symm
    _ = Polynomial.monomial (baseExponent A) 1 *
        (1 + Polynomial.monomial b 1) := by
      simp only [exponent_assign, Fintype.sum_bool]
      by_cases h0 : (0 : Fin 3) ∈ A <;>
        simp [h0, mul_add, Polynomial.monomial_mul_monomial, add_comm]

theorem empty_polynomial (b : ℕ) :
    polynomial graph terminals ∅ (weights b) = 1 + Polynomial.monomial b 1 := by
  rw [polynomial_factor]
  simp [baseExponent]

/-- Actual normalized fraction-field readout after cancelling a proved
nonzero common polynomial factor, not raw-polynomial equality. -/
theorem normalized_value (A : Finset (Fin 3)) (b : ℕ) :
    Ratio.normalized graph terminals A (weights b) =
      Ratio.embedding (Polynomial.monomial (baseExponent A) 1) := by
  have hden := Ratio.empty_denominator_ne_zero graph terminals (weights b)
  rw [empty_polynomial] at hden
  unfold Ratio.normalized
  rw [polynomial_factor A b, empty_polynomial, map_mul]
  exact mul_div_cancel_right₀ _ hden

theorem normalized_two_three_coincide (A : Finset (Fin 3)) :
    Ratio.normalized graph terminals A (weights 2) =
      Ratio.normalized graph terminals A (weights 3) := by
  rw [normalized_value, normalized_value]

/-- Raw polynomials differ for EVERY boundary region despite all normalized
ratios agreeing. The witness coefficient is baseExponent+2. -/
theorem raw_two_three_split (A : Finset (Fin 3)) :
    polynomial graph terminals A (weights 2) ≠ polynomial graph terminals A (weights 3) := by
  have hbase : baseExponent A = 0 ∨ baseExponent A = 1 := by
    unfold baseExponent
    split_ifs <;> simp
  intro he
  have hc := congrArg (fun P : Polynomial ℕ => P.coeff (baseExponent A + 2)) he
  rcases hbase with hb | hb <;>
    norm_num [polynomial_factor, hb, mul_add, Polynomial.monomial_mul_monomial,
      Polynomial.coeff_monomial] at hc

theorem capacities_positive :
    (∀ e, 0 < weights 2 e) ∧ (∀ e, 0 < weights 3 e) := by
  constructor <;> intro e <;> fin_cases e <;> norm_num [weights]

end SixBirdsQGGR.CutPartition.DanglingControl
