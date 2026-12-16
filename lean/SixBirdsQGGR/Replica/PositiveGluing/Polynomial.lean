import SixBirdsQGGR.Replica.Valuation

noncomputable section
open scoped BigOperators Polynomial
namespace SixBirdsQGGR.Replica.PositiveGluing
open Real FiniteSoftMin
variable {A : Type*} [Fintype A]

/-- A genuine polynomial, not a tropical definition. Each labelled term has
unit positive coefficient; coincident exponents add with their multiplicity. -/
def positivePolynomial (n : A→ℕ) : Polynomial ℝ := ∑ a,Polynomial.monomial (n a) 1

theorem polynomial_coefficient (n : A→ℕ) (k : ℕ) :
    (positivePolynomial n).coeff k=∑ a,if n a=k then (1 : ℝ) else 0 := by
  simp [positivePolynomial,Polynomial.coeff_monomial]

theorem polynomial_coeff_nonnegative (n : A→ℕ) (k : ℕ) :
    0≤(positivePolynomial n).coeff k := by
  rw [polynomial_coefficient]
  exact Finset.sum_nonneg (fun a _ => by split_ifs <;> norm_num)

theorem polynomial_zero (n : Fin 0→ℕ) : positivePolynomial n=0 := by simp [positivePolynomial]

theorem polynomial_evaluation (n : A→ℕ) (ε : ℝ) :
    (positivePolynomial n).eval (exp (-1/ε))=evaluate (fun a => (n a : ℝ)) ε := by
  simp only [positivePolynomial,Polynomial.eval_finset_sum,Polynomial.eval_monomial,one_mul,evaluate]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem polynomial_trailing_return [Nonempty A] (n : A→ℕ) :
    positivePolynomial n≠0 ∧
    ((positivePolynomial n).natTrailingDegree : ℝ)=minimum (fun a => (n a : ℝ)) := by
  let m := Finset.univ.inf' Finset.univ_nonempty n
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty n
  change m=n a at ha
  have hm : ∀ b,m≤n b := fun b => Finset.inf'_le _ (Finset.mem_univ b)
  have hc : 0<(positivePolynomial n).coeff m := by
    rw [polynomial_coefficient]
    apply Finset.sum_pos'
    · intro b _
      split_ifs <;> norm_num
    · exact ⟨a,Finset.mem_univ _,by simp [← ha]⟩
  have hp : positivePolynomial n≠0 := by
    intro h
    simp [h] at hc
  have ht : (positivePolynomial n).natTrailingDegree=m := by
    apply le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hc.ne')
    apply Polynomial.le_natTrailingDegree hp
    intro k hk
    rw [polynomial_coefficient]
    apply Finset.sum_eq_zero
    intro b _
    have hmB := hm b
    exact if_neg (by omega)
  refine ⟨hp,?_⟩
  rw [ht,minimum_eq_of_le _ a (fun b => by exact_mod_cast ((ha ▸ hm b) : n a≤n b))]
  exact congrArg (fun k : ℕ => (k : ℝ)) ha

/-- The zero expression has the actual polynomial extended valuation +∞. No
ordinary finite valuation or logarithm of this coordinate is used. -/
theorem polynomial_zero_valuation (n : Fin 0→ℕ) :
    (positivePolynomial n).trailingDegree=⊤ := by rw [polynomial_zero]; simp
end SixBirdsQGGR.Replica.PositiveGluing
