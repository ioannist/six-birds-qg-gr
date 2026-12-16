import SixBirdsQGGR.Entropy.RationalLogBounds
import Mathlib.Algebra.BigOperators.Field

/-! Actual real logarithms from checked positive integer products. Factors
need not be prime. The arithmetic identities, rather than a factorization
algorithm, are the certificate inputs. Finite weighted coefficient collection
then preserves the original logarithmic readout exactly. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.LogCertificate
variable {ι α : Type*} [Fintype ι] [Fintype α]

theorem log_nat_factorization (p e : ι → ℕ) (hp : ∀ i,0 < p i) (n : ℕ)
    (hn : (∏ i,(p i)^(e i))=n) :
    Real.log (n:ℝ)=∑ i,(e i:ℝ)*Real.log (p i:ℝ) := by
  rw [← hn]
  push_cast
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (by exact_mod_cast (Nat.ne_of_gt (hp i))))]
  simp only [Real.log_pow]

theorem log_quotient_factorization (p en ed : ι → ℕ) (hp : ∀ i,0 < p i) (n d : ℕ)
    (hn : (∏ i,(p i)^(en i))=n) (hd : (∏ i,(p i)^(ed i))=d) :
    Real.log ((n:ℝ)/(d:ℝ))=
      ∑ i,(((en i:ℤ)-(ed i:ℤ):ℤ):ℝ)*Real.log (p i:ℝ) := by
  have hnp : 0 < n := by rw [← hn]; exact Finset.prod_pos (fun i _ => pow_pos (hp i) _)
  have hdp : 0 < d := by rw [← hd]; exact Finset.prod_pos (fun i _ => pow_pos (hp i) _)
  rw [Real.log_div (by exact_mod_cast (Nat.ne_of_gt hnp)) (by exact_mod_cast (Nat.ne_of_gt hdp)),
    log_nat_factorization p en hp n hn,log_nat_factorization p ed hp d hd,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

theorem weighted_log_form (w : α → ℝ) (e : α → ι → ℝ) (l : ι → ℝ) :
    -(∑ a,w a*(∑ i,e a i*l i))=∑ i,(-∑ a,w a*e a i)*l i := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [neg_mul,Finset.sum_mul,mul_assoc]

theorem integer_coefficient_div (w e : α → ℤ) (d : ℝ) :
    (-∑ a,(w a:ℝ)/d*(e a:ℝ))=(((-∑ a,w a*e a):ℤ):ℝ)/d := by
  push_cast
  simp only [div_mul_eq_mul_div,Finset.sum_div,neg_div]

theorem weighted_integer_log_form (w : α → ℤ) (e : α → ι → ℤ) (l : ι → ℝ) (d : ℝ) :
    -(∑ a,(w a:ℝ)/d*(∑ i,(e a i:ℝ)*l i))=
      ∑ i,((((-∑ a,w a*e a i):ℤ):ℝ)/d)*l i := by
  rw [weighted_log_form]
  apply Finset.sum_congr rfl
  intro i _
  rw [integer_coefficient_div]

end SixBirdsQGGR.LogCertificate
