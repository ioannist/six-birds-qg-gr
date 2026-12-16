import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
P4112 SOURCE-ONLY CANDIDATE, original I.CERT / T5.Q5.
Arbitrary-degree rational Bernstein guards. The coefficient transform is the
actual `_bernstein_sign` / `_polynomial_box` formula, derived here rather than
supplied as a representation field. Python/SymPy execution is not formalized.
-/
namespace SixBirdsQGGR.BernsteinGuard
open Polynomial
open scoped BigOperators Polynomial

def coefficient (n : ℕ) (p : ℚ[X]) (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (k + 1), p.coeff i * ((k.choose i : ℚ) / (n.choose i : ℚ))

noncomputable def weight (n k : ℕ) (u : ℝ) : ℝ :=
  (n.choose k : ℝ) * u ^ k * (1 - u) ^ (n - k)

noncomputable def realEval (p : ℚ[X]) (t : ℝ) : ℝ :=
  p.eval₂ (algebraMap ℚ ℝ) t

theorem weight_nonneg (n k : ℕ) (u : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) :
    0 ≤ weight n k u := by
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu.1 _))
    (pow_nonneg (sub_nonneg.mpr hu.2) _)

/-- The partition of unity holds for every natural degree, including zero. -/
theorem weights_sum (n : ℕ) (u : ℝ) :
    ∑ k ∈ Finset.range (n + 1), weight n k u = 1 := by
  calc
    _ = (u + (1 - u)) ^ n := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro k _
      unfold weight
      ring
    _ = 1 := by simp

/-- Cancel the nonzero binomial denominator. The choose-product identity is
the exact finite combinatorial reason for the source's coefficient ratio. -/
theorem ratio_weight_shift (n i j : ℕ) (hi : i ≤ n) (u : ℝ) :
    ((i + j).choose i : ℝ) / (n.choose i : ℝ) * weight n (i + j) u =
      u ^ i * weight (n - i) j u := by
  have hd : (n.choose i : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hi).ne'
  have hc : ((i + j).choose i : ℝ) * (n.choose (i + j) : ℝ) =
      (n.choose i : ℝ) * ((n - i).choose j : ℝ) := by
    have h := Nat.choose_mul (n := n) (k := i + j) (s := i) (by omega)
    have hj : i + j - i = j := by omega
    rw [hj] at h
    have hnat : (i + j).choose i * n.choose (i + j) =
        n.choose i * (n - i).choose j := by simpa [Nat.mul_comm] using h
    exact_mod_cast hnat
  have he : n - (i + j) = (n - i) - j := by omega
  unfold weight
  rw [he, pow_add]
  calc
    _ = ((((i + j).choose i : ℝ) * (n.choose (i + j) : ℝ)) /
        (n.choose i : ℝ)) * (u ^ i * u ^ j * (1 - u) ^ (n - i - j)) := by ring
    _ = ((n - i).choose j : ℝ) * (u ^ i * u ^ j * (1 - u) ^ (n - i - j)) := by
      rw [hc]
      field_simp [hd] <;> ring
    _ = _ := by ring

/-- Every monomial returns exactly from the general-degree source ratios. -/
theorem monomial_return (n i : ℕ) (hi : i ≤ n) (u : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
      ((k.choose i : ℝ) / (n.choose i : ℝ)) * weight n k u = u ^ i := by
  let f : ℕ → ℝ := fun k => ((k.choose i : ℝ) / (n.choose i : ℝ)) * weight n k u
  have hz : ∑ k ∈ Finset.range i, f k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [f, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]
  have hsplit : ∑ k ∈ Finset.range (n + 1), f k =
      ∑ j ∈ Finset.range (n - i + 1), f (i + j) := by
    have he : n + 1 = i + (n - i + 1) := by omega
    rw [he, Finset.sum_range_add, hz, zero_add]
  change (∑ k ∈ Finset.range (n + 1), f k) = u ^ i
  rw [hsplit]
  calc
    _ = ∑ j ∈ Finset.range (n - i + 1), u ^ i * weight (n - i) j u := by
      apply Finset.sum_congr rfl
      intro j _
      exact ratio_weight_shift n i j hi u
    _ = u ^ i := by rw [← Finset.mul_sum, weights_sum, mul_one]

/-- Extending the source's inner range from k to n adds only zero choose terms. -/
theorem coefficient_full_range (n : ℕ) (p : ℚ[X]) (k : ℕ) (hk : k ≤ n) :
    (coefficient n p k : ℝ) = ∑ i ∈ Finset.range (n + 1),
      (p.coeff i : ℝ) * ((k.choose i : ℝ) / (n.choose i : ℝ)) := by
  unfold coefficient
  push_cast
  apply Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n + 1))
  intro i _ hi
  have hki : k < i := by
    have : ¬ i < k + 1 := by simpa only [Finset.mem_range] using hi
    omega
  simp [Nat.choose_eq_zero_of_lt hki]

/-- Universal representation theorem. Only the ordinary degree bound is an
input; the target representation itself is derived by finite sum exchange. -/
theorem representation (p : ℚ[X]) (n : ℕ) (hp : p.natDegree ≤ n) (u : ℝ) :
    realEval p u = ∑ k ∈ Finset.range (n + 1),
      (coefficient n p k : ℝ) * weight n k u := by
  have he : realEval p u = ∑ i ∈ Finset.range (n + 1), (p.coeff i : ℝ) * u ^ i := by
    have h := congrArg (fun q : ℚ[X] => realEval q u)
      (p.as_sum_range_C_mul_X_pow' (by omega : p.natDegree < n + 1))
    simpa [realEval, Polynomial.eval₂_finset_sum] using h
  calc
    _ = ∑ i ∈ Finset.range (n + 1), (p.coeff i : ℝ) * u ^ i := he
    _ = ∑ i ∈ Finset.range (n + 1), (p.coeff i : ℝ) *
        (∑ k ∈ Finset.range (n + 1),
          ((k.choose i : ℝ) / (n.choose i : ℝ)) * weight n k u) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [monomial_return n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) u]
    _ = ∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (n + 1),
          (p.coeff i : ℝ) * ((k.choose i : ℝ) / (n.choose i : ℝ))) * weight n k u := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul, mul_assoc]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [coefficient_full_range n p k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

def coefficientSet (n : ℕ) (p : ℚ[X]) : Finset ℚ :=
  (Finset.range (n + 1)).image (coefficient n p)

theorem coefficientSet_nonempty (n : ℕ) (p : ℚ[X]) : (coefficientSet n p).Nonempty := by
  exact ⟨coefficient n p 0, Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩

def lower (n : ℕ) (p : ℚ[X]) : ℚ :=
  (coefficientSet n p).min' (coefficientSet_nonempty n p)

def upper (n : ℕ) (p : ℚ[X]) : ℚ :=
  (coefficientSet n p).max' (coefficientSet_nonempty n p)

theorem coefficient_bounds (n : ℕ) (p : ℚ[X]) (k : ℕ) (hk : k ≤ n) :
    lower n p ≤ coefficient n p k ∧ coefficient n p k ≤ upper n p := by
  have hm : coefficient n p k ∈ coefficientSet n p :=
    Finset.mem_image.mpr ⟨k, by simpa using Nat.lt_succ_iff.mpr hk, rfl⟩
  exact ⟨Finset.min'_le _ _ hm, Finset.le_max' _ _ hm⟩

theorem evaluate_bounds (p : ℚ[X]) (n : ℕ) (hp : p.natDegree ≤ n)
    (lo hi : ℚ) (hb : ∀ k ≤ n, lo ≤ coefficient n p k ∧ coefficient n p k ≤ hi)
    (u : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) :
    (lo : ℝ) ≤ realEval p u ∧ realEval p u ≤ (hi : ℝ) := by
  rw [representation p n hp u]
  have hl : ∑ k ∈ Finset.range (n + 1), (lo : ℝ) * weight n k u ≤
      ∑ k ∈ Finset.range (n + 1), (coefficient n p k : ℝ) * weight n k u := by
    apply Finset.sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (hb k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).1)
      (weight_nonneg n k u hu)
  have hh : (∑ k ∈ Finset.range (n + 1), (coefficient n p k : ℝ) * weight n k u) ≤
      ∑ k ∈ Finset.range (n + 1), (hi : ℝ) * weight n k u := by
    apply Finset.sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (hb k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).2)
      (weight_nonneg n k u hu)
  simpa [← Finset.mul_sum, weights_sum] using And.intro hl hh

theorem extrema_bounds (p : ℚ[X]) (n : ℕ) (hp : p.natDegree ≤ n)
    (u : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) :
    (lower n p : ℝ) ≤ realEval p u ∧ realEval p u ≤ (upper n p : ℝ) :=
  evaluate_bounds p n hp _ _ (coefficient_bounds n p) u hu

theorem positive_of_coefficients (p : ℚ[X])
    (h : ∀ k : Fin (p.natDegree + 1), 0 < coefficient p.natDegree p k)
    (u : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) : 0 < realEval p u := by
  have hm := (coefficientSet p.natDegree p).min'_mem (coefficientSet_nonempty _ _)
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hm
  have hl : 0 < lower p.natDegree p := by
    change 0 < (coefficientSet p.natDegree p).min' _
    rw [← he]
    exact h ⟨k, Finset.mem_range.mp hk⟩
  exact (by exact_mod_cast hl : (0 : ℝ) < lower p.natDegree p).trans_le
    (extrema_bounds p _ le_rfl u hu).1

theorem negative_of_coefficients (p : ℚ[X])
    (h : ∀ k : Fin (p.natDegree + 1), coefficient p.natDegree p k < 0)
    (u : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) : realEval p u < 0 := by
  have hm := (coefficientSet p.natDegree p).max'_mem (coefficientSet_nonempty _ _)
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hm
  have hh : upper p.natDegree p < 0 := by
    change (coefficientSet p.natDegree p).max' _ < 0
    rw [← he]
    exact h ⟨k, Finset.mem_range.mp hk⟩
  exact (extrema_bounds p _ le_rfl u hu).2.trans_lt
    (by exact_mod_cast hh : (upper p.natDegree p : ℝ) < 0)

noncomputable def affine (p : ℚ[X]) (lo hi : ℚ) : ℚ[X] :=
  p.comp (C lo + C (hi - lo) * X)

theorem affine_eval (p : ℚ[X]) (lo hi : ℚ) (u : ℝ) :
    realEval (affine p lo hi) u =
      realEval p ((lo : ℝ) + ((hi : ℝ) - (lo : ℝ)) * u) := by
  simp [realEval, affine, Polynomial.eval₂_comp']

noncomputable def unitParameter (lo hi : ℚ) (t : ℝ) : ℝ :=
  (t - (lo : ℝ)) / ((hi : ℝ) - (lo : ℝ))

theorem unitParameter_return (lo hi : ℚ) (hlt : lo < hi) (t : ℝ)
    (ht : (lo : ℝ) ≤ t ∧ t ≤ (hi : ℝ)) :
    (0 ≤ unitParameter lo hi t ∧ unitParameter lo hi t ≤ 1) ∧
      (lo : ℝ) + ((hi : ℝ) - (lo : ℝ)) * unitParameter lo hi t = t := by
  have hd : (0 : ℝ) < (hi : ℝ) - (lo : ℝ) := by exact_mod_cast sub_pos.mpr hlt
  unfold unitParameter
  refine ⟨⟨div_nonneg (sub_nonneg.mpr ht.1) hd.le, ?_⟩, ?_⟩
  · apply (div_le_one hd).mpr
    linarith [ht.2]
  · field_simp [ne_of_gt hd] <;> ring

theorem affine_interval_return (p : ℚ[X]) (lo hi : ℚ) (hlt : lo < hi) (t : ℝ)
    (ht : (lo : ℝ) ≤ t ∧ t ≤ (hi : ℝ)) :
    realEval (affine p lo hi) (unitParameter lo hi t) = realEval p t := by
  rw [affine_eval, (unitParameter_return lo hi hlt t ht).2]

/-- The source's explicit zero-polynomial rejection is retained. -/
noncomputable def coefficientSign (p : ℚ[X]) : ℤ :=
  if p = 0 then 0 else
  if ∀ k : Fin (p.natDegree + 1), 0 < coefficient p.natDegree p k then 1 else
  if ∀ k : Fin (p.natDegree + 1), coefficient p.natDegree p k < 0 then -1 else 0

noncomputable def bernsteinSign (p : ℚ[X]) (lo hi : ℚ) : ℤ := coefficientSign (affine p lo hi)

theorem coefficientSign_one_iff (p : ℚ[X]) :
    coefficientSign p = 1 ↔ p ≠ 0 ∧
      ∀ k : Fin (p.natDegree + 1), 0 < coefficient p.natDegree p k := by
  unfold coefficientSign
  split_ifs <;> simp_all

theorem coefficientSign_neg_one_iff (p : ℚ[X]) :
    coefficientSign p = -1 ↔ p ≠ 0 ∧
      (¬ ∀ k : Fin (p.natDegree + 1), 0 < coefficient p.natDegree p k) ∧
      ∀ k : Fin (p.natDegree + 1), coefficient p.natDegree p k < 0 := by
  unfold coefficientSign
  split_ifs <;> simp_all

theorem bernsteinSign_cases (p : ℚ[X]) (lo hi : ℚ) :
    bernsteinSign p lo hi = 0 ∨ bernsteinSign p lo hi = 1 ∨ bernsteinSign p lo hi = -1 := by
  unfold bernsteinSign coefficientSign
  split_ifs <;> simp

@[simp] theorem bernsteinSign_zero (lo hi : ℚ) : bernsteinSign 0 lo hi = 0 := by
  simp [bernsteinSign, affine, coefficientSign]

theorem bernsteinSign_positive (p : ℚ[X]) (lo hi : ℚ) (hlt : lo < hi)
    (h : bernsteinSign p lo hi = 1) (t : ℝ)
    (ht : (lo : ℝ) ≤ t ∧ t ≤ (hi : ℝ)) : 0 < realEval p t := by
  have hc := (coefficientSign_one_iff (affine p lo hi)).mp h
  rw [← affine_interval_return p lo hi hlt t ht]
  exact positive_of_coefficients _ hc.2 _ (unitParameter_return lo hi hlt t ht).1

theorem bernsteinSign_negative (p : ℚ[X]) (lo hi : ℚ) (hlt : lo < hi)
    (h : bernsteinSign p lo hi = -1) (t : ℝ)
    (ht : (lo : ℝ) ≤ t ∧ t ≤ (hi : ℝ)) : realEval p t < 0 := by
  have hc := (coefficientSign_neg_one_iff (affine p lo hi)).mp h
  rw [← affine_interval_return p lo hi hlt t ht]
  exact negative_of_coefficients _ hc.2.2 _ (unitParameter_return lo hi hlt t ht).1

theorem bernsteinSign_nonzero (p : ℚ[X]) (lo hi : ℚ) (hlt : lo < hi)
    (h : bernsteinSign p lo hi ≠ 0) (t : ℝ)
    (ht : (lo : ℝ) ≤ t ∧ t ≤ (hi : ℝ)) : realEval p t ≠ 0 := by
  rcases bernsteinSign_cases p lo hi with hz | hp | hn
  · exact False.elim (h hz)
  · exact (bernsteinSign_positive p lo hi hlt hp t ht).ne'
  · exact (bernsteinSign_negative p lo hi hlt hn t ht).ne

/-- Exact `_polynomial_box`: transformed true natDegree, explicit zero return,
and the min/max of every transformed rational Bernstein coefficient. -/
noncomputable def polynomialBox (p : ℚ[X]) (lo hi : ℚ) : ℚ × ℚ :=
  let q := affine p lo hi
  if q = 0 then (0, 0) else (lower q.natDegree q, upper q.natDegree q)

@[simp] theorem polynomialBox_zero (lo hi : ℚ) : polynomialBox 0 lo hi = (0, 0) := by
  simp [polynomialBox, affine]

theorem polynomialBox_sound (p : ℚ[X]) (lo hi : ℚ) (hlt : lo < hi) (t : ℝ)
    (ht : (lo : ℝ) ≤ t ∧ t ≤ (hi : ℝ)) :
    ((polynomialBox p lo hi).1 : ℝ) ≤ realEval p t ∧
      realEval p t ≤ ((polynomialBox p lo hi).2 : ℝ) := by
  have hr := affine_interval_return p lo hi hlt t ht
  have hb := extrema_bounds (affine p lo hi) _ le_rfl
    (unitParameter lo hi t) (unitParameter_return lo hi hlt t ht).1
  rw [hr] at hb
  unfold polynomialBox
  dsimp only
  split_ifs with hz
  · have he : realEval p t = 0 := by
      rw [hz] at hr
      simpa [realEval] using hr.symm
    simp [he]
  · exact hb

/-- Exact source `_positive` guard on the represented numerator/denominator. -/
def positiveGuard (numerator denominator : ℚ[X]) (lo hi : ℚ) : Prop :=
  bernsteinSign numerator lo hi ≠ 0 ∧
    bernsteinSign numerator lo hi = bernsteinSign denominator lo hi

noncomputable instance positiveGuard_decidable (numerator denominator : ℚ[X]) (lo hi : ℚ) :
    Decidable (positiveGuard numerator denominator lo hi) :=
  inferInstanceAs (Decidable (bernsteinSign numerator lo hi ≠ 0 ∧
    bernsteinSign numerator lo hi = bernsteinSign denominator lo hi))

theorem positiveGuard_sound (numerator denominator : ℚ[X]) (lo hi : ℚ) (hlt : lo < hi)
    (h : positiveGuard numerator denominator lo hi) (t : ℝ)
    (ht : (lo : ℝ) ≤ t ∧ t ≤ (hi : ℝ)) :
    realEval denominator t ≠ 0 ∧ 0 < realEval numerator t / realEval denominator t := by
  have hd : bernsteinSign denominator lo hi ≠ 0 := by rw [← h.2]; exact h.1
  refine ⟨bernsteinSign_nonzero _ lo hi hlt hd t ht, ?_⟩
  rcases bernsteinSign_cases numerator lo hi with hz | hp | hn
  · exact False.elim (h.1 hz)
  · exact div_pos (bernsteinSign_positive _ lo hi hlt hp t ht)
      (bernsteinSign_positive _ lo hi hlt (h.2.symm.trans hp) t ht)
  · exact div_pos_of_neg_of_neg (bernsteinSign_negative _ lo hi hlt hn t ht)
      (bernsteinSign_negative _ lo hi hlt (h.2.symm.trans hn) t ht)

/-- Exact source `_positive_curve_box` guards and quotient endpoints. -/
noncomputable def positiveCurveBox (numerator denominator : ℚ[X]) (lo hi : ℚ) : Option (ℚ × ℚ) :=
  let nb := polynomialBox numerator lo hi
  let db := polynomialBox denominator lo hi
  if 0 < nb.1 ∧ 0 < db.1 then some (nb.1 / db.2, nb.2 / db.1) else none

theorem positiveCurveBox_sound (numerator denominator : ℚ[X]) (lo hi : ℚ) (hlt : lo < hi)
    {box : ℚ × ℚ} (h : positiveCurveBox numerator denominator lo hi = some box)
    (t : ℝ) (ht : (lo : ℝ) ≤ t ∧ t ≤ (hi : ℝ)) :
    0 < realEval denominator t ∧
    0 < realEval numerator t / realEval denominator t ∧
    (box.1 : ℝ) ≤ realEval numerator t / realEval denominator t ∧
      realEval numerator t / realEval denominator t ≤ (box.2 : ℝ) := by
  have hn := polynomialBox_sound numerator lo hi hlt t ht
  have hd := polynomialBox_sound denominator lo hi hlt t ht
  unfold positiveCurveBox at h
  dsimp only at h
  split_ifs at h with hp
  cases h
  have hnp : (0 : ℝ) < (polynomialBox numerator lo hi).1 := by exact_mod_cast hp.1
  have hdp : (0 : ℝ) < (polynomialBox denominator lo hi).1 := by exact_mod_cast hp.2
  have hden : 0 < realEval denominator t := hdp.trans_le hd.1
  have hnum : 0 < realEval numerator t := hnp.trans_le hn.1
  refine ⟨hden, div_pos hnum hden, ?_, ?_⟩
  · push_cast
    exact (div_le_div_of_nonneg_right hn.1 hden.le).trans'
      (div_le_div_of_nonneg_left hnp.le hden hd.2)
  · push_cast
    exact (div_le_div_of_nonneg_right hn.2 hden.le).trans
      (div_le_div_of_nonneg_left (hnum.le.trans hn.2) hdp hd.1)

end SixBirdsQGGR.BernsteinGuard
