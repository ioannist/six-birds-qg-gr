import SixBirdsQGGR.Replica.FiniteDesign.Ensemble

noncomputable section
open scoped BigOperators Kronecker Matrix
namespace SixBirdsQGGR.Replica.FiniteDesign
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def firstEntry (a b : ι) : ℂ := ∑ s : Label ι, (weight s : ℂ) * (state s).matrix a b

def secondEntry (a b c d : ι) : ℂ :=
  ∑ s : Label ι, (weight s : ℂ) * (state s).matrix a b * (state s).matrix c d

theorem basis_first_sum (a b : ι) :
    (∑ j : ι, (state (.inl j)).matrix a b) = if a = b then 1 else 0 := by
  have h (j : ι) : (state (.inl j)).matrix a b =
      if a = j then (if a = b then 1 else 0) else 0 := by
    rw [basis_entry]
    split_ifs <;> simp_all <;> aesop
  simp_rw [h]
  simp

theorem basis_second_sum (a b c d : ι) :
    (∑ j : ι, (state (.inl j)).matrix a b * (state (.inl j)).matrix c d) =
      if a = b ∧ a = c ∧ a = d then 1 else 0 := by
  have h (j : ι) : (state (.inl j)).matrix a b * (state (.inl j)).matrix c d =
      if a = j then (if a = b ∧ a = c ∧ a = d then 1 else 0) else 0 := by
    rw [basis_entry, basis_entry]
    split_ifs <;> simp_all <;> aesop
  simp_rw [h]
  simp

theorem flat_first_sum (a b : ι) :
    (∑ z : ι → Fin 4, (state (.inr z)).matrix a b) =
      (if a = b then (4 : ℂ)^Fintype.card ι else 0) / (dim ι : ℂ) := by
  simp_rw [flat_entry]
  rw [← Finset.sum_div, phase_second_sum]

theorem flat_second_sum (a b c d : ι) :
    (∑ z : ι → Fin 4, (state (.inr z)).matrix a b * (state (.inr z)).matrix c d) =
      (if (a = b ∧ c = d) ∨ (a = d ∧ c = b) then (4 : ℂ)^Fintype.card ι else 0) /
        (dim ι : ℂ)^2 := by
  simp_rw [flat_entry]
  calc
    _ = (∑ z : ι → Fin 4,
      phase (z a) * star (phase (z b)) * phase (z c) * star (phase (z d))) /
        (dim ι : ℂ)^2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = _ := by rw [phase_fourth_sum]

theorem first_entry (a b : ι) :
    firstEntry a b = (if a = b then 1 else 0) / (dim ι : ℂ) := by
  unfold firstEntry
  rw [Fintype.sum_sum_type]
  simp only [weight, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [← Finset.mul_sum, basis_first_sum, ← Finset.mul_sum, flat_first_sum]
  have hn : (dim ι : ℂ) ≠ 0 := dim_ne
  have hn1 : (dim ι : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (ne_of_gt (by have := dim_pos (ι := ι); linarith : 0 < dim ι + 1))
  by_cases hab : a = b <;> simp only [hab, if_true, if_false]
  · field_simp [hn, hn1]
    <;> ring
  · ring

theorem second_entry (a b c d : ι) :
    secondEntry a b c d =
      ((if a = b ∧ c = d then 1 else 0) + (if a = d ∧ c = b then 1 else 0)) /
        ((dim ι : ℂ) * ((dim ι : ℂ) + 1)) := by
  unfold secondEntry
  rw [Fintype.sum_sum_type]
  simp only [weight, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat]
  have hb :
      (∑ j : ι, 1 / ((dim ι : ℂ) * ((dim ι : ℂ) + 1)) *
        (state (.inl j)).matrix a b * (state (.inl j)).matrix c d) =
      1 / ((dim ι : ℂ) * ((dim ι : ℂ) + 1)) *
        (if a = b ∧ a = c ∧ a = d then 1 else 0) := by
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, basis_second_sum]
  rw [hb]
  have hf :
      (∑ z : ι → Fin 4, (dim ι : ℂ) / (((dim ι : ℂ) + 1) * 4 ^ Fintype.card ι) *
        (state (.inr z)).matrix a b * (state (.inr z)).matrix c d) =
      ((dim ι : ℂ) / (((dim ι : ℂ) + 1) * 4 ^ Fintype.card ι) /
        (dim ι : ℂ)^2) *
        (if (a = b ∧ c = d) ∨ (a = d ∧ c = b) then 4 ^ Fintype.card ι else 0) := by
    simp_rw [flat_entry]
    calc
      _ = ∑ z : ι → Fin 4,
        ((dim ι : ℂ) / (((dim ι : ℂ) + 1) * 4 ^ Fintype.card ι) / (dim ι : ℂ)^2) *
        (phase (z a) * star (phase (z b)) * phase (z c) * star (phase (z d))) := by
          apply Finset.sum_congr rfl
          intro z _
          ring
      _ = _ := by rw [← Finset.mul_sum, phase_fourth_sum]
  rw [hf]
  have hn : (dim ι : ℂ) ≠ 0 := dim_ne
  have hn1 : (dim ι : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (ne_of_gt (by have := dim_pos (ι := ι); linarith : 0 < dim ι + 1))
  have hp : (4 : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (by norm_num)
  by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases had : a = d <;>
    by_cases hcb : c = b <;> by_cases hcd : c = d <;>
    simp_all only [and_self, true_and, false_and, and_true, and_false, or_true,
      or_false, or_self, if_true, if_false] <;>
    field_simp [hn, hn1, hp] <;> ring

/-- Actual averaged density, with ordinary (unnormalized) matrix trace. -/
def firstMoment : Matrix ι ι ℂ := fun a b => firstEntry a b

/-- Full two-copy matrix; no diagonal restriction or scalar-only readout. -/
def secondMoment : Matrix (ι × ι) (ι × ι) ℂ := fun ac bd =>
  secondEntry ac.1 bd.1 ac.2 bd.2

/-- Swap sends a tensor-square basis pair (b,d) to (d,b). -/
def swap : Matrix (ι × ι) (ι × ι) ℂ := fun ac bd =>
  if ac.1 = bd.2 ∧ ac.2 = bd.1 then 1 else 0

theorem swap_action (v : ι × ι → ℂ) (ac : ι × ι) :
    (swap *ᵥ v) ac = v (ac.2, ac.1) := by
  simp [Matrix.mulVec, dotProduct, swap, Fintype.sum_prod_type, ite_and, ite_mul]

theorem first_moment : firstMoment (ι := ι) = (dim ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ) := by
  ext a b
  rw [firstMoment, first_entry]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split_ifs <;> simp

theorem second_moment_sum : secondMoment (ι := ι) =
    ∑ s : Label ι, (weight s : ℂ) • ((state s).matrix ⊗ₖ (state s).matrix) := by
  ext ac bd
  simp [secondMoment, secondEntry, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kronecker_apply, smul_eq_mul, mul_assoc]

theorem second_moment : secondMoment (ι := ι) =
    ((dim ι : ℂ) * ((dim ι : ℂ) + 1))⁻¹ •
      ((1 : Matrix (ι × ι) (ι × ι) ℂ) + swap) := by
  ext ac bd
  rw [secondMoment, second_entry]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, swap,
    Prod.mk.injEq]
  have he : ac = bd ↔ ac.1 = bd.1 ∧ ac.2 = bd.2 := Prod.ext_iff
  simp only [he]
  ring

end SixBirdsQGGR.Replica.FiniteDesign
