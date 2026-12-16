import SixBirdsQGGR.Foundation.Negativity

/-! A trace duality estimate which does not require the empirical matrix
to be positive, trace one or invertible. All traces are unnormalized. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped BigOperators Matrix

namespace SixBirdsQGGR.Completion.Tomography

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem entry_le_one {W : CMatrix ι ι} (hW : Wᴴ * W = 1) (i j : ι) :
    ‖W i j‖ ≤ 1 := by
  have hc : ∑ k, ‖W k j‖ ^ 2 = 1 := by
    have hh := congrArg (fun M : CMatrix ι ι => (M j j).re) hW
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.re_sum, Complex.one_re] at hh
    refine Eq.trans (Finset.sum_congr rfl ?_) hh
    intro k _
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  have h : ‖W i j‖ ^ 2 ≤ 1 := by
    rw [← hc]
    exact Finset.single_le_sum (f := fun k => ‖W k j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  nlinarith

theorem unitary_sandwich {U W : CMatrix ι ι} (hu : Uᴴ * U = 1)
    (hu' : U * Uᴴ = 1) (hw : Wᴴ * W = 1) :
    (U * W * Uᴴ)ᴴ * (U * W * Uᴴ) = 1 := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hu, Matrix.one_mul,
    ← Matrix.mul_assoc Wᴴ W, hw, Matrix.one_mul, hu']

/-- The diagonal of the transported comparison matrix suffices even
in a degenerate eigenspace. -/
theorem spectral_pairing {A : CMatrix ι ι} (ha : A.IsHermitian) (W : CMatrix ι ι) :
    let U : CMatrix ι ι := ha.eigenvectorUnitary
    (A * W).trace.re = ∑ i, ha.eigenvalues i * ((Uᴴ * W * U) i i).re := by
  let U : CMatrix ι ι := ha.eigenvectorUnitary
  let D : CMatrix ι ι := Matrix.diagonal (fun i => (ha.eigenvalues i : ℂ))
  have hs : A = U * D * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      ha.spectral_theorem
  have ht : (A * W).trace = (D * (Uᴴ * W * U)).trace := by
    rw [hs, Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  dsimp only
  rw [ht]
  simp only [D, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, U]

theorem pairing_le_traceNorm {A W : CMatrix ι ι} (ha : A.IsHermitian)
    (hw : Wᴴ * W = 1) : (A * W).trace.re ≤ traceNorm A := by
  let U : CMatrix ι ι := ha.eigenvectorUnitary
  have hh : (Uᴴ * W * U)ᴴ * (Uᴴ * W * U) = 1 := by
    have h := unitary_sandwich (U := Uᴴ) (W := W)
      (by rw [Matrix.conjTranspose_conjTranspose]
          exact Unitary.coe_mul_star_self ha.eigenvectorUnitary)
      (by rw [Matrix.conjTranspose_conjTranspose]
          exact Unitary.coe_star_mul_self ha.eigenvectorUnitary) hw
    simpa only [Matrix.conjTranspose_conjTranspose] using h
  rw [spectral_pairing ha W, traceNorm_hermitian A ha]
  apply Finset.sum_le_sum
  intro i _
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _)
    ((Complex.abs_re_le_norm _).trans (entry_le_one hh i i))

theorem attaining_pairing {A : CMatrix ι ι} (ha : A.IsHermitian) :
    ∃ W : CMatrix ι ι, Wᴴ * W = 1 ∧ (A * W).trace.re = traceNorm A := by
  let U : CMatrix ι ι := ha.eigenvectorUnitary
  let f : ι → ℂ := fun i => if 0 ≤ ha.eigenvalues i then 1 else -1
  let S : CMatrix ι ι := Matrix.diagonal f
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self ha.eigenvectorUnitary
  have hu' : U * Uᴴ = 1 := Unitary.coe_mul_star_self ha.eigenvectorUnitary
  have hs : Sᴴ * S = 1 := by
    rw [show S = Matrix.diagonal f from rfl, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    have h : (fun i => star (f i) * f i) = fun _ => (1 : ℂ) := by
      funext i
      unfold f
      split <;> simp
    change Matrix.diagonal (fun i => star (f i) * f i) = 1
    rw [h, Matrix.diagonal_one]
  refine ⟨U * S * Uᴴ, unitary_sandwich hu hu' hs, ?_⟩
  have he : Uᴴ * (U * S * Uᴴ) * U = S := by
    simp only [Matrix.mul_assoc, hu, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
  rw [spectral_pairing ha, traceNorm_hermitian A ha]
  change ∑ i, ha.eigenvalues i * ((Uᴴ * (U * S * Uᴴ) * U) i i).re = _
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  simp only [S, Matrix.diagonal_apply_eq, f]
  split
  · next h => simp [abs_of_nonneg h]
  · next h => simp [abs_of_neg (not_le.mp h)]

theorem pairing_error {A B W : CMatrix ι ι} {δ : ℝ} (hw : Wᴴ * W = 1)
    (he : ∀ i j, ‖A i j - B i j‖ ≤ δ) :
    (A * W).trace.re - (B * W).trace.re ≤ Fintype.card ι * (Fintype.card ι * δ) := by
  rw [← Complex.sub_re, ← Matrix.trace_sub, ← sub_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
    Complex.re_sum]
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, δ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (entry_le_one hw _ _)).trans (he i j)
    _ = _ := by simp

theorem trace_difference {A B : CMatrix ι ι} {δ : ℝ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (he : ∀ i j, ‖A i j - B i j‖ ≤ δ) :
    traceNorm A - traceNorm B ≤ Fintype.card ι * (Fintype.card ι * δ) := by
  obtain ⟨W, hw, hval⟩ := attaining_pairing ha
  rw [← hval]
  exact (sub_le_sub_left (pairing_le_traceNorm hb hw) _).trans (pairing_error hw he)

/-- Uniform variation bound, with no spectral gap or cone assumption. -/
theorem negativity_variation {A B : CMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2)} {δ : ℝ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (he : ∀ i j, ‖A i j - B i j‖ ≤ δ) :
    |negativity A - negativity B| ≤ 8 * δ := by
  have hu := trace_difference ha hb he
  have hl := trace_difference hb ha (fun i j => by rw [norm_sub_rev]; exact he i j)
  norm_num [Fintype.card_prod] at hu hl
  unfold negativity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end SixBirdsQGGR.Completion.Tomography
