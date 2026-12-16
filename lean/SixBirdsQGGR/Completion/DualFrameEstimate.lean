import SixBirdsQGGR.Completion.HermitianVariation
import SixBirdsQGGR.Process.LocalFrameContract
import SixBirdsQGGR.Mediation.Classification

/-! A fixed family of binary measurements and its count-only reconstruction
on the two matter paths. The density is used solely in the sampling law
and its analysis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped BigOperators Matrix ComplexOrder

namespace SixBirdsQGGR.Completion.Tomography
open Process.LocalFrame Mediation.Classification

def effect (r : Setting) (b : Bool) : CMatrix Local Local :=
  if b then projector r else 1 - projector r

theorem legal (r : Setting) : LegalPOVM (effect r) := by
  constructor
  · intro b
    cases b
    · exact complement_positive r
    · exact projector_positive r
  · simp [effect]

def click (ρ : Density Local) (r : Setting) : ℝ := born ρ (projector r)

theorem click_unit (ρ : Density Local) (r : Setting) :
    0 ≤ click ρ r ∧ click ρ r ≤ 1 := by
  have ht := born_total ρ (effect r) (legal r)
  have hc := born_nonnegative ρ (effect r false) ((legal r).1 false)
  rw [Fintype.sum_bool] at ht
  change born ρ (effect r true) + _ = 1 at ht
  exact ⟨born_nonnegative ρ _ (projector_positive r),
    (le_add_of_nonneg_right hc).trans_eq ht⟩

theorem click_trace (ρ : Density Local) (r : Setting) :
    (click ρ r : ℂ) = Matrix.trace (projector r * ρ.matrix) := by
  have hh := (ρ.positive.mul_mul_conjTranspose_same (projector r)).trace_nonneg
  rw [Matrix.trace_mul_cycle, (projector_positive r).isHermitian.eq, projector_square] at hh
  exact Complex.ext rfl (Complex.nonneg_iff.mp hh).2

def reconstruct (p : Setting → ℝ) : CMatrix Local Local := fun i j =>
  ∑ r, (p r : ℂ) * dual r i j

theorem reconstruct_hermitian (p : Setting → ℝ) : (reconstruct p).IsHermitian := by
  ext i j
  change star (∑ r, (p r : ℂ) * dual r j i) = ∑ r, (p r : ℂ) * dual r i j
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [star_mul', (dual_hermitian r).apply i j]
  simp

theorem reconstruct_click (ρ : Density Local) : reconstruct (click ρ) = ρ.matrix := by
  ext i j
  change (∑ r, (click ρ r : ℂ) * dual r i j) = ρ.matrix i j
  simp only [click_trace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ k : Local, ∑ l : Local, (if k = j ∧ l = i then 1 else 0 : ℂ) * ρ.matrix l k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      rw [← contraction k l j i, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = _ := by simp [ite_mul, ite_and]

theorem dual_entry_bound (r : Setting) (i j : Local) : ‖dual r i j‖ ≤ 1 := by
  have hp : ‖-(1/2 : ℂ) + Complex.I/2‖ ≤ 1 :=
    (norm_add_le _ _).trans (by norm_num [norm_div])
  have hm : ‖-(1/2 : ℂ) - Complex.I/2‖ ≤ 1 :=
    (norm_sub_le _ _).trans (by norm_num [norm_div])
  simp only [dual]
  split_ifs <;> first | exact hp | exact hm | simp

theorem entry_error (ρ : Density Local) (p : Setting → ℝ) {δ : ℝ}
    (he : ∀ r, |p r - click ρ r| ≤ δ) (i j : Local) :
    ‖reconstruct p i j - ρ.matrix i j‖ ≤ 16 * δ := by
  conv_lhs => rhs; rw [← reconstruct_click ρ]
  change ‖(∑ r, (p r : ℂ) * dual r i j) -
    ∑ r, (click ρ r : ℂ) * dual r i j‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _r : Setting, δ := by
      apply Finset.sum_le_sum
      intro r _
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (dual_entry_bound r i j)).trans (he r)
    _ = 16 * δ := by simp [Setting]

theorem transpose_hermitian (A : CMatrix Local Local) (ha : A.IsHermitian) :
    (partialTranspose A).IsHermitian := by
  ext i j
  exact ha.apply (i.1,j.2) (j.1,i.2)

def estimate (p : Setting → ℝ) : ℝ := negativity (partialTranspose (reconstruct p))

/-- The factor 128 includes every setting, every entry after the second
path transpose, and the factor 1/2 in the original definition. -/
theorem estimate_error (ρ : Density Local) (p : Setting → ℝ) {δ : ℝ}
    (he : ∀ r, |p r - click ρ r| ≤ δ) :
    |estimate p - negativity (partialTranspose ρ.matrix)| ≤ 128 * δ := by
  rw [show 128 * δ = 8 * (16 * δ) by ring]
  apply negativity_variation (transpose_hermitian _ (reconstruct_hermitian p))
    (transpose_hermitian _ ρ.positive.isHermitian)
  intro i j
  exact entry_error ρ p he (i.1,j.2) (j.1,i.2)

end SixBirdsQGGR.Completion.Tomography
