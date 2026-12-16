import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Ring

/-! A reflection of two actual history operators makes their imaginary
overlap a product of the input reflection defect and their joined distance. -/

set_option autoImplicit false

open scoped ComplexConjugate InnerProductSpace

namespace SixBirdsQGGR.Integration.ReflectedJoinFrame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The same input determines both defects in the imaginary overlap estimate.
The two operations and the reflection may act on the full retained apparatus
with an external reference. -/
theorem abs_im_inner_le_reflection_defect_mul
    (A B R : E →ₗᵢ[ℂ] E)
    (hA : ∀ x, A (R x) = R (B x)) (hB : ∀ x, B (R x) = R (A x)) (u : E) :
    |(⟪A u, B u⟫_ℂ).im| ≤ ‖u - R u‖ * ‖A u - B u‖ := by
  have reflected :
      ⟪A (R u), B (R u)⟫_ℂ = conj ⟪A u, B u⟫_ℂ := by
    rw [hA, hB, R.inner_map_map]
    exact (inner_conj_symm (B u) (A u)).symm
  have expanded :
      ⟪A u, B u⟫_ℂ - ⟪A (R u), B (R u)⟫_ℂ =
        ⟪A (u - R u), B u - A u⟫_ℂ +
          ⟪A (R u) - B (R u), B (u - R u)⟫_ℂ := by
    simp only [map_sub, inner_sub_left, inner_sub_right, A.inner_map_map,
      B.inner_map_map, R.inner_map_map]
    ring
  have equal_defect : ‖A (R u) - B (R u)‖ = ‖A u - B u‖ := by
    rw [hA, hB, ← map_sub, R.norm_map, norm_sub_rev]
  have hnorm : ‖⟪A u, B u⟫_ℂ - ⟪A (R u), B (R u)⟫_ℂ‖ ≤
      2 * (‖u - R u‖ * ‖A u - B u‖) := by
    rw [expanded]
    calc
      _ ≤ ‖⟪A (u - R u), B u - A u⟫_ℂ‖ +
          ‖⟪A (R u) - B (R u), B (u - R u)⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖A (u - R u)‖ * ‖B u - A u‖ +
          ‖A (R u) - B (R u)‖ * ‖B (u - R u)‖ := by
        exact add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ = _ := by rw [A.norm_map, B.norm_map, equal_defect, norm_sub_rev (B u)]; ring
  have him := Complex.abs_im_le_norm
    (⟪A u, B u⟫_ℂ - ⟪A (R u), B (R u)⟫_ℂ)
  rw [reflected, Complex.sub_im, Complex.conj_im, sub_neg_eq_add, ← two_mul,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at him
  rw [reflected] at hnorm
  exact (mul_le_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)).mp (him.trans hnorm)

/-- Comparing the imaginary read on two inputs only costs their input distance
times the sum of the two attained joined distances. -/
theorem abs_im_inner_difference_le
    (A B : E →ₗᵢ[ℂ] E) (u v : E) :
    |(⟪A u, B u⟫_ℂ).im - (⟪A v, B v⟫_ℂ).im| ≤
      ‖u - v‖ * (‖A u - B u‖ + ‖A v - B v‖) := by
  have expanded :
      ⟪A u, B u⟫_ℂ - ⟪A v, B v⟫_ℂ - ⟪u, u⟫_ℂ + ⟪v, v⟫_ℂ =
        ⟪A (u - v), B u - A u⟫_ℂ + ⟪A v - B v, B (u - v)⟫_ℂ := by
    simp only [map_sub, inner_sub_left, inner_sub_right, A.inner_map_map, B.inner_map_map]
    ring
  have him := Complex.abs_im_le_norm
    (⟪A u, B u⟫_ℂ - ⟪A v, B v⟫_ℂ - ⟪u, u⟫_ℂ + ⟪v, v⟫_ℂ)
  have self_im (x : E) : (⟪x, x⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) x
  simp only [Complex.add_im, Complex.sub_im, self_im, sub_zero, add_zero] at him
  rw [expanded] at him
  calc
    _ ≤ ‖⟪A (u - v), B u - A u⟫_ℂ + ⟪A v - B v, B (u - v)⟫_ℂ‖ := him
    _ ≤ ‖⟪A (u - v), B u - A u⟫_ℂ‖ + ‖⟪A v - B v, B (u - v)⟫_ℂ‖ :=
      norm_add_le _ _
    _ ≤ ‖A (u - v)‖ * ‖B u - A u‖ + ‖A v - B v‖ * ‖B (u - v)‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = ‖u - v‖ * (‖A u - B u‖ + ‖A v - B v‖) := by
      rw [A.norm_map, B.norm_map, norm_sub_rev (B u) (A u)]
      ring

/-- A single reflection exchanges the two vertical overlaps after both
ordered joins, up to the input reflection defect. -/
theorem abs_im_inner_vertical_pair_le
    (A₀ A₁ B₀ B₁ R : E →ₗᵢ[ℂ] E)
    (hA : ∀ x, A₀ (R x) = R (A₁ x))
    (hB₀ : ∀ x, B₀ (R x) = R (B₁ x))
    (hB₁ : ∀ x, B₁ (R x) = R (B₀ x)) (u : E) :
    |(⟪B₀ (A₀ u), B₁ (A₀ u)⟫_ℂ).im + (⟪B₀ (A₁ u), B₁ (A₁ u)⟫_ℂ).im| ≤
      ‖u - R u‖ * (‖B₀ (A₀ u) - B₁ (A₀ u)‖ + ‖B₀ (A₁ u) - B₁ (A₁ u)‖) := by
  have reflected :
      ⟪B₀ (A₀ (R u)), B₁ (A₀ (R u))⟫_ℂ =
        conj ⟪B₀ (A₁ u), B₁ (A₁ u)⟫_ℂ := by
    rw [hA, hB₀, hB₁, R.inner_map_map]
    exact (inner_conj_symm (B₁ (A₁ u)) (B₀ (A₁ u))).symm
  have distance :
      ‖B₀ (A₀ (R u)) - B₁ (A₀ (R u))‖ = ‖B₀ (A₁ u) - B₁ (A₁ u)‖ := by
    rw [hA, hB₀, hB₁, ← map_sub, R.norm_map, norm_sub_rev]
  have comparison := abs_im_inner_difference_le B₀ B₁ (A₀ u) (A₀ (R u))
  rwa [reflected, Complex.conj_im, sub_neg_eq_add, distance, ← map_sub, A₀.norm_map]
    at comparison

end SixBirdsQGGR.Integration.ReflectedJoinFrame

#print axioms SixBirdsQGGR.Integration.ReflectedJoinFrame.abs_im_inner_le_reflection_defect_mul
#print axioms SixBirdsQGGR.Integration.ReflectedJoinFrame.abs_im_inner_difference_le
#print axioms SixBirdsQGGR.Integration.ReflectedJoinFrame.abs_im_inner_vertical_pair_le
