import SixBirdsQGGR.Integration.ReflectedJoinFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! The original joined diameter controls the remaining imaginary edges of
the ordered reflected word, even with imperfect input parity. -/

set_option autoImplicit false

open scoped ComplexConjugate InnerProductSpace

namespace SixBirdsQGGR.Integration.ReflectedJoinDiameter

open ReflectedJoinFrame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A real crossed overlap leaves only the product of the odd components. -/
theorem abs_im_inner_le_opposite_product
    (R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x) (x y : E)
    (hCross : (⟪x, R y⟫_ℂ).im = 0) :
    |(⟪x, y⟫_ℂ).im| ≤ ‖x - R x‖ * ‖y - R y‖ / 2 := by
  have reflected : ⟪R x, y⟫_ℂ = ⟪x, R y⟫_ℂ := calc
    _ = ⟪R x, R (R y)⟫_ℂ := by rw [hR y]
    _ = _ := R.inner_map_map x (R y)
  have expanded : (⟪x - R x, y - R y⟫_ℂ).im = 2 * (⟪x, y⟫_ℂ).im := by
    simp only [inner_sub_left, inner_sub_right, reflected, R.inner_map_map,
      Complex.sub_im, hCross, sub_zero]
    ring
  have h := (Complex.abs_im_le_norm ⟪x - R x, y - R y⟫_ℂ).trans
    (norm_inner_le_norm (x - R x) (y - R y))
  rw [expanded, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  linarith

/-- Compose the two attained joins in their physical order. -/
def word (A B : Bool → E →ₗᵢ[ℂ] E) (a b : Bool) : E →ₗᵢ[ℂ] E :=
  (B b).comp (A a)

private theorem word_reflects
    (A B : Bool → E →ₗᵢ[ℂ] E) (R : E →ₗᵢ[ℂ] E)
    (hA : ∀ a x, A a (R x) = R (A (!a) x))
    (hB : ∀ b x, B b (R x) = R (B (!b) x)) (a b : Bool) (x : E) :
    word A B a b (R x) = R (word A B (!a) (!b) x) := by
  change B b (A a (R x)) = R (B (!b) (A (!a) x))
  rw [hA, hB]

/-- Either vertical overlap returns from the diameter of the actual four
columns. The even part of the input is used only in the estimate. -/
theorem abs_im_vertical_le_diameter
    (A B : Bool → E →ₗᵢ[ℂ] E) (R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x)
    (hA : ∀ a x, A a (R x) = R (A (!a) x))
    (hB : ∀ b x, B b (R x) = R (B (!b) x))
    (u : E) (D : ℝ) (hD : ∀ a b c d, ‖word A B a b u - word A B c d u‖ ≤ D)
    (a : Bool) :
    |(⟪word A B a false u, word A B a true u⟫_ℂ).im| ≤
      D * D / 2 + ‖u - R u‖ * D := by
  let v : E := (1 / 2 : ℂ) • (u + R u)
  have hv : R v = v := by simp [v, map_add, hR, add_comm]
  have half_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num [norm_div]
  have hdiff : ‖u - v‖ = ‖u - R u‖ / 2 := by
    have midpoint : u - v = (1 / 2 : ℂ) • (u - R u) := by
      dsimp [v]
      module
    rw [midpoint, norm_smul, half_norm]
    ring
  have flip := word_reflects A B R hA hB
  have fixed_word (b c : Bool) : R (word A B b c v) = word A B (!b) (!c) v := by
    simpa only [hv, Bool.not_not] using (flip (!b) (!c) v).symm
  have midpoint (b c : Bool) : word A B b c v = (1 / 2 : ℂ) •
      (word A B b c u + R (word A B (!b) (!c) u)) := by
    simp only [v, map_smul, map_add, flip]
  have hDv (b c d e : Bool) : ‖word A B b c v - word A B d e v‖ ≤ D := by
    rw [midpoint b c, midpoint d e, ← smul_sub, norm_smul, half_norm]
    have rearranged :
        word A B b c u + R (word A B (!b) (!c) u) -
            (word A B d e u + R (word A B (!d) (!e) u)) =
          (word A B b c u - word A B d e u) +
            R (word A B (!b) (!c) u - word A B (!d) (!e) u) := by
      rw [map_sub]
      abel
    rw [rearranged]
    have h := norm_add_le (word A B b c u - word A B d e u)
      (R (word A B (!b) (!c) u - word A B (!d) (!e) u))
    rw [R.norm_map] at h
    linarith [hD b c d e, hD (!b) (!c) (!d) (!e)]
  have cross : (⟪word A B a false v, R (word A B a true v)⟫_ℂ).im = 0 := by
    rw [fixed_word]
    change (⟪B false (A a v), B false (A (!a) v)⟫_ℂ).im = 0
    rw [(B false).inner_map_map]
    have h := abs_im_inner_le_reflection_defect_mul (A a) (A (!a)) R (hA a)
      (by simpa only [Bool.not_not] using hA (!a)) v
    simp only [hv, sub_self, norm_zero, zero_mul] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  have even_bound := abs_im_inner_le_opposite_product R hR
    (word A B a false v) (word A B a true v) cross
  rw [fixed_word a false, fixed_word a true] at even_bound
  have even_bound' : |(⟪word A B a false v, word A B a true v⟫_ℂ).im| ≤ D * D / 2 :=
    even_bound.trans (div_le_div_of_nonneg_right
      (mul_le_mul (hDv a false (!a) true) (hDv a true (!a) false)
        (norm_nonneg _) ((norm_nonneg _).trans (hD a false a false))) (by norm_num))
  have change_bound := abs_im_inner_difference_le (word A B a false) (word A B a true) u v
  rw [hdiff] at change_bound
  have change_bound' : |(⟪word A B a false u, word A B a true u⟫_ℂ).im -
      (⟪word A B a false v, word A B a true v⟫_ℂ).im| ≤ ‖u - R u‖ * D := by
    refine change_bound.trans ?_
    calc
      _ ≤ ‖u - R u‖ / 2 * (D + D) := mul_le_mul_of_nonneg_left
        (add_le_add (hD a false a true) (hDv a false a true)) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ |(⟪word A B a false u, word A B a true u⟫_ℂ).im -
          (⟪word A B a false v, word A B a true v⟫_ℂ).im| +
        |(⟪word A B a false v, word A B a true v⟫_ℂ).im| := by
      simpa only [sub_add_cancel] using abs_add_le
        ((⟪word A B a false u, word A B a true u⟫_ℂ).im -
          (⟪word A B a false v, word A B a true v⟫_ℂ).im)
        ((⟪word A B a false v, word A B a true v⟫_ℂ).im)
    _ ≤ _ := by linarith

/-- The same diameter suffices for every imaginary pair in the frame. -/
theorem abs_im_pair_le_diameter
    (A B : Bool → E →ₗᵢ[ℂ] E) (R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x)
    (hA : ∀ a x, A a (R x) = R (A (!a) x))
    (hB : ∀ b x, B b (R x) = R (B (!b) x))
    (u : E) (D : ℝ) (hD : ∀ a b c d, ‖word A B a b u - word A B c d u‖ ≤ D)
    (a b c d : Bool) :
    |(⟪word A B a b u, word A B c d u⟫_ℂ).im| ≤
      D * D / 2 + ‖u - R u‖ * D := by
  have hnonneg : 0 ≤ D := (norm_nonneg _).trans (hD a b a b)
  have extend_bound : ‖u - R u‖ * D ≤ D * D / 2 + ‖u - R u‖ * D := by
    linarith [mul_nonneg hnonneg hnonneg]
  have flip := word_reflects A B R hA hB
  have self_im (x : E) : (⟪x, x⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) x
  by_cases first_eq : a = c
  · subst c
    cases b <;> cases d
    · rw [self_im, abs_zero]
      exact (mul_nonneg (norm_nonneg _) hnonneg).trans extend_bound
    · exact abs_im_vertical_le_diameter A B R hR hA hB u D hD a
    · rw [← inner_conj_symm (word A B a true u) (word A B a false u),
        Complex.conj_im, abs_neg]
      exact abs_im_vertical_le_diameter A B R hR hA hB u D hD a
    · rw [self_im, abs_zero]
      exact (mul_nonneg (norm_nonneg _) hnonneg).trans extend_bound
  · have first_flip : c = !a := by cases a <;> cases c <;> simp_all
    subst c
    by_cases second_eq : b = d
    · subst d
      change |(⟪B b (A a u), B b (A (!a) u)⟫_ℂ).im| ≤ _
      rw [(B b).inner_map_map]
      have horizontal := abs_im_inner_le_reflection_defect_mul (A a) (A (!a)) R (hA a)
        (by simpa only [Bool.not_not] using hA (!a)) u
      have distance := hD a b (!a) b
      change ‖B b (A a u) - B b (A (!a) u)‖ ≤ D at distance
      rw [← map_sub, (B b).norm_map] at distance
      exact horizontal.trans ((mul_le_mul_of_nonneg_left distance (norm_nonneg _)).trans
        extend_bound)
    · have second_flip : d = !b := by cases b <;> cases d <;> simp_all
      subst d
      have opposite := abs_im_inner_le_reflection_defect_mul
        (word A B a b) (word A B (!a) (!b)) R (flip a b)
        (by simpa only [Bool.not_not] using flip (!a) (!b)) u
      exact opposite.trans
        ((mul_le_mul_of_nonneg_left (hD a b (!a) (!b)) (norm_nonneg _)).trans extend_bound)

/-- Under the proposed diameter and parity caps, the real and imaginary
pair costs both fit the original per-event budget with its separate reserve. -/
theorem original_pair_budget
    (A B : Bool → E →ₗᵢ[ℂ] E) (R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x)
    (hA : ∀ a x, A a (R x) = R (A (!a) x))
    (hB : ∀ b x, B b (R x) = R (B (!b) x))
    (u : E) (hε : ‖u - R u‖ ≤ 39 / 10000)
    (hD : ∀ a b c d, ‖word A B a b u - word A B c d u‖ ≤ 1744 / 10000)
    (a b c d : Bool) :
    ‖word A B a b u - word A B c d u‖ ^ 2 / 8 + 41 / 40000 < 1 / 200 ∧
      |(⟪word A B a b u, word A B c d u⟫_ℂ).im| / 4 + 41 / 40000 < 1 / 200 := by
  have square_bound : ‖word A B a b u - word A B c d u‖ ^ 2 ≤ (1744 / 10000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hD a b c d) 2
  have imaginary := abs_im_pair_le_diameter A B R hR hA hB u (1744 / 10000) hD a b c d
  constructor <;> linarith

end SixBirdsQGGR.Integration.ReflectedJoinDiameter

#print axioms SixBirdsQGGR.Integration.ReflectedJoinDiameter.abs_im_inner_le_opposite_product
#print axioms SixBirdsQGGR.Integration.ReflectedJoinDiameter.abs_im_vertical_le_diameter
#print axioms SixBirdsQGGR.Integration.ReflectedJoinDiameter.abs_im_pair_le_diameter
#print axioms SixBirdsQGGR.Integration.ReflectedJoinDiameter.original_pair_budget
