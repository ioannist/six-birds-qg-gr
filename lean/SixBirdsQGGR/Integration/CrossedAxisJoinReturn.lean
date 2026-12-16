import SixBirdsQGGR.Integration.FixedSignJoinReturn

/-! Exact crossed-axis symmetry of the original two-join word.

Combining the mediator X-basis spin flip with the common apparatus reflection
fixes the prepared first-merge input identically, toggles the first X-controlled
join, and commutes with the second Z-controlled join. This yields:
1. Exact Pythagorean control of all diagonal pair distances:
   `‖u_{ab} - u_{(!a)(!b)}‖² + ‖(u_{ab} - u_{(!a)b}) - (u_{a(!b)} - u_{(!a)(!b)})‖² / 2
     = ‖u_{ab} - u_{(!a)b}‖² + ‖u_{ab} - u_{a(!b)}‖²`.
2. Identical vanishing of all horizontal imaginary overlaps and a uniform
   linear-in-`e₀` bound `|(⟪u_{ab}, u_{cd}⟫_ℂ).im| ≤ ‖w - R w‖ * ‖u_{ab} - u_{cd}‖`
   for every pair `(a, b), (c, d)`.
3. A sharpened fixed-sign reflection budget: with `‖w - R w‖ ≤ 39 / 10000`,
   equal later defects up to `773 / 10000` (improving `554 / 10000`) suffice
   for all fifteen original probabilities with the `41 / 40000` reserve. In
   particular, a full-state radius `3737 / 100000` about a reference of defect
   `≤ 25 / 10000` now fits the first later reflection cap directly.
-/

set_option autoImplicit false

open scoped ComplexConjugate InnerProductSpace

namespace SixBirdsQGGR.Integration.CrossedAxisJoinReturn

open FixedSignJoinReturn ReflectedJoinDiameter ReflectedJoinFrame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def pair (x y : E) : Mediator E := WithLp.toLp 2 (x, y)

/-- Mediator spin flip in the X basis, keeping the `+` component and negating `-`. -/
def spinX : Mediator E →ₗᵢ[ℂ] Mediator E :=
  (LinearIsometry.id : E →ₗᵢ[ℂ] E).withLpProdMap 2
    (LinearIsometryEquiv.neg ℂ : E ≃ₗᵢ[ℂ] E).toLinearIsometry

/-- Combined mediator spin flip and common apparatus reflection. -/
def twist (R : E →ₗᵢ[ℂ] E) : Mediator E →ₗᵢ[ℂ] Mediator E :=
  spinX.comp (labReflection R)

private def opposite (U R : E →ₗᵢ[ℂ] E) : E →ₗᵢ[ℂ] E :=
  R.comp (U.comp R)

private def signedDifference (U R : E →ₗᵢ[ℂ] E) : E →ₗ[ℂ] E :=
  U.toLinearMap - (opposite U R).toLinearMap

private theorem labReflection_involutive (R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x)
    (u : Mediator E) : labReflection R (labReflection R u) = u := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change R (R u.fst) = u.fst
    exact hR _
  · change R (R u.snd) = u.snd
    exact hR _

theorem twist_involutive (R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x) (u : Mediator E) :
    twist R (twist R u) = u := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change R (R u.fst) = u.fst
    exact hR _
  · change -R (-R u.snd) = u.snd
    rw [map_neg, hR, neg_neg]

/-- The combined reflection fixes the prepared first-merge state identically,
independent of the apparatus input defect `‖w - R w‖`. -/
theorem twist_input (R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x) (w : E) :
    twist R (input R w) = input R w := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change R ((1 / 2 : ℂ) • (w + R w)) = (1 / 2 : ℂ) • (w + R w)
    rw [map_smul, map_add, hR, add_comm]
  · change -R ((1 / 2 : ℂ) • (w - R w)) = (1 / 2 : ℂ) • (w - R w)
    rw [map_smul, map_sub, hR]
    module

private theorem twist_first (U R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x)
    (a : Bool) (u : Mediator E) :
    first U R a (twist R u) = twist R (first U R (!a) u) := by
  cases a
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change U (R u.fst) = R (R (U (R u.fst)))
      rw [hR]
    · change R (U (R (-R u.snd))) = -R (U u.snd)
      rw [map_neg, hR, map_neg, map_neg]
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change R (U (R (R u.fst))) = R (U u.fst)
      rw [hR]
    · change U (-R u.snd) = -R (R (U (R u.snd)))
      rw [map_neg, hR]

private theorem half_of_hadScale :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem second_pos (V R : E →ₗᵢ[ℂ] E) (u : Mediator E) :
    second V R false u = pair
      ((1 / 2 : ℂ) • (V (u.fst + u.snd) + opposite V R (u.fst - u.snd)))
      ((1 / 2 : ℂ) • (V (u.fst + u.snd) - opposite V R (u.fst - u.snd))) := by
  let k : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hk : k * k = (1 / 2 : ℂ) := half_of_hadScale
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change k • (V (k • (u.fst + u.snd)) + opposite V R (k • (u.fst - u.snd))) = _
    rw [map_smul, map_smul, ← smul_add, smul_smul, hk]
    rfl
  · change k • (V (k • (u.fst + u.snd)) - opposite V R (k • (u.fst - u.snd))) = _
    rw [map_smul, map_smul, ← smul_sub, smul_smul, hk]
    rfl

private theorem second_neg (V R : E →ₗᵢ[ℂ] E) (u : Mediator E) :
    second V R true u = pair
      ((1 / 2 : ℂ) • (opposite V R (u.fst + u.snd) + V (u.fst - u.snd)))
      ((1 / 2 : ℂ) • (opposite V R (u.fst + u.snd) - V (u.fst - u.snd))) := by
  let k : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hk : k * k = (1 / 2 : ℂ) := half_of_hadScale
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change k • (opposite V R (k • (u.fst + u.snd)) + V (k • (u.fst - u.snd))) = _
    rw [map_smul, map_smul, ← smul_add, smul_smul, hk]
    rfl
  · change k • (opposite V R (k • (u.fst + u.snd)) - V (k • (u.fst - u.snd))) = _
    rw [map_smul, map_smul, ← smul_sub, smul_smul, hk]
    rfl

private theorem twist_second (V R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x)
    (b : Bool) (u : Mediator E) :
    second V R b (twist R u) = twist R (second V R b u) := by
  have h1 : R u.fst + -R u.snd = R (u.fst - u.snd) := by rw [R.map_sub]; abel
  have h2 : R u.fst - -R u.snd = R (u.fst + u.snd) := by rw [R.map_add]; abel
  cases b
  · rw [second_pos, second_pos]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change (1 / 2 : ℂ) • (V (R u.fst + -R u.snd) + R (V (R (R u.fst - -R u.snd)))) =
        R ((1 / 2 : ℂ) • (V (u.fst + u.snd) + R (V (R (u.fst - u.snd)))))
      rw [h1, h2, hR, R.map_smul, R.map_add, hR, add_comm]
    · change (1 / 2 : ℂ) • (V (R u.fst + -R u.snd) - R (V (R (R u.fst - -R u.snd)))) =
        -R ((1 / 2 : ℂ) • (V (u.fst + u.snd) - R (V (R (u.fst - u.snd)))))
      rw [h1, h2, hR, R.map_smul, R.map_sub, hR]
      module
  · rw [second_neg, second_neg]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change (1 / 2 : ℂ) • (R (V (R (R u.fst + -R u.snd))) + V (R u.fst - -R u.snd)) =
        R ((1 / 2 : ℂ) • (R (V (R (u.fst + u.snd))) + V (u.fst - u.snd)))
      rw [h1, h2, hR, R.map_smul, R.map_add, hR, add_comm]
    · change (1 / 2 : ℂ) • (R (V (R (R u.fst + -R u.snd))) - V (R u.fst - -R u.snd)) =
        -R ((1 / 2 : ℂ) • (R (V (R (u.fst + u.snd))) - V (u.fst - u.snd)))
      rw [h1, h2, hR, R.map_smul, R.map_sub, hR]
      module

/-- Exact crossed-axis symmetry of the four reached word outputs: `twist R`
toggles the first (`X`-controlled) bit and leaves the second (`Z`-controlled) bit fixed. -/
theorem twist_word (U V R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x) (a b : Bool) (w : E) :
    twist R (word (first U R) (second V R) a b (input R w)) =
      word (first U R) (second V R) (!a) b (input R w) := by
  change twist R (second V R b (first U R a (input R w))) =
    second V R b (first U R (!a) (input R w))
  have hf := twist_first U R hR (!a) (input R w)
  simp only [Bool.not_not, twist_input R hR] at hf
  rw [← twist_second V R hR, ← hf]

private theorem labReflection_first (U R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x)
    (a : Bool) (u : Mediator E) :
    first U R a (labReflection R u) = labReflection R (first U R (!a) u) := by
  cases a
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change U (R u.fst) = R (R (U (R u.fst)))
      rw [hR]
    · change R (U (R (R u.snd))) = R (U u.snd)
      rw [hR]
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change R (U (R (R u.fst))) = R (U u.fst)
      rw [hR]
    · change U (R u.snd) = R (R (U (R u.snd)))
      rw [hR]

private theorem labReflection_second (V R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x)
    (b : Bool) (u : Mediator E) :
    second V R b (labReflection R u) = labReflection R (second V R (!b) u) := by
  cases b
  · dsimp only [Bool.not_false]
    rw [second_pos, second_neg]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change (1 / 2 : ℂ) • (V (R u.fst + R u.snd) + R (V (R (R u.fst - R u.snd)))) =
        R ((1 / 2 : ℂ) • (R (V (R (u.fst + u.snd))) + V (u.fst - u.snd)))
      rw [← R.map_add, ← R.map_sub, hR, R.map_smul, R.map_add, hR]
    · change (1 / 2 : ℂ) • (V (R u.fst + R u.snd) - R (V (R (R u.fst - R u.snd)))) =
        R ((1 / 2 : ℂ) • (R (V (R (u.fst + u.snd))) - V (u.fst - u.snd)))
      rw [← R.map_add, ← R.map_sub, hR, R.map_smul, R.map_sub, hR]
  · dsimp only [Bool.not_true]
    rw [second_neg, second_pos]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change (1 / 2 : ℂ) • (R (V (R (R u.fst + R u.snd))) + V (R u.fst - R u.snd)) =
        R ((1 / 2 : ℂ) • (V (u.fst + u.snd) + R (V (R (u.fst - u.snd)))))
      rw [← R.map_add, ← R.map_sub, hR, R.map_smul, R.map_add, hR]
    · change (1 / 2 : ℂ) • (R (V (R (R u.fst + R u.snd))) - V (R u.fst - R u.snd)) =
        R ((1 / 2 : ℂ) • (V (u.fst + u.snd) - R (V (R (u.fst - u.snd)))))
      rw [← R.map_add, ← R.map_sub, hR, R.map_smul, R.map_sub, hR]

/-- Exact Hilbert-space Pythagorean identity for any involutive linear isometry `T`. -/
theorem pythagorean_of_involution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗᵢ[ℂ] H) (hT : ∀ z, T (T z) = z) (x y : H) :
    ‖x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 / 2 =
      (‖x - T x‖ ^ 2 + ‖y - T y‖ ^ 2) / 2 + ‖x - y‖ ^ 2 := by
  have hswap : ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := by
    calc
      ⟪T x, y⟫_ℂ = ⟪T x, T (T y)⟫_ℂ := by rw [hT y]
      _ = ⟪x, T y⟫_ℂ := T.inner_map_map x (T y)
  have hinner : ⟪x - T x, y - T y⟫_ℂ = 2 * ⟪x, y⟫_ℂ - 2 * ⟪x, T y⟫_ℂ := by
    simp only [inner_sub_left, inner_sub_right, hswap, T.inner_map_map]
    ring
  have hre : (⟪x - T x, y - T y⟫_ℂ).re = 2 * (⟪x, y⟫_ℂ).re - 2 * (⟪x, T y⟫_ℂ).re := by
    rw [hinner]
    simp
  have h1 := norm_sub_sq (𝕜 := ℂ) x (T y)
  have h2 := norm_sub_sq (𝕜 := ℂ) x y
  have h3 := norm_sub_sq (𝕜 := ℂ) (x - T x) (y - T y)
  change ‖x - T y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (⟪x, T y⟫_ℂ).re + ‖T y‖ ^ 2 at h1
  change ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at h2
  change ‖(x - T x) - (y - T y)‖ ^ 2 =
    ‖x - T x‖ ^ 2 - 2 * (⟪x - T x, y - T y⟫_ℂ).re + ‖y - T y‖ ^ 2 at h3
  rw [T.norm_map] at h1
  rw [hre] at h3
  linarith

/-- Every horizontal pair overlap is identically real, even when `‖w - R w‖ > 0`. -/
theorem horizontal_im_zero (U V R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x)
    (a b : Bool) (w : E) :
    (⟪word (first U R) (second V R) a b (input R w),
      word (first U R) (second V R) (!a) b (input R w)⟫_ℂ).im = 0 := by
  let x := word (first U R) (second V R) a b (input R w)
  have hflip : word (first U R) (second V R) (!a) b (input R w) = twist R x :=
    (twist_word U V R hR a b w).symm
  rw [hflip]
  have hconj : conj ⟪x, twist R x⟫_ℂ = ⟪x, twist R x⟫_ℂ := by
    calc
      conj ⟪x, twist R x⟫_ℂ = ⟪twist R x, x⟫_ℂ := inner_conj_symm _ _
      _ = ⟪twist R x, twist R (twist R x)⟫_ℂ := by rw [twist_involutive R hR]
      _ = ⟪x, twist R x⟫_ℂ := (twist R).inner_map_map x (twist R x)
  have him := congrArg Complex.im hconj
  rw [Complex.conj_im] at him
  linarith

/-- Both vertical pairs share the exact same complex overlap. -/
theorem vertical_inner_eq (U V R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x) (w : E) :
    ⟪word (first U R) (second V R) false false (input R w),
      word (first U R) (second V R) false true (input R w)⟫_ℂ =
    ⟪word (first U R) (second V R) true false (input R w),
      word (first U R) (second V R) true true (input R w)⟫_ℂ := by
  have h0 := twist_word U V R hR false false w
  have h1 := twist_word U V R hR false true w
  simp only [Bool.not_false] at h0 h1
  rw [← h0, ← h1, (twist R).inner_map_map]

/-- Uniform linear-in-`e₀` imaginary bound on every pair of outputs `(a, b), (c, d)`. -/
theorem abs_im_pair_le_input_defect_mul (U V R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x)
    (w : E) (a b c d : Bool) :
    |(⟪word (first U R) (second V R) a b (input R w),
        word (first U R) (second V R) c d (input R w)⟫_ℂ).im| ≤
      ‖w - R w‖ *
        ‖word (first U R) (second V R) a b (input R w) -
          word (first U R) (second V R) c d (input R w)‖ := by
  have self_im (x : Mediator E) : (⟪x, x⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) x
  have hvert : ∀ a₀ : Bool,
      |(⟪word (first U R) (second V R) a₀ false (input R w),
          word (first U R) (second V R) a₀ true (input R w)⟫_ℂ).im| ≤
        ‖w - R w‖ *
          ‖word (first U R) (second V R) a₀ false (input R w) -
            word (first U R) (second V R) a₀ true (input R w)‖ := by
    intro a₀
    have hpair := abs_im_inner_vertical_pair_le
      (first U R false) (first U R true) (second V R false) (second V R true)
      (labReflection R) (labReflection_first U R hR false)
      (labReflection_second V R hR false) (labReflection_second V R hR true) (input R w)
    have hnorm_eq :
        ‖word (first U R) (second V R) false false (input R w) -
          word (first U R) (second V R) false true (input R w)‖ =
        ‖word (first U R) (second V R) true false (input R w) -
          word (first U R) (second V R) true true (input R w)‖ := by
      have h0 := twist_word U V R hR false false w
      have h1 := twist_word U V R hR false true w
      simp only [Bool.not_false] at h0 h1
      rw [← h0, ← h1, ← map_sub, (twist R).norm_map]
    have him_eq :
        (⟪word (first U R) (second V R) false false (input R w),
          word (first U R) (second V R) false true (input R w)⟫_ℂ).im =
        (⟪word (first U R) (second V R) true false (input R w),
          word (first U R) (second V R) true true (input R w)⟫_ℂ).im :=
      congrArg Complex.im (vertical_inner_eq U V R hR w)
    change |(⟪word (first U R) (second V R) false false (input R w),
        word (first U R) (second V R) false true (input R w)⟫_ℂ).im +
      (⟪word (first U R) (second V R) true false (input R w),
        word (first U R) (second V R) true true (input R w)⟫_ℂ).im| ≤
      ‖input R w - labReflection R (input R w)‖ *
        (‖word (first U R) (second V R) false false (input R w) -
            word (first U R) (second V R) false true (input R w)‖ +
          ‖word (first U R) (second V R) true false (input R w) -
            word (first U R) (second V R) true true (input R w)‖) at hpair
    rw [input_reflection_defect R hR] at hpair
    cases a₀
    · rw [← him_eq, ← hnorm_eq, ← two_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hpair
      linarith
    · rw [him_eq, hnorm_eq, ← two_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hpair
      linarith
  by_cases ha : a = c
  · subst c
    cases b <;> cases d
    · rw [self_im, abs_zero]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · exact hvert a
    · rw [← inner_conj_symm, Complex.conj_im, abs_neg,
        norm_sub_rev (word (first U R) (second V R) a true (input R w))]
      exact hvert a
    · rw [self_im, abs_zero]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · have hc : c = !a := by cases a <;> cases c <;> simp_all
    subst c
    by_cases hb : b = d
    · subst d
      rw [horizontal_im_zero U V R hR a b w, abs_zero]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · have hd : d = !b := by cases b <;> cases d <;> simp_all
      subst d
      have hdiag := abs_im_inner_le_reflection_defect_mul
        (word (first U R) (second V R) a b) (word (first U R) (second V R) (!a) (!b))
        (labReflection R)
        (fun x => by
          change second V R b (first U R a (labReflection R x)) =
            labReflection R (second V R (!b) (first U R (!a) x))
          rw [labReflection_first U R hR, labReflection_second V R hR])
        (fun x => by
          change second V R (!b) (first U R (!a) (labReflection R x)) =
            labReflection R (second V R b (first U R a x))
          rw [labReflection_first U R hR, labReflection_second V R hR]
          simp)
        (input R w)
      rwa [input_reflection_defect R hR] at hdiag

private theorem horizontal_distance_eq (U V R : E →ₗᵢ[ℂ] E) (a b : Bool) (w : E) :
    ‖word (first U R) (second V R) a b (input R w) -
      word (first U R) (second V R) (!a) b (input R w)‖ =
    ‖first U R false (input R w) - first U R true (input R w)‖ := by
  change ‖second V R b (first U R a (input R w)) -
    second V R b (first U R (!a) (input R w))‖ = _
  rw [← map_sub, (second V R b).norm_map]
  cases a
  · rfl
  · exact norm_sub_rev _ _

private theorem signedDifference_norm_step (U R : E →ₗᵢ[ℂ] E) (w : E) :
    ‖signedDifference U R w‖ ≤ ‖w - R w‖ + ‖U w - R (U w)‖ := by
  change ‖U w - R (U (R w))‖ ≤ _
  calc
    _ = ‖(U w - R (U w)) + (R (U w) - R (U (R w)))‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖U w - R (U w)‖ + ‖R (U w) - R (U (R w))‖ := norm_add_le _ _
    _ = _ := by rw [← map_sub, R.norm_map, ← map_sub, U.norm_map, add_comm]

private theorem vertical_distance_sq_bound (U V R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x)
    (w : E) (a : Bool) :
    ‖word (first U R) (second V R) a false (input R w) -
      word (first U R) (second V R) a true (input R w)‖ ^ 2 ≤
      (‖w - R w‖ + ‖U w - R (U w)‖ + ‖V (U w) - R (V (U w))‖) ^ 2 + ‖w - R w‖ ^ 2 := by
  have hs := vertical_distance_sq U V R hR w a
  let wp : E := (1 / 2 : ℂ) • (w + R w)
  let wm : E := (1 / 2 : ℂ) • (w - R w)
  have hsum_w : wp + wm = w := by dsimp [wp, wm]; module
  have hwm_norm : ‖wm‖ = ‖w - R w‖ / 2 := by
    dsimp [wm]
    rw [norm_smul, norm_div, norm_one, Complex.norm_ofNat]
    ring
  have ho : ‖signedDifference V R (U wm)‖ ≤ ‖w - R w‖ := by
    change ‖V (U wm) - R (V (R (U wm)))‖ ≤ _
    have h := (norm_sub_le (V (U wm)) (R (V (R (U wm))))).trans (by
      simp only [R.norm_map, V.norm_map, U.norm_map]
      linarith [hwm_norm])
    exact h
  have he : ‖signedDifference V R (U wp)‖ ≤
      ‖w - R w‖ + ‖U w - R (U w)‖ + ‖V (U w) - R (V (U w))‖ := by
    have hsplit : signedDifference V R (U w) =
        signedDifference V R (U wp) + signedDifference V R (U wm) := by
      rw [← map_add, ← map_add, hsum_w]
    have hrel : signedDifference V R (U wp) =
        signedDifference V R (U w) - signedDifference V R (U wm) := by
      rw [hsplit, add_sub_cancel_right]
    rw [hrel]
    have htri := norm_sub_le (signedDifference V R (U w)) (signedDifference V R (U wm))
    have hstep := signedDifference_norm_step V R (U w)
    linarith
  have hstep_sq : ‖signedDifference V R (U wp)‖ ^ 2 + ‖signedDifference V R (U wm)‖ ^ 2 ≤
      (‖w - R w‖ + ‖U w - R (U w)‖ + ‖V (U w) - R (V (U w))‖) ^ 2 + ‖w - R w‖ ^ 2 := by
    exact add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) he 2)
      (pow_le_pow_left₀ (norm_nonneg _) ho 2)
  exact hs.le.trans hstep_sq

/-- Pythagorean squared-distance bound for every pair of outputs `(a, b), (c, d)`
directly from the three reflection defects on the single fixed-sign history. -/
theorem pair_distance_sq_le (U V R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x)
    (w : E) (a b c d : Bool) :
    ‖word (first U R) (second V R) a b (input R w) -
      word (first U R) (second V R) c d (input R w)‖ ^ 2 ≤
      (‖w - R w‖ + ‖U w - R (U w)‖) ^ 2 +
        (‖w - R w‖ + ‖U w - R (U w)‖ + ‖V (U w) - R (V (U w))‖) ^ 2 + ‖w - R w‖ ^ 2 := by
  have hHoriz : ∀ b₀ : Bool,
      ‖word (first U R) (second V R) a b₀ (input R w) -
        word (first U R) (second V R) (!a) b₀ (input R w)‖ ^ 2 ≤
        (‖w - R w‖ + ‖U w - R (U w)‖) ^ 2 := by
    intro b₀
    rw [horizontal_distance_eq]
    have hfd := first_distance U R hR w
    have hle : ‖first U R false (input R w) - first U R true (input R w)‖ ≤
        ‖w - R w‖ + ‖U w - R (U w)‖ :=
      hfd.le.trans (signedDifference_norm_step U R w)
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hVert :
      ‖word (first U R) (second V R) a b (input R w) -
        word (first U R) (second V R) a (!b) (input R w)‖ ^ 2 ≤
        (‖w - R w‖ + ‖U w - R (U w)‖ + ‖V (U w) - R (V (U w))‖) ^ 2 + ‖w - R w‖ ^ 2 := by
    cases b
    · exact vertical_distance_sq_bound U V R hR w a
    · rw [norm_sub_rev]
      exact vertical_distance_sq_bound U V R hR w a
  by_cases ha : a = c
  · subst c
    by_cases hb : b = d
    · subst d
      rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      positivity
    · have hd : d = !b := by cases b <;> cases d <;> simp_all
      subst d
      have h0 : 0 ≤ (‖w - R w‖ + ‖U w - R (U w)‖) ^ 2 := sq_nonneg _
      linarith [hVert]
  · have hc : c = !a := by cases a <;> cases c <;> simp_all
    subst c
    by_cases hb : b = d
    · subst d
      have h0 : 0 ≤ (‖w - R w‖ + ‖U w - R (U w)‖ + ‖V (U w) - R (V (U w))‖) ^ 2 + ‖w - R w‖ ^ 2 := by
        positivity
      linarith [hHoriz b]
    · have hd : d = !b := by cases b <;> cases d <;> simp_all
      subst d
      let x := word (first U R) (second V R) a b (input R w)
      let y := word (first U R) (second V R) a (!b) (input R w)
      have hpyth := pythagorean_of_involution (twist R) (twist_involutive R hR) x y
      have hTx : twist R x = word (first U R) (second V R) (!a) b (input R w) :=
        twist_word U V R hR a b w
      have hTy : twist R y = word (first U R) (second V R) (!a) (!b) (input R w) :=
        twist_word U V R hR a (!b) w
      rw [hTx, hTy] at hpyth
      have hnonneg : 0 ≤ ‖(x - word (first U R) (second V R) (!a) b (input R w)) -
          (y - word (first U R) (second V R) (!a) (!b) (input R w))‖ ^ 2 / 2 := by positivity
      linarith [hpyth, hHoriz b, hHoriz (!b), hVert]

/-- General asymmetric fifteen-setting probability budget from three fixed-sign
reflection defects `(e0, e1, e2)`. -/
theorem original_budget_of_crossed_axis_orbit
    (U V R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x) (w : E)
    (e0 e1 e2 : ℝ)
    (h0 : ‖w - R w‖ ≤ e0)
    (h1 : ‖U w - R (U w)‖ ≤ e1)
    (h2 : ‖V (U w) - R (V (U w))‖ ≤ e2)
    (hQuad : (e0 + e1) ^ 2 + (e0 + e1 + e2) ^ 2 + e0 ^ 2 < 318 / 10000)
    (hIm : e0 ^ 2 * ((e0 + e1) ^ 2 + (e0 + e1 + e2) ^ 2 + e0 ^ 2) < (159 / 10000) ^ 2)
    (a b c d : Bool) :
    ‖word (first U R) (second V R) a b (input R w) -
      word (first U R) (second V R) c d (input R w)‖ ^ 2 / 8 + 41 / 40000 < 1 / 200 ∧
    |(⟪word (first U R) (second V R) a b (input R w),
          word (first U R) (second V R) c d (input R w)⟫_ℂ).im| / 4 +
      41 / 40000 < 1 / 200 := by
  have he0 : 0 ≤ e0 := (norm_nonneg _).trans h0
  have he1 : 0 ≤ e1 := (norm_nonneg _).trans h1
  have he2 : 0 ≤ e2 := (norm_nonneg _).trans h2
  have hdist_sq :
      ‖word (first U R) (second V R) a b (input R w) -
        word (first U R) (second V R) c d (input R w)‖ ^ 2 ≤
        (e0 + e1) ^ 2 + (e0 + e1 + e2) ^ 2 + e0 ^ 2 := by
    refine (pair_distance_sq_le U V R hR w a b c d).trans ?_
    have s1 : (‖w - R w‖ + ‖U w - R (U w)‖) ^ 2 ≤ (e0 + e1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (add_le_add h0 h1) 2
    have s2 : (‖w - R w‖ + ‖U w - R (U w)‖ + ‖V (U w) - R (V (U w))‖) ^ 2 ≤
        (e0 + e1 + e2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add h0 h1) h2) 2
    have s3 : ‖w - R w‖ ^ 2 ≤ e0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
    linarith
  constructor
  · linarith
  · have him := abs_im_pair_le_input_defect_mul U V R hR w a b c d
    have him_sq :
        |(⟪word (first U R) (second V R) a b (input R w),
            word (first U R) (second V R) c d (input R w)⟫_ℂ).im| ^ 2 ≤
          e0 ^ 2 * ((e0 + e1) ^ 2 + (e0 + e1 + e2) ^ 2 + e0 ^ 2) := by
      calc
        _ ≤ (‖w - R w‖ *
              ‖word (first U R) (second V R) a b (input R w) -
                word (first U R) (second V R) c d (input R w)‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) him 2
        _ = ‖w - R w‖ ^ 2 *
              ‖word (first U R) (second V R) a b (input R w) -
                word (first U R) (second V R) c d (input R w)‖ ^ 2 := by ring
        _ ≤ e0 ^ 2 * ((e0 + e1) ^ 2 + (e0 + e1 + e2) ^ 2 + e0 ^ 2) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h0 2) hdist_sq (sq_nonneg _) (sq_nonneg _)
    have him_lt :
        |(⟪word (first U R) (second V R) a b (input R w),
            word (first U R) (second V R) c d (input R w)⟫_ℂ).im| < 159 / 10000 := by
      nlinarith [abs_nonneg (⟪word (first U R) (second V R) a b (input R w),
        word (first U R) (second V R) c d (input R w)⟫_ℂ).im]
    linarith

/-- Symmetric crossed-axis budget: with `e₀ ≤ 39/10000`, equal later reflection
defects up to `773/10000` (up from `554/10000`) suffice for all fifteen
original probabilities with the `41/40000` reserve. -/
theorem original_budget_of_crossed_axis_symmetric
    (U V R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x) (w : E)
    (h0 : ‖w - R w‖ ≤ 39 / 10000)
    (h1 : ‖U w - R (U w)‖ ≤ 773 / 10000)
    (h2 : ‖V (U w) - R (V (U w))‖ ≤ 773 / 10000)
    (a b c d : Bool) :
    ‖word (first U R) (second V R) a b (input R w) -
      word (first U R) (second V R) c d (input R w)‖ ^ 2 / 8 + 41 / 40000 < 1 / 200 ∧
    |(⟪word (first U R) (second V R) a b (input R w),
          word (first U R) (second V R) c d (input R w)⟫_ℂ).im| / 4 +
      41 / 40000 < 1 / 200 := by
  exact original_budget_of_crossed_axis_orbit U V R hR w
    (39 / 10000) (773 / 10000) (773 / 10000) h0 h1 h2
    (by norm_num) (by norm_num) a b c d

/-- Direct return from a full-state radius comparison at the first later cut:
a vector within `3737/100000` of a reference of reflection defect `≤ 25/10000`
clears the first later reflection cap directly without an independent
reflection-changing commutator estimate. -/
theorem original_budget_of_full_radius_first_cut
    (U V R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x) (w v1 : E)
    (h0 : ‖w - R w‖ ≤ 39 / 10000)
    (hRadius1 : ‖U w - v1‖ ≤ 3737 / 100000)
    (hRef1 : ‖v1 - R v1‖ ≤ 25 / 10000)
    (h2 : ‖V (U w) - R (V (U w))‖ ≤ 773 / 10000)
    (a b c d : Bool) :
    ‖word (first U R) (second V R) a b (input R w) -
      word (first U R) (second V R) c d (input R w)‖ ^ 2 / 8 + 41 / 40000 < 1 / 200 ∧
    |(⟪word (first U R) (second V R) a b (input R w),
          word (first U R) (second V R) c d (input R w)⟫_ℂ).im| / 4 +
      41 / 40000 < 1 / 200 := by
  have h1 : ‖U w - R (U w)‖ ≤ 773 / 10000 := by
    have htri : ‖U w - R (U w)‖ ≤ 2 * ‖U w - v1‖ + ‖v1 - R v1‖ := by
      calc
        ‖U w - R (U w)‖ = ‖(U w - v1) + (v1 - R v1) + (R v1 - R (U w))‖ := by
          congr 1; abel
        _ ≤ ‖(U w - v1) + (v1 - R v1)‖ + ‖R v1 - R (U w)‖ := norm_add_le _ _
        _ ≤ ‖U w - v1‖ + ‖v1 - R v1‖ + ‖R v1 - R (U w)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
        _ = 2 * ‖U w - v1‖ + ‖v1 - R v1‖ := by
          rw [← map_sub, R.norm_map, norm_sub_rev v1 (U w)]
          ring
    linarith
  exact original_budget_of_crossed_axis_symmetric U V R hR w h0 h1 h2 a b c d

end SixBirdsQGGR.Integration.CrossedAxisJoinReturn

#print axioms SixBirdsQGGR.Integration.CrossedAxisJoinReturn.twist_involutive
#print axioms SixBirdsQGGR.Integration.CrossedAxisJoinReturn.twist_input
#print axioms SixBirdsQGGR.Integration.CrossedAxisJoinReturn.twist_word
#print axioms SixBirdsQGGR.Integration.CrossedAxisJoinReturn.pythagorean_of_involution
#print axioms SixBirdsQGGR.Integration.CrossedAxisJoinReturn.horizontal_im_zero
#print axioms SixBirdsQGGR.Integration.CrossedAxisJoinReturn.vertical_inner_eq
#print axioms SixBirdsQGGR.Integration.CrossedAxisJoinReturn.abs_im_pair_le_input_defect_mul
#print axioms SixBirdsQGGR.Integration.CrossedAxisJoinReturn.pair_distance_sq_le
#print axioms SixBirdsQGGR.Integration.CrossedAxisJoinReturn.original_budget_of_crossed_axis_orbit
#print axioms SixBirdsQGGR.Integration.CrossedAxisJoinReturn.original_budget_of_crossed_axis_symmetric
#print axioms SixBirdsQGGR.Integration.CrossedAxisJoinReturn.original_budget_of_full_radius_first_cut
