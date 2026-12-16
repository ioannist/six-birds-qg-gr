import SixBirdsQGGR.Integration.ReflectedJoinDiameter
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The measured two-join word can be bounded using one fixed-sign trajectory. -/

set_option autoImplicit false

open scoped InnerProductSpace

namespace SixBirdsQGGR.Integration.FixedSignJoinReturn

open ReflectedJoinDiameter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Mediator (E : Type*) := WithLp 2 (E × E)

private def pack (x y : E) : Mediator E := WithLp.toLp 2 (x,y)

private noncomputable def positive (R : E →ₗᵢ[ℂ] E) (w : E) : E :=
  (1 / 2 : ℂ) • (w + R w)

private noncomputable def negative (R : E →ₗᵢ[ℂ] E) (w : E) : E :=
  (1 / 2 : ℂ) • (w - R w)

private theorem parity_sum (R : E →ₗᵢ[ℂ] E) (w : E) :
    positive R w + negative R w = w := by
  unfold positive negative
  module

private theorem positive_fixed (R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x) (w : E) :
    R (positive R w) = positive R w := by
  simp [positive, map_add, hR, add_comm]

private theorem negative_flipped (R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x) (w : E) :
    R (negative R w) = -negative R w := by
  simp only [negative, map_smul, map_sub, hR]
  module

private theorem negative_norm (R : E →ₗᵢ[ℂ] E) (w : E) :
    ‖negative R w‖ = ‖w - R w‖ / 2 := by
  rw [negative, norm_smul, norm_div, norm_one, Complex.norm_ofNat]
  ring

private def other (U R : E →ₗᵢ[ℂ] E) : E →ₗᵢ[ℂ] E := R.comp (U.comp R)

private def diff (U R : E →ₗᵢ[ℂ] E) : E →ₗ[ℂ] E := U.toLinearMap - (other U R).toLinearMap

private theorem diff_apply (U R : E →ₗᵢ[ℂ] E) (w : E) :
    diff U R w = U w - R (U (R w)) := rfl

private theorem diff_norm_step (U R : E →ₗᵢ[ℂ] E) (w : E) :
    ‖diff U R w‖ ≤ ‖w - R w‖ + ‖U w - R (U w)‖ := by
  rw [diff_apply]
  calc
    _ = ‖(U w - R (U w)) + (R (U w) - R (U (R w)))‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖U w - R (U w)‖ + ‖R (U w) - R (U (R w))‖ := norm_add_le _ _
    _ = _ := by rw [← map_sub, R.norm_map, ← map_sub, U.norm_map, add_comm]

private theorem diff_norm_le (U R : E →ₗᵢ[ℂ] E) (w : E) :
    ‖diff U R w‖ ≤ 2 * ‖w‖ := by
  rw [diff_apply]
  exact (norm_sub_le _ _).trans (by simp [two_mul])

private theorem diff_reflect (U R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x) (w : E) :
    diff U R (R w) = -R (diff U R w) := by
  simp [diff_apply, map_sub, hR, neg_sub]

private noncomputable def hadScale : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private theorem hadScale_norm_sq : ‖hadScale‖ ^ 2 = (1/2 : ℝ) := by
  have h : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  rw [hadScale, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h),
    inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

private noncomputable def hadamard : Mediator E →ₗᵢ[ℂ] Mediator E where
  toFun u := pack (hadScale • (u.fst + u.snd)) (hadScale • (u.fst - u.snd))
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change hadScale • ((x.fst + y.fst) + (x.snd + y.snd)) =
        hadScale • (x.fst + x.snd) + hadScale • (y.fst + y.snd)
      module
    · change hadScale • ((x.fst + y.fst) - (x.snd + y.snd)) =
        hadScale • (x.fst - x.snd) + hadScale • (y.fst - y.snd)
      module
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change hadScale • (c • x.fst + c • x.snd) = c • (hadScale • (x.fst + x.snd))
      module
    · change hadScale • (c • x.fst - c • x.snd) = c • (hadScale • (x.fst - x.snd))
      module
  norm_map' u := by
    change ‖pack (hadScale • (u.fst + u.snd)) (hadScale • (u.fst - u.snd))‖ = ‖u‖
    have h := parallelogram_law_with_norm ℂ u.fst u.snd
    have eqsq : ‖pack (hadScale • (u.fst + u.snd))
        (hadScale • (u.fst - u.snd))‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 u]
      change ‖hadScale • (u.fst + u.snd)‖ ^ 2 + ‖hadScale • (u.fst - u.snd)‖ ^ 2 = _
      simp only [norm_smul, mul_pow, hadScale_norm_sq]
      linarith
    nlinarith [norm_nonneg (pack (hadScale • (u.fst + u.snd))
      (hadScale • (u.fst - u.snd))), norm_nonneg u]

/-- The original correlated first merge, in the mediator's X basis. -/
noncomputable def input (R : E →ₗᵢ[ℂ] E) (w : E) : Mediator E :=
  pack (positive R w) (negative R w)

/-- The same lab reflection on each mediator component. -/
def labReflection (R : E →ₗᵢ[ℂ] E) : Mediator E →ₗᵢ[ℂ] Mediator E :=
  R.withLpProdMap 2 R

/-- The two choices for the same first, X-controlled join. -/
def first (U R : E →ₗᵢ[ℂ] E) (b : Bool) : Mediator E →ₗᵢ[ℂ] Mediator E :=
  if b then (other U R).withLpProdMap 2 U else U.withLpProdMap 2 (other U R)

/-- The original second join retains its Z control, expressed in the X basis. -/
noncomputable def second (U R : E →ₗᵢ[ℂ] E) (b : Bool) : Mediator E →ₗᵢ[ℂ] Mediator E :=
  hadamard.comp ((first U R b).comp hadamard)

private theorem lab_on_pack (R : E →ₗᵢ[ℂ] E) (x y : E) :
    labReflection R (pack x y) = pack (R x) (R y) := rfl

private theorem reflect_first (U R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x)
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

private theorem reflect_hadamard (R : E →ₗᵢ[ℂ] E) (u : Mediator E) :
    hadamard (labReflection R u) = labReflection R (hadamard u) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change hadScale • (R u.fst + R u.snd) = R (hadScale • (u.fst + u.snd))
    rw [map_smul, map_add]
  · change hadScale • (R u.fst - R u.snd) = R (hadScale • (u.fst - u.snd))
    rw [map_smul, map_sub]

/-- The original merge and all subsequent isometric outputs retain the incoming norm. -/
theorem norm_input (R : E →ₗᵢ[ℂ] E) (w : E) : ‖input R w‖ = ‖w‖ := by
  have eqsq : ‖input R w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [input, WithLp.prod_norm_sq_eq_of_L2]
    change ‖positive R w‖ ^ 2 + ‖negative R w‖ ^ 2 = _
    simp only [positive, negative, norm_smul, mul_pow]
    have half : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num [norm_div]
    rw [half]
    have h := parallelogram_law_with_norm ℂ w (R w)
    rw [R.norm_map] at h
    linarith
  nlinarith [norm_nonneg (input R w), norm_nonneg w]

/-- Exact input parity, before any comparison transport. -/
theorem input_reflection_defect (R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x) (w : E) :
    ‖input R w - labReflection R (input R w)‖ = ‖w - R w‖ := by
  have eqsq : ‖input R w - labReflection R (input R w)‖ ^ 2 = ‖w - R w‖ ^ 2 := by
    rw [input, lab_on_pack, positive_fixed R hR, negative_flipped R hR,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖positive R w - positive R w‖ ^ 2 +
      ‖negative R w - -negative R w‖ ^ 2 = _
    rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, sub_neg_eq_add,
      ← two_smul ℂ (negative R w), norm_smul, Complex.norm_ofNat, negative_norm]
    ring
  nlinarith [norm_nonneg (input R w - labReflection R (input R w)), norm_nonneg (w - R w)]

private theorem first_distance_sq (U R : E →ₗᵢ[ℂ] E) (w : E) :
    ‖first U R false (input R w) - first U R true (input R w)‖ ^ 2 =
      ‖diff U R (positive R w)‖ ^ 2 + ‖diff U R (negative R w)‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖diff U R (positive R w)‖ ^ 2 +
    ‖other U R (negative R w) - U (negative R w)‖ ^ 2 = _
  rw [norm_sub_rev, diff_apply]
  rfl

private theorem second_distance_sq (U R : E →ₗᵢ[ℂ] E) (u : Mediator E) :
    ‖second U R false u - second U R true u‖ ^ 2 =
      ‖diff U R u.fst‖ ^ 2 + ‖diff U R u.snd‖ ^ 2 := by
  change ‖hadamard (first U R false (hadamard u)) -
    hadamard (first U R true (hadamard u))‖ ^ 2 = _
  rw [← map_sub, LinearIsometry.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  change ‖diff U R (hadScale • (u.fst + u.snd))‖ ^ 2 +
    ‖other U R (hadScale • (u.fst - u.snd)) - U (hadScale • (u.fst - u.snd))‖ ^ 2 = _
  rw [norm_sub_rev]
  change ‖diff U R (hadScale • (u.fst + u.snd))‖ ^ 2 +
    ‖diff U R (hadScale • (u.fst - u.snd))‖ ^ 2 = _
  simp only [map_smul, map_add, map_sub, norm_smul, mul_pow, hadScale_norm_sq]
  linarith [parallelogram_law_with_norm ℂ (diff U R u.fst) (diff U R u.snd)]

/-- The horizontal distance is exactly the first signed difference on one
component of the prepared merge. -/
theorem first_distance (U R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x) (w : E) :
    ‖first U R false (input R w) - first U R true (input R w)‖ = ‖diff U R w‖ := by
  have hp : diff U R (positive R w) = (1 / 2 : ℂ) • (diff U R w + diff U R (R w)) := by
    simp [positive]
  have hm : diff U R (negative R w) = (1 / 2 : ℂ) • (diff U R w - diff U R (R w)) := by
    simp [negative]
  have eqsq : ‖first U R false (input R w) - first U R true (input R w)‖ ^ 2 =
      ‖diff U R w‖ ^ 2 := by
    rw [first_distance_sq, hp, hm]
    simp only [norm_smul, mul_pow]
    have half : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num [norm_div]
    rw [half, diff_reflect U R hR]
    have h := parallelogram_law_with_norm ℂ (diff U R w) (-R (diff U R w))
    rw [norm_neg, R.norm_map] at h
    linarith
  nlinarith [norm_nonneg (first U R false (input R w) - first U R true (input R w)),
    norm_nonneg (diff U R w)]

private theorem reflected_sign_norm (U V R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x)
    (x : E) (hx : R x = x ∨ R x = -x) :
    ‖diff V R (other U R x)‖ = ‖diff V R (U x)‖ := by
  change ‖diff V R (R (U (R x)))‖ = ‖diff V R (U x)‖
  rw [diff_reflect V R hR, norm_neg, R.norm_map]
  rcases hx with hx | hx
  · rw [hx]
  · rw [hx, map_neg, map_neg, norm_neg]

/-- Either vertical distance uses the same even/odd pieces of the fixed
first output. This retains the odd piece of the actual prepared merge. -/
theorem vertical_distance_sq (U V R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x)
    (w : E) (a : Bool) :
    ‖word (first U R) (second V R) a false (input R w) -
      word (first U R) (second V R) a true (input R w)‖ ^ 2 =
      ‖diff V R (U (positive R w))‖ ^ 2 + ‖diff V R (U (negative R w))‖ ^ 2 := by
  change ‖second V R false (first U R a (input R w)) -
    second V R true (first U R a (input R w))‖ ^ 2 = _
  rw [second_distance_sq]
  cases a
  · change ‖diff V R (U (positive R w))‖ ^ 2 +
      ‖diff V R (other U R (negative R w))‖ ^ 2 = _
    rw [reflected_sign_norm U V R hR _ (Or.inr (negative_flipped R hR w))]
  · change ‖diff V R (other U R (positive R w))‖ ^ 2 +
      ‖diff V R (U (negative R w))‖ ^ 2 = _
    rw [reflected_sign_norm U V R hR _ (Or.inl (positive_fixed R hR w))]

/-- One autonomous fixed-sign orbit is sufficient to bound the original
four-output diameter with its unmodified two controlled operations. -/
theorem diameter_of_fixed_sign_orbit
    (U V R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x) (w : E)
    (h0 : ‖w - R w‖ ≤ 39 / 10000)
    (h1 : ‖U w - R (U w)‖ ≤ 554 / 10000)
    (h2 : ‖V (U w) - R (V (U w))‖ ≤ 554 / 10000)
    (a b c d : Bool) :
    ‖word (first U R) (second V R) a b (input R w) -
      word (first U R) (second V R) c d (input R w)‖ ≤ 1744 / 10000 := by
  let x := input R w
  let A := first U R
  let B := second V R
  have hA : ∀ a c : Bool, ‖A a x - A c x‖ ≤ 593 / 10000 := by
    intro a c
    have step := diff_norm_step U R w
    have hb : ‖A false x - A true x‖ ≤ 593 / 10000 := by
      change ‖first U R false (input R w) - first U R true (input R w)‖ ≤ _
      rw [first_distance U R hR]
      linarith
    cases a <;> cases c <;> norm_num [norm_sub_rev, hb]
  have hB : ∀ a b d : Bool, ‖B b (A a x) - B d (A a x)‖ ≤ 1151 / 10000 := by
    intro a b d
    have ho : ‖diff V R (U (negative R w))‖ ≤ 39 / 10000 := by
      have h := diff_norm_le V R (U (negative R w))
      rw [U.norm_map, negative_norm] at h
      linarith
    have he : ‖diff V R (U (positive R w))‖ ≤ 1147 / 10000 := by
      have hsum : diff V R (U w) =
          diff V R (U (positive R w)) + diff V R (U (negative R w)) := by
        rw [← map_add, ← map_add, parity_sum R w]
      have rel : diff V R (U (positive R w)) =
          diff V R (U w) - diff V R (U (negative R w)) := by
        rw [hsum, add_sub_cancel_right]
      rw [rel]
      have h := norm_sub_le (diff V R (U w)) (diff V R (U (negative R w)))
      linarith [diff_norm_step V R (U w)]
    have hb : ‖B false (A a x) - B true (A a x)‖ ≤ 1151 / 10000 := by
      have hs := vertical_distance_sq U V R hR w a
      change ‖B false (A a x) - B true (A a x)‖ ^ 2 = _ at hs
      have se := pow_le_pow_left₀ (norm_nonneg _) he 2
      have so := pow_le_pow_left₀ (norm_nonneg _) ho 2
      nlinarith
    cases b <;> cases d <;> norm_num [norm_sub_rev, hb]
  change ‖B b (A a x) - B d (A c x)‖ ≤ _
  calc
    _ = ‖(B b (A a x) - B b (A c x)) + (B b (A c x) - B d (A c x))‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ ‖B b (A a x) - B b (A c x)‖ + ‖B b (A c x) - B d (A c x)‖ := norm_add_le _ _
    _ ≤ _ := by rw [← map_sub, (B b).norm_map]; linarith [hA a c, hB c b d]

/-- Return to the unchanged pair budget of the fifteen-setting experiment. -/
theorem original_budget_of_fixed_sign_orbit
    (U V R : E →ₗᵢ[ℂ] E) (hR : ∀ x, R (R x) = x) (w : E)
    (h0 : ‖w - R w‖ ≤ 39 / 10000)
    (h1 : ‖U w - R (U w)‖ ≤ 554 / 10000)
    (h2 : ‖V (U w) - R (V (U w))‖ ≤ 554 / 10000)
    (a b c d : Bool) :
    ‖word (first U R) (second V R) a b (input R w) -
      word (first U R) (second V R) c d (input R w)‖ ^ 2 / 8 + 41 / 40000 < 1 / 200 ∧
    |(⟪word (first U R) (second V R) a b (input R w),
          word (first U R) (second V R) c d (input R w)⟫_ℂ).im| / 4 +
      41 / 40000 < 1 / 200 := by
  apply original_pair_budget (first U R) (second V R) (labReflection R)
  · intro x
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change R (R x.fst) = x.fst
      exact hR _
    · change R (R x.snd) = x.snd
      exact hR _
  · exact reflect_first U R hR
  · intro b x
    change hadamard (first V R b (hadamard (labReflection R x))) =
      labReflection R (hadamard (first V R (!b) (hadamard x)))
    rw [reflect_hadamard, reflect_first V R hR, reflect_hadamard]
  · rw [input_reflection_defect R hR]
    exact h0
  · exact diameter_of_fixed_sign_orbit U V R hR w h0 h1 h2

end SixBirdsQGGR.Integration.FixedSignJoinReturn

#print axioms SixBirdsQGGR.Integration.FixedSignJoinReturn.norm_input
#print axioms SixBirdsQGGR.Integration.FixedSignJoinReturn.input_reflection_defect
#print axioms SixBirdsQGGR.Integration.FixedSignJoinReturn.first_distance
#print axioms SixBirdsQGGR.Integration.FixedSignJoinReturn.vertical_distance_sq
#print axioms SixBirdsQGGR.Integration.FixedSignJoinReturn.diameter_of_fixed_sign_orbit
#print axioms SixBirdsQGGR.Integration.FixedSignJoinReturn.original_budget_of_fixed_sign_orbit
