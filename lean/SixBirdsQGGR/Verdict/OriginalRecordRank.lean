import SixBirdsQGGR.Verdict.Semantics
import SixBirdsQGGR.Foundation.HilbertSchmidt

/-! Rank bounds for physical affine records on the original reached carrier.
Both actual matrix slots and their fixed trace normalizations are retained. -/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace SixBirdsQGGR.Verdict.ConcreteSemantics.RecordRank
open Process Mediation

private abbrev NativeIndex (m : Model) :=
  Classification.Path × Fin m.core.mediatorSize

abbrev DifferenceSpace (m : Model) :=
  HS.TracelessSpace (NativeIndex m) × HS.TracelessSpace Wire

/-- The two normalization constraints remove two real directions from the
ambient Hermitian pair. This bound allows arbitrary finite mediator size. -/
theorem difference_finrank (m : Model) :
    Module.finrank ℝ (DifferenceSpace m) =
      ((4 * m.core.mediatorSize)^2 - 1) + (64^2 - 1) := by
  letI : Nonempty (Fin m.core.mediatorSize) := ⟨⟨0, m.core.mediator_positive⟩⟩
  rw [Module.finrank_prod, HS.finrank_tracelessSpace, HS.finrank_tracelessSpace]
  norm_num [NativeIndex, Classification.Path, Classification.Q, Wire, Qubit, Fintype.card_prod]

private theorem reached_normalizations (m : Model) (j : State m) :
    j.val.1.IsHermitian ∧ j.val.2.IsHermitian ∧
      Matrix.trace j.val.1 = 1 ∧ Matrix.trace j.val.2 = 4 := by
  rcases j with ⟨_, p, rfl⟩
  let native := FrozenCarrier.nativeOutput m.core p.val
  let control := FrozenCarrier.orderControl m.core p.val
  exact ⟨native.positive.isHermitian, (switch_positive p.val.target control).isHermitian,
    native.trace_one, switch_trace p.val.target p.val.target_normalized control⟩

private def toObject (m : Model) : DifferenceSpace m →ₗ[ℝ] Object m where
  toFun x := (HS.toMatrix x.1.val, HS.toMatrix x.2.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def reachedDifference (m : Model) (a b : State m) : DifferenceSpace m := by
  have ha := reached_normalizations m a
  have hb := reached_normalizations m b
  refine ⟨⟨HS.hermitianEquiv _ ⟨a.val.1 - b.val.1, ha.1.sub hb.1⟩, ?_⟩,
    ⟨HS.hermitianEquiv _ ⟨a.val.2 - b.val.2, ha.2.1.sub hb.2.1⟩, ?_⟩⟩
  · change (Matrix.trace (a.val.1 - b.val.1)).re = 0
    simp only [Matrix.trace_sub, ha.2.2.1, hb.2.2.1, sub_self, Complex.zero_re]
  · change (Matrix.trace (a.val.2 - b.val.2)).re = 0
    simp only [Matrix.trace_sub, ha.2.2.2, hb.2.2.2, sub_self, Complex.zero_re]

private theorem toObject_reachedDifference (m : Model) (a b : State m) :
    toObject m (reachedDifference m a b) = represented m a - represented m b := rfl

/-- All scores can use distinct fixed physical effects and affine offsets,
while the same reached states must supply each score. -/
theorem independent_affine_differences_le (m : Model) {p n : ℕ}
    (read : Fin p → State m → ℝ) (effect : Fin p → (Object m →ₗ[ℝ] ℝ))
    (offset : Fin p → ℝ) (a b : Fin n → State m)
    (hread : ∀ i j, read i j = effect i (represented m j) + offset i)
    (hlin : LinearIndependent ℝ (fun k i => read i (a k) - read i (b k))) :
    n ≤ Module.finrank ℝ (DifferenceSpace m) := by
  let returnMap : DifferenceSpace m →ₗ[ℝ] (Fin p → ℝ) :=
    LinearMap.pi (fun i => (effect i).comp (toObject m))
  let columns := fun k => reachedDifference m (a k) (b k)
  have he : returnMap ∘ columns = (fun k i => read i (a k) - read i (b k)) := by
    funext k i
    change effect i (toObject m (reachedDifference m (a k) (b k))) = _
    rw [toObject_reachedDifference, map_sub, hread i (a k), hread i (b k)]
    ring
  have hi : LinearIndependent ℝ (returnMap ∘ columns) := he.symm ▸ hlin
  simpa using (LinearIndependent.of_comp returnMap hi).fintype_card_le_finrank

private theorem independent_of_diagonal_error {n : ℕ}
    (data : Fin n → Fin n → ℝ) (diagonal : Fin n → ℝ) (error : ℝ)
    (hentry : ∀ row col, |data row col - (if row = col then diagonal row else 0)| ≤ error)
    (hmargin : ∀ row, (n : ℝ) * error < |diagonal row|) :
    LinearIndependent ℝ (fun col row => data row col) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro coefficient hzero index
  by_contra hnonzero
  obtain ⟨row, _, hmaximum⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin n)) (fun i => |coefficient i|)
    ⟨index, Finset.mem_univ _⟩
  have hmax (i : Fin n) : |coefficient i| ≤ |coefficient row| :=
    hmaximum i (Finset.mem_univ i)
  have hpositive : 0 < |coefficient row| :=
    lt_of_lt_of_le (abs_pos.mpr hnonzero) (hmax index)
  have heq : (∑ col, coefficient col * data row col) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      congrFun hzero row
  let perturbation := fun col => data row col - (if row = col then diagonal row else 0)
  have hsum : (∑ col, coefficient col * perturbation col) =
      -(coefficient row * diagonal row) := by
    simp [perturbation, mul_sub, Finset.sum_sub_distrib, heq, mul_ite]
  have hnorm : |coefficient row| * |diagonal row| ≤
      (n : ℝ) * (|coefficient row| * error) := calc
    _ = |∑ col, coefficient col * perturbation col| := by rw [hsum, abs_neg, abs_mul]
    _ ≤ ∑ col, |coefficient col * perturbation col| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, |coefficient row| * error := by
      apply Finset.sum_le_sum
      intro col _
      rw [abs_mul]
      exact mul_le_mul (hmax col) (hentry row col) (abs_nonneg _) (abs_nonneg _)
    _ = _ := by simp
  exact (not_lt_of_ge hnorm) (by
    calc
      (n : ℝ) * (|coefficient row| * error) = |coefficient row| * ((n : ℝ) * error) := by
        ring
      _ < _ := mul_lt_mul_of_pos_left (hmargin row) hpositive)

/-- Entrywise close realization of a diagonal source score table still
requires enough reached directions. The entry bound concerns paired scores. -/
theorem diagonal_affine_error_requires_rank (m : Model) {n : ℕ}
    (read : Fin n → State m → ℝ) (effect : Fin n → (Object m →ₗ[ℝ] ℝ))
    (offset diagonal : Fin n → ℝ) (a b : Fin n → State m) (error : ℝ)
    (hread : ∀ i j, read i j = effect i (represented m j) + offset i)
    (hentry : ∀ i k,
      |(read i (a k) - read i (b k)) - (if i = k then diagonal i else 0)| ≤ error)
    (hmargin : ∀ i, (n : ℝ) * error < |diagonal i|) :
    n ≤ Module.finrank ℝ (DifferenceSpace m) :=
  independent_affine_differences_le m read effect offset a b hread
    (independent_of_diagonal_error (fun i k => read i (a k) - read i (b k))
      diagonal error hentry hmargin)

/-- The extra affine direction accounts for raw probabilities rather than
differences. This covers one input assignment across selectable readout times. -/
theorem independent_affine_columns_le (m : Model) {p n : ℕ}
    (read : Fin p → State m → ℝ) (effect : Fin p → (Object m →ₗ[ℝ] ℝ))
    (offset : Fin p → ℝ) (anchor : State m) (a : Fin n → State m)
    (hread : ∀ i j, read i j = effect i (represented m j) + offset i)
    (hlin : LinearIndependent ℝ (fun k i => read i (a k))) :
    n ≤ Module.finrank ℝ (DifferenceSpace m) + 1 := by
  let returnMap : DifferenceSpace m × ℝ →ₗ[ℝ] (Fin p → ℝ) :=
    LinearMap.pi (fun i =>
      ((effect i).comp (toObject m)).comp (LinearMap.fst _ _ _) +
      (effect i (represented m anchor) + offset i) • LinearMap.snd _ _ _)
  let columns := fun k => (reachedDifference m (a k) anchor, (1 : ℝ))
  have he : returnMap ∘ columns = (fun k i => read i (a k)) := by
    funext k i
    change effect i (toObject m (reachedDifference m (a k) anchor)) +
      (effect i (represented m anchor) + offset i) * 1 = _
    rw [toObject_reachedDifference, map_sub, hread i (a k)]
    ring
  have hi : LinearIndependent ℝ (returnMap ∘ columns) := he.symm ▸ hlin
  simpa [Module.finrank_prod] using
    (LinearIndependent.of_comp returnMap hi).fintype_card_le_finrank

private def sandwich {ι : Type*} [Fintype ι]
    (U : CMatrix ι ι) : CMatrix ι ι →ₗ[ℝ] CMatrix ι ι where
  toFun X := U * X * Uᴴ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

private def continuation : List (KrausChannel Final) →
    (CMatrix Wire Wire →ₗ[ℝ] CMatrix Wire Wire)
  | [] => LinearMap.id
  | C :: w =>
      (continuation w).comp (∑ a, sandwich (FinalOperations.lift (C.operator a)))

private theorem continuation_apply (w : List (KrausChannel Final)) (W : CMatrix Wire Wire) :
    continuation w W = Continuation.run W w := by
  induction w generalizing W with
  | nil => rfl
  | cons C w ih =>
    simp only [continuation, LinearMap.comp_apply, LinearMap.sum_apply, sandwich,
      LinearMap.coe_mk, AddHom.coe_mk, ih, Continuation.run_cons,
      FinalOperations.apply_lift, krausMap]

private def futureLinear (m : Model) (u : List (Fin m.core.primitiveCount))
    (v : List (Fin m.contextCount)) : Object m →ₗ[ℝ] Object m :=
  ((sandwich (ProcessEmbedding.circuit m.core.alphabet u)).comp
    (LinearMap.fst _ _ _)).prod
    ((continuation (v.map m.contexts)).comp (LinearMap.snd _ _ _))

private theorem futureLinear_apply (m : Model) (u : List (Fin m.core.primitiveCount))
    (v : List (Fin m.contextCount)) (j : State m) :
    futureLinear m u v (represented m j) = futureObject m u v j := by
  exact Prod.ext rfl (continuation_apply _ _)

private def traceEffect {ι : Type*} [Fintype ι] (E : CMatrix ι ι) :
    CMatrix ι ι →ₗ[ℝ] ℝ where
  toFun X := (Matrix.trace (E * X)).re
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  map_smul' r X := by
    simp only [Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re,
      RingHom.id_apply, smul_eq_mul]

private def queryLinear (m : Model) : Query m.core → (Object m →ₗ[ℝ] ℝ)
  | .native E => (traceEffect E).comp (LinearMap.fst _ _ _)
  | .order E => (1 / 4 : ℝ) • (traceEffect E).comp (LinearMap.snd _ _ _)

private theorem queryLinear_current (m : Model) (q : Query m.core) (j : State m) :
    queryLinear m q (represented m j) = queryValue m q j := by
  cases q with
  | native E => rfl
  | order E =>
      change (1 / 4 : ℝ) * (Matrix.trace (E * j.val.2)).re =
        (Matrix.trace (E * j.val.2)).re / 4
      ring

/-- The original menu score on the two actual matrix slots after a common
native word and a common complete order-context word. -/
def futureAssay (m : Model) (u : List (Fin m.core.primitiveCount))
    (v : List (Fin m.contextCount)) (a : Assay m) (j : State m) : ℝ :=
  (a.entries.map (fun p => p.2 *
    queryLinear m (m.menu.get p.1) (futureObject m u v j))).sum

theorem futureAssay_nil (m : Model) (a : Assay m) (j : State m) :
    futureAssay m [] [] a j = assayValue m a j := by
  have h : futureObject m [] [] j = represented m j := by
    simp only [futureObject, ProcessEmbedding.circuit, Matrix.one_mul,
      Matrix.conjTranspose_one, Matrix.mul_one, List.map_nil, Continuation.run_nil]
    rfl
  simp only [futureAssay, h, queryLinear_current, assayValue]

/-- These are the actual unnormalized Born scores on the reached matrix
pair. The representation respects both original finite words. -/
theorem futureAssay_linear (m : Model) (u : List (Fin m.core.primitiveCount))
    (v : List (Fin m.contextCount)) (a : Assay m) :
    ∃ effect : Object m →ₗ[ℝ] ℝ, ∀ j, futureAssay m u v a j = effect (represented m j) := by
  let read : List (Fin m.menu.length × ℝ) → (Object m →ₗ[ℝ] ℝ) :=
    fun entries => (entries.map (fun p => p.2 • queryLinear m (m.menu.get p.1))).sum
  refine ⟨(read a.entries).comp (futureLinear m u v), ?_⟩
  intro j
  rw [LinearMap.comp_apply, futureLinear_apply]
  unfold futureAssay
  revert a
  intro a
  generalize a.entries = entries
  induction entries with
  | nil => rfl
  | cons p entries ih =>
      simp only [read, List.map_cons, List.sum_cons, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul] at ih ⊢
      rw [ih]

/-- A common native input assignment cannot realize more independent
future assay columns than the affine dimension of its frozen input. -/
theorem independent_actual_future_assay_columns_le (m : Model) {p n : ℕ}
    (u : Fin p → List (Fin m.core.primitiveCount))
    (v : Fin p → List (Fin m.contextCount)) (assay : Fin p → Assay m)
    (anchor : State m) (prepare : Fin n → State m)
    (hlin : LinearIndependent ℝ
      (fun k i => futureAssay m (u i) (v i) (assay i) (prepare k))) :
    n ≤ ((4 * m.core.mediatorSize)^2 - 1) + (64^2 - 1) + 1 := by
  choose effect heffect using
    (fun i => futureAssay_linear m (u i) (v i) (assay i))
  rw [← difference_finrank]
  exact independent_affine_columns_le m
    (fun i => futureAssay m (u i) (v i) (assay i)) effect (fun _ => 0)
    anchor prepare (fun i j => by simpa using heffect i j) hlin

end SixBirdsQGGR.Verdict.ConcreteSemantics.RecordRank

#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.RecordRank.difference_finrank
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.RecordRank.independent_affine_differences_le
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.RecordRank.diagonal_affine_error_requires_rank
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.RecordRank.independent_affine_columns_le
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.RecordRank.futureAssay_nil
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.RecordRank.futureAssay_linear
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.RecordRank.independent_actual_future_assay_columns_le
