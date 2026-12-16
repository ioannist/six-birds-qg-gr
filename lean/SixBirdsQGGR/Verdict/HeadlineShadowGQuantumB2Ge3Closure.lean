import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Closing

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Closure

open FrozenCarrier Semantics ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGQuantumContext HeadlineShadowGDecision
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQFTExclusion

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- A component permutation controls the mediator support of every matter block. -/
def PermutesGraphComponents {M : Type*} (H : CMatrix M M) (hH : H.IsHermitian)
    (W : CMatrix (Whole M) (Whole M)) (π : Equiv.Perm (GraphComp H hH)) : Prop :=
  ∀ (p q : Path) (i j : M), compOf H hH i ≠ π (compOf H hH j) → W (p, i) (q, j) = 0

private theorem compressedEffect_eq_zero_outside_input_component
    {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian)
    (ω : CMatrix Path Path) (W : CMatrix (Whole M) (Whole M))
    (π : Equiv.Perm (GraphComp H hH)) (hπ : PermutesGraphComponents H hH W π)
    (k i j : M) (hi : compOf H hH i ≠ π.symm (compOf H hH k)) :
    compressedEffect ω W k i j = 0 := by
  have hi' : compOf H hH k ≠ π (compOf H hH i) :=
    fun h => hi ((π.symm_apply_eq.mpr h).symm)
  unfold compressedEffect
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  rw [Matrix.mul_apply]
  suffices hz : ∑ x : Whole M,
      (Wᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ))) (q, i) x *
        W x (p, j) = 0 by rw [hz, mul_zero]
  refine Finset.sum_eq_zero fun ⟨r, l⟩ _ => ?_
  rw [Matrix.mul_apply]
  suffices hz : ∑ x : Whole M, Wᴴ (q, i) x *
      ((1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ)) x (r, l) = 0 by
    rw [hz, zero_mul]
  refine Finset.sum_eq_zero fun ⟨s, m⟩ _ => ?_
  by_cases hm : m = k
  · subst m
    simp [Matrix.conjTranspose_apply, hπ s q k i hi']
  · simp [Matrix.kroneckerMap_apply, Ne.symm hm]

/-- With edges in two components, every component-permuting group element has
diagonal population effects. -/
theorem ctx_component_permutation_effects_diagonal
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hTwo : ∃ a b c d, H a b ≠ 0 ∧ H c d ≠ 0 ∧ ¬ graphReach H a c)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (π : Equiv.Perm (GraphComp H hH)) (hπ : PermutesGraphComponents H hH W π) :
    ∀ k i j, i ≠ j → compressedEffect ctx.ω.matrix W k i j = 0 := by
  obtain ⟨a, b, c, d, hab, hcd, hSep⟩ := hTwo
  have hNe : H ≠ 0 := fun h => hab (by rw [h]; rfl)
  intro k i j hij
  let r := π.symm (compOf H hH k)
  have hedge : ∃ u v, H u v ≠ 0 ∧ compOf H hH u ≠ r := by
    by_cases ha : compOf H hH a = r
    · exact ⟨c, d, hcd, fun hc => hSep ((compOf_eq_iff H hH a c).mp (ha.trans hc.symm))⟩
    · exact ⟨a, b, hab, ha⟩
  obtain ⟨u, v, huv, hout⟩ := hedge
  have huv' : u ≠ v := fun h => huv (h ▸ hDiag v)
  obtain ⟨δ, z, hForm⟩ := compressedEffect_in_L_real ctx H hH hDiag hNe hKern W hW k
  have hzero := compressedEffect_eq_zero_outside_input_component H hH ctx.ω.matrix W π hπ k u v hout
  have hz : (z : ℂ) = 0 := by
    rw [hForm] at hzero
    exact (mul_eq_zero.mp (by simpa [Matrix.diagonal_apply_ne _ huv'] using hzero)).resolve_right huv
  simp [hForm, hz, Matrix.diagonal_apply_ne _ hij]

/-- The defining strict-B2 terminal matrix cannot permute components when
two distinct components contain edges. -/
theorem ctx_strictB2_terminal_not_component_monomial
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hTwo : ∃ a b c d, H a b ≠ 0 ∧ H c d ≠ 0 ∧ ¬ graphReach H a c) :
    ¬ ∃ π, PermutesGraphComponents H hH ctx.T π := by
  rintro ⟨π, hπ⟩
  have hB1 := (isDiagonalB1_iff_effects_diag ctx).mpr
    (ctx_component_permutation_effects_diagonal ctx H hH hDiag hKern hTwo ctx.T ctx.hT_mem π hπ)
  obtain ⟨a, b, _, _, hab, _, _⟩ := hTwo
  have hab' : a ≠ b := fun h => hab (h ▸ hDiag b)
  exact hab (by simpa only [trace_mul_matUnit] using ((hKern _).mp (hB1 b a hab'.symm)).2)

private theorem component_card_eq_of_permutation
    {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian)
    (W : CMatrix (Whole M) (Whole M)) (hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1)
    (π : Equiv.Perm (GraphComp H hH)) (hπ : PermutesGraphComponents H hH W π)
    (r : GraphComp H hH) :
    (compSet H hH r).card = (compSet H hH (π r)).card := by
  let P (s : GraphComp H hH) : CMatrix (Whole M) (Whole M) :=
    Matrix.diagonal (fun x => if compOf H hH x.2 = s then 1 else 0)
  have hmove : W * P r = P (π r) * W := by
    ext ⟨p, i⟩ ⟨q, j⟩
    simp only [P, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hj : compOf H hH j = r
    · by_cases hi : compOf H hH i = π r
      · simp [hj, hi]
      · simp [hj, hi, hπ p q i j (by simpa [hj] using hi)]
    · by_cases hi : compOf H hH i = π r
      · have hne : compOf H hH i ≠ π (compOf H hH j) :=
          fun h => hj (π.injective (h.symm.trans hi))
        simp [hj, hi, hπ p q i j hne]
      · simp [hj, hi]
  have htrace : (P r).trace = (P (π r)).trace := calc
    (P r).trace = ((Wᴴ * W) * P r).trace := by rw [hW.1, Matrix.one_mul]
    _ = ((W * P r) * Wᴴ).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm Wᴴ]
    _ = (P (π r)).trace := by rw [hmove, Matrix.mul_assoc, hW.2, Matrix.mul_one]
  have hcard (s : GraphComp H hH) : (P s).trace = (4 : ℂ) * ((compSet H hH s).card : ℂ) := by
    simp only [P, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply]
    rw [Fintype.sum_prod_type]
    have hPathCard : (Finset.univ : Finset Path).card = 4 := by decide
    simp [compSet, hPathCard, nsmul_eq_mul]
  rw [hcard, hcard] at htrace
  exact_mod_cast (mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) htrace)

/-- A unitary component permutation fixes the unique edge-bearing component
of a graph whose other vertices are isolated. -/
theorem unitary_component_permutation_fixes_unique_edge_component
    {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (r : GraphComp H hH)
    (hEdge : ∃ a b, compOf H hH a = r ∧ H a b ≠ 0)
    (hUnique : ∀ i j, H i j ≠ 0 → compOf H hH i = r)
    (W : CMatrix (Whole M) (Whole M)) (hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1)
    (π : Equiv.Perm (GraphComp H hH)) (hπ : PermutesGraphComponents H hH W π) :
    π r = r := by
  obtain ⟨a, b, ha, hab⟩ := hEdge
  have hab' : a ≠ b := fun h => hab (h ▸ hDiag b)
  have hb : compOf H hH b = r :=
    ((compOf_eq_iff H hH a b).mpr (Relation.ReflTransGen.single ⟨hab', hab⟩)).symm.trans ha
  have hlarge : 2 ≤ (compSet H hH r).card := by
    have hsub : ({a, b} : Finset M) ⊆ compSet H hH r := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp [compSet, ha]
      · obtain rfl := Finset.mem_singleton.mp hi
        simp [compSet, hb]
    simpa [hab'] using Finset.card_le_card hsub
  by_contra hne
  obtain ⟨i, hi⟩ := compOf_surjective H hH (π r)
  have hset : compSet H hH (π r) = {i} := by
    ext j
    simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      have hrch := (compOf_eq_iff H hH i j).mp (hi.trans hj.symm)
      cases hrch with
      | refl => rfl
      | tail hpath hedge =>
        exact (hne (hi.symm.trans (((compOf_eq_iff H hH _ _).mpr hpath).trans
          (hUnique _ _ hedge.2)))).elim
    · rintro rfl
      exact hi
  have heq := component_card_eq_of_permutation H hH W hW π hπ r
  rw [hset, Finset.card_singleton] at heq
  omega

private def matterOutputPTTrace {M : Type*} [Fintype M]
    (ω Q : CMatrix Path Path) (W : CMatrix (Whole M) (Whole M)) :
    CMatrix M M →ₗ[ℂ] ℂ where
  toFun X := Matrix.trace (Q * Classification.partialTranspose
    (partialTraceRight (W * (ω ⊗ₖ X) * Wᴴ)))
  map_add' X Y := by
    simp only [Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul]
    change Matrix.trace (Q * Classification.partialTranspose
      (partialTraceRightLinear M ((W * (ω ⊗ₖ X)) * Wᴴ + (W * (ω ⊗ₖ Y)) * Wᴴ))) = _
    rw [map_add]
    have hPT (A D : CMatrix Path Path) :
        Classification.partialTranspose (A + D) =
          Classification.partialTranspose A + Classification.partialTranspose D := by
      ext p q
      rfl
    rw [hPT, Matrix.mul_add, Matrix.trace_add]
    rfl
  map_smul' z X := by
    simp only [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
    change Matrix.trace (Q * Classification.partialTranspose
      (partialTraceRightLinear M (z • ((W * (ω ⊗ₖ X)) * Wᴴ)))) = _
    rw [map_smul]
    have hPT (A : CMatrix Path Path) :
        Classification.partialTranspose (z • A) = z • Classification.partialTranspose A := by
      ext p q
      rfl
    rw [hPT, Matrix.mul_smul, Matrix.trace_smul]
    rfl

/-- Trace dual of a matter observable on the partial transpose of the returned state. -/
def pullbackPTEffect {M : Type*} [Fintype M] [DecidableEq M]
    (ω Q : CMatrix Path Path) (W : CMatrix (Whole M) (Whole M)) : CMatrix M M :=
  fun i j => matterOutputPTTrace ω Q W (Matrix.single j i 1)

/-- The pullback tests the actual output of the same word and the same input. -/
theorem trace_pullbackPTEffect {M : Type*} [Fintype M] [DecidableEq M]
    (ω Q : CMatrix Path Path) (W : CMatrix (Whole M) (Whole M)) (X : CMatrix M M) :
    Matrix.trace (pullbackPTEffect ω Q W * X) =
      Matrix.trace (Q * Classification.partialTranspose (partialTraceRight (W * (ω ⊗ₖ X) * Wᴴ))) := by
  let f := matterOutputPTTrace ω Q W
  change Matrix.trace (pullbackPTEffect ω Q W * X) = f X
  conv_rhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pullbackPTEffect]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (X i j) = X i j • Matrix.single i j 1 by
    ext a b
    simp [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul, mul_ite]]
  change f (Matrix.single i j 1) * X i j = f (X i j • Matrix.single i j 1)
  rw [map_smul, smul_eq_mul, mul_comm]

/-- The full matter annihilation law puts every native pullback in the strict
shadow space. The observable can depend on the returned state. -/
theorem ctx_pullbackPTEffect_in_strictB2L
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (Q : CMatrix Path Path) :
    InStrictB2L H (pullbackPTEffect ctx.ω.matrix Q W) := by
  apply mem_L_complex_of_ann_kern H hDiag hNe
  intro X hXd hTrH
  rw [trace_pullbackPTEffect, (ctx.hAnn W hW X ((hKern X).mpr ⟨hXd, hTrH⟩)).1]
  change Matrix.trace (Q * (0 : CMatrix Path Path)) = 0
  simp

private theorem negativity_trace_test
    (A : CMatrix Path Path) (hA : A.IsHermitian) (htrace : Matrix.trace A = 1) :
    (∀ Q : CMatrix Path Path, Q.PosSemidef → (1 - Q).PosSemidef →
      -negativity A ≤ (Matrix.trace (Q * A)).re) ∧
    (∃ Q : CMatrix Path Path, Q.PosSemidef ∧ (1 - Q).PosSemidef ∧
      (Matrix.trace (Q * A)).re = -negativity A) := by
  let U : CMatrix Path Path := hA.eigenvectorUnitary
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUr : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  have htest (Q : CMatrix Path Path) (hQ : Q.PosSemidef) (hQc : (1 - Q).PosSemidef) :
      -negativity A ≤ (Matrix.trace (Q * A)).re := by
    let R := Uᴴ * Q * U
    have hR := hQ.conjTranspose_mul_mul_same U
    have hRc := hQc.conjTranspose_mul_mul_same U
    have hRc' : (1 - R).PosSemidef := by
      simpa only [R, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hUl] using hRc
    have hTr : (Q * A).trace = (R * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))).trace := by
      conv_lhs => rw [hspec]
      rw [show Q * (U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ) =
          (Q * U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) * Uᴴ by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
      simp only [R, Matrix.mul_assoc]
    rw [hTr, negativity_eq_sum_negative A hA htrace, ← Finset.sum_neg_distrib]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    apply Finset.sum_le_sum
    intro i _
    have hlo := (Complex.nonneg_iff.mp (hR.diag_nonneg (i := i))).1
    have hhi : (R i i).re ≤ 1 := by
      have he := (Complex.nonneg_iff.mp (hRc'.diag_nonneg (i := i))).1
      simpa only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re,
        sub_nonneg] using he
    by_cases hi : hA.eigenvalues i < 0
    · rw [max_eq_right (neg_nonneg.mpr hi.le), neg_neg]
      simpa only [one_mul] using mul_le_mul_of_nonpos_right hhi hi.le
    · rw [max_eq_left (neg_nonpos.mpr (le_of_not_gt hi)), neg_zero]
      exact mul_nonneg hlo (le_of_not_gt hi)
  refine ⟨htest, ?_⟩
  let χ (i : Path) : ℂ := if hA.eigenvalues i < 0 then 1 else 0
  let D := Matrix.diagonal χ
  let Q := U * D * Uᴴ
  have hD : D.PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    by_cases hi : hA.eigenvalues i < 0 <;> simp [χ, hi]
  have hD' : (1 - D).PosSemidef := by
    have he : 1 - D = Matrix.diagonal (fun i => 1 - χ i) := by
      ext i j
      by_cases hij : i = j <;> simp [D, hij]
    rw [he]
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    by_cases hi : hA.eigenvalues i < 0 <;> simp [χ, hi]
  have hQ' : 1 - Q = U * (1 - D) * Uᴴ := by
    simp only [Q, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hUr]
  refine ⟨Q, hD.mul_mul_conjTranspose_same U, hQ' ▸ ?_, ?_⟩
  · exact hD'.mul_mul_conjTranspose_same U
  have htraceQA : Matrix.trace (Q * A) =
      Matrix.trace (D * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) := by
    conv_lhs => rw [hspec]
    dsimp only [Q]
    calc
      _ = Matrix.trace (U * (D * ((Uᴴ * U) *
          Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)))) * Uᴴ) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUl, one_mul, Matrix.trace_mul_cycle, hUl, one_mul]
  rw [htraceQA, negativity_eq_sum_negative A hA htrace, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, Complex.re_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : hA.eigenvalues i < 0
  · simp [χ, hi, max_eq_right (neg_nonneg.mpr hi.le)]
  · simp [χ, hi, max_eq_left (neg_nonpos.mpr (le_of_not_gt hi))]

/-- The native threshold is excluded exactly when every matter effect
has a trace pullback of at least `-11/1000` on the actual mediator density. -/
theorem ctx_native_dual_trace_bound_iff_not_gie
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (word : List (LocalLetter B)) (ρM : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) :
    (∀ Q : CMatrix Path Path, Q.PosSemidef → (1 - Q).PosSemidef →
      -(11 / 1000 : ℝ) ≤ (Matrix.trace (pullbackPTEffect ctx.ω.matrix Q
        (localCircuit word) * ρM.matrix)).re) ↔
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  let ρ := (nativeOutput m.core m.point).marginalRight
  let A := Classification.partialTranspose ρ.matrix
  have hA : A.IsHermitian := by
    ext ⟨a, b⟩ ⟨c, d⟩
    have hρ := congrFun (congrFun ρ.positive.isHermitian (a, d)) (c, b)
    simpa [A, Classification.partialTranspose, Matrix.conjTranspose_apply] using hρ
  have htr : A.trace = 1 := by
    rw [show A = Classification.partialTranspose ρ.matrix from rfl, partialTranspose_trace]
    exact ρ.trace_one
  obtain ⟨hTest, ⟨Q, hQ, hQ', hTrace⟩⟩ := negativity_trace_test A hA htr
  have hReturn (Q : CMatrix Path Path) :
      (pullbackPTEffect ctx.ω.matrix Q (localCircuit word) * ρM.matrix).trace = (Q * A).trace := by
    rw [trace_pullbackPTEffect, ← hOut]
  change _ ↔ ¬ (1 / 100 : ℝ) + 1 / 1000 < negativity A
  constructor
  · intro hBound
    have hb := hBound Q hQ hQ'
    rw [hReturn, hTrace] at hb
    linarith
  · intro h Q' hQ'₁ hQ'₂
    rw [hReturn]
    exact le_trans (by linarith [le_of_not_gt h]) (hTest Q' hQ'₁ hQ'₂)

private theorem localCircuit_mem_ctx
    (ctx : QuantumContext B) (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G) : localCircuit word ∈ ctx.G := by
  induction word with
  | nil => exact ctx.hG_one
  | cons l s ih =>
    exact ctx.hG_mul _ (ih fun a ha => hMem a (List.mem_cons_of_mem _ ha)) _
      (hMem l List.mem_cons_self)

private theorem permutesGraphComponents_mul
    {M : Type*} [Fintype M]
    (H : CMatrix M M) (hH : H.IsHermitian)
    (V W : CMatrix (Whole M) (Whole M)) (π σ : Equiv.Perm (GraphComp H hH))
    (hV : PermutesGraphComponents H hH V π) (hW : PermutesGraphComponents H hH W σ) :
    PermutesGraphComponents H hH (V * W) (σ.trans π) := by
  intro p q i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun ⟨r, k⟩ _ => ?_
  by_cases hk : compOf H hH k = σ (compOf H hH j)
  · rw [hV p r i k (by rw [hk]; exact hij), zero_mul]
  · rw [hW r q k j hk, mul_zero]

/-- Every local presentation of the defining terminal matrix has a letter
that fails component monomiality when two components have edges. -/
theorem ctx_strictB2_terminal_word_has_non_component_monomial_letter
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hTwo : ∃ a b c d, H a b ≠ 0 ∧ H c d ≠ 0 ∧ ¬ graphReach H a c)
    (word : List (LocalLetter B)) (hT : localCircuit word = ctx.T) :
    ∃ l ∈ word, ¬ ∃ π, PermutesGraphComponents H hH l.toMatrix π := by
  by_contra! h
  apply ctx_strictB2_terminal_not_component_monomial ctx H hH hDiag hKern hTwo
  rw [← hT]
  clear hT
  induction word with
  | nil =>
    refine ⟨Equiv.refl _, fun p q i j hij => Matrix.one_apply_ne ?_⟩
    intro he
    exact hij (congrArg (fun x : Whole (Qubit × B) => compOf H hH x.2) he)
  | cons l s ih =>
    obtain ⟨π, hπ⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    obtain ⟨σ, hσ⟩ := h l List.mem_cons_self
    exact ⟨σ.trans π, permutesGraphComponents_mul H hH _ _ π σ hπ hσ⟩

private theorem pullbackPTEffect_isHermitian {M : Type*} [Fintype M] [DecidableEq M]
    (ω Q : CMatrix Path Path) (hω : ω.IsHermitian) (hQ : Q.IsHermitian)
    (W : CMatrix (Whole M) (Whole M)) :
    (pullbackPTEffect ω Q W).IsHermitian := by
  let R (X : CMatrix M M) := partialTraceRight (W * (ω ⊗ₖ X) * Wᴴ)
  have hR (X : CMatrix M M) : (R X)ᴴ = R Xᴴ := by
    have hPT (Y : CMatrix (Whole M) (Whole M)) :
        (partialTraceRight Y)ᴴ = partialTraceRight Yᴴ := by
      ext a b
      simp only [Matrix.conjTranspose_apply, partialTraceRight, star_sum]
    simp only [R, hPT, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_kronecker, hω.eq, Matrix.mul_assoc]
  have hΓ (Y : CMatrix Path Path) :
      (Classification.partialTranspose Y)ᴴ = Classification.partialTranspose Yᴴ := by
    ext a b
    rfl
  ext i j
  change star (Matrix.trace (Q * Classification.partialTranspose (R (Matrix.single i j 1)))) =
    Matrix.trace (Q * Classification.partialTranspose (R (Matrix.single j i 1)))
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hΓ, hR, hQ.eq,
    Matrix.conjTranspose_single, star_one, Matrix.trace_mul_comm]

/-- Hermitian effect tests have real diagonal coordinates and a real shadow
coefficient on the literal context. -/
theorem ctx_pullbackPTEffect_in_strictB2LReal
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (Q : CMatrix Path Path) (hQ : Q.IsHermitian) :
    InStrictB2LReal H (pullbackPTEffect ctx.ω.matrix Q W) :=
  mem_L_real_of_herm_ann_kern H hH hDiag hNe _
    (pullbackPTEffect_isHermitian ctx.ω.matrix Q ctx.ω.positive.isHermitian hQ W)
    (ctx_pullbackPTEffect_in_strictB2L ctx H hDiag hNe hKern W hW Q)

private theorem trace_pair_nonnegative {M : Type*} [Fintype M] [DecidableEq M]
    (X Y : CMatrix M M) (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (Matrix.trace (X * Y)).re := by
  obtain ⟨E, hE⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  have he : X = Eᴴ * E := by simpa only [Matrix.star_eq_conjTranspose] using hE
  have hy := (hY.mul_mul_conjTranspose_same E).trace_nonneg
  rw [Matrix.trace_mul_cycle, ← he] at hy
  exact (Complex.nonneg_iff.mp hy).1

/-- A blockwise positive shift of each tested pullback pays the native
negativity budget. The blocks are the input components of the shadow graph. -/
theorem ctx_not_gie_of_native_dual_component_margin
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ))
    (hBlocks : ∀ Q : CMatrix Path Path, Q.PosSemidef → (1 - Q).PosSemidef →
      ∀ r : GraphComp H hH, (HeadlineShadowGQuantumB2R3.componentBlock (compOf H hH) r
        (pullbackPTEffect ctx.ω.matrix Q (localCircuit word) +
          (11 / 1000 : ℂ) • (1 : CMatrix (Qubit × B) (Qubit × B)))).PosSemidef) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply (ctx_native_dual_trace_bound_iff_not_gie m ctx word ρM hOut).mp
  intro Q hQ hQ'
  let K := pullbackPTEffect ctx.ω.matrix Q (localCircuit word)
  let S := K + (11 / 1000 : ℂ) • (1 : CMatrix (Qubit × B) (Qubit × B))
  obtain ⟨d, c, hK⟩ := ctx_pullbackPTEffect_in_strictB2LReal ctx H hH hDiag hNe hKern
    _ (localCircuit_mem_ctx ctx word hMem) Q hQ.isHermitian
  have hCross (i j : Qubit × B) (hne : compOf H hH i ≠ compOf H hH j) : S i j = 0 := by
    have hij : i ≠ j := fun e => hne (congrArg (compOf H hH) e)
    change K = _ at hK
    simp [S, hK, Matrix.diagonal_apply_ne _ hij, H_eq_zero_across_comp H hH hne, Matrix.one_apply_ne hij]
  have hPinch : S = HeadlineShadowGQuantumB2R3.componentPinch (compOf H hH) S := by
    ext i j
    rw [HeadlineShadowGQuantumB2R3.componentPinch_apply]
    by_cases he : compOf H hH i = compOf H hH j
    · rw [if_pos he]
    · rw [if_neg he, hCross i j he]
  have hPos : S.PosSemidef := by
    rw [hPinch]
    exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb => ha.add hb)
      Matrix.PosSemidef.zero (fun r _ => hBlocks Q hQ hQ' r)
  have hn := trace_pair_nonnegative S ρM.matrix hPos ρM.positive
  change -(11 / 1000 : ℝ) ≤ (K * ρM.matrix).trace.re
  simp only [S, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add,
    Matrix.trace_smul, ρM.trace_one, smul_eq_mul, mul_one, Complex.add_re, Complex.div_re,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero] at hn
  norm_num at hn
  linarith

private abbrev pathRelabel (a b : Equiv.Perm Qubit) : Equiv.Perm Path :=
  Equiv.prodCongr a b

private abbrev wholeRelabel (B : Type) (a b : Equiv.Perm Qubit) :
    Equiv.Perm (Whole (Qubit × B)) :=
  Equiv.prodCongr (pathRelabel a b) (Equiv.refl _)

omit [DecidableEq B] [Nonempty B] in
private theorem relabelOutput_invariant (a b : Equiv.Perm Qubit)
    (ω : CMatrix Path Path) (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (X : CMatrix (Qubit × B) (Qubit × B)) :
    let e := pathRelabel a b
    let f := wholeRelabel B a b
    W.submatrix f f * (ω.submatrix e e ⊗ₖ X) * (W.submatrix f f)ᴴ =
      (W * (ω ⊗ₖ X) * Wᴴ).submatrix f f := by
  intro e f
  have hK : ω.submatrix e e ⊗ₖ X = (ω ⊗ₖ X).submatrix f f := rfl
  rw [hK, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]

omit [Nonempty B] in
private theorem relabel_compressed_effect (a b : Equiv.Perm Qubit)
    (ω : CMatrix Path Path) (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (X : CMatrix (Qubit × B) (Qubit × B)) (j : Qubit × B) :
    Matrix.trace (compressedEffect (ω.submatrix (pathRelabel a b) (pathRelabel a b))
      (W.submatrix (wholeRelabel B a b) (wholeRelabel B a b)) j * X) =
      Matrix.trace (compressedEffect ω W j * X) := by
  rw [compressedEffect_trace_eq_diag_sum, compressedEffect_trace_eq_diag_sum,
    relabelOutput_invariant]
  exact Equiv.sum_comp (pathRelabel a b) (fun p => (W * (ω ⊗ₖ X) * Wᴴ) (p, j) (p, j))

omit [Nonempty B] in
private theorem relabel_kernel (a b : Equiv.Perm Qubit)
    (ω : CMatrix Path Path) (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (X : CMatrix (Qubit × B) (Qubit × B)) :
    InQuantumShadowKernel (ω.submatrix (pathRelabel a b) (pathRelabel a b))
      (W.submatrix (wholeRelabel B a b) (wholeRelabel B a b)) X ↔
    InQuantumShadowKernel ω W X := by
  simp only [InQuantumShadowKernel, relabel_compressed_effect]

private theorem relabel_same_ray
    (a : Equiv.Perm Qubit) (U V : CMatrix Qubit Qubit)
    (u : Qubit → ℂ) (z : ℂ)
    (h : (U.submatrix a a).mulVec u = z • (V.submatrix a a).mulVec u) :
    U.mulVec (u ∘ a.symm) = z • V.mulVec (u ∘ a.symm) := by
  ext i
  have hmul (W : CMatrix Qubit Qubit) :
      W.mulVec (u ∘ a.symm) i = (W.submatrix a a).mulVec u (a.symm i) := by
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.submatrix_apply,
      Equiv.apply_symm_apply]
    symm
    simpa only [Equiv.symm_apply_apply] using
      Equiv.sum_comp a (fun k => W i k * u (a.symm k))
  change U.mulVec (u ∘ a.symm) i = z * V.mulVec (u ∘ a.symm) i
  rw [hmul, hmul]
  exact congrFun h (a.symm i)

private def relabelContext (ctx : QuantumContext B) (a b : Equiv.Perm Qubit) :
    QuantumContext B where
  ω := ctx.ω.reindex (pathRelabel a b).symm
  hSep := by
    obtain ⟨n, p, α, β, hp, hsum, he⟩ := ctx.hSep
    refine ⟨n, p, fun i => (α i).reindex a.symm, fun i => (β i).reindex b.symm,
      hp, hsum, ?_⟩
    ext ⟨i,j⟩ ⟨k,l⟩
    change ctx.ω.matrix (a i, b j) (a k, b l) = _
    rw [he]
    simp [Density.reindex, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply]
  LA c := (ctx.LA c).submatrix a a
  LB c := (ctx.LB c).submatrix b b
  hLA_unit c := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, (ctx.hLA_unit c).1, (ctx.hLA_unit c).2,
      Matrix.submatrix_one_equiv]
    exact ⟨rfl, rfl⟩
  hLB_unit c := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, (ctx.hLB_unit c).1, (ctx.hLB_unit c).2,
      Matrix.submatrix_one_equiv]
    exact ⟨rfl, rfl⟩
  hLA_sim := by
    obtain ⟨U, hl, hr, he⟩ := ctx.hLA_sim
    refine ⟨U.submatrix a a, ?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hl, Matrix.submatrix_one_equiv]
    · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hr, Matrix.submatrix_one_equiv]
    · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_mul_equiv, he]
  hLB_sim := by
    obtain ⟨U, hl, hr, he⟩ := ctx.hLB_sim
    refine ⟨U.submatrix b b, ?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hl, Matrix.submatrix_one_equiv]
    · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hr, Matrix.submatrix_one_equiv]
    · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_mul_equiv, he]
  hTO_not_prop := by
    refine ⟨fun z he => ctx.hTO_not_prop.1 z ?_, fun z he => ctx.hTO_not_prop.2 z ?_⟩
    · ext i j
      simpa using congrFun (congrFun he (a.symm i)) (a.symm j)
    · ext i j
      simpa using congrFun (congrFun he (b.symm i)) (b.symm j)
  hTO_not_same_ray_A := by
    intro u τ hτ hω hSame
    apply ctx.hTO_not_same_ray_A (fun k => u k ∘ a.symm) (fun k => (τ k).submatrix b.symm b.symm)
      (fun k => (hτ k).submatrix b.symm)
    · ext ⟨i,j⟩ ⟨k,l⟩
      simpa [Density.reindex, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply] using
        congrFun (congrFun hω (a.symm i, b.symm j)) (a.symm k, b.symm l)
    · intro k
      obtain ⟨z, hz⟩ := hSame k
      exact ⟨z, relabel_same_ray a (ctx.LA 0) (ctx.LA 1) (u k) z hz⟩
  hTO_not_same_ray_B := by
    intro σ v hσ hω hSame
    apply ctx.hTO_not_same_ray_B (fun k => (σ k).submatrix a.symm a.symm) (fun k => v k ∘ b.symm)
      (fun k => (hσ k).submatrix a.symm)
    · ext ⟨i,j⟩ ⟨k,l⟩
      simpa [Density.reindex, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply] using
        congrFun (congrFun hω (a.symm i, b.symm j)) (a.symm k, b.symm l)
    · intro k
      obtain ⟨z, hz⟩ := hSame k
      exact ⟨z, relabel_same_ray b (ctx.LB 0) (ctx.LB 1) (v k) z hz⟩
  G := {W | ∃ V ∈ ctx.G, W = V.submatrix (wholeRelabel B a b) (wholeRelabel B a b)}
  hG_unit := by
    rintro W ⟨V, hV, rfl⟩
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, (ctx.hG_unit _ hV).1, (ctx.hG_unit _ hV).2,
      Matrix.submatrix_one_equiv]
    exact ⟨rfl, rfl⟩
  hG_one := ⟨1, ctx.hG_one, (Matrix.submatrix_one_equiv _).symm⟩
  hG_mul := by
    rintro W₁ ⟨V₁, h₁, rfl⟩ W₂ ⟨V₂, h₂, rfl⟩
    exact ⟨V₁ * V₂, ctx.hG_mul _ h₁ _ h₂, Matrix.submatrix_mul_equiv _ _ _ _ _⟩
  hG_adj := by
    rintro W ⟨V, hV, rfl⟩
    exact ⟨Vᴴ, ctx.hG_adj _ hV, Matrix.conjTranspose_submatrix _ _ _⟩
  hD_mem := by
    refine ⟨sharedTemporalOp ctx.LA ctx.LB, ctx.hD_mem, ?_⟩
    ext ⟨⟨i, j⟩, u⟩ ⟨⟨k, l⟩, v⟩
    rfl
  T := ctx.T.submatrix (wholeRelabel B a b) (wholeRelabel B a b)
  hT_mem := ⟨ctx.T, ctx.hT_mem, rfl⟩
  hAnn := by
    rintro W ⟨V, hV, rfl⟩ X hX
    have hX' := (relabel_kernel a b ctx.ω.matrix ctx.T X).mp hX
    obtain ⟨hMat, hPop⟩ := ctx.hAnn V hV X hX'
    refine ⟨?_, fun j => (relabel_compressed_effect a b ctx.ω.matrix V X j).trans (hPop j)⟩
    change partialTraceRight (V.submatrix (wholeRelabel B a b) (wholeRelabel B a b) *
      (ctx.ω.matrix.submatrix (pathRelabel a b) (pathRelabel a b) ⊗ₖ X) *
      (V.submatrix (wholeRelabel B a b) (wholeRelabel B a b))ᴴ) = 0
    rw [relabelOutput_invariant]
    ext p q
    exact congrFun (congrFun hMat (pathRelabel a b p)) (pathRelabel a b q)

private def relabelLocal (a : Equiv.Perm Qubit)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) :
    CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) :=
  let e := Equiv.prodCongr a (Equiv.refl (Qubit × B))
  g.submatrix e e

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem relabelLift (a b : Equiv.Perm Qubit) (l : LocalLetter B) :
    (match l with
      | .siteA g => LocalLetter.siteA (relabelLocal a g)
      | .siteB h => LocalLetter.siteB (relabelLocal b h)).toMatrix =
    l.toMatrix.submatrix (wholeRelabel B a b) (wholeRelabel B a b) := by
  cases l with
  | siteA g =>
    ext ⟨⟨i, j⟩, u⟩ ⟨⟨k, l⟩, v⟩
    simp only [LocalLetter.toMatrix, Matrix.submatrix_apply, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.refl_apply, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
      EmbeddingLike.apply_eq_iff_eq]
    rfl
  | siteB h =>
    ext ⟨⟨i, j⟩, u⟩ ⟨⟨k, l⟩, v⟩
    simp only [LocalLetter.toMatrix, Matrix.submatrix_apply, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.refl_apply, HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply,
      EmbeddingLike.apply_eq_iff_eq]
    rfl

open HeadlineShadowGQuantumB2FourVertexCore in
omit [Nonempty B] in
private theorem passiveColSlice_relabel_iff (a : Equiv.Perm Qubit)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (x : Qubit) :
    IsPassiveColSlice (relabelLocal a g) x ↔ IsPassiveColSlice g (a x) := by
  have hblk (u v : Qubit) : gBlk (relabelLocal a g) u v = gBlk g (a u) (a v) := rfl
  simp only [IsPassiveColSlice, hblk]
  constructor
  · intro h r s
    simpa only [Equiv.apply_symm_apply] using h (a.symm r) (a.symm s)
  · intro h r s
    exact h (a r) (a s)

open HeadlineShadowGQuantumB2Ge3FinalClose (IsShiftedAlphaWitness)

private theorem shifted_ppt_of_activity_of_weight_det
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : HeadlineShadowGQuantumB2R12ClockedGraphs.IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (HeadlineShadowGQuantumB2FourVertexClose.invSectorP
      (Matrix.diagonal d + γ • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (HeadlineShadowGQuantumB2FourVertexClose.invSectorP
      (Matrix.diagonal d + γ • H) 1)).re)
    (hShift : ∃ i : Qubit × B, d i ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
    (hActivity :
      ((∃ g, localLiftA g ∈ ctx.G ∧ ¬ HeadlineShadowGQuantumB2FourVertexCore.IsPassiveColSlice g 0) ∧
       (∃ h, localLiftB h ∈ ctx.G ∧ ¬ HeadlineShadowGQuantumB2FourVertexCore.IsPassiveColSlice h 0)) ∨
      ((∃ g, localLiftA g ∈ ctx.G ∧ IsShiftedAlphaWitness (Matrix.diagonal d + γ • H) g) ∨
       (∃ h, localLiftB h ∈ ctx.G ∧ IsShiftedAlphaWitness (Matrix.diagonal d + γ • H) h))) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  let B₀ : CMatrix Qubit Qubit := Matrix.diagonal (fun k => (w (0,k) : ℂ))
  let B₁ : CMatrix Qubit Qubit := Matrix.diagonal (fun k => (w (1,k) : ℂ))
  have hIndep (z t : ℂ) (he : z • B₀ + t • B₁ = 0) : z = 0 ∧ t = 0 := by
    have he₀ : z * (w (0,0) : ℂ) + t * (w (1,0) : ℂ) = 0 := by
      simpa [B₀, B₁] using congrFun (congrFun he 0) 0
    have he₁ : z * (w (0,1) : ℂ) + t * (w (1,1) : ℂ) = 0 := by
      simpa [B₀, B₁] using congrFun (congrFun he 1) 1
    have hne : (w (0,0) : ℂ) * w (1,1) - (w (0,1) : ℂ) * w (1,0) ≠ 0 := by exact_mod_cast hDet
    constructor
    · apply (mul_eq_zero.mp ?_).resolve_right hne
      linear_combination (w (1,1) : ℂ) * he₀ - (w (1,0) : ℂ) * he₁
    · apply (mul_eq_zero.mp ?_).resolve_right hne
      linear_combination (w (0,0) : ℂ) * he₁ - (w (0,1) : ℂ) * he₀
  have hType (i j k l : Qubit) : ctx.ω.matrix (i,j) (k,l) =
      if i = k then (if i = 0 then B₀ j l else B₁ j l) else 0 := by
    rw [hω]
    fin_cases i <;> fin_cases k <;> simp [B₀, B₁, Matrix.diagonal_apply, Prod.mk.injEq]
  let p (i : Qubit) := w (i,0) + w (i,1)
  have hp₀ : 0 < p 0 := by
    by_contra! hn
    have h0 : w (0,0) = 0 := by dsimp [p] at hn; linarith [hw (0,0), hw (0,1)]
    have h1 : w (0,1) = 0 := by dsimp [p] at hn; linarith [hw (0,0), hw (0,1)]
    exact hDet (by simp [h0, h1])
  have hp₁ : 0 < p 1 := by
    by_contra! hn
    have h0 : w (1,0) = 0 := by dsimp [p] at hn; linarith [hw (1,0), hw (1,1)]
    have h1 : w (1,1) = 0 := by dsimp [p] at hn; linarith [hw (1,0), hw (1,1)]
    exact hDet (by simp [h0, h1])
  have hp : p 0 + p 1 = 1 := by
    have he := ctx.ω.trace_one
    rw [hω] at he
    simp only [Matrix.trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two] at he
    exact_mod_cast he
  have hMarg (i j : Qubit) : matterMarginalA ctx.ω.matrix i j =
      if i = j then (if i = 0 then (p 0 : ℂ) else (p 1 : ℂ)) else 0 := by
    fin_cases i <;> fin_cases j <;> simp
      [matterMarginalA, hω, Fin.sum_univ_two, p, Prod.mk.injEq]
  rcases hActivity with ⟨hActiveA, hActiveB⟩ | hAlpha
  · exact HeadlineShadowGQuantumB2Ge3Closing.ctx_nonbipartite_shifted_involution_ppt_of_both_active
      ctx H hH hDiag hConn a b c hab hbc hca d γ hγ hG hGsq hTrPp hTrPm hShift hKern
      w hw hω B₀ B₁ hIndep hType (p 0) (p 1) hp₀ hp₁ hp hMarg word hMem ρM hρM hActiveA hActiveB
  · exact HeadlineShadowGQuantumB2Ge3Finish.ctx_nonbipartite_shifted_involution_ppt_of_one_alpha
      ctx H hH hDiag hConn a b c hab hbc hca d γ hγ hG hGsq hTrPp hTrPm hShift hKern
      w hw hω B₀ B₁ hIndep hType (p 0) (p 1) hp₀ hp₁ hp hMarg word hMem ρM hρM hAlpha

open HeadlineShadowGQuantumB2R12ClockedGraphs (IsConnectedGraph)
open HeadlineShadowGQuantumB2FourVertexClose (invSectorP)
open HeadlineShadowGQuantumB2FourVertexCore (IsPassiveColSlice)

private theorem shifted_ppt_of_relabelled_activity
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d + γ • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d + γ • H) 1)).re)
    (hShift : ∃ i : Qubit × B, d i ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
    (σ τ : Equiv.Perm Qubit)
    (hActivity :
      ((∃ g, localLiftA g ∈ (relabelContext ctx σ τ).G ∧ ¬ IsPassiveColSlice g 0) ∧
       (∃ h, localLiftB h ∈ (relabelContext ctx σ τ).G ∧ ¬ IsPassiveColSlice h 0)) ∨
      ((∃ g, localLiftA g ∈ (relabelContext ctx σ τ).G ∧
          IsShiftedAlphaWitness (Matrix.diagonal d + γ • H) g) ∨
       (∃ h, localLiftB h ∈ (relabelContext ctx σ τ).G ∧
          IsShiftedAlphaWitness (Matrix.diagonal d + γ • H) h))) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  let e := pathRelabel σ τ
  let f := wholeRelabel B σ τ
  let ctx' := relabelContext ctx σ τ
  let w' : Path → ℝ := w ∘ e
  let L : LocalLetter B → LocalLetter B := fun l => match l with
    | .siteA g => .siteA (relabelLocal σ g)
    | .siteB h => .siteB (relabelLocal τ h)
  have hω' : ctx'.ω.matrix = Matrix.diagonal (fun p => (w' p : ℂ)) := by
    change ctx.ω.matrix.submatrix e e = _
    rw [hω]
    ext i j
    simp [w', Matrix.diagonal_apply]
  have hDet' : w' (0,0) * w' (1,1) - w' (0,1) * w' (1,0) ≠ 0 := by
    let A : Matrix Qubit Qubit ℝ := fun i j => w (i,j)
    have he := Matrix.abs_det_submatrix_equiv_equiv σ τ A
    simp only [Matrix.det_fin_two, Matrix.submatrix_apply] at he
    intro hz
    change A (σ 0) (τ 0) * A (σ 1) (τ 1) - A (σ 0) (τ 1) * A (σ 1) (τ 0) = 0 at hz
    rw [hz, abs_zero, eq_comm, abs_eq_zero] at he
    exact hDet he
  have hMem' : ∀ l' ∈ word.map L, l'.toMatrix ∈ ctx'.G := by
    intro _ hIn
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hIn
    exact ⟨l.toMatrix, hMem l hl, relabelLift σ τ l⟩
  have hCirc (u : List (LocalLetter B)) :
      localCircuit (u.map L) = (localCircuit u).submatrix f f := by
    induction u with
    | nil => exact (Matrix.submatrix_one_equiv _).symm
    | cons l s ih =>
      change localCircuit (s.map L) * (L l).toMatrix = (localCircuit s * l.toMatrix).submatrix f f
      rw [ih, relabelLift σ τ l, Matrix.submatrix_mul_equiv]
  have hP := shifted_ppt_of_activity_of_weight_det ctx' H hH hDiag hConn a b c hab hbc hca
    d γ hγ hG hGsq hTrPp hTrPm hShift (fun X => (relabel_kernel σ τ ctx.ω.matrix ctx.T X).trans (hKern X))
    w' (fun p => hw (e p)) hω' hDet' (word.map L) hMem' ρM hρM hActivity
  let R := partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ)
  rw [hCirc word] at hP
  change (Classification.partialTranspose (partialTraceRight ((localCircuit word).submatrix f f *
    (ctx.ω.matrix.submatrix e e ⊗ₖ ρM) * ((localCircuit word).submatrix f f)ᴴ))).PosSemidef at hP
  rw [relabelOutput_invariant] at hP
  change ((Classification.partialTranspose R).submatrix e e).PosSemidef at hP
  have he : (e : Path → Path) ∘ e.symm = id := funext e.apply_symm_apply
  have hReturn := hP.submatrix e.symm
  rw [Matrix.submatrix_submatrix, he, Matrix.submatrix_id_id] at hReturn
  exact hReturn

/-- An active column at each site suffices on the shifted Type-I domain.
The columns may differ and need not be the first columns. -/
theorem ctx_nonbipartite_shifted_involution_ppt_of_active_columns
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d + γ • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d + γ • H) 1)).re)
    (hShift : ∃ i : Qubit × B, d i ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
    (hActiveA : ∃ x g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g x)
    (hActiveB : ∃ y h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h y) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  obtain ⟨x, g, hg, hActA⟩ := hActiveA
  obtain ⟨y, h, hh, hActB⟩ := hActiveB
  let σ := Equiv.swap 0 x
  let τ := Equiv.swap 0 y
  let ctx' := relabelContext ctx σ τ
  have hActA' : ∃ g, localLiftA g ∈ ctx'.G ∧ ¬ IsPassiveColSlice g 0 := by
    refine ⟨relabelLocal σ g, ⟨localLiftA g, hg, relabelLift σ τ (.siteA g)⟩, ?_⟩
    intro hp
    apply hActA
    simpa [σ] using (passiveColSlice_relabel_iff σ g 0).mp hp
  have hActB' : ∃ h, localLiftB h ∈ ctx'.G ∧ ¬ IsPassiveColSlice h 0 := by
    refine ⟨relabelLocal τ h, ⟨localLiftB h, hh, relabelLift σ τ (.siteB h)⟩, ?_⟩
    intro hp
    apply hActB
    simpa [τ] using (passiveColSlice_relabel_iff τ h 0).mp hp
  exact shifted_ppt_of_relabelled_activity ctx H hH hDiag hConn a b c hab hbc hca d γ hγ hG hGsq
    hTrPp hTrPm hShift hKern w hw hω hDet word hMem ρM hρM σ τ (Or.inl ⟨hActA', hActB'⟩)

/-- The active-column return excludes the native headline threshold. -/
theorem ctx_nonbipartite_shifted_involution_not_gie_of_active_columns
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d + γ • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d + γ • H) 1)).re)
    (hShift : ∃ i : Qubit × B, d i ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ))
    (hActiveA : ∃ x g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g x)
    (hActiveB : ∃ y h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h y) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_nonbipartite_shifted_involution_ppt_of_active_columns ctx H hH hDiag hConn
    a b c hab hbc hca d γ hγ hG hGsq hTrPp hTrPm hShift hKern w hw hω hDet word hMem
    ρM.matrix ρM.positive hActiveA hActiveB

open private pure_prep_lifts localCircuit_siteA_map localCircuit_siteB_map
  localLiftB_reverse_prod_mem from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Closing
open private swap_strict_kernel from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Finish
open private gBlk_mul_zw from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3ZeroWrapper

/-- One site change has a PPT return when the last site's preparation is
pure. The first site's preparation may have arbitrary rank. -/
theorem ctx_strictB2_r1_product_pure_last_two_blocks_ppt
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (r : GraphComp H hH)
    (hCard : 3 ≤ Fintype.card {i : Qubit × B // compOf H hH i = r})
    (α : Density Qubit) (φ : Qubit → ℂ) (hφ : ∑ b, star (φ b) * φ b = 1)
    (hω : ctx.ω.matrix = α.matrix ⊗ₖ Matrix.vecMulVec φ (star φ))
    (gs hs : List (CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))))
    (hh : ∀ h ∈ hs, localLiftB h ∈ ctx.G)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    let W := localCircuit (gs.map LocalLetter.siteA ++ hs.map LocalLetter.siteB)
    (Classification.partialTranspose (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  let U : CMatrix Qubit Qubit := α.positive.isHermitian.eigenvectorUnitary
  let eigenvalue (a : Qubit) := α.positive.isHermitian.eigenvalues a
  have hα : α.matrix = U * Matrix.diagonal (fun i => (eigenvalue i : ℂ)) * Uᴴ := by
    simpa only [U, eigenvalue, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      α.positive.isHermitian.spectral_theorem
  have hEigenvalue (i : Qubit) : 0 ≤ eigenvalue i := α.positive.eigenvalues_nonneg i
  let M := Qubit × B
  let P : CMatrix Qubit Qubit := Matrix.of fun b c => if c = 0 then φ b else 0
  let g := gs.reverse.prod
  let h := hs.reverse.prod
  let g' := g * (U ⊗ₖ (1 : CMatrix M M))
  let h' := h * (P ⊗ₖ (1 : CMatrix M M))
  let w (p : Path) := if p.2 = 0 then eigenvalue p.1 else 0
  let D := Matrix.diagonal (fun p => (w p : ℂ))
  let L := U ⊗ₖ P
  have hLast : localLiftB h ∈ ctx.G := localLiftB_reverse_prod_mem ctx hs hh
  have hωS (b a d c : Qubit) : ctx.swap.ω.matrix (b,a) (d,c) =
      φ b * star (φ d) * α.matrix a c := by
    change ctx.ω.matrix (a,b) (c,d) = _
    rw [hω]
    simp [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, mul_comm]
  have hPass : IsPassiveColSlice h' 0 := by
    have hBlk (b : Qubit) : gBlk h' b 0 = ∑ c : Qubit, φ c • gBlk h b c := by
      have he (c : Qubit) : gBlk (P ⊗ₖ (1 : CMatrix M M)) c 0 = φ c • 1 := by
        ext i j
        simp [gBlk, P, Matrix.kroneckerMap_apply, Matrix.smul_apply]
      dsimp only [h']
      rw [gBlk_mul_zw, he, he, Matrix.mul_smul,
        Matrix.mul_smul, mul_one, mul_one, Fin.sum_univ_two]
    intro a b i j hij
    rw [hBlk, hBlk]
    have hLast' : localLiftA h ∈ ctx.swap.G := by
      change swapWholeMatrix (localLiftA h) ∈ ctx.G
      rwa [localLiftA_swap]
    exact ctx_pure_slice_connected_ge3_gram_diag ctx.swap H hH hDiag hNe
      (swap_strict_kernel ctx H hKern)
      r hCard φ hφ α.matrix α.trace_one hωS h hLast' a b i j hij
  let D₀ : CMatrix Qubit Qubit := Matrix.diagonal (fun b => if b = 0 then 1 else 0)
  have hD : D = Matrix.diagonal (fun i => (eigenvalue i : ℂ)) ⊗ₖ D₀ := by
    ext ⟨a,b⟩ ⟨c,d⟩
    by_cases ha : a = c
    · subst c
      by_cases hb : b = d
      · subst d
        by_cases hbd : b = 0 <;> simp [D, w, D₀, Matrix.kroneckerMap_apply, hbd]
      · simp [D, D₀, Matrix.kroneckerMap_apply, hb]
    · simp [D, Matrix.kroneckerMap_apply, ha]
  have hP : P * D₀ * Pᴴ = Matrix.vecMulVec φ (star φ) := by
    ext b c
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, P, D₀, Matrix.vecMulVec_apply]
  have hPrepMatter : L * D * Lᴴ = ctx.ω.matrix := by
    rw [hD, hω, show L = U ⊗ₖ P from rfl, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← hα, hP]
  have hPrep : (L ⊗ₖ (1 : CMatrix M M)) * (D ⊗ₖ ρ) *
      (L ⊗ₖ (1 : CMatrix M M))ᴴ = ctx.ω.matrix ⊗ₖ ρ := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one, hPrepMatter]
  have hW : localLiftB h' * localLiftA g' =
      localLiftB h * localLiftA g * (L ⊗ₖ (1 : CMatrix M M)) := pure_prep_lifts g h U P
  have hW_out : (localLiftB h' * localLiftA g') * (D ⊗ₖ ρ) * (localLiftB h' * localLiftA g')ᴴ =
      (localLiftB h * localLiftA g) * (ctx.ω.matrix ⊗ₖ ρ) * (localLiftB h * localLiftA g)ᴴ := by
    rw [hW, Matrix.conjTranspose_mul, ← hPrep]
    simp only [Matrix.mul_assoc]
  have hPassOccupied : ∀ a b, w (a,b) ≠ 0 → IsPassiveColSlice h' b := by
    intro a b hne
    have hb : b = 0 := by by_contra hb; exact hne (if_neg hb)
    rwa [hb]
  have hSep := HeadlineShadowGQuantumB2Ge3Finish.twoSite_diag_second_passive_sep
    w (fun p => by
      dsimp [w]
      split_ifs
      · exact hEigenvalue p.1
      · exact le_rfl) g' h' hPassOccupied ρ hρ
  change HeadlineShadowGQFTExclusion.IsPSDProductSum (partialTraceRight
    ((localLiftB h' * localLiftA g') * (D ⊗ₖ ρ) * (localLiftB h' * localLiftA g')ᴴ)) at hSep
  rw [hW_out] at hSep
  dsimp only
  rw [localCircuit_append, localCircuit_siteA_map, localCircuit_siteB_map]
  exact isPSDProductSum_ppt hSep

/-- Native headline exclusion for a two-block product-state word with a
pure preparation on its last site. -/
theorem ctx_strictB2_r1_product_pure_last_two_blocks_not_gie
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (r : GraphComp H hH)
    (hCard : 3 ≤ Fintype.card {i : Qubit × B // compOf H hH i = r})
    (α : Density Qubit) (φ : Qubit → ℂ) (hφ : ∑ b, star (φ b) * φ b = 1)
    (hω : ctx.ω.matrix = α.matrix ⊗ₖ Matrix.vecMulVec φ (star φ))
    (gs hs : List (CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))))
    (hh : ∀ h ∈ hs, localLiftB h ∈ ctx.G)
    (ρ : Density (Qubit × B))
    (hOut : let W := localCircuit (gs.map LocalLetter.siteA ++ hs.map LocalLetter.siteB)
      (nativeOutput m.core m.point).marginalRight.matrix =
        partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ.matrix) * Wᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_strictB2_r1_product_pure_last_two_blocks_ppt ctx H hH hDiag hNe hKern r hCard
    α φ hφ hω gs hs hh ρ.matrix ρ.positive

/-- A shifted alpha witness in either column of either site suffices.
The other site can be passive in both columns. -/
theorem ctx_nonbipartite_shifted_involution_ppt_of_alpha_column
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d + γ • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d + γ • H) 1)).re)
    (hShift : ∃ i : Qubit × B, d i ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
    (σ τ : Equiv.Perm Qubit)
    (hAlpha :
      (∃ g, localLiftA g ∈ ctx.G ∧ IsShiftedAlphaWitness (Matrix.diagonal d + γ • H)
        (g.submatrix (Equiv.prodCongr σ (Equiv.refl (Qubit × B)))
          (Equiv.prodCongr σ (Equiv.refl (Qubit × B))))) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ IsShiftedAlphaWitness (Matrix.diagonal d + γ • H)
        (h.submatrix (Equiv.prodCongr τ (Equiv.refl (Qubit × B)))
          (Equiv.prodCongr τ (Equiv.refl (Qubit × B)))))) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  let ctx' := relabelContext ctx σ τ
  have hAlpha' :
      (∃ g, localLiftA g ∈ ctx'.G ∧ IsShiftedAlphaWitness (Matrix.diagonal d + γ • H) g) ∨
      (∃ h, localLiftB h ∈ ctx'.G ∧ IsShiftedAlphaWitness (Matrix.diagonal d + γ • H) h) := by
    rcases hAlpha with ⟨g, hg, hA⟩ | ⟨h, hh, hB⟩
    · exact Or.inl ⟨relabelLocal σ g, ⟨localLiftA g, hg, relabelLift σ τ (.siteA g)⟩, hA⟩
    · exact Or.inr ⟨relabelLocal τ h, ⟨localLiftB h, hh, relabelLift σ τ (.siteB h)⟩, hB⟩
  exact shifted_ppt_of_relabelled_activity ctx H hH hDiag hConn a b c hab hbc hca d γ hγ hG hGsq
    hTrPp hTrPm hShift hKern w hw hω hDet word hMem ρM hρM σ τ (Or.inr hAlpha')

theorem ctx_nonbipartite_shifted_involution_not_gie_of_alpha_column
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d + γ • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d + γ • H) 1)).re)
    (hShift : ∃ i : Qubit × B, d i ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ))
    (σ τ : Equiv.Perm Qubit)
    (hAlpha :
      (∃ g, localLiftA g ∈ ctx.G ∧ IsShiftedAlphaWitness (Matrix.diagonal d + γ • H)
        (g.submatrix (Equiv.prodCongr σ (Equiv.refl (Qubit × B)))
          (Equiv.prodCongr σ (Equiv.refl (Qubit × B))))) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ IsShiftedAlphaWitness (Matrix.diagonal d + γ • H)
        (h.submatrix (Equiv.prodCongr τ (Equiv.refl (Qubit × B)))
          (Equiv.prodCongr τ (Equiv.refl (Qubit × B)))))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_nonbipartite_shifted_involution_ppt_of_alpha_column ctx H hH hDiag hConn
    a b c hab hbc hca d γ hγ hG hGsq hTrPp hTrPm hShift hKern w hw hω hDet word hMem
    ρM.matrix ρM.positive σ τ hAlpha

open HeadlineShadowGQuantumB2FourVertexClose (IsProductLocalA)
open HeadlineShadowGQuantumB2Ge3Master (passive_col0_exact_factorization)
open private fractionalOrbitGate fractionalOrbitGate_sq fractionalOrbitGate_passive
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3FinalClose

/-- Both passive columns give a qubit vector for each mediator input.
For different input qubit columns, orthogonality is required exactly
where their output mediator vectors have nonzero overlap. -/
theorem both_passive_columns_factorization {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (hg : gᴴ * g = 1)
    (hPass : ∀ a, IsPassiveColSlice g a) :
    ∃ (V : Qubit → CMatrix M M) (u : Qubit → M → Qubit → ℂ),
      (∀ a, (V a)ᴴ * V a = 1 ∧ V a * (V a)ᴴ = 1) ∧
      (∀ a i, ∑ r, ‖u a i r‖ ^ 2 = 1) ∧
      (∀ a r, gBlk g r a = V a * Matrix.diagonal (fun i => u a i r)) ∧
      (∀ i j, ((V 0)ᴴ * V 1) i j * (∑ a, star (u 0 i a) * u 1 j a) = 0) := by
  have hColumn (a : Qubit) : ∃ (V : CMatrix M M) (u : M → Qubit → ℂ),
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      (∀ i, ∑ r, ‖u i r‖ ^ 2 = 1) ∧
      ∀ r, gBlk g r a = V * Matrix.diagonal (fun i => u i r) := by
    let e : Equiv.Perm (Qubit × M) := Equiv.prodCongr (Equiv.swap 0 a) (Equiv.refl M)
    let id' := Equiv.refl (Qubit × M)
    let g' := g.submatrix id' e
    have hgl : g'ᴴ * g' = 1 := by
      simp only [g', Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hg,
        Matrix.submatrix_one_equiv]
    have hBlk (r : Qubit) : gBlk g' r 0 = gBlk g r a := by
      ext i j
      simp [g', gBlk, id', e]
    have hPas : IsPassiveColSlice g' 0 := by
      intro r s i j hij
      rw [hBlk, hBlk]
      exact hPass a r s i j hij
    obtain ⟨V, u₀, u₁, hvl, hvr, h₀, h₁, hNorm⟩ :=
      passive_col0_exact_factorization g' hgl hPas
    let u (i : M) (r : Qubit) := if r = 0 then u₀ i else u₁ i
    refine ⟨V, u, hvl, hvr, fun i => ?_, fun r => ?_⟩
    · simpa [Fin.sum_univ_two, u] using hNorm i
    · fin_cases r
      · simpa [u, hBlk] using h₀
      · simpa [u, hBlk] using h₁
  choose V u hVl hVr hNorm hBlk using hColumn
  refine ⟨V, u, fun a => ⟨hVl a, hVr a⟩, hNorm, hBlk, ?_⟩
  intro i j
  have hCross := gBlk_col_gram_sum g hg 0 1
  have he := congrFun (congrFun hCross i) j
  simp only [Fin.sum_univ_two, Fin.zero_ne_one, if_false, Matrix.add_apply, Matrix.zero_apply] at he
  have hEntry (a : Qubit) : ((gBlk g a 0)ᴴ * gBlk g a 1) i j =
      star (u 0 i a) * ((V 0)ᴴ * V 1) i j * u 1 j a := by
    rw [hBlk, hBlk, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
    have hAssoc :
        ((Matrix.diagonal (fun k => star (u 0 k a)) * (V 0)ᴴ) *
          (V 1 * Matrix.diagonal (fun k => u 1 k a))) =
        (Matrix.diagonal (fun k => star (u 0 k a)) * ((V 0)ᴴ * V 1)) *
          Matrix.diagonal (fun k => u 1 k a) := by simp only [Matrix.mul_assoc]
    change ((Matrix.diagonal (fun k => star (u 0 k a)) * (V 0)ᴴ) *
      (V 1 * Matrix.diagonal (fun k => u 1 k a))) i j = _
    rw [hAssoc, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hEntry, hEntry] at he
  simp only [Fin.sum_univ_two]
  linear_combination he

private def matterBlock {M : Type*} (g : CMatrix (Qubit × M) (Qubit × M)) (i j : M) :
    CMatrix Qubit Qubit := fun r s => g (r,i) (s,j)

private theorem fractionalOrbitGate_herm : fractionalOrbitGateᴴ = fractionalOrbitGate := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [fractionalOrbitGate, Matrix.conjTranspose_apply, Complex.star_def, map_ofNat, Fin.val_eq_val]

private theorem fractionalOrbitGate_matter_blocks_noncommute :
    ¬ Commute (matterBlock fractionalOrbitGate 0 0) (matterBlock fractionalOrbitGate 0 1) := by
  intro h
  have he := congrFun (congrFun h.eq 0) 0
  norm_num [matterBlock, fractionalOrbitGate, Matrix.mul_apply, Fin.sum_univ_two, Fin.val_eq_val] at he

/-- The frozen fractional-orbit gate already rules out a fixed matter
vector on each column. Its order-two group also rules out an all-product
classification or a common matter frame with one qubit permutation per gate.
This control concerns the one-site group and its two-column Gram laws. -/
theorem both_passive_columns_group_counterexample :
    ∃ (S : Set (CMatrix (Qubit × Fin 4) (Qubit × Fin 4)))
      (g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4)),
      (1 : CMatrix (Qubit × Fin 4) (Qubit × Fin 4)) ∈ S ∧ g ∈ S ∧
      (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧ (∀ x ∈ S, xᴴ ∈ S) ∧
      (∀ x ∈ S, xᴴ * x = 1 ∧ x * xᴴ = 1 ∧ ∀ a, IsPassiveColSlice x a) ∧
      (¬ ∃ (ψ : Qubit → ℂ) (V : CMatrix (Fin 4) (Fin 4)),
        Vᴴ * V = 1 ∧ ∀ r, gBlk g r 0 = ψ r • V) ∧ ¬ IsProductLocalA g ∧
      (¬ ∃ U : CMatrix Qubit Qubit, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        ∀ x ∈ S, PreservesZOnA
          ((Uᴴ ⊗ₖ (1 : CMatrix (Fin 4) (Fin 4))) * x * (U ⊗ₖ (1 : CMatrix (Fin 4) (Fin 4))))) := by
  let T := CMatrix (Qubit × Fin 4) (Qubit × Fin 4)
  let g := fractionalOrbitGate
  let S : Set T := {x | x = 1 ∨ x = g}
  have hgH : gᴴ = g := fractionalOrbitGate_herm
  have hgg : g * g = 1 := fractionalOrbitGate_sq
  have h1 (a : Qubit) : IsPassiveColSlice (1 : T) a := by
    have hBlk (r : Qubit) : gBlk (1 : T) r a = if r = a then 1 else 0 := by
      ext i j
      change (1 : CMatrix (Qubit × Fin 4) (Qubit × Fin 4)) (r,i) (a,j) =
        (if r = a then (1 : CMatrix (Fin 4) (Fin 4)) else 0) i j
      by_cases h : r = a <;> simp [Matrix.one_apply, h]
    intro r s i j hij
    rw [hBlk, hBlk]
    split_ifs <;> simp [Matrix.one_apply_ne hij]
  refine ⟨S, g, Or.inl rfl, Or.inr rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x (rfl | rfl) y (rfl | rfl)
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inl hgg
  · rintro x (rfl | rfl)
    · exact Or.inl Matrix.conjTranspose_one
    · exact Or.inr hgH
  · rintro x (rfl | rfl)
    · exact ⟨by simp, by simp, h1⟩
    · exact ⟨by rw [hgH, hgg], by rw [hgH, hgg], fractionalOrbitGate_passive⟩
  · rintro ⟨ψ, V, hVl, hForm⟩
    have he : (gBlk g 0 0)ᴴ * gBlk g 0 0 = (star (ψ 0) * ψ 0) • 1 := by
      rw [hForm]
      simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hVl, mul_comm (ψ 0)]
    have h00 := congrFun (congrFun he 0) 0
    have h22 := congrFun (congrFun he 2) 2
    norm_num [g, fractionalOrbitGate, gBlk, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_four, Complex.star_def, map_ofNat, Fin.val_eq_val] at h00 h22
    have hz : (1 / 2 : ℂ) = 1 := h00.trans h22.symm
    norm_num at hz
  · rintro ⟨U,V,hg⟩
    have he (i j : Fin 4) : matterBlock g i j = V i j • U := by
      rw [hg]
      ext a b
      change U a b * V i j = V i j * U a b
      exact mul_comm _ _
    apply fractionalOrbitGate_matter_blocks_noncommute
    rw [show fractionalOrbitGate = g from rfl, he, he]
    exact ((Commute.refl U).smul_left _).smul_right _
  · rintro ⟨U, hUl, hUr, hFrame⟩
    let Y := (Uᴴ ⊗ₖ (1 : CMatrix (Fin 4) (Fin 4))) * g * (U ⊗ₖ (1 : CMatrix (Fin 4) (Fin 4)))
    obtain ⟨π, hπ⟩ := hFrame g (Or.inr rfl)
    have he (i j : Fin 4) : matterBlock Y i j = Uᴴ * matterBlock g i j * U := by
      ext a b
      simp only [Y, matterBlock, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
      simp [Matrix.one_apply, mul_ite, ite_mul]
    have hId : matterBlock Y 2 2 = 1 := by
      rw [he]
      have hG : matterBlock g 2 2 = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> norm_num [matterBlock, g, fractionalOrbitGate, Matrix.one_apply]
      rw [hG, Matrix.mul_one, hUl]
    have hPi : ∀ a : Qubit, π a = a := by
      intro a
      by_contra hne
      have hz := hπ a a 2 2 (fun h => hne h.symm)
      change matterBlock Y 2 2 a a = 0 at hz
      rw [hId, Matrix.one_apply_eq] at hz
      exact one_ne_zero hz
    have hD (i j : Fin 4) : matterBlock Y i j = Matrix.diagonal (fun a => matterBlock Y i j a a) := by
      ext a b
      by_cases hab : a = b
      · subst b; simp
      · exact (hπ a b i j (by simpa only [hPi b] using hab)).trans (Matrix.diagonal_apply_ne _ hab).symm
    have hCom : Commute (matterBlock Y 0 0) (matterBlock Y 0 1) := by
      show matterBlock Y 0 0 * matterBlock Y 0 1 = matterBlock Y 0 1 * matterBlock Y 0 0
      rw [hD 0 0, hD 0 1, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      simp only [mul_comm]
    apply fractionalOrbitGate_matter_blocks_noncommute
    have h0 (X : CMatrix Qubit Qubit) : U * (Uᴴ * X) = X := by
      rw [← Matrix.mul_assoc, hUr, Matrix.one_mul]
    have hCom' := congrArg (fun T : CMatrix Qubit Qubit => U * T * Uᴴ) hCom.eq
    rw [he, he] at hCom'
    simpa only [Matrix.mul_assoc, h0, hUr, Matrix.mul_one] using hCom'

open private unitary_scalar_col0_product_or_preservesZ local_group_preservesZ_or_product
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3FinalClose

/-- A sufficient scalar-Gram version of the subgroup argument. A column
norm, a column cross Gram, and a row cross Gram suffice on each gate. -/
theorem passive_scalar_gram_subgroup_dichotomy {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (S : Set (CMatrix (Qubit × M) (Qubit × M)))
    (hMul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S)
    (hUnit : ∀ g ∈ S, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hGrams : ∀ g ∈ S, ∃ q z v : ℂ,
      (gBlk g 0 0)ᴴ * gBlk g 0 0 = q • 1 ∧
      (gBlk g 0 0)ᴴ * gBlk g 1 0 = z • 1 ∧
      gBlk g 0 0 * (gBlk g 0 1)ᴴ = v • 1) :
    (∀ g ∈ S, PreservesZOnA g) ∨ (∀ g ∈ S, IsProductLocalA g) := by
  apply local_group_preservesZ_or_product S hMul hUnit
  intro g hg
  obtain ⟨q,z,v,hq,hz,hv⟩ := hGrams g hg
  exact unitary_scalar_col0_product_or_preservesZ (Classical.arbitrary M) g (hUnit g hg).1
    q z v hq hz hv

/-- On diagonal matter, the three scalar Grams on the site-A subgroup
suffice for PPT at arbitrary depth, with no classification at site B. -/
theorem ctx_diagonal_ppt_of_scalar_gram_siteA
    (ctx : QuantumContext B) (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hGrams : ∀ g, localLiftA g ∈ ctx.G → ∃ q z v : ℂ,
      (gBlk g 0 0)ᴴ * gBlk g 0 0 = q • 1 ∧
      (gBlk g 0 0)ᴴ * gBlk g 1 0 = z • 1 ∧
      gBlk g 0 0 * (gBlk g 0 1)ᴴ = v • 1)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  let S := {g | localLiftA g ∈ ctx.G}
  have hMul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := by
    intro x hx y hy
    change localLiftA (x * y) ∈ ctx.G
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul]
    exact ctx.hG_mul _ hx _ hy
  have hUnit : ∀ x ∈ S, xᴴ * x = 1 ∧ x * xᴴ = 1 := by
    intro x hx
    have hu := (ctx.hG_unit _ hx).1
    have hx' := localLiftA_unitary_left x hu
    exact ⟨hx', mul_eq_one_comm.mp hx'⟩
  have hClose : HeadlineShadowGQuantumB2Ge3Master.HasOneSitePassiveSepClosureA ctx := by
    rcases passive_scalar_gram_subgroup_dichotomy S hMul hUnit hGrams with hZ | hProduct
    · exact Or.inl hZ
    · exact Or.inr (Or.inl hProduct)
  exact isPSDProductSum_ppt
    (HeadlineShadowGQuantumB2Ge3Master.oneSitePassiveSepClosureA_sep ctx w hw hω word hMem ρ hρ hClose)

open HeadlineShadowGQuantumB2R12ClockedGraphs (ketBra)

private def pureSliceBlock {M : Type*} [Fintype M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (u : Qubit → ℂ) (r : Qubit) : CMatrix M M :=
  ∑ a : Qubit, u a • gBlk g r a

/-- Extract the two pure-slice Gram families, including the adjoint, and
the joint population probe from a literal rank-two product-sum preparation.
The two matter vectors may be nonorthogonal. -/
theorem ctx_rank_two_pure_slice_probes_in_strictB2L
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (u : Qubit → Qubit → ℂ) (τ : Qubit → CMatrix Qubit Qubit)
    (hIndep : ∀ x y : ℂ, x • τ 0 + y • τ 1 = 0 → x = 0 ∧ y = 0)
    (hω : ∀ a b c d : Qubit, ctx.ω.matrix (a,b) (c,d) =
      ∑ t : Qubit, u t a * star (u t c) * τ t b d)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) :
    let F (t r : Qubit) : CMatrix (Qubit × B) (Qubit × B) := ∑ a, u t a • gBlk g r a
    let Fadj (t r : Qubit) : CMatrix (Qubit × B) (Qubit × B) := ∑ a, u t a • gBlk gᴴ r a
    (∀ t r s, InStrictB2L H ((F t r)ᴴ * F t s) ∧ InStrictB2L H ((Fadj t r)ᴴ * Fadj t s)) ∧
    (∀ k : Qubit × B,
      compressedEffect ctx.ω.matrix (localLiftA g) k =
        ∑ t : Qubit, (τ t).trace • ∑ r : Qubit,
          ketBra (fun i => star (F t r k i)) (fun i => star (F t r k i))) ∧
    (∀ k, InStrictB2LReal H (compressedEffect ctx.ω.matrix (localLiftA g) k)) := by
  intro F Fadj
  have hGram (g' : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
      (hg' : localLiftA g' ∈ ctx.G) (t r s : Qubit) :
      InStrictB2L H ((pureSliceBlock g' (u t) r)ᴴ * pureSliceBlock g' (u t) s) := by
    apply mem_L_complex_of_ann_kern H hDiag hNe
    intro X hx hd
    let G (i : Qubit) := (pureSliceBlock g' (u i) r)ᴴ * pureSliceBlock g' (u i) s
    have hZero : (G 0 * X).trace • τ 0 + (G 1 * X).trace • τ 1 = 0 := by
      ext p q
      have hz := congrFun (congrFun
        (ctx.hAnn _ hg' X ((hKern X).mpr ⟨hx, hd⟩)).1 (s,p)) (r,q)
      rw [partialTraceRight_localLiftA_entry] at hz
      have hCombo :
          (∑ a : Qubit, ∑ b : Qubit,
            ctx.ω.matrix (a,p) (b,q) • ((gBlk g' r b)ᴴ * gBlk g' s a)) =
          τ 0 p q • G 0 + τ 1 p q • G 1 := by
        ext i j
        simp only [hω, G, pureSliceBlock, Fin.sum_univ_two, Matrix.conjTranspose_add,
          Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul]
        ring
      rw [hCombo, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul] at hz
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hz ⊢
      simpa only [mul_comm] using hz
    have hd := hIndep _ _ hZero
    fin_cases t
    · exact hd.1
    · exact hd.2
  refine ⟨fun t r s => ⟨hGram g hg t r s, ?_⟩, ?_,
    compressedEffect_in_L_real ctx H hH hDiag hNe hKern _ hg⟩
  · have hg' : localLiftA gᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]
      exact ctx.hG_adj _ hg
    exact hGram gᴴ hg' t r s
  · intro k
    have hMarg (a c : Qubit) : matterMarginalA ctx.ω.matrix a c =
        ∑ t : Qubit, u t a * star (u t c) * (τ t).trace := by
      simp only [matterMarginalA, hω, Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
      exact Finset.sum_comm
    rw [compressedEffect_localLiftA_eq]
    ext i j
    simp only [hMarg, F, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, ketBra, Pi.star_apply, star_star, star_add, star_mul', smul_eq_mul]
    ring

private theorem qubit_partialTranspose_reduction (R : CMatrix Path Path) :
    let J : CMatrix Qubit Qubit := !![0, 1; -1, 0]
    let U : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ J
    Classification.partialTranspose R =
      U * (partialTraceRight R ⊗ₖ (1 : CMatrix Qubit Qubit) - R) * Uᴴ := by
  intro J U
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [J, U, Classification.partialTranspose, partialTraceRight, Matrix.kroneckerMap_apply,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem partialTraceRight_sub_real_smul_one {ι κ : Type*}
    [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (R : CMatrix (ι × κ) (ι × κ)) (x : ℝ) :
    partialTraceRight (R - x • (1 : CMatrix (ι × κ) (ι × κ))) =
      partialTraceRight R - ((Fintype.card κ : ℝ) * x) • (1 : CMatrix ι ι) := by
  ext a b
  by_cases hab : a = b
  · subst b
    simp [partialTraceRight, Matrix.sub_apply, Matrix.smul_apply, Finset.sum_sub_distrib, nsmul_eq_mul]
  · simp [partialTraceRight, Matrix.sub_apply, Matrix.smul_apply, hab]

private theorem ppt_of_spectrum_interval (R : CMatrix Path Path) (a b : ℝ)
    (hLower : (R - a • (1 : CMatrix Path Path)).PosSemidef)
    (hUpper : (b • (1 : CMatrix Path Path) - R).PosSemidef) (hRatio : b ≤ 2 * a) :
    (Classification.partialTranspose R).PosSemidef := by
  have hLower' := partialTraceRight_positive _ hLower
  rw [partialTraceRight_sub_real_smul_one, show Fintype.card Qubit = 2 from rfl] at hLower'
  have hK := hLower'.kronecker (Matrix.PosSemidef.one : (1 : CMatrix Qubit Qubit).PosSemidef)
  have hKr :
      (partialTraceRight R - (↑(2 : ℕ) * a : ℝ) • (1 : CMatrix Qubit Qubit)) ⊗ₖ
          (1 : CMatrix Qubit Qubit) =
      partialTraceRight R ⊗ₖ (1 : CMatrix Qubit Qubit) -
          (↑(2 : ℕ) * a : ℝ) • (1 : CMatrix Path Path) := by
    ext ⟨r,p⟩ ⟨s,q⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, sub_mul, Complex.real_smul]
    rw [show (1 : CMatrix Path Path) (r,p) (s,q) =
      (1 : CMatrix Qubit Qubit) r s * (1 : CMatrix Qubit Qubit) p q by
        rw [← Matrix.one_kronecker_one]
        rfl]
    ring
  rw [hKr] at hK
  have hSlack : ((2 * a - b) • (1 : CMatrix Path Path)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sub_nonneg.mpr hRatio)
  have hSum := (hK.add hUpper).add hSlack
  have hEq : (partialTraceRight R ⊗ₖ (1 : CMatrix Qubit Qubit) -
      (↑(2 : ℕ) * a : ℝ) • (1 : CMatrix Path Path)) + (b • 1 - R) +
      (2 * a - b) • 1 = partialTraceRight R ⊗ₖ (1 : CMatrix Qubit Qubit) - R := by
    push_cast
    module
  rw [hEq] at hSum
  rw [qubit_partialTranspose_reduction]
  exact hSum.mul_mul_conjTranspose_same _

private theorem partialTraceRight_real_smul_one_sub {ι κ : Type*}
    [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (R : CMatrix (ι × κ) (ι × κ)) (x : ℝ) :
    partialTraceRight (x • (1 : CMatrix (ι × κ) (ι × κ)) - R) =
      ((Fintype.card κ : ℝ) * x) • (1 : CMatrix ι ι) - partialTraceRight R := by
  ext a b
  by_cases hab : a = b
  · subst b
    simp [partialTraceRight, Matrix.sub_apply, Matrix.smul_apply, Finset.sum_sub_distrib, nsmul_eq_mul]
  · simp [partialTraceRight, Matrix.sub_apply, Matrix.smul_apply, hab]

/-- A joint input spectrum lying in an interval whose upper endpoint is at
most twice its lower endpoint gives PPT after any allowed local word. -/
theorem ctx_word_ppt_of_input_spectrum_interval
    (ctx : QuantumContext B)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (a b : ℝ)
    (hLower : (ctx.ω.matrix ⊗ₖ ρM -
      a • (1 : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))).PosSemidef)
    (hUpper : (b • (1 : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) -
      ctx.ω.matrix ⊗ₖ ρM).PosSemidef)
    (hRatio : b ≤ 2 * a) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  let W := localCircuit word
  have hW : W * Wᴴ = 1 := (ctx.hG_unit _ (localCircuit_mem_ctx ctx word hMem)).2
  let Y := W * (ctx.ω.matrix ⊗ₖ ρM) * Wᴴ
  let n : ℝ := Fintype.card (Qubit × B)
  have hLowY : (Y - a • 1).PosSemidef := by
    have hy := hLower.mul_mul_conjTranspose_same W
    simpa only [Y, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hW] using hy
  have hHighY : (b • 1 - Y).PosSemidef := by
    have hy := hUpper.mul_mul_conjTranspose_same W
    simpa only [Y, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hW] using hy
  have hLower' := partialTraceRight_positive _ hLowY
  have hUpper' := partialTraceRight_positive _ hHighY
  rw [partialTraceRight_sub_real_smul_one] at hLower'
  rw [partialTraceRight_real_smul_one_sub] at hUpper'
  apply ppt_of_spectrum_interval (partialTraceRight Y) (n * a) (n * b) hLower' hUpper'
  calc
    n * b ≤ n * (2 * a) := mul_le_mul_of_nonneg_left hRatio (by positivity)
    _ = 2 * (n * a) := by ring

/-- The same input spectral interval excludes the native headline threshold. -/
theorem ctx_word_not_gie_of_input_spectrum_interval
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B)) (a b : ℝ)
    (hLower : (ctx.ω.matrix ⊗ₖ ρM.matrix -
      a • (1 : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))).PosSemidef)
    (hUpper : (b • (1 : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) -
      ctx.ω.matrix ⊗ₖ ρM.matrix).PosSemidef)
    (hRatio : b ≤ 2 * a)
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_word_ppt_of_input_spectrum_interval ctx word hMem ρM.matrix a b hLower hUpper hRatio

open HeadlineShadowGQuantumB2FourVertexCore (ActiveSliceForm activeSliceForm_pop_slices)
open private ketBra_pair_smul from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Closing
open HeadlineShadowGQuantumB2FourVertexClose
  (ActiveSliceFormGen invSectorP_herm invSectorP_idem
    invSectorP_orth weightedSignedC4_alpha_tilted_no_scal_W)
open HeadlineShadowGQuantumB2R12ClockedGraphs (vecIP strictB2_diagonal_normal_scalar_on_connected)
open HeadlineShadowGQuantumB2ShiftedAndR2Close (activeSliceFormGen_beta_coords_ne_zero invSectorP_sub_eq)

private theorem affine_commutant_of_nondiag_shadow
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (H K R : CMatrix M M) (hConn : IsConnectedGraph H)
    (hK : InStrictB2L H K) (hR : InStrictB2L H R)
    (hKoff : ∃ i j, i ≠ j ∧ K i j ≠ 0) (hRK : Commute R K) :
    ∃ a b : ℂ, R = a • 1 + b • K := by
  obtain ⟨d, c, hKD⟩ := hK
  obtain ⟨e, u, hRD⟩ := hR
  obtain ⟨i, j, hij, hne⟩ := hKoff
  have hc : c ≠ 0 := by
    intro hz
    exact hne (by rw [hKD, hz, zero_smul, add_zero, Matrix.diagonal_apply_ne _ hij])
  let b := u / c
  have hEq : R - b • K = Matrix.diagonal (fun i => e i - b * d i) := by
    have hbc : b * c = u := div_mul_cancel₀ u hc
    rw [hKD,hRD]
    ext x y
    by_cases he : x = y
    · subst y
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply_eq,
        Matrix.smul_apply, smul_eq_mul]
      linear_combination -H x x * hbc
    · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply_ne _ he,
        Matrix.smul_apply, smul_eq_mul, zero_add]
      linear_combination -H x y * hbc
  have hComm : Commute (Matrix.diagonal (fun i => e i - b * d i)) K := by
    rw [← hEq]
    exact hRK.sub_left ((Commute.refl K).smul_left _)
  have hComm' := hComm.eq
  rw [hKD] at hComm'
  obtain ⟨a, ha⟩ := strictB2_diagonal_normal_scalar_on_connected H hConn d c hc _ hComm'
  refine ⟨a, b, ?_⟩
  have hD : Matrix.diagonal (fun i => e i - b * d i) = a • (1 : CMatrix M M) := by
    ext x y
    by_cases hxy : x = y
    · subst y
      simp [ha]
    · simp [Matrix.diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy]
  rw [hD] at hEq
  exact sub_eq_iff_eq_add.mp hEq

private theorem beta_cross_row_form
    {M : Type*} [Fintype M] [DecidableEq M]
    (G : CMatrix M M) (hG : G.IsHermitian) (hGsq : G * G = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (F : ActiveSliceFormGen G g)
    (hW : ∀ i, F.Wᴴ * invSectorP G i = invSectorP G i * F.Wᴴ) :
    let S := (-(F.u0p 0 * F.u0p 1)) • invSectorP G 0 +
      (-(F.u0m 0 * F.u0m 1)) • invSectorP G 1
    gBlk g 0 0 * (gBlk g 0 1)ᴴ = F.V0 * (S * F.Wᴴ) * F.V0ᴴ := by
  let P := invSectorP G 0
  let N := invSectorP G 1
  intro S
  have hPP : P * P = P := invSectorP_idem G hGsq 0
  have hNN : N * N = N := invSectorP_idem G hGsq 1
  have hPN : P * N = 0 := invSectorP_orth G hGsq 0 1 (by decide)
  have hNP : N * P = 0 := invSectorP_orth G hGsq 1 0 (by decide)
  rw [F.hBlk0 0, F.hBlk1 0]
  simp only [HeadlineShadowGQuantumB2FourVertexCore.orthQubitVec, Matrix.cons_val_zero,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    star_neg, star_star, (invSectorP_herm G hG 0).eq, (invSectorP_herm G hG 1).eq,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hFour (X Y : CMatrix M M) (he : F.Wᴴ * Y = Y * F.Wᴴ) :
      (F.V0 * X) * (F.Wᴴ * (Y * F.V0ᴴ)) = F.V0 * ((X * Y) * F.Wᴴ) * F.V0ᴴ := by
    simp only [Matrix.mul_assoc, ← he]
  rw [hFour P P (hW 0), hFour P N (hW 1), hFour N P (hW 0), hFour N N (hW 1)]
  simp only [hPP, hPN, hNP, hNN, Matrix.zero_mul, Matrix.mul_zero,
    smul_zero, add_zero, zero_add, S, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul]
  module

private theorem beta_row_zero_transport_scalar_sector
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (H G : CMatrix M M) (hConn : IsConnectedGraph H)
    (hG : G.IsHermitian) (hGsq : G * G = 1)
    (g : CMatrix (Qubit × M) (Qubit × M))
    (F : ActiveSliceFormGen G g) (hIP : ‖vecIP F.u0p F.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hW : ∀ i, F.Wᴴ * invSectorP G i = invSectorP G i * F.Wᴴ)
    (hR : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 1)ᴴ))
    (hVL : InStrictB2L H (F.V0 * G * F.V0ᴴ))
    (hVoff : ∃ i j, i ≠ j ∧ (F.V0 * G * F.V0ᴴ) i j ≠ 0) :
    ∃ z : ℂ, invSectorP G 0 * F.W * invSectorP G 0 = z • invSectorP G 0 := by
  let V := F.V0
  let P := invSectorP G 0
  let N := invSectorP G 1
  let D := V * G * Vᴴ
  let c := -(F.u0p 0 * F.u0p 1)
  let e := -(F.u0m 0 * F.u0m 1)
  let S := c • P + e • N
  let R := gBlk g 0 0 * (gBlk g 0 1)ᴴ
  obtain ⟨h₀, h₁, _, _⟩ :=
    activeSliceFormGen_beta_coords_ne_zero F.u0p F.u0m F.hu0p F.hu0m hIP hBeta
  have hc : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h₀ h₁)
  have hPP : P * P = P := invSectorP_idem G hGsq 0
  have hPN : P * N = 0 := invSectorP_orth G hGsq 0 1 (by decide)
  have hNP : N * P = 0 := invSectorP_orth G hGsq 1 0 (by decide)
  have hPh : Pᴴ = P := (invSectorP_herm G hG 0).eq
  have hSub : P - N = G := invSectorP_sub_eq G
  have hPG : P * G = P := by
    calc
      P * G = P * (P - N) := congrArg (P * ·) hSub.symm
      _ = P := by rw [Matrix.mul_sub, hPP, hPN, sub_zero]
  have hPNcomm : Commute P N := hPN.trans hNP.symm
  have hPcomm : Commute P G := hSub ▸ (Commute.refl P).sub_right hPNcomm
  have hNcomm : Commute N G := hSub ▸ hPNcomm.symm.sub_right (Commute.refl N)
  have hWC : Commute F.Wᴴ G := by
    let W := F.Wᴴ
    have hComm : Commute W (P - N) :=
      (show Commute W P from hW 0).sub_right (show Commute W N from hW 1)
    change Commute W G
    exact (congrArg (Commute W) hSub).mp hComm
  have hSC : Commute S G := (hPcomm.smul_left _).add_left (hNcomm.smul_left _)
  have hForm : R = V * (S * F.Wᴴ) * Vᴴ := beta_cross_row_form G hG hGsq g F hW
  have hCancel (X : CMatrix M M) : Vᴴ * (V * X) = X := by
    rw [← Matrix.mul_assoc, F.hV0_l, Matrix.one_mul]
  have hRD : Commute R D := by
    show R * D = D * R
    rw [hForm]
    have hc' := ((hSC.mul_left hWC).eq :
      (S * F.Wᴴ) * G = G * (S * F.Wᴴ))
    change (V * (S * F.Wᴴ) * Vᴴ) * (V * G * Vᴴ) =
      (V * G * Vᴴ) * (V * (S * F.Wᴴ) * Vᴴ)
    simpa only [Matrix.mul_assoc, hCancel] using congrArg (fun X : CMatrix M M => V * X * Vᴴ) hc'
  obtain ⟨a,b,hRaff⟩ := affine_commutant_of_nondiag_shadow H D R hConn hVL hR hVoff hRD
  have hS : S * F.Wᴴ = a • (1 : CMatrix M M) + b • G := by
    have he := congrArg (fun X : CMatrix M M => Vᴴ * X * V) hRaff
    rw [hForm] at he
    have hVstar : Vᴴ * V = 1 := F.hV0_l
    simpa only [D, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, hCancel, hVstar, Matrix.mul_one, Matrix.one_mul] using he
  have hCorner := congrArg (fun T : CMatrix M M => P * T * P) hS
  have hCP : P * S = c • P := by
    simp only [S, Matrix.mul_add, Matrix.mul_smul, hPP, hPN, smul_zero, add_zero]
  change P * (S * F.Wᴴ) * P = P * (a • (1 : CMatrix M M) + b • G) * P at hCorner
  rw [← Matrix.mul_assoc P S, hCP] at hCorner
  simp only [Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hPG,
    hPP, ← add_smul] at hCorner
  have hSolve := congrArg (fun T : CMatrix M M => c⁻¹ • T) hCorner
  simp only [smul_smul, inv_mul_cancel₀ hc, one_smul] at hSolve
  have hAdj := congrArg Matrix.conjTranspose hSolve
  refine ⟨star (c⁻¹ * (a + b)), ?_⟩
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
    hPh, Matrix.mul_assoc] using hAdj


open HeadlineShadowGQuantumB2ConnectedGe3 (tiltedGt tiltedP tiltedP_zero tiltedP_one)
open HeadlineShadowGQuantumB2GraphDispatch (weightedSignedC4H)
open HeadlineShadowGQuantumB2Ge3Complete (bipartite_c4_eigenvector_ketbra_not_in_L)

/-- A commuting weighted signed-four-cycle beta gate cannot have
shadow-compatible axis transport, row Gram, and populations. -/
theorem weightedSignedC4_beta_commuting_shadow_transport_false
    (cs sn ct st : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs0 : cs ≠ 0) (hsn0 : sn ≠ 0)
    (hct : ct ^ 2 + st ^ 2 = 1) (hst0 : st ≠ 0)
    (hConn : IsConnectedGraph (weightedSignedC4H cs sn))
    (g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4)) (hUnit : g * gᴴ = 1)
    (F : ActiveSliceForm (weightedSignedC4H cs sn) g)
    (hGt : F.Gtilde = tiltedGt cs sn ct st)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hW : ∀ i, F.Wᴴ * tiltedP cs sn ct st i = tiltedP cs sn ct st i * F.Wᴴ)
    (hRow : ∀ r, InStrictB2L (weightedSignedC4H cs sn) (gBlk g r 0 * (gBlk g r 1)ᴴ))
    (hV : InStrictB2L (weightedSignedC4H cs sn) (F.V0 * F.Gtilde * F.V0ᴴ))
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hPop : ∀ k : Fin 4,
      InStrictB2L (weightedSignedC4H cs sn)
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                     ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                     ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))))) :
    False := by
  let G := tiltedGt cs sn ct st
  have hP (i : Qubit) : invSectorP G i = tiltedP cs sn ct st i := by
    fin_cases i <;> rfl
  let F' : ActiveSliceFormGen G g :=
    { V0 := F.V0, hV0_l := F.hV0_l, hV0_r := F.hV0_r
      W := F.W, hW_l := F.hW_l, hW_r := F.hW_r
      u0p := F.u0p, u0m := F.u0m, hu0p := F.hu0p, hu0m := F.hu0m
      hBlk0 := fun r => by
        simpa only [hP, tiltedP_zero, tiltedP_one, hGt, G] using F.hBlk0 r
      hBlk1 := fun r => by
        simpa only [hP, tiltedP_zero, tiltedP_one, hGt, G] using F.hBlk1 r }
  have hVL : InStrictB2L (weightedSignedC4H cs sn) (F'.V0 * G * F'.V0ᴴ) := by simpa only [hGt] using hV
  have hGh : G.IsHermitian := by simpa only [hGt] using F.hGtilde_herm
  have hGs : G * G = 1 := by simpa only [hGt] using F.hGtilde_sq
  have hDoff (i j : Fin 4) (hij : i ≠ j) : (F'.V0 * G * F'.V0ᴴ) i j = 0 := by
    by_contra hne
    obtain ⟨z, hz⟩ :=
      beta_row_zero_transport_scalar_sector _ G hConn hGh hGs g F' F.hip_lt hBeta
        (fun i => by rw [hP]; exact hW i) (hRow 0) hVL ⟨i, j, hij, hne⟩
    rw [hP] at hz
    exact (weightedSignedC4_alpha_tilted_no_scal_W cs sn ct st hcs hcs0 hsn0 hct hst0
      g hUnit F hGt (hW 0) (hW 1) p0 p1 hp0 hp1 hpSum hPop).1 z hz
  let s (i : Fin 4) := (F'.V0 * G * F'.V0ᴴ) i i
  have hD : F'.V0 * G * F'.V0ᴴ = Matrix.diagonal s := by
    ext i j
    by_cases he : i = j
    · subst j
      simp [s]
    · rw [Matrix.diagonal_apply_ne _ he, hDoff i j he]
  let H := weightedSignedC4H cs sn
  let V := F.V0
  let W := F.W
  let P := invSectorP G 0
  let N := invSectorP G 1
  let D := V * G * Vᴴ
  change D = Matrix.diagonal s at hD
  let c := -(F.u0p 0 * F.u0p 1)
  let e := -(F.u0m 0 * F.u0m 1)
  let S := c • P + e • N
  let R := gBlk g 0 0 * (gBlk g 0 1)ᴴ
  have hδ : R = V * (S * Wᴴ) * Vᴴ :=
    beta_cross_row_form G hGh hGs g F' fun i => by rw [hP]; exact hW i
  have hC : Commute P N := (invSectorP_orth G hGs 0 1 (by decide)).trans
    (invSectorP_orth G hGs 1 0 (by decide)).symm
  have hSub : P - N = G := invSectorP_sub_eq G
  have hWP : Commute Wᴴ P := by
    change _ * invSectorP G 0 = invSectorP G 0 * _
    rw [hP]
    exact hW 0
  have hWN : Commute Wᴴ N := by
    change _ * invSectorP G 1 = invSectorP G 1 * _
    rw [hP]
    exact hW 1
  have hWS : Commute Wᴴ S := (hWP.smul_right _).add_right (hWN.smul_right _)
  have hWG : Commute Wᴴ G := hSub ▸ hWP.sub_right hWN
  have hSG : Commute S G :=
    hSub ▸ (((Commute.refl P).sub_right hC).smul_left c).add_left
      ((hC.symm.sub_right (Commute.refl N)).smul_left e)
  have hCancel (X : CMatrix (Fin 4) (Fin 4)) : Vᴴ * (V * X) = X := by
    rw [← Matrix.mul_assoc, F.hV0_l, Matrix.one_mul]
  have hRD : Commute R D := by
    show R * D = D * R
    rw [hδ]
    simpa only [D, Matrix.mul_assoc, hCancel] using
      congrArg (fun X : CMatrix (Fin 4) (Fin 4) => V * X * Vᴴ) (hSG.mul_left hWG).eq
  obtain ⟨r, f, hR⟩ := hRow 0
  change R = Matrix.diagonal r + f • H at hR
  have hTrG : G.trace = 0 := by
    simp [G, tiltedGt, weightedSignedC4Zbip, weightedSignedC4H, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_four]
  have hTrD : D.trace = 0 := by
    rw [show D = V * G * Vᴴ from rfl, Matrix.trace_mul_cycle, F.hV0_l, Matrix.one_mul, hTrG]
  have hDs : D * D = 1 := by
    have hV : V * Vᴴ = 1 := F.hV0_r
    calc
      D * D = V * (G * (Vᴴ * (V * (G * Vᴴ)))) := by simp only [D, Matrix.mul_assoc]
      _ = 1 := by rw [hCancel, ← Matrix.mul_assoc G G, hGs, Matrix.one_mul, hV]
  have hf : f = 0 := by
    by_contra hfn
    have hCom := hRD.symm.eq
    change D * R = R * D at hCom
    rw [hD, hR] at hCom
    obtain ⟨m, hm⟩ := strictB2_diagonal_normal_scalar_on_connected H hConn r f hfn s hCom
    have hT : (4 : ℂ) * m = 0 := by
      simpa [hD, Matrix.trace, Matrix.diag_apply, hm, Fintype.card_fin] using hTrD
    have hm0 : m = 0 := (mul_eq_zero.mp hT).resolve_left (by norm_num)
    have hZero : s = 0 := funext fun i => (hm i).trans hm0
    have hD0 : D = 0 := by
      rw [hD, hZero]
      ext i j
      simp [Matrix.diagonal_apply]
    rw [hD0, Matrix.zero_mul] at hDs
    exact zero_ne_one hDs
  rw [hf, zero_smul, add_zero] at hR
  let k : Fin 4 := 0
  let v (i : Fin 4) : ℂ := star (V k i)
  have hvBasis : Vᴴ.mulVec (Pi.single k 1) = v := by
    rw [Matrix.mulVec_single_one]
    rfl
  have hv0 : v ≠ 0 := by
    intro hv
    have hs := congrArg V.mulVec hv
    rw [← hvBasis, Matrix.mulVec_mulVec, F.hV0_r, Matrix.one_mulVec, Matrix.mulVec_zero] at hs
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun hs k)
  have hOnBasis (x : Fin 4 → ℂ) :
      (Matrix.diagonal x).mulVec (Pi.single k 1) = x k • (Pi.single k 1 : Fin 4 → ℂ) := by
    ext i
    rw [Matrix.mulVec_diagonal]
    by_cases he : i = k
    · subst i
      simp
    · simp [he]
  have hGv : G.mulVec v = s k • v := by
    have he := congrArg (fun A : CMatrix (Fin 4) (Fin 4) => Vᴴ * A) hD
    have hInt : G * Vᴴ = Vᴴ * Matrix.diagonal s := by
      simpa only [D, Matrix.mul_assoc, hCancel] using he
    have hMv := congrArg (fun A : CMatrix (Fin 4) (Fin 4) => A.mulVec (Pi.single k 1)) hInt
    simpa only [← Matrix.mulVec_mulVec, hOnBasis, Matrix.mulVec_smul, hvBasis] using hMv
  have hSv : (S * Wᴴ).mulVec v = r k • v := by
    have he := congrArg (fun A : CMatrix (Fin 4) (Fin 4) => Vᴴ * A) (hδ.symm.trans hR)
    have hInt : (S * Wᴴ) * Vᴴ = Vᴴ * Matrix.diagonal r := by
      simpa only [Matrix.mul_assoc, hCancel] using he
    have hMv := congrArg (fun A : CMatrix (Fin 4) (Fin 4) => A.mulVec (Pi.single k 1)) hInt
    simpa only [← Matrix.mulVec_mulVec, hOnBasis, Matrix.mulVec_smul, hvBasis] using hMv
  have hkSq : s k ^ 2 = 1 := by
    rw [hD, Matrix.diagonal_mul_diagonal] at hDs
    simpa [sq] using congrFun (congrFun hDs k) k
  obtain ⟨hup0,hup1,hum0,hum1⟩ :=
    activeSliceFormGen_beta_coords_ne_zero F.u0p F.u0m F.hu0p F.hu0m F.hip_lt hBeta
  have hc : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hup0 hup1)
  have he : e ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hum0 hum1)
  let B0 := ketBra v v
  have hPhase (z₀ : ℂ) (hl : z₀ ≠ 0) (hL : S.mulVec v = z₀ • v) :
      ∃ a : ℂ, Wᴴ.mulVec v = a • v := by
    have heq : z₀ • Wᴴ.mulVec v = r k • v := by
      simpa only [← hWS.eq, ← Matrix.mulVec_mulVec, hL, Matrix.mulVec_smul] using hSv
    refine ⟨z₀⁻¹ * r k, ?_⟩
    have hs := congrArg (fun x : Fin 4 → ℂ => z₀⁻¹ • x) heq
    simpa only [smul_smul, inv_mul_cancel₀ hl, one_smul] using hs
  have hPop0 := hPop k
  obtain ⟨hS0, hS1, _⟩ := activeSliceForm_pop_slices F k
  rw [hGt] at hS0 hS1
  change _ = ketBra (P.mulVec v) (P.mulVec v) + ketBra (N.mulVec v) (N.mulVec v) +
    vecIP F.u0p F.u0m • ketBra (P.mulVec v) (N.mulVec v) +
    star (vecIP F.u0p F.u0m) • ketBra (N.mulVec v) (P.mulVec v) at hS0
  change _ = ketBra (Wᴴ.mulVec (P.mulVec v)) (Wᴴ.mulVec (P.mulVec v)) +
    ketBra (Wᴴ.mulVec (N.mulVec v)) (Wᴴ.mulVec (N.mulVec v)) +
    star (vecIP F.u0p F.u0m) • ketBra (Wᴴ.mulVec (P.mulVec v)) (Wᴴ.mulVec (N.mulVec v)) +
    vecIP F.u0p F.u0m • ketBra (Wᴴ.mulVec (N.mulVec v)) (Wᴴ.mulVec (P.mulVec v)) at hS1
  have hRank (a : ℂ) (hWv : Wᴴ.mulVec v = a • v)
      (hVsector : (P.mulVec v = v ∧ N.mulVec v = 0) ∨
        (P.mulVec v = 0 ∧ N.mulVec v = v)) :
      InStrictB2L H B0 := by
    have hZeroR (u : Fin 4 → ℂ) : ketBra u 0 = 0 := by ext i j; simp [ketBra, Matrix.vecMulVec_apply]
    have hZeroL (u : Fin 4 → ℂ) : ketBra 0 u = 0 := by ext i j; simp [ketBra, Matrix.vecMulVec_apply]
    rcases hVsector with ⟨hPl, hNl⟩ | ⟨hPl, hNl⟩ <;>
      simp only [hPl, hNl, Matrix.mulVec_zero, hWv, hZeroL, hZeroR, smul_zero,
        zero_add, add_zero] at hS0 hS1
    all_goals
      rw [hS0, hS1, ketBra_pair_smul, smul_smul, ← add_smul] at hPop0
      let p : ℂ := (p0 : ℂ) + (p1 : ℂ) * (a * star a)
      have hNorm : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hR : p.re = p0 + p1 * ‖a‖ ^ 2 := by
        simp only [p, hNorm, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]
      have hp : p ≠ 0 := by
        intro hz
        rw [hz, Complex.zero_re] at hR
        nlinarith [mul_nonneg hp1.le (sq_nonneg ‖a‖)]
      have hh := inStrictB2L_smul p⁻¹ hPop0
      rwa [smul_smul, inv_mul_cancel₀ hp, one_smul] at hh
  have hRanks : InStrictB2L H (ketBra v v) := by
    rcases sq_eq_one_iff.mp hkSq with hs | hs
    · have hP1 : P.mulVec v = v := by
        change (((1 / 2 : ℝ) : ℂ) • (1 + G)).mulVec v = v
        rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hGv, hs, one_smul,
          ← two_smul ℂ v, smul_smul]
        norm_num
      have hN0 : N.mulVec v = 0 := by
        change (((1 / 2 : ℝ) : ℂ) • (1 - G)).mulVec v = 0
        rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hGv, hs, one_smul,
          sub_self, smul_zero]
      have hS : S.mulVec v = c • v := by
        simp only [S, Matrix.add_mulVec, Matrix.smul_mulVec, hP1, hN0, smul_zero, add_zero]
      obtain ⟨a, ha⟩ := hPhase c hc hS
      exact hRank a ha (Or.inl ⟨hP1,hN0⟩)
    · have hP0 : P.mulVec v = 0 := by
        change (((1 / 2 : ℝ) : ℂ) • (1 + G)).mulVec v = 0
        rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hGv, hs, neg_one_smul,
          add_neg_cancel, smul_zero]
      have hN1 : N.mulVec v = v := by
        change (((1 / 2 : ℝ) : ℂ) • (1 - G)).mulVec v = v
        rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hGv, hs, neg_one_smul,
          sub_neg_eq_add, ← two_smul ℂ v, smul_smul]
        norm_num
      have hS : S.mulVec v = e • v := by
        simp only [S, Matrix.add_mulVec, Matrix.smul_mulVec, hP0, hN1, smul_zero, zero_add]
      obtain ⟨a, ha⟩ := hPhase e he hS
      exact hRank a ha (Or.inr ⟨hP0,hN1⟩)
  rcases sq_eq_one_iff.mp hkSq with hs | hs
  · exact bipartite_c4_eigenvector_ketbra_not_in_L cs sn ct st hcs hcs0 hsn0 hct hst0
      v hv0 1 (Or.inl rfl) (by simpa only [hs, Complex.ofReal_one] using hGv) hRanks
  · exact bipartite_c4_eigenvector_ketbra_not_in_L cs sn ct st hcs hcs0 hsn0 hct hst0
      v hv0 (-1) (Or.inr rfl) (by simpa only [hs, Complex.ofReal_neg, Complex.ofReal_one] using hGv) hRanks


open HeadlineShadowGQuantumB2FourVertexCore (localA_r2_typeI_adj_slice_grams_in_L)
open HeadlineShadowGQuantumB2ShiftedAndR2Close (nonbipartite_shifted_twoSite_beta_V0_in_L)

private theorem weightedSignedC4_connected (cs sn : ℝ) (hcs : cs ≠ 0) (hsn : sn ≠ 0) :
    IsConnectedGraph (weightedSignedC4H cs sn) := by
  let H := weightedSignedC4H cs sn
  have h02 : H 0 2 ≠ 0 := by
    simpa [H, weightedSignedC4H] using Complex.ofReal_ne_zero.mpr hcs
  have h03 : H 0 3 ≠ 0 := by
    simpa [H, weightedSignedC4H] using Complex.ofReal_ne_zero.mpr hsn
  have h21 : H 2 1 ≠ 0 := by
    simpa [H, weightedSignedC4H] using neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hsn)
  have p02 : graphReach H 0 2 := Relation.ReflTransGen.single ⟨by decide, h02⟩
  have p03 : graphReach H 0 3 := Relation.ReflTransGen.single ⟨by decide, h03⟩
  have p21 : graphReach H 2 1 := Relation.ReflTransGen.single ⟨by decide, h21⟩
  have hReach (i : Fin 4) : graphReach H 0 i := by
    fin_cases i
    · exact Relation.ReflTransGen.refl
    · exact p02.trans p21
    · exact p02
    · exact p03
  intro i j
  exact ((graphReach_equiv H (weightedSignedC4H_herm cs sn)).symm (hReach i)).trans (hReach j)

/-- Literal-context weighted signed-four-cycle exclusion for a commuting
site-A beta and an active signed site-B partner with a nondegenerate probe. -/
theorem ctx_weightedSignedC4_beta_pair_false_of_commuting_transport
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (C : WeightedSignedC4Gauge (Qubit × B) H)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit, ctx.ω.matrix (a1,b1) (a2,b2) =
      if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hMargA : ∀ a1 a2 : Qubit, matterMarginalA ctx.ω.matrix a1 a2 =
      if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (G : CMatrix (Qubit × B) (Qubit × B)) (hGh : G.IsHermitian) (hGs : G * G = 1)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (Fg : ActiveSliceFormGen G g) (hipA : ‖vecIP Fg.u0p Fg.u0m‖ < 1)
    (hBeta : ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2)
    (hFgW : Fg.W * G * Fg.Wᴴ = G)
    (Fh : ActiveSliceFormGen G h) (hipB : ‖vecIP Fh.u0p Fh.u0m‖ < 1)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hFhW : Fh.Wᴴ * G * Fh.W = (σ : ℂ) • G)
    (hNonDeg : ‖Fg.u0p 0‖ ^ 2 ≠ 1 / 2 ∨
      (w (0, 0) - σ * w (0, 1)) + (w (1, 0) - σ * w (1, 1)) ≠ 0)
    (ct st : ℝ) (hct : ct ^ 2 + st ^ 2 = 1) (hst : st ≠ 0)
    (hAxis : C.toCanon G = tiltedGt C.cs C.sn ct st) :
    False := by
  let Hc := weightedSignedC4H C.cs C.sn
  let D := C.toCanon G
  let V := C.toCanon Fg.V0
  let W := C.toCanon Fg.W
  let s (i : Fin 4) : ℝ := ct * if i.val < 2 then 1 else -1
  have hOne : C.toCanon (1 : CMatrix (Qubit × B) (Qubit × B)) = 1 := by
    unfold WeightedSignedC4Gauge.toCanon
    rw [Matrix.submatrix_one_equiv, Matrix.mul_one, C.diag_unitary_left]
  have hV_l : Vᴴ * V = 1 := by rw [← C.toCanon_conjTranspose, ← C.toCanon_mul, Fg.hV0_l, hOne]
  have hV_r : V * Vᴴ = 1 := mul_eq_one_comm.mp hV_l
  have hW_l : Wᴴ * W = 1 := by rw [← C.toCanon_conjTranspose, ← C.toCanon_mul, Fg.hW_l, hOne]
  have hW_r : W * Wᴴ = 1 := mul_eq_one_comm.mp hW_l
  have hConj : W * D * Wᴴ = D := by
    simpa only [C.toCanon_mul, C.toCanon_conjTranspose] using congrArg C.toCanon hFgW
  have hComm : Commute Wᴴ D := by
    have he := congrArg (fun T : CMatrix (Fin 4) (Fin 4) => Wᴴ * T) hConj
    have hCancel (T : CMatrix (Fin 4) (Fin 4)) : Wᴴ * (W * T) = T := by
      rw [← Matrix.mul_assoc, hW_l, Matrix.one_mul]
    exact (by simpa only [Matrix.mul_assoc, hCancel] using he.symm : Wᴴ * D = D * Wᴴ)
  have hConj' : Wᴴ * D * W = D := by rw [hComm.eq, Matrix.mul_assoc, hW_l, Matrix.mul_one]
  have hDiagS : Matrix.diagonal (fun i => (s i : ℂ)) = (ct : ℂ) • weightedSignedC4Zbip := by
    ext i j
    by_cases h : i = j
    · subst j
      fin_cases i <;> simp [s, weightedSignedC4Zbip]
    · simp [Matrix.diagonal_apply_ne _ h, weightedSignedC4Zbip]
  have hDef : D = Matrix.diagonal (fun i => (s i : ℂ)) + (st : ℂ) • Hc := by
    rw [show D = tiltedGt C.cs C.sn ct st from hAxis, hDiagS]
    rfl
  have hAnti : Matrix.diagonal (fun i => (s i : ℂ)) * Hc +
      Hc * Matrix.diagonal (fun i => (s i : ℂ)) = 0 := by
    rw [hDiagS, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
      HeadlineShadowGQuantumB2ConnectedGe3.weightedSignedC4Zbip_anticomm_H, smul_zero]
  have hPlus : C.toCanon (1 + G) = 1 + D := by rw [C.toCanon_add, hOne]
  have hMinus : C.toCanon (1 - G) = 1 - D := by
    simp only [sub_eq_add_neg, ← neg_one_smul ℂ G, ← neg_one_smul ℂ D, C.toCanon_add, C.toCanon_smul, hOne]
    rfl
  have hP₀ : C.toCanon (invSectorP G 0) = ((1 / 2 : ℝ) : ℂ) • (1 + D) := by
    change C.toCanon (((1 / 2 : ℝ) : ℂ) • (1 + G)) = _
    rw [C.toCanon_smul, hPlus]
  have hP₁ : C.toCanon (invSectorP G 1) = ((1 / 2 : ℝ) : ℂ) • (1 - D) := by
    change C.toCanon (((1 / 2 : ℝ) : ℂ) • (1 - G)) = _
    rw [C.toCanon_smul, hMinus]
  let F : ActiveSliceForm Hc (C.toCanonLocal g) :=
    { s0 := s, γ0 := st, ρ0 := 1, hρ0_pos := by norm_num, hγ0_ne := hst
      hAnti := hAnti, Gtilde := D
      hGtilde_def := by simpa only [inv_one, Complex.ofReal_one, one_smul] using hDef
      hGtilde_herm := by
        show Dᴴ = D
        rw [← C.toCanon_conjTranspose, hGh.eq]
      hGtilde_sq := by rw [← C.toCanon_mul, hGs, hOne]
      V0 := V, hV0_l := hV_l, hV0_r := hV_r, W := W, hW_l := hW_l, hW_r := hW_r
      u0p := Fg.u0p, u0m := Fg.u0m, hu0p := Fg.hu0p, hu0m := Fg.hu0m, hip_lt := hipA
      hBlk0 := fun r => by
        rw [C.gBlk_toCanonLocal, Fg.hBlk0, C.toCanon_add, C.toCanon_smul, C.toCanon_smul,
          C.toCanon_mul, C.toCanon_mul, hP₀, hP₁]
      hBlk1 := fun r => by
        rw [C.gBlk_toCanonLocal, Fg.hBlk1, C.toCanon_add, C.toCanon_smul, C.toCanon_smul,
          C.toCanon_mul, C.toCanon_mul, C.toCanon_mul, C.toCanon_mul, hP₀, hP₁]
      hQ1_in_L := by rw [hConj']; exact ⟨_, (st : ℂ), hDef⟩ }
  have hGt : F.Gtilde = tiltedGt C.cs C.sn ct st := hAxis
  have hW (i : Qubit) :
      F.Wᴴ * tiltedP C.cs C.sn ct st i = tiltedP C.cs C.sn ct st i * F.Wᴴ := by
    change Commute Wᴴ (tiltedP C.cs C.sn ct st i)
    have hPlus' : Commute Wᴴ (1 + D) := (Commute.one_right _).add_right hComm
    have hMinus' : Commute Wᴴ (1 - D) := (Commute.one_right _).sub_right hComm
    fin_cases i
    · change Commute Wᴴ (tiltedP C.cs C.sn ct st 0)
      rw [tiltedP_zero, ← hAxis]
      exact hPlus'.smul_right _
    · change Commute Wᴴ (tiltedP C.cs C.sn ct st 1)
      rw [tiltedP_one, ← hAxis]
      exact hMinus'.smul_right _
  have hVnative :=
    nonbipartite_shifted_twoSite_beta_V0_in_L ctx H hDiag hNe hKern w hω_diag B0 B1
      hIndep hω_r2 p0 p1 hpSum hMargA G hGh hGs g h hg hh Fg hBeta 1 (Or.inl rfl)
      (by simpa only [Complex.ofReal_one, one_smul] using hFgW) Fh hipB σ hσ hFhW hNonDeg
  have hVcan : InStrictB2L (weightedSignedC4H C.cs C.sn) (F.V0 * F.Gtilde * F.V0ᴴ) := by
    have hV := (C.inStrictB2L_iff _).mp hVnative
    simpa only [C.toCanon_mul, C.toCanon_conjTranspose] using hV
  have hunit : g * gᴴ = 1 :=
    mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  have hunitCan : C.toCanonLocal g * (C.toCanonLocal g)ᴴ = 1 := by
    rw [← C.toCanonLocal_conjTranspose, ← C.toCanonLocal_mul, hunit]
    ext ⟨a, i⟩ ⟨b, j⟩
    by_cases hEq : a = b ∧ i = j
    · obtain ⟨rfl, rfl⟩ := hEq
      simpa [WeightedSignedC4Gauge.toCanonLocal, Matrix.one_apply, Prod.mk.injEq, mul_comm]
        using C.hφ i
    · simp [WeightedSignedC4Gauge.toCanonLocal, Prod.mk.injEq, hEq]
  have hRows (r : Qubit) : InStrictB2L (weightedSignedC4H C.cs C.sn)
      (gBlk (C.toCanonLocal g) r 0 * (gBlk (C.toCanonLocal g) r 1)ᴴ) := by
    obtain ⟨h0,h1⟩ :=
      localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg 1 0
    have hRow : InStrictB2L H (gBlk g r 0 * (gBlk g r 1)ᴴ) := by
      fin_cases r
      · exact h0
      · exact h1
    simpa only [C.toCanon_mul, C.toCanon_conjTranspose, C.gBlk_toCanonLocal] using
      (C.inStrictB2L_iff _).mp hRow
  have hPop (k : Fin 4) :=
    (localA_mixed_diagA_pop_in_L_real ctx H hH hDiag hNe hKern p0 p1 hMargA g hg (C.e k))
  have hPopCanon (k : Fin 4) :
      InStrictB2L (weightedSignedC4H C.cs C.sn)
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk (C.toCanonLocal g) 0 0 k m))
                             (fun m => star (gBlk (C.toCanonLocal g) 0 0 k m)) +
                     ketBra (fun m => star (gBlk (C.toCanonLocal g) 1 0 k m))
                             (fun m => star (gBlk (C.toCanonLocal g) 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk (C.toCanonLocal g) 0 1 k m))
                             (fun m => star (gBlk (C.toCanonLocal g) 0 1 k m)) +
                     ketBra (fun m => star (gBlk (C.toCanonLocal g) 1 1 k m))
                             (fun m => star (gBlk (C.toCanonLocal g) 1 1 k m)))) := by
    obtain ⟨hEq, d, v, hD⟩ := hPop k
    have hCan := (C.inStrictB2L_iff _).mp
      (show InStrictB2L H (compressedEffect ctx.ω.matrix (localLiftA g) (C.e k)) from
        ⟨fun i => (d i : ℂ), (v : ℂ), hD⟩)
    have hKet (r a : Qubit) :
        C.toCanon (ketBra (fun m => star (gBlk g r a (C.e k) m))
                          (fun m => star (gBlk g r a (C.e k) m))) =
        ketBra (fun i => star (gBlk (C.toCanonLocal g) r a k i))
               (fun i => star (gBlk (C.toCanonLocal g) r a k i)) := by
      ext i j
      rw [C.toCanon_apply]
      simp only [WeightedSignedC4Gauge.toCanonLocal, gBlk, ketBra, Matrix.vecMulVec_apply,
        Pi.star_apply, star_star, star_mul']
      linear_combination -(star (C.φ i) * star (g (r, C.e k) (a, C.e i)) *
        g (r, C.e k) (a, C.e j) * C.φ j) * C.hφ k
    simpa only [hEq, C.toCanon_add, C.toCanon_smul, hKet] using hCan
  exact weightedSignedC4_beta_commuting_shadow_transport_false C.cs C.sn ct st C.hcs C.hcs_ne C.hsn_ne
      hct hst (weightedSignedC4_connected C.cs C.sn C.hcs_ne C.hsn_ne) _ hunitCan F hGt
      hBeta hW hRows hVcan p0 p1 hp0 hp1 hpSum hPopCanon


open HeadlineShadowGQuantumB2Ge3Master (lagrange_det_ne_zero_of_ip_lt_one)
open HeadlineShadowGQuantumB2FourVertexCore (orthQubitVec)
open HeadlineShadowGQuantumB2FourVertexClose (invSectorP_sum)
open private inStrictB2L_sub from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3ZeroWrapper

/-- If a shadow involution anticommutes with an invertible shadow operator,
its product with that operator cannot also belong to the shadow. -/
private theorem involution_anticommutes_shadow_mul_not_in_L
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (H : CMatrix M M) (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (hHsq : H * H = 1)
    (D K L : CMatrix M M) (hDs : D * D = 1)
    (hD : InStrictB2L H D) (hK : InStrictB2L H K) (hDK : InStrictB2L H (D * K))
    (hInv : K * L = 1) (hAnti : K * D = -(D * K)) : False := by
  obtain ⟨d, a, hd⟩ := hD
  have hDKanti : D * K * D = -(D * (D * K)) := by
    rw [Matrix.mul_assoc, hAnti, Matrix.mul_neg]
  have hNoRel (x y : ℂ) (hxy : x • K + y • (D * K) = 0) :
      x = 0 ∧ y = 0 := by
    have h := congrArg (· * L) hxy
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, hInv, Matrix.mul_one,
      Matrix.zero_mul] at h
    by_cases hy : y = 0
    · rw [hy, zero_smul, add_zero] at h
      have hx := congrFun (congrFun h (Classical.arbitrary M)) (Classical.arbitrary M)
      exact ⟨by simpa using hx, hy⟩
    · have he : D = (-(y⁻¹ * x)) • 1 := by
        have hs := congrArg (fun T : CMatrix M M => y⁻¹ • T) h
        simp only [smul_add, smul_smul, inv_mul_cancel₀ hy, one_smul, smul_zero] at hs
        rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]
        exact hs
      have hz := hAnti
      rw [he, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, ← neg_smul] at hz
      have hz' := congrArg (· * L) hz
      simp only [Matrix.smul_mul, hInv] at hz'
      have hx := congrFun (congrFun hz' (Classical.arbitrary M)) (Classical.arbitrary M)
      have h0 : -(y⁻¹ * x) = 0 := by
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hx
        linear_combination (1 / 2 : ℂ) * hx
      rw [h0, zero_smul] at he
      rw [he, Matrix.zero_mul] at hDs
      exact (zero_ne_one hDs).elim
  have hEdge (z : M → ℂ) (hFlip : ∀ u v, H u v ≠ 0 → z u = -z v)
      (k : M) (hk : z k = 0) : ∀ i, z i = 0 := by
    intro i
    have ht := hConn k i
    induction ht with
    | refl => exact hk
    | tail _ hE ih =>
      have hf := hFlip _ _ hE.2
      rwa [ih, eq_comm, neg_eq_zero] at hf
  by_cases hDiagD : ∀ i, D i i = 0
  · have hd0 : d = 0 := by
      funext i
      have hh := congrFun (congrFun hd i) i
      simpa [hDiagD i, hDiag i] using hh.symm
    rw [hd0] at hd
    simp only [Matrix.diagonal_zero', zero_add] at hd
    have ha : a ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at hd
      rw [hd, Matrix.zero_mul] at hDs
      exact zero_ne_one hDs
    have hDiv (T : CMatrix M M) (hTL : InStrictB2L H T) (ht : T * D = -(D * T)) :
        ∃ z : M → ℂ, T = Matrix.diagonal z ∧ ∀ u v, H u v ≠ 0 → z u = -z v := by
      obtain ⟨z, b, hz⟩ := hTL
      have ht' : T * D + D * T = 0 := by rw [ht, neg_add_cancel]
      rw [hd, hz] at ht'
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
        hHsq] at ht'
      have hbb : b = 0 := by
        let k : M := Classical.arbitrary M
        have hh := congrFun (congrFun ht' k) k
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.diagonal_mul, Matrix.mul_diagonal, hDiag k, mul_zero, zero_mul,
          Matrix.one_apply_eq, mul_one, zero_add, Matrix.zero_apply] at hh
        have he : (2 * a) * b = 0 := by linear_combination hh
        exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) ha)
      rw [hbb, zero_smul, add_zero] at hz
      refine ⟨z, hz, ?_⟩
      intro i j hij
      have hh := congrFun (congrFun ht' i) j
      simp only [hbb, zero_smul, add_zero,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Matrix.zero_apply] at hh
      have he : (a * H i j) * (z i + z j) = 0 := by linear_combination hh
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp he).resolve_left (mul_ne_zero ha hij))
    obtain ⟨z, hz, hzFlip⟩ := hDiv K hK hAnti
    obtain ⟨t, ht, htFlip⟩ := hDiv (D * K) hDK hDKanti
    let k : M := Classical.arbitrary M
    have hComb : ∀ i, t k * z i - z k * t i = 0 := by
      apply hEdge _ (fun i j hij => ?_) k (by ring)
      rw [hzFlip i j hij, htFlip i j hij]
      ring
    have hlin : t k • K + (-z k) • (D * K) = 0 := by
      rw [ht, hz]
      ext i j
      by_cases hij : i = j
      · subst j
        simpa [sub_eq_add_neg, mul_comm (z k)] using hComb i
      · simp [Matrix.diagonal_apply_ne _ hij]
    have hk0 : z k = 0 := neg_eq_zero.mp (hNoRel _ _ hlin).2
    have hK0 : K = 0 := by
      rw [hz, show z = 0 from funext (hEdge z hzFlip k hk0)]
      exact Matrix.diagonal_zero'
    rw [hK0, Matrix.zero_mul] at hInv
    exact zero_ne_one hInv
  · push_neg at hDiagD
    obtain ⟨i0, hi0⟩ := hDiagD
    have hDiagAnti (z : M → ℂ)
        (hZ : Matrix.diagonal z * D + D * Matrix.diagonal z = 0) :
        Matrix.diagonal z = 0 := by
      have hEntry (i j : M) : (z i + z j) * D i j = 0 := by
        have hh := congrFun (congrFun hZ i) j
        simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply] at hh
        linear_combination hh
      have h0 : z i0 = 0 := by
        have he : 2 * z i0 = 0 := by
          have hh := (mul_eq_zero.mp (hEntry i0 i0)).resolve_right hi0
          linear_combination hh
        exact (mul_eq_zero.mp he).resolve_left (by norm_num)
      have hz : ∀ i, z i = 0 := by
        by_cases ha : a = 0
        · rw [ha, zero_smul, add_zero] at hd
          have hDii (i : M) : D i i ≠ 0 := by
            intro he
            have hh := congrFun (congrFun hDs i) i
            rw [hd, Matrix.diagonal_mul_diagonal] at hh
            have hdi := congrFun (congrFun hd i) i
            simp only [Matrix.diagonal_apply_eq] at hdi
            simp [← hdi, he] at hh
          intro i
          have hh := (mul_eq_zero.mp (hEntry i i)).resolve_right (hDii i)
          have he : 2 * z i = 0 := by linear_combination hh
          exact (mul_eq_zero.mp he).resolve_left (by norm_num)
        · apply hEdge z (fun i j hij => ?_) i0 h0
          have hij' : i ≠ j := fun he => hij (he ▸ hDiag j)
          have hDij : D i j ≠ 0 := by
            rw [hd, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij', zero_add,
              Matrix.smul_apply, smul_eq_mul]
            exact mul_ne_zero ha hij
          exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (hEntry i j)).resolve_right hDij)
      rw [show z = 0 from funext hz]
      exact Matrix.diagonal_zero'
    obtain ⟨z, b, hz⟩ := hK
    obtain ⟨t, c, ht⟩ := hDK
    have hComb : c • K + (-b) • (D * K) = Matrix.diagonal (fun i => c * z i - b * t i) := by
      rw [ht, hz]
      ext i j
      by_cases hij : i = j
      · subst j
        simp [hDiag i]
        ring
      · simp [Matrix.diagonal_apply_ne _ hij]
        ring
    have hComm : (c • K + (-b) • (D * K)) * D + D * (c • K + (-b) • (D * K)) = 0 := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        hAnti, hDKanti, smul_neg]
      abel
    rw [hComb] at hComm
    have hlin := hComb.trans (hDiagAnti _ hComm)
    obtain ⟨hc, hb⟩ := hNoRel _ _ hlin
    have hb0 : b = 0 := neg_eq_zero.mp hb
    rw [hb0, zero_smul, add_zero] at hz
    have hZ : Matrix.diagonal z * D + D * Matrix.diagonal z = 0 := by
      rw [← hz, hAnti, neg_add_cancel]
    rw [hz, hDiagAnti _ hZ, Matrix.zero_mul] at hInv
    exact zero_ne_one hInv

/-- A signed sector flip with distinct, nonantipodal beta rays is excluded
when the transported axis and the two row cross Grams are in the shadow. -/
theorem beta_sector_flip_nonantipodal_shadow_transport_false
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (H : CMatrix M M) (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (hHsq : H * H = 1)
    (G : CMatrix M M) (hGh : G.IsHermitian) (hGs : G * G = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (F : ActiveSliceFormGen G g)
    (hip : ‖vecIP F.u0p F.u0m‖ < 1)
    (hNonAnti : F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 ≠ 0)
    (hW : F.W * G * F.Wᴴ = -G)
    (hD : InStrictB2L H (F.V0 * G * F.V0ᴴ))
    (hRow : ∀ r, InStrictB2L H (gBlk g r 0 * (gBlk g r 1)ᴴ)) :
    False := by
  let V := F.V0
  let W := F.W
  let P := invSectorP G 0
  let N := invSectorP G 1
  let D := V * G * Vᴴ
  let K := V * Wᴴ * Vᴴ
  let L := V * W * Vᴴ
  let R (r : Qubit) := gBlk g r 0 * (gBlk g r 1)ᴴ
  let a := F.u0p 0 * F.u0m 1
  let b := F.u0p 1 * F.u0m 0
  have hNotSum : a + b ≠ 0 := hNonAnti
  have hNotDiff : b - a ≠ 0 :=
    lagrange_det_ne_zero_of_ip_lt_one F.u0p F.u0m F.hu0p F.hu0m hip
  have hWAnti : Wᴴ * G = -(G * Wᴴ) := by
    have hw : W * G * Wᴴ = -G := hW
    have he := congrArg (Wᴴ * ·) hw
    have hWl : ∀ X : CMatrix M M, Wᴴ * (W * X) = X := fun X => by
      rw [← Matrix.mul_assoc, F.hW_l, Matrix.one_mul]
    simpa only [neg_neg, Matrix.mul_assoc, hWl, Matrix.mul_neg] using congrArg Neg.neg he.symm
  have hWPN : Wᴴ * P = N * Wᴴ := by
    change Wᴴ * (((1 / 2 : ℝ) : ℂ) • (1 + G)) = (((1 / 2 : ℝ) : ℂ) • (1 - G)) * Wᴴ
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, hWAnti, sub_eq_add_neg]
  have hWNP : Wᴴ * N = P * Wᴴ := by
    change Wᴴ * (((1 / 2 : ℝ) : ℂ) • (1 - G)) = (((1 / 2 : ℝ) : ℂ) • (1 + G)) * Wᴴ
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul, hWAnti, sub_neg_eq_add]
  have hP : Pᴴ = P := (invSectorP_herm G hGh 0).eq
  have hN : Nᴴ = N := (invSectorP_herm G hGh 1).eq
  have hPP : P * P = P := invSectorP_idem G hGs 0
  have hNN : N * N = N := invSectorP_idem G hGs 1
  have hPN : P * N = 0 := invSectorP_orth G hGs 0 1 (by decide)
  have hNP : N * P = 0 := invSectorP_orth G hGs 1 0 (by decide)
  have hCorner (X Y Z : CMatrix M M) (he : Wᴴ * Y = Z * Wᴴ) :
      (V * X) * (Wᴴ * (Y * Vᴴ)) = V * ((X * Z) * Wᴴ) * Vᴴ := by
    simp only [Matrix.mul_assoc, ← he]
  have hCorners₀ := hCorner P P N hWPN
  have hCorners₁ := hCorner N P N hWPN
  have hCorners₂ := hCorner P N P hWNP
  have hCorners₃ := hCorner N N P hWNP
  have hR0 : R 0 = (-a) • (V * (P * Wᴴ) * Vᴴ) + (-b) • (V * (N * Wᴴ) * Vᴴ) := by
    dsimp only [R]
    rw [F.hBlk0 0, F.hBlk1 0]
    simp only [orthQubitVec, Matrix.cons_val_zero, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, star_neg, star_star]
    change (F.u0p 0 • (V * P) + F.u0m 0 • (V * N)) *
      ((-F.u0p 1) • (Wᴴ * (Pᴴ * Vᴴ)) + (-F.u0m 1) • (Wᴴ * (Nᴴ * Vᴴ))) = _
    rw [hP, hN]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      hCorners₀, hCorners₁, hCorners₂, hCorners₃, hPP, hNN, hPN, hNP,
      Matrix.zero_mul, Matrix.mul_zero, smul_zero, zero_add, add_zero, a, b]
    module
  have hR1 : R 1 = b • (V * (P * Wᴴ) * Vᴴ) + a • (V * (N * Wᴴ) * Vᴴ) := by
    dsimp only [R]
    rw [F.hBlk0 1, F.hBlk1 1]
    simp only [orthQubitVec, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, star_star]
    change (F.u0p 1 • (V * P) + F.u0m 1 • (V * N)) *
      (F.u0p 0 • (Wᴴ * (Pᴴ * Vᴴ)) + F.u0m 0 • (Wᴴ * (Nᴴ * Vᴴ))) = _
    rw [hP, hN]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      hCorners₀, hCorners₁, hCorners₂, hCorners₃, hPP, hNN, hPN, hNP,
      Matrix.zero_mul, Matrix.mul_zero, smul_zero, zero_add, add_zero, a, b]
    module
  have hCancel (X : CMatrix M M) : Vᴴ * (V * X) = X := by
    rw [← Matrix.mul_assoc, F.hV0_l, Matrix.one_mul]
  have hDS : D * D = 1 := by
    calc
      D * D = V * (G * G) * Vᴴ := by simp only [D, Matrix.mul_assoc, hCancel]
      _ = 1 := by rw [hGs, Matrix.mul_one, F.hV0_r]
  have hInv : K * L = 1 := by
    calc
      K * L = V * (Wᴴ * W) * Vᴴ := by simp only [K, L, Matrix.mul_assoc, hCancel]
      _ = 1 := by rw [F.hW_l, Matrix.mul_one, F.hV0_r]
  have hAnti : K * D = -(D * K) := by
    simpa only [K, D, Matrix.mul_assoc, hCancel, Matrix.mul_neg, Matrix.neg_mul] using
      congrArg (fun X : CMatrix M M => V * X * Vᴴ) hWAnti
  have hVSum : V * (P * Wᴴ) * Vᴴ + V * (N * Wᴴ) * Vᴴ = K := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.add_mul, invSectorP_sum, Matrix.one_mul]
  have hVSub : V * (P * Wᴴ) * Vᴴ - V * (N * Wᴴ) * Vᴴ = D * K := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.sub_mul, invSectorP_sub_eq]
    simp only [D, K, Matrix.mul_assoc, hCancel]
  have hA : R 0 - R 1 = (-(a + b)) • K := by
    rw [hR0, hR1, ← hVSum]
    module
  have hB : R 0 + R 1 = (b - a) • (D * K) := by
    rw [hR0, hR1, ← hVSub]
    module
  have hRescale {Z : CMatrix M M} {z : ℂ} (hz : z ≠ 0) (hZ : InStrictB2L H (z • Z)) :
      InStrictB2L H Z := by
    have he := inStrictB2L_smul z⁻¹ hZ
    rwa [smul_smul, inv_mul_cancel₀ hz, one_smul] at he
  have hK : InStrictB2L H K := by
    apply hRescale (neg_ne_zero.mpr hNotSum)
    rw [← hA]
    exact inStrictB2L_sub (hRow 0) (hRow 1)
  have hDK : InStrictB2L H (D * K) := by
    apply hRescale hNotDiff
    rw [← hB]
    exact inStrictB2L_add (hRow 0) (hRow 1)
  exact involution_anticommutes_shadow_mul_not_in_L H hDiag hConn hHsq D K L hDS hD hK hDK hInv hAnti

/-- Literal-context version of the sector-flipping beta exclusion. The
signed partner and the nondegenerate readout put the transported axis in the shadow. -/
theorem ctx_weightedSignedC4_beta_pair_false_of_sector_flip
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0)
    (hNe : H ≠ 0) (hConn : IsConnectedGraph H) (hHsq : H * H = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit, ctx.ω.matrix (a1, b1) (a2, b2) =
      if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (p0 p1 : ℝ) (hpSum : p0 + p1 = 1)
    (hMargA : ∀ a1 a2 : Qubit, matterMarginalA ctx.ω.matrix a1 a2 =
      if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (G : CMatrix (Qubit × B) (Qubit × B)) (hGh : G.IsHermitian) (hGs : G * G = 1)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (Fg : ActiveSliceFormGen G g) (hipA : ‖vecIP Fg.u0p Fg.u0m‖ < 1)
    (hBeta : ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2)
    (hNonAnti : Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 ≠ 0)
    (hFgW : Fg.W * G * Fg.Wᴴ = -G)
    (Fh : ActiveSliceFormGen G h) (hipB : ‖vecIP Fh.u0p Fh.u0m‖ < 1)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hFhW : Fh.Wᴴ * G * Fh.W = (σ : ℂ) • G)
    (hNonDeg : ‖Fg.u0p 0‖ ^ 2 ≠ 1 / 2 ∨
      (w (0, 0) - σ * w (0, 1)) + (w (1, 0) - σ * w (1, 1)) ≠ 0) :
    False := by
  have hV := nonbipartite_shifted_twoSite_beta_V0_in_L ctx H hDiag hNe hKern w hω B0 B1
    hIndep hω_r2 p0 p1 hpSum hMargA G hGh hGs g h hg hh Fg hBeta (-1) (Or.inr rfl)
    (by simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using hFgW)
    Fh hipB σ hσ hFhW hNonDeg
  apply beta_sector_flip_nonantipodal_shadow_transport_false H hDiag hConn hHsq G hGh hGs
    g Fg hipA hNonAnti hFgW hV
  intro r
  obtain ⟨h0, h1⟩ :=
    localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg 1 0
  fin_cases r
  · exact h0
  · exact h1


open HeadlineShadowGQuantumB2ShiftedAndR2Close (gBlk_conjTranspose)

/-- Diagonal intertwiners of a Hermitian transport are constant on a
connected support graph with a diagonal entry or a triangle. -/
theorem diagonal_intertwiner_scalar_of_connected_transport
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (U : CMatrix M M) (hU : U.IsHermitian) (hConn : IsConnectedGraph U)
    (hOdd : (∃ i, U i i ≠ 0) ∨ ∃ i j k, U i j ≠ 0 ∧ U j k ≠ 0 ∧ U k i ≠ 0)
    (x y : M → ℂ) (hInt : Matrix.diagonal x * U = U * Matrix.diagonal y) :
    ∃ c : ℂ, Matrix.diagonal x = c • 1 ∧ Matrix.diagonal y = c • 1 := by
  have hEq (i j : M) (hij : U i j ≠ 0) : x i = y j := by
    have he := congrFun (congrFun hInt i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    exact mul_right_cancel₀ hij (he.trans (mul_comm _ _))
  have hSwap (i j : M) (hij : U i j ≠ 0) : U j i ≠ 0 := by
    have he := congrFun (congrFun hU.eq i) j
    simp only [Matrix.conjTranspose_apply] at he
    intro hz
    exact hij (by rw [← he, hz, star_zero])
  have hStep (i j : M) (hij : U i j ≠ 0) : x i = y j ∧ y i = x j :=
    ⟨hEq i j hij, (hEq j i (hSwap i j hij)).symm⟩
  obtain ⟨k, hk⟩ : ∃ k, x k = y k := by
    rcases hOdd with ⟨k, hk⟩ | ⟨i, j, k, hij, hjk, hki⟩
    · exact ⟨k, hEq k k hk⟩
    · exact ⟨i, (hStep i j hij).1.trans ((hStep j k hjk).2.trans (hStep k i hki).1)⟩
  have hConst (i : M) : x i = x k ∧ y i = x k := by
    have hr := hConn k i
    induction hr with
    | refl => exact ⟨rfl, hk.symm⟩
    | tail _ hE ih =>
      have he := hStep _ _ hE.2
      exact ⟨he.2.symm.trans ih.2, he.1.symm.trans ih.1⟩
  refine ⟨x k, ?_, ?_⟩
  · ext i j
    by_cases he : i = j
    · subst j
      simpa only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one] using (hConst i).1
    · simp [he]
  · ext i j
    by_cases he : i = j
    · subst j
      simpa only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one] using (hConst i).2
    · simp [he]

/-- An admitted mediator-only transport with connected odd support makes
all column Grams at a passive site scalar. Adjoint closure gives the row Gram. -/
theorem ctx_passive_siteA_scalar_grams_of_shared_transport
    (ctx : QuantumContext B)
    (U : CMatrix (Qubit × B) (Qubit × B)) (hU : U.IsHermitian)
    (hConn : IsConnectedGraph U)
    (hOdd : (∃ i, U i i ≠ 0) ∨ ∃ i j k, U i j ≠ 0 ∧ U j k ≠ 0 ∧ U k i ≠ 0)
    (hShared : localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ U) ∈ ctx.G)
    (hPass : ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0) :
    ∀ g, localLiftA g ∈ ctx.G → ∃ q z v : ℂ,
      (gBlk g 0 0)ᴴ * gBlk g 0 0 = q • 1 ∧
      (gBlk g 0 0)ᴴ * gBlk g 1 0 = z • 1 ∧
      gBlk g 0 0 * (gBlk g 0 1)ᴴ = v • 1 := by
  let L := (1 : CMatrix Qubit Qubit) ⊗ₖ U
  have hLB (r s : Qubit) : gBlk L r s = if r = s then U else 0 := by
    ext i j
    by_cases he : r = s <;> simp [gBlk, L, Matrix.kroneckerMap_apply, he]
  have hLl : Lᴴ * L = 1 := localLiftA_unitary_left L (ctx.hG_unit _ hShared).1
  have hUl : Uᴴ * U = 1 := by
    have hE := gBlk_col_gram_sum L hLl 0 0
    simpa [Fin.sum_univ_two, hLB] using hE
  have hUr : U * Uᴴ = 1 := mul_eq_one_comm.mp hUl
  have hScalar (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
      (hg : localLiftA g ∈ ctx.G) (r s : Qubit) :
      ∃ x : ℂ, (gBlk g r 0)ᴴ * gBlk g s 0 = x • 1 := by
    have hMem : localLiftA (g * L) ∈ ctx.G := by
      rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul]
      exact ctx.hG_mul _ hg _ hShared
    have hGBlk (i : Qubit) : gBlk (g * L) i 0 = gBlk g i 0 * U := by
      rw [gBlk_mul_zw]
      simp [hLB]
    let D := (gBlk g r 0)ᴴ * gBlk g s 0
    let E := (gBlk (g * L) r 0)ᴴ * gBlk (g * L) s 0
    have hPortal : E = Uᴴ * D * U := by
      simp only [E, hGBlk, D, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hDiagGram (k : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
        (hk : IsPassiveColSlice k 0) :
        (gBlk k r 0)ᴴ * gBlk k s 0 =
          Matrix.diagonal (fun i => ((gBlk k r 0)ᴴ * gBlk k s 0) i i) := by
      ext i j
      by_cases he : i = j
      · subst j
        simp
      · rw [Matrix.diagonal_apply_ne _ he]
        exact hk r s i j he
    have hDe : D = Matrix.diagonal (fun i => D i i) := hDiagGram g (hPass _ hg)
    have hEe : E = Matrix.diagonal (fun i => E i i) := hDiagGram (g * L) (hPass _ hMem)
    have hInt : D * U = U * E := by
      calc
        D * U = (U * Uᴴ) * (D * U) := by rw [hUr, Matrix.one_mul]
        _ = U * E := by rw [hPortal]; simp only [Matrix.mul_assoc]
    have hInt' : Matrix.diagonal (fun i => D i i) * U = U * Matrix.diagonal (fun i => E i i) := by
      rw [← hDe, ← hEe, hInt]
    obtain ⟨x, hx, _⟩ := diagonal_intertwiner_scalar_of_connected_transport U hU hConn hOdd _ _ hInt'
    exact ⟨x, hDe.trans hx⟩
  intro g hg
  have hgAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  obtain ⟨q,hq⟩ := hScalar g hg 0 0
  obtain ⟨z,hz⟩ := hScalar g hg 0 1
  obtain ⟨v,hv⟩ := hScalar gᴴ hgAdj 0 1
  rw [gBlk_conjTranspose, gBlk_conjTranspose, Matrix.conjTranspose_conjTranspose] at hv
  exact ⟨q,z,v,hq,hz,hv⟩

/-- Exact all-word PPT when a passive site can apply a connected
Hermitian mediator-only transport with odd support. -/
theorem ctx_diagonal_ppt_of_passive_siteA_shared_transport
    (ctx : QuantumContext B)
    (U : CMatrix (Qubit × B) (Qubit × B)) (hU : U.IsHermitian)
    (hConn : IsConnectedGraph U)
    (hOdd : (∃ i, U i i ≠ 0) ∨ ∃ i j k, U i j ≠ 0 ∧ U j k ≠ 0 ∧ U k i ≠ 0)
    (hShared : localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ U) ∈ ctx.G)
    (hPass : ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef :=
  ctx_diagonal_ppt_of_scalar_gram_siteA ctx w hw hω
    (ctx_passive_siteA_scalar_grams_of_shared_transport ctx U hU hConn hOdd hShared hPass)
    word hMem ρ hρ


open private betaCounterV betaCounterA betaCounterG betaCounterT
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3FinalClose

set_option maxHeartbeats 1000000 in
/-- The cross-row probe for the explicit mixed beta gate separates both
diagonal weights modulo constants. -/
theorem mixed_beta_counter_cross_probe_scalar
    (t : ℂ) (ht : t ^ 2 = 5) (hStar : star t = t)
    (x y : Fin 4 → ℂ)
    (hL : InStrictB2L (betaCounterG t)
      (-(betaCounterV t)ᴴ * Matrix.diagonal x * betaCounterA t +
        (betaCounterT * betaCounterV t)ᴴ * Matrix.diagonal y * (betaCounterV t)ᴴ)) :
    (∀ i, x i = x 3) ∧ (∀ i, y i = y 3) := by
  obtain ⟨δ, c, hForm⟩ := hL
  have htNe : t ≠ 0 := by
    intro hz
    rw [hz] at ht
    norm_num at ht
  have hstar' : (starRingEnd ℂ) t = t := hStar
  simp only [Matrix.neg_mul, Matrix.mul_assoc, Matrix.conjTranspose_mul] at hForm
  have h01 :
      (-1470) * x 0 + (-30) * x 1 + (-210) * x 2 + (-210) * x 3 + (270) * y 0 + (270) * y 1 + (-270) * y 2 + (-270) * y 3 + (-1920) * c = 0 := by
    have h := congrFun (congrFun hForm (0 : Fin 4)) (1 : Fin 4)
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 4) ≠ 1), zero_add] at h
    norm_num [betaCounterV, betaCounterA, betaCounterT, betaCounterG,
      Matrix.mul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply,
      Matrix.neg_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.star_def,
      map_ofNat, hstar', Fin.sum_univ_four, Fin.val_eq_val] at h
    ring_nf at h
    norm_num [ht] at h
    linear_combination 1944 * h
  have h02 :
      (210) * x 0 + (-42) * x 1 + (30) * x 2 + (-294) * x 3 + (270) * y 0 + (-54) * y 1 + (-270) * y 2 + (54) * y 3 + (-96) * c = 0 := by
    apply (mul_eq_zero.mp (show t * _ = 0 from ?_)).resolve_left htNe
    have h := congrFun (congrFun hForm (0 : Fin 4)) (2 : Fin 4)
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 4) ≠ 2), zero_add] at h
    norm_num [betaCounterV, betaCounterA, betaCounterT, betaCounterG,
      Matrix.mul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply,
      Matrix.neg_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.star_def,
      map_ofNat, hstar', Fin.sum_univ_four, Fin.val_eq_val] at h
    ring_nf at h
    norm_num [ht] at h
    linear_combination 1944 * h
  have h03 :
      (-210) * x 0 + (42) * x 1 + (294) * x 2 + (-30) * x 3 + (-270) * y 0 + (54) * y 1 + (-54) * y 2 + (270) * y 3 + (96) * c = 0 := by
    apply (mul_eq_zero.mp (show t * _ = 0 from ?_)).resolve_left htNe
    have h := congrFun (congrFun hForm (0 : Fin 4)) (3 : Fin 4)
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 4) ≠ 3), zero_add] at h
    norm_num [betaCounterV, betaCounterA, betaCounterT, betaCounterG,
      Matrix.mul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply,
      Matrix.neg_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.star_def,
      map_ofNat, hstar', Fin.sum_univ_four, Fin.val_eq_val] at h
    ring_nf at h
    norm_num [ht] at h
    linear_combination 1944 * h
  have h10 :
      (-30) * x 0 + (-1470) * x 1 + (-210) * x 2 + (-210) * x 3 + (270) * y 0 + (270) * y 1 + (-270) * y 2 + (-270) * y 3 + (-1920) * c = 0 := by
    have h := congrFun (congrFun hForm (1 : Fin 4)) (0 : Fin 4)
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 4) ≠ 0), zero_add] at h
    norm_num [betaCounterV, betaCounterA, betaCounterT, betaCounterG,
      Matrix.mul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply,
      Matrix.neg_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.star_def,
      map_ofNat, hstar', Fin.sum_univ_four, Fin.val_eq_val] at h
    ring_nf at h
    norm_num [ht] at h
    linear_combination 1944 * h
  have h12 :
      (42) * x 0 + (-210) * x 1 + (-30) * x 2 + (294) * x 3 + (54) * y 0 + (-270) * y 1 + (270) * y 2 + (-54) * y 3 + (96) * c = 0 := by
    apply (mul_eq_zero.mp (show t * _ = 0 from ?_)).resolve_left htNe
    have h := congrFun (congrFun hForm (1 : Fin 4)) (2 : Fin 4)
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 4) ≠ 2), zero_add] at h
    norm_num [betaCounterV, betaCounterA, betaCounterT, betaCounterG,
      Matrix.mul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply,
      Matrix.neg_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.star_def,
      map_ofNat, hstar', Fin.sum_univ_four, Fin.val_eq_val] at h
    ring_nf at h
    norm_num [ht] at h
    linear_combination 1944 * h
  have h20 :
      (30) * x 0 + (-294) * x 1 + (210) * x 2 + (-42) * x 3 + (-270) * y 0 + (54) * y 1 + (270) * y 2 + (-54) * y 3 + (-96) * c = 0 := by
    apply (mul_eq_zero.mp (show t * _ = 0 from ?_)).resolve_left htNe
    have h := congrFun (congrFun hForm (2 : Fin 4)) (0 : Fin 4)
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 4) ≠ 0), zero_add] at h
    norm_num [betaCounterV, betaCounterA, betaCounterT, betaCounterG,
      Matrix.mul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply,
      Matrix.neg_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.star_def,
      map_ofNat, hstar', Fin.sum_univ_four, Fin.val_eq_val] at h
    ring_nf at h
    norm_num [ht] at h
    linear_combination 1944 * h
  have h23 :
      (210) * x 0 + (210) * x 1 + (1470) * x 2 + (30) * x 3 + (270) * y 0 + (270) * y 1 + (-270) * y 2 + (-270) * y 3 + (1920) * c = 0 := by
    have h := congrFun (congrFun hForm (2 : Fin 4)) (3 : Fin 4)
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 4) ≠ 3), zero_add] at h
    norm_num [betaCounterV, betaCounterA, betaCounterT, betaCounterG,
      Matrix.mul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply,
      Matrix.neg_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.star_def,
      map_ofNat, hstar', Fin.sum_univ_four, Fin.val_eq_val] at h
    ring_nf at h
    norm_num [ht] at h
    linear_combination 1944 * h
  constructor <;> intro i <;> fin_cases i
  · change x 0 = x 3
    linear_combination ((-7 : ℂ) / 38880) * h01 + ((95 : ℂ) / 38880) * h02 + ((-45 : ℂ) / 38880) * h03 + ((-18 : ℂ) / 38880) * h10 + ((-45 : ℂ) / 38880) * h12 + ((95 : ℂ) / 38880) * h20 + ((-11 : ℂ) / 38880) * h23
  · change x 1 = x 3
    linear_combination ((20 : ℂ) / 38880) * h01 + ((95 : ℂ) / 38880) * h02 + ((-45 : ℂ) / 38880) * h03 + ((-45 : ℂ) / 38880) * h10 + ((-45 : ℂ) / 38880) * h12 + ((95 : ℂ) / 38880) * h20 + ((-11 : ℂ) / 38880) * h23
  · change x 2 = x 3
    linear_combination ((7 : ℂ) / 12960) * h01 + ((40 : ℂ) / 12960) * h02 + ((-9 : ℂ) / 12960) * h10 + ((40 : ℂ) / 12960) * h20 + ((2 : ℂ) / 12960) * h23
  · rfl
  · change y 0 = y 3
    linear_combination ((7 : ℂ) / 12960) * h01 + ((5 : ℂ) / 12960) * h02 + ((-35 : ℂ) / 12960) * h03 + ((-2 : ℂ) / 12960) * h10 + ((5 : ℂ) / 12960) * h12 + ((5 : ℂ) / 12960) * h20 + ((7 : ℂ) / 12960) * h23
  · change y 1 = y 3
    linear_combination ((-35 : ℂ) / 12960) * h02 + ((-35 : ℂ) / 12960) * h03 + ((5 : ℂ) / 12960) * h10 + ((-35 : ℂ) / 12960) * h12 + ((5 : ℂ) / 12960) * h20 + ((7 : ℂ) / 12960) * h23
  · change y 2 = y 3
    linear_combination ((7 : ℂ) / 12960) * h01 + ((-40 : ℂ) / 12960) * h03 + ((-9 : ℂ) / 12960) * h10 + ((40 : ℂ) / 12960) * h20 + ((2 : ℂ) / 12960) * h23
  · rfl


open HeadlineShadowGQuantumB2Ge3ZeroWrapper (twoSite_active_conj_blocks_in_L)

/-- The explicit mixed beta partner forces the passive site's scalar
Grams by applying the literal two-site annihilation law to one cross row. -/
theorem ctx_passive_siteA_scalar_grams_of_mixed_beta_counter_partner
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (e : Fin 4 ≃ (Qubit × B)) (t : ℂ) (ht : t ^ 2 = 5) (hts : star t = t)
    (d : Fin 4 → ℂ) (γ : ℂ)
    (hAxis : H.submatrix e e = Matrix.diagonal d + γ • betaCounterG t)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hh : localLiftB h ∈ ctx.G)
    (r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0)
    (h00 : (gBlk h 0 0).submatrix e e = (s : ℂ) • betaCounterA t)
    (h10 : (gBlk h 1 0).submatrix e e = (-(r : ℂ)) • betaCounterV t)
    (h01 : (gBlk h 0 1).submatrix e e = (-(r : ℂ)) • (betaCounterV t)ᴴ)
    (h11 : (gBlk h 1 1).submatrix e e = (-(s : ℂ)) • (betaCounterT * betaCounterV t))
    (hPass : ∀ g, localLiftA g ∈ ctx.G → ∀ j, IsPassiveColSlice g j) :
    ∀ g, localLiftA g ∈ ctx.G → ∃ q z v : ℂ,
      (gBlk g 0 0)ᴴ * gBlk g 0 0 = q • 1 ∧
      (gBlk g 0 0)ᴴ * gBlk g 1 0 = z • 1 ∧
      gBlk g 0 0 * (gBlk g 0 1)ᴴ = v • 1 := by
  let M := Qubit × B
  let V := betaCounterV t
  let A := betaCounterA t
  let T := betaCounterT
  let G := betaCounterG t
  have hDetC : (w (0, 0) : ℂ) * w (1, 1) - (w (0, 1) : ℂ) * w (1, 0) ≠ 0 := by
    exact_mod_cast hDet
  have hSubDiag (v : M → ℂ) : (Matrix.diagonal v).submatrix e e = Matrix.diagonal (v ∘ e) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.submatrix_apply]
    · simp [Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (e.injective.ne hij)]
  have hSubAdd (X Y : CMatrix M M) :
      (X + Y).submatrix e e = X.submatrix e e + Y.submatrix e e := rfl
  have hSubSmul (c : ℂ) (X : CMatrix M M) :
      (c • X).submatrix e e = c • X.submatrix e e := rfl
  have hSubMul (X Y : CMatrix M M) :
      (X * Y).submatrix e e = X.submatrix e e * Y.submatrix e e :=
    (Matrix.submatrix_mul_equiv X Y e e e).symm
  have hGram (g : CMatrix (Qubit × M) (Qubit × M)) (hg : localLiftA g ∈ ctx.G)
      (a b : Qubit) : ∃ z : ℂ, (gBlk g a 0)ᴴ * gBlk g b 0 = z • 1 := by
    let Q (j : Qubit) := (gBlk g a j)ᴴ * gBlk g b j
    let z (j : Qubit) (i : M) := Q j i i
    have hQ (j : Qubit) : Q j = Matrix.diagonal (z j) := by
      ext i k
      by_cases hik : i = k
      · subst k
        simp [z]
      · rw [Matrix.diagonal_apply_ne _ hik]
        exact hPass g hg j a b i k hik
    let f (j : Qubit) (i : M) : ℂ :=
      (w (0, j) : ℂ) * z 0 i + (w (1, j) : ℂ) * z 1 i
    let R (j : Qubit) := (w (0, j) : ℂ) • Q 0 + (w (1, j) : ℂ) • Q 1
    have hR (j : Qubit) : R j = Matrix.diagonal (f j) := by
      dsimp only [R]
      rw [hQ 0, hQ 1]
      ext i k
      by_cases hik : i = k
      · subst k
        simp [f]
      · simp [Matrix.diagonal_apply_ne _ hik]
    let K := (gBlk h 1 0)ᴴ * R 0 * gBlk h 0 0 + (gBlk h 1 1)ᴴ * R 1 * gBlk h 0 1
    have hK : InStrictB2L H K :=
      twoSite_active_conj_blocks_in_L ctx H hDiag hNe hKern w hω g h hg hh b a 0 1
    have hKC : InStrictB2L G (K.submatrix e e) := by
      obtain ⟨z', c, hk⟩ := hK
      refine ⟨fun i => z' (e i) + c * d i, c * γ, ?_⟩
      rw [hk, hSubAdd, hSubSmul, hSubDiag, hAxis,
        smul_add, smul_smul, ← add_assoc]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst j
        simp [Function.comp_def]
      · simp [Matrix.diagonal_apply_ne _ hij]
    let x : Fin 4 → ℂ := f 0 ∘ e
    let y : Fin 4 → ℂ := f 1 ∘ e
    let κ : ℂ := (s : ℂ) * (r : ℂ)
    have hκ : κ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hs) (Complex.ofReal_ne_zero.mpr hr)
    have hEq : K.submatrix e e = κ • (-(Vᴴ) * Matrix.diagonal x * A +
          (T * V)ᴴ * Matrix.diagonal y * Vᴴ) := by
      dsimp only [K]
      simp only [hSubAdd, hSubMul, ← Matrix.conjTranspose_submatrix,
        h00, h10, h01, h11, hR 0, hR 1, hSubDiag]
      simp only [Matrix.conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, smul_add, smul_smul, κ, x, y, V, T, A]
      module
    rw [hEq] at hKC
    have hBase := inStrictB2L_smul κ⁻¹ hKC
    rw [smul_smul, inv_mul_cancel₀ hκ, one_smul] at hBase
    obtain ⟨hx, hy⟩ := mixed_beta_counter_cross_probe_scalar t ht hts x y hBase
    have hZ (i : M) : z 0 i = z 0 (e 3) := by
      have he₀ := hx (e.symm i)
      have he₁ := hy (e.symm i)
      simp only [x, y, Function.comp_apply, Equiv.apply_symm_apply, f] at he₀ he₁
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show ((w (0, 0) : ℂ) * w (1, 1) - (w (0, 1) : ℂ) * w (1, 0)) *
          (z 0 i - z 0 (e 3)) = 0 from ?_)).resolve_left hDetC
      linear_combination (w (1, 1) : ℂ) * he₀ - (w (1, 0) : ℂ) * he₁
    refine ⟨z 0 (e 3), ?_⟩
    change Q 0 = _
    rw [hQ]
    ext i j
    by_cases hij : i = j
    · subst j
      simpa only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one] using hZ i
    · simp [hij]
  intro g hg
  have hgAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  obtain ⟨q, hq⟩ := hGram g hg 0 0
  obtain ⟨z, hz⟩ := hGram g hg 0 1
  obtain ⟨v, hv⟩ := hGram gᴴ hgAdj 0 1
  rw [gBlk_conjTranspose, gBlk_conjTranspose, Matrix.conjTranspose_conjTranspose] at hv
  exact ⟨q, z, v, hq, hz, hv⟩

/-- The explicit mixed beta partner gives PPT at arbitrary word depth
when the opposite site is passive in both input columns. -/
theorem ctx_diagonal_ppt_of_passive_siteA_mixed_beta_counter_partner
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (e : Fin 4 ≃ (Qubit × B)) (t : ℂ) (ht : t ^ 2 = 5) (hts : star t = t)
    (d : Fin 4 → ℂ) (γ : ℂ)
    (hAxis : H.submatrix e e = Matrix.diagonal d + γ • betaCounterG t)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hh : localLiftB h ∈ ctx.G)
    (r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0)
    (h00 : (gBlk h 0 0).submatrix e e = (s : ℂ) • betaCounterA t)
    (h10 : (gBlk h 1 0).submatrix e e = (-(r : ℂ)) • betaCounterV t)
    (h01 : (gBlk h 0 1).submatrix e e = (-(r : ℂ)) • (betaCounterV t)ᴴ)
    (h11 : (gBlk h 1 1).submatrix e e = (-(s : ℂ)) • (betaCounterT * betaCounterV t))
    (hPass : ∀ g, localLiftA g ∈ ctx.G → ∀ j, IsPassiveColSlice g j)
    (hw : ∀ p, 0 ≤ w p)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef :=
  ctx_diagonal_ppt_of_scalar_gram_siteA ctx w hw hω
    (ctx_passive_siteA_scalar_grams_of_mixed_beta_counter_partner ctx H hDiag hNe hKern w hω hDet
      e t ht hts d γ hAxis h hh r s hr hs h00 h10 h01 h11 hPass)
    word hMem ρ hρ

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Closure
