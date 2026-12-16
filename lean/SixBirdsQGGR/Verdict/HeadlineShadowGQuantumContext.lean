import SixBirdsQGGR.Verdict.HeadlineShadowGDecision
import SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion

/-! Section 1 of the `.quantum` branch Lean 4 closure for the headline `.shadowG` decision bit
`Membership (OriginalDisjointControl.row kappa) .shadowG`.

Contents:
1. Literal `.quantum` bare-word and signed-word annihilation (`quantum_bare_word_annihilation`,
   `quantum_signed_word_annihilation`) extracted directly from `DynamicsThroughG` via
   `dynamicsThroughG_bare_word_eq` and `inverse_word_annihilation_of_forward_powers`.
2. `QuantumContext B` (with `A ↔ B` symmetry `QuantumContext.swap`) and `quantum_model_to_context`
   wiring any literal `.quantum` headline model `m ∈ B (OriginalDisjointControl.row kappa)` with
   `ShadowGPredicate m` into a `QuantumContext (Fin rest)`.
3. Exact one-phase shadow extraction (`quantum_shadow_dichotomy`):
   from `1 ∈ ctx.G` we obtain `D_M ⊆ L_actual(T)`, yielding the exhaustive dichotomy:
   - **Diagonal B1 (`L_actual(T) = D_M`):** every off-diagonal matrix unit `matUnit i j` (`i ≠ j`)
     lies in `InQuantumShadowKernel ctx.ω.matrix ctx.T`, OR
   - **Strict B2 (`L_actual(T) = D_M ⊕ ℝ H`):** there exists a nonzero off-diagonal Hermitian
     `H = Hᴴ` (`∀ i, H i i = 0`, `H ≠ 0`) spanning `L_actual(T) / D_M`, together with literal
     `NAT-1` (`linearIndependent` of `{D_j(T)} ∪ {orderProj 0}`).
   Moreover, whenever `T` is order-preserving (`Tᴴ (1 ⊗ diagProj S) T = 1 ⊗ orderProj 0`),
   `orderPreserving_implies_diagonalB1` forces Diagonal B1 in 5 lines via
   `theorem_orderPreserving_B2_to_B1_collapse`.
4. Universal separability/PPT barriers reusable by all downstream `.quantum` modules:
   - **Theorem 11A (`oneSite_Z_invariance_sep`, `oneSite_Z_invariance_ppt`):** 3-line universal
     one-site `Z`-invariance separability barrier (for arbitrary `G_B` and arbitrary coherent `ρM`).
   - **Corollary 11A.1 (`dualAxis_abelian_xstate_ppt`):** dual-axis abelian-control X-state PPT
     barrier for `ω = (1/4)(I + c X_A ⊗ X_B)` (`|c| ≤ 1`).
-/
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
open SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

/-! ### Section 1: `.quantum` Shadow Kernel, Bare-Word & Signed-Word Annihilation -/

section QuantumShadowKernel

/-- Exact `.quantum` geometry kernel on `M = Qubit × B`: a matrix `X` lies in `L_actual(T)⊥` iff
it is Hilbert-Schmidt orthogonal to all compressed native population effects `D_j(T)` AND to
both order projectors `orderProj 0, orderProj 1`. -/
def InQuantumShadowKernel {B : Type*} [Fintype B] [DecidableEq B]
    (ω : CMatrix Path Path) (T : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (X : CMatrix (Qubit × B) (Qubit × B)) : Prop :=
  (∀ j : Qubit × B, Matrix.trace (compressedEffect ω T j * X) = 0) ∧
  (∀ c : Qubit, Matrix.trace (orderProj c * X) = 0)

/-- Every compressed native population effect `D_j(T)` is Hermitian whenever `ω` is Hermitian. -/
theorem compressedEffect_isHermitian {M : Type*} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (hω : ω.IsHermitian)
    (T : CMatrix (Whole M) (Whole M)) (j : M) :
    (compressedEffect ω T j).IsHermitian := by
  let A : CMatrix (Whole M) (Whole M) :=
    Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single j j (1 : ℂ)) * T
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian]
    have hS : ((1 : CMatrix Path Path) ⊗ₖ Matrix.single j j (1 : ℂ))ᴴ =
        (1 : CMatrix Path Path) ⊗ₖ Matrix.single j j (1 : ℂ) := by
      ext ⟨p1, m1⟩ ⟨p2, m2⟩
      simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.single_apply, star_mul']
      by_cases hp : p2 = p1 <;> by_cases hm1 : m2 = j <;> by_cases hm2 : m1 = j <;>
        simp_all [eq_comm]
    simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS, Matrix.mul_assoc]
  rw [Matrix.IsHermitian]
  ext a b
  simp only [Matrix.conjTranspose_apply, compressedEffect, star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hω_eq : star (ω q p) = ω p q := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hω.eq p) q
  have hA_eq : star (A (p, b) (q, a)) = A (q, a) (p, b) := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq (q, a)) (p, b)
  change star (ω q p) * star (A (p, b) (q, a)) = ω p q * A (q, a) (p, b)
  rw [hA_eq, hω_eq]

/-- For a Hermitian matrix `H` and any `X`, `Tr(H * Xᴴ) = star (Tr(H * X))`. -/
theorem trace_hermitian_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H X : CMatrix ι ι) (hH : H.IsHermitian) :
    Matrix.trace (H * Xᴴ) = star (Matrix.trace (H * X)) := by
  have h1 : (H * X)ᴴ = Xᴴ * H := by
    rw [Matrix.conjTranspose_mul, hH.eq]
  rw [← Matrix.trace_conjTranspose, h1, Matrix.trace_mul_comm]

/-- Any `X` in `InQuantumShadowKernel ω T` decomposes as `H₁ + I • H₂` with `H₁, H₂` Hermitian
and both in `InQuantumShadowKernel ω T`. -/
theorem decompose_inQuantumShadowKernel {B : Type*} [Fintype B] [DecidableEq B]
    (ω : CMatrix Path Path) (hω : ω.IsHermitian)
    (T : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (X : CMatrix (Qubit × B) (Qubit × B))
    (hX : InQuantumShadowKernel ω T X) :
    ∃ H₁ H₂ : CMatrix (Qubit × B) (Qubit × B),
      H₁.IsHermitian ∧ H₂.IsHermitian ∧
      InQuantumShadowKernel ω T H₁ ∧ InQuantumShadowKernel ω T H₂ ∧
      X = H₁ + Complex.I • H₂ := by
  let H₁ : CMatrix (Qubit × B) (Qubit × B) := ((2 : ℂ)⁻¹) • (X + Xᴴ)
  let H₂ : CMatrix (Qubit × B) (Qubit × B) := (-(Complex.I / 2)) • (X - Xᴴ)
  have hH1 : H₁.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [H₁, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]
    have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
    rw [h2]
  have hH2 : H₂.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [H₂, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.star_def,
      map_neg, map_div₀, Complex.conj_I, map_ofNat]
    ring
  have hAdjD : ∀ j : Qubit × B, Matrix.trace (compressedEffect ω T j * Xᴴ) = 0 := by
    intro j
    rw [trace_hermitian_mul_conjTranspose _ _ (compressedEffect_isHermitian ω hω T j),
      hX.1 j, star_zero]
  have hAdjO : ∀ c : Qubit, Matrix.trace (orderProj c * Xᴴ) = 0 := by
    intro c
    have hOH : (orderProj (B := B) c).IsHermitian := by
      rw [Matrix.IsHermitian]
      ext i j
      simp only [Matrix.conjTranspose_apply, orderProj, Matrix.diagonal_apply]
      by_cases hij : j = i
      · subst hij; by_cases hc : j.1 = c <;> simp [hc]
      · simp [hij, Ne.symm hij]
    rw [trace_hermitian_mul_conjTranspose _ _ hOH, hX.2 c, star_zero]
  refine ⟨H₁, H₂, hH1, hH2, ?_, ?_, ?_⟩
  · refine ⟨fun j => ?_, fun c => ?_⟩
    · simp only [H₁, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
        hX.1 j, hAdjD j, add_zero, smul_zero]
    · simp only [H₁, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
        hX.2 c, hAdjO c, add_zero, smul_zero]
  · refine ⟨fun j => ?_, fun c => ?_⟩
    · simp only [H₂, Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub,
        hX.1 j, hAdjD j, sub_zero, smul_zero]
    · simp only [H₂, Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub,
        hX.2 c, hAdjO c, sub_zero, smul_zero]
  · ext i j
    simp only [H₁, H₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring_nf
    rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
    ring

/-- Trace of `((1 : Path) ⊗ E_{jj}) * A` equals the mediator-`j` diagonal sum `∑ q : Path, A (q, j) (q, j)`. -/
theorem trace_single_right_mul {M : Type*} [Fintype M] [DecidableEq M]
    (j : M) (A : CMatrix (Whole M) (Whole M)) :
    Matrix.trace (((1 : CMatrix Path Path) ⊗ₖ Matrix.single j j (1 : ℂ)) * A) =
      ∑ q : Path, A (q, j) (q, j) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.single_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single j]
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro m _ hmj; simp [Ne.symm hmj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    · intro p _ hpq
      apply Finset.sum_eq_zero; intro m _
      simp [Ne.symm hpq]
    · intro h; exact (h (Finset.mem_univ q)).elim
  · intro m _ hmj
    apply Finset.sum_eq_zero; intro x _
    simp [Ne.symm hmj]
  · intro h; exact (h (Finset.mem_univ j)).elim

/-- Exact identity `Tr(compressedEffect ω W j * X) = ∑ q : Path, (W * (ω ⊗ X) * Wᴴ) (q, j) (q, j)`. -/
theorem compressedEffect_trace_eq_diag_sum {M : Type*} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (W : CMatrix (Whole M) (Whole M)) (j : M) (X : CMatrix M M) :
    Matrix.trace (compressedEffect ω W j * X) =
      ∑ q : Path, (W * (ω ⊗ₖ X) * Wᴴ) (q, j) (q, j) := by
  rw [compressedEffect_trace_duality, trace_single_right_mul]

/-- **`.quantum` Bare-Word Annihilation Theorem (from literal `DynamicsThroughG`):**
In any `.quantum` headline model with `m.core.direct = none`, `m.domain.mediator = none`,
`m.core.order = .shared rest e`, and `DynamicsThroughG m`, for EVERY bare native word `u` and
EVERY complex mediator matrix `X ∈ InQuantumShadowKernel m.point.matter.matrix T`:
1. Matter annihilation: `partialTraceRight (W_u * (ω ⊗ X) * W_uᴴ) = 0`, AND
2. Population annihilation: `∀ j, Matrix.trace (compressedEffect ω W_u j * X) = 0`. -/
theorem quantum_bare_word_annihilation (m : Model) {rest : ℕ}
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (hDirect : m.core.direct = none) (hBg : m.core.background = .quantum)
    (hMed : m.domain.mediator = none) (hOrder : m.core.order = .shared rest e)
    (hMatterSel : selected m.domain.matter m.point.matter)
    (hTargetSel : selected m.domain.target ⟨m.point.target, m.point.target_normalized⟩)
    (hDyn : DynamicsThroughG m)
    (u : List (Fin m.core.primitiveCount))
    (X : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))
    (hX : InQuantumShadowKernel m.point.matter.matrix (reindexedCircuit m e m.core.word) X) :
    partialTraceRight
      (reindexedCircuit m e u * (m.point.matter.matrix ⊗ₖ X) * (reindexedCircuit m e u)ᴴ) = 0 ∧
    (∀ j : Qubit × Fin rest,
      Matrix.trace (compressedEffect m.point.matter.matrix (reindexedCircuit m e u) j * X) = 0) := by
  have hrest : 0 < rest := shared_rest_pos m e
  haveI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  haveI : Nonempty (Qubit × Fin rest) := ⟨(0, ⟨0, hrest⟩)⟩
  let T := reindexedCircuit m e m.core.word
  let W := reindexedCircuit m e u
  let E_eq : Whole (Qubit × Fin rest) ≃ Whole (Fin m.core.mediatorSize) :=
    Equiv.prodCongr (Equiv.refl Path) e.symm
  -- Helper: prove both claims for any Hermitian `K ∈ InQuantumShadowKernel`
  have hHermCase : ∀ (K : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)),
      K.IsHermitian → InQuantumShadowKernel m.point.matter.matrix T K →
      partialTraceRight (W * (m.point.matter.matrix ⊗ₖ K) * Wᴴ) = 0 ∧
      (∀ j : Qubit × Fin rest, Matrix.trace (compressedEffect m.point.matter.matrix W j * K) = 0) := by
    intro K hK hInK
    let n : ℝ := (2 * rest : ℕ)
    have hn_pos : 0 < n := by
      dsimp only [n]; exact Nat.cast_pos.mpr (by omega)
    let M0 : ℝ := max (specMax hK) (-specMin hK) + 1
    have hM0_pos : 0 < M0 := by
      have hle : specMin hK ≤ specMax hK := by
        have hb : Qubit × Fin rest := Classical.arbitrary _
        exact le_trans (Finset.inf'_le hK.eigenvalues (Finset.mem_univ hb))
          (Finset.le_sup' hK.eigenvalues (Finset.mem_univ hb))
      have hmax0 : 0 ≤ max (specMax hK) (-specMin hK) := by
        by_cases hs : 0 ≤ specMax hK
        · exact le_trans hs (le_max_left _ _)
        · exact le_trans (by linarith) (le_max_right _ _)
      linarith
    let ε : ℝ := (n * M0)⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr (mul_pos hn_pos hM0_pos)
    have hPosPair :
        (((n⁻¹ : ℝ) : ℂ) • (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)) + (ε : ℂ) • K).PosSemidef ∧
        (((n⁻¹ : ℝ) : ℂ) • (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)) - (ε : ℂ) • K).PosSemidef := by
      have hScale := scalar_add_hermitian_posSemidef K hK M0 (by linarith)
      have h1 := hScale.1.smul hε_pos.le
      have h2 := hScale.2.smul hε_pos.le
      have hεM : ε * M0 = n⁻¹ := by
        dsimp only [ε]
        rw [mul_inv_rev, mul_assoc, mul_left_comm, inv_mul_cancel₀ hM0_pos.ne', mul_one]
      have hEq1 : ε • ((M0 : ℂ) • (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)) + K) =
          ((n⁻¹ : ℝ) : ℂ) • (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)) + (ε : ℂ) • K := by
        ext i j
        simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul, mul_add]
        rw [← mul_assoc, ← Complex.ofReal_mul, hεM]
      have hEq2 : ε • ((M0 : ℂ) • (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)) - K) =
          ((n⁻¹ : ℝ) : ℂ) • (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)) - (ε : ℂ) • K := by
        ext i j
        simp only [Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul, smul_eq_mul, mul_sub]
        rw [← mul_assoc, ← Complex.ofReal_mul, hεM]
      rw [hEq1] at h1; rw [hEq2] at h2
      exact ⟨h1, h2⟩
    have hTrId : Matrix.trace (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)) = (n : ℂ) := by
      simp only [Matrix.trace_one, Fintype.card_prod, Fintype.card_fin, n]
      norm_cast
    have hTrK_tot : Matrix.trace K = 0 := by
      have hsum : Matrix.trace K = ∑ c : Qubit, Matrix.trace (orderProj c * K) := by
        simp_rw [trace_orderProj_mul]
        simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
      rw [hsum]
      exact Finset.sum_eq_zero fun c _ => hInK.2 c
    have hTrPlus : Matrix.trace (((n⁻¹ : ℝ) : ℂ) • (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)) +
        (ε : ℂ) • K) = 1 := by
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hTrId, hTrK_tot, smul_zero,
        add_zero, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hn_pos.ne', Complex.ofReal_one]
    have hTrMinus : Matrix.trace (((n⁻¹ : ℝ) : ℂ) • (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)) -
        (ε : ℂ) • K) = 1 := by
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, hTrId, hTrK_tot, smul_zero,
        sub_zero, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hn_pos.ne', Complex.ofReal_one]
    let dPlus : Density (Qubit × Fin rest) := ⟨_, hPosPair.1, hTrPlus⟩
    let dMinus : Density (Qubit × Fin rest) := ⟨_, hPosPair.2, hTrMinus⟩
    let ρPlus : Density (Fin m.core.mediatorSize) := dPlus.reindex e.symm
    let ρMinus : Density (Fin m.core.mediatorSize) := dMinus.reindex e.symm
    have hOrdPlus : ∀ c : Qubit,
        ((FrozenCarrier.orderControl m.core {m.point with mediator := ρPlus}).matrix c c) = (1 / 2 : ℂ) := by
      intro c
      simp only [FrozenCarrier.orderControl, hOrder, Density.marginalRight, Density.reindex,
        partialTraceRight, Matrix.submatrix_apply, ρPlus, dPlus, Equiv.symm_symm,
        Equiv.apply_symm_apply]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      have hKs : ∑ s : Fin rest, K (c, s) (c, s) = 0 := by
        rw [← trace_orderProj_mul]; exact hInK.2 c
      rw [hKs, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hnr : (n : ℂ) = 2 * ((rest : ℕ) : ℂ) := by simp only [n]; push_cast; ring
      have hrestC : ((rest : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hrest)
      rw [Complex.ofReal_inv, hnr]; field_simp [hrestC]
    have hOrdMinus : ∀ c : Qubit,
        ((FrozenCarrier.orderControl m.core {m.point with mediator := ρMinus}).matrix c c) = (1 / 2 : ℂ) := by
      intro c
      simp only [FrozenCarrier.orderControl, hOrder, Density.marginalRight, Density.reindex,
        partialTraceRight, Matrix.submatrix_apply, ρMinus, dMinus, Equiv.symm_symm,
        Equiv.apply_symm_apply]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hKs : ∑ s : Fin rest, K (c, s) (c, s) = 0 := by
        rw [← trace_orderProj_mul]; exact hInK.2 c
      rw [hKs, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hnr : (n : ℂ) = 2 * ((rest : ℕ) : ℂ) := by simp only [n]; push_cast; ring
      have hrestC : ((rest : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hrest)
      rw [Complex.ofReal_inv, hnr]; field_simp [hrestC]
    have hAllowP : allowed m {m.point with mediator := ρPlus} := by
      refine ⟨hMatterSel, hTargetSel, ?_, ?_, ?_⟩
      · simp [selected, hMed]
      · simp [hBg]
      · intro _ c; rw [hOrdPlus c]; norm_num
    have hAllowM : allowed m {m.point with mediator := ρMinus} := by
      refine ⟨hMatterSel, hTargetSel, ?_, ?_, ?_⟩
      · simp [selected, hMed]
      · simp [hBg]
      · intro _ c; rw [hOrdMinus c]; norm_num
    let pPlus : Preparation m := ⟨{m.point with mediator := ρPlus}, hAllowP⟩
    let pMinus : Preparation m := ⟨{m.point with mediator := ρMinus}, hAllowM⟩
    -- Helper: difference of `pPlus` and `pMinus` tensor states reindexed to `Qubit × Fin rest`
    have hDiffMed : ρPlus.matrix - ρMinus.matrix = (((2 * ε : ℝ) : ℂ) • K).submatrix e e := by
      ext i j
      simp only [ρPlus, ρMinus, dPlus, dMinus, Density.reindex, Matrix.sub_apply,
        Matrix.submatrix_apply, Equiv.symm_symm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    have hDiffWhole :
        pPlus.val.matter.matrix ⊗ₖ pPlus.val.mediator.matrix -
        pMinus.val.matter.matrix ⊗ₖ pMinus.val.mediator.matrix =
        ((2 * ε : ℝ) : ℂ) • ((m.point.matter.matrix ⊗ₖ K).submatrix E_eq.symm E_eq.symm) := by
      ext ⟨a1, i1⟩ ⟨a2, i2⟩
      simp only [pPlus, pMinus, Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
        Matrix.submatrix_apply, E_eq, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.symm_symm,
        Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, smul_eq_mul]
      have hij := congrFun (congrFun hDiffMed i1) i2
      simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul] at hij
      calc m.point.matter.matrix a1 a2 * ρPlus.matrix i1 i2 -
            m.point.matter.matrix a1 a2 * ρMinus.matrix i1 i2
          = m.point.matter.matrix a1 a2 * (ρPlus.matrix i1 i2 - ρMinus.matrix i1 i2) := by ring
        _ = m.point.matter.matrix a1 a2 * (((2 * ε : ℝ) : ℂ) * K (e i1) (e i2)) := by rw [hij]
        _ = ((2 * ε : ℝ) : ℂ) * (m.point.matter.matrix a1 a2 * K (e i1) (e i2)) := by ring
    have hConjSub : ∀ (v : List (Fin m.core.primitiveCount)),
        ProcessEmbedding.circuit m.core.alphabet v *
          ((m.point.matter.matrix ⊗ₖ K).submatrix E_eq.symm E_eq.symm) *
          (ProcessEmbedding.circuit m.core.alphabet v)ᴴ =
        (reindexedCircuit m e v * (m.point.matter.matrix ⊗ₖ K) * (reindexedCircuit m e v)ᴴ).submatrix
          E_eq.symm E_eq.symm := by
      intro v
      have hV : ProcessEmbedding.circuit m.core.alphabet v =
          (reindexedCircuit m e v).submatrix E_eq.symm E_eq.symm := by
        ext ⟨a1, i1⟩ ⟨a2, i2⟩
        simp [reindexedCircuit, E_eq]
      conv_lhs => rw [hV]
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    -- Verify `geometry m (actualState m pPlus) = geometry m (actualState m pMinus)`!
    have hGeoEq : geometry m (actualState m pPlus) = geometry m (actualState m pMinus) := by
      simp only [geometry, geometryObject, actualState, FrozenCarrier.jointReadout, hBg]
      refine Prod.ext (congrArg Sum.inl ?_) (Prod.ext ?_ rfl)
      · funext i
        have hDiagSub : ∀ (p : Preparation m),
            (partialTraceRight ((FrozenCarrier.nativeOutput m.core p.val).matrix.submatrix
              (Equiv.prodComm Path (Fin m.core.mediatorSize)).symm
              (Equiv.prodComm Path (Fin m.core.mediatorSize)).symm) i i) =
            ∑ q : Path, (ProcessEmbedding.circuit m.core.alphabet m.core.word *
              (p.val.matter.matrix ⊗ₖ p.val.mediator.matrix) *
              (ProcessEmbedding.circuit m.core.alphabet m.core.word)ᴴ) (q, i) (q, i) := by
          intro p
          unfold FrozenCarrier.nativeOutput FrozenCarrier.directInput
          rw [hDirect]
          simp [partialTraceRight, Matrix.submatrix_apply, ProcessEmbedding.nativeState,
            FrozenCarrier.initial, Density.tensor, Density.encode]
        have hDiffZero :
            (∑ q : Path, (ProcessEmbedding.circuit m.core.alphabet m.core.word *
              (pPlus.val.matter.matrix ⊗ₖ pPlus.val.mediator.matrix) *
              (ProcessEmbedding.circuit m.core.alphabet m.core.word)ᴴ) (q, i) (q, i)) -
            (∑ q : Path, (ProcessEmbedding.circuit m.core.alphabet m.core.word *
              (pMinus.val.matter.matrix ⊗ₖ pMinus.val.mediator.matrix) *
              (ProcessEmbedding.circuit m.core.alphabet m.core.word)ᴴ) (q, i) (q, i)) = 0 := by
          rw [← Finset.sum_sub_distrib]
          have hStep :
              (∑ q : Path, ((ProcessEmbedding.circuit m.core.alphabet m.core.word *
                (pPlus.val.matter.matrix ⊗ₖ pPlus.val.mediator.matrix) *
                (ProcessEmbedding.circuit m.core.alphabet m.core.word)ᴴ) (q, i) (q, i) -
                (ProcessEmbedding.circuit m.core.alphabet m.core.word *
                (pMinus.val.matter.matrix ⊗ₖ pMinus.val.mediator.matrix) *
                (ProcessEmbedding.circuit m.core.alphabet m.core.word)ᴴ) (q, i) (q, i))) =
              ((2 * ε : ℝ) : ℂ) * ∑ q : Path, (T * (m.point.matter.matrix ⊗ₖ K) * Tᴴ) (q, e i) (q, e i) := by
            have hSubM :
                ProcessEmbedding.circuit m.core.alphabet m.core.word *
                  (pPlus.val.matter.matrix ⊗ₖ pPlus.val.mediator.matrix) *
                  (ProcessEmbedding.circuit m.core.alphabet m.core.word)ᴴ -
                ProcessEmbedding.circuit m.core.alphabet m.core.word *
                  (pMinus.val.matter.matrix ⊗ₖ pMinus.val.mediator.matrix) *
                  (ProcessEmbedding.circuit m.core.alphabet m.core.word)ᴴ =
                ((2 * ε : ℝ) : ℂ) •
                  ((T * (m.point.matter.matrix ⊗ₖ K) * Tᴴ).submatrix E_eq.symm E_eq.symm) := by
              rw [← Matrix.sub_mul, ← Matrix.mul_sub, hDiffWhole, Matrix.mul_smul, Matrix.smul_mul,
                hConjSub m.core.word]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            have hq := congrFun (congrFun hSubM (q, i)) (q, i)
            simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul,
              E_eq, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.symm_symm,
              Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply] using hq
          rw [hStep, ← compressedEffect_trace_eq_diag_sum, hInK.1 (e i), mul_zero]
        rw [hDiagSub pPlus, hDiagSub pMinus]
        exact congrArg Complex.re (sub_eq_zero.mp hDiffZero)
      · funext c
        change sectorWeight (FrozenCarrier.orderProcess m.core pPlus.val) c =
          sectorWeight (FrozenCarrier.orderProcess m.core pMinus.val) c
        dsimp only [pPlus, pMinus, FrozenCarrier.orderProcess]
        rw [sectorWeight_switch m.point.target m.point.target_normalized,
          sectorWeight_switch m.point.target m.point.target_normalized,
          hOrdPlus c, hOrdMinus c]
    have hBare := dynamicsThroughG_bare_word_eq m hDirect hDyn pPlus pMinus hGeoEq u
    have h2ε : ((2 * ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    refine ⟨?_, ?_⟩
    · have hPT_eq :
          partialTraceRight
            (ProcessEmbedding.circuit m.core.alphabet u *
              (pPlus.val.matter.matrix ⊗ₖ pPlus.val.mediator.matrix -
               pMinus.val.matter.matrix ⊗ₖ pMinus.val.mediator.matrix) *
              (ProcessEmbedding.circuit m.core.alphabet u)ᴴ) =
          ((2 * ε : ℝ) : ℂ) • partialTraceRight (W * (m.point.matter.matrix ⊗ₖ K) * Wᴴ) := by
        rw [hDiffWhole, Matrix.mul_smul, Matrix.smul_mul, hConjSub u]
        ext a1 a2
        simp only [partialTraceRight, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul,
          E_eq, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.symm_symm,
          Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
        rw [← Finset.mul_sum]
        exact congrArg (((2 * ε : ℝ) : ℂ) * ·)
          (Equiv.sum_comp e (fun m' => (W * (m.point.matter.matrix ⊗ₖ K) * Wᴴ) (a1, m') (a2, m')))
      have h1 := hBare.1
      rw [hPT_eq] at h1
      exact (smul_eq_zero.mp h1).resolve_left h2ε
    · intro j
      rw [compressedEffect_trace_eq_diag_sum]
      have h2 := hBare.2 hBg (e.symm j)
      have hDiagEq :
          (∑ q : Path, (ProcessEmbedding.circuit m.core.alphabet u *
            (pPlus.val.matter.matrix ⊗ₖ pPlus.val.mediator.matrix -
             pMinus.val.matter.matrix ⊗ₖ pMinus.val.mediator.matrix) *
            (ProcessEmbedding.circuit m.core.alphabet u)ᴴ) (q, e.symm j) (q, e.symm j)) =
          ((2 * ε : ℝ) : ℂ) * ∑ q : Path, (W * (m.point.matter.matrix ⊗ₖ K) * Wᴴ) (q, j) (q, j) := by
        rw [hDiffWhole, Matrix.mul_smul, Matrix.smul_mul, hConjSub u, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp [E_eq, W]
      rw [hDiagEq] at h2
      exact (mul_eq_zero.mp h2).resolve_left h2ε
  -- Extend from Hermitian K to arbitrary complex X = H₁ + I • H₂
  obtain ⟨H₁, H₂, hH1, hH2, hIn1, hIn2, hDecomp⟩ :=
    decompose_inQuantumShadowKernel m.point.matter.matrix m.point.matter.positive.isHermitian T X hX
  have hRes1 := hHermCase H₁ hH1 hIn1
  have hRes2 := hHermCase H₂ hH2 hIn2
  refine ⟨?_, ?_⟩
  · have hKrAdd : m.point.matter.matrix ⊗ₖ (H₁ + Complex.I • H₂) =
        m.point.matter.matrix ⊗ₖ H₁ + Complex.I • (m.point.matter.matrix ⊗ₖ H₂) := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hLinAdd : ∀ A B : CMatrix (Whole (Qubit × Fin rest)) (Whole (Qubit × Fin rest)),
        partialTraceRight (A + B) = partialTraceRight A + partialTraceRight B := by
      intro A B; ext a b; simp [partialTraceRight, Finset.sum_add_distrib]
    have hLinSmul : ∀ (c : ℂ) (A : CMatrix (Whole (Qubit × Fin rest)) (Whole (Qubit × Fin rest))),
        partialTraceRight (c • A) = c • partialTraceRight A := by
      intro c A; ext a b; simp [partialTraceRight, Finset.mul_sum]
    rw [hDecomp, hKrAdd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      hLinAdd, hLinSmul, hRes1.1, hRes2.1, smul_zero, add_zero]
  · intro j
    rw [hDecomp, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      hRes1.2 j, hRes2.2 j, smul_zero, add_zero]

/-- **`.quantum` Signed-Word Annihilation Theorem (Full Group `G = ⟨G_A, G_B⟩`):**
Extends `quantum_bare_word_annihilation` to EVERY signed word `s` (arbitrary combinations of
forward generators and their inverses `gᴴ`) via `inverse_word_annihilation_of_forward_powers`. -/
theorem quantum_signed_word_annihilation (m : Model) {rest : ℕ}
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (hDirect : m.core.direct = none) (hBg : m.core.background = .quantum)
    (hMed : m.domain.mediator = none) (hOrder : m.core.order = .shared rest e)
    (hMatterSel : selected m.domain.matter m.point.matter)
    (hTargetSel : selected m.domain.target ⟨m.point.target, m.point.target_normalized⟩)
    (hDyn : DynamicsThroughG m)
    (s : List (Fin m.core.primitiveCount × Bool))
    (X : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))
    (hX : InQuantumShadowKernel m.point.matter.matrix (reindexedCircuit m e m.core.word) X) :
    partialTraceRight
      (signedCircuit m e s * (m.point.matter.matrix ⊗ₖ X) * (signedCircuit m e s)ᴴ) = 0 ∧
    (∀ j : Qubit × Fin rest,
      Matrix.trace (compressedEffect m.point.matter.matrix (signedCircuit m e s) j * X) = 0) := by
  have hInvStep : ∀ (n : ℕ) (s : List (Fin m.core.primitiveCount × Bool)),
      (s.countP fun p => !p.2) ≤ n →
      partialTraceRight
        (signedCircuit m e s * (m.point.matter.matrix ⊗ₖ X) * (signedCircuit m e s)ᴴ) = 0 ∧
      (∀ j : Qubit × Fin rest,
        (∑ q : Path, (signedCircuit m e s * (m.point.matter.matrix ⊗ₖ X) *
          (signedCircuit m e s)ᴴ) (q, j) (q, j)) = 0) := by
    intro n
    induction n with
    | zero =>
      intro s hs
      have hAllTrue : ∀ p ∈ s, p.2 = true := by
        intro p hp
        by_cases hb : p.2 = true
        · exact hb
        · have hne : (!p.2) = true := by cases h2 : p.2 <;> simp_all
          have hpos : 0 < s.countP (fun q => !q.2) := List.countP_pos_iff.mpr ⟨p, hp, hne⟩
          omega
      have hAllTrueEq : ∀ l : List (Fin m.core.primitiveCount × Bool),
          (∀ p ∈ l, p.2 = true) → l = (l.map Prod.fst).map (fun c => (c, true)) := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons p tl ihL =>
          intro hL
          have hp : p.2 = true := hL p (List.mem_cons_self ..)
          have htl : ∀ q ∈ tl, q.2 = true := fun q hq => hL q (List.mem_cons_of_mem _ hq)
          simp only [List.map_cons]
          congr 1
          · exact Prod.ext rfl hp
          · exact ihL htl
      have hsEq : s = (s.map Prod.fst).map (fun c => (c, true)) := hAllTrueEq s hAllTrue
      rw [hsEq, signedCircuit_all_true]
      have hB := quantum_bare_word_annihilation m e hDirect hBg hMed hOrder
        hMatterSel hTargetSel hDyn (s.map Prod.fst) X hX
      refine ⟨hB.1, fun j => ?_⟩
      rw [← compressedEffect_trace_eq_diag_sum]
      exact hB.2 j
    | succ n ih =>
      intro s hs
      by_cases hle : (s.countP fun p => !p.2) ≤ n
      · exact ih s hle
      · have hpos : 0 < s.countP (fun p => !p.2) := by omega
        obtain ⟨p, hp, hpf⟩ := List.countP_pos_iff.mp hpos
        obtain ⟨s1, s2, rfl⟩ := List.append_of_mem hp
        have hp_false : p.2 = false := by cases h2 : p.2 <;> simp_all
        let c := p.1
        have hp_eq : p = (c, false) := Prod.ext rfl hp_false
        rw [hp_eq] at hs ⊢
        have hCount : (s1 ++ (c, false) :: s2).countP (fun q => !q.2) =
            s1.countP (fun q => !q.2) + 1 + s2.countP (fun q => !q.2) := by
          simp [List.countP_append]; ring
        let U := reindexedCircuit m e [c]
        have hU_unit : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := reindexedCircuit_unitary m e [c]
        let W1 := signedCircuit m e s2
        let W2 := signedCircuit m e s1
        have hFwd : ∀ k : ℕ,
            partialTraceRightLinear (Qubit × Fin rest)
              ((W1 * U ^ k) * (W2 * (m.point.matter.matrix ⊗ₖ X) * W2ᴴ) * (W1 * U ^ k)ᴴ) = 0 ∧
            mediatorDiagLinear (Qubit × Fin rest)
              ((W1 * U ^ k) * (W2 * (m.point.matter.matrix ⊗ₖ X) * W2ᴴ) * (W1 * U ^ k)ᴴ) = 0 := by
          intro k
          let sk := s1 ++ List.replicate k (c, true) ++ s2
          have hsk_cnt : sk.countP (fun q => !q.2) ≤ n := by
            have hrep : (List.replicate k (c, true)).countP (fun q => !q.2) = 0 := by
              rw [List.countP_eq_zero]; intro q hq
              have := List.eq_of_mem_replicate hq; subst this; simp
            have htot : sk.countP (fun q => !q.2) =
                s1.countP (fun q => !q.2) + s2.countP (fun q => !q.2) := by
              simp [sk, List.countP_append, hrep]
            omega
          have hsk_eq : signedCircuit m e sk = W1 * U ^ k * W2 := by
            simp only [sk, signedCircuit_append, signedCircuit_replicate_true, W1, W2, U,
              Matrix.mul_assoc]
          have hRes := ih sk hsk_cnt
          rw [hsk_eq] at hRes
          have hMatEq :
              (W1 * U ^ k) * (W2 * (m.point.matter.matrix ⊗ₖ X) * W2ᴴ) * (W1 * U ^ k)ᴴ =
              (W1 * U ^ k * W2) * (m.point.matter.matrix ⊗ₖ X) * (W1 * U ^ k * W2)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [hMatEq]
          exact ⟨hRes.1, funext hRes.2⟩
        have hSplit : signedCircuit m e (s1 ++ (c, false) :: s2) = W1 * Uᴴ * W2 := by
          have h1 : s1 ++ (c, false) :: s2 = s1 ++ [(c, false)] ++ s2 := by simp
          rw [h1, signedCircuit_append, signedCircuit_append]
          have hcf : signedCircuit m e [(c, false)] = Uᴴ := by
            simp [signedCircuit, U]
          rw [hcf, Matrix.mul_assoc]
        rw [hSplit]
        have hMatInv :
            (W1 * Uᴴ * W2) * (m.point.matter.matrix ⊗ₖ X) * (W1 * Uᴴ * W2)ᴴ =
            (W1 * Uᴴ) * (W2 * (m.point.matter.matrix ⊗ₖ X) * W2ᴴ) * (W1 * Uᴴ)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hMatInv]
        have h1 := inverse_word_annihilation_of_forward_powers U W1 hU_unit.2 hU_unit.1
          (partialTraceRightLinear (Qubit × Fin rest))
          (W2 * (m.point.matter.matrix ⊗ₖ X) * W2ᴴ) (fun k => (hFwd k).1)
        have h2 := inverse_word_annihilation_of_forward_powers U W1 hU_unit.2 hU_unit.1
          (mediatorDiagLinear (Qubit × Fin rest))
          (W2 * (m.point.matter.matrix ⊗ₖ X) * W2ᴴ) (fun k => (hFwd k).2)
        exact ⟨h1, fun j => congrFun h2 j⟩
  have hDone := hInvStep (s.countP fun p => !p.2) s le_rfl
  refine ⟨hDone.1, fun j => ?_⟩
  rw [compressedEffect_trace_eq_diag_sum]
  exact hDone.2 j

end QuantumShadowKernel

/-! ### Section 2: `QuantumContext B` and `quantum_model_to_context` -/

section QuantumContextAndGroup

/-- Abstract reindexing-free package capturing ALL `.quantum` headline hypotheses on an arbitrary
finite nonempty bus `B` (mediator space `M = Qubit × B`). Admits exact `A ↔ B` symmetry
`QuantumContext.swap`. -/
structure QuantumContext (B : Type) [Fintype B] [DecidableEq B] [Nonempty B] where
  ω : Density Path
  hSep : Classification.SeparableMatrix ω.matrix
  LA : Qubit → CMatrix Qubit Qubit
  LB : Qubit → CMatrix Qubit Qubit
  hLA_unit : ∀ c, (LA c)ᴴ * LA c = 1 ∧ LA c * (LA c)ᴴ = 1
  hLB_unit : ∀ c, (LB c)ᴴ * LB c = 1 ∧ LB c * (LB c)ᴴ = 1
  hLA_sim : ∃ UA : CMatrix Qubit Qubit, UAᴴ * UA = 1 ∧ UA * UAᴴ = 1 ∧ LA 1 = UA * LA 0 * UAᴴ
  hLB_sim : ∃ UB : CMatrix Qubit Qubit, UBᴴ * UB = 1 ∧ UB * UBᴴ = 1 ∧ LB 1 = UB * LB 0 * UBᴴ
  hTO_not_prop : (∀ μ : ℂ, LA 0 ≠ μ • LA 1) ∧ (∀ μ : ℂ, LB 0 ≠ μ • LB 1)
  hTO_not_same_ray_A : ∀ (u : Qubit → Qubit → ℂ) (τ : Qubit → CMatrix Qubit Qubit),
    (∀ i, (τ i).PosSemidef) →
    ω.matrix = ∑ i : Qubit, Matrix.vecMulVec (u i) (star (u i)) ⊗ₖ τ i →
    (∀ i, ∃ μ : ℂ, (LA 0).mulVec (u i) = μ • (LA 1).mulVec (u i)) → False
  hTO_not_same_ray_B : ∀ (σ : Qubit → CMatrix Qubit Qubit) (v : Qubit → Qubit → ℂ),
    (∀ i, (σ i).PosSemidef) →
    ω.matrix = ∑ i : Qubit, σ i ⊗ₖ Matrix.vecMulVec (v i) (star (v i)) →
    (∀ i, ∃ μ : ℂ, (LB 0).mulVec (v i) = μ • (LB 1).mulVec (v i)) → False
  G : Set (CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
  hG_unit : ∀ W ∈ G, Wᴴ * W = 1 ∧ W * Wᴴ = 1
  hG_one : (1 : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) ∈ G
  hG_mul : ∀ W₁ ∈ G, ∀ W₂ ∈ G, W₁ * W₂ ∈ G
  hG_adj : ∀ W ∈ G, Wᴴ ∈ G
  hD_mem : sharedTemporalOp (B := B) LA LB ∈ G
  T : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))
  hT_mem : T ∈ G
  hAnn : ∀ W ∈ G, ∀ X : CMatrix (Qubit × B) (Qubit × B),
    InQuantumShadowKernel ω.matrix T X →
    partialTraceRight (W * (ω.matrix ⊗ₖ X) * Wᴴ) = 0 ∧
    (∀ j : Qubit × B, Matrix.trace (compressedEffect ω.matrix W j * X) = 0)

/-- Exact `A ↔ B` symmetry of `QuantumContext`. -/
def QuantumContext.swap {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) : QuantumContext B where
  ω := ctx.ω.reindex (Equiv.prodComm Qubit Qubit)
  hSep := by
    obtain ⟨n, p, α, β, hp, hsum, hω⟩ := ctx.hSep
    refine ⟨n, p, β, α, hp, hsum, ?_⟩
    change swapPathMatrix ctx.ω.matrix = _
    rw [hω]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [swapPathMatrix, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, Complex.real_smul, mul_comm]
  LA := ctx.LB
  LB := ctx.LA
  hLA_unit := ctx.hLB_unit
  hLB_unit := ctx.hLA_unit
  hLA_sim := ctx.hLB_sim
  hLB_sim := ctx.hLA_sim
  hTO_not_prop := ⟨ctx.hTO_not_prop.2, ctx.hTO_not_prop.1⟩
  hTO_not_same_ray_A := by
    intro u τ hτ hω hSame
    apply ctx.hTO_not_same_ray_B τ u hτ _ hSame
    have hEq := congrArg swapPathMatrix hω
    change swapPathMatrix (swapPathMatrix ctx.ω.matrix) = _ at hEq
    rw [swapPathMatrix_involutive] at hEq
    rw [hEq]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [swapPathMatrix, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_comm]
  hTO_not_same_ray_B := by
    intro σ v hσ hω hSame
    apply ctx.hTO_not_same_ray_A v σ hσ _ hSame
    have hEq := congrArg swapPathMatrix hω
    change swapPathMatrix (swapPathMatrix ctx.ω.matrix) = _ at hEq
    rw [swapPathMatrix_involutive] at hEq
    rw [hEq]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [swapPathMatrix, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_comm]
  G := { W | swapWholeMatrix W ∈ ctx.G }
  hG_unit := by
    intro W hW
    have hU := ctx.hG_unit _ hW
    have h1 : Wᴴ * W = 1 := by
      rw [← swapWholeMatrix_involutive (Wᴴ * W), swapWholeMatrix_mul,
        swapWholeMatrix_conjTranspose, hU.1, swapWholeMatrix_one]
    exact ⟨h1, mul_eq_one_comm.mp h1⟩
  hG_one := by
    change swapWholeMatrix 1 ∈ ctx.G
    rw [swapWholeMatrix_one]; exact ctx.hG_one
  hG_mul := by
    intro W₁ h₁ W₂ h₂
    change swapWholeMatrix (W₁ * W₂) ∈ ctx.G
    rw [swapWholeMatrix_mul]
    exact ctx.hG_mul _ h₁ _ h₂
  hG_adj := by
    intro W hW
    change swapWholeMatrix Wᴴ ∈ ctx.G
    rw [swapWholeMatrix_conjTranspose]
    exact ctx.hG_adj _ hW
  hD_mem := by
    change swapWholeMatrix (sharedTemporalOp (B := B) ctx.LB ctx.LA) ∈ ctx.G
    have hEq : swapWholeMatrix (sharedTemporalOp (B := B) ctx.LB ctx.LA) =
        sharedTemporalOp (B := B) ctx.LA ctx.LB := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      simp only [swapWholeMatrix, swapWholeEquiv, sharedTemporalOp, Matrix.submatrix_apply,
        Matrix.sum_apply, Matrix.kroneckerMap_apply, Equiv.prodCongr_apply, Equiv.prodComm_apply,
        Equiv.refl_apply, Prod.map_apply, Prod.swap_prod_mk]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hEq]
    exact ctx.hD_mem
  T := swapWholeMatrix ctx.T
  hT_mem := by
    change swapWholeMatrix (swapWholeMatrix ctx.T) ∈ ctx.G
    rw [swapWholeMatrix_involutive]; exact ctx.hT_mem
  hAnn := by
    have hSwapDiag : ∀ (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
        (X : CMatrix (Qubit × B) (Qubit × B)) (j : Qubit × B),
        Matrix.trace (compressedEffect (ctx.ω.reindex (Equiv.prodComm Qubit Qubit)).matrix W j * X) =
        Matrix.trace (compressedEffect ctx.ω.matrix (swapWholeMatrix W) j * X) := by
      intro W X j
      rw [compressedEffect_trace_eq_diag_sum, compressedEffect_trace_eq_diag_sum]
      have hInner : W * ((ctx.ω.reindex (Equiv.prodComm Qubit Qubit)).matrix ⊗ₖ X) * Wᴴ =
          swapWholeMatrix (swapWholeMatrix W * (ctx.ω.matrix ⊗ₖ X) * (swapWholeMatrix W)ᴴ) := by
        rw [swapWholeMatrix_mul, swapWholeMatrix_mul, swapWholeMatrix_conjTranspose,
          swapWholeMatrix_involutive]
        rfl
      rw [hInner]
      exact Equiv.sum_comp (Equiv.prodComm Qubit Qubit)
        (fun q => (swapWholeMatrix W * (ctx.ω.matrix ⊗ₖ X) * (swapWholeMatrix W)ᴴ) (q, j) (q, j))
    intro W hW X hX
    have hX' : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      refine ⟨fun j => ?_, hX.2⟩
      have h0 := hX.1 j
      rw [hSwapDiag (swapWholeMatrix ctx.T) X j, swapWholeMatrix_involutive] at h0
      exact h0
    have h0 := ctx.hAnn (swapWholeMatrix W) hW X hX'
    refine ⟨?_, fun j => ?_⟩
    · have hEq : partialTraceRight (W * ((ctx.ω.reindex (Equiv.prodComm Qubit Qubit)).matrix ⊗ₖ X) * Wᴴ) =
          swapPathMatrix (partialTraceRight (swapWholeMatrix W * (ctx.ω.matrix ⊗ₖ X) * (swapWholeMatrix W)ᴴ)) := by
        have hInner : W * ((ctx.ω.reindex (Equiv.prodComm Qubit Qubit)).matrix ⊗ₖ X) * Wᴴ =
            swapWholeMatrix (swapWholeMatrix W * (ctx.ω.matrix ⊗ₖ X) * (swapWholeMatrix W)ᴴ) := by
          rw [swapWholeMatrix_mul, swapWholeMatrix_mul, swapWholeMatrix_conjTranspose,
            swapWholeMatrix_involutive]
          rfl
        rw [hInner]
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp [partialTraceRight, swapPathMatrix, swapWholeMatrix, swapWholeEquiv]
      rw [hEq, h0.1]
      ext p q; rfl
    · rw [hSwapDiag W X j]
      exact h0.2 j

/-- Wire a literal `.quantum` headline model `m` with `m ∈ B (OriginalDisjointControl.row kappa)`
and `ShadowGPredicate m` into a `QuantumContext (Fin rest)` together with the list of local letters
representing `m.core.word`! -/
theorem quantum_model_to_context (kappa : Comparator) (m : Model)
    (hB : m ∈ B (OriginalDisjointControl.row kappa)) (hG : ShadowGPredicate m)
    (hBg : m.core.background = .quantum) :
    ∃ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∃ (ctx : QuantumContext (Fin rest)) (wordLetters : List (LocalLetter (Fin rest))),
        ctx.ω = m.point.matter ∧
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) ∧
        localCircuit wordLetters = ctx.T ∧
        ctx.T = reindexedCircuit m e m.core.word ∧
        partialTraceRight
          (ctx.T *
            (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) *
            ctx.Tᴴ) =
          (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix := by
  have hData := headline_shadowG_data kappa m hB hG
  obtain ⟨rest, e, hOrder, hTempCirc⟩ := hData.shared_word
  have hrest : 0 < rest := shared_rest_pos m e
  haveI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  have htempKnown : temporalKnown (OriginalDisjointControl.row kappa) := by
    change (Tri.pos : Tri) ≠ .unknown; decide
  have hZych : ZychPrimitiveLaw m.temporal := (hB.2.1.2.2.2.1 htempKnown).1
  have hTO : temporalCompatible .pos m := hB.2.2.2.2.1
  have hMatterSel : selected m.domain.matter m.point.matter := hB.1.2.1.1
  have hTargetSel : selected m.domain.target ⟨m.point.target, m.point.target_normalized⟩ := hB.1.2.1.2.1
  have hLA_unit : ∀ c, (localBranchA m.temporal c)ᴴ * localBranchA m.temporal c = 1 ∧
      localBranchA m.temporal c * (localBranchA m.temporal c)ᴴ = 1 := by
    intro c
    fin_cases c
    · change (m.temporal.b1.matrix * m.temporal.a1.matrix)ᴴ * (m.temporal.b1.matrix * m.temporal.a1.matrix) = 1 ∧ _
      have h1 : (m.temporal.b1.matrix * m.temporal.a1.matrix)ᴴ * (m.temporal.b1.matrix * m.temporal.a1.matrix) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc m.temporal.b1.matrixᴴ,
          show m.temporal.b1.matrixᴴ * m.temporal.b1.matrix = 1 from m.temporal.b1.legal,
          Matrix.one_mul, show m.temporal.a1.matrixᴴ * m.temporal.a1.matrix = 1 from m.temporal.a1.legal]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
    · change (m.temporal.a1.matrix * m.temporal.b1.matrix)ᴴ * (m.temporal.a1.matrix * m.temporal.b1.matrix) = 1 ∧ _
      have h1 : (m.temporal.a1.matrix * m.temporal.b1.matrix)ᴴ * (m.temporal.a1.matrix * m.temporal.b1.matrix) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc m.temporal.a1.matrixᴴ,
          show m.temporal.a1.matrixᴴ * m.temporal.a1.matrix = 1 from m.temporal.a1.legal,
          Matrix.one_mul, show m.temporal.b1.matrixᴴ * m.temporal.b1.matrix = 1 from m.temporal.b1.legal]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
  have hLB_unit : ∀ c, (localBranchB m.temporal c)ᴴ * localBranchB m.temporal c = 1 ∧
      localBranchB m.temporal c * (localBranchB m.temporal c)ᴴ = 1 := by
    intro c
    fin_cases c
    · change (m.temporal.b2.matrix * m.temporal.a2.matrix)ᴴ * (m.temporal.b2.matrix * m.temporal.a2.matrix) = 1 ∧ _
      have h1 : (m.temporal.b2.matrix * m.temporal.a2.matrix)ᴴ * (m.temporal.b2.matrix * m.temporal.a2.matrix) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc m.temporal.b2.matrixᴴ,
          show m.temporal.b2.matrixᴴ * m.temporal.b2.matrix = 1 from m.temporal.b2.legal,
          Matrix.one_mul, show m.temporal.a2.matrixᴴ * m.temporal.a2.matrix = 1 from m.temporal.a2.legal]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
    · change (m.temporal.a2.matrix * m.temporal.b2.matrix)ᴴ * (m.temporal.a2.matrix * m.temporal.b2.matrix) = 1 ∧ _
      have h1 : (m.temporal.a2.matrix * m.temporal.b2.matrix)ᴴ * (m.temporal.a2.matrix * m.temporal.b2.matrix) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc m.temporal.a2.matrixᴴ,
          show m.temporal.a2.matrixᴴ * m.temporal.a2.matrix = 1 from m.temporal.a2.legal,
          Matrix.one_mul, show m.temporal.b2.matrixᴴ * m.temporal.b2.matrix = 1 from m.temporal.b2.legal]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
  have hD_eq : reindexedCircuit m e m.temporalWord =
      sharedTemporalOp (B := Fin rest) (localBranchA m.temporal) (localBranchB m.temporal) := by
    ext ⟨⟨a1, b1⟩, ⟨c1, s1⟩⟩ ⟨⟨a2, b2⟩, ⟨c2, s2⟩⟩
    simp only [reindexedCircuit, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Prod.map_apply, hTempCirc, sharedLayout, Equiv.trans_apply, Equiv.prodAssoc_symm_apply,
      Equiv.prodComm_apply, Equiv.apply_symm_apply, Prod.swap_prod_mk, Matrix.kroneckerMap_apply,
      hZych.1, ControlledSchur.controlled, Matrix.one_apply, sharedTemporalOp, Matrix.sum_apply,
      orderProj, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single c1]
    · by_cases hc : c1 = c2 <;> by_cases hs : s1 = s2
      · subst hc; subst hs
        simp [orderBranch_eq_kronecker, Matrix.kroneckerMap_apply]
      · subst hc; simp [hs]
      · simp [hc]
      · simp [hc]
    · intro c _ hcc1
      by_cases h1 : (c1, s1) = (c2, s2)
      · simp [Ne.symm hcc1]
      · simp [h1]
    · intro h; exact (h (Finset.mem_univ c1)).elim
  let ctx : QuantumContext (Fin rest) :=
    { ω := m.point.matter
      hSep := hData.matter_separable
      LA := localBranchA m.temporal
      LB := localBranchB m.temporal
      hLA_unit := hLA_unit
      hLB_unit := hLB_unit
      hLA_sim := ⟨m.temporal.a1.matrix, m.temporal.a1.legal, mul_eq_one_comm.mp m.temporal.a1.legal, by
        change m.temporal.a1.matrix * m.temporal.b1.matrix =
          m.temporal.a1.matrix * (m.temporal.b1.matrix * m.temporal.a1.matrix) * m.temporal.a1.matrixᴴ
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.mp m.temporal.a1.legal, Matrix.mul_one]⟩
      hLB_sim := ⟨m.temporal.a2.matrix, m.temporal.a2.legal, mul_eq_one_comm.mp m.temporal.a2.legal, by
        change m.temporal.a2.matrix * m.temporal.b2.matrix =
          m.temporal.a2.matrix * (m.temporal.b2.matrix * m.temporal.a2.matrix) * m.temporal.a2.matrixᴴ
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.mp m.temporal.a2.legal, Matrix.mul_one]⟩
      hTO_not_prop := toPlus_branches_not_proportional m hTO hZych hData.matter_separable
      hTO_not_same_ray_A := fun u τ hτ hω hSame =>
        toPlus_not_same_ray_A m hTO hZych u τ hτ hω hSame
      hTO_not_same_ray_B := fun σ v hσ hω hSame =>
        toPlus_not_same_ray_B m hTO hZych σ v hσ hω hSame
      G := Set.range (signedCircuit m e)
      hG_unit := by rintro _ ⟨s, rfl⟩; exact signedCircuit_unitary m e s
      hG_one := ⟨[], rfl⟩
      hG_mul := by
        rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩
        exact ⟨s₂ ++ s₁, signedCircuit_append m e s₂ s₁⟩
      hG_adj := by
        rintro _ ⟨s, rfl⟩
        exact ⟨s.reverse.map fun p => (p.1, !p.2), signedCircuit_inv m e s⟩
      hD_mem := ⟨m.temporalWord.map fun c => (c, true), by
        rw [signedCircuit_all_true, hD_eq]⟩
      T := reindexedCircuit m e m.core.word
      hT_mem := ⟨m.core.word.map fun c => (c, true), by rw [signedCircuit_all_true]⟩
      hAnn := by
        rintro _ ⟨s, rfl⟩ X hX
        exact quantum_signed_word_annihilation m e hData.direct_none hBg hData.mediator_free
          hOrder hMatterSel hTargetSel hData.dynamics_through_G s X hX }
  let mkLetter : Fin m.core.primitiveCount → LocalLetter (Fin rest) := fun c =>
    let U := (m.core.alphabet.operation c).submatrix
      (Equiv.prodCongr (Equiv.refl Qubit) e.symm)
      (Equiv.prodCongr (Equiv.refl Qubit) e.symm)
    match m.core.alphabet.lab c with
    | .a => .siteA U
    | .b => .siteB U
  have hmkLetter : ∀ c : Fin m.core.primitiveCount,
      (mkLetter c).toMatrix = reindexedCircuit m e [c] := by
    intro c
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    dsimp only [mkLetter]
    simp only [reindexedCircuit, ProcessEmbedding.circuit, Matrix.one_mul,
      ProcessEmbedding.globalOperation]
    cases m.core.alphabet.lab c <;>
      simp [LocalLetter.toMatrix, localLiftA, localLiftB, agLayout, bgLayout,
        Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hCirc : localCircuit (m.core.word.map mkLetter) = reindexedCircuit m e m.core.word := by
    induction m.core.word with
    | nil =>
      simp only [List.map_nil, localCircuit, reindexedCircuit_nil]
    | cons c u ih =>
      simp only [List.map_cons, localCircuit, ih, hmkLetter c]
      have hsplit : c :: u = [c] ++ u := rfl
      rw [hsplit, reindexedCircuit_append]
  refine ⟨rest, hrest, e, ctx, m.core.word.map mkLetter, rfl, ?_, hCirc, rfl, ?_⟩
  · intro l hl
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hl
    rw [hmkLetter c]
    exact ⟨[(c, true)], by simp [signedCircuit]⟩
  · change partialTraceRight _ = partialTraceRight
      ((FrozenCarrier.nativeOutput m.core m.point).matrix)
    unfold FrozenCarrier.nativeOutput FrozenCarrier.directInput
    rw [hData.direct_none]
    let E_eq : Whole (Qubit × Fin rest) ≃ Whole (Fin m.core.mediatorSize) :=
      Equiv.prodCongr (Equiv.refl Path) e.symm
    have hMat : reindexedCircuit m e m.core.word *
        (m.point.matter.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) *
        (reindexedCircuit m e m.core.word)ᴴ =
        (ProcessEmbedding.circuit m.core.alphabet m.core.word *
          (m.point.matter.matrix ⊗ₖ m.point.mediator.matrix) *
          (ProcessEmbedding.circuit m.core.alphabet m.core.word)ᴴ).submatrix E_eq E_eq := by
      have hKr : m.point.matter.matrix ⊗ₖ (m.point.mediator.reindex e).matrix =
          (m.point.matter.matrix ⊗ₖ m.point.mediator.matrix).submatrix E_eq E_eq := by
        ext ⟨a1, m1⟩ ⟨a2, m2⟩
        simp [Density.reindex, E_eq, Matrix.submatrix_apply]
      rw [hKr]
      change (ProcessEmbedding.circuit m.core.alphabet m.core.word).submatrix E_eq E_eq *
          (m.point.matter.matrix ⊗ₖ m.point.mediator.matrix).submatrix E_eq E_eq *
          ((ProcessEmbedding.circuit m.core.alphabet m.core.word).submatrix E_eq E_eq)ᴴ = _
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rw [hMat]
    ext a1 a2
    simp only [partialTraceRight, Matrix.submatrix_apply, E_eq,
      Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
    exact Equiv.sum_comp e.symm (fun m' =>
      (ProcessEmbedding.circuit m.core.alphabet m.core.word *
        (m.point.matter.matrix ⊗ₖ m.point.mediator.matrix) *
        (ProcessEmbedding.circuit m.core.alphabet m.core.word)ᴴ) (a1, m') (a2, m'))

end QuantumContextAndGroup

/-! ### Section 3: Exact One-Phase Shadow Extraction (`L = D_M ⊕ ℝ H`) & Order-Preserving Collapse -/

section OnePhaseShadowExtraction

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Compressed effect of the identity circuit `1` is the diagonal matrix unit `E_{jj}`. -/
theorem compressedEffect_one {M : Type*} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (hω : Matrix.trace ω = 1) (j : M) :
    compressedEffect ω (1 : CMatrix (Whole M) (Whole M)) j = Matrix.single j j (1 : ℂ) := by
  have hTrans : (1 : CMatrix (Whole M) (Whole M))ᴴ *
      ((1 : CMatrix Path Path) ⊗ₖ diagProj ({j} : Finset M)) *
      (1 : CMatrix (Whole M) (Whole M)) =
      (1 : CMatrix Path Path) ⊗ₖ Matrix.single j j (1 : ℂ) := by
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, diagProj_eq_sum_single,
      Finset.sum_singleton]
  have h := sum_compressedEffect_subset_eq_proj ω hω 1 {j} (Matrix.single j j 1) hTrans
  simpa using h

/-- Every matrix `X ∈ InQuantumShadowKernel ctx.ω.matrix ctx.T` has identically zero diagonal
(direct 2-line consequence of `1 ∈ ctx.G`!). -/
theorem diag_eq_zero_of_inQuantumShadowKernel (ctx : QuantumContext B)
    (X : CMatrix (Qubit × B) (Qubit × B))
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) (j : Qubit × B) :
    X j j = 0 := by
  have h0 := (ctx.hAnn 1 ctx.hG_one X hX).2 j
  rw [compressedEffect_one ctx.ω.matrix ctx.ω.trace_one j] at h0
  have hTr : Matrix.trace (Matrix.single j j (1 : ℂ) * X) = X j j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    · intro r _ hrj
      apply Finset.sum_eq_zero; intro k _
      simp [Ne.symm hrj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  rwa [hTr] at h0

/-- The real shadow subspace `L_actual(T) := span_ℝ ({D_j(T) | j} ∪ {orderProj 0})` inside
`CMatrix (Qubit × B) (Qubit × B)`. -/
def actualShadowSubspace (ctx : QuantumContext B) :
    Submodule ℝ (CMatrix (Qubit × B) (Qubit × B)) :=
  Submodule.span ℝ (Set.range (compressedEffect ctx.ω.matrix ctx.T) ∪ {orderProj (B := B) 0})

/-- The `d`-dimensional diagonal real subspace `D_M := span_ℝ {E_{jj} | j}`. -/
def diagRealSubspace (M : Type*) [DecidableEq M] : Submodule ℝ (CMatrix M M) :=
  Submodule.span ℝ (Set.range fun j : M => Matrix.single j j (1 : ℂ))

/-- Every compressed effect `D_j(T)` sums to `1`. -/
theorem sum_compressedEffect_univ {M : Type*} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (hω : Matrix.trace ω = 1)
    (T : CMatrix (Whole M) (Whole M)) (hT : Tᴴ * T = 1) :
    ∑ j : M, compressedEffect ω T j = 1 := by
  have hDiag : diagProj (Finset.univ : Finset M) = 1 := by
    ext i j; simp [diagProj, Matrix.diagonal_apply, Matrix.one_apply]
  have hTrans : Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ diagProj (Finset.univ : Finset M)) * T =
      (1 : CMatrix Path Path) ⊗ₖ (1 : CMatrix M M) := by
    rw [hDiag, Matrix.one_kronecker_one, Matrix.mul_one, hT]
  exact sum_compressedEffect_subset_eq_proj ω hω T Finset.univ 1 hTrans

/-- **Diagonal B1 Predicate** on `QuantumContext B`: every off-diagonal matrix unit `matUnit i j`
(`i ≠ j`) lies in `InQuantumShadowKernel ctx.ω.matrix ctx.T` (equivalently, every `D_k(T)` is
diagonal, `L_actual(T) = D_M`, `H = 0`). -/
def IsDiagonalB1 (ctx : QuantumContext B) : Prop :=
  ∀ i j : Qubit × B, i ≠ j → InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit i j)

/-- Characterization: `IsDiagonalB1 ctx` holds iff every compressed effect `D_k(T)` is diagonal. -/
theorem isDiagonalB1_iff_effects_diag (ctx : QuantumContext B) :
    IsDiagonalB1 ctx ↔
      ∀ (k i j : Qubit × B), i ≠ j → compressedEffect ctx.ω.matrix ctx.T k i j = 0 := by
  have hTrUnit : ∀ (A : CMatrix (Qubit × B) (Qubit × B)) (i j : Qubit × B),
      Matrix.trace (A * matUnit i j) = A j i := by
    intro A i j
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matUnit]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · intro r _ hrj
      apply Finset.sum_eq_zero; intro k _
      simp [hrj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  constructor
  · intro hB1 k i j hij
    have h0 := (hB1 j i (Ne.symm hij)).1 k
    rwa [hTrUnit] at h0
  · intro hDiag i j hij
    refine ⟨fun k => ?_, fun c => ?_⟩
    · rw [hTrUnit]; exact hDiag k j i (Ne.symm hij)
    · rw [hTrUnit]; simp [orderProj, Ne.symm hij]

/-- Hilbert-Schmidt real inner product `Re(Tr(Aᴴ * B))` on complex matrices. -/
private def hsInner {ι : Type*} [Fintype ι] (A B : CMatrix ι ι) : ℝ :=
  (Matrix.trace (Aᴴ * B)).re

private theorem hsInner_self_eq_zero_iff {ι : Type*} [Fintype ι] (A : CMatrix ι ι) :
    hsInner A A = 0 ↔ A = 0 := by
  have hRe : hsInner A A = ∑ i : ι, ∑ j : ι, Complex.normSq (A j i) := by
    simp only [hsInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [hRe]
  constructor
  · intro h0
    ext j i
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
      Finset.sum_nonneg fun c _ => Complex.normSq_nonneg _).mp h0 i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => Complex.normSq_nonneg _).mp h1 j
      (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp h2
  · intro hA; subst hA; simp

/-- Every real linear functional on `CMatrix M M` vanishing on all generators of `L_actual(T)`
vanishes on `E_{jj}`, hence `diagRealSubspace (Qubit × B) ≤ actualShadowSubspace ctx`! -/
theorem diagRealSubspace_le_actualShadow (ctx : QuantumContext B) :
    diagRealSubspace (Qubit × B) ≤ actualShadowSubspace ctx := by
  let M := Qubit × B
  -- Use Euclidean/Hilbert-Schmidt orthogonal projection in the finite-dimensional real vector space
  -- `Herm(M)` — even simpler, show `E_{jj}` lies in `actualShadowSubspace ctx` by contradiction via
  -- `Submodule.exists_dual_map_eq_bot_of_notMem`!
  rw [diagRealSubspace, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  by_contra hNotMem
  -- Build a real linear functional `φ : CMatrix M M →ₗ[ℝ] ℝ` vanishing on `actualShadowSubspace ctx`
  -- with `φ (E_{jj}) ≠ 0`, then represent `φ(A) = Re(Tr(A * X))` by a Hermitian `X`!
  obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_notMem hNotMem
  -- Riesz representation in `CMatrix M M`: construct Hermitian `X` with `Tr(A * X) = φ A` for all Hermitian `A`!
  let X : CMatrix M M := fun a b =>
    (φ (Matrix.single b a (1 : ℂ) + Matrix.single a b (1 : ℂ)) / 2 : ℝ) -
    Complex.I * (φ (Complex.I • Matrix.single b a (1 : ℂ) - Complex.I • Matrix.single a b (1 : ℂ)) / 2 : ℝ)
  have hXH : X.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext a b
    simp only [X, Matrix.conjTranspose_apply, Complex.star_def, map_sub, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    have h1 : Matrix.single a b (1 : ℂ) + Matrix.single b a (1 : ℂ) =
        Matrix.single b a (1 : ℂ) + Matrix.single a b (1 : ℂ) := add_comm _ _
    rw [h1]
    push_cast
    ring
  have hRiesz : ∀ (A : CMatrix M M), A.IsHermitian → Matrix.trace (A * X) = (φ A : ℂ) := by
    intro A hAH
    have hDecomp : A = ∑ a : M, ∑ b : M,
        (((A a b).re / 2 : ℝ) • (Matrix.single a b (1 : ℂ) + Matrix.single b a (1 : ℂ)) +
         ((A a b).im / 2 : ℝ) • (Complex.I • Matrix.single a b (1 : ℂ) - Complex.I • Matrix.single b a (1 : ℂ))) := by
      ext r c
      simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.single_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
      have hTerm : ∀ a b : M,
          ((A a b).re / 2 : ℂ) * ((if a = r ∧ b = c then 1 else 0) + (if b = r ∧ a = c then 1 else 0)) +
          ((A a b).im / 2 : ℂ) * (Complex.I * (if a = r ∧ b = c then 1 else 0) -
            Complex.I * (if b = r ∧ a = c then 1 else 0)) =
          (if a = r ∧ b = c then ((A a b).re + Complex.I * (A a b).im) / 2 else 0) +
          (if b = r ∧ a = c then ((A a b).re - Complex.I * (A a b).im) / 2 else 0) := by
        intro a b
        have h1 : ∀ (P : Prop) [Decidable P] (z : ℂ), z * (if P then (1 : ℂ) else 0) = if P then z else 0 := by
          intro P _ z; by_cases h : P <;> simp [h]
        calc ((A a b).re / 2 : ℂ) * ((if a = r ∧ b = c then 1 else 0) + (if b = r ∧ a = c then 1 else 0)) +
              ((A a b).im / 2 : ℂ) * (Complex.I * (if a = r ∧ b = c then 1 else 0) -
                Complex.I * (if b = r ∧ a = c then 1 else 0))
            = (((A a b).re + Complex.I * (A a b).im) / 2) * (if a = r ∧ b = c then 1 else 0) +
              (((A a b).re - Complex.I * (A a b).im) / 2) * (if b = r ∧ a = c then 1 else 0) := by ring
          _ = (if a = r ∧ b = c then ((A a b).re + Complex.I * (A a b).im) / 2 else 0) +
              (if b = r ∧ a = c then ((A a b).re - Complex.I * (A a b).im) / 2 else 0) := by
                rw [h1, h1]
      simp_rw [hTerm, Finset.sum_add_distrib]
      have hS1 : (∑ a : M, ∑ b : M, if a = r ∧ b = c then ((A a b).re + Complex.I * (A a b).im) / 2 else 0) =
          A r c / 2 := by
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single c]
          · simp only [and_self, ite_true]
            rw [mul_comm Complex.I, Complex.re_add_im]
          · intro b _ hbc; simp [hbc]
          · intro h; exact (h (Finset.mem_univ c)).elim
        · intro a _ har; apply Finset.sum_eq_zero; intro b _; simp [har]
        · intro h; exact (h (Finset.mem_univ r)).elim
      have hS2 : (∑ a : M, ∑ b : M, if b = r ∧ a = c then ((A a b).re - Complex.I * (A a b).im) / 2 else 0) =
          A r c / 2 := by
        rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single r]
          · have hSym : star (A c r) = A r c := by
              simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hAH.eq r) c
            have hre : (A c r).re = (A r c).re := by
              have := congrArg Complex.re hSym; simpa [Complex.star_def] using this
            have him : -(A c r).im = (A r c).im := by
              have := congrArg Complex.im hSym; simpa [Complex.star_def] using this
            simp only [and_self, ite_true, hre]
            calc (((A r c).re : ℂ) - Complex.I * (A c r).im) / 2
                = (((A r c).re : ℂ) + Complex.I * (-(A c r).im : ℝ)) / 2 := by
                  simp only [Complex.ofReal_neg]; ring
              _ = (((A r c).re : ℂ) + Complex.I * (A r c).im) / 2 := by rw [him]
              _ = A r c / 2 := by rw [mul_comm Complex.I, Complex.re_add_im]
          · intro b _ hbr; simp [hbr]
          · intro h; exact (h (Finset.mem_univ r)).elim
        · intro a _ hac; apply Finset.sum_eq_zero; intro b _; simp [hac]
        · intro h; exact (h (Finset.mem_univ c)).elim
      rw [hS1, hS2]; ring
    have hTrReal : (Matrix.trace (A * X)).im = 0 := by
      have hStar : star (Matrix.trace (A * X)) = Matrix.trace (A * X) := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hXH.eq, hAH.eq,
          Matrix.trace_mul_comm]
      have him := congrArg Complex.im hStar
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    apply Complex.ext
    · rw [Complex.ofReal_re]
      have hPhi : φ A = ∑ a : M, ∑ b : M,
          ((A a b).re * (φ (Matrix.single a b 1 + Matrix.single b a 1) / 2) +
           (A a b).im * (φ (Complex.I • Matrix.single a b 1 - Complex.I • Matrix.single b a 1) / 2)) := by
        conv_lhs => rw [hDecomp]
        simp only [map_sum, map_add, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hPhi]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, X]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, mul_zero, sub_zero, zero_sub]
      ring
    · rw [Complex.ofReal_im, hTrReal]
  -- Show `X ∈ InQuantumShadowKernel ctx.ω.matrix ctx.T`:
  have hOrderHerm : ∀ c : Qubit, (orderProj (B := B) c).IsHermitian := by
    intro c
    rw [Matrix.IsHermitian]
    ext a b
    simp only [Matrix.conjTranspose_apply, orderProj, Matrix.diagonal_apply]
    by_cases hab : b = a
    · subst hab; by_cases hc : b.1 = c <;> simp [hc]
    · simp [hab, Ne.symm hab]
  have hInK : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    refine ⟨fun k => ?_, fun c => ?_⟩
    · rw [hRiesz _ (compressedEffect_isHermitian _ ctx.ω.positive.isHermitian _ k)]
      have hMem : compressedEffect ctx.ω.matrix ctx.T k ∈ actualShadowSubspace ctx :=
        Submodule.subset_span (Or.inl ⟨k, rfl⟩)
      rw [LinearMap.mem_ker.mp (hφ_ker hMem), Complex.ofReal_zero]
    · rw [hRiesz _ (hOrderHerm c)]
      have hMem : orderProj (B := B) c ∈ actualShadowSubspace ctx := by
        fin_cases c
        · exact Submodule.subset_span (Or.inr rfl)
        · have hSum : orderProj (B := B) 0 + orderProj (B := B) 1 = 1 := by
            ext ⟨a1, b1⟩ ⟨a2, b2⟩
            simp only [Matrix.add_apply, orderProj, Matrix.diagonal_apply, Matrix.one_apply]
            by_cases h1 : (a1, b1) = (a2, b2)
            · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; fin_cases a1 <;> simp
            · simp [h1]
          have h1Mem : (1 : CMatrix (Qubit × B) (Qubit × B)) ∈ actualShadowSubspace ctx := by
            rw [← sum_compressedEffect_univ ctx.ω.matrix ctx.ω.trace_one ctx.T (ctx.hG_unit _ ctx.hT_mem).1]
            exact Submodule.sum_mem _ fun k _ => Submodule.subset_span (Or.inl ⟨k, rfl⟩)
          have h0Mem : orderProj (B := B) 0 ∈ actualShadowSubspace ctx :=
            Submodule.subset_span (Or.inr rfl)
          have hEq : orderProj (B := B) 1 = 1 - orderProj (B := B) 0 := eq_sub_of_add_eq' hSum
          change orderProj (B := B) 1 ∈ actualShadowSubspace ctx
          rw [hEq]
          exact Submodule.sub_mem _ h1Mem h0Mem
      rw [LinearMap.mem_ker.mp (hφ_ker hMem), Complex.ofReal_zero]
  -- By `diag_eq_zero_of_inQuantumShadowKernel`, `X j j = 0`, contradicting `φ(E_{jj}) ≠ 0`!
  have hXjj : X j j = 0 := diag_eq_zero_of_inQuantumShadowKernel ctx X hInK j
  have hSingleH : (Matrix.single j j (1 : ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
    by_cases h1 : j = b ∧ j = a <;> simp_all [and_comm]
  have hTrE : Matrix.trace (Matrix.single j j (1 : ℂ) * X) = X j j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    · intro r _ hrj
      apply Finset.sum_eq_zero; intro k _; simp [Ne.symm hrj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hPhi0 : (φ (Matrix.single j j (1 : ℂ)) : ℂ) = 0 := by
    rw [← hRiesz _ hSingleH, hTrE, hXjj]
  exact hφ_ne (Complex.ofReal_eq_zero.mp hPhi0)

/-- The `d` diagonal matrix units `E_{jj}` are linearly independent over `ℝ`. -/
theorem diagUnits_linearIndependent_fintype (M : Type*) [Fintype M] [DecidableEq M] :
    LinearIndependent ℝ (fun j : M => Matrix.single j j (1 : ℂ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hi := congrFun (congrFun hg i) i
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.zero_apply,
    Complex.real_smul] at hi
  rw [Finset.sum_eq_single i] at hi
  · simp only [and_self, ite_true, mul_one, Complex.ofReal_eq_zero] at hi
    exact hi
  · intro j _ hji; simp [hji]
  · intro h; exact (h (Finset.mem_univ i)).elim

/-- Fast, timeout-free upper bound `finrank ℝ (Submodule.span ℝ (Set.range f)) ≤ Fintype.card ι`. -/
private theorem finrank_span_range_le_card {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V] (f : ι → V) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range f)) ≤ Fintype.card ι := by
  rw [← Fintype.range_linearCombination ℝ f]
  calc Module.finrank ℝ (LinearMap.range (Fintype.linearCombination ℝ f))
      ≤ Module.finrank ℝ (ι → ℝ) := LinearMap.finrank_range_le _
    _ = Fintype.card ι := Module.finrank_fintype_fun_eq_card ℝ

/-- `finrank ℝ (diagRealSubspace M) = Fintype.card M`. -/
theorem finrank_diagRealSubspace (M : Type*) [Fintype M] [DecidableEq M] :
    Module.finrank ℝ (diagRealSubspace M) = Fintype.card M := by
  let b := Module.Basis.span (diagUnits_linearIndependent_fintype M)
  rw [diagRealSubspace, Module.finrank_eq_card_basis b]

/-- **Order-Preserving B2 → B1 Collapse (Wired to `QuantumContext`):**
Whenever the terminal circuit `ctx.T` transports `orderProj 0` onto a subset `S` of physical output
labels (`Tᴴ (1 ⊗ diagProj S) T = 1 ⊗ orderProj 0`), `ctx` MUST satisfy `IsDiagonalB1 ctx`! -/
theorem orderPreserving_implies_diagonalB1 (ctx : QuantumContext B)
    (S : Finset (Qubit × B))
    (hTrans : ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ diagProj S) * ctx.T =
      (1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 0) :
    IsDiagonalB1 ctx := by
  have hCol := (theorem_orderPreserving_B2_to_B1_collapse ctx.ω.matrix ctx.ω.trace_one
    ctx.T S (orderProj (B := B) 0) hTrans).2
  have hLe : diagRealSubspace (Qubit × B) ≤ actualShadowSubspace ctx :=
    diagRealSubspace_le_actualShadow ctx
  have hRankLe : Module.finrank ℝ (actualShadowSubspace ctx) ≤ Fintype.card (Qubit × B) := by
    rw [actualShadowSubspace, hCol]
    exact finrank_span_range_le_card (compressedEffect ctx.ω.matrix ctx.T)
  have hRankEq : Module.finrank ℝ (diagRealSubspace (Qubit × B)) =
      Module.finrank ℝ (actualShadowSubspace ctx) :=
    le_antisymm (Submodule.finrank_mono hLe) (by rw [finrank_diagRealSubspace]; exact hRankLe)
  have hSubEq : diagRealSubspace (Qubit × B) = actualShadowSubspace ctx :=
    Submodule.eq_of_le_of_finrank_eq hLe hRankEq
  rw [isDiagonalB1_iff_effects_diag]
  intro k i j hij
  have hkMem : compressedEffect ctx.ω.matrix ctx.T k ∈ diagRealSubspace (Qubit × B) := by
    rw [hSubEq]
    exact Submodule.subset_span (Or.inl ⟨k, rfl⟩)
  -- Every matrix in `diagRealSubspace` has zero off-diagonal entries:
  have hDiagZero : ∀ A ∈ diagRealSubspace (Qubit × B), A i j = 0 := by
    intro A hA
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨r, rfl⟩
      simp only [Matrix.single_apply]
      by_cases hri : r = i
      · subst hri; simp [hij]
      · simp [hri]
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro c x _ hx; simp [hx]
  exact hDiagZero _ hkMem

/-- **Exact One-Phase Shadow Dichotomy (`Diagonal B1` vs `Strict B2` with `L = D_M ⊕ ℝ H` & `NAT-1`):**
For EVERY `QuantumContext B`, either:
1. **Diagonal B1:** `IsDiagonalB1 ctx` (`L_actual(T) = D_M`, `H = 0`), OR
2. **Strict B2:** there exists a nonzero off-diagonal Hermitian matrix `H = Hᴴ` (`∀ i, H i i = 0`,
   `H ≠ 0`) such that:
   - `actualShadowSubspace ctx = diagRealSubspace (Qubit × B) ⊔ Submodule.span ℝ {H}`,
   - `InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔ (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0`,
   - **Literal `NAT-1`:** the `d + 1` generators `{D_j(T)}_{j} ∪ {orderProj 0}` are linearly
     independent over `ℝ` (in particular, `{D_j(T)}` has rank `d` and `orderProj 0 ∉ span {D_j(T)}`). -/
theorem quantum_shadow_dichotomy (ctx : QuantumContext B) :
    IsDiagonalB1 ctx ∨
    ∃ H : CMatrix (Qubit × B) (Qubit × B),
      H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
      actualShadowSubspace ctx = diagRealSubspace (Qubit × B) ⊔ Submodule.span ℝ {H} ∧
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0) ∧
      LinearIndependent ℝ (Option.elim' (orderProj (B := B) 0) (compressedEffect ctx.ω.matrix ctx.T)) := by
  by_cases hB1 : IsDiagonalB1 ctx
  · exact Or.inl hB1
  · right
    have hLe : diagRealSubspace (Qubit × B) ≤ actualShadowSubspace ctx :=
      diagRealSubspace_le_actualShadow ctx
    -- Since `¬ IsDiagonalB1 ctx`, some `D_{k0}(T)` has a nonzero off-diagonal entry, hence `D_{k0}(T) ∉ diagRealSubspace`.
    have hNotEq : diagRealSubspace (Qubit × B) ≠ actualShadowSubspace ctx := by
      intro hEq
      apply hB1
      rw [isDiagonalB1_iff_effects_diag]
      intro k i j hij
      have hkMem : compressedEffect ctx.ω.matrix ctx.T k ∈ diagRealSubspace (Qubit × B) := by
        rw [hEq]; exact Submodule.subset_span (Or.inl ⟨k, rfl⟩)
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hkMem
      · rintro _ ⟨r, rfl⟩
        simp only [Matrix.single_apply]
        by_cases hri : r = i
        · subst hri; simp [hij]
        · simp [hri]
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro c x _ hx; simp [hx]
    have hLt : diagRealSubspace (Qubit × B) < actualShadowSubspace ctx :=
      lt_of_le_of_ne hLe hNotEq
    -- Dimension upper bound: `actualShadowSubspace ctx` is spanned by `d + 1` generators!
    let gen : Option (Qubit × B) → CMatrix (Qubit × B) (Qubit × B) :=
      Option.elim' (orderProj (B := B) 0) (compressedEffect ctx.ω.matrix ctx.T)
    have hSpanGen : actualShadowSubspace ctx = Submodule.span ℝ (Set.range gen) := by
      rw [actualShadowSubspace]
      congr 1
      ext A
      simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, gen]
      constructor
      · rintro (⟨k, rfl⟩ | rfl)
        · exact ⟨some k, rfl⟩
        · exact ⟨none, rfl⟩
      · rintro ⟨o, rfl⟩
        cases o with
        | none => exact Or.inr rfl
        | some k => exact Or.inl ⟨k, rfl⟩
    have hRankLe : Module.finrank ℝ (actualShadowSubspace ctx) ≤ Fintype.card (Qubit × B) + 1 := by
      rw [hSpanGen]
      have h1 := finrank_span_range_le_card gen
      simpa [Fintype.card_option] using h1
    have hRankGt : Fintype.card (Qubit × B) < Module.finrank ℝ (actualShadowSubspace ctx) := by
      rw [← finrank_diagRealSubspace (Qubit × B)]
      exact Submodule.finrank_lt_finrank_of_lt hLt
    have hRankEq : Module.finrank ℝ (actualShadowSubspace ctx) = Fintype.card (Qubit × B) + 1 := by
      omega
    -- Linear independence of `gen` (Literal `NAT-1`!)
    have hLinInd : LinearIndependent ℝ gen := by
      rw [linearIndependent_iff_card_eq_finrank_span]
      simp only [Set.finrank]
      rw [← hSpanGen, hRankEq, Fintype.card_option]
    -- Pick a generator `D_{k0}(T)` with nonzero off-diagonal and strip its diagonal to form `H`!
    rw [isDiagonalB1_iff_effects_diag] at hB1
    push_neg at hB1
    obtain ⟨k0, i0, j0, hij0, hne0⟩ := hB1
    let D0 := compressedEffect ctx.ω.matrix ctx.T k0
    let diagD0 : CMatrix (Qubit × B) (Qubit × B) :=
      ∑ r : Qubit × B, ((D0 r r).re : ℝ) • Matrix.single r r (1 : ℂ)
    let H : CMatrix (Qubit × B) (Qubit × B) := D0 - diagD0
    have hD0H : D0.IsHermitian := compressedEffect_isHermitian _ ctx.ω.positive.isHermitian _ k0
    have hDiagD0_entry : ∀ a b : Qubit × B, diagD0 a b = if a = b then D0 a a else 0 := by
      intro a b
      simp only [diagD0, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, Complex.real_smul]
      by_cases hab : a = b
      · subst hab
        rw [Finset.sum_eq_single a]
        · simp only [and_self, ite_true, mul_one]
          have hSelf : star (D0 a a) = D0 a a := by
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hD0H.eq a) a
          have him : (D0 a a).im = 0 := by
            have := congrArg Complex.im hSelf; simp only [Complex.star_def, Complex.conj_im] at this; linarith
          exact Complex.ext (by simp) (by simp [him])
        · intro r _ hra; simp [hra]
        · intro h; exact (h (Finset.mem_univ a)).elim
      · simp only [hab, ite_false]
        apply Finset.sum_eq_zero; intro r _
        by_cases hra : r = a
        · subst hra; simp [hab]
        · simp [hra]
    have hHH : H.IsHermitian := by
      rw [Matrix.IsHermitian]
      ext a b
      simp only [H, Matrix.conjTranspose_apply, Matrix.sub_apply, star_sub, hDiagD0_entry]
      have hD : star (D0 b a) = D0 a b := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hD0H.eq a) b
      rw [hD]
      by_cases hab : a = b
      · subst hab
        have hD' : star (D0 a a) = D0 a a := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hD0H.eq a) a
        simp [hD']
      · simp [hab, Ne.symm hab]
    have hHdiag : ∀ i, H i i = 0 := by
      intro i; simp [H, hDiagD0_entry]
    have hHne : H ≠ 0 := by
      intro h0
      have h := congrFun (congrFun h0 i0) j0
      simp [H, hDiagD0_entry, hij0] at h
      exact hne0 h
    have hDiagMem : diagD0 ∈ diagRealSubspace (Qubit × B) :=
      Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    have hHMem : H ∈ actualShadowSubspace ctx :=
      Submodule.sub_mem _ (Submodule.subset_span (Or.inl ⟨k0, rfl⟩)) (hLe hDiagMem)
    have hHNotDiag : H ∉ diagRealSubspace (Qubit × B) := by
      intro hMem
      have h0 : H i0 j0 = 0 := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hMem
        · rintro _ ⟨r, rfl⟩
          simp only [Matrix.single_apply]
          by_cases hri : r = i0
          · subst hri; simp [hij0]
          · simp [hri]
        · simp
        · intro x y _ _ hx hy; simp [hx, hy]
        · intro c x _ hx; simp [hx]
      simp [H, hDiagD0_entry, hij0] at h0
      exact hne0 h0
    have hSupLe : diagRealSubspace (Qubit × B) ⊔ Submodule.span ℝ {H} ≤ actualShadowSubspace ctx :=
      sup_le hLe (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hHMem))
    have hSupGt : diagRealSubspace (Qubit × B) < diagRealSubspace (Qubit × B) ⊔ Submodule.span ℝ {H} := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro hEq
      apply hHNotDiag
      rw [hEq]
      exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    have hSupRank :
        Module.finrank ℝ ↥(diagRealSubspace (Qubit × B) ⊔ Submodule.span ℝ {H}) =
        Module.finrank ℝ (actualShadowSubspace ctx) := by
      have h1 : Fintype.card (Qubit × B) <
          Module.finrank ℝ ↥(diagRealSubspace (Qubit × B) ⊔ Submodule.span ℝ {H}) := by
        rw [← finrank_diagRealSubspace (Qubit × B)]
        exact Submodule.finrank_lt_finrank_of_lt hSupGt
      have h2 := Submodule.finrank_mono hSupLe
      omega
    have hSubEq : actualShadowSubspace ctx = diagRealSubspace (Qubit × B) ⊔ Submodule.span ℝ {H} :=
      (Submodule.eq_of_le_of_finrank_eq hSupLe hSupRank).symm
    refine ⟨H, hHH, hHdiag, hHne, hSubEq, ?_, hLinInd⟩
    intro X
    have hTrDiag : ∀ (i : Qubit × B), Matrix.trace (Matrix.single i i (1 : ℂ) * X) = X i i := by
      intro i
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [Ne.symm hki]
        · intro h; exact (h (Finset.mem_univ i)).elim
      · intro r _ hri
        apply Finset.sum_eq_zero; intro k _; simp [Ne.symm hri]
      · intro h; exact (h (Finset.mem_univ i)).elim
    constructor
    · intro hIn
      refine ⟨fun i => diag_eq_zero_of_inQuantumShadowKernel ctx X hIn i, ?_⟩
      have hTrD0 : Matrix.trace (D0 * X) = 0 := hIn.1 k0
      have hTrDiagD0 : Matrix.trace (diagD0 * X) = 0 := by
        simp only [diagD0, Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul,
          hTrDiag]
        exact Finset.sum_eq_zero fun r _ => by rw [diag_eq_zero_of_inQuantumShadowKernel ctx X hIn r, smul_zero]
      simp only [H, Matrix.sub_mul, Matrix.trace_sub, hTrD0, hTrDiagD0, sub_zero]
    · rintro ⟨hDiag0, hTrH0⟩
      -- Any `A ∈ actualShadowSubspace ctx = diagRealSubspace ⊔ ℝ H` satisfies `Tr(A * X) = 0`!
      have hTrAll : ∀ A ∈ actualShadowSubspace ctx, Matrix.trace (A * X) = 0 := by
        intro A hA
        rw [hSubEq] at hA
        obtain ⟨A1, hA1, A2, hA2, rfl⟩ := Submodule.mem_sup.mp hA
        rw [Matrix.add_mul, Matrix.trace_add]
        have h1 : Matrix.trace (A1 * X) = 0 := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hA1
          · rintro _ ⟨i, rfl⟩; rw [hTrDiag, hDiag0 i]
          · simp
          · intro x y _ _ hx hy; rw [Matrix.add_mul, Matrix.trace_add, hx, hy, add_zero]
          · intro c x _ hx; rw [Matrix.smul_mul, Matrix.trace_smul, hx, smul_zero]
        have h2 : Matrix.trace (A2 * X) = 0 := by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hA2
          rw [Matrix.smul_mul, Matrix.trace_smul, hTrH0, smul_zero]
        rw [h1, h2, add_zero]
      refine ⟨fun k => hTrAll _ (Submodule.subset_span (Or.inl ⟨k, rfl⟩)), fun c => ?_⟩
      -- `orderProj c` is diagonal, so `Tr(orderProj c * X) = 0` directly from `hDiag0`!
      rw [trace_orderProj_mul]
      exact Finset.sum_eq_zero fun s _ => hDiag0 (c, s)

end OnePhaseShadowExtraction

/-! ### Section 4: Universal Separability & PPT Barriers (Theorem 11A & Corollary 11A.1) -/

section UniversalSeparabilityBarriers

/-- A joint state `R` on `Whole M = (Qubit × Qubit) × M` is classical on site `A` (`Z_A`-diagonal):
`R = |0⟩⟨0|_A ⊗ Σ_0^{BM} + |1⟩⟨1|_A ⊗ Σ_1^{BM}` with `R.PosSemidef`. -/
def IsClassicalOnA {M : Type*} [Fintype M] (R : CMatrix (Whole M) (Whole M)) : Prop :=
  R.PosSemidef ∧
  ∀ (a1 a2 b1 b2 : Qubit) (m1 m2 : M), a1 ≠ a2 → R ((a1, b1), m1) ((a2, b2), m2) = 0

/-- An `A`-site local gate `g` on `Qubit × M` preserves the `Z_A` classical sector (possibly up to
a bit-flip `π : Qubit ≃ Qubit`, i.e., `g = |π 0⟩⟨0| ⊗ U_0 + |π 1⟩⟨1| ⊗ U_1`). -/
def PreservesZOnA {M : Type*} (g : CMatrix (Qubit × M) (Qubit × M)) : Prop :=
  ∃ π : Qubit ≃ Qubit, ∀ (a1 a2 : Qubit) (m1 m2 : M), a1 ≠ π a2 → g (a1, m1) (a2, m2) = 0

/-- `localLiftA g` preserves `IsClassicalOnA` whenever `PreservesZOnA g`. -/
theorem isClassicalOnA_conj_localLiftA {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (hg : PreservesZOnA g)
    (R : CMatrix (Whole M) (Whole M)) (hR : IsClassicalOnA R) :
    IsClassicalOnA (localLiftA g * R * (localLiftA g)ᴴ) := by
  obtain ⟨π, hπ⟩ := hg
  refine ⟨hR.1.mul_mul_conjTranspose_same (localLiftA g), ?_⟩
  intro a1 a2 b1 b2 m1 m2 ha12
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply Finset.sum_eq_zero; intro x _
  rw [Finset.sum_mul]
  apply Finset.sum_eq_zero; intro y _
  rcases x with ⟨⟨xa, xb⟩, xm⟩
  rcases y with ⟨⟨ya, yb⟩, ym⟩
  by_cases hy : a1 = π ya
  · by_cases hx : a2 = π xa
    · have hyx : ya ≠ xa := fun h => ha12 (by rw [hy, hx, h])
      rw [hR.2 ya xa yb xb ym xm hyx, mul_zero, zero_mul]
    · have hgx : localLiftA g ((a2, b2), m2) ((xa, xb), xm) = 0 := by
        rw [localLiftA_apply, hπ a2 xa m2 xm hx, mul_zero]
      rw [hgx, star_zero, mul_zero]
  · have hgy : localLiftA g ((a1, b1), m1) ((ya, yb), ym) = 0 := by
      rw [localLiftA_apply, hπ a1 ya m1 ym hy, mul_zero]
    rw [hgy, zero_mul, zero_mul]

/-- **Every** arbitrary `B`-site gate `localLiftB h` preserves `IsClassicalOnA` unconditionally! -/
theorem isClassicalOnA_conj_localLiftB {M : Type*} [Fintype M] [DecidableEq M]
    (h : CMatrix (Qubit × M) (Qubit × M))
    (R : CMatrix (Whole M) (Whole M)) (hR : IsClassicalOnA R) :
    IsClassicalOnA (localLiftB h * R * (localLiftB h)ᴴ) := by
  refine ⟨hR.1.mul_mul_conjTranspose_same (localLiftB h), ?_⟩
  intro a1 a2 b1 b2 m1 m2 ha12
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply Finset.sum_eq_zero; intro x _
  rw [Finset.sum_mul]
  apply Finset.sum_eq_zero; intro y _
  rcases x with ⟨⟨xa, xb⟩, xm⟩
  rcases y with ⟨⟨ya, yb⟩, ym⟩
  by_cases hy : a1 = ya
  · by_cases hx : a2 = xa
    · have hyx : ya ≠ xa := fun hEq => ha12 (by rw [hy, hx, hEq])
      rw [hR.2 ya xa yb xb ym xm hyx, mul_zero, zero_mul]
    · have hhx : localLiftB h ((a2, b2), m2) ((xa, xb), xm) = 0 := by
        rw [localLiftB_apply, if_neg hx, zero_mul]
      rw [hhx, star_zero, mul_zero]
  · have hhy : localLiftB h ((a1, b1), m1) ((ya, yb), ym) = 0 := by
      rw [localLiftB_apply, if_neg hy, zero_mul]
    rw [hhy, zero_mul, zero_mul]

/-- Tracing out `M` from any `IsClassicalOnA` joint state yields a classical-quantum separable
`IsPSDProductSum` two-qubit state `|0⟩⟨0|_A ⊗ σ_0 + |1⟩⟨1|_A ⊗ σ_1` (hence PPT!). -/
theorem isPSDProductSum_partialTraceRight_of_isClassicalOnA {M : Type*} [Fintype M] [DecidableEq M]
    (R : CMatrix (Whole M) (Whole M)) (hR : IsClassicalOnA R) :
    IsPSDProductSum (partialTraceRight R) := by
  let P : Qubit → CMatrix Qubit Qubit := fun a => Matrix.single a a (1 : ℂ)
  let σ : Qubit → CMatrix Qubit Qubit := fun a b1 b2 => ∑ m : M, R ((a, b1), m) ((a, b2), m)
  have hP_psd : ∀ a : Qubit, (P a).PosSemidef := by
    intro a
    have hEq : P a = Matrix.vecMulVec (fun x : Qubit => if x = a then (1 : ℂ) else 0)
        (star (fun x : Qubit => if x = a then (1 : ℂ) else 0)) := by
      ext x y
      simp only [P, Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply]
      by_cases hx : x = a <;> by_cases hy : y = a <;> simp_all [eq_comm]
    rw [hEq]
    exact Matrix.posSemidef_vecMulVec_self_star _
  have hσ_psd : ∀ a : Qubit, (σ a).PosSemidef := by
    intro a
    let S : M → CMatrix Qubit Qubit := fun m b1 b2 => R ((a, b1), m) ((a, b2), m)
    have hSlice : ∀ m : M, (S m).PosSemidef := by
      intro m
      let E : CMatrix (Whole M) Qubit := fun x b => if x = ((a, b), m) then 1 else 0
      have hSub : S m = Eᴴ * R * E := by
        ext b1 b2
        simp only [S, Matrix.mul_apply, Matrix.conjTranspose_apply, E]
        rw [Finset.sum_eq_single ((a, b2), m)]
        · rw [Finset.sum_eq_single ((a, b1), m)]
          · simp
          · intro x _ hx; simp [hx]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro y _ hy; simp [hy]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hSub]
      exact hR.1.conjTranspose_mul_mul_same E
    have hEq : σ a = ∑ m : M, S m := by
      ext b1 b2; simp [σ, S, Matrix.sum_apply]
    rw [hEq]
    exact Finset.sum_induction S Matrix.PosSemidef (fun _ _ ha hb => ha.add hb)
      Matrix.PosSemidef.zero (fun m _ => hSlice m)
  have hDecomp : partialTraceRight R = P 0 ⊗ₖ σ 0 + P 1 ⊗ₖ σ 1 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [partialTraceRight, Matrix.add_apply, Matrix.kroneckerMap_apply, P, σ,
      Matrix.single_apply]
    by_cases ha : a1 = a2
    · subst ha; fin_cases a1 <;> simp
    · have h0 : ¬ ((0 : Qubit) = a1 ∧ (0 : Qubit) = a2) := fun h => ha (h.1.symm.trans h.2)
      have h1 : ¬ ((1 : Qubit) = a1 ∧ (1 : Qubit) = a2) := fun h => ha (h.1.symm.trans h.2)
      simp only [h0, h1, ite_false, zero_mul, add_zero]
      exact Finset.sum_eq_zero fun m _ => hR.2 a1 a2 b1 b2 m m ha
  rw [hDecomp]
  exact isPSDProductSum_add (isPSDProductSum_single (hP_psd 0) (hσ_psd 0))
    (isPSDProductSum_single (hP_psd 1) (hσ_psd 1))

/-- **Theorem 11A (3-Line Universal One-Site `Z`-Invariance Separability Barrier):**
If the initial separable state `ω` is `Z_A`-diagonal (`∀ a1 ≠ a2, ω (a1, b1) (a2, b2) = 0`), and
EVERY `siteA g` letter in `word` satisfies `PreservesZOnA g` (while ALL `siteB h` letters are
**completely arbitrary**!), then for EVERY PSD mediator input `ρM`, the terminal marginal
`Tr_M(W (ω ⊗ ρM) Wᴴ)` is `IsPSDProductSum` (hence PPT, negativity = 0)! -/
theorem oneSite_Z_invariance_sep {B : Type} [Fintype B] [DecidableEq B]
    (ω : CMatrix Path Path) (hω : ω.PosSemidef)
    (hωZ : ∀ (a1 a2 b1 b2 : Qubit), a1 ≠ a2 → ω (a1, b1) (a2, b2) = 0)
    (word : List (LocalLetter B))
    (hPresA : ∀ g, LocalLetter.siteA g ∈ word → PreservesZOnA g)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    IsPSDProductSum (partialTraceRight (localCircuit word * (ω ⊗ₖ ρM) * (localCircuit word)ᴴ)) := by
  have hStep : ∀ (w : List (LocalLetter B)),
      (∀ g, LocalLetter.siteA g ∈ w → PreservesZOnA g) →
      IsClassicalOnA (localCircuit w * (ω ⊗ₖ ρM) * (localCircuit w)ᴴ) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro _
      simp only [localCircuit, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
      refine ⟨hω.kronecker hρM, ?_⟩
      intro a1 a2 b1 b2 m1 m2 ha
      simp only [Matrix.kroneckerMap_apply, hωZ a1 a2 b1 b2 ha, zero_mul]
    | append_singleton pre l ih =>
      intro hA
      have hPre : IsClassicalOnA (localCircuit pre * (ω ⊗ₖ ρM) * (localCircuit pre)ᴴ) :=
        ih fun g hg => hA g (List.mem_append_left [l] hg)
      have hLC : localCircuit (pre ++ [l]) = l.toMatrix * localCircuit pre := by
        rw [localCircuit_append]; simp [localCircuit]
      have hAssoc : localCircuit (pre ++ [l]) * (ω ⊗ₖ ρM) * (localCircuit (pre ++ [l]))ᴴ =
          l.toMatrix * (localCircuit pre * (ω ⊗ₖ ρM) * (localCircuit pre)ᴴ) * l.toMatrixᴴ := by
        rw [hLC]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hAssoc]
      cases l with
      | siteA g =>
        exact isClassicalOnA_conj_localLiftA g (hA g (List.mem_append_right pre (List.mem_singleton_self _))) _ hPre
      | siteB h =>
        exact isClassicalOnA_conj_localLiftB h _ hPre
  exact isPSDProductSum_partialTraceRight_of_isClassicalOnA _ (hStep word hPresA)

/-- Direct PPT corollary of `oneSite_Z_invariance_sep` (Theorem 11A). -/
theorem oneSite_Z_invariance_ppt {B : Type} [Fintype B] [DecidableEq B]
    (ω : CMatrix Path Path) (hω : ω.PosSemidef)
    (hωZ : ∀ (a1 a2 b1 b2 : Qubit), a1 ≠ a2 → ω (a1, b1) (a2, b2) = 0)
    (word : List (LocalLetter B))
    (hPresA : ∀ g, LocalLetter.siteA g ∈ word → PreservesZOnA g)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ω ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef :=
  isPSDProductSum_ppt (oneSite_Z_invariance_sep ω hω hωZ word hPresA ρM hρM)

/-- Site-`B` mirror of Theorem 11A (`oneSite_Z_invariance_B_sep`). -/
theorem oneSite_Z_invariance_B_sep {B : Type} [Fintype B] [DecidableEq B]
    (ω : CMatrix Path Path) (hω : ω.PosSemidef)
    (hωZ : ∀ (a1 a2 b1 b2 : Qubit), b1 ≠ b2 → ω (a1, b1) (a2, b2) = 0)
    (word : List (LocalLetter B))
    (hPresB : ∀ h, LocalLetter.siteB h ∈ word → PreservesZOnA h)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    IsPSDProductSum (partialTraceRight (localCircuit word * (ω ⊗ₖ ρM) * (localCircuit word)ᴴ)) := by
  let ω' : CMatrix Path Path := swapPathMatrix ω
  have hω' : ω'.PosSemidef := hω.submatrix (Equiv.prodComm Qubit Qubit)
  have hωZ' : ∀ (a1 a2 b1 b2 : Qubit), a1 ≠ a2 → ω' (a1, b1) (a2, b2) = 0 := by
    intro a1 a2 b1 b2 ha
    exact hωZ b1 b2 a1 a2 ha
  let word' : List (LocalLetter B) := word.map LocalLetter.swap
  have hPresA' : ∀ g, LocalLetter.siteA g ∈ word' → PreservesZOnA g := by
    intro g hg
    obtain ⟨l, hl, hlg⟩ := List.mem_map.mp hg
    cases l with
    | siteA _ => simp [LocalLetter.swap] at hlg
    | siteB h =>
      simp [LocalLetter.swap] at hlg
      subst hlg
      exact hPresB h hl
  have hSep' := oneSite_Z_invariance_sep ω' hω' hωZ' word' hPresA' ρM hρM
  have hSwapOut : partialTraceRight (localCircuit word * (ω ⊗ₖ ρM) * (localCircuit word)ᴴ) =
      swapPathMatrix (partialTraceRight (localCircuit word' * (ω' ⊗ₖ ρM) * (localCircuit word')ᴴ)) := by
    have hCirc : localCircuit word' = swapWholeMatrix (localCircuit word) := (localCircuit_swap word).symm
    rw [hCirc]
    have hKr : ω' ⊗ₖ ρM = swapWholeMatrix (ω ⊗ₖ ρM) := rfl
    have hInner : swapWholeMatrix (localCircuit word) * (ω' ⊗ₖ ρM) * (swapWholeMatrix (localCircuit word))ᴴ =
        swapWholeMatrix (localCircuit word * (ω ⊗ₖ ρM) * (localCircuit word)ᴴ) := by
      rw [hKr, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, ← swapWholeMatrix_mul]
    rw [hInner]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [partialTraceRight, swapPathMatrix, swapWholeMatrix, swapWholeEquiv]
  rw [hSwapOut]
  exact isPSDProductSum_swap hSep'

/-- **Corollary 11A.1 (Dual-Axis Abelian-Control X-State PPT Barrier):**
For any real `c` with `|c| ≤ 1`, let `ω_X(c) := (1/4)(I_4 + c • (X_A ⊗ X_B))` (in the controlled
`AB`-eigenbasis, diagonal entries `1/4` and anti-diagonal flip entries `c/4`). For ANY
`AB`-controlled unitary `W` (`W ((a1, b1), m1) ((a2, b2), m2) = if a1 = a2 ∧ b1 = b2 then V a1 b1 m1 m2 else 0`
with each `V a b` unitary on `M`) and ANY mediator density `ρM`, the output
`R_AB = partialTraceRight (W * (ω_X(c) ⊗ ρM) * Wᴴ)` is PPT (`(Classification.partialTranspose R_AB).PosSemidef`)! -/
theorem dualAxis_abelian_xstate_ppt {M : Type*} [Fintype M] [DecidableEq M]
    (c : ℝ) (hc : |c| ≤ 1)
    (V : Qubit → Qubit → CMatrix M M) (hV : ∀ a b, (V a b)ᴴ * V a b = 1)
    (ρM : Density M) :
    let ω : CMatrix Path Path := fun p q =>
      if p = q then (1 / 4 : ℂ)
      else if p.1 ≠ q.1 ∧ p.2 ≠ q.2 then ((c / 4 : ℝ) : ℂ)
      else 0
    let W : CMatrix (Whole M) (Whole M) := fun x y =>
      if x.1 = y.1 then V x.1.1 x.1.2 x.2 y.2 else 0
    (Classification.partialTranspose (partialTraceRight (W * (ω ⊗ₖ ρM.matrix) * Wᴴ))).PosSemidef := by
  intro ω W
  let R := partialTraceRight (W * (ω ⊗ₖ ρM.matrix) * Wᴴ)
  -- Helper: compute `R p q = ω p q * Tr(V p.1 p.2 * ρM * (V q.1 q.2)ᴴ)`!
  have hR_eval : ∀ p q : Path,
      R p q = ω p q * Matrix.trace (V p.1 p.2 * ρM.matrix * (V q.1 q.2)ᴴ) := by
    intro p q
    simp only [R, partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.trace, Matrix.diag_apply, W]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single q]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m2 _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single p]
      · simp only [ite_true, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m1 _ => by ring
      · intro p' _ hp'
        apply Finset.sum_eq_zero; intro m1 _
        simp [Ne.symm hp']
      · intro h; exact (h (Finset.mem_univ p)).elim
    · intro q' _ hq'
      apply Finset.sum_eq_zero; intro m2 _
      simp [Ne.symm hq']
    · intro h; exact (h (Finset.mem_univ q)).elim
  -- Helper Cauchy-Schwarz trace bound: `‖Tr(U₁ * ρM * U₂ᴴ)‖ ≤ 1` for unitaries `U₁, U₂` and density `ρM`!
  have hTrBound : ∀ (U₁ U₂ : CMatrix M M), U₁ᴴ * U₁ = 1 → U₂ᴴ * U₂ = 1 →
      ‖Matrix.trace (U₁ * ρM.matrix * U₂ᴴ)‖ ≤ 1 := by
    intro U₁ U₂ hU1 hU2
    let hρH := ρM.positive.isHermitian
    let Q : CMatrix M M := (hρH.eigenvectorUnitary : CMatrix M M)
    have hspec : ρM.matrix = Q * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) * Qᴴ := by
      simpa only [Q, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hρH.spectral_theorem
    have hTrEq : Matrix.trace (U₁ * ρM.matrix * U₂ᴴ) =
        ∑ i : M, (hρH.eigenvalues i : ℂ) * ((U₂ * Q)ᴴ * (U₁ * Q)) i i := by
      conv_lhs => rw [hspec]
      have h1 : U₁ * (Q * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) * Qᴴ) * U₂ᴴ =
          (U₁ * Q * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ))) * (U₂ * Q)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm]
      have h2 : (U₂ * Q)ᴴ * (U₁ * Q * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ))) =
          ((U₂ * Q)ᴴ * (U₁ * Q)) * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) := by
        simp only [Matrix.mul_assoc]
      rw [h2]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hQQ : Qᴴ * Q = 1 := by
      simpa [Q, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hρH.eigenvectorUnitary
    have hEntryLe : ∀ i : M, ‖((U₂ * Q)ᴴ * (U₁ * Q)) i i‖ ≤ 1 := by
      intro i
      let v : M → ℂ := fun m => (U₂ * Q) m i
      let w : M → ℂ := fun m => (U₁ * Q) m i
      have hv : ∑ m : M, ‖v m‖ ^ 2 = 1 := by
        have hU2Q : (U₂ * Q)ᴴ * (U₂ * Q) = 1 := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U₂ᴴ, hU2,
            Matrix.one_mul, hQQ]
        have h1 := congrArg Complex.re (congrFun (congrFun hU2Q i) i)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
          Complex.one_re, Complex.re_sum] at h1
        refine (Eq.trans ?_ h1)
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rfl
      have hw : ∑ m : M, ‖w m‖ ^ 2 = 1 := by
        have hU1Q : (U₁ * Q)ᴴ * (U₁ * Q) = 1 := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U₁ᴴ, hU1,
            Matrix.one_mul, hQQ]
        have h1 := congrArg Complex.re (congrFun (congrFun hU1Q i) i)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
          Complex.one_re, Complex.re_sum] at h1
        refine (Eq.trans ?_ h1)
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rfl
      calc ‖((U₂ * Q)ᴴ * (U₁ * Q)) i i‖
          = ‖∑ m : M, star (v m) * w m‖ := by rfl
        _ ≤ ∑ m : M, ‖star (v m) * w m‖ := norm_sum_le _ _
        _ = ∑ m : M, ‖v m‖ * ‖w m‖ := by
            refine Finset.sum_congr rfl fun m _ => by rw [norm_mul, norm_star]
        _ ≤ ∑ m : M, (‖v m‖ ^ 2 + ‖w m‖ ^ 2) / 2 := by
            refine Finset.sum_le_sum fun m _ => ?_
            nlinarith [sq_nonneg (‖v m‖ - ‖w m‖)]
        _ = (∑ m : M, ‖v m‖ ^ 2 + ∑ m : M, ‖w m‖ ^ 2) / 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
        _ = 1 := by rw [hv, hw]; norm_num
    have hSumLam : ∑ i : M, hρH.eigenvalues i = 1 := by
      have hTr := congrArg Complex.re ρM.trace_one
      rw [hρH.trace_eq_sum_eigenvalues] at hTr
      simpa [Complex.re_sum] using hTr
    calc ‖Matrix.trace (U₁ * ρM.matrix * U₂ᴴ)‖
        = ‖∑ i : M, (hρH.eigenvalues i : ℂ) * ((U₂ * Q)ᴴ * (U₁ * Q)) i i‖ := by rw [hTrEq]
      _ ≤ ∑ i : M, ‖(hρH.eigenvalues i : ℂ) * ((U₂ * Q)ᴴ * (U₁ * Q)) i i‖ := norm_sum_le _ _
      _ ≤ ∑ i : M, hρH.eigenvalues i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ρM.positive.eigenvalues_nonneg i)]
          exact mul_le_of_le_one_right (ρM.positive.eigenvalues_nonneg i) (hEntryLe i)
      _ = 1 := hSumLam
  -- Diagonal entries of `R` are `1/4`, and `R` is an X-state with `‖R (0,0) (1,1)‖, ‖R (0,1) (1,0)‖ ≤ 1/4`!
  have hDiagR : ∀ p : Path, R p p = (1 / 4 : ℂ) := by
    intro p
    rw [hR_eval p p]
    have hωp : ω p p = (1 / 4 : ℂ) := by simp [ω]
    have hTr1 : Matrix.trace (V p.1 p.2 * ρM.matrix * (V p.1 p.2)ᴴ) = 1 := by
      rw [Matrix.trace_mul_cycle, hV p.1 p.2, Matrix.one_mul, ρM.trace_one]
    rw [hωp, hTr1, mul_one]
  have hZeroR : ∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) → R p q = 0 := by
    intro p q hpq hnot
    rw [hR_eval p q]
    simp [ω, hpq, hnot]
  let z1 : ℂ := R (0, 1) (1, 0)
  let z2 : ℂ := R (0, 0) (1, 1)
  have hz1_le : ‖z1‖ ≤ 1 / 4 := by
    dsimp only [z1]; rw [hR_eval (0, 1) (1, 0)]
    have hω1 : ω (0, 1) (1, 0) = ((c / 4 : ℝ) : ℂ) := by simp [ω]
    rw [hω1, norm_mul, Complex.norm_real]
    have hc4 : |c / 4| ≤ 1 / 4 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (hTrBound _ _ (hV 0 1) (hV 1 0))) hc4
  have hz2_le : ‖z2‖ ≤ 1 / 4 := by
    dsimp only [z2]; rw [hR_eval (0, 0) (1, 1)]
    have hω2 : ω (0, 0) (1, 1) = ((c / 4 : ℝ) : ℂ) := by simp [ω]
    rw [hω2, norm_mul, Complex.norm_real]
    have hc4 : |c / 4| ≤ 1 / 4 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (hTrBound _ _ (hV 0 0) (hV 1 1))) hc4
  -- Show `R` is Hermitian (since `R = Tr_M(W (ω ⊗ ρM) Wᴴ)` and `ω` is real symmetric):
  have hR_herm : R.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext p q
    simp only [Matrix.conjTranspose_apply, hR_eval, star_mul']
    have hωH : star (ω q p) = ω p q := by
      by_cases h1 : q = p
      · subst h1; simp [ω]
      · by_cases h2 : q.1 ≠ p.1 ∧ q.2 ≠ p.2
        · have h1' : p ≠ q := Ne.symm h1
          have h2' : p.1 ≠ q.1 ∧ p.2 ≠ q.2 := ⟨Ne.symm h2.1, Ne.symm h2.2⟩
          simp [ω, h1, h2, h1', h2']
        · have h1' : p ≠ q := Ne.symm h1
          have h2' : ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) := fun h => h2 ⟨Ne.symm h.1, Ne.symm h.2⟩
          simp [ω, h1, h2, h1', h2']
    have hTrH : star (Matrix.trace (V q.1 q.2 * ρM.matrix * (V p.1 p.2)ᴴ)) =
        Matrix.trace (V p.1 p.2 * ρM.matrix * (V q.1 q.2)ᴴ) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, ρM.positive.isHermitian.eq, Matrix.mul_assoc]
    rw [hωH, hTrH, mul_comm]
  -- Now verify `(Classification.partialTranspose R).PosSemidef` directly via `PosSemidef.of_dotProduct_mulVec_nonneg`!
  let PT := Classification.partialTranspose R
  have hPTH : PT.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [PT, Classification.partialTranspose, Matrix.conjTranspose_apply]
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hR_herm.eq (a1, b2)) (a2, b1)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hPTH, fun x => ?_⟩
  -- Explicit quadratic form: `star x ⬝ᵥ PT.mulVec x = (1/4)|x00|^2 + (1/4)|x11|^2 + 2 Re(conj(x00) z1 x11) + (1/4)|x01|^2 + (1/4)|x10|^2 + 2 Re(conj(x01) z2 x10) ≥ 0`!
  have hQuad : star x ⬝ᵥ PT.mulVec x =
      (((1 / 4 : ℝ) * (‖x (0, 0)‖ ^ 2 + ‖x (1, 1)‖ ^ 2) + 2 * (star (x (0, 0)) * z1 * x (1, 1)).re +
       ((1 / 4 : ℝ) * (‖x (0, 1)‖ ^ 2 + ‖x (1, 0)‖ ^ 2) + 2 * (star (x (0, 1)) * z2 * x (1, 0)).re) : ℝ) : ℂ) := by
    have hPT_conj : PT (1, 1) (0, 0) = star z1 ∧ PT (1, 0) (0, 1) = star z2 := by
      constructor
      · simpa [PT, Classification.partialTranspose, z1, Matrix.conjTranspose_apply] using
          (congrFun (congrFun hR_herm.eq (1, 0)) (0, 1)).symm
      · simpa [PT, Classification.partialTranspose, z2, Matrix.conjTranspose_apply] using
          (congrFun (congrFun hR_herm.eq (1, 1)) (0, 0)).symm
    have hZ : ∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) → PT p q = 0 := by
      intro ⟨a1, b1⟩ ⟨a2, b2⟩ hpq hnot
      apply hZeroR (a1, b2) (a2, b1)
      · intro h; simp only [Prod.mk.injEq] at h
        by_cases ha : a1 = a2
        · subst ha; exact hpq (Prod.ext rfl h.2.symm)
        · exact h.1 |> ha
      · intro h; exact hnot ⟨h.1, Ne.symm h.2⟩
    have hPT00 : PT (0, 0) (0, 0) = 1 / 4 := hDiagR (0, 0)
    have hPT01 : PT (0, 1) (0, 1) = 1 / 4 := hDiagR (0, 1)
    have hPT10 : PT (1, 0) (1, 0) = 1 / 4 := hDiagR (1, 0)
    have hPT11 : PT (1, 1) (1, 1) = 1 / 4 := hDiagR (1, 1)
    have hPT0011 : PT (0, 0) (1, 1) = z1 := rfl
    have hPT0110 : PT (0, 1) (1, 0) = z2 := rfl
    have hStarSelf : ∀ w : ℂ, star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      intro w; rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hAddConj : ∀ w : ℂ, w + star w = ((2 * w.re : ℝ) : ℂ) := by
      intro w; apply Complex.ext
      · simp; ring
      · simp
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      hPT00, hPT01, hPT10, hPT11, hPT0011, hPT0110, hPT_conj.1, hPT_conj.2]
    have hZ00_01 : PT (0, 0) (0, 1) = 0 := hZ (0, 0) (0, 1) (by decide) (by decide)
    have hZ00_10 : PT (0, 0) (1, 0) = 0 := hZ (0, 0) (1, 0) (by decide) (by decide)
    have hZ01_00 : PT (0, 1) (0, 0) = 0 := hZ (0, 1) (0, 0) (by decide) (by decide)
    have hZ01_11 : PT (0, 1) (1, 1) = 0 := hZ (0, 1) (1, 1) (by decide) (by decide)
    have hZ10_00 : PT (1, 0) (0, 0) = 0 := hZ (1, 0) (0, 0) (by decide) (by decide)
    have hZ10_11 : PT (1, 0) (1, 1) = 0 := hZ (1, 0) (1, 1) (by decide) (by decide)
    have hZ11_01 : PT (1, 1) (0, 1) = 0 := hZ (1, 1) (0, 1) (by decide) (by decide)
    have hZ11_10 : PT (1, 1) (1, 0) = 0 := hZ (1, 1) (1, 0) (by decide) (by decide)
    rw [hZ00_01, hZ00_10, hZ01_00, hZ01_11, hZ10_00, hZ10_11, hZ11_01, hZ11_10]
    have hc1 : star (x (1, 1)) * (star z1 * x (0, 0)) = star (star (x (0, 0)) * z1 * x (1, 1)) := by
      simp only [star_mul', star_star]; ring
    have hc2 : star (x (1, 0)) * (star z2 * x (0, 1)) = star (star (x (0, 1)) * z2 * x (1, 0)) := by
      simp only [star_mul', star_star]; ring
    have hReg :
        star (x (0, 0)) * ((1 / 4 : ℂ) * x (0, 0) + 0 * x (0, 1) + (0 * x (1, 0) + z1 * x (1, 1))) +
        star (x (0, 1)) * (0 * x (0, 0) + (1 / 4 : ℂ) * x (0, 1) + (z2 * x (1, 0) + 0 * x (1, 1))) +
        (star (x (1, 0)) * (0 * x (0, 0) + star z2 * x (0, 1) + ((1 / 4 : ℂ) * x (1, 0) + 0 * x (1, 1))) +
         star (x (1, 1)) * (star z1 * x (0, 0) + 0 * x (0, 1) + (0 * x (1, 0) + (1 / 4 : ℂ) * x (1, 1)))) =
        (1 / 4 : ℂ) * (star (x (0, 0)) * x (0, 0) + star (x (1, 1)) * x (1, 1)) +
          (star (x (0, 0)) * z1 * x (1, 1) + star (star (x (0, 0)) * z1 * x (1, 1))) +
        ((1 / 4 : ℂ) * (star (x (0, 1)) * x (0, 1) + star (x (1, 0)) * x (1, 0)) +
          (star (x (0, 1)) * z2 * x (1, 0) + star (star (x (0, 1)) * z2 * x (1, 0)))) := by
      rw [← hc1, ← hc2]; ring
    rw [hReg, hStarSelf, hStarSelf, hStarSelf, hStarSelf, hAddConj, hAddConj]
    push_cast; ring
  rw [hQuad, Complex.nonneg_iff]
  refine ⟨?_, (Complex.ofReal_im _).symm⟩
  rw [Complex.ofReal_re]
  have hb1 : |(star (x (0, 0)) * z1 * x (1, 1)).re| ≤ (1 / 4 : ℝ) * (‖x (0, 0)‖ * ‖x (1, 1)‖) := by
    calc |(star (x (0, 0)) * z1 * x (1, 1)).re|
        ≤ ‖star (x (0, 0)) * z1 * x (1, 1)‖ := Complex.abs_re_le_norm _
      _ = ‖x (0, 0)‖ * ‖z1‖ * ‖x (1, 1)‖ := by rw [norm_mul, norm_mul, norm_star]
      _ ≤ ‖x (0, 0)‖ * (1 / 4 : ℝ) * ‖x (1, 1)‖ := by gcongr
      _ = (1 / 4 : ℝ) * (‖x (0, 0)‖ * ‖x (1, 1)‖) := by ring
  have hb2 : |(star (x (0, 1)) * z2 * x (1, 0)).re| ≤ (1 / 4 : ℝ) * (‖x (0, 1)‖ * ‖x (1, 0)‖) := by
    calc |(star (x (0, 1)) * z2 * x (1, 0)).re|
        ≤ ‖star (x (0, 1)) * z2 * x (1, 0)‖ := Complex.abs_re_le_norm _
      _ = ‖x (0, 1)‖ * ‖z2‖ * ‖x (1, 0)‖ := by rw [norm_mul, norm_mul, norm_star]
      _ ≤ ‖x (0, 1)‖ * (1 / 4 : ℝ) * ‖x (1, 0)‖ := by gcongr
      _ = (1 / 4 : ℝ) * (‖x (0, 1)‖ * ‖x (1, 0)‖) := by ring
  have h1 := neg_le_of_abs_le hb1
  have h2 := neg_le_of_abs_le hb2
  nlinarith [sq_nonneg (‖x (0, 0)‖ - ‖x (1, 1)‖), sq_nonneg (‖x (0, 1)‖ - ‖x (1, 0)‖)]

end UniversalSeparabilityBarriers

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
