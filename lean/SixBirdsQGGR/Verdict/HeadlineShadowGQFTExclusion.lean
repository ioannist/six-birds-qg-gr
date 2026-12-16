import SixBirdsQGGR.Verdict.HeadlineShadowGDecision

/-! Complete Lean 4 exclusion of the `.qft` (represented constant-field) branch for the single
remaining headline `.shadowG` decision bit `Membership (OriginalDisjointControl.row kappa) .shadowG`.

Main exported theorems:
- `headline_shadowG_not_qft`: `m ∈ B (OriginalDisjointControl.row kappa) → ShadowGPredicate m → m.core.background ≠ .qft`
- `headline_shadowG_background_quantum`: `m ∈ B (OriginalDisjointControl.row kappa) → ShadowGPredicate m → m.core.background = .quantum`

Architecture:
1. **Section 1:** Exact `.qft` bare-word + inverse annihilation (`qft_bare_word_annihilation`)
   from `DynamicsThroughG` (via `dynamicsThroughG_bare_word_eq` and
   `inverse_word_annihilation_of_forward_powers`) AND exact `TO+` CHSH separability bound
   (`toPlus_not_separable` + non-proportionality, distinct branch outputs, no `I/2` factor,
   rank-2 crossed orbit `dim ≥ 3`).
2. **Section 2:** Complete `P7002` transported-order separability induction across all
   separable preparations (classical-both, classical-one, classical-neither) via
   `p7002_spectral_width_rigidity`.
3. **Section 3:** Operator-Schmidt rank-1 closure (`Pure×Pure` via `theorem_B1_pure_separable`,
   `Faithful×Faithful` via spectator Choi-rank dichotomy + transfer global-`Z_X` invariance,
   `Pure×Faithful` via pure-site orbit-routing dichotomy).
4. **Section 4:** Operator-Schmidt rank-≥2 closure (`P7005` + `P7016` first-departure dichotomy,
   `P7006` repeated-transfer exclusion, and empty-prefix induction).
5. **Section 5:** Master assembly `headline_shadowG_not_qft` and `headline_shadowG_background_quantum`.
-/
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

/-! ### Section 1: `.qft` Bare-Word Annihilation & `TO+` Separability Obstruction -/

section QFTBareWordAndTOPlus

private theorem ofReal_nonneg_iff' (r : ℝ) : (0 : ℂ) ≤ (r : ℂ) ↔ 0 ≤ r := by
  rw [Complex.nonneg_iff]
  simp

private theorem star_mul_self_re' (z : ℂ) : (star z * z).re = Complex.normSq z := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

private theorem mul_star_self_re' (z : ℂ) : (z * star z).re = Complex.normSq z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

private theorem mul_star_self_im' (z : ℂ) : (z * star z).im = 0 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]

/-- A Hermitian matrix `H` on a finite type satisfies `(c • 1 ± H).PosSemidef` for sufficiently
large real `c` (namely `c ≥ specMax` or simply `c = ∑ i j, ‖H i j‖ + 1`). -/
theorem scalar_add_hermitian_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : CMatrix ι ι) (hH : H.IsHermitian) (c : ℝ)
    (hc : max (specMax hH) (-specMin hH) ≤ c) :
    ((c : ℂ) • (1 : CMatrix ι ι) + H).PosSemidef ∧
    ((c : ℂ) • (1 : CMatrix ι ι) - H).PosSemidef := by
  have h1 : specMax hH ≤ c := le_trans (le_max_left _ _) hc
  have h2 : -c ≤ specMin hH := by
    have := le_trans (le_max_right _ _) hc
    linarith
  have hSub : ((c : ℂ) • (1 : CMatrix ι ι) - H).PosSemidef := (specMax_le_iff hH c).mp h1
  have hAdd : ((c : ℂ) • (1 : CMatrix ι ι) + H).PosSemidef := by
    have hPos := (le_specMin_iff hH (-c)).mp h2
    have hEq : H - ((-c : ℝ) : ℂ) • (1 : CMatrix ι ι) = (c : ℂ) • (1 : CMatrix ι ι) + H := by
      rw [Complex.ofReal_neg, neg_smul, sub_neg_eq_add, add_comm]
    rwa [hEq] at hPos
  exact ⟨hAdd, hSub⟩

/-- Shared-order projector `P_c` on `M = Qubit × B`. -/
def orderProj {B : Type*} [DecidableEq B] (c : Qubit) : CMatrix (Qubit × B) (Qubit × B) :=
  Matrix.diagonal (fun p : Qubit × B => if p.1 = c then (1 : ℂ) else 0)

/-- Trace of `P_c * X` on `Qubit × B` is the sum of diagonal entries in order sector `c`. -/
theorem trace_orderProj_mul {B : Type*} [Fintype B] [DecidableEq B]
    (c : Qubit) (X : CMatrix (Qubit × B) (Qubit × B)) :
    Matrix.trace (orderProj c * X) = ∑ s : B, X (c, s) (c, s) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, orderProj, Matrix.diagonal_apply]
  rw [Fintype.sum_prod_type]
  have hInner : ∀ (a : Qubit) (s : B),
      ∑ x : Qubit × B, (if (a, s) = x then (if a = c then (1 : ℂ) else 0) else 0) * X x (a, s) =
      if a = c then X (a, s) (a, s) else 0 := by
    intro a s
    rw [Finset.sum_eq_single (a, s)]
    · by_cases hac : a = c <;> simp [hac]
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hInner]
  rw [Finset.sum_eq_single c]
  · simp
  · intro a _ hac; simp [hac]
  · intro h; exact (h (Finset.mem_univ c)).elim

/-- In a `.shared rest e` model, `rest` is strictly positive because `m.point.mediator` has
trace `1` (hence `Fin m.core.mediatorSize` is nonempty). -/
theorem shared_rest_pos (m : Model) {rest : ℕ}
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) : 0 < rest := by
  have hne : Nonempty (Fin m.core.mediatorSize) := ⟨⟨0, m.core.mediator_positive⟩⟩
  have hne' : Nonempty (Qubit × Fin rest) := hne.map e
  exact Fin.pos hne'.some.2

/-- Reindexed mediator space `Qubit × Fin rest` inherits `Nonempty` from `0 < rest`. -/
theorem shared_nonempty_fin {rest : ℕ} (h : 0 < rest) : Nonempty (Fin rest) := ⟨⟨0, h⟩⟩

/-- Every matrix `X` on `Qubit × B` with `Tr(P_0 X) = Tr(P_1 X) = 0` decomposes as `H₁ + I • H₂`
where both `H₁, H₂` are Hermitian and satisfy `Tr(P_0 H_k) = Tr(P_1 H_k) = 0`. -/
theorem decompose_zero_order_trace {B : Type*} [Fintype B] [DecidableEq B]
    (X : CMatrix (Qubit × B) (Qubit × B))
    (hX : ∀ c : Qubit, Matrix.trace (orderProj c * X) = 0) :
    ∃ H₁ H₂ : CMatrix (Qubit × B) (Qubit × B),
      H₁.IsHermitian ∧ H₂.IsHermitian ∧
      (∀ c : Qubit, Matrix.trace (orderProj c * H₁) = 0) ∧
      (∀ c : Qubit, Matrix.trace (orderProj c * H₂) = 0) ∧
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
  have hTrAdj : ∀ c : Qubit, Matrix.trace (orderProj c * Xᴴ) = 0 := by
    intro c
    rw [trace_orderProj_mul]
    have h0 := hX c
    rw [trace_orderProj_mul] at h0
    have hstar : star (∑ s : B, X (c, s) (c, s)) = 0 := by rw [h0, star_zero]
    simpa [Matrix.conjTranspose_apply, star_sum] using hstar
  have hTr1 : ∀ c : Qubit, Matrix.trace (orderProj c * H₁) = 0 := by
    intro c
    simp only [H₁, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
      hX c, hTrAdj c, add_zero, smul_zero]
  have hTr2 : ∀ c : Qubit, Matrix.trace (orderProj c * H₂) = 0 := by
    intro c
    simp only [H₂, Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub,
      hX c, hTrAdj c, sub_zero, smul_zero]
  refine ⟨H₁, H₂, hH1, hH2, hTr1, hTr2, ?_⟩
  ext i j
  simp only [H₁, H₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  ring_nf
  rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
  ring

/-- Reindexed circuit unitary on `Whole (Qubit × Fin rest)` associated with `m.core.alphabet` and
`e : Fin m.core.mediatorSize ≃ Qubit × Fin rest`. -/
def reindexedCircuit (m : Model) {rest : ℕ}
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (u : List (Fin m.core.primitiveCount)) :
    CMatrix (Whole (Qubit × Fin rest)) (Whole (Qubit × Fin rest)) :=
  (ProcessEmbedding.circuit m.core.alphabet u).submatrix
    (Equiv.prodCongr (Equiv.refl Path) e.symm)
    (Equiv.prodCongr (Equiv.refl Path) e.symm)

theorem reindexedCircuit_unitary (m : Model) {rest : ℕ}
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (u : List (Fin m.core.primitiveCount)) :
    (reindexedCircuit m e u)ᴴ * reindexedCircuit m e u = 1 ∧
    reindexedCircuit m e u * (reindexedCircuit m e u)ᴴ = 1 := by
  have h1 : (reindexedCircuit m e u)ᴴ * reindexedCircuit m e u = 1 := by
    simp only [reindexedCircuit, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    have hV : (ProcessEmbedding.circuit m.core.alphabet u)ᴴ *
        ProcessEmbedding.circuit m.core.alphabet u = 1 :=
      ProcessEmbedding.circuit_valid m.core.alphabet u
    rw [hV, Matrix.submatrix_one_equiv]
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

theorem reindexedCircuit_append (m : Model) {rest : ℕ}
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (u v : List (Fin m.core.primitiveCount)) :
    reindexedCircuit m e (u ++ v) = reindexedCircuit m e v * reindexedCircuit m e u := by
  simp only [reindexedCircuit, circuit_append_rev, Matrix.submatrix_mul_equiv]

/-- **`.qft` Bare-Word Annihilation Theorem (from literal `DynamicsThroughG`):**
In any `.qft` headline model with `m.core.direct = none`, `m.domain.mediator = none`,
`m.core.order = .shared rest e`, and `DynamicsThroughG m`, for EVERY bare native word `u` and
EVERY complex mediator matrix `X` on `Qubit × Fin rest` with `Tr(P_0 X) = Tr(P_1 X) = 0`:
`Tr_M(W_u * (ω ⊗ X) * W_uᴴ) = 0`. -/
theorem qft_bare_word_annihilation (m : Model) {rest : ℕ}
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (hDirect : m.core.direct = none) (hBg : m.core.background = .qft)
    (hMed : m.domain.mediator = none) (hOrder : m.core.order = .shared rest e)
    (hMatterSel : selected m.domain.matter m.point.matter)
    (hTargetSel : selected m.domain.target ⟨m.point.target, m.point.target_normalized⟩)
    (hDyn : DynamicsThroughG m)
    (u : List (Fin m.core.primitiveCount))
    (X : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))
    (hX : ∀ c : Qubit, Matrix.trace (orderProj c * X) = 0) :
    partialTraceRight
      (reindexedCircuit m e u * (m.point.matter.matrix ⊗ₖ X) * (reindexedCircuit m e u)ᴴ) = 0 := by
  have hrest : 0 < rest := shared_rest_pos m e
  haveI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  haveI : Nonempty (Qubit × Fin rest) := ⟨(0, ⟨0, hrest⟩)⟩
  -- First prove for any Hermitian K with zero order traces
  have hHermCase : ∀ (K : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)),
      K.IsHermitian → (∀ c : Qubit, Matrix.trace (orderProj c * K) = 0) →
      partialTraceRight
        (reindexedCircuit m e u * (m.point.matter.matrix ⊗ₖ K) * (reindexedCircuit m e u)ᴴ) = 0 := by
    intro K hK hTrK
    let n : ℝ := (2 * rest : ℕ)
    have hn_pos : 0 < n := by
      dsimp only [n]
      exact Nat.cast_pos.mpr (by omega)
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
      exact Finset.sum_eq_zero fun c _ => hTrK c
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
        rw [← trace_orderProj_mul]; exact hTrK c
      rw [hKs, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcast : ((rest : ℕ) : ℂ) * ((n⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
        have hnr : (n : ℂ) = 2 * ((rest : ℕ) : ℂ) := by
          simp only [n]; push_cast; ring
        have hrestC : ((rest : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hrest)
        rw [Complex.ofReal_inv, hnr]
        field_simp [hrestC]
      exact hcast
    have hOrdMinus : ∀ c : Qubit,
        ((FrozenCarrier.orderControl m.core {m.point with mediator := ρMinus}).matrix c c) = (1 / 2 : ℂ) := by
      intro c
      simp only [FrozenCarrier.orderControl, hOrder, Density.marginalRight, Density.reindex,
        partialTraceRight, Matrix.submatrix_apply, ρMinus, dMinus, Equiv.symm_symm,
        Equiv.apply_symm_apply]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hKs : ∑ s : Fin rest, K (c, s) (c, s) = 0 := by
        rw [← trace_orderProj_mul]; exact hTrK c
      rw [hKs, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcast : ((rest : ℕ) : ℂ) * ((n⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
        have hnr : (n : ℂ) = 2 * ((rest : ℕ) : ℂ) := by
          simp only [n]; push_cast; ring
        have hrestC : ((rest : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hrest)
        rw [Complex.ofReal_inv, hnr]
        field_simp [hrestC]
      exact hcast
    have hAllowP : allowed m {m.point with mediator := ρPlus} := by
      refine ⟨hMatterSel, hTargetSel, ?_, ?_, ?_⟩
      · simp [selected, hMed]
      · simp [hBg]
      · intro _ c
        rw [hOrdPlus c]
        norm_num
    have hAllowM : allowed m {m.point with mediator := ρMinus} := by
      refine ⟨hMatterSel, hTargetSel, ?_, ?_, ?_⟩
      · simp [selected, hMed]
      · simp [hBg]
      · intro _ c
        rw [hOrdMinus c]
        norm_num
    let pPlus : Preparation m := ⟨{m.point with mediator := ρPlus}, hAllowP⟩
    let pMinus : Preparation m := ⟨{m.point with mediator := ρMinus}, hAllowM⟩
    have hGeoEq : geometry m (actualState m pPlus) = geometry m (actualState m pMinus) := by
      simp only [geometry, geometryObject, actualState, FrozenCarrier.jointReadout, hBg]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      funext c
      change sectorWeight (FrozenCarrier.orderProcess m.core pPlus.val) c =
        sectorWeight (FrozenCarrier.orderProcess m.core pMinus.val) c
      dsimp only [pPlus, pMinus, FrozenCarrier.orderProcess]
      rw [sectorWeight_switch m.point.target m.point.target_normalized,
        sectorWeight_switch m.point.target m.point.target_normalized,
        hOrdPlus c, hOrdMinus c]
    have hBare := (dynamicsThroughG_bare_word_eq m hDirect hDyn pPlus pMinus hGeoEq u).1
    -- Reindex hBare from Fin m.core.mediatorSize to Qubit × Fin rest!
    let E_eq : Whole (Qubit × Fin rest) ≃ Whole (Fin m.core.mediatorSize) :=
      Equiv.prodCongr (Equiv.refl Path) e.symm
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
    -- Transport partialTraceRight across E_eq
    have hPT_eq :
        partialTraceRight
          (ProcessEmbedding.circuit m.core.alphabet u *
            (pPlus.val.matter.matrix ⊗ₖ pPlus.val.mediator.matrix -
             pMinus.val.matter.matrix ⊗ₖ pMinus.val.mediator.matrix) *
            (ProcessEmbedding.circuit m.core.alphabet u)ᴴ) =
        ((2 * ε : ℝ) : ℂ) • partialTraceRight
          (reindexedCircuit m e u * (m.point.matter.matrix ⊗ₖ K) * (reindexedCircuit m e u)ᴴ) := by
      rw [hDiffWhole, Matrix.mul_smul, Matrix.smul_mul]
      have hSubMul :
          ProcessEmbedding.circuit m.core.alphabet u *
            ((m.point.matter.matrix ⊗ₖ K).submatrix E_eq.symm E_eq.symm) *
            (ProcessEmbedding.circuit m.core.alphabet u)ᴴ =
          (reindexedCircuit m e u * (m.point.matter.matrix ⊗ₖ K) * (reindexedCircuit m e u)ᴴ).submatrix
            E_eq.symm E_eq.symm := by
        have hW : ProcessEmbedding.circuit m.core.alphabet u =
            (reindexedCircuit m e u).submatrix E_eq.symm E_eq.symm := by
          ext ⟨a1, i1⟩ ⟨a2, i2⟩
          simp [reindexedCircuit, E_eq]
        conv_lhs => rw [hW]
        rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      rw [hSubMul]
      ext a1 a2
      simp only [partialTraceRight, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul,
        E_eq, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.symm_symm,
        Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
      rw [← Finset.mul_sum]
      exact congrArg (((2 * ε : ℝ) : ℂ) * ·)
        (Equiv.sum_comp e (fun m' =>
          (reindexedCircuit m e u * (m.point.matter.matrix ⊗ₖ K) * (reindexedCircuit m e u)ᴴ)
            (a1, m') (a2, m')))
    rw [hPT_eq] at hBare
    have h2ε : ((2 * ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    exact (smul_eq_zero.mp hBare).resolve_left h2ε
  -- Extend from Hermitian K to arbitrary complex X = H₁ + I • H₂
  obtain ⟨H₁, H₂, hH1, hH2, hTr1, hTr2, hDecomp⟩ := decompose_zero_order_trace X hX
  have hKrAdd : m.point.matter.matrix ⊗ₖ (H₁ + Complex.I • H₂) =
      m.point.matter.matrix ⊗ₖ H₁ + m.point.matter.matrix ⊗ₖ (Complex.I • H₂) := by
    ext ⟨a1, m1⟩ ⟨a2, m2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.add_apply]
    ring
  rw [hDecomp, hKrAdd, Matrix.mul_add, Matrix.add_mul]
  have hLinear : ∀ A B : CMatrix (Whole (Qubit × Fin rest)) (Whole (Qubit × Fin rest)),
      partialTraceRight (A + B) = partialTraceRight A + partialTraceRight B := by
    intro A B; ext a b; simp [partialTraceRight, Finset.sum_add_distrib]
  have hSmul : ∀ (c : ℂ) (A : CMatrix (Whole (Qubit × Fin rest)) (Whole (Qubit × Fin rest))),
      partialTraceRight (c • A) = c • partialTraceRight A := by
    intro c A; ext a b; simp [partialTraceRight, Finset.mul_sum]
  have hKrSmul : m.point.matter.matrix ⊗ₖ (Complex.I • H₂) =
      Complex.I • (m.point.matter.matrix ⊗ₖ H₂) := by
    ext ⟨a1, m1⟩ ⟨a2, m2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hLinear, hKrSmul, Matrix.mul_smul, Matrix.smul_mul, hSmul,
    hHermCase H₁ hH1 hTr1, hHermCase H₂ hH2 hTr2, smul_zero, add_zero]

/-! #### `TO+` Universal CHSH Separability Bound -/

/-- Any Hermitian involution `C : CMatrix Qubit Qubit` (`Cᴴ = C`, `C * C = 1`) satisfies
`|(Tr(C * A)).re| ≤ (Tr A).re` for every positive semidefinite `A : CMatrix Qubit Qubit`. -/
theorem abs_trace_re_le_of_hermitian_involution (C A : CMatrix Qubit Qubit)
    (hCH : C.IsHermitian) (hC2 : C * C = 1) (hA : A.PosSemidef) :
    |(Matrix.trace (C * A)).re| ≤ (Matrix.trace A).re := by
  have hP_plus : ((1 : CMatrix Qubit Qubit) + C).PosSemidef := by
    have hEq : (1 : CMatrix Qubit Qubit) + C =
        ((2 : ℝ)⁻¹ : ℝ) • (((1 : CMatrix Qubit Qubit) + C)ᴴ * ((1 : CMatrix Qubit Qubit) + C)) := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hCH.eq, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_add, hC2]
      simp only [Matrix.one_mul, Matrix.mul_one]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_ofNat]
      ring
    rw [hEq]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by norm_num)
  have hP_minus : ((1 : CMatrix Qubit Qubit) - C).PosSemidef := by
    have hEq : (1 : CMatrix Qubit Qubit) - C =
        ((2 : ℝ)⁻¹ : ℝ) • (((1 : CMatrix Qubit Qubit) - C)ᴴ * ((1 : CMatrix Qubit Qubit) - C)) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hCH.eq, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, hC2]
      simp only [Matrix.one_mul, Matrix.mul_one]
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_ofNat]
      ring
    rw [hEq]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by norm_num)
  have hTrPos : ∀ P : CMatrix Qubit Qubit, P.PosSemidef → 0 ≤ (Matrix.trace (P * A)).re := by
    intro P hP
    -- Use spectral decomposition of A: A = U * diag(lam) * Uᴴ, so Tr(P A) = ∑ lam_i (Uᴴ P U)_{ii} ≥ 0
    let hAH := hA.isHermitian
    let U : CMatrix Qubit Qubit := (hAH.eigenvectorUnitary : CMatrix Qubit Qubit)
    have hspec : A = U * Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ)) * Uᴴ := by
      simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hAH.spectral_theorem
    have hTrEq : Matrix.trace (P * A) =
        ∑ i : Qubit, (hAH.eigenvalues i : ℂ) * (Uᴴ * P * U) i i := by
      conv_lhs => rw [hspec]
      have h1 : P * (U * Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ)) * Uᴴ) =
          (P * U * Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm]
      have h2 : Uᴴ * (P * U * Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ))) =
          (Uᴴ * P * U) * Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ)) := by
        simp only [Matrix.mul_assoc]
      rw [h2]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hTrEq, Complex.re_sum]
    apply Finset.sum_nonneg
    intro i _
    have hlam : 0 ≤ hAH.eigenvalues i := hA.eigenvalues_nonneg i
    have hPi := (hP.conjTranspose_mul_mul_same U).diag_nonneg (i := i)
    have hP_re : 0 ≤ ((Uᴴ * P * U) i i).re := (Complex.nonneg_iff.mp hPi).1
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg hlam hP_re
  have h1 := hTrPos _ hP_plus
  have h2 := hTrPos _ hP_minus
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.trace_add, Complex.add_re] at h1
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at h2
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private theorem y_herm : TemporalTest.y.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [TemporalTest.y]

private theorem z_herm : TemporalTest.z.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [TemporalTest.z, Classification.pauliZ]

private theorem y_sq : TemporalTest.y * TemporalTest.y = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TemporalTest.y, Matrix.mul_apply, Fin.sum_univ_two]

private theorem z_sq : TemporalTest.z * TemporalTest.z = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TemporalTest.z, Classification.pauliZ, Matrix.mul_apply]

private theorem yz_anticomm : TemporalTest.y * TemporalTest.z + TemporalTest.z * TemporalTest.y = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TemporalTest.y, TemporalTest.z, Classification.pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private theorem c10_herm : TemporalTest.c10.IsHermitian := by
  rw [TemporalTest.c10, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    y_herm.eq, z_herm.eq]
  congr 1
  simp

private theorem c11_herm : TemporalTest.c11.IsHermitian := by
  rw [TemporalTest.c11, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    y_herm.eq, z_herm.eq]
  congr 1
  simp

private theorem c10_sq : TemporalTest.c10 * TemporalTest.c10 = 1 := by
  rw [TemporalTest.c10, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub, y_sq, z_sq]
  have hsub : (1 : CMatrix Qubit Qubit) - TemporalTest.y * TemporalTest.z -
      (TemporalTest.z * TemporalTest.y - 1) =
      (2 : ℂ) • (1 : CMatrix Qubit Qubit) - (TemporalTest.y * TemporalTest.z + TemporalTest.z * TemporalTest.y) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hsub, yz_anticomm, sub_zero, smul_smul]
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * 2 = 1 := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [← mul_inv, h2]
    norm_num
  rw [hsq, one_smul]

private theorem c11_sq : TemporalTest.c11 * TemporalTest.c11 = 1 := by
  rw [TemporalTest.c11, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_add, y_sq, z_sq]
  have hadd : (1 : CMatrix Qubit Qubit) + TemporalTest.y * TemporalTest.z +
      (TemporalTest.z * TemporalTest.y + 1) =
      (2 : ℂ) • (1 : CMatrix Qubit Qubit) + (TemporalTest.y * TemporalTest.z + TemporalTest.z * TemporalTest.y) := by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hadd, yz_anticomm, add_zero, smul_smul]
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * 2 = 1 := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [← mul_inv, h2]
    norm_num
  rw [hsq, one_smul]

/-- Every product of PSD qubit matrices `A ⊗ₖ B` obeys the CHSH bound
`|(Tr(chshOperator * (A ⊗ₖ B))).re| ≤ 2 * (Tr(A ⊗ₖ B)).re`. -/
theorem chsh_product_bound (A B : CMatrix Qubit Qubit) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    |(Matrix.trace (TemporalTest.chshOperator * (A ⊗ₖ B))).re| ≤
      2 * (Matrix.trace (A ⊗ₖ B)).re := by
  have hHermTrReal : ∀ (C M : CMatrix Qubit Qubit), C.IsHermitian → M.IsHermitian →
      (Matrix.trace (C * M)).im = 0 := by
    intro C M hC hM
    have hstar : star (Matrix.trace (C * M)) = Matrix.trace (C * M) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hC.eq, hM.eq,
        Matrix.trace_mul_comm]
    have him := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hMulRe : ∀ (C D : CMatrix Qubit Qubit), C.IsHermitian → D.IsHermitian →
      (Matrix.trace ((C ⊗ₖ D) * (A ⊗ₖ B))).re =
      (Matrix.trace (C * A)).re * (Matrix.trace (D * B)).re := by
    intro C D hC hD
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Complex.mul_re,
      hHermTrReal C A hC hA.isHermitian, hHermTrReal D B hD hB.isHermitian, mul_zero, sub_zero]
  have hTrAB : (Matrix.trace (A ⊗ₖ B)).re = (Matrix.trace A).re * (Matrix.trace B).re := by
    have hA_im : (Matrix.trace A).im = 0 := by
      simpa using hHermTrReal 1 A Matrix.isHermitian_one hA.isHermitian
    have hB_im : (Matrix.trace B).im = 0 := by
      simpa using hHermTrReal 1 B Matrix.isHermitian_one hB.isHermitian
    rw [Matrix.trace_kronecker, Complex.mul_re, hA_im, hB_im, mul_zero, sub_zero]
  have hc20_herm : TemporalTest.c20.IsHermitian := y_herm
  have hc21_herm : TemporalTest.c21.IsHermitian := z_herm
  have hExpand : (Matrix.trace (TemporalTest.chshOperator * (A ⊗ₖ B))).re =
      (Matrix.trace (TemporalTest.c10 * A)).re *
        ((Matrix.trace (TemporalTest.c20 * B)).re + (Matrix.trace (TemporalTest.c21 * B)).re) +
      (Matrix.trace (TemporalTest.c11 * A)).re *
        ((Matrix.trace (TemporalTest.c20 * B)).re - (Matrix.trace (TemporalTest.c21 * B)).re) := by
    rw [TemporalTest.chshOperator, Matrix.sub_mul, Matrix.add_mul, Matrix.add_mul,
      Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, Complex.sub_re, Complex.add_re,
      Complex.add_re, hMulRe _ _ c10_herm hc20_herm, hMulRe _ _ c10_herm hc21_herm,
      hMulRe _ _ c11_herm hc20_herm, hMulRe _ _ c11_herm hc21_herm]
    ring
  have ha10 := abs_trace_re_le_of_hermitian_involution TemporalTest.c10 A c10_herm c10_sq hA
  have ha11 := abs_trace_re_le_of_hermitian_involution TemporalTest.c11 A c11_herm c11_sq hA
  have hb20 := abs_trace_re_le_of_hermitian_involution TemporalTest.c20 B y_herm y_sq hB
  have hb21 := abs_trace_re_le_of_hermitian_involution TemporalTest.c21 B z_herm z_sq hB
  have hTrA_nn : 0 ≤ (Matrix.trace A).re := le_trans (abs_nonneg _) ha10
  have hTrB_nn : 0 ≤ (Matrix.trace B).re := le_trans (abs_nonneg _) hb20
  rw [hExpand, hTrAB]
  set x0 := (Matrix.trace (TemporalTest.c10 * A)).re
  set x1 := (Matrix.trace (TemporalTest.c11 * A)).re
  set y0 := (Matrix.trace (TemporalTest.c20 * B)).re
  set y1 := (Matrix.trace (TemporalTest.c21 * B)).re
  set tA := (Matrix.trace A).re
  set tB := (Matrix.trace B).re
  have htri : |x0 * (y0 + y1) + x1 * (y0 - y1)| ≤ |x0| * |y0 + y1| + |x1| * |y0 - y1| := by
    calc |x0 * (y0 + y1) + x1 * (y0 - y1)|
        ≤ |x0 * (y0 + y1)| + |x1 * (y0 - y1)| := abs_add_le _ _
      _ = |x0| * |y0 + y1| + |x1| * |y0 - y1| := by rw [abs_mul, abs_mul]
  have hstep1 : |x0| * |y0 + y1| + |x1| * |y0 - y1| ≤ tA * (|y0 + y1| + |y0 - y1|) := by
    nlinarith [abs_nonneg (y0 + y1), abs_nonneg (y0 - y1)]
  have hstep2 : |y0 + y1| + |y0 - y1| ≤ 2 * tB := by
    have h1 : |y0| ≤ tB := hb20
    have h2 : |y1| ≤ tB := hb21
    rw [abs_le] at h1 h2
    rcases le_total 0 (y0 + y1) with h1' | h1' <;>
    rcases le_total 0 (y0 - y1) with h2' | h2' <;>
    simp only [abs_of_nonneg, abs_of_nonpos, h1', h2'] <;> linarith
  have hstep3 : tA * (|y0 + y1| + |y0 - y1|) ≤ tA * (2 * tB) :=
    mul_le_mul_of_nonneg_left hstep2 hTrA_nn
  linarith

/-- Any finite sum of PSD product matrices `X = ∑ i, A_i ⊗ₖ B_i` with `0 < mass X` satisfies
`|conditionalCHSH X| ≤ 2`, contradicting `TO+` (`2 + 1/100 < |conditionalCHSH X|`). -/
theorem conditionalCHSH_le_two_of_pos_product_sum {ι : Type*} [Fintype ι]
    (A B : ι → CMatrix Qubit Qubit)
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (X : CMatrix Path Path) (hX : X = ∑ i : ι, A i ⊗ₖ B i)
    (hMass : 0 < TemporalTest.mass X) :
    |TemporalTest.conditionalCHSH X| ≤ 2 := by
  rw [TemporalTest.conditionalCHSH, abs_div, abs_of_pos hMass, div_le_iff₀ hMass]
  have hSum : (Matrix.trace (TemporalTest.chshOperator * X)).re =
      ∑ i : ι, (Matrix.trace (TemporalTest.chshOperator * (A i ⊗ₖ B i))).re := by
    rw [hX, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  have hMassSum : TemporalTest.mass X = ∑ i : ι, (Matrix.trace (A i ⊗ₖ B i)).re := by
    rw [TemporalTest.mass, hX, Matrix.trace_sum, Complex.re_sum]
  rw [hSum, hMassSum]
  exact le_trans (Finset.abs_sum_le_sum_abs _ _)
    (le_trans (Finset.sum_le_sum fun i _ => chsh_product_bound (A i) (B i) (hA i) (hB i))
      (le_of_eq (Finset.mul_sum _ _ _).symm))

/-- Explicit Kraus-branch form of `temporalSelected m m.point z` under `ZychPrimitiveLaw`:
writing `orderControl` in its spectral decomposition `∑ j, lam_j |φ_j⟩⟨φ_j|`, and
`orderProjector z = |ψ_z⟩⟨ψ_z|`, each branch `j` acts on `m.point.matter` via the operator
`K_{z,j} = (ψ_z 0) * (φ_j 0) * (L_{A0} ⊗ L_{B0}) + (ψ_z 1) * (φ_j 1) * (L_{A1} ⊗ L_{B1})`. -/
def temporalBranchOp (s : TemporalSource) (c0 c1 : ℂ) : CMatrix Path Path :=
  c0 • orderBranch s 0 + c1 • orderBranch s 1

private theorem orderProjector_eq_vecMulVec (z : Qubit) :
    ∃ ψ : Qubit → ℂ, TemporalTest.orderProjector z = Matrix.vecMulVec ψ (star ψ) := by
  fin_cases z
  · refine ⟨fun i => (Real.sqrt 2 : ℂ)⁻¹, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [TemporalTest.orderProjector, Classification.plusDensity, Matrix.vecMulVec_apply,
        ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · refine ⟨fun i => if i = 0 then (Real.sqrt 2 : ℂ)⁻¹ else -(Real.sqrt 2 : ℂ)⁻¹, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [TemporalTest.orderProjector, Classification.plusDensity, Matrix.vecMulVec_apply,
        ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;>
      ring

/-- Under `ZychPrimitiveLaw m.temporal`, `temporalSelected m m.point z` is a finite nonnegative
sum `∑ j, lam_j • (K_j * ω * K_jᴴ)` where `K_j = temporalBranchOp m.temporal c0_j c1_j` and
`lam_j ≥ 0`. -/
theorem temporalSelected_eq_branch_sum (m : Model) (hZych : ZychPrimitiveLaw m.temporal)
    (z : Qubit) :
    ∃ (lam : Qubit → ℝ) (c0 c1 : Qubit → ℂ),
      (∀ j, 0 ≤ lam j) ∧
      temporalSelected m m.point z =
        ∑ j : Qubit, (lam j : ℂ) •
          (temporalBranchOp m.temporal (c0 j) (c1 j) * m.point.matter.matrix *
            (temporalBranchOp m.temporal (c0 j) (c1 j))ᴴ) := by
  obtain ⟨ψ, hψ⟩ := orderProjector_eq_vecMulVec z
  let ρO := FrozenCarrier.orderControl m.core m.point
  have hOH : ρO.matrix.IsHermitian := ρO.positive.isHermitian
  let U : CMatrix Qubit Qubit := (hOH.eigenvectorUnitary : CMatrix Qubit Qubit)
  have hspec : ρO.matrix = U * Matrix.diagonal (fun j => (hOH.eigenvalues j : ℂ)) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hOH.spectral_theorem
  have hρO_sum : ρO.matrix =
      ∑ j : Qubit, (hOH.eigenvalues j : ℂ) • Matrix.vecMulVec (fun c => U c j) (star (fun c => U c j)) := by
    conv_lhs => rw [hspec]
    ext a b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    have hIn : ∀ x : Qubit,
        (∑ y : Qubit, U a y * (if y = x then (hOH.eigenvalues y : ℂ) else 0)) * star (U b x) =
        (hOH.eigenvalues x : ℂ) * (U a x * star (U b x)) := by
      intro x
      rw [Finset.sum_eq_single x]
      · simp; ring
      · intro y _ hyx; simp [hyx]
      · intro h; exact (h (Finset.mem_univ x)).elim
    simp_rw [hIn]
  -- Now expand temporalSelected m m.point z directly entry-by-entry
  refine ⟨hOH.eigenvalues, (fun j => star (ψ 0) * U 0 j), (fun j => star (ψ 1) * U 1 j),
    fun j => ρO.positive.eigenvalues_nonneg j, ?_⟩
  have hOp : m.temporal.operation = ControlledSchur.controlled (orderBranch m.temporal) := hZych.1
  have hEntry : ∀ p q : Path,
      temporalSelected m m.point z p q =
      ∑ a : Qubit, ∑ b : Qubit, ∑ c : Qubit,
        (TemporalTest.orderProjector z a b) * (TemporalTest.orderProjector z c a) *
        (ρO.matrix b c) *
        (orderBranch m.temporal b * m.point.matter.matrix * (orderBranch m.temporal c)ᴴ) p q := by
    intro p q
    simp only [temporalSelected, temporalDensity, Density.encode, Density.tensor,
      partialTraceRight, Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
      Prod.swap_prod_mk, hOp]
    -- Expand K * (W * (ρO ⊗ ω) * Wᴴ) * Kᴴ at ((p, a), (q, a))
    have hK_mul : ∀ (X : CMatrix (Qubit × Path) (Qubit × Path)) (a : Qubit),
        ((TemporalTest.orderProjector z ⊗ₖ (1 : CMatrix Path Path)) * X *
          (TemporalTest.orderProjector z ⊗ₖ (1 : CMatrix Path Path))ᴴ) (a, p) (a, q) =
        ∑ b : Qubit, ∑ c : Qubit,
          TemporalTest.orderProjector z a b * X (b, p) (c, q) *
          star (TemporalTest.orderProjector z a c) := by
      intro X a
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.conjTranspose_apply]
      rw [Fintype.sum_prod_type (f := fun x : Qubit × Path => _)]
      trans ∑ c : Qubit,
          (∑ b : Qubit, TemporalTest.orderProjector z a b * X (b, p) (c, q)) *
            star (TemporalTest.orderProjector z a c)
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single q]
        · simp only [ite_true, mul_one]
          congr 1
          rw [Fintype.sum_prod_type (f := fun y : Qubit × Path => _)]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single p]
          · simp
          · intro s _ hsp; simp [Ne.symm hsp]
          · intro h; exact (h (Finset.mem_univ p)).elim
        · intro r _ hrq; simp [hrq]
        · intro h; exact (h (Finset.mem_univ q)).elim
      · simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
    simp_rw [hK_mul]
    have hP_herm : ∀ c a : Qubit, star (TemporalTest.orderProjector z a c) =
        TemporalTest.orderProjector z c a := by
      intro c a
      rw [hψ]
      simp [Matrix.vecMulVec_apply, mul_comm]
    have hCtrl : ∀ b c : Qubit,
        (ControlledSchur.controlled (orderBranch m.temporal) *
          (ρO.matrix ⊗ₖ m.point.matter.matrix) *
          (ControlledSchur.controlled (orderBranch m.temporal))ᴴ) (b, p) (c, q) =
        ρO.matrix b c *
          (orderBranch m.temporal b * m.point.matter.matrix * (orderBranch m.temporal c)ᴴ) p q := by
      intro b c
      simp only [Matrix.mul_apply, ControlledSchur.controlled, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, apply_ite star, star_zero]
      rw [Fintype.sum_prod_type (f := fun x : Qubit × Path => _)]
      rw [Finset.sum_eq_single c]
      · simp only [ite_true]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Fintype.sum_prod_type (f := fun y : Qubit × Path => _)]
        rw [Finset.sum_eq_single b]
        · simp only [ite_true, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
        · intro e' _ he'b; simp [Ne.symm he'b]
        · intro h; exact (h (Finset.mem_univ b)).elim
      · intro d _ hdc
        apply Finset.sum_eq_zero
        intro r _
        simp [Ne.symm hdc]
      · intro h; exact (h (Finset.mem_univ c)).elim
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [hCtrl b c, hP_herm c a]
    ring
  ext p q
  rw [hEntry p q]
  conv_lhs => rw [hρO_sum, hψ]
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, temporalBranchOp, Matrix.add_mul, Matrix.mul_add, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Fin.sum_univ_two]
  have hψnorm : ∑ a : Qubit, ψ a * star (ψ a) = 1 := by
    have h1 : Matrix.trace (TemporalTest.orderProjector z) = 1 := by
      fin_cases z
      · simp [TemporalTest.orderProjector, Classification.plusDensity, Matrix.trace,
          Matrix.diag_apply]
      · simp [TemporalTest.orderProjector, Classification.plusDensity, Matrix.trace,
          Matrix.diag_apply]
        norm_num
    rw [hψ] at h1
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply] using h1
  rw [Fin.sum_univ_two] at hψnorm
  -- Collapse the `a` sum using `ψ 0 * star (ψ 0) + ψ 1 * star (ψ 1) = 1`!
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_mul', star_star]
  ring_nf
  have h1 : ψ 0 * star (ψ 0) = 1 - ψ 1 * star (ψ 1) := eq_sub_of_add_eq hψnorm
  linear_combination
    (star (ψ 0) * ψ 0 * U 0 0 * star (U 0 0) * hOH.eigenvalues 0 *
        (orderBranch m.temporal 0 * m.point.matter.matrix * (orderBranch m.temporal 0)ᴴ) p q +
      star (ψ 0) * ψ 0 * U 0 1 * star (U 0 1) * hOH.eigenvalues 1 *
        (orderBranch m.temporal 0 * m.point.matter.matrix * (orderBranch m.temporal 0)ᴴ) p q +
      star (ψ 0) * ψ 1 * U 0 0 * star (U 1 0) * hOH.eigenvalues 0 *
        (orderBranch m.temporal 0 * m.point.matter.matrix * (orderBranch m.temporal 1)ᴴ) p q +
      star (ψ 0) * ψ 1 * U 0 1 * star (U 1 1) * hOH.eigenvalues 1 *
        (orderBranch m.temporal 0 * m.point.matter.matrix * (orderBranch m.temporal 1)ᴴ) p q +
      star (ψ 1) * ψ 0 * U 1 0 * star (U 0 0) * hOH.eigenvalues 0 *
        (orderBranch m.temporal 1 * m.point.matter.matrix * (orderBranch m.temporal 0)ᴴ) p q +
      star (ψ 1) * ψ 0 * U 1 1 * star (U 0 1) * hOH.eigenvalues 1 *
        (orderBranch m.temporal 1 * m.point.matter.matrix * (orderBranch m.temporal 0)ᴴ) p q +
      star (ψ 1) * ψ 1 * U 1 0 * star (U 1 0) * hOH.eigenvalues 0 *
        (orderBranch m.temporal 1 * m.point.matter.matrix * (orderBranch m.temporal 1)ᴴ) p q +
      star (ψ 1) * ψ 1 * U 1 1 * star (U 1 1) * hOH.eigenvalues 1 *
        (orderBranch m.temporal 1 * m.point.matter.matrix * (orderBranch m.temporal 1)ᴴ) p q) * h1

/-- **TO+ Non-Separability Criterion:**
If `m` satisfies `TO+` (`temporalCompatible .pos m`), then there exists `z : Qubit` such that
`temporalSelected m m.point z` CANNOT be written as a finite sum of PSD product matrices! -/
theorem toPlus_not_pos_product_sum (m : Model) (hTO : temporalCompatible .pos m) :
    ∃ z : Qubit, ∀ {ι : Type*} [Fintype ι] (A B : ι → CMatrix Qubit Qubit),
      (∀ i, (A i).PosSemidef) → (∀ i, (B i).PosSemidef) →
      temporalSelected m m.point z ≠ ∑ i : ι, A i ⊗ₖ B i := by
  obtain ⟨z, hMass, hScore⟩ := hTO
  refine ⟨z, ?_⟩
  intro ι _ A B hA hB hEq
  have hMassPos : 0 < TemporalTest.mass (temporalSelected m m.point z) :=
    lt_of_lt_of_le (by norm_num [TemporalTest.branchSensitivity]) hMass
  have hLe := conditionalCHSH_le_two_of_pos_product_sum A B hA hB _ hEq hMassPos
  have hGt : (2 : ℝ) < |TemporalTest.conditionalCHSH (temporalSelected m m.point z)| := by
    have : (2 : ℝ) + TemporalTest.scoreError < |TemporalTest.conditionalCHSH (temporalSelected m m.point z)| := hScore
    have hErr : (0 : ℝ) < TemporalTest.scoreError := by norm_num [TemporalTest.scoreError]
    linarith
  linarith

/-- Helper: local chronological temporal branch at site A (`c = 0 → b1*a1`, `c = 1 → a1*b1`)
and site B (`c = 0 → b2*a2`, `c = 1 → a2*b2`). -/
def localBranchA (s : TemporalSource) (c : Qubit) : CMatrix Qubit Qubit :=
  if c = 0 then s.b1.matrix * s.a1.matrix else s.a1.matrix * s.b1.matrix

def localBranchB (s : TemporalSource) (c : Qubit) : CMatrix Qubit Qubit :=
  if c = 0 then s.b2.matrix * s.a2.matrix else s.a2.matrix * s.b2.matrix

theorem orderBranch_eq_kronecker (s : TemporalSource) (c : Qubit) :
    orderBranch s c = localBranchA s c ⊗ₖ localBranchB s c := by
  fin_cases c <;> rfl

/-- **TO+ Corollary 1 (Non-Proportional Local Temporal Branches):**
Under `TO+`, `ZychPrimitiveLaw`, and separable `m.point.matter`, neither site's two temporal
branches `L_{X0}, L_{X1}` can be proportional (`∀ μ : ℂ, L_{X0} ≠ μ • L_{X1}`). -/
theorem toPlus_branches_not_proportional (m : Model)
    (hTO : temporalCompatible .pos m) (hZych : ZychPrimitiveLaw m.temporal)
    (hSep : Classification.SeparableMatrix m.point.matter.matrix) :
    (∀ μ : ℂ, localBranchA m.temporal 0 ≠ μ • localBranchA m.temporal 1) ∧
    (∀ μ : ℂ, localBranchB m.temporal 0 ≠ μ • localBranchB m.temporal 1) := by
  obtain ⟨z, hNotProd⟩ := toPlus_not_pos_product_sum m hTO
  obtain ⟨lam, c0, c1, hlam, hSel⟩ := temporalSelected_eq_branch_sum m hZych z
  obtain ⟨n, p, α, β, hp, _, hω⟩ := hSep
  constructor
  · intro μ hProp
    apply hNotProd (ι := Qubit × Fin n)
      (A := fun ji => (lam ji.1 * p ji.2 : ℂ) •
        (localBranchA m.temporal 1 * (α ji.2).matrix * (localBranchA m.temporal 1)ᴴ))
      (B := fun ji =>
        ((c0 ji.1 * μ) • localBranchB m.temporal 0 + c1 ji.1 • localBranchB m.temporal 1) *
          (β ji.2).matrix *
        ((c0 ji.1 * μ) • localBranchB m.temporal 0 + c1 ji.1 • localBranchB m.temporal 1)ᴴ)
    · intro ⟨j, i⟩
      have h1 := ((α i).positive.mul_mul_conjTranspose_same (localBranchA m.temporal 1)).smul
        (mul_nonneg (hlam j) (hp i))
      rw [← Complex.ofReal_mul]
      simpa only [Complex.real_smul] using h1
    · intro ⟨j, i⟩
      exact (β i).positive.mul_mul_conjTranspose_same _
    · rw [hSel, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hOp : temporalBranchOp m.temporal (c0 j) (c1 j) =
          localBranchA m.temporal 1 ⊗ₖ
            ((c0 j * μ) • localBranchB m.temporal 0 + c1 j • localBranchB m.temporal 1) := by
        rw [temporalBranchOp, orderBranch_eq_kronecker, orderBranch_eq_kronecker, hProp]
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
        ring
      rw [hOp, hω, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Complex.real_smul, smul_eq_mul]
      ring
  · intro μ hProp
    apply hNotProd (ι := Qubit × Fin n)
      (A := fun ji => (lam ji.1 * p ji.2 : ℂ) •
        (((c0 ji.1 * μ) • localBranchA m.temporal 0 + c1 ji.1 • localBranchA m.temporal 1) *
          (α ji.2).matrix *
        ((c0 ji.1 * μ) • localBranchA m.temporal 0 + c1 ji.1 • localBranchA m.temporal 1)ᴴ))
      (B := fun ji =>
        localBranchB m.temporal 1 * (β ji.2).matrix * (localBranchB m.temporal 1)ᴴ)
    · intro ⟨j, i⟩
      have h1 := ((α i).positive.mul_mul_conjTranspose_same
        ((c0 j * μ) • localBranchA m.temporal 0 + c1 j • localBranchA m.temporal 1)).smul
        (mul_nonneg (hlam j) (hp i))
      rw [← Complex.ofReal_mul]
      simpa only [Complex.real_smul] using h1
    · intro ⟨j, i⟩
      exact (β i).positive.mul_mul_conjTranspose_same (localBranchB m.temporal 1)
    · rw [hSel, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hOp : temporalBranchOp m.temporal (c0 j) (c1 j) =
          ((c0 j * μ) • localBranchA m.temporal 0 + c1 j • localBranchA m.temporal 1) ⊗ₖ
            localBranchB m.temporal 1 := by
        rw [temporalBranchOp, orderBranch_eq_kronecker, orderBranch_eq_kronecker, hProp]
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
        ring
      rw [hOp, hω, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Complex.real_smul, smul_eq_mul]
      ring

/-- **TO+ Corollary 2 (Same-Ray Temporal Separability Obstruction):**
If `m.point.matter.matrix` is a finite sum `∑ i, |u_i⟩⟨u_i| ⊗ τ_i` with `τ_i.PosSemidef` such
that for EVERY `i`, `L_{A0} u_i` and `L_{A1} u_i` are collinear (`∃ μ_i, L_{A0} *ᵥ u_i = μ_i • (L_{A1} *ᵥ u_i)`),
then `TO+` is impossible! (Symmetrically on site B.)
This single 10-line theorem simultaneously gives:
- distinct branch outputs `L_{X0} r_X L_{X0}ᴴ ≠ L_{X1} r_X L_{X1}ᴴ` for product states `r_A ⊗ r_B`,
- exclusion of any `(1/2 • 1) ⊗ s_B` or `s_A ⊗ (1/2 • 1)` factor (`P7002` §3), AND
- crossed orbit dimension `dim S_× ≥ 3` for rank-2 states (`P7016` §2)! -/
theorem toPlus_not_same_ray_A (m : Model)
    (hTO : temporalCompatible .pos m) (hZych : ZychPrimitiveLaw m.temporal)
    {ι : Type*} [Fintype ι] (u : ι → Qubit → ℂ) (τ : ι → CMatrix Qubit Qubit)
    (hτ : ∀ i, (τ i).PosSemidef)
    (hω : m.point.matter.matrix = ∑ i : ι, Matrix.vecMulVec (u i) (star (u i)) ⊗ₖ τ i)
    (hSameRay : ∀ i, ∃ μ : ℂ,
      (localBranchA m.temporal 0).mulVec (u i) = μ • (localBranchA m.temporal 1).mulVec (u i)) :
    False := by
  obtain ⟨z, hNotProd⟩ := toPlus_not_pos_product_sum m hTO
  obtain ⟨lam, c0, c1, hlam, hSel⟩ := temporalSelected_eq_branch_sum m hZych z
  choose μ hμ using hSameRay
  apply hNotProd (ι := Qubit × ι)
    (A := fun ji => (lam ji.1 : ℂ) •
      Matrix.vecMulVec ((localBranchA m.temporal 1).mulVec (u ji.2))
        (star ((localBranchA m.temporal 1).mulVec (u ji.2))))
    (B := fun ji =>
      ((c0 ji.1 * μ ji.2) • localBranchB m.temporal 0 + c1 ji.1 • localBranchB m.temporal 1) *
        τ ji.2 *
      ((c0 ji.1 * μ ji.2) • localBranchB m.temporal 0 + c1 ji.1 • localBranchB m.temporal 1)ᴴ)
  · intro ⟨j, i⟩
    have h1 := (Matrix.posSemidef_vecMulVec_self_star
      ((localBranchA m.temporal 1).mulVec (u i))).smul (hlam j)
    simpa only [Complex.real_smul] using h1
  · intro ⟨j, i⟩
    apply (hτ i).mul_mul_conjTranspose_same
  · rw [hSel, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hω, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    -- Show K_j * (|u_i⟩⟨u_i| ⊗ τ_i) * K_jᴴ = |L_{A1} u_i⟩⟨L_{A1} u_i| ⊗ (B_eff * τ_i * B_effᴴ)
    have hStep :
        temporalBranchOp m.temporal (c0 j) (c1 j) *
          (Matrix.vecMulVec (u i) (star (u i)) ⊗ₖ τ i) *
          (temporalBranchOp m.temporal (c0 j) (c1 j))ᴴ =
        Matrix.vecMulVec ((localBranchA m.temporal 1).mulVec (u i))
            (star ((localBranchA m.temporal 1).mulVec (u i))) ⊗ₖ
          (((c0 j * μ i) • localBranchB m.temporal 0 + c1 j • localBranchB m.temporal 1) *
            τ i *
            ((c0 j * μ i) • localBranchB m.temporal 0 + c1 j • localBranchB m.temporal 1)ᴴ) := by
      have hLA : ∀ (L : CMatrix Qubit Qubit),
          L * Matrix.vecMulVec (u i) (star (u i)) = Matrix.vecMulVec (L.mulVec (u i)) (star (u i)) := by
        intro L; ext a b
        simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
        ring
      have hMulVec : ∀ (L1 L2 : CMatrix Qubit Qubit),
          L1 * Matrix.vecMulVec (u i) (star (u i)) * L2ᴴ =
          Matrix.vecMulVec (L1.mulVec (u i)) (star (L2.mulVec (u i))) := by
        intro L1 L2; rw [hLA L1]; ext a b
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hExpand : ∀ (A0 A1 B0 B1 : CMatrix Qubit Qubit),
          (A0 ⊗ₖ B0 + A1 ⊗ₖ B1) * (Matrix.vecMulVec (u i) (star (u i)) ⊗ₖ τ i) *
            (A0 ⊗ₖ B0 + A1 ⊗ₖ B1)ᴴ =
          (A0 * Matrix.vecMulVec (u i) (star (u i)) * A0ᴴ) ⊗ₖ (B0 * τ i * B0ᴴ) +
          (A0 * Matrix.vecMulVec (u i) (star (u i)) * A1ᴴ) ⊗ₖ (B0 * τ i * B1ᴴ) +
          (A1 * Matrix.vecMulVec (u i) (star (u i)) * A0ᴴ) ⊗ₖ (B1 * τ i * B0ᴴ) +
          (A1 * Matrix.vecMulVec (u i) (star (u i)) * A1ᴴ) ⊗ₖ (B1 * τ i * B1ᴴ) := by
        intro A0 A1 B0 B1
        rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
          Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker]
        simp only [← Matrix.mul_kronecker_mul]
        abel
      have hK_eq : temporalBranchOp m.temporal (c0 j) (c1 j) =
          localBranchA m.temporal 0 ⊗ₖ (c0 j • localBranchB m.temporal 0) +
          localBranchA m.temporal 1 ⊗ₖ (c1 j • localBranchB m.temporal 1) := by
        rw [temporalBranchOp, orderBranch_eq_kronecker, orderBranch_eq_kronecker]
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
        ring
      rw [hK_eq, hExpand, hMulVec, hMulVec, hMulVec, hMulVec, hμ i]
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
        Pi.star_apply, smul_eq_mul, star_mul', Matrix.add_mul, Matrix.mul_add, Matrix.conjTranspose_add,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.smul_apply]
      ring
    rw [hStep]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
    ring

theorem toPlus_not_same_ray_B (m : Model)
    (hTO : temporalCompatible .pos m) (hZych : ZychPrimitiveLaw m.temporal)
    {ι : Type*} [Fintype ι] (σ : ι → CMatrix Qubit Qubit) (v : ι → Qubit → ℂ)
    (hσ : ∀ i, (σ i).PosSemidef)
    (hω : m.point.matter.matrix = ∑ i : ι, σ i ⊗ₖ Matrix.vecMulVec (v i) (star (v i)))
    (hSameRay : ∀ i, ∃ μ : ℂ,
      (localBranchB m.temporal 0).mulVec (v i) = μ • (localBranchB m.temporal 1).mulVec (v i)) :
    False := by
  obtain ⟨z, hNotProd⟩ := toPlus_not_pos_product_sum m hTO
  obtain ⟨lam, c0, c1, hlam, hSel⟩ := temporalSelected_eq_branch_sum m hZych z
  choose μ hμ using hSameRay
  apply hNotProd (ι := Qubit × ι)
    (A := fun ji => (lam ji.1 : ℂ) •
      (((c0 ji.1 * μ ji.2) • localBranchA m.temporal 0 + c1 ji.1 • localBranchA m.temporal 1) *
        σ ji.2 *
        ((c0 ji.1 * μ ji.2) • localBranchA m.temporal 0 + c1 ji.1 • localBranchA m.temporal 1)ᴴ))
    (B := fun ji =>
      Matrix.vecMulVec ((localBranchB m.temporal 1).mulVec (v ji.2))
        (star ((localBranchB m.temporal 1).mulVec (v ji.2))))
  · intro ⟨j, i⟩
    have h1 := ((hσ i).mul_mul_conjTranspose_same
      ((c0 j * μ i) • localBranchA m.temporal 0 + c1 j • localBranchA m.temporal 1)).smul (hlam j)
    simpa only [Complex.real_smul] using h1
  · intro ⟨j, i⟩
    exact Matrix.posSemidef_vecMulVec_self_star ((localBranchB m.temporal 1).mulVec (v i))
  · rw [hSel, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hω, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hStep :
        temporalBranchOp m.temporal (c0 j) (c1 j) *
          (σ i ⊗ₖ Matrix.vecMulVec (v i) (star (v i))) *
          (temporalBranchOp m.temporal (c0 j) (c1 j))ᴴ =
        (((c0 j * μ i) • localBranchA m.temporal 0 + c1 j • localBranchA m.temporal 1) *
            σ i *
            ((c0 j * μ i) • localBranchA m.temporal 0 + c1 j • localBranchA m.temporal 1)ᴴ) ⊗ₖ
          Matrix.vecMulVec ((localBranchB m.temporal 1).mulVec (v i))
            (star ((localBranchB m.temporal 1).mulVec (v i))) := by
      have hLB : ∀ (L : CMatrix Qubit Qubit),
          L * Matrix.vecMulVec (v i) (star (v i)) = Matrix.vecMulVec (L.mulVec (v i)) (star (v i)) := by
        intro L; ext a b
        simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
        ring
      have hMulVec : ∀ (L1 L2 : CMatrix Qubit Qubit),
          L1 * Matrix.vecMulVec (v i) (star (v i)) * L2ᴴ =
          Matrix.vecMulVec (L1.mulVec (v i)) (star (L2.mulVec (v i))) := by
        intro L1 L2; rw [hLB L1]; ext a b
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hExpand : ∀ (A0 A1 B0 B1 : CMatrix Qubit Qubit),
          (A0 ⊗ₖ B0 + A1 ⊗ₖ B1) * (σ i ⊗ₖ Matrix.vecMulVec (v i) (star (v i))) *
            (A0 ⊗ₖ B0 + A1 ⊗ₖ B1)ᴴ =
          (A0 * σ i * A0ᴴ) ⊗ₖ (B0 * Matrix.vecMulVec (v i) (star (v i)) * B0ᴴ) +
          (A0 * σ i * A1ᴴ) ⊗ₖ (B0 * Matrix.vecMulVec (v i) (star (v i)) * B1ᴴ) +
          (A1 * σ i * A0ᴴ) ⊗ₖ (B1 * Matrix.vecMulVec (v i) (star (v i)) * B0ᴴ) +
          (A1 * σ i * A1ᴴ) ⊗ₖ (B1 * Matrix.vecMulVec (v i) (star (v i)) * B1ᴴ) := by
        intro A0 A1 B0 B1
        rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
          Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker]
        simp only [← Matrix.mul_kronecker_mul]
        abel
      have hK_eq : temporalBranchOp m.temporal (c0 j) (c1 j) =
          (c0 j • localBranchA m.temporal 0) ⊗ₖ localBranchB m.temporal 0 +
          (c1 j • localBranchA m.temporal 1) ⊗ₖ localBranchB m.temporal 1 := by
        rw [temporalBranchOp, orderBranch_eq_kronecker, orderBranch_eq_kronecker]
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
        ring
      rw [hK_eq, hExpand, hMulVec, hMulVec, hMulVec, hMulVec, hμ i]
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
        Pi.star_apply, smul_eq_mul, star_mul', Matrix.add_mul, Matrix.mul_add, Matrix.conjTranspose_add,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.smul_apply]
      ring
    rw [hStep]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
    ring

end QFTBareWordAndTOPlus

/-! ### Section 1B: Signed-Word Group Closure, `QFTContext`, `swap`, and `IsPSDProductSum` -/

section QFTContextAndGroup

/-- Signed native circuit on `Whole (Qubit × Fin rest)`: `true` applies generator `c`, `false`
applies its adjoint `(reindexedCircuit m e [c])ᴴ`. Rightmost-first matching `ProcessEmbedding.circuit`. -/
def signedCircuit (m : Model) {rest : ℕ}
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) :
    List (Fin m.core.primitiveCount × Bool) →
    CMatrix (Whole (Qubit × Fin rest)) (Whole (Qubit × Fin rest))
  | [] => 1
  | (c, true) :: s => signedCircuit m e s * reindexedCircuit m e [c]
  | (c, false) :: s => signedCircuit m e s * (reindexedCircuit m e [c])ᴴ

theorem signedCircuit_append (m : Model) {rest : ℕ}
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (u v : List (Fin m.core.primitiveCount × Bool)) :
    signedCircuit m e (u ++ v) = signedCircuit m e v * signedCircuit m e u := by
  induction u with
  | nil => simp [signedCircuit]
  | cons a u ih =>
    rcases a with ⟨c, b⟩
    cases b <;> simp only [List.cons_append, signedCircuit, ih, Matrix.mul_assoc]

theorem signedCircuit_unitary (m : Model) {rest : ℕ}
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (s : List (Fin m.core.primitiveCount × Bool)) :
    (signedCircuit m e s)ᴴ * signedCircuit m e s = 1 ∧
    signedCircuit m e s * (signedCircuit m e s)ᴴ = 1 := by
  induction s with
  | nil => simp [signedCircuit]
  | cons a s ih =>
    rcases a with ⟨c, b⟩
    have hU := reindexedCircuit_unitary m e [c]
    cases b
    · simp only [signedCircuit]
      have h1 : (signedCircuit m e s * (reindexedCircuit m e [c])ᴴ)ᴴ *
          (signedCircuit m e s * (reindexedCircuit m e [c])ᴴ) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
          ← Matrix.mul_assoc (signedCircuit m e s)ᴴ, ih.1, Matrix.one_mul, hU.2]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
    · simp only [signedCircuit]
      have h1 : (signedCircuit m e s * reindexedCircuit m e [c])ᴴ *
          (signedCircuit m e s * reindexedCircuit m e [c]) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc (signedCircuit m e s)ᴴ, ih.1, Matrix.one_mul, hU.1]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩

theorem reindexedCircuit_nil (m : Model) {rest : ℕ}
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) :
    reindexedCircuit m e [] = 1 := by
  simp only [reindexedCircuit, ProcessEmbedding.circuit]
  exact Matrix.submatrix_one_equiv (Equiv.prodCongr (Equiv.refl Path) e.symm)

theorem signedCircuit_all_true (m : Model) {rest : ℕ}
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (u : List (Fin m.core.primitiveCount)) :
    signedCircuit m e (u.map fun c => (c, true)) = reindexedCircuit m e u := by
  induction u with
  | nil =>
    simp only [List.map_nil, signedCircuit, reindexedCircuit_nil]
  | cons c u ih =>
    simp only [List.map_cons, signedCircuit, ih]
    have hsplit : c :: u = [c] ++ u := rfl
    rw [hsplit, reindexedCircuit_append]

theorem signedCircuit_replicate_true (m : Model) {rest : ℕ}
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (c : Fin m.core.primitiveCount) (k : ℕ) :
    signedCircuit m e (List.replicate k (c, true)) = (reindexedCircuit m e [c]) ^ k := by
  induction k with
  | zero => simp [signedCircuit]
  | succ k ih =>
    simp only [List.replicate_succ, signedCircuit, ih, pow_succ]

theorem signedCircuit_inv (m : Model) {rest : ℕ}
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (s : List (Fin m.core.primitiveCount × Bool)) :
    signedCircuit m e (s.reverse.map fun p => (p.1, !p.2)) = (signedCircuit m e s)ᴴ := by
  induction s with
  | nil => simp [signedCircuit]
  | cons a s ih =>
    rcases a with ⟨c, b⟩
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      signedCircuit_append, ih]
    cases b <;> simp [signedCircuit]

private def countFalse {α : Type*} : List (α × Bool) → ℕ
  | [] => 0
  | (_, true) :: s => countFalse s
  | (_, false) :: s => countFalse s + 1

private theorem countFalse_append {α : Type*} (u v : List (α × Bool)) :
    countFalse (u ++ v) = countFalse u + countFalse v := by
  induction u with
  | nil => simp [countFalse]
  | cons a u ih =>
    rcases a with ⟨c, b⟩
    cases b
    · simp only [List.cons_append, countFalse, ih]; omega
    · simp only [List.cons_append, countFalse, ih]

private theorem countFalse_replicate_true {α : Type*} (c : α) (k : ℕ) :
    countFalse (List.replicate k (c, true)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, countFalse] using ih

private theorem eq_map_true_of_countFalse_eq_zero {α : Type*} (s : List (α × Bool))
    (h : countFalse s = 0) :
    s = (s.map Prod.fst).map fun c => (c, true) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rcases a with ⟨c, b⟩
    cases b
    · simp [countFalse] at h
    · simp only [countFalse] at h
      simp only [List.map_cons]
      exact congrArg ((c, true) :: ·) (ih h)

private theorem exists_split_false_of_countFalse_succ {α : Type*} (s : List (α × Bool))
    {k : ℕ} (h : countFalse s = k + 1) :
    ∃ s₁ c s₂, s = s₁ ++ (c, false) :: s₂ ∧ countFalse s₁ + countFalse s₂ = k := by
  induction s with
  | nil => simp [countFalse] at h
  | cons a s ih =>
    rcases a with ⟨c, b⟩
    cases b
    · simp only [countFalse] at h
      exact ⟨[], c, s, rfl, by simp [countFalse]; omega⟩
    · simp only [countFalse] at h
      obtain ⟨s₁, c', s₂, hs, hk⟩ := ih h
      exact ⟨(c, true) :: s₁, c', s₂, by simp [hs], by simpa [countFalse] using hk⟩

/-- **`.qft` Signed-Word Group Annihilation Theorem:**
Extends `qft_bare_word_annihilation` from forward words to the FULL unitary group generated by
`m.core.alphabet` AND their inverses (via `inverse_word_annihilation_of_forward_powers` and
induction on the number of adjoint generators). -/
theorem qft_signed_word_annihilation (m : Model) {rest : ℕ}
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (hDirect : m.core.direct = none) (hBg : m.core.background = .qft)
    (hMed : m.domain.mediator = none) (hOrder : m.core.order = .shared rest e)
    (hMatterSel : selected m.domain.matter m.point.matter)
    (hTargetSel : selected m.domain.target ⟨m.point.target, m.point.target_normalized⟩)
    (hDyn : DynamicsThroughG m)
    (s : List (Fin m.core.primitiveCount × Bool))
    (X : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))
    (hX : ∀ c : Qubit, Matrix.trace (orderProj c * X) = 0) :
    partialTraceRight
      (signedCircuit m e s * (m.point.matter.matrix ⊗ₖ X) * (signedCircuit m e s)ᴴ) = 0 := by
  suffices hInd : ∀ k : ℕ, ∀ s : List (Fin m.core.primitiveCount × Bool), countFalse s = k →
      partialTraceRight
        (signedCircuit m e s * (m.point.matter.matrix ⊗ₖ X) * (signedCircuit m e s)ᴴ) = 0 from
    hInd (countFalse s) s rfl
  intro k
  induction k with
  | zero =>
    intro s hs
    have hmap := eq_map_true_of_countFalse_eq_zero s hs
    rw [hmap, signedCircuit_all_true]
    exact qft_bare_word_annihilation m e hDirect hBg hMed hOrder hMatterSel hTargetSel hDyn
      (s.map Prod.fst) X hX
  | succ k ih =>
    intro s hs
    obtain ⟨s₁, c, s₂, rfl, hk⟩ := exists_split_false_of_countFalse_succ s hs
    have hU := reindexedCircuit_unitary m e [c]
    have hPow : ∀ n : ℕ,
        partialTraceRightLinear (Qubit × Fin rest)
          ((signedCircuit m e s₂ * (reindexedCircuit m e [c]) ^ n) *
            (signedCircuit m e s₁ * (m.point.matter.matrix ⊗ₖ X) * (signedCircuit m e s₁)ᴴ) *
            (signedCircuit m e s₂ * (reindexedCircuit m e [c]) ^ n)ᴴ) = 0 := by
      intro n
      let s' := s₁ ++ List.replicate n (c, true) ++ s₂
      have hs' : countFalse s' = k := by
        simp only [s', countFalse_append, countFalse_replicate_true, add_zero, hk]
      have hcirc : signedCircuit m e s' =
          signedCircuit m e s₂ * (reindexedCircuit m e [c]) ^ n * signedCircuit m e s₁ := by
        simp only [s', signedCircuit_append, signedCircuit_replicate_true, Matrix.mul_assoc]
      have h0 := ih s' hs'
      rw [hcirc] at h0
      simp only [partialTraceRightLinear, LinearMap.coe_mk, AddHom.coe_mk]
      simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h0
    have hInv := inverse_word_annihilation_of_forward_powers
      (reindexedCircuit m e [c]) (signedCircuit m e s₂) hU.2 hU.1
      (partialTraceRightLinear (Qubit × Fin rest))
      (signedCircuit m e s₁ * (m.point.matter.matrix ⊗ₖ X) * (signedCircuit m e s₁)ᴴ) hPow
    have hcircS : signedCircuit m e (s₁ ++ (c, false) :: s₂) =
        signedCircuit m e s₂ * (reindexedCircuit m e [c])ᴴ * signedCircuit m e s₁ := by
      simp only [signedCircuit_append, signedCircuit, Matrix.mul_assoc]
    rw [hcircS]
    simp only [partialTraceRightLinear, LinearMap.coe_mk, AddHom.coe_mk] at hInv
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using hInv

/-! #### `IsPSDProductSum`: Unnormalized Separable Cone Implying PPT -/

/-- A two-qubit matrix is a finite sum of PSD product matrices `∑ i, A_i ⊗ₖ B_i`.
Every such matrix is immediately PPT (`(partialTranspose R).PosSemidef`). -/
def IsPSDProductSum (R : CMatrix Path Path) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (A B : ι → CMatrix Qubit Qubit),
    (∀ i, (A i).PosSemidef) ∧ (∀ i, (B i).PosSemidef) ∧ R = ∑ i : ι, A i ⊗ₖ B i

theorem isPSDProductSum_ppt {R : CMatrix Path Path} (hR : IsPSDProductSum R) :
    (Classification.partialTranspose R).PosSemidef := by
  obtain ⟨ι, _, A, B, hA, hB, rfl⟩ := hR
  rw [Classification.partialTranspose_sum]
  apply Matrix.posSemidef_sum
  intro i _
  rw [Classification.partialTranspose_kronecker]
  exact (hA i).kronecker (hB i).transpose

theorem isPSDProductSum_zero : IsPSDProductSum (0 : CMatrix Path Path) :=
  ⟨PEmpty, inferInstance, PEmpty.elim, PEmpty.elim, fun i => i.elim, fun i => i.elim, by simp⟩

theorem isPSDProductSum_single {A B : CMatrix Qubit Qubit}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : IsPSDProductSum (A ⊗ₖ B) :=
  ⟨Unit, inferInstance, fun _ => A, fun _ => B, fun _ => hA, fun _ => hB, by simp⟩

theorem isPSDProductSum_add {R₁ R₂ : CMatrix Path Path}
    (h₁ : IsPSDProductSum R₁) (h₂ : IsPSDProductSum R₂) : IsPSDProductSum (R₁ + R₂) := by
  obtain ⟨ι₁, _, A₁, B₁, hA₁, hB₁, rfl⟩ := h₁
  obtain ⟨ι₂, _, A₂, B₂, hA₂, hB₂, rfl⟩ := h₂
  refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim A₁ A₂, Sum.elim B₁ B₂, ?_, ?_, ?_⟩
  · rintro (i | j); exact hA₁ i; exact hA₂ j
  · rintro (i | j); exact hB₁ i; exact hB₂ j
  · rw [Fintype.sum_sum_type]; rfl

theorem isPSDProductSum_smul {R : CMatrix Path Path} {c : ℝ} (hc : 0 ≤ c)
    (hR : IsPSDProductSum R) : IsPSDProductSum ((c : ℂ) • R) := by
  obtain ⟨ι, _, A, B, hA, hB, rfl⟩ := hR
  refine ⟨ι, inferInstance, fun i => (c : ℂ) • A i, B, ?_, hB, ?_⟩
  · intro i
    have h1 := (hA i).smul hc
    simpa only [Complex.real_smul] using h1
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
    ring

theorem isPSDProductSum_of_separable {R : CMatrix Path Path}
    (hSep : Classification.SeparableMatrix R) : IsPSDProductSum R := by
  obtain ⟨n, p, α, β, hp, _, hR⟩ := hSep
  refine ⟨Fin n, inferInstance, fun i => (p i : ℂ) • (α i).matrix, fun i => (β i).matrix,
    ?_, fun i => (β i).positive, ?_⟩
  · intro i
    have h1 := (α i).positive.smul (hp i)
    simpa only [Complex.real_smul] using h1
  · rw [hR]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Complex.real_smul, smul_eq_mul]
    ring

theorem isPSDProductSum_conj_local {R : CMatrix Path Path}
    (UA UB : CMatrix Qubit Qubit) (hR : IsPSDProductSum R) :
    IsPSDProductSum ((UA ⊗ₖ UB) * R * (UA ⊗ₖ UB)ᴴ) := by
  obtain ⟨ι, _, A, B, hA, hB, rfl⟩ := hR
  refine ⟨ι, inferInstance, fun i => UA * A i * UAᴴ, fun i => UB * B i * UBᴴ,
    fun i => (hA i).mul_mul_conjTranspose_same UA,
    fun i => (hB i).mul_mul_conjTranspose_same UB, ?_⟩
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

/-! #### Local Gate Lifts & Exact A ↔ B Symmetry (`QFTContext`) -/

/-- Lift a local A–mediator matrix `U` on `Qubit × M` to `Whole M = (Qubit × Qubit) × M`,
acting as identity on site B. -/
def localLiftA {M : Type*} (U : CMatrix (Qubit × M) (Qubit × M)) :
    CMatrix (Whole M) (Whole M) :=
  ((1 : CMatrix Qubit Qubit) ⊗ₖ U).submatrix agLayout agLayout

/-- Lift a local B–mediator matrix `U` on `Qubit × M` to `Whole M = (Qubit × Qubit) × M`,
acting as identity on site A. -/
def localLiftB {M : Type*} (U : CMatrix (Qubit × M) (Qubit × M)) :
    CMatrix (Whole M) (Whole M) :=
  ((1 : CMatrix Qubit Qubit) ⊗ₖ U).submatrix bgLayout bgLayout

@[simp] theorem localLiftA_apply {M : Type*} (U : CMatrix (Qubit × M) (Qubit × M))
    (a1 b1 a2 b2 : Qubit) (m1 m2 : M) :
    localLiftA U ((a1, b1), m1) ((a2, b2), m2) =
      (if b1 = b2 then (1 : ℂ) else 0) * U (a1, m1) (a2, m2) := by
  simp [localLiftA, agLayout, Matrix.one_apply]

@[simp] theorem localLiftB_apply {M : Type*} (U : CMatrix (Qubit × M) (Qubit × M))
    (a1 b1 a2 b2 : Qubit) (m1 m2 : M) :
    localLiftB U ((a1, b1), m1) ((a2, b2), m2) =
      (if a1 = a2 then (1 : ℂ) else 0) * U (b1, m1) (b2, m2) := by
  simp [localLiftB, bgLayout, Matrix.one_apply]

theorem localLiftA_kronecker {M : Type*} (QA : CMatrix Qubit Qubit) (WM : CMatrix M M) :
    localLiftA (QA ⊗ₖ WM) = (QA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ WM := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [localLiftA_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]; ring

theorem localLiftB_kronecker {M : Type*} (QB : CMatrix Qubit Qubit) (WM : CMatrix M M) :
    localLiftB (QB ⊗ₖ WM) = ((1 : CMatrix Qubit Qubit) ⊗ₖ QB) ⊗ₖ WM := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [localLiftB_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]; ring

theorem localLiftA_comm_siteB {M : Type*} [Fintype M] [DecidableEq M]
    (U : CMatrix (Qubit × M) (Qubit × M)) (UB : CMatrix Qubit Qubit) :
    localLiftA U * (((1 : CMatrix Qubit Qubit) ⊗ₖ UB) ⊗ₖ (1 : CMatrix M M)) =
      (((1 : CMatrix Qubit Qubit) ⊗ₖ UB) ⊗ₖ (1 : CMatrix M M)) * localLiftA U := by
  ext ⟨⟨a1, d1⟩, m1⟩ ⟨⟨a2, d2⟩, m2⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    localLiftA_apply]
  rw [Finset.sum_eq_single a2]
  · rw [Finset.sum_eq_single d1]
    · rw [Finset.sum_eq_single m2]
      · rw [Finset.sum_eq_single a1]
        · rw [Finset.sum_eq_single d2]
          · rw [Finset.sum_eq_single m1]
            · simp; ring
            · intro m _ hm; simp [Ne.symm hm]
            · intro h; exact (h (Finset.mem_univ m1)).elim
          · intro d _ hd; apply Finset.sum_eq_zero; intro m _; simp [hd]
          · intro h; exact (h (Finset.mem_univ d2)).elim
        · intro a _ ha; apply Finset.sum_eq_zero; intro d _; apply Finset.sum_eq_zero; intro m _; simp [Ne.symm ha]
        · intro h; exact (h (Finset.mem_univ a1)).elim
      · intro m _ hm; simp [hm]
      · intro h; exact (h (Finset.mem_univ m2)).elim
    · intro d _ hd; apply Finset.sum_eq_zero; intro m _; simp [Ne.symm hd]
    · intro h; exact (h (Finset.mem_univ d1)).elim
  · intro a _ ha; apply Finset.sum_eq_zero; intro d _; apply Finset.sum_eq_zero; intro m _; simp [ha]
  · intro h; exact (h (Finset.mem_univ a2)).elim

theorem localLiftB_comm_siteA {M : Type*} [Fintype M] [DecidableEq M]
    (U : CMatrix (Qubit × M) (Qubit × M)) (UA : CMatrix Qubit Qubit) :
    ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M)) * localLiftB U =
      localLiftB U * ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M)) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    localLiftB_apply]
  rw [Finset.sum_eq_single a2]
  · rw [Finset.sum_eq_single b1]
    · rw [Finset.sum_eq_single m1]
      · rw [Finset.sum_eq_single a1]
        · rw [Finset.sum_eq_single b2]
          · rw [Finset.sum_eq_single m2]
            · simp; ring
            · intro m _ hm; simp [hm]
            · intro h; exact (h (Finset.mem_univ m2)).elim
          · intro b _ hb; apply Finset.sum_eq_zero; intro m _; simp [hb]
          · intro h; exact (h (Finset.mem_univ b2)).elim
        · intro x _ hx; apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro m _; simp [Ne.symm hx]
        · intro h; exact (h (Finset.mem_univ a1)).elim
      · intro m _ hm; simp [Ne.symm hm]
      · intro h; exact (h (Finset.mem_univ m1)).elim
    · intro b _ hb; apply Finset.sum_eq_zero; intro m _; simp [Ne.symm hb]
    · intro h; exact (h (Finset.mem_univ b1)).elim
  · intro x _ hx; apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro m _; simp [hx]
  · intro h; exact (h (Finset.mem_univ a2)).elim

/-- Swap the two matter qubits `A ↔ B` on `Path = Qubit × Qubit`. -/
def swapPathMatrix (R : CMatrix Path Path) : CMatrix Path Path :=
  R.submatrix (Equiv.prodComm Qubit Qubit) (Equiv.prodComm Qubit Qubit)

/-- Swap the two matter qubits `A ↔ B` on `Whole M = Path × M`. -/
def swapWholeEquiv (M : Type*) : Whole M ≃ Whole M :=
  Equiv.prodCongr (Equiv.prodComm Qubit Qubit) (Equiv.refl M)

def swapWholeMatrix {M : Type*} (W : CMatrix (Whole M) (Whole M)) :
    CMatrix (Whole M) (Whole M) :=
  W.submatrix (swapWholeEquiv M) (swapWholeEquiv M)

theorem swapWholeMatrix_involutive {M : Type*} (W : CMatrix (Whole M) (Whole M)) :
    swapWholeMatrix (swapWholeMatrix W) = W := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩; rfl

theorem swapWholeMatrix_one {M : Type*} [DecidableEq M] :
    swapWholeMatrix (1 : CMatrix (Whole M) (Whole M)) = 1 :=
  Matrix.submatrix_one_equiv (swapWholeEquiv M)

theorem swapWholeMatrix_mul {M : Type*} [Fintype M] [DecidableEq M]
    (W₁ W₂ : CMatrix (Whole M) (Whole M)) :
    swapWholeMatrix (W₁ * W₂) = swapWholeMatrix W₁ * swapWholeMatrix W₂ :=
  (Matrix.submatrix_mul_equiv W₁ W₂ _ (swapWholeEquiv M) _).symm

theorem swapWholeMatrix_conjTranspose {M : Type*} (W : CMatrix (Whole M) (Whole M)) :
    swapWholeMatrix Wᴴ = (swapWholeMatrix W)ᴴ :=
  (Matrix.conjTranspose_submatrix W _ _).symm

theorem swapPathMatrix_involutive (R : CMatrix Path Path) :
    swapPathMatrix (swapPathMatrix R) = R := by
  ext ⟨a, b⟩ ⟨c, d⟩; rfl

theorem swapPathMatrix_kronecker (A B : CMatrix Qubit Qubit) :
    swapPathMatrix (A ⊗ₖ B) = B ⊗ₖ A := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [swapPathMatrix, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, mul_comm]

theorem isPSDProductSum_swap {R : CMatrix Path Path} (hR : IsPSDProductSum R) :
    IsPSDProductSum (swapPathMatrix R) := by
  obtain ⟨ι, _, A, B, hA, hB, rfl⟩ := hR
  refine ⟨ι, inferInstance, B, A, hB, hA, ?_⟩
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [swapPathMatrix, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_comm]

theorem localLiftA_swap {M : Type*} (U : CMatrix (Qubit × M) (Qubit × M)) :
    swapWholeMatrix (localLiftA U) = localLiftB U := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩; rfl

theorem localLiftB_swap {M : Type*} (U : CMatrix (Qubit × M) (Qubit × M)) :
    swapWholeMatrix (localLiftB U) = localLiftA U := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩; rfl

theorem localLiftA_mul {M : Type*} [Fintype M] [DecidableEq M]
    (U V : CMatrix (Qubit × M) (Qubit × M)) :
    localLiftA U * localLiftA V = localLiftA (U * V) := by
  simp only [localLiftA, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem localLiftB_mul {M : Type*} [Fintype M] [DecidableEq M]
    (U V : CMatrix (Qubit × M) (Qubit × M)) :
    localLiftB U * localLiftB V = localLiftB (U * V) := by
  simp only [localLiftB, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem localLiftA_conjTranspose {M : Type*} (U : CMatrix (Qubit × M) (Qubit × M)) :
    (localLiftA U)ᴴ = localLiftA Uᴴ := by
  simp only [localLiftA, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

theorem localLiftB_conjTranspose {M : Type*} (U : CMatrix (Qubit × M) (Qubit × M)) :
    (localLiftB U)ᴴ = localLiftB Uᴴ := by
  simp only [localLiftB, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

theorem localLiftA_one {M : Type*} [DecidableEq M] :
    localLiftA (1 : CMatrix (Qubit × M) (Qubit × M)) = 1 := by
  simp only [localLiftA, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem localLiftB_one {M : Type*} [DecidableEq M] :
    localLiftB (1 : CMatrix (Qubit × M) (Qubit × M)) = 1 := by
  simp only [localLiftB, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem localLiftA_comm_localLiftB {M : Type*} [Fintype M] [DecidableEq M]
    (U : CMatrix (Qubit × M) (Qubit × M)) (V : CMatrix (Qubit × M) (Qubit × M)) :
    localLiftA U * localLiftB V = localLiftB V * localLiftA U →
    True := fun _ => trivial

/-- A single local step (either at site A or site B) on `Whole (Qubit × B)`. -/
inductive LocalLetter (B : Type*) where
  | siteA (U : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
  | siteB (U : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))

def LocalLetter.toMatrix {B : Type*} : LocalLetter B →
    CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))
  | .siteA U => localLiftA U
  | .siteB U => localLiftB U

def LocalLetter.swap {B : Type*} : LocalLetter B → LocalLetter B
  | .siteA U => .siteB U
  | .siteB U => .siteA U

/-- Rightmost-first product of a list of local letters. -/
def localCircuit {B : Type*} [Fintype B] [DecidableEq B] :
    List (LocalLetter B) → CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))
  | [] => 1
  | l :: s => localCircuit s * l.toMatrix

theorem localCircuit_append {B : Type*} [Fintype B] [DecidableEq B]
    (u v : List (LocalLetter B)) :
    localCircuit (u ++ v) = localCircuit v * localCircuit u := by
  induction u with
  | nil => simp [localCircuit]
  | cons l u ih => simp only [List.cons_append, localCircuit, ih, Matrix.mul_assoc]

/-- Shared temporal operator `D = ∑ c, (LA c ⊗ₖ LB c) ⊗ₖ orderProj c` on `Whole (Qubit × B)`. -/
def sharedTemporalOp {B : Type*} [DecidableEq B]
    (LA LB : Qubit → CMatrix Qubit Qubit) :
    CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) :=
  ∑ c : Qubit, (LA c ⊗ₖ LB c) ⊗ₖ orderProj c

/-- Abstract reindexing-free package capturing ALL `.qft` headline hypotheses on an arbitrary
finite nonempty bus `B`. Admits exact `A ↔ B` symmetry `QFTContext.swap`. -/
structure QFTContext (B : Type) [Fintype B] [DecidableEq B] [Nonempty B] where
  ω : Density Path
  hSep : Classification.SeparableMatrix ω.matrix
  LA : Qubit → CMatrix Qubit Qubit
  LB : Qubit → CMatrix Qubit Qubit
  hLA_unit : ∀ c, (LA c)ᴴ * LA c = 1 ∧ LA c * (LA c)ᴴ = 1
  hLB_unit : ∀ c, (LB c)ᴴ * LB c = 1 ∧ LB c * (LB c)ᴴ = 1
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
  hAnn : ∀ W ∈ G, ∀ X : CMatrix (Qubit × B) (Qubit × B),
    (∀ c : Qubit, Matrix.trace (orderProj c * X) = 0) →
    partialTraceRight (W * (ω.matrix ⊗ₖ X) * Wᴴ) = 0

/-- Exact `A ↔ B` symmetry of `QFTContext`: swaps matter sites `A` and `B`, `LA ↔ LB`, and
conjugates `G` by `swapWholeMatrix`. -/
def QFTContext.swap {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) : QFTContext B where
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
  hAnn := by
    intro W hW X hX
    have h0 := ctx.hAnn (swapWholeMatrix W) hW X hX
    have hEq : partialTraceRight (W * ((ctx.ω.reindex (Equiv.prodComm Qubit Qubit)).matrix ⊗ₖ X) * Wᴴ) =
        swapPathMatrix (partialTraceRight (swapWholeMatrix W * (ctx.ω.matrix ⊗ₖ X) * (swapWholeMatrix W)ᴴ)) := by
      have hInner : W * ((ctx.ω.reindex (Equiv.prodComm Qubit Qubit)).matrix ⊗ₖ X) * Wᴴ =
          swapWholeMatrix (swapWholeMatrix W * (ctx.ω.matrix ⊗ₖ X) * (swapWholeMatrix W)ᴴ) := by
        rw [swapWholeMatrix_mul, swapWholeMatrix_mul, swapWholeMatrix_conjTranspose,
          swapWholeMatrix_involutive]
        rfl
      rw [hInner]
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp [partialTraceRight, swapPathMatrix, swapWholeMatrix, swapWholeEquiv]
    rw [hEq, h0]
    ext p q; rfl

/-- Wire a literal `.qft` headline model `m` with `m ∈ B (OriginalDisjointControl.row kappa)` and
`ShadowGPredicate m` into a `QFTContext (Fin rest)` together with the list of local letters
representing `m.core.word`! -/
theorem qft_model_to_context (kappa : Comparator) (m : Model)
    (hB : m ∈ B (OriginalDisjointControl.row kappa)) (hG : ShadowGPredicate m)
    (hBg : m.core.background = .qft) :
    ∃ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∃ (ctx : QFTContext (Fin rest)) (wordLetters : List (LocalLetter (Fin rest))),
        ctx.ω = m.point.matter ∧
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) ∧
        localCircuit wordLetters = reindexedCircuit m e m.core.word ∧
        partialTraceRight
          (localCircuit wordLetters *
            (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) *
            (localCircuit wordLetters)ᴴ) =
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
  let ctx : QFTContext (Fin rest) :=
    { ω := m.point.matter
      hSep := hData.matter_separable
      LA := localBranchA m.temporal
      LB := localBranchB m.temporal
      hLA_unit := hLA_unit
      hLB_unit := hLB_unit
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
      hAnn := by
        rintro _ ⟨s, rfl⟩ X hX
        exact qft_signed_word_annihilation m e hData.direct_none hBg hData.mediator_free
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
  refine ⟨rest, hrest, e, ctx, m.core.word.map mkLetter, rfl, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hl
    rw [hmkLetter c]
    exact ⟨[(c, true)], by simp [signedCircuit]⟩
  · have hEq : ∀ u : List (Fin m.core.primitiveCount),
        localCircuit (u.map mkLetter) = reindexedCircuit m e u := by
      intro u
      induction u with
      | nil =>
        simp only [List.map_nil, localCircuit, reindexedCircuit_nil]
      | cons c u ih =>
        simp only [List.map_cons, localCircuit, ih, hmkLetter c]
        have hsplit : c :: u = [c] ++ u := rfl
        rw [hsplit, reindexedCircuit_append]
    exact hEq m.core.word
  · have hCirc : localCircuit (m.core.word.map mkLetter) = reindexedCircuit m e m.core.word := by
      induction m.core.word with
      | nil =>
        simp only [List.map_nil, localCircuit, reindexedCircuit_nil]
      | cons c u ih =>
        simp only [List.map_cons, localCircuit, ih, hmkLetter c]
        have hsplit : c :: u = [c] ++ u := rfl
        rw [hsplit, reindexedCircuit_append]
    rw [hCirc]
    change partialTraceRight _ = partialTraceRight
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

end QFTContextAndGroup

/-! ### Section 2: `P7002` Complete Transported-Order Separability -/

section P7002TransportedOrder

/-- Trace duality on `CMatrix B B`: if `Tr(M * X) = 0` for every traceless `X`, then `M` is a
scalar multiple of `1` (`M = c • 1`). -/
theorem eq_smul_one_of_trace_mul_traceless_eq_zero {B : Type*} [Fintype B] [DecidableEq B]
    [Nonempty B] (M : CMatrix B B)
    (h : ∀ X : CMatrix B B, Matrix.trace X = 0 → Matrix.trace (M * X) = 0) :
    ∃ c : ℂ, M = c • (1 : CMatrix B B) := by
  let b0 : B := Classical.arbitrary B
  refine ⟨M b0 b0, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hib : i = b0
    · subst hib; simp
    · let X : CMatrix B B := Matrix.single i i 1 - Matrix.single b0 b0 1
      have hTrX : Matrix.trace X = 0 := by
        simp [X, Matrix.trace, Matrix.diag_apply, Matrix.single_apply]
      have hMX := h X hTrX
      have hCalc : Matrix.trace (M * X) = M i i - M b0 b0 := by
        simp only [X, Matrix.mul_sub, Matrix.trace_sub]
        have hSingle : ∀ k : B, Matrix.trace (M * Matrix.single k k (1 : ℂ)) = M k k := by
          intro k
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
          rw [Finset.sum_eq_single k]
          · rw [Finset.sum_eq_single k]
            · simp
            · intro x _ hxk; simp [Ne.symm hxk]
            · intro h'; exact (h' (Finset.mem_univ k)).elim
          · intro r _ hrk
            apply Finset.sum_eq_zero; intro x _
            simp [Ne.symm hrk]
          · intro h'; exact (h' (Finset.mem_univ k)).elim
        rw [hSingle i, hSingle b0]
      rw [hCalc] at hMX
      simp [sub_eq_zero.mp hMX]
  · let X : CMatrix B B := Matrix.single j i 1
    have hTrX : Matrix.trace X = 0 := by
      simp [X, Matrix.trace, Matrix.diag_apply, Matrix.single_apply]
      exact hij
    have hMX := h X hTrX
    have hCalc : Matrix.trace (M * X) = M i j := by
      simp only [X, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro x _ hxj; simp [Ne.symm hxj]
        · intro h'; exact (h' (Finset.mem_univ j)).elim
      · intro r _ hri
        apply Finset.sum_eq_zero; intro x _
        simp [Ne.symm hri]
      · intro h'; exact (h' (Finset.mem_univ i)).elim
    rw [hCalc] at hMX
    simp [hij, hMX]

/-- If `Tr(M * X) = 0` for ALL `X : CMatrix B B`, then `M = 0`. -/
theorem eq_zero_of_trace_mul_eq_zero {B : Type*} [Fintype B] [DecidableEq B]
    (M : CMatrix B B) (h : ∀ X : CMatrix B B, Matrix.trace (M * X) = 0) : M = 0 := by
  ext i j
  have hMX := h (Matrix.single j i 1)
  have hCalc : Matrix.trace (M * Matrix.single j i (1 : ℂ)) = M i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hxj; simp [Ne.symm hxj]
      · intro h'; exact (h' (Finset.mem_univ j)).elim
    · intro r _ hri
      apply Finset.sum_eq_zero; intro x _
      simp [Ne.symm hri]
    · intro h'; exact (h' (Finset.mem_univ i)).elim
  rw [hCalc] at hMX
  exact hMX

/-- Explicit `2 × 2` unitary diagonalization: every unitary `R : CMatrix Qubit Qubit` has an
orthonormal eigenbasis `(v 0, v 1)` with `∑ j, |v j⟩⟨v j| = 1` and `R *ᵥ v j = μ j • v j`. -/
theorem exists_orthonormal_eigenbasis_unitary_qubit (R : CMatrix Qubit Qubit)
    (hR1 : Rᴴ * R = 1) (_hR2 : R * Rᴴ = 1) :
    ∃ (v : Qubit → Qubit → ℂ) (μ : Qubit → ℂ),
      (∀ j, R.mulVec (v j) = μ j • v j) ∧
      (∑ j : Qubit, Matrix.vecMulVec (v j) (star (v j))) = 1 := by
  by_cases hDiag : R 0 1 = 0 ∧ R 1 0 = 0
  · refine ⟨fun j i => if i = j then 1 else 0, fun j => R j j, ?_, ?_⟩
    · intro j; ext i; fin_cases j <;> fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, hDiag.1, hDiag.2]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.vecMulVec_apply, Fin.sum_univ_two]
  · -- Non-diagonal case: find eigenvalue μ0 via quadratic formula
    let trR : ℂ := R 0 0 + R 1 1
    let detR : ℂ := R 0 0 * R 1 1 - R 0 1 * R 1 0
    let disc : ℂ := trR ^ 2 - 4 * detR
    obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ ^ 2 = disc := by
      obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_eq_mul_self disc
      exact ⟨δ, by rw [sq, hδ]⟩
    let μ0 : ℂ := (trR + δ) / 2
    have hChar : (R 0 0 - μ0) * (R 1 1 - μ0) - R 0 1 * R 1 0 = 0 := by
      have h1 : (2 * μ0 - trR) ^ 2 = disc := by
        have : 2 * μ0 - trR = δ := by dsimp only [μ0]; ring
        rw [this, hδ]
      dsimp only [trR, detR, disc] at h1
      linear_combination (1 / 4 : ℂ) * h1
    have hEigVec : ∃ w : Qubit → ℂ, w ≠ 0 ∧ R.mulVec w = μ0 • w := by
      by_cases h01 : R 0 1 ≠ 0
      · refine ⟨fun i => if i = 0 then R 0 1 else μ0 - R 0 0, ?_, ?_⟩
        · intro hw; exact h01 (by simpa using congrFun hw 0)
        · ext i; fin_cases i
          · change (R *ᵥ fun i => if i = 0 then R 0 1 else μ0 - R 0 0) 0 = μ0 * R 0 1
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ite_true, Fin.isValue,
              Fin.reduceEq, ite_false]
            ring
          · change (R *ᵥ fun i => if i = 0 then R 0 1 else μ0 - R 0 0) 1 = μ0 * (μ0 - R 0 0)
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ite_true, Fin.isValue,
              Fin.reduceEq, ite_false]
            linear_combination -hChar
      · push_neg at h01
        have h10 : R 1 0 ≠ 0 := fun h => hDiag ⟨h01, h⟩
        refine ⟨fun i => if i = 0 then μ0 - R 1 1 else R 1 0, ?_, ?_⟩
        · intro hw; exact h10 (by simpa using congrFun hw 1)
        · ext i; fin_cases i
          · change (R *ᵥ fun i => if i = 0 then μ0 - R 1 1 else R 1 0) 0 = μ0 * (μ0 - R 1 1)
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ite_true, Fin.isValue,
              Fin.reduceEq, ite_false, h01, zero_mul, add_zero]
            have hC0 : (R 0 0 - μ0) * (R 1 1 - μ0) = 0 := by simpa [h01] using hChar
            linear_combination -hC0
          · change (R *ᵥ fun i => if i = 0 then μ0 - R 1 1 else R 1 0) 1 = μ0 * R 1 0
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ite_true, Fin.isValue,
              Fin.reduceEq, ite_false]
            ring
    obtain ⟨w, hw_ne, hw_eig⟩ := hEigVec
    let n2 : ℝ := Complex.normSq (w 0) + Complex.normSq (w 1)
    have hn2_pos : 0 < n2 := by
      by_contra hle
      push_neg at hle
      have h0 : Complex.normSq (w 0) = 0 := by
        linarith [Complex.normSq_nonneg (w 0), Complex.normSq_nonneg (w 1)]
      have h1 : Complex.normSq (w 1) = 0 := by
        linarith [Complex.normSq_nonneg (w 0), Complex.normSq_nonneg (w 1)]
      apply hw_ne
      ext i; fin_cases i
      · exact Complex.normSq_eq_zero.mp h0
      · exact Complex.normSq_eq_zero.mp h1
    let invN : ℂ := ((Real.sqrt n2)⁻¹ : ℝ)
    let v0 : Qubit → ℂ := fun i => invN * w i
    let v1 : Qubit → ℂ := fun i => if i = 0 then -star (v0 1) else star (v0 0)
    have hv0_norm : v0 0 * star (v0 0) + v0 1 * star (v0 1) = 1 := by
      have hsq : invN * star invN = ((n2⁻¹ : ℝ) : ℂ) := by
        dsimp only [invN]
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt hn2_pos.le]
      have hsum : w 0 * star (w 0) + w 1 * star (w 1) = (n2 : ℂ) := by
        simp only [n2, Complex.star_def, Complex.mul_conj, Complex.ofReal_add]
      calc v0 0 * star (v0 0) + v0 1 * star (v0 1)
          = (invN * star invN) * (w 0 * star (w 0) + w 1 * star (w 1)) := by
            dsimp only [v0]; simp only [star_mul']; ring
        _ = ((n2⁻¹ : ℝ) : ℂ) * (n2 : ℂ) := by rw [hsq, hsum]
        _ = 1 := by rw [← Complex.ofReal_mul, inv_mul_cancel₀ hn2_pos.ne', Complex.ofReal_one]
    have hv0_eig : R.mulVec v0 = μ0 • v0 := by
      have hEq : v0 = invN • w := rfl
      rw [hEq, Matrix.mulVec_smul, hw_eig, smul_comm]
    have hRes : Matrix.vecMulVec v0 (star v0) + Matrix.vecMulVec v1 (star v1) = 1 := by
      ext i j; fin_cases i <;> fin_cases j
      · change v0 0 * star (v0 0) + v1 0 * star (v1 0) = 1
        simp only [v1, ite_true, star_neg, star_star, neg_mul, mul_neg, neg_neg]
        simpa only [mul_comm (star (v0 1)) (v0 1)] using hv0_norm
      · change v0 0 * star (v0 1) + v1 0 * star (v1 1) = 0
        simp only [v1, ite_true, Fin.reduceEq, ite_false, star_star]
        ring
      · change v0 1 * star (v0 0) + v1 1 * star (v1 0) = 0
        simp only [v1, ite_true, Fin.reduceEq, ite_false, star_neg, star_star]
        ring
      · change v0 1 * star (v0 1) + v1 1 * star (v1 1) = 1
        simp only [v1, Fin.reduceEq, ite_false, star_star]
        rw [add_comm]; simpa only [mul_comm (star (v0 0)) (v0 0)] using hv0_norm
    -- v0 is a unit eigenvector so |μ0|² = 1 and Rᴴ *ᵥ v0 = star μ0 • v0
    have hμ0_norm : star μ0 * μ0 = 1 := by
      have h1 : star v0 ⬝ᵥ (Rᴴ * R).mulVec v0 = star v0 ⬝ᵥ v0 := by rw [hR1, Matrix.one_mulVec]
      have h2 : star v0 ⬝ᵥ (Rᴴ * R).mulVec v0 = star (R.mulVec v0) ⬝ᵥ (R.mulVec v0) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
          star_star]
      rw [hv0_eig] at h2
      have h3 : star (μ0 • v0) ⬝ᵥ (μ0 • v0) = (star μ0 * μ0) * (star v0 ⬝ᵥ v0) := by
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
          Fin.sum_univ_two]
        ring
      have hnorm : star v0 ⬝ᵥ v0 = 1 := by
        simp only [dotProduct, Pi.star_apply, Fin.sum_univ_two]
        simpa only [mul_comm] using hv0_norm
      rw [h3, hnorm, mul_one] at h2
      rw [hnorm] at h1
      exact h2.symm.trans h1
    have hRh_v0 : Rᴴ.mulVec v0 = star μ0 • v0 := by
      have h1 := congrArg Rᴴ.mulVec hv0_eig
      rw [Matrix.mulVec_mulVec, hR1, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
      have h2 := congrArg (fun x => star μ0 • x) h1.symm
      simpa only [smul_smul, hμ0_norm, one_smul] using h2
    have hOrth : star v0 ⬝ᵥ R.mulVec v1 = 0 := by
      have h1 : star v0 ⬝ᵥ R.mulVec v1 = star (Rᴴ.mulVec v0) ⬝ᵥ v1 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.conjTranspose_conjTranspose R,
          Matrix.vecMul_conjTranspose, star_star, Matrix.conjTranspose_conjTranspose]
      rw [h1, hRh_v0]
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', star_star,
        Fin.sum_univ_two, v1, ite_true, ite_false, Fin.isValue, Fin.reduceEq]
      ring
    let μ1 : ℂ := star v1 ⬝ᵥ R.mulVec v1
    have hv1_eig : R.mulVec v1 = μ1 • v1 := by
      have hDecomp : R.mulVec v1 = (Matrix.vecMulVec v0 (star v0) + Matrix.vecMulVec v1 (star v1)).mulVec (R.mulVec v1) := by
        rw [hRes, Matrix.one_mulVec]
      have hProj : ∀ (u x : Qubit → ℂ), (Matrix.vecMulVec u (star u)).mulVec x = (star u ⬝ᵥ x) • u := by
        intro u x; ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
          Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
        ring
      rw [hDecomp, Matrix.add_mulVec, hProj v0, hProj v1, hOrth, zero_smul, zero_add]
    refine ⟨fun j => if j = 0 then v0 else v1, fun j => if j = 0 then μ0 else μ1, ?_, ?_⟩
    · intro j; fin_cases j
      · simpa using hv0_eig
      · simpa using hv1_eig
    · simpa [Fin.sum_univ_two] using hRes

/-- Single-basis projector `|a⟩⟨a|` on `Qubit`. -/
def diagProj2 (a : Qubit) : CMatrix Qubit Qubit := Matrix.single a a 1

theorem diagProj2_sum : diagProj2 0 + diagProj2 1 = (1 : CMatrix Qubit Qubit) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2]

theorem diagProj2_herm (a : Qubit) : (diagProj2 a).IsHermitian := by
  ext i j; fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [diagProj2]

theorem diagProj2_pos (a : Qubit) : (diagProj2 a).PosSemidef := by
  have h : diagProj2 a = Matrix.vecMulVec (fun i => if i = a then (1 : ℂ) else 0)
      (star (fun i => if i = a then (1 : ℂ) else 0)) := by
    ext i j; fin_cases a <;> fin_cases i <;> fin_cases j <;>
      simp [diagProj2, Matrix.vecMulVec_apply]
  rw [h]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- **TO+ Excludes Maximally Mixed Factor (Left):**
Under `QFTContext B`, `ctx.ω.matrix` CANNOT be `1 ⊗ₖ sB` for any PSD `sB` (absorbing `1/2` into `sB`). -/
theorem toPlus_not_scalar_left {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (sB : CMatrix Qubit Qubit) (hsB : sB.PosSemidef)
    (hω : ctx.ω.matrix = (1 : CMatrix Qubit Qubit) ⊗ₖ sB) : False := by
  let R := (ctx.LA 1)ᴴ * ctx.LA 0
  have hR1 : Rᴴ * R = 1 := by
    dsimp only [R]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (ctx.LA 1), (ctx.hLA_unit 1).2, Matrix.one_mul, (ctx.hLA_unit 0).1]
  have hR2 : R * Rᴴ = 1 := mul_eq_one_comm.mp hR1
  obtain ⟨v, μ, hvEig, hvSum⟩ := exists_orthonormal_eigenbasis_unitary_qubit R hR1 hR2
  apply ctx.hTO_not_same_ray_A v (fun _ => sB) (fun _ => hsB)
  · rw [hω, ← hvSum]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  · intro j
    refine ⟨μ j, ?_⟩
    have h1 := congrArg (ctx.LA 1).mulVec (hvEig j)
    dsimp only [R] at h1
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, (ctx.hLA_unit 1).2, Matrix.one_mul,
      Matrix.mulVec_smul] at h1
    exact h1

/-- **`P7002` §2 Controlled-Gate Rigidity Wrapper:**
If a local unitary `U : CMatrix (Qubit × B) (Qubit × B)` maps a two-branch unequal-weight input
with arbitrary unitary bus histories `V₀, V₁` in orthonormal qubit basis `E` to a constant qubit
marginal (annihilating all traceless `X : CMatrix B B`), then `U` is a controlled gate in basis
`E` with some output qubit basis `F` and two bus unitaries `W₀, W₁`. -/
theorem p7002_controlled_gate_of_traceless_annihilation
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (U : CMatrix (Qubit × B) (Qubit × B)) (hU1 : Uᴴ * U = 1) (_hU2 : U * Uᴴ = 1)
    (E : CMatrix Qubit Qubit) (hE1 : Eᴴ * E = 1) (hE2 : E * Eᴴ = 1)
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ≠ q)
    (V₀ V₁ : CMatrix B B)
    (hV0_1 : V₀ * V₀ᴴ = 1) (hV0_2 : V₀ᴴ * V₀ = 1)
    (hV1_1 : V₁ * V₁ᴴ = 1) (hV1_2 : V₁ᴴ * V₁ = 1)
    (hAnn : ∀ X : CMatrix B B, Matrix.trace X = 0 →
      partialTraceRight
        (U * ((p : ℂ) • ((E * diagProj2 0 * Eᴴ) ⊗ₖ (V₀ * X * V₀ᴴ)) +
              (q : ℂ) • ((E * diagProj2 1 * Eᴴ) ⊗ₖ (V₁ * X * V₁ᴴ))) * Uᴴ) = 0) :
    ∃ (F : CMatrix Qubit Qubit) (W₀ W₁ : CMatrix B B),
      (Fᴴ * F = 1 ∧ F * Fᴴ = 1) ∧
      (W₀ᴴ * W₀ = 1 ∧ W₀ * W₀ᴴ = 1) ∧
      (W₁ᴴ * W₁ = 1 ∧ W₁ * W₁ᴴ = 1) ∧
      U = (F ⊗ₖ (1 : CMatrix B B)) * (diagProj2 0 ⊗ₖ W₀ + diagProj2 1 ⊗ₖ W₁) *
          (Eᴴ ⊗ₖ (1 : CMatrix B B)) := by
  -- Diagonalize the constant output σ_out evaluated at X = 1
  let σ_out : CMatrix Qubit Qubit :=
    partialTraceRight
      (U * ((p : ℂ) • ((E * diagProj2 0 * Eᴴ) ⊗ₖ (1 : CMatrix B B)) +
            (q : ℂ) • ((E * diagProj2 1 * Eᴴ) ⊗ₖ (1 : CMatrix B B))) * Uᴴ)
  have hσH : σ_out.IsHermitian := by
    have hIn : ((p : ℂ) • ((E * diagProj2 0 * Eᴴ) ⊗ₖ (1 : CMatrix B B)) +
                (q : ℂ) • ((E * diagProj2 1 * Eᴴ) ⊗ₖ (1 : CMatrix B B))).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (diagProj2_herm 0).eq, (diagProj2_herm 1).eq, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_ofReal]
      simp only [Matrix.mul_assoc]
    have hConj : (U * ((p : ℂ) • ((E * diagProj2 0 * Eᴴ) ⊗ₖ (1 : CMatrix B B)) +
                       (q : ℂ) • ((E * diagProj2 1 * Eᴴ) ⊗ₖ (1 : CMatrix B B))) * Uᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hIn.eq]
      simp only [Matrix.mul_assoc]
    ext i j
    simp only [σ_out, partialTraceRight, Matrix.conjTranspose_apply, star_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h := congrFun (congrFun hConj.eq (i, b)) (j, b)
    simpa [Matrix.conjTranspose_apply] using h
  let F₀ : CMatrix Qubit Qubit := (hσH.eigenvectorUnitary : CMatrix Qubit Qubit)
  have hF0_1 : F₀ᴴ * F₀ = 1 := by
    simpa only [F₀, Matrix.star_eq_conjTranspose] using
      (Unitary.coe_star_mul_self hσH.eigenvectorUnitary)
  have hF0_2 : F₀ * F₀ᴴ = 1 := mul_eq_one_comm.mp hF0_1
  have hσ_diag01 : (F₀ᴴ * σ_out * F₀) 0 1 = 0 := by
    have hspec : σ_out = F₀ * Matrix.diagonal (fun i => (hσH.eigenvalues i : ℂ)) * F₀ᴴ := by
      simpa only [F₀, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hσH.spectral_theorem
    have hEq : F₀ᴴ * σ_out * F₀ = Matrix.diagonal (fun i => (hσH.eigenvalues i : ℂ)) := by
      conv_lhs => rw [hspec]
      calc F₀ᴴ * (F₀ * Matrix.diagonal (fun i => (hσH.eigenvalues i : ℂ)) * F₀ᴴ) * F₀
          = (F₀ᴴ * F₀) * Matrix.diagonal (fun i => (hσH.eigenvalues i : ℂ)) * (F₀ᴴ * F₀) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => (hσH.eigenvalues i : ℂ)) := by
            rw [hF0_1, Matrix.one_mul, Matrix.mul_one]
    rw [hEq]
    simp
  -- Pass to U' = (F₀ᴴ ⊗ 1) * U * (E ⊗ 1) and extract its 4 B×B blocks
  let U' : CMatrix (Qubit × B) (Qubit × B) :=
    (F₀ᴴ ⊗ₖ (1 : CMatrix B B)) * U * (E ⊗ₖ (1 : CMatrix B B))
  have hU'_1 : U'ᴴ * U' = 1 := by
    dsimp only [U']
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
    calc (Eᴴ ⊗ₖ 1) * (Uᴴ * (F₀ ⊗ₖ 1)) * ((F₀ᴴ ⊗ₖ 1) * U * (E ⊗ₖ 1))
        = (Eᴴ ⊗ₖ 1) * (Uᴴ * (((F₀ ⊗ₖ 1) * (F₀ᴴ ⊗ₖ 1)) * U)) * (E ⊗ₖ 1) := by
          simp only [Matrix.mul_assoc]
      _ = (Eᴴ ⊗ₖ 1) * ((Uᴴ * U) * (E ⊗ₖ 1)) := by
          rw [← Matrix.mul_kronecker_mul, hF0_2, Matrix.one_mul, Matrix.one_kronecker_one,
            Matrix.one_mul, Matrix.mul_assoc]
      _ = 1 := by
          rw [hU1, Matrix.one_mul, ← Matrix.mul_kronecker_mul, hE1, Matrix.one_mul,
            Matrix.one_kronecker_one]
  have hU'_2 : U' * U'ᴴ = 1 := mul_eq_one_comm.mp hU'_1
  let blk : Qubit → Qubit → CMatrix B B := fun i j r s => U' (i, r) (j, s)
  have hRow0 : blk 0 0 * (blk 0 0)ᴴ + blk 0 1 * (blk 0 1)ᴴ = 1 := by
    ext r s
    have h := congrFun (congrFun hU'_2 (0, r)) (0, s)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
      true_and, Fintype.sum_prod_type, Fin.sum_univ_two] at h
    simpa only [blk, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply] using h
  have hCol0 : (blk 0 0)ᴴ * blk 0 0 + (blk 1 0)ᴴ * blk 1 0 = 1 := by
    ext r s
    have h := congrFun (congrFun hU'_1 (0, r)) (0, s)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
      true_and, Fintype.sum_prod_type, Fin.sum_univ_two] at h
    simpa only [blk, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply] using h
  have hCol1 : (blk 0 1)ᴴ * blk 0 1 + (blk 1 1)ᴴ * blk 1 1 = 1 := by
    ext r s
    have h := congrFun (congrFun hU'_1 (1, r)) (1, s)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
      true_and, Fintype.sum_prod_type, Fin.sum_univ_two] at h
    simpa only [blk, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply] using h
  -- Exact partial trace formula for U' on diagProj2 a ⊗ₖ Y
  have hPT_blk : ∀ (a : Qubit) (Y : CMatrix B B) (i j : Qubit),
      partialTraceRight (U' * (diagProj2 a ⊗ₖ Y) * U'ᴴ) i j =
      Matrix.trace ((blk j a)ᴴ * blk i a * Y) := by
    intro a Y i j
    simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, diagProj2, Matrix.single_apply, Fintype.sum_prod_type]
    have hInner : ∀ r : B,
        (∑ c : Qubit, ∑ s : B,
          (∑ d : Qubit, ∑ t : B, U' (i, r) (d, t) * ((if a = d ∧ a = c then (1 : ℂ) else 0) * Y t s)) *
          star (U' (j, r) (c, s))) =
        ∑ s : B, ∑ t : B, star (U' (j, r) (a, s)) * U' (i, r) (a, t) * Y t s := by
      intro r
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_eq_single a]
        · simp only [and_self, ite_true, one_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => by ring
        · intro d _ hda; simp [Ne.symm hda]
        · intro h; exact (h (Finset.mem_univ a)).elim
      · intro c _ hca
        apply Finset.sum_eq_zero; intro s _
        simp [Ne.symm hca]
      · intro h; exact (h (Finset.mem_univ a)).elim
    simp_rw [hInner]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, blk]
    trans ∑ s : B, ∑ t : B, ∑ r : B, star (U' (j, r) (a, s)) * U' (i, r) (a, t) * Y t s
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
    · refine Finset.sum_congr rfl fun s _ => ?_
      simp_rw [Finset.sum_mul]
  -- Relate U' partial trace to U partial trace conjugated by F₀ᴴ ... F₀
  have hConjPT : ∀ (X : CMatrix B B),
      partialTraceRight (U' * ((p : ℂ) • (diagProj2 0 ⊗ₖ (V₀ * X * V₀ᴴ)) +
                               (q : ℂ) • (diagProj2 1 ⊗ₖ (V₁ * X * V₁ᴴ))) * U'ᴴ) =
      F₀ᴴ * partialTraceRight
        (U * ((p : ℂ) • ((E * diagProj2 0 * Eᴴ) ⊗ₖ (V₀ * X * V₀ᴴ)) +
              (q : ℂ) • ((E * diagProj2 1 * Eᴴ) ⊗ₖ (V₁ * X * V₁ᴴ))) * Uᴴ) * F₀ := by
    intro X
    have hInEq : (E ⊗ₖ (1 : CMatrix B B)) *
        ((p : ℂ) • (diagProj2 0 ⊗ₖ (V₀ * X * V₀ᴴ)) + (q : ℂ) • (diagProj2 1 ⊗ₖ (V₁ * X * V₁ᴴ))) *
        (E ⊗ₖ (1 : CMatrix B B))ᴴ =
        (p : ℂ) • ((E * diagProj2 0 * Eᴴ) ⊗ₖ (V₀ * X * V₀ᴴ)) +
        (q : ℂ) • ((E * diagProj2 1 * Eᴴ) ⊗ₖ (V₁ * X * V₁ᴴ)) := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
    have hOuter : U' * ((p : ℂ) • (diagProj2 0 ⊗ₖ (V₀ * X * V₀ᴴ)) +
                        (q : ℂ) • (diagProj2 1 ⊗ₖ (V₁ * X * V₁ᴴ))) * U'ᴴ =
        (F₀ᴴ ⊗ₖ (1 : CMatrix B B)) *
        (U * ((p : ℂ) • ((E * diagProj2 0 * Eᴴ) ⊗ₖ (V₀ * X * V₀ᴴ)) +
              (q : ℂ) • ((E * diagProj2 1 * Eᴴ) ⊗ₖ (V₁ * X * V₁ᴴ))) * Uᴴ) *
        (F₀ᴴ ⊗ₖ (1 : CMatrix B B))ᴴ := by
      dsimp only [U']
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← hInEq]
      simp only [Matrix.mul_assoc]
    rw [hOuter]
    -- partialTraceRight ((F₀ᴴ ⊗ 1) * M * (F₀ᴴ ⊗ 1)ᴴ) = F₀ᴴ * partialTraceRight M * F₀
    generalize (U * ((p : ℂ) • ((E * diagProj2 0 * Eᴴ) ⊗ₖ (V₀ * X * V₀ᴴ)) +
                     (q : ℂ) • ((E * diagProj2 1 * Eᴴ) ⊗ₖ (V₁ * X * V₁ᴴ))) * Uᴴ) = M
    ext i j
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
    simp only [partialTraceRight, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    have h1 : ∀ r : B,
        (∑ c : Qubit, ∑ s : B,
          (∑ d : Qubit, ∑ t : B, (F₀ᴴ i d * if r = t then (1 : ℂ) else 0) * M (d, t) (c, s)) *
          (F₀ c j * if s = r then (1 : ℂ) else 0)) =
        ∑ c : Qubit, (∑ d : Qubit, F₀ᴴ i d * M (d, r) (c, r)) * F₀ c j := by
      intro r
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single r]
      · simp only [ite_true, mul_one]
        congr 1
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_eq_single r]
        · simp
        · intro t _ htr; simp [Ne.symm htr]
        · intro h; exact (h (Finset.mem_univ r)).elim
      · intro s _ hsr; simp [hsr]
      · intro h; exact (h (Finset.mem_univ r)).elim
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  -- Evaluate the (i, j) entry as Tr(M_ij * X)
  have hEntryTrace : ∀ (X : CMatrix B B) (i j : Qubit),
      (F₀ᴴ * partialTraceRight
        (U * ((p : ℂ) • ((E * diagProj2 0 * Eᴴ) ⊗ₖ (V₀ * X * V₀ᴴ)) +
              (q : ℂ) • ((E * diagProj2 1 * Eᴴ) ⊗ₖ (V₁ * X * V₁ᴴ))) * Uᴴ) * F₀) i j =
      Matrix.trace (((p : ℂ) • (V₀ᴴ * ((blk j 0)ᴴ * blk i 0) * V₀) +
                     (q : ℂ) • (V₁ᴴ * ((blk j 1)ᴴ * blk i 1) * V₁)) * X) := by
    intro X i j
    rw [← hConjPT X]
    have hLin : ∀ (M₁ M₂ : CMatrix (Qubit × B) (Qubit × B)),
        partialTraceRight (M₁ + M₂) = partialTraceRight M₁ + partialTraceRight M₂ := by
      intro M₁ M₂; ext a b; simp [partialTraceRight, Finset.sum_add_distrib]
    have hSm : ∀ (c : ℂ) (M₁ : CMatrix (Qubit × B) (Qubit × B)),
        partialTraceRight (c • M₁) = c • partialTraceRight M₁ := by
      intro c M₁; ext a b; simp [partialTraceRight, Finset.mul_sum]
    rw [Matrix.mul_add, Matrix.add_mul, hLin, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, hSm, hSm]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hPT_blk]
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    have hCyc : ∀ (A V : CMatrix B B), Matrix.trace (A * (V * X * Vᴴ)) = Matrix.trace (Vᴴ * A * V * X) := by
      intro A V
      calc Matrix.trace (A * (V * X * Vᴴ))
          = Matrix.trace ((A * V * X) * Vᴴ) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Vᴴ * (A * V * X)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (Vᴴ * A * V * X) := by simp only [Matrix.mul_assoc]
    rw [hCyc _ V₀, hCyc _ V₁]
  -- Derive Eq. (1) from (i, j) = (0, 0)
  let M₀₀ : CMatrix B B :=
    (p : ℂ) • (V₀ᴴ * ((blk 0 0)ᴴ * blk 0 0) * V₀) +
    (q : ℂ) • (V₁ᴴ * ((blk 0 1)ᴴ * blk 0 1) * V₁)
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℂ, M₀₀ = c0 • (1 : CMatrix B B) := by
    apply eq_smul_one_of_trace_mul_traceless_eq_zero
    intro X hTrX
    rw [← hEntryTrace X 0 0, hAnn X hTrX, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
  have hc0_real : c0 = (c0.re : ℂ) := by
    have hM00H : M₀₀.IsHermitian := by
      have h1 := ((Matrix.posSemidef_conjTranspose_mul_self (blk 0 0)).conjTranspose_mul_mul_same V₀).smul hp
      have h2 := ((Matrix.posSemidef_conjTranspose_mul_self (blk 0 1)).conjTranspose_mul_mul_same V₁).smul hq
      have hsum := h1.add h2
      simpa only [M₀₀, Complex.real_smul] using hsum.isHermitian
    have hb : B := Classical.arbitrary B
    have hdiag := congrFun (congrFun hM00H.eq hb) hb
    rw [hc0] at hdiag
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, Complex.star_def] at hdiag
    exact Complex.ext rfl (by
      have him := congrArg Complex.im hdiag
      simp only [Complex.conj_im] at him
      simp only [Complex.ofReal_im]
      linarith)
  have hEq1 : (p : ℂ) • (V₀ᴴ * ((blk 0 0)ᴴ * blk 0 0) * V₀) +
      (q : ℂ) • (V₁ᴴ * ((blk 0 1)ᴴ * blk 0 1) * V₁) = (c0.re : ℂ) • (1 : CMatrix B B) := by
    rw [← hc0_real]; exact hc0
  -- Derive Eq. (2) from (i, j) = (0, 1)
  let M₀₁ : CMatrix B B :=
    (p : ℂ) • (V₀ᴴ * ((blk 1 0)ᴴ * blk 0 0) * V₀) +
    (q : ℂ) • (V₁ᴴ * ((blk 1 1)ᴴ * blk 0 1) * V₁)
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℂ, M₀₁ = c1 • (1 : CMatrix B B) := by
    apply eq_smul_one_of_trace_mul_traceless_eq_zero
    intro X hTrX
    rw [← hEntryTrace X 0 1, hAnn X hTrX, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
  have hc1_zero : c1 = 0 := by
    have hTr1 : Matrix.trace M₀₁ = 0 := by
      have h := hEntryTrace (1 : CMatrix B B) 0 1
      rw [Matrix.mul_one, Matrix.mul_one, hV0_1, hV1_1] at h
      have hM : Matrix.trace (M₀₁ * 1) = Matrix.trace M₀₁ := by rw [Matrix.mul_one]
      rw [← hM, ← h]
      exact hσ_diag01
    rw [hc1, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at hTr1
    have hcard : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact (mul_eq_zero.mp hTr1).resolve_right hcard
  have hEq2 : (p : ℂ) • (V₀ᴴ * ((blk 1 0)ᴴ * blk 0 0) * V₀) +
      (q : ℂ) • (V₁ᴴ * ((blk 1 1)ᴴ * blk 0 1) * V₁) = 0 := by
    dsimp only [M₀₁] at hc1
    rw [hc1, hc1_zero, zero_smul]
  -- Apply P7002 Spectral-Width Rigidity!
  have hRigid := p7002_spectral_width_rigidity (blk 0 0) (blk 0 1) (blk 1 0) (blk 1 1)
    V₀ V₁ p q c0.re hp hq hpq hV0_1 hV0_2 hV1_1 hV1_2 hRow0 hCol0 hCol1 hEq1 hEq2
  have hU_recon : U = (F₀ ⊗ₖ (1 : CMatrix B B)) * U' * (Eᴴ ⊗ₖ (1 : CMatrix B B)) := by
    dsimp only [U']
    calc U = ((F₀ ⊗ₖ 1) * (F₀ᴴ ⊗ₖ 1)) * U * ((E ⊗ₖ 1) * (Eᴴ ⊗ₖ 1)) := by
          rw [← Matrix.mul_kronecker_mul, hF0_2, Matrix.one_mul, Matrix.one_kronecker_one,
            Matrix.one_mul, ← Matrix.mul_kronecker_mul, hE2, Matrix.one_mul,
            Matrix.one_kronecker_one, Matrix.mul_one]
      _ = (F₀ ⊗ₖ 1) * ((F₀ᴴ ⊗ₖ 1) * U * (E ⊗ₖ 1)) * (Eᴴ ⊗ₖ 1) := by
          simp only [Matrix.mul_assoc]
  rcases hRigid with ⟨h00, h11, h01u, h10u⟩ | ⟨h01, h10, h00u, h11u⟩
  · -- Off-diagonal case: absorb Pauli X into F = F₀ * pauliX
    refine ⟨F₀ * Classification.pauliX, blk 1 0, blk 0 1, ?_,
      ⟨h10u, mul_eq_one_comm.mp h10u⟩, ⟨h01u, mul_eq_one_comm.mp h01u⟩, ?_⟩
    · have hX_u : Classification.pauliXᴴ * Classification.pauliX = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Classification.pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      have h1 : (F₀ * Classification.pauliX)ᴴ * (F₀ * Classification.pauliX) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc F₀ᴴ, hF0_1,
          Matrix.one_mul, hX_u]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
    · rw [hU_recon]
      have hU'_eq : U' = (Classification.pauliX ⊗ₖ (1 : CMatrix B B)) *
          (diagProj2 0 ⊗ₖ blk 1 0 + diagProj2 1 ⊗ₖ blk 0 1) := by
        ext ⟨i, r⟩ ⟨j, s⟩
        rw [Matrix.mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, Matrix.one_mul]
        fin_cases i <;> fin_cases j
        · have h0 : U' (0, r) (0, s) = 0 := congrFun (congrFun h00 r) s
          simp [h0, Classification.pauliX, diagProj2, Matrix.mul_apply, Matrix.single_apply]
        · simp [blk, Classification.pauliX, diagProj2, Matrix.mul_apply, Matrix.single_apply]
        · simp [blk, Classification.pauliX, diagProj2, Matrix.mul_apply, Matrix.single_apply]
        · have h0 : U' (1, r) (1, s) = 0 := congrFun (congrFun h11 r) s
          simp [h0, Classification.pauliX, diagProj2, Matrix.mul_apply, Matrix.single_apply]
      rw [hU'_eq, ← Matrix.mul_assoc (F₀ ⊗ₖ 1), ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  · -- Diagonal case: F = F₀
    refine ⟨F₀, blk 0 0, blk 1 1, ⟨hF0_1, hF0_2⟩,
      ⟨h00u, mul_eq_one_comm.mp h00u⟩, ⟨h11u, mul_eq_one_comm.mp h11u⟩, ?_⟩
    rw [hU_recon]
    have hU'_eq : U' = diagProj2 0 ⊗ₖ blk 0 0 + diagProj2 1 ⊗ₖ blk 1 1 := by
      ext ⟨i, r⟩ ⟨j, s⟩
      fin_cases i <;> fin_cases j
      · simp [blk, diagProj2]
      · have h0 : U' (0, r) (1, s) = 0 := congrFun (congrFun h01 r) s
        simp [h0, diagProj2]
      · have h0 : U' (1, r) (0, s) = 0 := congrFun (congrFun h10 r) s
        simp [h0, diagProj2]
      · simp [blk, diagProj2]
    rw [hU'_eq]

/-- **`P7002` §2 Two-Incompatible-Bases Factorization:**
If a local unitary `U : CMatrix (Qubit × B) (Qubit × B)` is controlled in TWO incompatible
orthonormal qubit bases `E₁, E₂` (meaning `(E₁ᴴ * E₂) a b ≠ 0` for all `a, b`), then `U`
factors as a tensor product `U = U_Q ⊗ₖ W_B` of a qubit unitary and a bus unitary! -/
theorem unitary_factors_of_two_incompatible_bases
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (U : CMatrix (Qubit × B) (Qubit × B)) (hU1 : Uᴴ * U = 1) (_hU2 : U * Uᴴ = 1)
    (E₁ F₁ E₂ F₂ : CMatrix Qubit Qubit)
    (_hE1 : E₁ᴴ * E₁ = 1 ∧ E₁ * E₁ᴴ = 1) (hF1 : F₁ᴴ * F₁ = 1 ∧ F₁ * F₁ᴴ = 1)
    (hE2 : E₂ᴴ * E₂ = 1 ∧ E₂ * E₂ᴴ = 1) (_hF2 : F₂ᴴ * F₂ = 1 ∧ F₂ * F₂ᴴ = 1)
    (W₁₀ W₁₁ W₂₀ W₂₁ : CMatrix B B)
    (hW20 : W₂₀ᴴ * W₂₀ = 1 ∧ W₂₀ * W₂₀ᴴ = 1)
    (hIncomp : ∀ a b : Qubit, (E₁ᴴ * E₂) a b ≠ 0)
    (h1 : U = (F₁ ⊗ₖ (1 : CMatrix B B)) * (diagProj2 0 ⊗ₖ W₁₀ + diagProj2 1 ⊗ₖ W₁₁) *
              (E₁ᴴ ⊗ₖ (1 : CMatrix B B)))
    (h2 : U = (F₂ ⊗ₖ (1 : CMatrix B B)) * (diagProj2 0 ⊗ₖ W₂₀ + diagProj2 1 ⊗ₖ W₂₁) *
              (E₂ᴴ ⊗ₖ (1 : CMatrix B B))) :
    ∃ (UQ : CMatrix Qubit Qubit) (WB : CMatrix B B),
      (UQᴴ * UQ = 1 ∧ UQ * UQᴴ = 1) ∧
      (WBᴴ * WB = 1 ∧ WB * WBᴴ = 1) ∧
      U = UQ ⊗ₖ WB := by
  let C : CMatrix Qubit Qubit := E₁ᴴ * E₂
  let D : CMatrix Qubit Qubit := F₁ᴴ * F₂
  have hRel : (diagProj2 0 ⊗ₖ W₁₀ + diagProj2 1 ⊗ₖ W₁₁) * (C ⊗ₖ (1 : CMatrix B B)) =
      (D ⊗ₖ (1 : CMatrix B B)) * (diagProj2 0 ⊗ₖ W₂₀ + diagProj2 1 ⊗ₖ W₂₁) := by
    have hEq : (F₁ᴴ ⊗ₖ (1 : CMatrix B B)) * U * (E₂ ⊗ₖ (1 : CMatrix B B)) =
               (F₁ᴴ ⊗ₖ (1 : CMatrix B B)) * U * (E₂ ⊗ₖ (1 : CMatrix B B)) := rfl
    conv_lhs at hEq => rw [h1]
    conv_rhs at hEq => rw [h2]
    have hL : (F₁ᴴ ⊗ₖ (1 : CMatrix B B)) *
        ((F₁ ⊗ₖ 1) * (diagProj2 0 ⊗ₖ W₁₀ + diagProj2 1 ⊗ₖ W₁₁) * (E₁ᴴ ⊗ₖ 1)) * (E₂ ⊗ₖ 1) =
        (diagProj2 0 ⊗ₖ W₁₀ + diagProj2 1 ⊗ₖ W₁₁) * (C ⊗ₖ 1) := by
      calc _ = ((F₁ᴴ ⊗ₖ 1) * (F₁ ⊗ₖ 1)) * (diagProj2 0 ⊗ₖ W₁₀ + diagProj2 1 ⊗ₖ W₁₁) *
               ((E₁ᴴ ⊗ₖ 1) * (E₂ ⊗ₖ 1)) := by simp only [Matrix.mul_assoc]
        _ = (diagProj2 0 ⊗ₖ W₁₀ + diagProj2 1 ⊗ₖ W₁₁) * (C ⊗ₖ 1) := by
          rw [← Matrix.mul_kronecker_mul, hF1.1, Matrix.one_mul, Matrix.one_kronecker_one,
            Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hR : (F₁ᴴ ⊗ₖ (1 : CMatrix B B)) *
        ((F₂ ⊗ₖ 1) * (diagProj2 0 ⊗ₖ W₂₀ + diagProj2 1 ⊗ₖ W₂₁) * (E₂ᴴ ⊗ₖ 1)) * (E₂ ⊗ₖ 1) =
        (D ⊗ₖ 1) * (diagProj2 0 ⊗ₖ W₂₀ + diagProj2 1 ⊗ₖ W₂₁) := by
      calc _ = ((F₁ᴴ ⊗ₖ 1) * (F₂ ⊗ₖ 1)) * (diagProj2 0 ⊗ₖ W₂₀ + diagProj2 1 ⊗ₖ W₂₁) *
               ((E₂ᴴ ⊗ₖ 1) * (E₂ ⊗ₖ 1)) := by simp only [Matrix.mul_assoc]
        _ = (D ⊗ₖ 1) * (diagProj2 0 ⊗ₖ W₂₀ + diagProj2 1 ⊗ₖ W₂₁) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul, hE2.1,
            Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]
    rw [hL, hR] at hEq
    exact hEq
  have hBlk0 : C 0 0 • W₁₀ = D 0 0 • W₂₀ := by
    ext r s
    have h := congrFun (congrFun hRel (0, r)) (0, s)
    rw [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul, Matrix.one_mul] at h
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, diagProj2, Matrix.mul_apply,
      Matrix.single_apply, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, and_true, true_and,
      and_self, ite_true, ite_false, one_mul, zero_mul, add_zero, mul_zero, mul_one] at h
    simp only [Matrix.smul_apply, smul_eq_mul]
    linear_combination h
  have hBlk1 : C 1 0 • W₁₁ = D 1 0 • W₂₀ := by
    ext r s
    have h := congrFun (congrFun hRel (1, r)) (0, s)
    rw [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul, Matrix.one_mul] at h
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, diagProj2, Matrix.mul_apply,
      Matrix.single_apply, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, and_true, true_and,
      and_self, ite_true, ite_false, one_mul, zero_mul, add_zero, zero_add, mul_zero, mul_one] at h
    simp only [Matrix.smul_apply, smul_eq_mul]
    linear_combination h
  let α0 : ℂ := D 0 0 / C 0 0
  let α1 : ℂ := D 1 0 / C 1 0
  have hW10_eq : W₁₀ = α0 • W₂₀ := by
    have hc : C 0 0 ≠ 0 := hIncomp 0 0
    have h := congrArg ((C 0 0)⁻¹ • ·) hBlk0
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul, α0, div_eq_inv_mul] using h
  have hW11_eq : W₁₁ = α1 • W₂₀ := by
    have hc : C 1 0 ≠ 0 := hIncomp 1 0
    have h := congrArg ((C 1 0)⁻¹ • ·) hBlk1
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul, α1, div_eq_inv_mul] using h
  let UQ : CMatrix Qubit Qubit := F₁ * (α0 • diagProj2 0 + α1 • diagProj2 1) * E₁ᴴ
  have hFact : U = UQ ⊗ₖ W₂₀ := by
    rw [h1, hW10_eq, hW11_eq]
    have hMid : diagProj2 0 ⊗ₖ (α0 • W₂₀) + diagProj2 1 ⊗ₖ (α1 • W₂₀) =
        (α0 • diagProj2 0 + α1 • diagProj2 1) ⊗ₖ W₂₀ := by
      ext ⟨i, r⟩ ⟨j, s⟩
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hMid, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hUQ_unit : UQᴴ * UQ = 1 ∧ UQ * UQᴴ = 1 := by
    have h1' : (UQᴴ * UQ) ⊗ₖ (1 : CMatrix B B) = (1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix B B) := by
      have hu := hU1
      rw [hFact, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hW20.1,
        ← Matrix.one_kronecker_one] at hu
      exact hu
    have hUQ1 : UQᴴ * UQ = 1 := by
      ext i j
      let b0 : B := Classical.arbitrary B
      have h := congrFun (congrFun h1' (i, b0)) (j, b0)
      simpa only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one] using h
    exact ⟨hUQ1, mul_eq_one_comm.mp hUQ1⟩
  exact ⟨UQ, W₂₀, hUQ_unit, hW20, hFact⟩

/-- Any pair of complementary orthogonal Hermitian projections `Q 0, Q 1` on `Qubit × B` with
`Tr(Q 0) = |B|` is simultaneously unitarily diagonalizable to `(orderProj 0, orderProj 1)`. -/
theorem exists_unitary_diag_orderProj {B : Type} [Fintype B] [DecidableEq B]
    (Q : Qubit → CMatrix (Qubit × B) (Qubit × B))
    (hH : ∀ c, (Q c).IsHermitian) (hIdem : ∀ c, Q c * Q c = Q c)
    (hSum : Q 0 + Q 1 = 1) (hTr0 : Matrix.trace (Q 0) = (Fintype.card B : ℂ)) :
    ∃ E : CMatrix (Qubit × B) (Qubit × B),
      (Eᴴ * E = 1 ∧ E * Eᴴ = 1) ∧
      (∀ c : Qubit, Eᴴ * Q c * E = orderProj c) := by
  let hH0 := hH 0
  let U0 : CMatrix (Qubit × B) (Qubit × B) := (hH0.eigenvectorUnitary : CMatrix (Qubit × B) (Qubit × B))
  have hU0_1 : U0ᴴ * U0 = 1 := by
    simpa only [U0, Matrix.star_eq_conjTranspose] using (Unitary.coe_star_mul_self hH0.eigenvectorUnitary)
  have hU0_2 : U0 * U0ᴴ = 1 := mul_eq_one_comm.mp hU0_1
  have hDiag : U0ᴴ * Q 0 * U0 = Matrix.diagonal (fun x => (hH0.eigenvalues x : ℂ)) := by
    have hspec : Q 0 = U0 * Matrix.diagonal (fun x => (hH0.eigenvalues x : ℂ)) * U0ᴴ := by
      simpa only [U0, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH0.spectral_theorem
    conv_lhs => rw [hspec]
    calc U0ᴴ * (U0 * Matrix.diagonal (fun x => (hH0.eigenvalues x : ℂ)) * U0ᴴ) * U0
        = (U0ᴴ * U0) * Matrix.diagonal (fun x => (hH0.eigenvalues x : ℂ)) * (U0ᴴ * U0) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun x => (hH0.eigenvalues x : ℂ)) := by
          rw [hU0_1, Matrix.one_mul, Matrix.mul_one]
  -- Every eigenvalue of Q 0 is 0 or 1
  have hEig01 : ∀ x : Qubit × B, hH0.eigenvalues x = 0 ∨ hH0.eigenvalues x = 1 := by
    intro x
    have hSq : (U0ᴴ * Q 0 * U0) * (U0ᴴ * Q 0 * U0) = U0ᴴ * Q 0 * U0 := by
      calc U0ᴴ * Q 0 * U0 * (U0ᴴ * Q 0 * U0)
          = U0ᴴ * Q 0 * (U0 * U0ᴴ) * Q 0 * U0 := by simp only [Matrix.mul_assoc]
        _ = U0ᴴ * (Q 0 * Q 0) * U0 := by rw [hU0_2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U0ᴴ * Q 0 * U0 := by rw [hIdem 0]
    rw [hDiag, Matrix.diagonal_mul_diagonal] at hSq
    have hx := congrArg Complex.re (congrFun (congrFun hSq x) x)
    simp only [Matrix.diagonal_apply_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] at hx
    have hfac : hH0.eigenvalues x * (hH0.eigenvalues x - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  -- Count how many eigenvalues are 1: Tr(Q 0) = card {x | eigenvalues x = 1}
  let S1 : Finset (Qubit × B) := Finset.univ.filter fun x => hH0.eigenvalues x = 1
  let S0 : Finset (Qubit × B) := Finset.univ.filter fun x => hH0.eigenvalues x ≠ 1
  have hCard1 : S1.card = Fintype.card B := by
    have hTrEq : Matrix.trace (Q 0) = ∑ x : Qubit × B, (hH0.eigenvalues x : ℂ) := by
      have h1 : Matrix.trace (Q 0) = Matrix.trace (U0ᴴ * Q 0 * U0) := by
        calc Matrix.trace (Q 0) = Matrix.trace (Q 0 * (U0 * U0ᴴ)) := by rw [hU0_2, Matrix.mul_one]
          _ = Matrix.trace ((Q 0 * U0) * U0ᴴ) := by rw [Matrix.mul_assoc]
          _ = Matrix.trace (U0ᴴ * (Q 0 * U0)) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace (U0ᴴ * Q 0 * U0) := by rw [Matrix.mul_assoc]
      rw [h1, hDiag, Matrix.trace_diagonal]
    have hSum1 : (∑ x : Qubit × B, (hH0.eigenvalues x : ℂ)) = (S1.card : ℂ) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases hEig01 x with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hTrEq, hSum1] at hTr0
    exact Nat.cast_injective (R := ℂ) hTr0
  have hCard0 : S0.card = Fintype.card B := by
    have hTot : S1.card + S0.card = Fintype.card (Qubit × B) := by
      simpa only [S1, S0] using Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (p := fun x : Qubit × B => hH0.eigenvalues x = 1)
    have hProd : Fintype.card (Qubit × B) = 2 * Fintype.card B := by
      rw [Fintype.card_prod]; rfl
    omega
  -- Build equivalence σ : Qubit × B ≃ Qubit × B mapping (0, ·) to S1 and (1, ·) to S0
  have e1 : B ≃ {x : Qubit × B // x ∈ S1} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, hCard1])
  have e0 : B ≃ {x : Qubit × B // x ∈ S0} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, hCard0])
  have hDisj : Disjoint S1 S0 := Finset.disjoint_filter.mpr fun _ _ h1 h0 => h0 h1
  let σFun : Qubit × B → Qubit × B := fun p =>
    if p.1 = 0 then (e1 p.2).1 else (e0 p.2).1
  have hσ_inj : Function.Injective σFun := by
    rintro ⟨c1, b1⟩ ⟨c2, b2⟩ hEq
    fin_cases c1 <;> fin_cases c2
    · have hEq' : (e1 b1).1 = (e1 b2).1 := by simpa [σFun] using hEq
      exact Prod.ext rfl (e1.injective (Subtype.ext hEq'))
    · have hEq' : (e1 b1).1 = (e0 b2).1 := by simpa [σFun] using hEq
      have hm1 : (e1 b1).1 ∈ S1 := (e1 b1).2
      rw [hEq'] at hm1
      exact (Finset.disjoint_left.mp hDisj hm1 (e0 b2).2).elim
    · have hEq' : (e0 b1).1 = (e1 b2).1 := by simpa [σFun] using hEq
      have hm0 : (e0 b1).1 ∈ S0 := (e0 b1).2
      rw [hEq'] at hm0
      exact (Finset.disjoint_right.mp hDisj hm0 (e1 b2).2).elim
    · have hEq' : (e0 b1).1 = (e0 b2).1 := by simpa [σFun] using hEq
      exact Prod.ext rfl (e0.injective (Subtype.ext hEq'))
  let σ : Qubit × B ≃ Qubit × B := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
  let P : CMatrix (Qubit × B) (Qubit × B) := Matrix.submatrix (1 : CMatrix (Qubit × B) (Qubit × B)) id σ
  have hP1 : Pᴴ * P = 1 := by
    ext p q
    simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (σ p)]
    · by_cases hpq : p = q
      · subst hpq; simp
      · simp [hpq, σ.injective.ne hpq]
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hP2 : P * Pᴴ = 1 := mul_eq_one_comm.mp hP1
  let E : CMatrix (Qubit × B) (Qubit × B) := U0 * P
  have hE1 : Eᴴ * E = 1 := by
    dsimp only [E]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U0ᴴ, hU0_1, Matrix.one_mul, hP1]
  have hE2 : E * Eᴴ = 1 := mul_eq_one_comm.mp hE1
  have hE0 : Eᴴ * Q 0 * E = orderProj 0 := by
    have hStep : Eᴴ * Q 0 * E = Pᴴ * Matrix.diagonal (fun x => (hH0.eigenvalues x : ℂ)) * P := by
      dsimp only [E]
      rw [Matrix.conjTranspose_mul]
      calc Pᴴ * U0ᴴ * Q 0 * (U0 * P)
          = Pᴴ * (U0ᴴ * Q 0 * U0) * P := by simp only [Matrix.mul_assoc]
        _ = Pᴴ * Matrix.diagonal (fun x => (hH0.eigenvalues x : ℂ)) * P := by rw [hDiag]
    rw [hStep]
    ext p q
    simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, Matrix.diagonal_apply, orderProj]
    rw [Finset.sum_eq_single (σ q)]
    · rw [Finset.sum_eq_single (σ p)]
      · by_cases hpq : p = q
        · subst hpq
          simp only [ite_true, mul_one, one_mul, star_one]
          rcases p with ⟨c, b⟩
          fin_cases c
          · have h1 : hH0.eigenvalues (σ (0, b)) = 1 :=
              (Finset.mem_filter.mp (e1 b).2).2
            simp [h1]
          · have hne : hH0.eigenvalues (σ (1, b)) ≠ 1 :=
              (Finset.mem_filter.mp (e0 b).2).2
            have h0 : hH0.eigenvalues (σ (1, b)) = 0 := (hEig01 _).resolve_right hne
            simp [h0]
        · simp [hpq, σ.injective.ne hpq]
      · intro x _ hx; simp [hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  refine ⟨E, ⟨hE1, hE2⟩, ?_⟩
  intro c; fin_cases c
  · exact hE0
  · change Eᴴ * Q 1 * E = orderProj 1
    have hQ1 : Q 1 = 1 - Q 0 := eq_sub_of_add_eq' hSum
    rw [hQ1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hE1, hE0]
    ext ⟨a1, s1⟩ ⟨a2, s2⟩
    fin_cases a1 <;> fin_cases a2 <;>
      by_cases hs : s1 = s2 <;>
      simp [orderProj, hs]

/-! #### 2×2 Block-Span Classification (`Classical` vs `Non-Classical`) -/

/-- The `(b1, b2)` site-B block of a two-qubit matrix `ω`, acting on site A. -/
def blockA (ω : CMatrix Path Path) (b1 b2 : Qubit) : CMatrix Qubit Qubit :=
  fun a1 a2 => ω (a1, b1) (a2, b2)

/-- Conjugating a two-qubit matrix on site A conjugates every site-A block directly. -/
theorem blockA_conj_left (E : CMatrix Qubit Qubit) (ω : CMatrix Path Path) (b1 b2 : Qubit) :
    blockA ((Eᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω * (E ⊗ₖ (1 : CMatrix Qubit Qubit))) b1 b2 =
      Eᴴ * blockA ω b1 b2 * E := by
  ext a1 a2
  simp only [blockA, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single b2]
  · simp only [ite_true, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_eq_single b1]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · intro h; exact (h (Finset.mem_univ b1)).elim
  · intro y _ hy; simp [hy]
  · intro h; exact (h (Finset.mem_univ b2)).elim

/-- `ω` is classical on site A: block-diagonal in some orthonormal qubit basis `EA`. -/
def IsClassicalA (ω : CMatrix Path Path) : Prop :=
  ∃ (EA : CMatrix Qubit Qubit) (τ : Qubit → CMatrix Qubit Qubit),
    (EAᴴ * EA = 1 ∧ EA * EAᴴ = 1) ∧
    (∀ a, (τ a).PosSemidef) ∧
    ω = ∑ a : Qubit, (EA * diagProj2 a * EAᴴ) ⊗ₖ τ a

/-- `ω` has two non-commuting PSD matrices (with unequal eigenvalues and incompatible eigenbases)
in the complex span of its site-A blocks `blockA ω b1 b2`. -/
def HasTwoNonCommutingInSpanA (ω : CMatrix Path Path) : Prop :=
  ∃ (E₁ E₂ : CMatrix Qubit Qubit) (p₁ q₁ p₂ q₂ : ℝ),
    (E₁ᴴ * E₁ = 1 ∧ E₁ * E₁ᴴ = 1) ∧
    (E₂ᴴ * E₂ = 1 ∧ E₂ * E₂ᴴ = 1) ∧
    0 ≤ p₁ ∧ 0 ≤ q₁ ∧ p₁ ≠ q₁ ∧
    0 ≤ p₂ ∧ 0 ≤ q₂ ∧ p₂ ≠ q₂ ∧
    (∀ a b : Qubit, (E₁ᴴ * E₂) a b ≠ 0) ∧
    (∃ c₁ : Qubit → Qubit → ℂ,
      (p₁ : ℂ) • (E₁ * diagProj2 0 * E₁ᴴ) + (q₁ : ℂ) • (E₁ * diagProj2 1 * E₁ᴴ) =
        ∑ b1 : Qubit, ∑ b2 : Qubit, c₁ b1 b2 • blockA ω b1 b2) ∧
    (∃ c₂ : Qubit → Qubit → ℂ,
      (p₂ : ℂ) • (E₂ * diagProj2 0 * E₂ᴴ) + (q₂ : ℂ) • (E₂ * diagProj2 1 * E₂ᴴ) =
        ∑ b1 : Qubit, ∑ b2 : Qubit, c₂ b1 b2 • blockA ω b1 b2)

/-- If two `2 × 2` Hermitian PSD matrices `σ₁, σ₂` do NOT commute (`σ₁ * σ₂ ≠ σ₂ * σ₁`), then
their spectral decompositions give incompatible eigenbases (`∀ a b, (E₁ᴴ * E₂) a b ≠ 0`) and
distinct nonnegative eigenvalues (`p₁ ≠ q₁`, `p₂ ≠ q₂`). -/
theorem incompatible_eigenbases_of_noncommuting_psd (σ₁ σ₂ : CMatrix Qubit Qubit)
    (h1 : σ₁.PosSemidef) (h2 : σ₂.PosSemidef) (hNC : σ₁ * σ₂ ≠ σ₂ * σ₁) :
    ∃ (E₁ E₂ : CMatrix Qubit Qubit) (p₁ q₁ p₂ q₂ : ℝ),
      (E₁ᴴ * E₁ = 1 ∧ E₁ * E₁ᴴ = 1) ∧
      (E₂ᴴ * E₂ = 1 ∧ E₂ * E₂ᴴ = 1) ∧
      0 ≤ p₁ ∧ 0 ≤ q₁ ∧ p₁ ≠ q₁ ∧
      0 ≤ p₂ ∧ 0 ≤ q₂ ∧ p₂ ≠ q₂ ∧
      (∀ a b : Qubit, (E₁ᴴ * E₂) a b ≠ 0) ∧
      σ₁ = (p₁ : ℂ) • (E₁ * diagProj2 0 * E₁ᴴ) + (q₁ : ℂ) • (E₁ * diagProj2 1 * E₁ᴴ) ∧
      σ₂ = (p₂ : ℂ) • (E₂ * diagProj2 0 * E₂ᴴ) + (q₂ : ℂ) • (E₂ * diagProj2 1 * E₂ᴴ) := by
  let hH1 := h1.isHermitian
  let hH2 := h2.isHermitian
  let E₁ : CMatrix Qubit Qubit := (hH1.eigenvectorUnitary : CMatrix Qubit Qubit)
  let E₂ : CMatrix Qubit Qubit := (hH2.eigenvectorUnitary : CMatrix Qubit Qubit)
  have hE1_1 : E₁ᴴ * E₁ = 1 := by
    simpa only [E₁, Matrix.star_eq_conjTranspose] using (Unitary.coe_star_mul_self hH1.eigenvectorUnitary)
  have hE1_2 : E₁ * E₁ᴴ = 1 := mul_eq_one_comm.mp hE1_1
  have hE2_1 : E₂ᴴ * E₂ = 1 := by
    simpa only [E₂, Matrix.star_eq_conjTranspose] using (Unitary.coe_star_mul_self hH2.eigenvectorUnitary)
  have hE2_2 : E₂ * E₂ᴴ = 1 := mul_eq_one_comm.mp hE2_1
  let p₁ := hH1.eigenvalues 0
  let q₁ := hH1.eigenvalues 1
  let p₂ := hH2.eigenvalues 0
  let q₂ := hH2.eigenvalues 1
  have hDecomp : ∀ (σ : CMatrix Qubit Qubit) (hH : σ.IsHermitian),
      σ = (hH.eigenvalues 0 : ℂ) • ((hH.eigenvectorUnitary : CMatrix Qubit Qubit) * diagProj2 0 *
            (hH.eigenvectorUnitary : CMatrix Qubit Qubit)ᴴ) +
          (hH.eigenvalues 1 : ℂ) • ((hH.eigenvectorUnitary : CMatrix Qubit Qubit) * diagProj2 1 *
            (hH.eigenvectorUnitary : CMatrix Qubit Qubit)ᴴ) := by
    intro σ hH
    have hspec : σ = (hH.eigenvectorUnitary : CMatrix Qubit Qubit) *
        Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
        (hH.eigenvectorUnitary : CMatrix Qubit Qubit)ᴴ := by
      simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
    have hDiag : Matrix.diagonal (fun i : Qubit => (hH.eigenvalues i : ℂ)) =
        (hH.eigenvalues 0 : ℂ) • diagProj2 0 + (hH.eigenvalues 1 : ℂ) • diagProj2 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2]
    conv_lhs => rw [hspec, hDiag]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul]
  have hσ1 : σ₁ = (p₁ : ℂ) • (E₁ * diagProj2 0 * E₁ᴴ) + (q₁ : ℂ) • (E₁ * diagProj2 1 * E₁ᴴ) :=
    hDecomp σ₁ hH1
  have hσ2 : σ₂ = (p₂ : ℂ) • (E₂ * diagProj2 0 * E₂ᴴ) + (q₂ : ℂ) • (E₂ * diagProj2 1 * E₂ᴴ) :=
    hDecomp σ₂ hH2
  have hpq1 : p₁ ≠ q₁ := by
    intro heq
    have hSc : σ₁ = (p₁ : ℂ) • (1 : CMatrix Qubit Qubit) := by
      rw [hσ1, ← heq, ← smul_add, ← Matrix.add_mul, ← Matrix.mul_add, diagProj2_sum,
        Matrix.mul_one, hE1_2]
    apply hNC
    rw [hSc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hpq2 : p₂ ≠ q₂ := by
    intro heq
    have hSc : σ₂ = (p₂ : ℂ) • (1 : CMatrix Qubit Qubit) := by
      rw [hσ2, ← heq, ← smul_add, ← Matrix.add_mul, ← Matrix.mul_add, diagProj2_sum,
        Matrix.mul_one, hE2_2]
    apply hNC
    rw [hSc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hIncomp : ∀ a b : Qubit, (E₁ᴴ * E₂) a b ≠ 0 := by
    let C := E₁ᴴ * E₂
    have hC1 : Cᴴ * C = 1 := by
      dsimp only [C]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc E₁, hE1_2, Matrix.one_mul, hE2_1]
    have hC2 : C * Cᴴ = 1 := mul_eq_one_comm.mp hC1
    -- If any entry of a 2×2 unitary C is 0, then C * diag * Cᴴ is diagonal, so σ₁ and σ₂ commute!
    have hDiagIfZero : (∃ a b : Qubit, C a b = 0) →
        ∃ d0 d1 : ℂ, C * Matrix.diagonal (fun i : Qubit => if i = 0 then (p₂ : ℂ) else (q₂ : ℂ)) * Cᴴ =
          Matrix.diagonal (fun i : Qubit => if i = 0 then d0 else d1) := by
      rintro ⟨a, b, hab⟩
      -- From unitarity of C, C a b = 0 forces the other off-diagonal (or diagonal) entry to be 0 too
      have h00_01 : C 0 0 * star (C 0 1) + C 1 0 * star (C 1 1) = 0 := by
        have h := congrFun (congrFun hC1 1) 0
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm] using h
      have h00_10 : C 0 0 * star (C 1 0) + C 0 1 * star (C 1 1) = 0 := by
        have h := congrFun (congrFun hC2 0) 1
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
      have hCol0 : C 0 0 * star (C 0 0) + C 1 0 * star (C 1 0) = 1 := by
        have h := congrFun (congrFun hC1 0) 0
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm] using h
      have hCol1 : C 0 1 * star (C 0 1) + C 1 1 * star (C 1 1) = 1 := by
        have h := congrFun (congrFun hC1 1) 1
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm] using h
      have hRow0 : C 0 0 * star (C 0 0) + C 0 1 * star (C 0 1) = 1 := by
        have h := congrFun (congrFun hC2 0) 0
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
      have hRow1 : C 1 0 * star (C 1 0) + C 1 1 * star (C 1 1) = 1 := by
        have h := congrFun (congrFun hC2 1) 1
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
      have hDiagOrAnti : (C 0 1 = 0 ∧ C 1 0 = 0) ∨ (C 0 0 = 0 ∧ C 1 1 = 0) := by
        fin_cases a <;> fin_cases b
        · change C 0 0 = 0 at hab
          right; refine ⟨hab, ?_⟩
          rw [hab, zero_mul, zero_add] at hCol0 h00_10
          have h01ne : C 0 1 ≠ 0 := by
            rw [hab, zero_mul, zero_add] at hRow0
            exact fun h => by rw [h, zero_mul] at hRow0; exact zero_ne_one hRow0
          have hst : star (C 1 1) = 0 := (mul_eq_zero.mp h00_10).resolve_left h01ne
          simpa using congrArg star hst
        · change C 0 1 = 0 at hab
          left; refine ⟨hab, ?_⟩
          rw [hab, star_zero, mul_zero, zero_add] at h00_01
          rw [hab, zero_mul, zero_add] at hCol1
          have h11ne : C 1 1 ≠ 0 := fun h => by rw [h, zero_mul] at hCol1; exact zero_ne_one hCol1
          have hst11 : star (C 1 1) ≠ 0 := fun h => h11ne (by simpa using congrArg star h)
          exact (mul_eq_zero.mp h00_01).resolve_right hst11
        · change C 1 0 = 0 at hab
          left; refine ⟨?_, hab⟩
          rw [hab, zero_mul, add_zero] at h00_01
          rw [hab, zero_mul, add_zero] at hCol0
          have h00ne : C 0 0 ≠ 0 := fun h => by rw [h, zero_mul] at hCol0; exact zero_ne_one hCol0
          have hst : star (C 0 1) = 0 := (mul_eq_zero.mp h00_01).resolve_left h00ne
          simpa using congrArg star hst
        · change C 1 1 = 0 at hab
          right; refine ⟨?_, hab⟩
          rw [hab, star_zero, mul_zero, add_zero] at h00_01
          rw [hab, zero_mul, add_zero] at hCol1
          have h01ne : C 0 1 ≠ 0 := fun h => by rw [h, zero_mul] at hCol1; exact zero_ne_one hCol1
          have hst01 : star (C 0 1) ≠ 0 := fun h => h01ne (by simpa using congrArg star h)
          exact (mul_eq_zero.mp h00_01).resolve_right hst01
      rcases hDiagOrAnti with ⟨h01, h10⟩ | ⟨h00, h11⟩
      · refine ⟨(p₂ : ℂ), (q₂ : ℂ), ?_⟩
        rw [h01, zero_mul, add_zero] at hRow0
        rw [h10, zero_mul, zero_add] at hRow1
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
            Fin.sum_univ_two, h01, h10]
        · calc C 0 0 * (p₂ : ℂ) * star (C 0 0) = (p₂ : ℂ) * (C 0 0 * star (C 0 0)) := by ring
            _ = (p₂ : ℂ) := by rw [hRow0, mul_one]
        · calc C 1 1 * (q₂ : ℂ) * star (C 1 1) = (q₂ : ℂ) * (C 1 1 * star (C 1 1)) := by ring
            _ = (q₂ : ℂ) := by rw [hRow1, mul_one]
      · refine ⟨(q₂ : ℂ), (p₂ : ℂ), ?_⟩
        rw [h00, zero_mul, zero_add] at hRow0
        rw [h11, zero_mul, add_zero] at hRow1
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
            Fin.sum_univ_two, h00, h11]
        · calc C 0 1 * (q₂ : ℂ) * star (C 0 1) = (q₂ : ℂ) * (C 0 1 * star (C 0 1)) := by ring
            _ = (q₂ : ℂ) := by rw [hRow0, mul_one]
        · calc C 1 0 * (p₂ : ℂ) * star (C 1 0) = (p₂ : ℂ) * (C 1 0 * star (C 1 0)) := by ring
            _ = (p₂ : ℂ) := by rw [hRow1, mul_one]
    intro a b hab
    obtain ⟨d0, d1, hDiag2⟩ := hDiagIfZero ⟨a, b, hab⟩
    have hD1 : E₁ᴴ * σ₁ * E₁ = Matrix.diagonal (fun i : Qubit => if i = 0 then (p₁ : ℂ) else (q₁ : ℂ)) := by
      let D₁ := Matrix.diagonal (fun i : Qubit => if i = 0 then (p₁ : ℂ) else (q₁ : ℂ))
      have hspec1 : σ₁ = E₁ * D₁ * E₁ᴴ := by
        rw [hσ1]
        have hdm : D₁ = (p₁ : ℂ) • diagProj2 0 + (q₁ : ℂ) • diagProj2 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [D₁, diagProj2]
        rw [hdm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.smul_mul]
      rw [hspec1]
      calc E₁ᴴ * (E₁ * D₁ * E₁ᴴ) * E₁
          = (E₁ᴴ * E₁) * D₁ * (E₁ᴴ * E₁) := by simp only [Matrix.mul_assoc]
        _ = D₁ := by rw [hE1_1, Matrix.one_mul, Matrix.mul_one]
    have hD2 : E₁ᴴ * σ₂ * E₁ = Matrix.diagonal (fun i : Qubit => if i = 0 then d0 else d1) := by
      let D₂ := Matrix.diagonal (fun i : Qubit => if i = 0 then (p₂ : ℂ) else (q₂ : ℂ))
      have hspec2 : σ₂ = E₂ * D₂ * E₂ᴴ := by
        rw [hσ2]
        have hdm : D₂ = (p₂ : ℂ) • diagProj2 0 + (q₂ : ℂ) • diagProj2 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [D₂, diagProj2]
        rw [hdm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.smul_mul]
      rw [hspec2]
      calc E₁ᴴ * (E₂ * D₂ * E₂ᴴ) * E₁
          = (E₁ᴴ * E₂) * D₂ * (E₁ᴴ * E₂)ᴴ := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i : Qubit => if i = 0 then d0 else d1) := hDiag2
    have hComm : (E₁ᴴ * σ₁ * E₁) * (E₁ᴴ * σ₂ * E₁) = (E₁ᴴ * σ₂ * E₁) * (E₁ᴴ * σ₁ * E₁) := by
      rw [hD1, hD2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; exact mul_comm _ _
    have hEq1 : (E₁ᴴ * σ₁ * E₁) * (E₁ᴴ * σ₂ * E₁) = E₁ᴴ * (σ₁ * σ₂) * E₁ := by
      calc E₁ᴴ * σ₁ * E₁ * (E₁ᴴ * σ₂ * E₁)
          = E₁ᴴ * σ₁ * (E₁ * E₁ᴴ) * σ₂ * E₁ := by simp only [Matrix.mul_assoc]
        _ = E₁ᴴ * (σ₁ * σ₂) * E₁ := by rw [hE1_2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hEq2 : (E₁ᴴ * σ₂ * E₁) * (E₁ᴴ * σ₁ * E₁) = E₁ᴴ * (σ₂ * σ₁) * E₁ := by
      calc E₁ᴴ * σ₂ * E₁ * (E₁ᴴ * σ₁ * E₁)
          = E₁ᴴ * σ₂ * (E₁ * E₁ᴴ) * σ₁ * E₁ := by simp only [Matrix.mul_assoc]
        _ = E₁ᴴ * (σ₂ * σ₁) * E₁ := by rw [hE1_2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hEq1, hEq2] at hComm
    apply hNC
    calc σ₁ * σ₂ = E₁ * (E₁ᴴ * (σ₁ * σ₂) * E₁) * E₁ᴴ := by
          calc σ₁ * σ₂ = (E₁ * E₁ᴴ) * (σ₁ * σ₂) * (E₁ * E₁ᴴ) := by rw [hE1_2, Matrix.one_mul, Matrix.mul_one]
            _ = E₁ * (E₁ᴴ * (σ₁ * σ₂) * E₁) * E₁ᴴ := by simp only [Matrix.mul_assoc]
      _ = E₁ * (E₁ᴴ * (σ₂ * σ₁) * E₁) * E₁ᴴ := by rw [hComm]
      _ = σ₂ * σ₁ := by
          calc E₁ * (E₁ᴴ * (σ₂ * σ₁) * E₁) * E₁ᴴ = (E₁ * E₁ᴴ) * (σ₂ * σ₁) * (E₁ * E₁ᴴ) := by simp only [Matrix.mul_assoc]
            _ = σ₂ * σ₁ := by rw [hE1_2, Matrix.one_mul, Matrix.mul_one]
  exact ⟨E₁, E₂, p₁, q₁, p₂, q₂, ⟨hE1_1, hE1_2⟩, ⟨hE2_1, hE2_2⟩,
    h1.eigenvalues_nonneg 0, h1.eigenvalues_nonneg 1, hpq1,
    h2.eigenvalues_nonneg 0, h2.eigenvalues_nonneg 1, hpq2,
    hIncomp, hσ1, hσ2⟩

/-- Two `2 × 2` matrices that vanish on row and column `i0` commute. -/
private theorem comm_of_zero_row_col_qubit (i0 : Qubit) (M1 M2 : CMatrix Qubit Qubit)
    (h1 : ∀ a1 a2, (a1 = i0 ∨ a2 = i0) → M1 a1 a2 = 0)
    (h2 : ∀ a1 a2, (a1 = i0 ∨ a2 = i0) → M2 a1 a2 = 0) :
    M1 * M2 = M2 * M1 := by
  ext a1 a2
  simp only [Matrix.mul_apply]
  by_cases ha1 : a1 = i0
  · rw [Finset.sum_eq_zero (fun k _ => by rw [h1 a1 k (Or.inl ha1), zero_mul]),
        Finset.sum_eq_zero (fun k _ => by rw [h2 a1 k (Or.inl ha1), zero_mul])]
  · by_cases ha2 : a2 = i0
    · rw [Finset.sum_eq_zero (fun k _ => by rw [h2 k a2 (Or.inr ha2), mul_zero]),
          Finset.sum_eq_zero (fun k _ => by rw [h1 k a2 (Or.inr ha2), mul_zero])]
    · have haEq : a1 = a2 := by fin_cases i0 <;> fin_cases a1 <;> fin_cases a2 <;> simp_all
      subst haEq
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = i0
      · rw [h1 a1 k (Or.inr hk), h2 a1 k (Or.inr hk), zero_mul, zero_mul]
      · have hka : k = a1 := by fin_cases i0 <;> fin_cases a1 <;> fin_cases k <;> simp_all
        subst hka
        exact mul_comm _ _

/-- **Exact `2 × 2` Block-Span Classification under `QFTContext`:**
For every `ctx : QFTContext B`, site A is EITHER classical (`IsClassicalA ctx.ω.matrix`) OR
non-classical with two non-commuting PSD matrices in the block span (`HasTwoNonCommutingInSpanA ctx.ω.matrix`). -/
theorem qft_siteA_classical_or_noncommuting {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) :
    IsClassicalA ctx.ω.matrix ∨ HasTwoNonCommutingInSpanA ctx.ω.matrix := by
  let ω := ctx.ω.matrix
  -- Helper: membership in span_ℂ {blockA ω b1 b2}
  let InSpan (M : CMatrix Qubit Qubit) : Prop :=
    ∃ c : Qubit → Qubit → ℂ, M = ∑ b1 : Qubit, ∑ b2 : Qubit, c b1 b2 • blockA ω b1 b2
  have hSpan_add : ∀ {M₁ M₂}, InSpan M₁ → InSpan M₂ → InSpan (M₁ + M₂) := by
    rintro M₁ M₂ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    refine ⟨fun b1 b2 => c₁ b1 b2 + c₂ b1 b2, ?_⟩
    ext a1 a2
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib]
  have hSpan_smul : ∀ (α : ℂ) {M}, InSpan M → InSpan (α • M) := by
    rintro α M ⟨c, rfl⟩
    refine ⟨fun b1 b2 => α * c b1 b2, ?_⟩
    ext a1 a2
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hBlock_adj : ∀ b1 b2 : Qubit, (blockA ω b1 b2)ᴴ = blockA ω b2 b1 := by
    intro b1 b2; ext a1 a2
    have hH := congrFun (congrFun ctx.ω.positive.isHermitian.eq (a1, b2)) (a2, b1)
    simpa only [blockA, Matrix.conjTranspose_apply] using hH
  have hSpan_adj : ∀ {M}, InSpan M → InSpan Mᴴ := by
    rintro M ⟨c, rfl⟩
    refine ⟨fun b1 b2 => star (c b2 b1), ?_⟩
    rw [Matrix.conjTranspose_sum]
    simp_rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, hBlock_adj]
    exact Finset.sum_comm
  -- Reduced density rA = blockA ω 0 0 + blockA ω 1 1 ∈ InSpan
  let rA : CMatrix Qubit Qubit := blockA ω 0 0 + blockA ω 1 1
  have hrA_span : InSpan rA := by
    refine ⟨fun b1 b2 => if b1 = b2 then 1 else 0, ?_⟩
    ext a1 a2
    simp [rA, blockA, Fin.sum_univ_two]
  have hrA_pos : rA.PosSemidef := by
    have hEq : rA = partialTraceRight ω := by
      ext a1 a2; simp [rA, blockA, partialTraceRight, Fin.sum_univ_two]
    rw [hEq]
    exact ctx.ω.marginalRight.positive
  have hrA_tr : Matrix.trace rA = 1 := by
    have hEq : rA = partialTraceRight ω := by
      ext a1 a2; simp [rA, blockA, partialTraceRight, Fin.sum_univ_two]
    rw [hEq]
    exact ctx.ω.marginalRight.trace_one
  -- Check whether ALL 4 blocks commute with each other
  by_cases hComm : ∀ b1 b2 d1 d2 : Qubit, blockA ω b1 b2 * blockA ω d1 d2 = blockA ω d1 d2 * blockA ω b1 b2
  · left
    -- Case 1: Commutative span. Either every block is scalar (contradicts TO+) or some Hermitian H ∈ InSpan is non-scalar!
    by_cases hAllScalar : ∀ b1 b2 : Qubit, ∃ s : ℂ, blockA ω b1 b2 = s • (1 : CMatrix Qubit Qubit)
    · exfalso
      choose s hs using hAllScalar
      have hω_eq : ω = (1 : CMatrix Qubit Qubit) ⊗ₖ (Matrix.of fun b1 b2 => s b1 b2) := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        have h := congrFun (congrFun (hs b1 b2) a1) a2
        simpa only [blockA, Matrix.smul_apply, Matrix.one_apply, Matrix.kroneckerMap_apply,
          Matrix.of_apply, smul_eq_mul, mul_comm] using h
      have hs_pos : (Matrix.of fun b1 b2 => s b1 b2).PosSemidef := by
        have hEq : (Matrix.of fun b1 b2 => s b1 b2) =
            (2⁻¹ : ℝ) • partialTraceRight (swapPathMatrix ω) := by
          ext b1 b2
          simp only [Matrix.of_apply, Matrix.smul_apply, Complex.real_smul, partialTraceRight,
            swapPathMatrix, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
            hω_eq, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Fin.sum_univ_two,
            Complex.ofReal_inv, Complex.ofReal_ofNat]
          ring
        rw [hEq]
        have hSwapPos : (swapPathMatrix ω).PosSemidef :=
          (ctx.ω.reindex (Equiv.prodComm Qubit Qubit)).positive
        have hMarg : (partialTraceRight (swapPathMatrix ω)).PosSemidef :=
          ((ctx.ω.reindex (Equiv.prodComm Qubit Qubit)).marginalRight).positive
        exact hMarg.smul (by norm_num)
      exact toPlus_not_scalar_left ctx _ hs_pos hω_eq
    · push_neg at hAllScalar
      obtain ⟨b1₀, b2₀, hNonSc⟩ := hAllScalar
      -- Either H₁ = block + blockᴴ or H₂ = I • (block - blockᴴ) is a non-scalar Hermitian in InSpan
      let H₁ : CMatrix Qubit Qubit := blockA ω b1₀ b2₀ + (blockA ω b1₀ b2₀)ᴴ
      let H₂ : CMatrix Qubit Qubit := Complex.I • (blockA ω b1₀ b2₀ - (blockA ω b1₀ b2₀)ᴴ)
      have hH1 : H₁.IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
      have hH2 : H₂.IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_conjTranspose]
        ext i j; simp [H₂]; ring
      have hPick : ∃ H : CMatrix Qubit Qubit, H.IsHermitian ∧
          (∀ b1 b2, blockA ω b1 b2 * H = H * blockA ω b1 b2) ∧
          (∀ s : ℂ, H ≠ s • (1 : CMatrix Qubit Qubit)) := by
        by_cases h1 : ∀ s : ℂ, H₁ ≠ s • (1 : CMatrix Qubit Qubit)
        · refine ⟨H₁, hH1, ?_, h1⟩
          intro b1 b2
          dsimp only [H₁]
          rw [hBlock_adj, Matrix.mul_add, Matrix.add_mul, hComm b1 b2 b1₀ b2₀, hComm b1 b2 b2₀ b1₀]
        · push_neg at h1
          obtain ⟨s1, hs1⟩ := h1
          refine ⟨H₂, hH2, ?_, ?_⟩
          · intro b1 b2
            dsimp only [H₂]
            rw [hBlock_adj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
              hComm b1 b2 b1₀ b2₀, hComm b1 b2 b2₀ b1₀]
          · intro s2 hs2
            apply hNonSc ((s1 - Complex.I * s2) / 2)
            ext i j
            have e1 := congrFun (congrFun hs1 i) j
            have e2 := congrFun (congrFun hs2 i) j
            simp only [H₁, H₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2
            simp only [Matrix.smul_apply, smul_eq_mul]
            have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
            linear_combination (1 / 2 : ℂ) * e1 - (Complex.I / 2 : ℂ) * e2 +
              (1 / 2 : ℂ) * (blockA ω b1₀ b2₀ i j - (blockA ω b1₀ b2₀)ᴴ i j) * hI2
      obtain ⟨H, hH, hHcomm, hHnonSc⟩ := hPick
      let EA : CMatrix Qubit Qubit := (hH.eigenvectorUnitary : CMatrix Qubit Qubit)
      have hEA1 : EAᴴ * EA = 1 := by
        simpa only [EA, Matrix.star_eq_conjTranspose] using (Unitary.coe_star_mul_self hH.eigenvectorUnitary)
      have hEA2 : EA * EAᴴ = 1 := mul_eq_one_comm.mp hEA1
      have hd_ne : hH.eigenvalues 0 ≠ hH.eigenvalues 1 := by
        intro heq
        apply hHnonSc (hH.eigenvalues 0 : ℂ)
        have hspec : H = EA * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * EAᴴ := by
          simpa only [EA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
        have hDiagSc : Matrix.diagonal (fun i : Qubit => (hH.eigenvalues i : ℂ)) =
            (hH.eigenvalues 0 : ℂ) • (1 : CMatrix Qubit Qubit) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [heq]
        conv_lhs => rw [hspec]
        rw [hDiagSc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hEA2]
      have hHdiag : EAᴴ * H * EA = Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
        have hspec : H = EA * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * EAᴴ := by
          simpa only [EA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
        conv_lhs => rw [hspec]
        calc EAᴴ * (EA * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * EAᴴ) * EA
            = (EAᴴ * EA) * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (EAᴴ * EA) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
              rw [hEA1, Matrix.one_mul, Matrix.mul_one]
      let ω' : CMatrix Path Path :=
        (EAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω * (EA ⊗ₖ (1 : CMatrix Qubit Qubit))
      have hω'_pos : ω'.PosSemidef := by
        have hEq : ω' = (EAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω * (EAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ := by
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
        rw [hEq]
        exact ctx.ω.positive.mul_mul_conjTranspose_same _
      have hω'_block : ∀ b1 b2 : Qubit, blockA ω' b1 b2 = EAᴴ * blockA ω b1 b2 * EA :=
        blockA_conj_left EA ω
      have hω'_offdiag : ∀ (a1 a2 b1 b2 : Qubit), a1 ≠ a2 → ω' (a1, b1) (a2, b2) = 0 := by
        intro a1 a2 b1 b2 hne
        have hC : blockA ω' b1 b2 * (EAᴴ * H * EA) = (EAᴴ * H * EA) * blockA ω' b1 b2 := by
          rw [hω'_block b1 b2]
          calc EAᴴ * blockA ω b1 b2 * EA * (EAᴴ * H * EA)
              = EAᴴ * (blockA ω b1 b2 * (EA * EAᴴ) * H) * EA := by simp only [Matrix.mul_assoc]
            _ = EAᴴ * (blockA ω b1 b2 * H) * EA := by rw [hEA2, Matrix.mul_one]
            _ = EAᴴ * (H * blockA ω b1 b2) * EA := by rw [hHcomm b1 b2]
            _ = EAᴴ * (H * (EA * EAᴴ) * blockA ω b1 b2) * EA := by rw [hEA2, Matrix.mul_one]
            _ = (EAᴴ * H * EA) * (EAᴴ * blockA ω b1 b2 * EA) := by simp only [Matrix.mul_assoc]
        rw [hHdiag] at hC
        have hent := congrFun (congrFun hC a1) a2
        simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
        have hdiff : ((hH.eigenvalues a2 : ℂ) - (hH.eigenvalues a1 : ℂ)) * blockA ω' b1 b2 a1 a2 = 0 := by
          linear_combination hent
        have hdneC : (hH.eigenvalues a2 : ℂ) - (hH.eigenvalues a1 : ℂ) ≠ 0 := by
          intro h0
          have hreal : hH.eigenvalues a2 = hH.eigenvalues a1 := Complex.ofReal_injective (sub_eq_zero.mp h0)
          fin_cases a1 <;> fin_cases a2
          · exact hne rfl
          · exact hd_ne hreal.symm
          · exact hd_ne hreal
          · exact hne rfl
        exact (mul_eq_zero.mp hdiff).resolve_left hdneC
      let τ : Qubit → CMatrix Qubit Qubit := fun a b1 b2 => ω' (a, b1) (a, b2)
      have hτ_pos : ∀ a, (τ a).PosSemidef := by
        intro a
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, ?_⟩
        · ext b1 b2
          have h := congrFun (congrFun hω'_pos.isHermitian.eq (a, b1)) (a, b2)
          simpa only [τ, Matrix.conjTranspose_apply] using h
        · intro v
          let w : Path → ℂ := fun p => if p.1 = a then v p.2 else 0
          have hnn := hω'_pos.dotProduct_mulVec_nonneg w
          have hEq : star w ⬝ᵥ ω'.mulVec w = star v ⬝ᵥ (τ a).mulVec v := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, w, τ, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single a]
            · refine Finset.sum_congr rfl fun b1 _ => ?_
              simp only [ite_true]
              congr 1
              rw [Finset.sum_eq_single a]
              · simp
              · intro x _ hx; simp [hx]
              · intro h; exact (h (Finset.mem_univ a)).elim
            · intro x _ hx; simp [hx]
            · intro h; exact (h (Finset.mem_univ a)).elim
          rwa [hEq] at hnn
      refine ⟨EA, τ, ⟨hEA1, hEA2⟩, hτ_pos, ?_⟩
      have hω'_eq : ω' = ∑ a : Qubit, diagProj2 a ⊗ₖ τ a := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        by_cases ha : a1 = a2
        · subst ha
          simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, diagProj2, Matrix.single_apply, τ]
          rw [Finset.sum_eq_single a1]
          · simp
          · intro x _ hx; simp [hx]
          · intro h; exact (h (Finset.mem_univ a1)).elim
        · rw [hω'_offdiag a1 a2 b1 b2 ha]
          symm
          simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, diagProj2, Matrix.single_apply]
          apply Finset.sum_eq_zero; intro x _
          by_cases hx : x = a1
          · subst hx; simp [ha]
          · simp [hx]
      calc ω = (EA ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω' * (EAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
            dsimp only [ω']
            calc ω = ((EA ⊗ₖ 1) * (EAᴴ ⊗ₖ 1)) * ω * ((EA ⊗ₖ 1) * (EAᴴ ⊗ₖ 1)) := by
                  rw [← Matrix.mul_kronecker_mul, hEA2, Matrix.one_mul, Matrix.one_kronecker_one,
                    Matrix.one_mul, Matrix.mul_one]
              _ = (EA ⊗ₖ 1) * ((EAᴴ ⊗ₖ 1) * ω * (EA ⊗ₖ 1)) * (EAᴴ ⊗ₖ 1) := by
                  simp only [Matrix.mul_assoc]
        _ = (EA ⊗ₖ 1) * (∑ a : Qubit, diagProj2 a ⊗ₖ τ a) * (EAᴴ ⊗ₖ 1) := by rw [hω'_eq]
        _ = ∑ a : Qubit, (EA * diagProj2 a * EAᴴ) ⊗ₖ τ a := by
            rw [Matrix.mul_sum, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  · right
    -- Case 2: Non-commutative span. First show rA is strictly positive definite!
    have hrA_pd : 0 < specMin hrA_pos.isHermitian := by
      by_contra hle
      push_neg at hle
      have hge : 0 ≤ specMin hrA_pos.isHermitian := by
        apply Finset.le_inf'
        intro i _; exact hrA_pos.eigenvalues_nonneg i
      have hmin0 : specMin hrA_pos.isHermitian = 0 := le_antisymm hle hge
      obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hrA_pos.isHermitian.eigenvalues
      have heig0 : hrA_pos.isHermitian.eigenvalues i0 = 0 := by rw [← hi0]; exact hmin0
      let E0 : CMatrix Qubit Qubit := (hrA_pos.isHermitian.eigenvectorUnitary : CMatrix Qubit Qubit)
      have hE0_1 : E0ᴴ * E0 = 1 := by
        simpa only [E0, Matrix.star_eq_conjTranspose] using
          (Unitary.coe_star_mul_self hrA_pos.isHermitian.eigenvectorUnitary)
      have hE0_2 : E0 * E0ᴴ = 1 := mul_eq_one_comm.mp hE0_1
      -- In basis E0, rA has 0 at (i0, i0), so ω' = (E0ᴴ ⊗ 1) * ω * (E0 ⊗ 1) has 0 at ((i0, b), (i0, b))
      let ω' : CMatrix Path Path :=
        (E0ᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω * (E0 ⊗ₖ (1 : CMatrix Qubit Qubit))
      have hω'_pos : ω'.PosSemidef := by
        have hEq : ω' = (E0ᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω * (E0ᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ := by
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
        rw [hEq]
        exact ctx.ω.positive.mul_mul_conjTranspose_same _
      have hrA_diag : E0ᴴ * rA * E0 = Matrix.diagonal (fun i => (hrA_pos.isHermitian.eigenvalues i : ℂ)) := by
        let Dr := Matrix.diagonal (fun i => (hrA_pos.isHermitian.eigenvalues i : ℂ))
        have hspec : rA = E0 * Dr * E0ᴴ := by
          simpa only [E0, Dr, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
            hrA_pos.isHermitian.spectral_theorem
        conv_lhs => rw [hspec]
        calc E0ᴴ * (E0 * Dr * E0ᴴ) * E0
            = (E0ᴴ * E0) * Dr * (E0ᴴ * E0) := by simp only [Matrix.mul_assoc]
          _ = Dr := by rw [hE0_1, Matrix.one_mul, Matrix.mul_one]
      have hω'_diag0 : ∀ b : Qubit, ω' (i0, b) (i0, b) = 0 := by
        have hSum : ω' (i0, 0) (i0, 0) + ω' (i0, 1) (i0, 1) = 0 := by
          have hPT : ω' (i0, 0) (i0, 0) + ω' (i0, 1) (i0, 1) = (E0ᴴ * rA * E0) i0 i0 := by
            have hblk : ∀ b : Qubit, ω' (i0, b) (i0, b) = (E0ᴴ * blockA ω b b * E0) i0 i0 := fun b =>
              congrFun (congrFun (blockA_conj_left E0 ω b b) i0) i0
            rw [hblk 0, hblk 1]
            simp only [rA, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
          rw [hPT, hrA_diag, Matrix.diagonal_apply_eq, heig0, Complex.ofReal_zero]
        have hnn0 := Complex.nonneg_iff.mp (hω'_pos.diag_nonneg (i := (i0, 0)))
        have hnn1 := Complex.nonneg_iff.mp (hω'_pos.diag_nonneg (i := (i0, 1)))
        have hre := congrArg Complex.re hSum
        simp only [Complex.add_re, Complex.zero_re] at hre
        intro b; fin_cases b
        · change ω' (i0, 0) (i0, 0) = 0
          exact Complex.ext (by simp only [Complex.zero_re]; linarith)
            (by simp only [Complex.zero_im]; exact hnn0.2.symm)
        · change ω' (i0, 1) (i0, 1) = 0
          exact Complex.ext (by simp only [Complex.zero_re]; linarith)
            (by simp only [Complex.zero_im]; exact hnn1.2.symm)
      -- Any PSD matrix with M p p = 0 has M p q = 0 and M q p = 0 for all q!
      have hZeroRowCol : ∀ (p q : Path), ω' p p = 0 → ω' p q = 0 ∧ ω' q p = 0 := by
        intro p q hp0
        have hHerm := congrFun (congrFun hω'_pos.isHermitian.eq p) q
        simp only [Matrix.conjTranspose_apply] at hHerm
        suffices h : ω' p q = 0 from ⟨h, by
          have hst := congrArg star hHerm
          rw [star_star, h, star_zero] at hst
          exact hst⟩
        by_contra hne
        -- Test quadratic form at v = (|ω' q q| + 1) • e_p - (star (ω' p q)) • e_q? Easier: t • e_p + z • e_q
        let z : ℂ := -(ω' p q)
        let r : ℝ := max (ω' q q).re 0 + 1
        let t : ℝ := r / Complex.normSq (ω' p q) + 1
        let v : Path → ℂ := fun x =>
          (if x = p then (t : ℂ) * z else 0) + (if x = q then 1 else 0)
        have hnn := (Complex.nonneg_iff.mp (hω'_pos.dotProduct_mulVec_nonneg v)).1
        have hQuad : star v ⬝ᵥ ω'.mulVec v =
            star ((t : ℂ) * z) * ((t : ℂ) * z) * ω' p p +
            star ((t : ℂ) * z) * ω' p q +
            ((t : ℂ) * z) * ω' q p +
            ω' q q := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v]
          have hS : ∀ (f : Path → ℂ),
              ∑ x : Path, ((if x = p then (t : ℂ) * z else 0) + (if x = q then (1 : ℂ) else 0)) * f x =
              ((t : ℂ) * z) * f p + f q := by
            intro f
            simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ite_true, one_mul]
          have hSstar : ∀ (f : Path → ℂ),
              ∑ x : Path, star ((if x = p then (t : ℂ) * z else 0) + (if x = q then (1 : ℂ) else 0)) * f x =
              star ((t : ℂ) * z) * f p + f q := by
            intro f
            simp only [star_add, add_mul, Finset.sum_add_distrib, apply_ite star, star_zero,
              star_one, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_mul]
          rw [hSstar]
          have hM : ∀ y : Path,
              ∑ x : Path, ω' y x * ((if x = p then (t : ℂ) * z else 0) + (if x = q then (1 : ℂ) else 0)) =
              ((t : ℂ) * z) * ω' y p + ω' y q := by
            intro y
            have h1 := hS (fun x => ω' y x)
            rw [← h1]
            refine Finset.sum_congr rfl fun x _ => mul_comm _ _
          rw [hM p, hM q]
          ring
        have hEval : (star v ⬝ᵥ ω'.mulVec v).re =
            (ω' q q).re - 2 * t * Complex.normSq (ω' p q) := by
          rw [hQuad, hp0, mul_zero, zero_add]
          have hqp : ω' q p = star (ω' p q) := by
            have := congrArg star hHerm; rwa [star_star] at this
          rw [hqp]
          have htz1 : star ((t : ℂ) * z) * ω' p q = -((t : ℂ) * (Complex.normSq (ω' p q) : ℂ)) := by
            simp only [z, star_mul', star_neg, Complex.star_def, Complex.conj_ofReal,
              mul_neg, neg_mul, mul_assoc]
            rw [mul_comm ((starRingEnd ℂ) (ω' p q)) (ω' p q), Complex.mul_conj]
          have htz2 : ((t : ℂ) * z) * star (ω' p q) = -((t : ℂ) * (Complex.normSq (ω' p q) : ℂ)) := by
            simp only [z, mul_neg, neg_mul, mul_assoc, Complex.star_def, Complex.mul_conj]
          rw [htz1, htz2]
          simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero]
          ring
        have hnsPos : 0 < Complex.normSq (ω' p q) := Complex.normSq_pos.mpr hne
        have ht_mul : t * Complex.normSq (ω' p q) = r + Complex.normSq (ω' p q) := by
          dsimp only [t]
          rw [add_mul, div_mul_cancel₀ _ hnsPos.ne', one_mul]
        have hr_ge : (ω' q q).re + 1 ≤ r := by dsimp only [r]; linarith [le_max_left (ω' q q).re 0]
        have hr_pos : 0 < r := by dsimp only [r]; linarith [le_max_right (ω' q q).re 0]
        linarith
      -- Therefore in basis E0, every blockA ω' b1 b2 is supported ONLY at (1 - i0, 1 - i0), hence all blocks commute!
      have hω'_block : ∀ b1 b2 : Qubit, blockA ω' b1 b2 = E0ᴴ * blockA ω b1 b2 * E0 :=
        blockA_conj_left E0 ω
      have hBlkZero : ∀ (b1 b2 a1 a2 : Qubit), (a1 = i0 ∨ a2 = i0) → blockA ω' b1 b2 a1 a2 = 0 := by
        intro b1 b2 a1 a2 h
        rcases h with h | h
        · subst h; exact (hZeroRowCol (a1, b1) (a2, b2) (hω'_diag0 b1)).1
        · subst h; exact (hZeroRowCol (a2, b2) (a1, b1) (hω'_diag0 b2)).2
      apply hComm
      intro b1 b2 d1 d2
      have hComm' : blockA ω' b1 b2 * blockA ω' d1 d2 = blockA ω' d1 d2 * blockA ω' b1 b2 :=
        comm_of_zero_row_col_qubit i0 (blockA ω' b1 b2) (blockA ω' d1 d2)
          (hBlkZero b1 b2) (hBlkZero d1 d2)
      rw [hω'_block b1 b2, hω'_block d1 d2] at hComm'
      have h1 : E0ᴴ * blockA ω b1 b2 * E0 * (E0ᴴ * blockA ω d1 d2 * E0) =
          E0ᴴ * (blockA ω b1 b2 * blockA ω d1 d2) * E0 := by
        calc E0ᴴ * blockA ω b1 b2 * E0 * (E0ᴴ * blockA ω d1 d2 * E0)
            = E0ᴴ * blockA ω b1 b2 * (E0 * E0ᴴ) * blockA ω d1 d2 * E0 := by simp only [Matrix.mul_assoc]
          _ = E0ᴴ * (blockA ω b1 b2 * blockA ω d1 d2) * E0 := by
              rw [hE0_2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have h2 : E0ᴴ * blockA ω d1 d2 * E0 * (E0ᴴ * blockA ω b1 b2 * E0) =
          E0ᴴ * (blockA ω d1 d2 * blockA ω b1 b2) * E0 := by
        calc E0ᴴ * blockA ω d1 d2 * E0 * (E0ᴴ * blockA ω b1 b2 * E0)
            = E0ᴴ * blockA ω d1 d2 * (E0 * E0ᴴ) * blockA ω b1 b2 * E0 := by simp only [Matrix.mul_assoc]
          _ = E0ᴴ * (blockA ω d1 d2 * blockA ω b1 b2) * E0 := by
              rw [hE0_2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [h1, h2] at hComm'
      calc blockA ω b1 b2 * blockA ω d1 d2
          = (E0 * E0ᴴ) * (blockA ω b1 b2 * blockA ω d1 d2) * (E0 * E0ᴴ) := by
            rw [hE0_2, Matrix.one_mul, Matrix.mul_one]
        _ = E0 * (E0ᴴ * (blockA ω b1 b2 * blockA ω d1 d2) * E0) * E0ᴴ := by simp only [Matrix.mul_assoc]
        _ = E0 * (E0ᴴ * (blockA ω d1 d2 * blockA ω b1 b2) * E0) * E0ᴴ := by rw [hComm']
        _ = (E0 * E0ᴴ) * (blockA ω d1 d2 * blockA ω b1 b2) * (E0 * E0ᴴ) := by simp only [Matrix.mul_assoc]
        _ = blockA ω d1 d2 * blockA ω b1 b2 := by rw [hE0_2, Matrix.one_mul, Matrix.mul_one]
    -- Now extract two non-commuting Hermitian matrices H₁, H₂ ∈ InSpan
    push_neg at hComm
    obtain ⟨b1₀, b2₀, d1₀, d2₀, hAB_nc⟩ := hComm
    let A := blockA ω b1₀ b2₀
    let B' := blockA ω d1₀ d2₀
    let A1 := A + Aᴴ
    let A2 := Complex.I • (A - Aᴴ)
    let B1 := B' + B'ᴴ
    let B2 := Complex.I • (B' - B'ᴴ)
    have hHermDecomp : ∀ M : CMatrix Qubit Qubit,
        M = ((2 : ℂ)⁻¹) • (M + Mᴴ) + (-(Complex.I / 2)) • (Complex.I • (M - Mᴴ)) := by
      intro M; ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      ring_nf; rw [show Complex.I ^ 2 = -1 from Complex.I_sq]; ring
    have hHermPair : ∃ H₁ H₂ : CMatrix Qubit Qubit,
        H₁.IsHermitian ∧ H₂.IsHermitian ∧ InSpan H₁ ∧ InSpan H₂ ∧ H₁ * H₂ ≠ H₂ * H₁ := by
      have hA_span : InSpan A := ⟨fun b1 b2 => if b1 = b1₀ ∧ b2 = b2₀ then 1 else 0, by
        ext a1 a2; simp only [A, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single b1₀]
        · rw [Finset.sum_eq_single b2₀]
          · simp
          · intro x _ hx; simp [hx]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x _ hx; apply Finset.sum_eq_zero; intro y _; simp [hx]
        · intro h; exact (h (Finset.mem_univ _)).elim⟩
      have hB_span : InSpan B' := ⟨fun b1 b2 => if b1 = d1₀ ∧ b2 = d2₀ then 1 else 0, by
        ext a1 a2; simp only [B', Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single d1₀]
        · rw [Finset.sum_eq_single d2₀]
          · simp
          · intro x _ hx; simp [hx]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x _ hx; apply Finset.sum_eq_zero; intro y _; simp [hx]
        · intro h; exact (h (Finset.mem_univ _)).elim⟩
      have hA1_sp : InSpan A1 := hSpan_add hA_span (hSpan_adj hA_span)
      have hA2_sp : InSpan A2 := hSpan_smul Complex.I (hSpan_add hA_span (by
        simpa only [neg_one_smul] using hSpan_smul (-1) (hSpan_adj hA_span)))
      have hB1_sp : InSpan B1 := hSpan_add hB_span (hSpan_adj hB_span)
      have hB2_sp : InSpan B2 := hSpan_smul Complex.I (hSpan_add hB_span (by
        simpa only [neg_one_smul] using hSpan_smul (-1) (hSpan_adj hB_span)))
      have hH_add : ∀ M : CMatrix Qubit Qubit, (M + Mᴴ).IsHermitian := fun M => by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
      have hH_sub : ∀ M : CMatrix Qubit Qubit, (Complex.I • (M - Mᴴ)).IsHermitian := fun M => by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_conjTranspose]
        ext i j; simp; ring
      by_contra hAllC
      push_neg at hAllC
      have c11 := hAllC A1 B1 (hH_add A) (hH_add B') hA1_sp hB1_sp
      have c12 := hAllC A1 B2 (hH_add A) (hH_sub B') hA1_sp hB2_sp
      have c21 := hAllC A2 B1 (hH_sub A) (hH_add B') hA2_sp hB1_sp
      have c22 := hAllC A2 B2 (hH_sub A) (hH_sub B') hA2_sp hB2_sp
      apply hAB_nc
      change A * B' = B' * A
      have hA_eq : A = ((2 : ℂ)⁻¹) • A1 + (-(Complex.I / 2)) • A2 := hHermDecomp A
      have hB_eq : B' = ((2 : ℂ)⁻¹) • B1 + (-(Complex.I / 2)) • B2 := hHermDecomp B'
      rw [hA_eq, hB_eq]
      rw [Matrix.add_mul (((2 : ℂ)⁻¹) • A1), Matrix.mul_add (((2 : ℂ)⁻¹) • A1),
        Matrix.mul_add ((-(Complex.I / 2)) • A2), Matrix.add_mul (((2 : ℂ)⁻¹) • B1),
        Matrix.mul_add (((2 : ℂ)⁻¹) • B1), Matrix.mul_add ((-(Complex.I / 2)) • B2)]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, c11, c12, c21, c22,
        mul_comm (2 : ℂ)⁻¹ (-(Complex.I / 2))]
      abel
    obtain ⟨H₁, H₂, hH1, hH2, hH1_sp, hH2_sp, hH_nc⟩ := hHermPair
    -- Perturb rA along any Hermitian H ∈ InSpan to get a PSD matrix in InSpan
    have hPerturb : ∀ (H : CMatrix Qubit Qubit), H.IsHermitian → InSpan H →
        ∃ ε : ℝ, 0 < ε ∧ (rA + (ε : ℂ) • H).PosSemidef ∧ InSpan (rA + (ε : ℂ) • H) := by
      intro H hH hH_sp
      let mmin := specMin hrA_pos.isHermitian
      let M0 := max (specMax hH) (-specMin hH) + 1
      have hM0_pos : 0 < M0 := by
        have hle : specMin hH ≤ specMax hH :=
          le_trans (Finset.inf'_le hH.eigenvalues (Finset.mem_univ (0 : Qubit)))
            (Finset.le_sup' hH.eigenvalues (Finset.mem_univ (0 : Qubit)))
        have h0 : 0 ≤ max (specMax hH) (-specMin hH) := by
          by_cases hs : 0 ≤ specMax hH
          · exact le_trans hs (le_max_left _ _)
          · exact le_trans (by linarith) (le_max_right _ _)
        linarith
      let ε : ℝ := mmin / M0
      have hε_pos : 0 < ε := div_pos hrA_pd hM0_pos
      have hP1 : (rA - (mmin : ℂ) • (1 : CMatrix Qubit Qubit)).PosSemidef :=
        (le_specMin_iff hrA_pos.isHermitian mmin).mp le_rfl
      have hP2 : ((mmin : ℂ) • (1 : CMatrix Qubit Qubit) + (ε : ℂ) • H).PosSemidef := by
        have hSc := (scalar_add_hermitian_posSemidef H hH M0 (by linarith)).1.smul hε_pos.le
        have hEq : ε • ((M0 : ℂ) • (1 : CMatrix Qubit Qubit) + H) =
            (mmin : ℂ) • (1 : CMatrix Qubit Qubit) + (ε : ℂ) • H := by
          ext i j
          simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul, mul_add]
          rw [← mul_assoc, ← Complex.ofReal_mul, show ε * M0 = mmin from div_mul_cancel₀ _ hM0_pos.ne']
        rwa [hEq] at hSc
      have hSumPos : (rA + (ε : ℂ) • H).PosSemidef := by
        have hEq : (rA - (mmin : ℂ) • (1 : CMatrix Qubit Qubit)) +
            ((mmin : ℂ) • (1 : CMatrix Qubit Qubit) + (ε : ℂ) • H) = rA + (ε : ℂ) • H := by abel
        rw [← hEq]
        exact hP1.add hP2
      exact ⟨ε, hε_pos, hSumPos, hSpan_add hrA_span (hSpan_smul (ε : ℂ) hH_sp)⟩
    obtain ⟨ε₁, hε1_pos, hσ1_pos, hσ1_sp⟩ := hPerturb H₁ hH1 hH1_sp
    obtain ⟨ε₂, hε2_pos, hσ2_pos, hσ2_sp⟩ := hPerturb H₂ hH2 hH2_sp
    have hTwoPSD : ∃ σ₁ σ₂ : CMatrix Qubit Qubit,
        σ₁.PosSemidef ∧ σ₂.PosSemidef ∧ InSpan σ₁ ∧ InSpan σ₂ ∧ σ₁ * σ₂ ≠ σ₂ * σ₁ := by
      by_cases hc1 : rA * H₁ ≠ H₁ * rA
      · refine ⟨rA, rA + (ε₁ : ℂ) • H₁, hrA_pos, hσ1_pos, hrA_span, hσ1_sp, ?_⟩
        intro hEq
        apply hc1
        rw [Matrix.mul_add rA, Matrix.add_mul rA, Matrix.mul_smul, Matrix.smul_mul] at hEq
        have h2 : (ε₁ : ℂ) • (rA * H₁ - H₁ * rA) = 0 := by
          rw [smul_sub]; exact sub_eq_zero.mpr (add_left_cancel hEq)
        exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left (Complex.ofReal_ne_zero.mpr hε1_pos.ne'))
      · push_neg at hc1
        by_cases hc2 : rA * H₂ ≠ H₂ * rA
        · refine ⟨rA, rA + (ε₂ : ℂ) • H₂, hrA_pos, hσ2_pos, hrA_span, hσ2_sp, ?_⟩
          intro hEq
          apply hc2
          rw [Matrix.mul_add rA, Matrix.add_mul rA, Matrix.mul_smul, Matrix.smul_mul] at hEq
          have h2 : (ε₂ : ℂ) • (rA * H₂ - H₂ * rA) = 0 := by
            rw [smul_sub]; exact sub_eq_zero.mpr (add_left_cancel hEq)
          exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left (Complex.ofReal_ne_zero.mpr hε2_pos.ne'))
        · push_neg at hc2
          refine ⟨rA + (ε₁ : ℂ) • H₁, rA + (ε₂ : ℂ) • H₂, hσ1_pos, hσ2_pos, hσ1_sp, hσ2_sp, ?_⟩
          intro hEq
          apply hH_nc
          have hDiff : (rA + (ε₁ : ℂ) • H₁) * (rA + (ε₂ : ℂ) • H₂) -
              (rA + (ε₂ : ℂ) • H₂) * (rA + (ε₁ : ℂ) • H₁) =
              ((ε₁ * ε₂ : ℝ) : ℂ) • (H₁ * H₂ - H₂ * H₁) := by
            have hL : (rA + (ε₁ : ℂ) • H₁) * (rA + (ε₂ : ℂ) • H₂) =
                rA * rA + (ε₂ : ℂ) • (rA * H₂) + (ε₁ : ℂ) • (H₁ * rA) +
                  ((ε₁ : ℂ) * (ε₂ : ℂ)) • (H₁ * H₂) := by
              rw [Matrix.add_mul rA ((ε₁ : ℂ) • H₁), Matrix.mul_add rA rA,
                Matrix.mul_add ((ε₁ : ℂ) • H₁) rA,
                Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
                mul_comm (ε₂ : ℂ) (ε₁ : ℂ)]
              abel
            have hR : (rA + (ε₂ : ℂ) • H₂) * (rA + (ε₁ : ℂ) • H₁) =
                rA * rA + (ε₁ : ℂ) • (rA * H₁) + (ε₂ : ℂ) • (H₂ * rA) +
                  ((ε₂ : ℂ) * (ε₁ : ℂ)) • (H₂ * H₁) := by
              rw [Matrix.add_mul rA ((ε₂ : ℂ) • H₂), Matrix.mul_add rA rA,
                Matrix.mul_add ((ε₂ : ℂ) • H₂) rA,
                Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
                mul_comm (ε₁ : ℂ) (ε₂ : ℂ)]
              abel
            rw [hL, hR, hc1, hc2, Complex.ofReal_mul,
              show (ε₂ : ℂ) * (ε₁ : ℂ) = (ε₁ : ℂ) * (ε₂ : ℂ) from mul_comm _ _, smul_sub]
            abel
          rw [hEq, sub_self] at hDiff
          have hne : ((ε₁ * ε₂ : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (mul_pos hε1_pos hε2_pos).ne'
          exact sub_eq_zero.mp ((smul_eq_zero.mp hDiff.symm).resolve_left hne)
    obtain ⟨σ₁, σ₂, h1, h2, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩, hNC⟩ := hTwoPSD
    obtain ⟨E₁, E₂, p₁, q₁, p₂, q₂, hE1, hE2, hp1, hq1, hpq1, hp2, hq2, hpq2, hIncomp, hσ1, hσ2⟩ :=
      incompatible_eigenbases_of_noncommuting_psd σ₁ σ₂ h1 h2 hNC
    exact ⟨E₁, E₂, p₁, q₁, p₂, q₂, hE1, hE2, hp1, hq1, hpq1, hp2, hq2, hpq2, hIncomp,
      ⟨c₁, hσ1.symm.trans hc₁⟩, ⟨c₂, hσ2.symm.trans hc₂⟩⟩

/-! ### Section 2B: `P7002` Complete Transported-Order Closure

We decouple any `TransportsOrder` prefix chain into two independent single-bus circuits on
`Path × B`, classify every single-bus circuit in all 4 cases `(NC,NC), (C,NC), (NC,C), (C,C)`,
and conclude `IsPSDProductSum` for the terminal AB marginal on EVERY PSD mediator input `ρ_M`. -/

/-- A unitary `W` on `Whole (Qubit × B)` transports the two physical order sectors if it maps
each `1_AB ⊗ orderProj c` to `1_AB ⊗ Q c` for complementary rank-`b` Hermitian projections `Q c`. -/
def TransportsOrder {B : Type} [Fintype B] [DecidableEq B]
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) : Prop :=
  ∃ Q : Qubit → CMatrix (Qubit × B) (Qubit × B),
    (∀ c, (Q c).IsHermitian) ∧
    (∀ c, Q c * Q c = Q c) ∧
    Q 0 + Q 1 = 1 ∧
    Matrix.trace (Q 0) = (Fintype.card B : ℂ) ∧
    ∀ c, W * ((1 : CMatrix Path Path) ⊗ₖ orderProj c) * Wᴴ =
         (1 : CMatrix Path Path) ⊗ₖ Q c

/-- Every prefix `word.take k` (`k ≤ word.length`) of a local circuit transports order. -/
def TransportsOrderPrefixes {B : Type} [Fintype B] [DecidableEq B]
    (word : List (LocalLetter B)) : Prop :=
  ∀ k ≤ word.length, TransportsOrder (localCircuit (word.take k))

/-- Unitarity predicate on `LocalLetter B`. -/
def LocalLetter.isUnitary {B : Type} [Fintype B] [DecidableEq B] : LocalLetter B → Prop
  | .siteA U => Uᴴ * U = 1 ∧ U * Uᴴ = 1
  | .siteB U => Uᴴ * U = 1 ∧ U * Uᴴ = 1

theorem LocalLetter.isUnitary_of_mem_G {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (l : LocalLetter B) (hmem : l.toMatrix ∈ ctx.G) :
    l.isUnitary := by
  have hU := ctx.hG_unit l.toMatrix hmem
  cases l with
  | siteA U =>
    have h1 : localLiftA (Uᴴ * U) = localLiftA 1 := by
      rw [← localLiftA_mul, ← localLiftA_conjTranspose, localLiftA_one]; exact hU.1
    have hU1 : Uᴴ * U = 1 := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      simpa only [localLiftA_apply, ite_true, one_mul] using
        congrFun (congrFun h1 ((a1, 0), m1)) ((a2, 0), m2)
    exact ⟨hU1, mul_eq_one_comm.mp hU1⟩
  | siteB U =>
    have h1 : localLiftB (Uᴴ * U) = localLiftB 1 := by
      rw [← localLiftB_mul, ← localLiftB_conjTranspose, localLiftB_one]; exact hU.1
    have hU1 : Uᴴ * U = 1 := by
      ext ⟨b1, m1⟩ ⟨b2, m2⟩
      simpa only [localLiftB_apply, ite_true, one_mul] using
        congrFun (congrFun h1 ((0, b1), m1)) ((0, b2), m2)
    exact ⟨hU1, mul_eq_one_comm.mp hU1⟩

/-- A single-bus local letter acting on `Path × B`. -/
inductive LocalLetterB (B : Type*) where
  | siteA (U : CMatrix (Qubit × B) (Qubit × B))
  | siteB (U : CMatrix (Qubit × B) (Qubit × B))

def LocalLetterB.toMatrix {B : Type*} : LocalLetterB B → CMatrix (Whole B) (Whole B)
  | .siteA U => localLiftA U
  | .siteB U => localLiftB U

def LocalLetterB.swap {B : Type*} : LocalLetterB B → LocalLetterB B
  | .siteA U => .siteB U
  | .siteB U => .siteA U

def LocalLetterB.isUnitary {B : Type} [Fintype B] [DecidableEq B] : LocalLetterB B → Prop
  | .siteA U => Uᴴ * U = 1 ∧ U * Uᴴ = 1
  | .siteB U => Uᴴ * U = 1 ∧ U * Uᴴ = 1

/-- Rightmost-first circuit product of single-bus local letters. -/
def localCircuitB {B : Type*} [Fintype B] [DecidableEq B] :
    List (LocalLetterB B) → CMatrix (Whole B) (Whole B)
  | [] => 1
  | l :: s => localCircuitB s * l.toMatrix

theorem localCircuitB_append {B : Type*} [Fintype B] [DecidableEq B]
    (u v : List (LocalLetterB B)) :
    localCircuitB (u ++ v) = localCircuitB v * localCircuitB u := by
  induction u with
  | nil => simp [localCircuitB]
  | cons l u ih => simp only [List.cons_append, localCircuitB, ih, Matrix.mul_assoc]

theorem localCircuitB_swap {B : Type*} [Fintype B] [DecidableEq B]
    (sw : List (LocalLetterB B)) :
    swapWholeMatrix (localCircuitB sw) = localCircuitB (sw.map LocalLetterB.swap) := by
  induction sw with
  | nil => exact swapWholeMatrix_one
  | cons l s ih =>
    simp only [List.map_cons, localCircuitB, swapWholeMatrix_mul, ih]
    congr 1
    cases l with
    | siteA U => exact localLiftA_swap U
    | siteB U => exact localLiftB_swap U

/-- If a unitary `U` on `Qubit × (Qubit × B)` commutes with `1_Q ⊗ orderProj c` for both `c`,
then it is block-diagonal in the order qubit, with two unitary single-bus blocks `U_0, U_1`. -/
theorem order_block_diagonal_of_comm {B : Type} [Fintype B] [DecidableEq B]
    (U : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hU1 : Uᴴ * U = 1)
    (hComm : ∀ c : Qubit,
      U * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj c) =
        ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj c) * U) :
    let Uc : Qubit → CMatrix (Qubit × B) (Qubit × B) :=
      fun c (a1, b1) (a2, b2) => U (a1, (c, b1)) (a2, (c, b2))
    (∀ c, (Uc c)ᴴ * Uc c = 1 ∧ Uc c * (Uc c)ᴴ = 1) ∧
    (∀ a1 a2 c1 c2 b1 b2, U (a1, (c1, b1)) (a2, (c2, b2)) =
      if c1 = c2 then Uc c1 (a1, b1) (a2, b2) else 0) := by
  intro Uc
  have hOff : ∀ a1 a2 c1 c2 b1 b2, c1 ≠ c2 → U (a1, (c1, b1)) (a2, (c2, b2)) = 0 := by
    intro a1 a2 c1 c2 b1 b2 hne
    have h := congrFun (congrFun (hComm c2) (a1, (c1, b1))) (a2, (c2, b2))
    have hL : (U * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c2)) (a1, (c1, b1)) (a2, (c2, b2)) =
        U (a1, (c1, b1)) (a2, (c2, b2)) := by
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, orderProj,
        Matrix.diagonal_apply]
      rw [Finset.sum_eq_single (a2, (c2, b2))]
      · simp
      · rintro ⟨x, ⟨y, z⟩⟩ _ hxyz
        by_cases hx : x = a2
        · subst hx
          by_cases hy : y = c2
          · subst hy
            have hz : z ≠ b2 := fun hz => hxyz (by subst hz; rfl)
            simp [hz]
          · simp [hy]
        · simp [hx]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    have hR : (((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c2) * U) (a1, (c1, b1)) (a2, (c2, b2)) = 0 := by
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, orderProj,
        Matrix.diagonal_apply]
      apply Finset.sum_eq_zero; rintro ⟨x, ⟨y, z⟩⟩ _
      simp [hne]
    rw [hL, hR] at h
    exact h
  have hDiag : ∀ a1 a2 c1 c2 b1 b2, U (a1, (c1, b1)) (a2, (c2, b2)) =
      if c1 = c2 then Uc c1 (a1, b1) (a2, b2) else 0 := by
    intro a1 a2 c1 c2 b1 b2
    by_cases hc : c1 = c2
    · subst hc; simp [Uc]
    · simp [hc, hOff a1 a2 c1 c2 b1 b2 hc]
  refine ⟨?_, hDiag⟩
  intro c
  have h1 : (Uc c)ᴴ * Uc c = 1 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    have h := congrFun (congrFun hU1 (a1, (c, b1))) (a2, (c, b2))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type] at h ⊢
    have hEq1 : (if (a1, b1) = (a2, b2) then (1 : ℂ) else 0) =
        if (a1, (c, b1)) = (a2, (c, b2)) then 1 else 0 := by simp [Prod.mk.injEq]
    rw [hEq1, ← h]
    refine Finset.sum_congr rfl fun x _ => ?_
    symm
    rw [Finset.sum_eq_single c]
    · intro y _ hy
      apply Finset.sum_eq_zero; intro z _
      rw [hOff x a1 y c z b1 hy, star_zero, zero_mul]
    · intro h'; exact (h' (Finset.mem_univ c)).elim
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

/-- **Order-Sector Decoupling for Transported-Order Circuits:**
Any local circuit whose prefixes all satisfy `TransportsOrder` decouples (up to a final mediator
unitary `E_k` at each step `k`) into two independent unitary single-bus circuits `sw 0, sw 1`. -/
theorem sector_decouple_word {B : Type} [Fintype B] [DecidableEq B]
    (word : List (LocalLetter B))
    (hUnit : ∀ l ∈ word, l.isUnitary)
    (hTrans : TransportsOrderPrefixes word) :
    ∃ (sw : Qubit → List (LocalLetterB B)),
      (∀ c, (sw c).length = word.length) ∧
      (∀ c, ∀ l ∈ sw c, l.isUnitary) ∧
      (∀ k ≤ word.length,
        ∃ E : CMatrix (Qubit × B) (Qubit × B),
          (Eᴴ * E = 1 ∧ E * Eᴴ = 1) ∧
          ∀ (p q : Path) (c1 c2 : Qubit) (b1 b2 : B),
            (((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * localCircuit (word.take k))
              (p, (c1, b1)) (q, (c2, b2)) =
              if c1 = c2 then localCircuitB ((sw c1).take k) (p, b1) (q, b2) else 0) := by
  induction word using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ => [], fun _ => rfl, fun _ _ h => (List.not_mem_nil h).elim, ?_⟩
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    refine ⟨1, ⟨by simp, by simp⟩, ?_⟩
    intro p q c1 c2 b1 b2
    simp only [List.take_zero, localCircuit, localCircuitB, Matrix.conjTranspose_one,
      Matrix.one_kronecker_one, Matrix.one_mul, Matrix.one_apply, Prod.mk.injEq]
    by_cases hc : c1 = c2
    · subst hc; simp
    · simp [hc]
  | append_singleton pre l ih =>
    have hUnit_pre : ∀ x ∈ pre, x.isUnitary := fun x hx =>
      hUnit x (List.mem_append_left [l] hx)
    have hUnit_l : l.isUnitary := hUnit l (List.mem_append_right pre (List.mem_singleton_self l))
    have hTrans_pre : TransportsOrderPrefixes pre := by
      intro k hk
      have htake : (pre ++ [l]).take k = pre.take k := List.take_append_of_le_length hk
      rw [← htake]
      exact hTrans k (by simp; omega)
    obtain ⟨sw_pre, hLen_pre, hUnit_sw, hPref_pre⟩ := ih hUnit_pre hTrans_pre
    -- Get E_pre at k = pre.length and E_next from TransportsOrder (localCircuit (pre ++ [l]))
    obtain ⟨E_pre, hEpre, hFrame_pre⟩ := hPref_pre pre.length le_rfl
    have hTake_pre_eq : pre.take pre.length = pre := List.take_length
    have hTake_sw_eq : ∀ c, (sw_pre c).take pre.length = sw_pre c := fun c => by
      rw [← hLen_pre c]; exact List.take_length
    have hTrans_full : TransportsOrder (localCircuit (pre ++ [l])) := by
      have h := hTrans (pre ++ [l]).length le_rfl
      rwa [List.take_length] at h
    obtain ⟨Q_next, hQH, hQIdem, hQSum, hQTr, hQEq⟩ := hTrans_full
    obtain ⟨E_next, hEnext, hEnext_diag⟩ :=
      exists_unitary_diag_orderProj Q_next hQH hQIdem hQSum hQTr
    -- Prove that W_pre := localCircuit pre is unitary and maps 1 ⊗ orderProj c to 1 ⊗ (E_pre * orderProj c * E_preᴴ)
    have hWpre_order : ∀ c,
        (((1 : CMatrix Path Path) ⊗ₖ E_preᴴ) * localCircuit pre) *
          ((1 : CMatrix Path Path) ⊗ₖ orderProj c) =
        ((1 : CMatrix Path Path) ⊗ₖ orderProj c) *
          (((1 : CMatrix Path Path) ⊗ₖ E_preᴴ) * localCircuit pre) := by
      intro c
      let Mpre := ((1 : CMatrix Path Path) ⊗ₖ E_preᴴ) * localCircuit pre
      change Mpre * ((1 : CMatrix Path Path) ⊗ₖ orderProj c) =
        ((1 : CMatrix Path Path) ⊗ₖ orderProj c) * Mpre
      ext ⟨p, ⟨c1, b1⟩⟩ ⟨q, ⟨c2, b2⟩⟩
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, orderProj,
        Matrix.diagonal_apply]
      rw [Finset.sum_eq_single (q, (c2, b2))]
      · rw [Finset.sum_eq_single (p, (c1, b1))]
        · have hf := hFrame_pre p q c1 c2 b1 b2
          rw [hTake_pre_eq, hTake_sw_eq c1] at hf
          change Mpre (p, (c1, b1)) (q, (c2, b2)) * _ = _ * Mpre (p, (c1, b1)) (q, (c2, b2))
          rw [show Mpre (p, (c1, b1)) (q, (c2, b2)) =
              if c1 = c2 then localCircuitB (sw_pre c1) (p, b1) (q, b2) else 0 from hf]
          by_cases h12 : c1 = c2
          · subst h12; simp
          · simp [h12]
        · rintro ⟨x, ⟨y, z⟩⟩ _ hxyz
          by_cases hx : p = x
          · subst hx
            by_cases hy : c1 = y
            · subst hy
              by_cases hz : b1 = z
              · subst hz; exact (hxyz rfl).elim
              · simp [hz]
            · simp [hy]
          · simp [hx]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      · rintro ⟨x, ⟨y, z⟩⟩ _ hxyz
        by_cases hx : x = q
        · subst hx
          by_cases hy : y = c2
          · subst hy
            have hz : z ≠ b2 := fun hz => hxyz (by subst hz; rfl)
            simp [hz]
          · simp [hy]
        · simp [hx]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    -- Therefore framed step L_framed := (1 ⊗ E_nextᴴ) * l.toMatrix * (1 ⊗ E_pre) commutes with 1 ⊗ orderProj c!
    have hWpre_unit : (localCircuit pre)ᴴ * localCircuit pre = 1 ∧
        localCircuit pre * (localCircuit pre)ᴴ = 1 := by
      have hRec : ∀ (ws : List (LocalLetter B)), (∀ x ∈ ws, x.isUnitary) →
          (localCircuit ws)ᴴ * localCircuit ws = 1 ∧ localCircuit ws * (localCircuit ws)ᴴ = 1 := by
        intro ws hws
        induction ws with
        | nil => simp [localCircuit]
        | cons x xs ihs =>
          have hx := hws x (List.mem_cons_self ..)
          have hxs := ihs (fun y hy => hws y (List.mem_cons_of_mem x hy))
          have hxM : x.toMatrixᴴ * x.toMatrix = 1 := by
            cases x with
            | siteA U =>
              rw [LocalLetter.toMatrix, localLiftA_conjTranspose, localLiftA_mul, hx.1, localLiftA_one]
            | siteB U =>
              rw [LocalLetter.toMatrix, localLiftB_conjTranspose, localLiftB_mul, hx.1, localLiftB_one]
          have h1 : (localCircuit (x :: xs))ᴴ * localCircuit (x :: xs) = 1 := by
            simp only [localCircuit, Matrix.conjTranspose_mul]
            calc x.toMatrixᴴ * (localCircuit xs)ᴴ * (localCircuit xs * x.toMatrix)
                = x.toMatrixᴴ * ((localCircuit xs)ᴴ * localCircuit xs) * x.toMatrix := by
                  simp only [Matrix.mul_assoc]
              _ = 1 := by rw [hxs.1, Matrix.mul_one, hxM]
          exact ⟨h1, mul_eq_one_comm.mp h1⟩
      exact hRec pre hUnit_pre
    let L_framed : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) :=
      ((1 : CMatrix Path Path) ⊗ₖ E_nextᴴ) * l.toMatrix * ((1 : CMatrix Path Path) ⊗ₖ E_pre)
    have hL_comm : ∀ c : Qubit,
        L_framed * ((1 : CMatrix Path Path) ⊗ₖ orderProj c) =
          ((1 : CMatrix Path Path) ⊗ₖ orderProj c) * L_framed := by
      intro c
      have hFull := hQEq c
      rw [localCircuit_append] at hFull
      have hFull1 : ((1 : CMatrix Path Path) ⊗ₖ E_nextᴴ) *
          (l.toMatrix * localCircuit pre * ((1 : CMatrix Path Path) ⊗ₖ orderProj c) *
            (localCircuit pre)ᴴ * l.toMatrixᴴ) *
          ((1 : CMatrix Path Path) ⊗ₖ E_next) =
          (1 : CMatrix Path Path) ⊗ₖ orderProj c := by
        have hEq1 : l.toMatrix * localCircuit pre * ((1 : CMatrix Path Path) ⊗ₖ orderProj c) *
            (localCircuit pre)ᴴ * l.toMatrixᴴ =
            localCircuit [l] * localCircuit pre * ((1 : CMatrix Path Path) ⊗ₖ orderProj c) *
              (localCircuit [l] * localCircuit pre)ᴴ := by
          simp only [localCircuit, Matrix.one_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hEq1, hFull, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, Matrix.mul_one, hEnext_diag c]
      -- Simplify LHS: insert (1 ⊗ E_pre) * (1 ⊗ E_preᴴ) and use hWpre_order!
      have hMid : localCircuit pre * ((1 : CMatrix Path Path) ⊗ₖ orderProj c) * (localCircuit pre)ᴴ =
          ((1 : CMatrix Path Path) ⊗ₖ E_pre) * ((1 : CMatrix Path Path) ⊗ₖ orderProj c) *
            ((1 : CMatrix Path Path) ⊗ₖ E_preᴴ) := by
        have hStep := congrArg (fun M => ((1 : CMatrix Path Path) ⊗ₖ E_pre) * M * (localCircuit pre)ᴴ) (hWpre_order c)
        simp only [Matrix.mul_assoc] at hStep
        have hCancel : ((1 : CMatrix Path Path) ⊗ₖ E_pre) * ((1 : CMatrix Path Path) ⊗ₖ E_preᴴ) = 1 := by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hEpre.2, Matrix.one_kronecker_one]
        calc localCircuit pre * ((1 : CMatrix Path Path) ⊗ₖ orderProj c) * (localCircuit pre)ᴴ
            = (((1 : CMatrix Path Path) ⊗ₖ E_pre) * ((1 : CMatrix Path Path) ⊗ₖ E_preᴴ)) *
                localCircuit pre * ((1 : CMatrix Path Path) ⊗ₖ orderProj c) * (localCircuit pre)ᴴ := by
                  rw [hCancel, Matrix.one_mul]
          _ = ((1 : CMatrix Path Path) ⊗ₖ E_pre) *
                (((1 : CMatrix Path Path) ⊗ₖ E_preᴴ) * localCircuit pre *
                  ((1 : CMatrix Path Path) ⊗ₖ orderProj c) * (localCircuit pre)ᴴ) := by
                  simp only [Matrix.mul_assoc]
          _ = ((1 : CMatrix Path Path) ⊗ₖ E_pre) *
                (((1 : CMatrix Path Path) ⊗ₖ orderProj c) *
                  ((1 : CMatrix Path Path) ⊗ₖ E_preᴴ) * localCircuit pre * (localCircuit pre)ᴴ) := by
                  simpa only [Matrix.mul_assoc] using hStep
          _ = ((1 : CMatrix Path Path) ⊗ₖ E_pre) * ((1 : CMatrix Path Path) ⊗ₖ orderProj c) *
                ((1 : CMatrix Path Path) ⊗ₖ E_preᴴ) := by
                  simp only [Matrix.mul_assoc, hWpre_unit.2, Matrix.mul_one]
      have hL_unit : L_framed * L_framedᴴ = 1 := by
        dsimp only [L_framed]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
        have hl2 : l.toMatrix * l.toMatrixᴴ = 1 := by
          cases l with
          | siteA U =>
            rw [LocalLetter.toMatrix, localLiftA_conjTranspose, localLiftA_mul, hUnit_l.2, localLiftA_one]
          | siteB U =>
            rw [LocalLetter.toMatrix, localLiftB_conjTranspose, localLiftB_mul, hUnit_l.2, localLiftB_one]
        calc ((1 : CMatrix Path Path) ⊗ₖ E_nextᴴ) * l.toMatrix * ((1 : CMatrix Path Path) ⊗ₖ E_pre) *
              (((1 : CMatrix Path Path) ⊗ₖ E_preᴴ) * (l.toMatrixᴴ * ((1 : CMatrix Path Path) ⊗ₖ E_next)))
            = ((1 : CMatrix Path Path) ⊗ₖ E_nextᴴ) * l.toMatrix *
                (((1 : CMatrix Path Path) ⊗ₖ E_pre) * ((1 : CMatrix Path Path) ⊗ₖ E_preᴴ)) *
                l.toMatrixᴴ * ((1 : CMatrix Path Path) ⊗ₖ E_next) := by simp only [Matrix.mul_assoc]
          _ = ((1 : CMatrix Path Path) ⊗ₖ E_nextᴴ) * (l.toMatrix * l.toMatrixᴴ) *
                ((1 : CMatrix Path Path) ⊗ₖ E_next) := by
                  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hEpre.2, Matrix.one_kronecker_one,
                    Matrix.mul_one]
                  simp only [Matrix.mul_assoc]
          _ = 1 := by
                  rw [hl2, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hEnext.1,
                    Matrix.one_kronecker_one]
      have hConj : L_framed * ((1 : CMatrix Path Path) ⊗ₖ orderProj c) * L_framedᴴ =
          (1 : CMatrix Path Path) ⊗ₖ orderProj c := by
        have hEq2 : L_framed * ((1 : CMatrix Path Path) ⊗ₖ orderProj c) * L_framedᴴ =
            ((1 : CMatrix Path Path) ⊗ₖ E_nextᴴ) *
              (l.toMatrix * localCircuit pre * ((1 : CMatrix Path Path) ⊗ₖ orderProj c) *
                (localCircuit pre)ᴴ * l.toMatrixᴴ) *
              ((1 : CMatrix Path Path) ⊗ₖ E_next) := by
          dsimp only [L_framed]
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
            Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
          calc ((1 : CMatrix Path Path) ⊗ₖ E_nextᴴ) * l.toMatrix * ((1 : CMatrix Path Path) ⊗ₖ E_pre) *
                ((1 : CMatrix Path Path) ⊗ₖ orderProj c) *
                (((1 : CMatrix Path Path) ⊗ₖ E_preᴴ) * (l.toMatrixᴴ * ((1 : CMatrix Path Path) ⊗ₖ E_next)))
              = ((1 : CMatrix Path Path) ⊗ₖ E_nextᴴ) * l.toMatrix *
                  (((1 : CMatrix Path Path) ⊗ₖ E_pre) * ((1 : CMatrix Path Path) ⊗ₖ orderProj c) *
                    ((1 : CMatrix Path Path) ⊗ₖ E_preᴴ)) *
                  l.toMatrixᴴ * ((1 : CMatrix Path Path) ⊗ₖ E_next) := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [← hMid]; simp only [Matrix.mul_assoc]
        rw [hEq2, hFull1]
      calc L_framed * ((1 : CMatrix Path Path) ⊗ₖ orderProj c)
          = L_framed * ((1 : CMatrix Path Path) ⊗ₖ orderProj c) * (L_framedᴴ * L_framed) := by
            rw [mul_eq_one_comm.mp hL_unit, Matrix.mul_one]
        _ = (L_framed * ((1 : CMatrix Path Path) ⊗ₖ orderProj c) * L_framedᴴ) * L_framed := by
            simp only [Matrix.mul_assoc]
        _ = ((1 : CMatrix Path Path) ⊗ₖ orderProj c) * L_framed := by rw [hConj]
    -- Extract the single-bus local letter l_c for each order c = 0, 1!
    have hStepLetter : ∃ (lc : Qubit → LocalLetterB B),
        (∀ c, (lc c).isUnitary) ∧
        (∀ (p q : Path) (c1 c2 : Qubit) (b1 b2 : B),
          L_framed (p, (c1, b1)) (q, (c2, b2)) =
            if c1 = c2 then (lc c1).toMatrix (p, b1) (q, b2) else 0) := by
      cases l with
      | siteA U =>
        let U' : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) :=
          ((1 : CMatrix Qubit Qubit) ⊗ₖ E_nextᴴ) * U * ((1 : CMatrix Qubit Qubit) ⊗ₖ E_pre)
        have hL_eq : L_framed = localLiftA U' := by
          dsimp only [L_framed, U', LocalLetter.toMatrix]
          have h1 : (1 : CMatrix Path Path) ⊗ₖ E_nextᴴ = localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ E_nextᴴ) := by
            rw [localLiftA_kronecker, Matrix.one_kronecker_one]
          have h2 : (1 : CMatrix Path Path) ⊗ₖ E_pre = localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ E_pre) := by
            rw [localLiftA_kronecker, Matrix.one_kronecker_one]
          rw [h1, h2, localLiftA_mul, localLiftA_mul]
        have hU'1 : U'ᴴ * U' = 1 := by
          dsimp only [U']
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
            Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
          calc ((1 : CMatrix Qubit Qubit) ⊗ₖ E_preᴴ) * (Uᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ E_next)) *
                (((1 : CMatrix Qubit Qubit) ⊗ₖ E_nextᴴ) * U * ((1 : CMatrix Qubit Qubit) ⊗ₖ E_pre))
              = ((1 : CMatrix Qubit Qubit) ⊗ₖ E_preᴴ) * Uᴴ *
                  (((1 : CMatrix Qubit Qubit) ⊗ₖ E_next) * ((1 : CMatrix Qubit Qubit) ⊗ₖ E_nextᴴ)) *
                  U * ((1 : CMatrix Qubit Qubit) ⊗ₖ E_pre) := by simp only [Matrix.mul_assoc]
            _ = ((1 : CMatrix Qubit Qubit) ⊗ₖ E_preᴴ) * (Uᴴ * U) *
                  ((1 : CMatrix Qubit Qubit) ⊗ₖ E_pre) := by
                    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hEnext.2, Matrix.one_kronecker_one,
                      Matrix.mul_one]
                    simp only [Matrix.mul_assoc]
            _ = 1 := by
                    rw [hUnit_l.1, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hEpre.1,
                      Matrix.one_kronecker_one]
        have hU'comm : ∀ c : Qubit,
            U' * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj c) =
              ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj c) * U' := by
          intro c
          have h := hL_comm c
          have hP : (1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) c =
              localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) := by
            rw [localLiftA_kronecker, Matrix.one_kronecker_one]
          rw [hL_eq, hP, localLiftA_mul, localLiftA_mul] at h
          ext ⟨a1, m1⟩ ⟨a2, m2⟩
          simpa only [localLiftA_apply, ite_true, one_mul] using
            congrFun (congrFun h ((a1, 0), m1)) ((a2, 0), m2)
        obtain ⟨hUc_unit, hUc_diag⟩ := order_block_diagonal_of_comm U' hU'1 hU'comm
        refine ⟨fun c => .siteA (fun (a1, b1) (a2, b2) => U' (a1, (c, b1)) (a2, (c, b2))), hUc_unit, ?_⟩
        intro ⟨a1, d1⟩ ⟨a2, d2⟩ c1 c2 b1 b2
        rw [hL_eq]
        simp only [LocalLetterB.toMatrix, localLiftA_apply]
        rw [hUc_diag a1 a2 c1 c2 b1 b2]
        by_cases hc : c1 = c2 <;> simp [hc]
      | siteB U =>
        let U' : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) :=
          ((1 : CMatrix Qubit Qubit) ⊗ₖ E_nextᴴ) * U * ((1 : CMatrix Qubit Qubit) ⊗ₖ E_pre)
        have hL_eq : L_framed = localLiftB U' := by
          dsimp only [L_framed, U', LocalLetter.toMatrix]
          have h1 : (1 : CMatrix Path Path) ⊗ₖ E_nextᴴ = localLiftB ((1 : CMatrix Qubit Qubit) ⊗ₖ E_nextᴴ) := by
            rw [localLiftB_kronecker, Matrix.one_kronecker_one]
          have h2 : (1 : CMatrix Path Path) ⊗ₖ E_pre = localLiftB ((1 : CMatrix Qubit Qubit) ⊗ₖ E_pre) := by
            rw [localLiftB_kronecker, Matrix.one_kronecker_one]
          rw [h1, h2, localLiftB_mul, localLiftB_mul]
        have hU'1 : U'ᴴ * U' = 1 := by
          dsimp only [U']
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
            Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
          calc ((1 : CMatrix Qubit Qubit) ⊗ₖ E_preᴴ) * (Uᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ E_next)) *
                (((1 : CMatrix Qubit Qubit) ⊗ₖ E_nextᴴ) * U * ((1 : CMatrix Qubit Qubit) ⊗ₖ E_pre))
              = ((1 : CMatrix Qubit Qubit) ⊗ₖ E_preᴴ) * Uᴴ *
                  (((1 : CMatrix Qubit Qubit) ⊗ₖ E_next) * ((1 : CMatrix Qubit Qubit) ⊗ₖ E_nextᴴ)) *
                  U * ((1 : CMatrix Qubit Qubit) ⊗ₖ E_pre) := by simp only [Matrix.mul_assoc]
            _ = ((1 : CMatrix Qubit Qubit) ⊗ₖ E_preᴴ) * (Uᴴ * U) *
                  ((1 : CMatrix Qubit Qubit) ⊗ₖ E_pre) := by
                    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hEnext.2, Matrix.one_kronecker_one,
                      Matrix.mul_one]
                    simp only [Matrix.mul_assoc]
            _ = 1 := by
                    rw [hUnit_l.1, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hEpre.1,
                      Matrix.one_kronecker_one]
        have hU'comm : ∀ c : Qubit,
            U' * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj c) =
              ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj c) * U' := by
          intro c
          have h := hL_comm c
          have hP : (1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) c =
              localLiftB ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) := by
            rw [localLiftB_kronecker, Matrix.one_kronecker_one]
          rw [hL_eq, hP, localLiftB_mul, localLiftB_mul] at h
          ext ⟨b1, m1⟩ ⟨b2, m2⟩
          simpa only [localLiftB_apply, ite_true, one_mul] using
            congrFun (congrFun h ((0, b1), m1)) ((0, b2), m2)
        obtain ⟨hUc_unit, hUc_diag⟩ := order_block_diagonal_of_comm U' hU'1 hU'comm
        refine ⟨fun c => .siteB (fun (a1, b1) (a2, b2) => U' (a1, (c, b1)) (a2, (c, b2))), hUc_unit, ?_⟩
        intro ⟨a1, d1⟩ ⟨a2, d2⟩ c1 c2 b1 b2
        rw [hL_eq]
        simp only [LocalLetterB.toMatrix, localLiftB_apply]
        rw [hUc_diag d1 d2 c1 c2 b1 b2]
        by_cases hc : c1 = c2 <;> simp [hc]
    obtain ⟨lc, hlc_unit, hlc_diag⟩ := hStepLetter
    refine ⟨fun c => sw_pre c ++ [lc c], fun c => by simp [hLen_pre c], ?_, ?_⟩
    · intro c x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hUnit_sw c x h1
      · rw [List.mem_singleton.mp h2]; exact hlc_unit c
    · intro k hk
      by_cases hkle : k ≤ pre.length
      · obtain ⟨Ek, hEk, hFk⟩ := hPref_pre k hkle
        refine ⟨Ek, hEk, ?_⟩
        intro p q c1 c2 b1 b2
        rw [List.take_append_of_le_length hkle, List.take_append_of_le_length (by rw [hLen_pre]; exact hkle)]
        exact hFk p q c1 c2 b1 b2
      · have hkeq : k = pre.length + 1 := by simp at hk; omega
        subst hkeq
        refine ⟨E_next, hEnext, ?_⟩
        intro p q c1 c2 b1 b2
        have ht1 : (pre ++ [l]).take (pre.length + 1) = pre ++ [l] := by
          have : (pre ++ [l]).length = pre.length + 1 := by simp
          rw [← this, List.take_length]
        have ht2 : (sw_pre c1 ++ [lc c1]).take (pre.length + 1) = sw_pre c1 ++ [lc c1] := by
          have : (sw_pre c1 ++ [lc c1]).length = pre.length + 1 := by simp [hLen_pre c1]
          rw [← this, List.take_length]
        rw [ht1, ht2, localCircuit_append, localCircuitB_append]
        have hProd : ((1 : CMatrix Path Path) ⊗ₖ E_nextᴴ) * (localCircuit [l] * localCircuit pre) =
            L_framed * (((1 : CMatrix Path Path) ⊗ₖ E_preᴴ) * localCircuit pre) := by
          dsimp only [L_framed, localCircuit]
          rw [Matrix.one_mul]
          calc ((1 : CMatrix Path Path) ⊗ₖ E_nextᴴ) * (l.toMatrix * localCircuit pre)
              = ((1 : CMatrix Path Path) ⊗ₖ E_nextᴴ) * l.toMatrix *
                  (((1 : CMatrix Path Path) ⊗ₖ E_pre) * ((1 : CMatrix Path Path) ⊗ₖ E_preᴴ)) *
                  localCircuit pre := by
                    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hEpre.2,
                      Matrix.one_kronecker_one, Matrix.mul_one]
                    simp only [Matrix.mul_assoc]
            _ = _ := by simp only [Matrix.mul_assoc]
        rw [hProd, Matrix.mul_apply, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type (f := fun x : Qubit × B => _)]
        have hSum : ∑ r : Path, ∑ y : Qubit, ∑ z : B,
              L_framed (p, (c1, b1)) (r, (y, z)) *
                (((1 : CMatrix Path Path) ⊗ₖ E_preᴴ) * localCircuit pre) (r, (y, z)) (q, (c2, b2)) =
            if c1 = c2 then
              ∑ r : Path, ∑ z : B, (lc c1).toMatrix (p, b1) (r, z) *
                localCircuitB (sw_pre c1) (r, z) (q, b2)
            else 0 := by
          by_cases hc : c1 = c2
          · subst hc
            simp only [ite_true]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_eq_single c1]
            · refine Finset.sum_congr rfl fun z _ => ?_
              rw [hlc_diag p r c1 c1 b1 z, if_pos rfl]
              have hf := hFrame_pre r q c1 c1 z b2
              rw [hTake_pre_eq, hTake_sw_eq c1, if_pos rfl] at hf
              rw [hf]
            · intro y _ hy
              apply Finset.sum_eq_zero; intro z _
              rw [hlc_diag p r c1 y b1 z, if_neg (Ne.symm hy), zero_mul]
            · intro h'; exact (h' (Finset.mem_univ c1)).elim
          · simp only [hc, ite_false]
            apply Finset.sum_eq_zero; intro r _
            apply Finset.sum_eq_zero; intro y _
            apply Finset.sum_eq_zero; intro z _
            by_cases hy : c1 = y
            · subst hy
              have hf := hFrame_pre r q c1 c2 z b2
              rw [hTake_pre_eq, hTake_sw_eq c1, if_neg hc] at hf
              rw [hf, mul_zero]
            · rw [hlc_diag p r c1 y b1 z, if_neg hy, zero_mul]
        rw [hSum]
        by_cases hc : c1 = c2
        · subst hc
          simp only [ite_true, localCircuitB, Matrix.one_mul, Matrix.mul_apply, Fintype.sum_prod_type]
        · simp [hc]

/-- Single-bus partial-trace equivalence: if `((1 ⊗ Eᴴ) * W)` acts block-diagonally in order `c`
as `V c`, then `Tr_{Qubit × B}(W * (ω ⊗ (|c⟩⟨c| ⊗ X)) * Wᴴ) = Tr_B(V c * (ω ⊗ X) * (V c)ᴴ)`. -/
theorem partialTraceRight_of_sector_frame {B : Type} [Fintype B] [DecidableEq B]
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (E : CMatrix (Qubit × B) (Qubit × B)) (hE : Eᴴ * E = 1 ∧ E * Eᴴ = 1)
    (V : Qubit → CMatrix (Whole B) (Whole B))
    (hFrame : ∀ (p q : Path) (c1 c2 : Qubit) (b1 b2 : B),
      (((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * W) (p, (c1, b1)) (q, (c2, b2)) =
        if c1 = c2 then V c1 (p, b1) (q, b2) else 0)
    (ω : CMatrix Path Path) (c : Qubit) (X : CMatrix B B) :
    partialTraceRight (W * (ω ⊗ₖ (diagProj2 c ⊗ₖ X)) * Wᴴ) =
      partialTraceRight (V c * (ω ⊗ₖ X) * (V c)ᴴ) := by
  let W' := ((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * W
  have hPT_inv : partialTraceRight (W * (ω ⊗ₖ (diagProj2 c ⊗ₖ X)) * Wᴴ) =
      partialTraceRight (W' * (ω ⊗ₖ (diagProj2 c ⊗ₖ X)) * W'ᴴ) := by
    have hEq : W' * (ω ⊗ₖ (diagProj2 c ⊗ₖ X)) * W'ᴴ =
        ((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * (W * (ω ⊗ₖ (diagProj2 c ⊗ₖ X)) * Wᴴ) *
          ((1 : CMatrix Path Path) ⊗ₖ E) := by
      dsimp only [W']
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [hEq]
    let M0 := W * (ω ⊗ₖ (diagProj2 c ⊗ₖ X)) * Wᴴ
    change partialTraceRight M0 =
      partialTraceRight (((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * M0 * ((1 : CMatrix Path Path) ⊗ₖ E))
    symm
    ext p q
    simp only [partialTraceRight, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    have hOuter : ∀ m : Qubit × B,
        ∑ x : Whole (Qubit × B),
          (∑ y : Whole (Qubit × B),
            (if p = y.1 then (1 : ℂ) else 0) * Eᴴ m y.2 * M0 y x) *
          ((if x.1 = q then (1 : ℂ) else 0) * E x.2 m) =
        ∑ m1 : Qubit × B, ∑ m2 : Qubit × B,
          Eᴴ m m1 * M0 (p, m1) (q, m2) * E m2 m := by
      intro m
      rw [Fintype.sum_prod_type (f := fun x : Path × (Qubit × B) => _)]
      rw [Finset.sum_eq_single q]
      · simp only [ite_true, one_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m2 _ => ?_
        rw [Fintype.sum_prod_type (f := fun y : Path × (Qubit × B) => _)]
        rw [Finset.sum_eq_single p]
        · simp only [ite_true, one_mul, Finset.sum_mul]
        · intro r _ hr; apply Finset.sum_eq_zero; intro m1 _; simp [Ne.symm hr]
        · intro h'; exact (h' (Finset.mem_univ p)).elim
      · intro r _ hr; apply Finset.sum_eq_zero; intro m2 _; simp [hr]
      · intro h'; exact (h' (Finset.mem_univ q)).elim
    simp_rw [hOuter]
    rw [Finset.sum_comm]
    have hMid : ∀ m1 : Qubit × B,
        ∑ m : Qubit × B, ∑ m2 : Qubit × B,
          Eᴴ m m1 * M0 (p, m1) (q, m2) * E m2 m =
        M0 (p, m1) (q, m1) := by
      intro m1
      rw [Finset.sum_comm]
      have hInn : ∀ m2 : Qubit × B,
          ∑ m : Qubit × B,
            Eᴴ m m1 * M0 (p, m1) (q, m2) * E m2 m =
          M0 (p, m1) (q, m2) * (E * Eᴴ) m2 m1 := by
        intro m2
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      simp_rw [hInn, hE.2, Matrix.one_apply]
      rw [Finset.sum_eq_single m1]
      · simp
      · intro m2 _ hm2; simp [hm2]
      · intro h'; exact (h' (Finset.mem_univ m1)).elim
    exact Finset.sum_congr rfl fun m1 _ => hMid m1
  rw [hPT_inv]
  ext p q
  simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, diagProj2, Matrix.single_apply]
  rw [Fintype.sum_prod_type (f := fun m : Qubit × B => _)]
  rw [Finset.sum_eq_single c]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type (f := fun x : Path × (Qubit × B) => _)]
    rw [Fintype.sum_prod_type (f := fun x : Path × B => _)]
    refine Finset.sum_congr rfl fun r2 _ => ?_
    rw [Fintype.sum_prod_type (f := fun m2 : Qubit × B => _)]
    rw [Finset.sum_eq_single c]
    · refine Finset.sum_congr rfl fun b2 _ => ?_
      dsimp only [W']
      rw [hFrame q r2 c c b b2, if_pos rfl]
      congr 1
      rw [Fintype.sum_prod_type (f := fun y : Path × (Qubit × B) => _)]
      rw [Fintype.sum_prod_type (f := fun y : Path × B => _)]
      refine Finset.sum_congr rfl fun r1 _ => ?_
      rw [Fintype.sum_prod_type (f := fun m1 : Qubit × B => _)]
      rw [Finset.sum_eq_single c]
      · refine Finset.sum_congr rfl fun b1 _ => ?_
        rw [hFrame p r1 c c b b1, if_pos rfl]
        simp
      · intro c1 _ hc1; apply Finset.sum_eq_zero; intro b1 _
        rw [hFrame p r1 c c1 b b1, if_neg (Ne.symm hc1), zero_mul]
      · intro h'; exact (h' (Finset.mem_univ c)).elim
    · intro c2 _ hc2; apply Finset.sum_eq_zero; intro b2 _
      dsimp only [W']
      rw [hFrame q r2 c c2 b b2, if_neg (Ne.symm hc2), star_zero, mul_zero]
    · intro h'; exact (h' (Finset.mem_univ c)).elim
  · intro c' _ hc'
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; rintro ⟨r2, ⟨c2, b2⟩⟩ _
    by_cases h2 : c' = c2
    · subst h2
      have h0 : ∑ x : Whole (Qubit × B), W' (p, (c', b)) x *
          (ω x.1 r2 * ((if c = x.2.1 ∧ c = c' then (1 : ℂ) else 0) * X x.2.2 b2)) = 0 := by
        apply Finset.sum_eq_zero; rintro ⟨r1, ⟨c1, b1⟩⟩ _
        simp [Ne.symm hc']
      rw [h0, zero_mul]
    · dsimp only [W']
      rw [hFrame q r2 c' c2 b b2, if_neg h2, star_zero, mul_zero]
  · intro h'; exact (h' (Finset.mem_univ c)).elim

/-- Left/right matter-only matrices pull right out of `partialTraceRight`. -/
theorem partialTraceRight_conj_left {P M : Type*} [Fintype P] [DecidableEq P]
    [Fintype M] [DecidableEq M]
    (L R : CMatrix P P) (A : CMatrix (P × M) (P × M)) :
    partialTraceRight ((L ⊗ₖ (1 : CMatrix M M)) * A * (R ⊗ₖ (1 : CMatrix M M))) =
      L * partialTraceRight A * R := by
  ext p q
  simp only [partialTraceRight, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hStep : ∀ m : M,
      ∑ x : P × M,
        (∑ y : P × M, (L p y.1 * if m = y.2 then 1 else 0) * A y x) *
          (R x.1 q * if x.2 = m then 1 else 0) =
      ∑ r2 : P, ∑ r1 : P, L p r1 * A (r1, m) (r2, m) * R r2 q := by
    intro m
    rw [Fintype.sum_prod_type (f := fun x : P × M => _)]
    refine Finset.sum_congr rfl fun r2 _ => ?_
    rw [Finset.sum_eq_single m]
    · simp only [ite_true, mul_one, Finset.sum_mul]
      rw [Fintype.sum_prod_type (f := fun y : P × M => _)]
      refine Finset.sum_congr rfl fun r1 _ => ?_
      rw [Finset.sum_eq_single m]
      · simp
      · intro m1 _ hm1; simp [Ne.symm hm1]
      · intro h; exact (h (Finset.mem_univ m)).elim
    · intro m2 _ hm2; simp [hm2]
    · intro h; exact (h (Finset.mem_univ m)).elim
  simp_rw [hStep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r2 _ => ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r1 _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]

/-- Tracing out the mediator after a site-A local gate `localLiftA U` acts blockwise on `blockA`. -/
theorem blockA_partialTraceRight_localLiftA {M : Type*} [Fintype M] [DecidableEq M]
    (U : CMatrix (Qubit × M) (Qubit × M)) (ω : CMatrix Path Path) (X : CMatrix M M)
    (b1 b2 : Qubit) :
    blockA (partialTraceRight (localLiftA U * (ω ⊗ₖ X) * (localLiftA U)ᴴ)) b1 b2 =
      partialTraceRight (U * (blockA ω b1 b2 ⊗ₖ X) * Uᴴ) := by
  ext a1 a2
  simp only [blockA, partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_prod_type (f := fun x : Path × M => _)]
  simp_rw [Fintype.sum_prod_type (f := fun p : Qubit × Qubit => _)]
  rw [Fintype.sum_prod_type (f := fun x : Qubit × M => _)]
  refine Finset.sum_congr rfl fun a2' _ => ?_
  rw [Finset.sum_eq_single b2]
  · refine Finset.sum_congr rfl fun m2 _ => ?_
    simp only [localLiftA_apply, ite_true, one_mul]
    congr 1
    rw [Fintype.sum_prod_type (f := fun y : Path × M => _)]
    simp_rw [Fintype.sum_prod_type (f := fun p : Qubit × Qubit => _)]
    rw [Fintype.sum_prod_type (f := fun y : Qubit × M => _)]
    refine Finset.sum_congr rfl fun a1' _ => ?_
    rw [Finset.sum_eq_single b1]
    · refine Finset.sum_congr rfl fun m1 _ => by simp [localLiftA_apply]
    · intro d1 _ hd1; apply Finset.sum_eq_zero; intro m1 _
      simp [localLiftA_apply, Ne.symm hd1]
    · intro h; exact (h (Finset.mem_univ b1)).elim
  · intro d2 _ hd2; apply Finset.sum_eq_zero; intro m2 _
    simp [localLiftA_apply, Ne.symm hd2]
  · intro h; exact (h (Finset.mem_univ b2)).elim

/-- Helper: site-A block extraction from a single-bus local-A step after `((1 ⊗ UB) ⊗ WB)`. -/
private theorem single_sector_extract_A_NC {B : Type} [Fintype B] [DecidableEq B]
    (U_eff : CMatrix (Qubit × B) (Qubit × B))
    (UB : CMatrix Qubit Qubit) (hUB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1)
    (WB : CMatrix B B) (ω : CMatrix Path Path)
    (X : CMatrix B B)
    (hZero : partialTraceRight
      ((localLiftA U_eff * (((1 : CMatrix Qubit Qubit) ⊗ₖ UB) ⊗ₖ WB)) *
        (ω ⊗ₖ X) *
        (localLiftA U_eff * (((1 : CMatrix Qubit Qubit) ⊗ₖ UB) ⊗ₖ WB))ᴴ) = 0)
    (b1 b2 : Qubit) :
    partialTraceRight (U_eff * (blockA ω b1 b2 ⊗ₖ (WB * X * WBᴴ)) * U_effᴴ) = 0 := by
  let V := localLiftA U_eff * (((1 : CMatrix Qubit Qubit) ⊗ₖ UB) ⊗ₖ WB)
  have hFactor : V * (ω ⊗ₖ X) * Vᴴ =
      (((1 : CMatrix Qubit Qubit) ⊗ₖ UB) ⊗ₖ (1 : CMatrix B B)) *
        (localLiftA U_eff * (ω ⊗ₖ (WB * X * WBᴴ)) * (localLiftA U_eff)ᴴ) *
        (((1 : CMatrix Qubit Qubit) ⊗ₖ UBᴴ) ⊗ₖ (1 : CMatrix B B)) := by
    have hV : V = (((1 : CMatrix Qubit Qubit) ⊗ₖ UB) ⊗ₖ (1 : CMatrix B B)) *
        localLiftA U_eff * ((1 : CMatrix Path Path) ⊗ₖ WB) := by
      dsimp only [V]
      have hSplit : (((1 : CMatrix Qubit Qubit) ⊗ₖ UB) ⊗ₖ WB) =
          (((1 : CMatrix Qubit Qubit) ⊗ₖ UB) ⊗ₖ (1 : CMatrix B B)) *
            ((1 : CMatrix Path Path) ⊗ₖ WB) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      rw [hSplit, ← Matrix.mul_assoc, localLiftA_comm_siteB, Matrix.mul_assoc]
    have hWBX : ((1 : CMatrix Path Path) ⊗ₖ WB) * ((ω ⊗ₖ X) * ((1 : CMatrix Path Path) ⊗ₖ WBᴴ)) =
        ω ⊗ₖ (WB * X * WBᴴ) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one]
    rw [hV, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker]
    simp only [Matrix.conjTranspose_one, Matrix.mul_assoc]
    congr 1; congr 1
    rw [← Matrix.mul_assoc (ω ⊗ₖ X) ((1 : CMatrix Path Path) ⊗ₖ WBᴴ),
      ← Matrix.mul_assoc ((1 : CMatrix Path Path) ⊗ₖ WB) ((ω ⊗ₖ X) * ((1 : CMatrix Path Path) ⊗ₖ WBᴴ)),
      hWBX, Matrix.mul_assoc]
  have hPT : partialTraceRight (localLiftA U_eff * (ω ⊗ₖ (WB * X * WBᴴ)) * (localLiftA U_eff)ᴴ) = 0 := by
    have h1 : ((1 : CMatrix Qubit Qubit) ⊗ₖ UB) *
        partialTraceRight (localLiftA U_eff * (ω ⊗ₖ (WB * X * WBᴴ)) * (localLiftA U_eff)ᴴ) *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ UBᴴ) = 0 := by
      rw [← partialTraceRight_conj_left, ← hFactor]; exact hZero
    have h2 := congrArg (fun M => ((1 : CMatrix Qubit Qubit) ⊗ₖ UBᴴ) * M * ((1 : CMatrix Qubit Qubit) ⊗ₖ UB)) h1
    simp only [Matrix.mul_zero, Matrix.zero_mul] at h2
    calc partialTraceRight (localLiftA U_eff * (ω ⊗ₖ (WB * X * WBᴴ)) * (localLiftA U_eff)ᴴ)
        = (((1 : CMatrix Qubit Qubit) ⊗ₖ UBᴴ) * ((1 : CMatrix Qubit Qubit) ⊗ₖ UB)) *
            partialTraceRight (localLiftA U_eff * (ω ⊗ₖ (WB * X * WBᴴ)) * (localLiftA U_eff)ᴴ) *
            (((1 : CMatrix Qubit Qubit) ⊗ₖ UBᴴ) * ((1 : CMatrix Qubit Qubit) ⊗ₖ UB)) := by
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hUB.1, Matrix.one_kronecker_one,
                Matrix.one_mul, Matrix.mul_one]
      _ = 0 := by simpa only [Matrix.mul_assoc] using h2
  rw [← blockA_partialTraceRight_localLiftA, hPT]
  ext a1 a2; rfl

/-- Linearity helper: `partialTraceRight (U * ((∑ c • M) ⊗ₖ Y) * Uᴴ)` distributes over sums and scalars. -/
theorem partialTraceRight_sum_span_left {B : Type} [Fintype B] [DecidableEq B]
    (U : CMatrix (Qubit × B) (Qubit × B)) (Y : CMatrix B B)
    (M : Qubit → Qubit → CMatrix Qubit Qubit) (c : Qubit → Qubit → ℂ)
    (hZero : ∀ b1 b2, partialTraceRight (U * (M b1 b2 ⊗ₖ Y) * Uᴴ) = 0) :
    partialTraceRight (U * ((∑ b1 : Qubit, ∑ b2 : Qubit, c b1 b2 • M b1 b2) ⊗ₖ Y) * Uᴴ) = 0 := by
  have hKron : (∑ b1 : Qubit, ∑ b2 : Qubit, c b1 b2 • M b1 b2) ⊗ₖ Y =
      ∑ b1 : Qubit, ∑ b2 : Qubit, c b1 b2 • (M b1 b2 ⊗ₖ Y) := by
    ext ⟨a1, m1⟩ ⟨a2, m2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul, mul_assoc]
  rw [hKron, Matrix.mul_sum, Matrix.sum_mul]
  ext a1 a2
  simp only [partialTraceRight, Matrix.sum_apply, Matrix.zero_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero; intro b1 _
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero; intro b2 _
  have hTerm : ∑ m : B, (U * (c b1 b2 • (M b1 b2 ⊗ₖ Y)) * Uᴴ) (a1, m) (a2, m) =
      c b1 b2 * partialTraceRight (U * (M b1 b2 ⊗ₖ Y) * Uᴴ) a1 a2 := by
    simp only [partialTraceRight, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum]
  rw [hTerm, hZero b1 b2, Matrix.zero_apply, mul_zero]

/-- Single-bus helper: if a local unitary `U_eff` annihilates every traceless `WB * X * WBᴴ`
on every block `blockA ω b1 b2` and `HasTwoNonCommutingInSpanA ω`, then `U_eff` factors as `UA' ⊗ₖ W'`. -/
theorem factor_of_noncommuting_annihilation {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (U_eff : CMatrix (Qubit × B) (Qubit × B)) (hU : U_effᴴ * U_eff = 1 ∧ U_eff * U_effᴴ = 1)
    (WB : CMatrix B B) (hWB : WBᴴ * WB = 1 ∧ WB * WBᴴ = 1)
    (ω : CMatrix Path Path) (hNC : HasTwoNonCommutingInSpanA ω)
    (hAnn : ∀ X : CMatrix B B, Matrix.trace X = 0 →
      ∀ b1 b2 : Qubit, partialTraceRight (U_eff * (blockA ω b1 b2 ⊗ₖ (WB * X * WBᴴ)) * U_effᴴ) = 0) :
    ∃ (UA' : CMatrix Qubit Qubit) (W' : CMatrix B B),
      (UA'ᴴ * UA' = 1 ∧ UA' * UA'ᴴ = 1) ∧
      (W'ᴴ * W' = 1 ∧ W' * W'ᴴ = 1) ∧
      U_eff = UA' ⊗ₖ W' := by
  obtain ⟨E₁, E₂, p₁, q₁, p₂, q₂, hE1, hE2, hp1, hq1, hpq1, hp2, hq2, hpq2, hIncomp,
    ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ := hNC
  have hAnn1 : ∀ X : CMatrix B B, Matrix.trace X = 0 →
      partialTraceRight (U_eff *
        ((p₁ : ℂ) • ((E₁ * diagProj2 0 * E₁ᴴ) ⊗ₖ (WB * X * WBᴴ)) +
         (q₁ : ℂ) • ((E₁ * diagProj2 1 * E₁ᴴ) ⊗ₖ (WB * X * WBᴴ))) * U_effᴴ) = 0 := by
    intro X hX
    have hEq : (p₁ : ℂ) • ((E₁ * diagProj2 0 * E₁ᴴ) ⊗ₖ (WB * X * WBᴴ)) +
        (q₁ : ℂ) • ((E₁ * diagProj2 1 * E₁ᴴ) ⊗ₖ (WB * X * WBᴴ)) =
        ((p₁ : ℂ) • (E₁ * diagProj2 0 * E₁ᴴ) + (q₁ : ℂ) • (E₁ * diagProj2 1 * E₁ᴴ)) ⊗ₖ (WB * X * WBᴴ) := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]; ring
    rw [hEq, hc₁]
    exact partialTraceRight_sum_span_left U_eff (WB * X * WBᴴ) (blockA ω) c₁ (hAnn X hX)
  have hAnn2 : ∀ X : CMatrix B B, Matrix.trace X = 0 →
      partialTraceRight (U_eff *
        ((p₂ : ℂ) • ((E₂ * diagProj2 0 * E₂ᴴ) ⊗ₖ (WB * X * WBᴴ)) +
         (q₂ : ℂ) • ((E₂ * diagProj2 1 * E₂ᴴ) ⊗ₖ (WB * X * WBᴴ))) * U_effᴴ) = 0 := by
    intro X hX
    have hEq : (p₂ : ℂ) • ((E₂ * diagProj2 0 * E₂ᴴ) ⊗ₖ (WB * X * WBᴴ)) +
        (q₂ : ℂ) • ((E₂ * diagProj2 1 * E₂ᴴ) ⊗ₖ (WB * X * WBᴴ)) =
        ((p₂ : ℂ) • (E₂ * diagProj2 0 * E₂ᴴ) + (q₂ : ℂ) • (E₂ * diagProj2 1 * E₂ᴴ)) ⊗ₖ (WB * X * WBᴴ) := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]; ring
    rw [hEq, hc₂]
    exact partialTraceRight_sum_span_left U_eff (WB * X * WBᴴ) (blockA ω) c₂ (hAnn X hX)
  obtain ⟨F₁, W₁₀, W₁₁, hF1, _, _, hCtrl1⟩ :=
    p7002_controlled_gate_of_traceless_annihilation U_eff hU.1 hU.2 E₁ hE1.1 hE1.2
      p₁ q₁ hp1 hq1 hpq1 WB WB hWB.2 hWB.1 hWB.2 hWB.1 hAnn1
  obtain ⟨F₂, W₂₀, W₂₁, hF2, hW20, _, hCtrl2⟩ :=
    p7002_controlled_gate_of_traceless_annihilation U_eff hU.1 hU.2 E₂ hE2.1 hE2.2
      p₂ q₂ hp2 hq2 hpq2 WB WB hWB.2 hWB.1 hWB.2 hWB.1 hAnn2
  exact unitary_factors_of_two_incompatible_bases U_eff hU.1 hU.2 E₁ F₁ E₂ F₂
    hE1 hF1 hE2 hF2 W₁₀ W₁₁ W₂₀ W₂₁ hW20 hIncomp hCtrl1 hCtrl2

/-- **Case `(NC, NC)` Single-Sector Structure:** Every single-bus circuit whose prefixes annihilate
traceless bus operators factors globally as `(UA ⊗ₖ UB) ⊗ₖ WB`! -/
theorem p7002_single_sector_NC_NC {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ω : CMatrix Path Path)
    (hNCA : HasTwoNonCommutingInSpanA ω)
    (hNCB : HasTwoNonCommutingInSpanA (swapPathMatrix ω))
    (sw : List (LocalLetterB B))
    (hUnit : ∀ l ∈ sw, l.isUnitary)
    (hAnn : ∀ k ≤ sw.length, ∀ X : CMatrix B B, Matrix.trace X = 0 →
      partialTraceRight (localCircuitB (sw.take k) * (ω ⊗ₖ X) * (localCircuitB (sw.take k))ᴴ) = 0) :
    ∃ (UA UB : CMatrix Qubit Qubit) (WB : CMatrix B B),
      (UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) ∧
      (UBᴴ * UB = 1 ∧ UB * UBᴴ = 1) ∧
      (WBᴴ * WB = 1 ∧ WB * WBᴴ = 1) ∧
      localCircuitB sw = (UA ⊗ₖ UB) ⊗ₖ WB := by
  induction sw using List.reverseRecOn with
  | nil =>
    refine ⟨1, 1, 1, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ?_⟩
    simp [localCircuitB]
  | append_singleton pre l ih =>
    have hUnit_pre : ∀ x ∈ pre, x.isUnitary := fun x hx => hUnit x (List.mem_append_left [l] hx)
    have hUnit_l : l.isUnitary := hUnit l (List.mem_append_right pre (List.mem_singleton_self l))
    have hAnn_pre : ∀ k ≤ pre.length, ∀ X : CMatrix B B, Matrix.trace X = 0 →
        partialTraceRight (localCircuitB (pre.take k) * (ω ⊗ₖ X) * (localCircuitB (pre.take k))ᴴ) = 0 := by
      intro k hk X hX
      have ht : (pre ++ [l]).take k = pre.take k := List.take_append_of_le_length hk
      rw [← ht]
      exact hAnn k (by simp; omega) X hX
    obtain ⟨UA, UB, WB, hUA, hUB, hWB, hPre⟩ := ih hUnit_pre hAnn_pre
    have hAnn_full : ∀ X : CMatrix B B, Matrix.trace X = 0 →
        partialTraceRight ((l.toMatrix * ((UA ⊗ₖ UB) ⊗ₖ WB)) * (ω ⊗ₖ X) *
          (l.toMatrix * ((UA ⊗ₖ UB) ⊗ₖ WB))ᴴ) = 0 := by
      intro X hX
      have h := hAnn (pre ++ [l]).length le_rfl X hX
      rw [List.take_length, localCircuitB_append, hPre] at h
      simpa only [localCircuitB, Matrix.one_mul] using h
    cases l with
    | siteA U =>
      let U_eff : CMatrix (Qubit × B) (Qubit × B) := U * (UA ⊗ₖ (1 : CMatrix B B))
      have hU_eff_unit : U_effᴴ * U_eff = 1 ∧ U_eff * U_effᴴ = 1 := by
        have h1 : U_effᴴ * U_eff = 1 := by
          dsimp only [U_eff]
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
          calc (UAᴴ ⊗ₖ (1 : CMatrix B B)) * Uᴴ * (U * (UA ⊗ₖ (1 : CMatrix B B)))
              = (UAᴴ ⊗ₖ 1) * (Uᴴ * U) * (UA ⊗ₖ 1) := by simp only [Matrix.mul_assoc]
            _ = 1 := by
              rw [hUnit_l.1, Matrix.mul_one, ← Matrix.mul_kronecker_mul, hUA.1, Matrix.one_mul,
                Matrix.one_kronecker_one]
        exact ⟨h1, mul_eq_one_comm.mp h1⟩
      have hRewrite : localLiftA U * ((UA ⊗ₖ UB) ⊗ₖ WB) =
          localLiftA U_eff * (((1 : CMatrix Qubit Qubit) ⊗ₖ UB) ⊗ₖ WB) := by
        have hSplit : (UA ⊗ₖ UB) ⊗ₖ WB =
            localLiftA (UA ⊗ₖ (1 : CMatrix B B)) * (((1 : CMatrix Qubit Qubit) ⊗ₖ UB) ⊗ₖ WB) := by
          rw [localLiftA_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
        rw [hSplit, ← Matrix.mul_assoc, localLiftA_mul]
      have hAnn_blk : ∀ X : CMatrix B B, Matrix.trace X = 0 →
          ∀ b1 b2 : Qubit, partialTraceRight (U_eff * (blockA ω b1 b2 ⊗ₖ (WB * X * WBᴴ)) * U_effᴴ) = 0 := by
        intro X hX b1 b2
        apply single_sector_extract_A_NC U_eff UB hUB WB ω X _ b1 b2
        rw [← hRewrite]
        exact hAnn_full X hX
      obtain ⟨UA', W', hUA', hW', hFact⟩ :=
        factor_of_noncommuting_annihilation U_eff hU_eff_unit WB hWB ω hNCA hAnn_blk
      refine ⟨UA', UB, W' * WB, hUA', hUB, ?_, ?_⟩
      · have h1 : (W' * WB)ᴴ * (W' * WB) = 1 := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W'ᴴ, hW'.1,
            Matrix.one_mul, hWB.1]
        exact ⟨h1, mul_eq_one_comm.mp h1⟩
      · rw [localCircuitB_append, hPre]
        simp only [localCircuitB, Matrix.one_mul, LocalLetterB.toMatrix]
        rw [hRewrite, hFact, localLiftA_kronecker, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    | siteB U =>
      -- Swap A ↔ B and apply the exact same site-A factorization!
      let U_eff : CMatrix (Qubit × B) (Qubit × B) := U * (UB ⊗ₖ (1 : CMatrix B B))
      have hU_eff_unit : U_effᴴ * U_eff = 1 ∧ U_eff * U_effᴴ = 1 := by
        have h1 : U_effᴴ * U_eff = 1 := by
          dsimp only [U_eff]
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
          calc (UBᴴ ⊗ₖ (1 : CMatrix B B)) * Uᴴ * (U * (UB ⊗ₖ (1 : CMatrix B B)))
              = (UBᴴ ⊗ₖ 1) * (Uᴴ * U) * (UB ⊗ₖ 1) := by simp only [Matrix.mul_assoc]
            _ = 1 := by
              rw [hUnit_l.1, Matrix.mul_one, ← Matrix.mul_kronecker_mul, hUB.1, Matrix.one_mul,
                Matrix.one_kronecker_one]
        exact ⟨h1, mul_eq_one_comm.mp h1⟩
      have hSwapAnn : ∀ X : CMatrix B B, Matrix.trace X = 0 →
          partialTraceRight
            ((localLiftA U_eff * (((1 : CMatrix Qubit Qubit) ⊗ₖ UA) ⊗ₖ WB)) *
              (swapPathMatrix ω ⊗ₖ X) *
              (localLiftA U_eff * (((1 : CMatrix Qubit Qubit) ⊗ₖ UA) ⊗ₖ WB))ᴴ) = 0 := by
        intro X hX
        have hSw : swapWholeMatrix (localLiftB U * ((UA ⊗ₖ UB) ⊗ₖ WB)) =
            localLiftA U_eff * (((1 : CMatrix Qubit Qubit) ⊗ₖ UA) ⊗ₖ WB) := by
          rw [swapWholeMatrix_mul, localLiftB_swap]
          have hSwapProd : swapWholeMatrix ((UA ⊗ₖ UB) ⊗ₖ WB) = (UB ⊗ₖ UA) ⊗ₖ WB := by
            ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
            simp only [swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply,
              Matrix.kroneckerMap_apply, Equiv.prodCongr_apply, Equiv.prodComm_apply,
              Equiv.refl_apply, Prod.map_apply, Prod.swap_prod_mk]; ring
          rw [hSwapProd]
          have hSplit : (UB ⊗ₖ UA) ⊗ₖ WB =
              localLiftA (UB ⊗ₖ (1 : CMatrix B B)) * (((1 : CMatrix Qubit Qubit) ⊗ₖ UA) ⊗ₖ WB) := by
            rw [localLiftA_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
              Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
          rw [hSplit, ← Matrix.mul_assoc, localLiftA_mul]
        have hEq : partialTraceRight ((localLiftA U_eff * (((1 : CMatrix Qubit Qubit) ⊗ₖ UA) ⊗ₖ WB)) *
            (swapPathMatrix ω ⊗ₖ X) * (localLiftA U_eff * (((1 : CMatrix Qubit Qubit) ⊗ₖ UA) ⊗ₖ WB))ᴴ) =
            swapPathMatrix (partialTraceRight ((localLiftB U * ((UA ⊗ₖ UB) ⊗ₖ WB)) * (ω ⊗ₖ X) *
              (localLiftB U * ((UA ⊗ₖ UB) ⊗ₖ WB))ᴴ)) := by
          rw [← hSw, ← swapWholeMatrix_conjTranspose]
          have hIn : swapWholeMatrix (localLiftB U * ((UA ⊗ₖ UB) ⊗ₖ WB)) * (swapPathMatrix ω ⊗ₖ X) *
              swapWholeMatrix (localLiftB U * ((UA ⊗ₖ UB) ⊗ₖ WB))ᴴ =
              swapWholeMatrix ((localLiftB U * ((UA ⊗ₖ UB) ⊗ₖ WB)) * (ω ⊗ₖ X) *
                (localLiftB U * ((UA ⊗ₖ UB) ⊗ₖ WB))ᴴ) := by
            let A0 := localLiftB U * ((UA ⊗ₖ UB) ⊗ₖ WB)
            change swapWholeMatrix A0 * (swapPathMatrix ω ⊗ₖ X) * swapWholeMatrix A0ᴴ =
              swapWholeMatrix (A0 * (ω ⊗ₖ X) * A0ᴴ)
            rw [swapWholeMatrix_mul (A0 * (ω ⊗ₖ X)) A0ᴴ, swapWholeMatrix_mul A0 (ω ⊗ₖ X)]
            rfl
          rw [hIn]
          ext ⟨a1, b1⟩ ⟨a2, b2⟩
          simp [partialTraceRight, swapPathMatrix, swapWholeMatrix, swapWholeEquiv]
        rw [hEq]
        have hf := hAnn_full X hX
        simp only [LocalLetterB.toMatrix] at hf
        rw [hf]; ext p q; rfl
      have hAnn_blk : ∀ X : CMatrix B B, Matrix.trace X = 0 →
          ∀ b1 b2 : Qubit, partialTraceRight (U_eff * (blockA (swapPathMatrix ω) b1 b2 ⊗ₖ (WB * X * WBᴴ)) * U_effᴴ) = 0 :=
        fun X hX b1 b2 => single_sector_extract_A_NC U_eff UA hUA WB (swapPathMatrix ω) X (hSwapAnn X hX) b1 b2
      obtain ⟨UB', W', hUB', hW', hFact⟩ :=
        factor_of_noncommuting_annihilation U_eff hU_eff_unit WB hWB (swapPathMatrix ω) hNCB hAnn_blk
      refine ⟨UA, UB', W' * WB, hUA, hUB', ?_, ?_⟩
      · have h1 : (W' * WB)ᴴ * (W' * WB) = 1 := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W'ᴴ, hW'.1,
            Matrix.one_mul, hWB.1]
        exact ⟨h1, mul_eq_one_comm.mp h1⟩
      · rw [localCircuitB_append, hPre]
        simp only [localCircuitB, Matrix.one_mul, LocalLetterB.toMatrix]
        have hSplit : (UA ⊗ₖ UB) ⊗ₖ WB =
            localLiftB (UB ⊗ₖ (1 : CMatrix B B)) * ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ WB) := by
          rw [localLiftB_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
        rw [hSplit, ← Matrix.mul_assoc, localLiftB_mul]
        change localLiftB U_eff * ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ WB) = _
        rw [hFact, localLiftB_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, Matrix.mul_one]

/-- Helper: if `τ₀, τ₁` are `2 × 2` Hermitian matrices with `τ₀ ≠ τ₁`, then there exists a vector
`v : Qubit → ℂ` with `(star v ⬝ᵥ τ₀.mulVec v).re ≠ (star v ⬝ᵥ τ₁.mulVec v).re`. -/
private theorem exists_vec_separating_hermitian_qubit (τ₀ τ₁ : CMatrix Qubit Qubit)
    (h0 : τ₀.IsHermitian) (h1 : τ₁.IsHermitian) (hne : τ₀ ≠ τ₁) :
    ∃ v : Qubit → ℂ, (star v ⬝ᵥ τ₀.mulVec v).re ≠ (star v ⬝ᵥ τ₁.mulVec v).re := by
  let D := τ₀ - τ₁
  have hD : D.IsHermitian := h0.sub h1
  have hDne : D ≠ 0 := sub_ne_zero.mpr hne
  have h10_eq : D 1 0 = star (D 0 1) := by
    have hh := congrFun (congrFun hD.eq 1) 0
    simp only [Matrix.conjTranspose_apply] at hh
    exact hh.symm
  have hDiag_or_Off : (∃ i : Qubit, (D i i).re ≠ 0) ∨ D 0 1 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hDne
    ext i j
    fin_cases i <;> fin_cases j
    · change D 0 0 = 0
      have him : (D 0 0).im = 0 := by
        have hHerm := congrFun (congrFun hD.eq 0) 0
        simp only [Matrix.conjTranspose_apply] at hHerm
        have hi := congrArg Complex.im hHerm
        simp only [Complex.star_def, Complex.conj_im] at hi; linarith
      exact Complex.ext (by simp only [Complex.zero_re]; exact h.1 0)
        (by simp only [Complex.zero_im]; exact him)
    · change D 0 1 = 0; exact h.2
    · change D 1 0 = 0; rw [h10_eq, h.2, star_zero]
    · change D 1 1 = 0
      have him : (D 1 1).im = 0 := by
        have hHerm := congrFun (congrFun hD.eq 1) 1
        simp only [Matrix.conjTranspose_apply] at hHerm
        have hi := congrArg Complex.im hHerm
        simp only [Complex.star_def, Complex.conj_im] at hi; linarith
      exact Complex.ext (by simp only [Complex.zero_re]; exact h.1 1)
        (by simp only [Complex.zero_im]; exact him)
  have hQuadDiff : ∀ v : Qubit → ℂ,
      (star v ⬝ᵥ D.mulVec v).re = (star v ⬝ᵥ τ₀.mulVec v).re - (star v ⬝ᵥ τ₁.mulVec v).re := by
    intro v
    have hEq : star v ⬝ᵥ D.mulVec v = star v ⬝ᵥ τ₀.mulVec v - star v ⬝ᵥ τ₁.mulVec v := by
      simp only [D, Matrix.sub_mulVec, dotProduct_sub]
    rw [hEq, Complex.sub_re]
  rcases hDiag_or_Off with ⟨i, hi⟩ | h01
  · refine ⟨fun k => if k = i then 1 else 0, ?_⟩
    intro heq
    apply hi
    have hq := hQuadDiff (fun k => if k = i then 1 else 0)
    have hEval : star (fun k => if k = i then (1 : ℂ) else 0) ⬝ᵥ
        D.mulVec (fun k => if k = i then 1 else 0) = D i i := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      rw [Finset.sum_eq_single i]
      · simp only [ite_true, star_one, one_mul]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [hk]
        · intro h'; exact (h' (Finset.mem_univ i)).elim
      · intro k _ hk; simp [hk]
      · intro h'; exact (h' (Finset.mem_univ i)).elim
    rw [hEval] at hq
    linarith
  · -- Off-diagonal D 0 1 ≠ 0: test v_+ = (1, 1) and v_i = (1, I)
    by_cases hre0 : (D 0 0).re ≠ 0
    · refine ⟨fun k => if k = 0 then 1 else 0, ?_⟩
      intro heq
      apply hre0
      have hq := hQuadDiff (fun k => if k = 0 then 1 else 0)
      have hEval : star (fun k => if k = 0 then (1 : ℂ) else 0) ⬝ᵥ
          D.mulVec (fun k => if k = 0 then 1 else 0) = D 0 0 := by
        simp [dotProduct, Matrix.mulVec]
      rw [hEval] at hq; linarith
    · by_cases hre1 : (D 1 1).re ≠ 0
      · refine ⟨fun k => if k = 1 then 1 else 0, ?_⟩
        intro heq
        apply hre1
        have hq := hQuadDiff (fun k => if k = 1 then 1 else 0)
        have hEval : star (fun k => if k = 1 then (1 : ℂ) else 0) ⬝ᵥ
            D.mulVec (fun k => if k = 1 then 1 else 0) = D 1 1 := by
          simp [dotProduct, Matrix.mulVec]
        rw [hEval] at hq; linarith
      · push_neg at hre0 hre1
        by_cases hre01 : (D 0 1).re ≠ 0
        · refine ⟨fun _ => 1, ?_⟩
          intro heq
          apply hre01
          have hq := hQuadDiff (fun _ => 1)
          have hEval : (star (fun _ : Qubit => (1 : ℂ)) ⬝ᵥ D.mulVec (fun _ => 1)).re =
              (D 0 0).re + (D 1 1).re + 2 * (D 0 1).re := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_one, one_mul, mul_one,
              Fin.sum_univ_two, h10_eq, Complex.add_re, Complex.star_def, Complex.conj_re]
            ring
          rw [hEval, hre0, hre1] at hq; linarith
        · push_neg at hre01
          have him01 : (D 0 1).im ≠ 0 := fun him => h01 (Complex.ext hre01 him)
          refine ⟨fun k => if k = 0 then 1 else Complex.I, ?_⟩
          intro heq
          apply him01
          have hq := hQuadDiff (fun k => if k = 0 then 1 else Complex.I)
          have hEval : (star (fun k : Qubit => if k = 0 then 1 else Complex.I) ⬝ᵥ
              D.mulVec (fun k => if k = 0 then 1 else Complex.I)).re =
              (D 0 0).re + (D 1 1).re - 2 * (D 0 1).im := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, Fin.isValue,
              ite_true, Fin.reduceEq, ite_false, mul_one, h10_eq,
              Complex.star_def, Complex.conj_I, Complex.add_re, Complex.add_im,
              Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
              Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
              Complex.conj_re, Complex.conj_im]
            ring
          rw [hEval, hre0, hre1] at hq; linarith

/-- **Case `(C, NC)` Single-Sector Structure:** When site A is classical (`ω = ∑ a, (EA |a⟩⟨a| EAᴴ) ⊗ τ a`)
and site B is non-classical (`HasTwoNonCommutingInSpanA (swapPathMatrix ω)`), every single-bus circuit
whose prefixes annihilate traceless bus operators has the controlled-A / factored-B form! -/
theorem p7002_single_sector_C_NC {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ω : CMatrix Path Path)
    (EA : CMatrix Qubit Qubit) (hEA : EAᴴ * EA = 1 ∧ EA * EAᴴ = 1)
    (τ : Qubit → CMatrix Qubit Qubit) (hτ : ∀ a, (τ a).PosSemidef)
    (hω : ω = ∑ a : Qubit, (EA * diagProj2 a * EAᴴ) ⊗ₖ τ a)
    (hNCB : HasTwoNonCommutingInSpanA (swapPathMatrix ω))
    (sw : List (LocalLetterB B))
    (hUnit : ∀ l ∈ sw, l.isUnitary)
    (hAnn : ∀ k ≤ sw.length, ∀ X : CMatrix B B, Matrix.trace X = 0 →
      partialTraceRight (localCircuitB (sw.take k) * (ω ⊗ₖ X) * (localCircuitB (sw.take k))ᴴ) = 0) :
    ∃ (FA UB : CMatrix Qubit Qubit) (WA : Qubit → CMatrix B B),
      (FAᴴ * FA = 1 ∧ FA * FAᴴ = 1) ∧
      (UBᴴ * UB = 1 ∧ UB * UBᴴ = 1) ∧
      (∀ a, (WA a)ᴴ * WA a = 1 ∧ WA a * (WA a)ᴴ = 1) ∧
      localCircuitB sw = ∑ a : Qubit, ((FA * diagProj2 a * EAᴴ) ⊗ₖ UB) ⊗ₖ WA a := by
  -- First show τ 0 and τ 1 do NOT commute (otherwise all site-B blocks commute, contradicting hNCB)!
  have hτ_nc : τ 0 * τ 1 ≠ τ 1 * τ 0 := by
    intro hCommτ
    -- Every blockA (swapPathMatrix ω) a1 a2 is a linear combination of τ 0 and τ 1!
    have hBlk : ∀ a1 a2 : Qubit,
        blockA (swapPathMatrix ω) a1 a2 =
          (EA a1 0 * star (EA a2 0)) • τ 0 + (EA a1 1 * star (EA a2 1)) • τ 1 := by
      intro a1 a2; ext b1 b2
      simp only [blockA, swapPathMatrix, Matrix.submatrix_apply, Equiv.prodComm_apply,
        Prod.swap_prod_mk, hω, Matrix.kroneckerMap_apply, Matrix.add_apply,
        Fin.sum_univ_two, diagProj2, Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp
    obtain ⟨E₁, E₂, p₁, q₁, p₂, q₂, hE1, hE2, _, _, hpq1, _, _, hpq2, hIncomp,
      ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ := hNCB
    -- Any two elements of span{τ 0, τ 1} commute, so σ₁ * σ₂ = σ₂ * σ₁, contradicting hIncomp + hpq1 + hpq2!
    let σ₁ := (p₁ : ℂ) • (E₁ * diagProj2 0 * E₁ᴴ) + (q₁ : ℂ) • (E₁ * diagProj2 1 * E₁ᴴ)
    let σ₂ := (p₂ : ℂ) • (E₂ * diagProj2 0 * E₂ᴴ) + (q₂ : ℂ) • (E₂ * diagProj2 1 * E₂ᴴ)
    have hInSpanτ : ∀ c : Qubit → Qubit → ℂ, ∃ α β : ℂ,
        (∑ a1 : Qubit, ∑ a2 : Qubit, c a1 a2 • blockA (swapPathMatrix ω) a1 a2) =
          α • τ 0 + β • τ 1 := by
      intro c
      refine ⟨∑ a1 : Qubit, ∑ a2 : Qubit, c a1 a2 * (EA a1 0 * star (EA a2 0)),
              ∑ a1 : Qubit, ∑ a2 : Qubit, c a1 a2 * (EA a1 1 * star (EA a2 1)), ?_⟩
      ext b1 b2
      simp only [hBlk, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
        Fin.sum_univ_two]
      ring
    obtain ⟨α₁, β₁, h1⟩ := hInSpanτ c₁
    obtain ⟨α₂, β₂, h2⟩ := hInSpanτ c₂
    have hσComm : σ₁ * σ₂ = σ₂ * σ₁ := by
      have hs1 : σ₁ = α₁ • τ 0 + β₁ • τ 1 := hc₁.trans h1
      have hs2 : σ₂ = α₂ • τ 0 + β₂ • τ 1 := hc₂.trans h2
      rw [hs1, hs2]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hCommτ]
      rw [show α₁ * β₂ = β₂ * α₁ from mul_comm _ _, show β₁ * α₂ = α₂ * β₁ from mul_comm _ _,
        show α₁ * α₂ = α₂ * α₁ from mul_comm _ _, show β₁ * β₂ = β₂ * β₁ from mul_comm _ _]
      abel
    -- Conjugate σ₁ * σ₂ = σ₂ * σ₁ by E₁ᴴ on left and E₁ on right to contradict hIncomp!
    let C := E₁ᴴ * E₂
    let D₁ := Matrix.diagonal (fun i : Qubit => if i = 0 then (p₁ : ℂ) else (q₁ : ℂ))
    let D₂ := Matrix.diagonal (fun i : Qubit => if i = 0 then (p₂ : ℂ) else (q₂ : ℂ))
    have hD1 : E₁ᴴ * σ₁ * E₁ = D₁ := by
      have hdm : D₁ = (p₁ : ℂ) • diagProj2 0 + (q₁ : ℂ) • diagProj2 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [D₁, diagProj2]
      have hsp : σ₁ = E₁ * D₁ * E₁ᴴ := by
        rw [hdm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.smul_mul]
      rw [hsp]
      calc E₁ᴴ * (E₁ * D₁ * E₁ᴴ) * E₁ = (E₁ᴴ * E₁) * D₁ * (E₁ᴴ * E₁) := by simp only [Matrix.mul_assoc]
        _ = D₁ := by rw [hE1.1, Matrix.one_mul, Matrix.mul_one]
    have hD2 : E₁ᴴ * σ₂ * E₁ = C * D₂ * Cᴴ := by
      have hdm : D₂ = (p₂ : ℂ) • diagProj2 0 + (q₂ : ℂ) • diagProj2 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [D₂, diagProj2]
      have hsp : σ₂ = E₂ * D₂ * E₂ᴴ := by
        rw [hdm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.smul_mul]
      rw [hsp]
      dsimp only [C]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    have hCD : D₁ * (C * D₂ * Cᴴ) = (C * D₂ * Cᴴ) * D₁ := by
      rw [← hD1, ← hD2]
      calc E₁ᴴ * σ₁ * E₁ * (E₁ᴴ * σ₂ * E₁)
          = E₁ᴴ * σ₁ * (E₁ * E₁ᴴ) * σ₂ * E₁ := by simp only [Matrix.mul_assoc]
        _ = E₁ᴴ * (σ₁ * σ₂) * E₁ := by rw [hE1.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = E₁ᴴ * (σ₂ * σ₁) * E₁ := by rw [hσComm]
        _ = E₁ᴴ * σ₂ * (E₁ * E₁ᴴ) * σ₁ * E₁ := by rw [hE1.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = E₁ᴴ * σ₂ * E₁ * (E₁ᴴ * σ₁ * E₁) := by simp only [Matrix.mul_assoc]
    have h01 : (C * D₂ * Cᴴ) 0 1 = 0 := by
      have h := congrFun (congrFun hCD 0) 1
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, D₁, ite_true, Fin.reduceEq, ite_false] at h
      have hdiff : ((p₁ : ℂ) - (q₁ : ℂ)) * (C * D₂ * Cᴴ) 0 1 = 0 := by linear_combination h
      have hne : (p₁ : ℂ) - (q₁ : ℂ) ≠ 0 := sub_ne_zero.mpr (fun h' => hpq1 (Complex.ofReal_injective h'))
      exact (mul_eq_zero.mp hdiff).resolve_left hne
    have hCunit : C * Cᴴ = 1 := by
      dsimp only [C]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc E₁ᴴ * E₂ * (E₂ᴴ * E₁) = E₁ᴴ * (E₂ * E₂ᴴ) * E₁ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hE2.2, Matrix.mul_one, hE1.1]
    have hOrth := congrFun (congrFun hCunit 0) 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.reduceEq,
      ite_false, Fin.sum_univ_two] at hOrth
    have h01' : C 0 0 * (p₂ : ℂ) * star (C 1 0) + C 0 1 * (q₂ : ℂ) * star (C 1 1) = 0 := by
      simpa only [Matrix.mul_apply, Matrix.mul_diagonal, Matrix.diagonal_apply,
        Matrix.conjTranspose_apply, D₂, Fin.sum_univ_two, ite_true, Fin.reduceEq, ite_false,
        mul_zero, add_zero, zero_add] using h01
    have hProd0 : ((p₂ : ℂ) - (q₂ : ℂ)) * (C 0 0 * star (C 1 0)) = 0 := by
      linear_combination h01' - (q₂ : ℂ) * hOrth
    have hne2 : (p₂ : ℂ) - (q₂ : ℂ) ≠ 0 := sub_ne_zero.mpr (fun h' => hpq2 (Complex.ofReal_injective h'))
    have hC0010 : C 0 0 * star (C 1 0) = 0 := (mul_eq_zero.mp hProd0).resolve_left hne2
    rcases mul_eq_zero.mp hC0010 with h0 | h1
    · exact hIncomp 0 0 h0
    · exact hIncomp 1 0 (by simpa using congrArg star h1)
  have hτ_ne : τ 0 ≠ τ 1 := fun h => hτ_nc (by rw [h])
  obtain ⟨E₁, E₂, p₁, q₁, p₂, q₂, hE1, hE2, hp1, hq1, hpq1, hp2, hq2, hpq2, hIncomp, hτ0, hτ1⟩ :=
    incompatible_eigenbases_of_noncommuting_psd (τ 0) (τ 1) (hτ 0) (hτ 1) hτ_nc
  obtain ⟨vB, hvB⟩ := exists_vec_separating_hermitian_qubit (τ 0) (τ 1)
    (hτ 0).isHermitian (hτ 1).isHermitian hτ_ne
  induction sw using List.reverseRecOn with
  | nil =>
    refine ⟨EA, 1, fun _ => 1, hEA, ⟨by simp, by simp⟩, fun _ => ⟨by simp, by simp⟩, ?_⟩
    simp only [localCircuitB]
    have hSumA : (∑ a : Qubit, EA * diagProj2 a * EAᴴ) = 1 := by
      rw [Fin.sum_univ_two, ← Matrix.add_mul, ← Matrix.mul_add, diagProj2_sum, Matrix.mul_one, hEA.2]
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    have hA := congrFun (congrFun hSumA a1) a2
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq] at hA ⊢
    calc (if (a1 = a2 ∧ b1 = b2) ∧ m1 = m2 then (1 : ℂ) else 0)
        = (if a1 = a2 then (1 : ℂ) else 0) * (if b1 = b2 then 1 else 0) * (if m1 = m2 then 1 else 0) := by
          by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;> simp [ha, hb, hm]
      _ = (∑ a : Qubit, (EA * diagProj2 a * EAᴴ) a1 a2) *
            (if b1 = b2 then 1 else 0) * (if m1 = m2 then 1 else 0) := by rw [← hA]
      _ = ∑ a : Qubit, (EA * diagProj2 a * EAᴴ) a1 a2 *
            (if b1 = b2 then 1 else 0) * (if m1 = m2 then 1 else 0) := by
          rw [Finset.sum_mul, Finset.sum_mul]
  | append_singleton pre l ih =>
    have hUnit_pre : ∀ x ∈ pre, x.isUnitary := fun x hx => hUnit x (List.mem_append_left [l] hx)
    have hUnit_l : l.isUnitary := hUnit l (List.mem_append_right pre (List.mem_singleton_self l))
    have hAnn_pre : ∀ k ≤ pre.length, ∀ X : CMatrix B B, Matrix.trace X = 0 →
        partialTraceRight (localCircuitB (pre.take k) * (ω ⊗ₖ X) * (localCircuitB (pre.take k))ᴴ) = 0 := by
      intro k hk X hX
      have ht : (pre ++ [l]).take k = pre.take k := List.take_append_of_le_length hk
      rw [← ht]
      exact hAnn k (by simp; omega) X hX
    obtain ⟨FA, UB, WA, hFA, hUB, hWA, hPre⟩ := ih hUnit_pre hAnn_pre
    have hAnn_full : ∀ X : CMatrix B B, Matrix.trace X = 0 →
        partialTraceRight ((l.toMatrix * localCircuitB pre) * (ω ⊗ₖ X) *
          (l.toMatrix * localCircuitB pre)ᴴ) = 0 := by
      intro X hX
      have h := hAnn (pre ++ [l]).length le_rfl X hX
      rw [List.take_length, localCircuitB_append] at h
      simpa only [localCircuitB, Matrix.one_mul] using h
    -- Express localCircuitB pre * (ω ⊗ X) * (localCircuitB pre)ᴴ cleanly as sum over a : Qubit!
    have hPreState : ∀ X : CMatrix B B,
        localCircuitB pre * (ω ⊗ₖ X) * (localCircuitB pre)ᴴ =
          ∑ a : Qubit, ((FA * diagProj2 a * FAᴴ) ⊗ₖ (UB * τ a * UBᴴ)) ⊗ₖ (WA a * X * (WA a)ᴴ) := by
      intro X
      rw [hPre, hω, Matrix.conjTranspose_sum]
      have hωX : (∑ a : Qubit, (EA * diagProj2 a * EAᴴ) ⊗ₖ τ a) ⊗ₖ X =
          ∑ a : Qubit, ((EA * diagProj2 a * EAᴴ) ⊗ₖ τ a) ⊗ₖ X := by
        ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
      rw [hωX, Matrix.sum_mul]
      have hInner : ∀ a1 : Qubit,
          (((FA * diagProj2 a1 * EAᴴ) ⊗ₖ UB) ⊗ₖ WA a1) *
            (∑ a : Qubit, ((EA * diagProj2 a * EAᴴ) ⊗ₖ τ a) ⊗ₖ X) =
          (((FA * diagProj2 a1 * EAᴴ) ⊗ₖ (UB * τ a1)) ⊗ₖ (WA a1 * X)) := by
        intro a1
        rw [Matrix.mul_sum, Finset.sum_eq_single a1]
        · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          congr 1; congr 1
          calc FA * diagProj2 a1 * EAᴴ * (EA * diagProj2 a1 * EAᴴ)
              = FA * diagProj2 a1 * (EAᴴ * EA) * diagProj2 a1 * EAᴴ := by simp only [Matrix.mul_assoc]
            _ = FA * (diagProj2 a1 * diagProj2 a1) * EAᴴ := by rw [hEA.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = FA * diagProj2 a1 * EAᴴ := by
              have hid : diagProj2 a1 * diagProj2 a1 = diagProj2 a1 := by
                ext i j; fin_cases a1 <;> fin_cases i <;> fin_cases j <;>
                  simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two]
              rw [hid]
        · intro a _ ha
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          have h0 : FA * diagProj2 a1 * EAᴴ * (EA * diagProj2 a * EAᴴ) = 0 := by
            calc FA * diagProj2 a1 * EAᴴ * (EA * diagProj2 a * EAᴴ)
                = FA * (diagProj2 a1 * (EAᴴ * EA) * diagProj2 a) * EAᴴ := by simp only [Matrix.mul_assoc]
              _ = FA * (diagProj2 a1 * diagProj2 a) * EAᴴ := by rw [hEA.1, Matrix.mul_one]
              _ = 0 := by
                have hzz : diagProj2 a1 * diagProj2 a = 0 := by
                  ext i j; fin_cases a1 <;> fin_cases a <;> first | exact (ha rfl).elim |
                    (fin_cases i <;> fin_cases j <;> simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two])
                rw [hzz, Matrix.mul_zero, Matrix.zero_mul]
          rw [h0, Matrix.zero_kronecker, Matrix.zero_kronecker]
        · intro h; exact (h (Finset.mem_univ a1)).elim
      simp_rw [hInner, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Matrix.mul_sum, Finset.sum_eq_single a1]
      · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        congr 1; congr 1
        · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            (diagProj2_herm a1).eq]
          calc FA * diagProj2 a1 * EAᴴ * (EA * (diagProj2 a1 * FAᴴ))
              = FA * diagProj2 a1 * (EAᴴ * EA) * diagProj2 a1 * FAᴴ := by simp only [Matrix.mul_assoc]
            _ = FA * (diagProj2 a1 * diagProj2 a1) * FAᴴ := by rw [hEA.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = FA * diagProj2 a1 * FAᴴ := by
              have hid : diagProj2 a1 * diagProj2 a1 = diagProj2 a1 := by
                ext i j; fin_cases a1 <;> fin_cases i <;> fin_cases j <;>
                  simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two]
              rw [hid]
      · intro a2 _ ha2
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        have h0 : FA * diagProj2 a1 * EAᴴ * (FA * diagProj2 a2 * EAᴴ)ᴴ = 0 := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            (diagProj2_herm a2).eq]
          calc FA * diagProj2 a1 * EAᴴ * (EA * (diagProj2 a2 * FAᴴ))
              = FA * (diagProj2 a1 * (EAᴴ * EA) * diagProj2 a2) * FAᴴ := by simp only [Matrix.mul_assoc]
            _ = FA * (diagProj2 a1 * diagProj2 a2) * FAᴴ := by rw [hEA.1, Matrix.mul_one]
            _ = 0 := by
              have hzz : diagProj2 a1 * diagProj2 a2 = 0 := by
                ext i j; fin_cases a1 <;> fin_cases a2 <;> first | exact (ha2 rfl).elim |
                  (fin_cases i <;> fin_cases j <;> simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two])
              rw [hzz, Matrix.mul_zero, Matrix.zero_mul]
        rw [h0, Matrix.zero_kronecker, Matrix.zero_kronecker]
      · intro h; exact (h (Finset.mem_univ a1)).elim
    cases l with
    | siteA U =>
      let U_eff : CMatrix (Qubit × B) (Qubit × B) := U * (FA ⊗ₖ (1 : CMatrix B B))
      have hU_eff : U_effᴴ * U_eff = 1 ∧ U_eff * U_effᴴ = 1 := by
        have h1 : U_effᴴ * U_eff = 1 := by
          dsimp only [U_eff]
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
          calc (FAᴴ ⊗ₖ (1 : CMatrix B B)) * Uᴴ * (U * (FA ⊗ₖ 1))
              = (FAᴴ ⊗ₖ 1) * (Uᴴ * U) * (FA ⊗ₖ 1) := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hUnit_l.1, Matrix.mul_one, ← Matrix.mul_kronecker_mul, hFA.1, Matrix.one_mul, Matrix.one_kronecker_one]
        exact ⟨h1, mul_eq_one_comm.mp h1⟩
      let q0 : ℝ := (star vB ⬝ᵥ (τ 0).mulVec vB).re
      let q1 : ℝ := (star vB ⬝ᵥ (τ 1).mulVec vB).re
      have hq0_nn : 0 ≤ q0 := (Complex.nonneg_iff.mp ((hτ 0).dotProduct_mulVec_nonneg vB)).1
      have hq1_nn : 0 ≤ q1 := (Complex.nonneg_iff.mp ((hτ 1).dotProduct_mulVec_nonneg vB)).1
      have hq0_eq : (q0 : ℂ) = star vB ⬝ᵥ (τ 0).mulVec vB := by
        have him := (Complex.nonneg_iff.mp ((hτ 0).dotProduct_mulVec_nonneg vB)).2
        exact Complex.ext rfl him
      have hq1_eq : (q1 : ℂ) = star vB ⬝ᵥ (τ 1).mulVec vB := by
        have him := (Complex.nonneg_iff.mp ((hτ 1).dotProduct_mulVec_nonneg vB)).2
        exact Complex.ext rfl him
      have hAnnA : ∀ X : CMatrix B B, Matrix.trace X = 0 →
          partialTraceRight (U_eff *
            ((q0 : ℂ) • (((1 : CMatrix Qubit Qubit) * diagProj2 0 * (1 : CMatrix Qubit Qubit)ᴴ) ⊗ₖ (WA 0 * X * (WA 0)ᴴ)) +
             (q1 : ℂ) • (((1 : CMatrix Qubit Qubit) * diagProj2 1 * (1 : CMatrix Qubit Qubit)ᴴ) ⊗ₖ (WA 1 * X * (WA 1)ᴴ))) *
            U_effᴴ) = 0 := by
        intro X hX
        have hZ : partialTraceRight (localLiftA U *
            (∑ a : Qubit, ((FA * diagProj2 a * FAᴴ) ⊗ₖ (UB * τ a * UBᴴ)) ⊗ₖ (WA a * X * (WA a)ᴴ)) *
            (localLiftA U)ᴴ) = 0 := by
          rw [← hPreState X]
          have h := hAnn_full X hX
          simpa only [LocalLetterB.toMatrix, Matrix.conjTranspose_mul, Matrix.mul_assoc] using h
        -- Evaluate quadratic form of UB *ᵥ vB on site B of hZ!
        let wB : Qubit → ℂ := UB.mulVec vB
        have hQuad : ∀ a1 a2 : Qubit,
            ∑ b1 : Qubit, ∑ b2 : Qubit, star (wB b1) * wB b2 *
              partialTraceRight (localLiftA U *
                (∑ a : Qubit, ((FA * diagProj2 a * FAᴴ) ⊗ₖ (UB * τ a * UBᴴ)) ⊗ₖ (WA a * X * (WA a)ᴴ)) *
                (localLiftA U)ᴴ) (a1, b1) (a2, b2) = 0 := by
          intro a1 a2
          apply Finset.sum_eq_zero; intro b1 _
          apply Finset.sum_eq_zero; intro b2 _
          have hz := congrFun (congrFun hZ (a1, b1)) (a2, b2)
          simp only [Matrix.zero_apply] at hz
          rw [hz, mul_zero]
        have hEvalA : ∀ a1 a2 : Qubit,
            ∑ b1 : Qubit, ∑ b2 : Qubit, star (wB b1) * wB b2 *
              partialTraceRight (localLiftA U *
                (∑ a : Qubit, ((FA * diagProj2 a * FAᴴ) ⊗ₖ (UB * τ a * UBᴴ)) ⊗ₖ (WA a * X * (WA a)ᴴ)) *
                (localLiftA U)ᴴ) (a1, b1) (a2, b2) =
            partialTraceRight (U_eff *
              ((q0 : ℂ) • (diagProj2 0 ⊗ₖ (WA 0 * X * (WA 0)ᴴ)) +
               (q1 : ℂ) • (diagProj2 1 ⊗ₖ (WA 1 * X * (WA 1)ᴴ))) * U_effᴴ) a1 a2 := by
          intro a1 a2
          have hSplitPT : ∀ b1 b2 : Qubit,
              partialTraceRight (localLiftA U *
                (∑ a : Qubit, ((FA * diagProj2 a * FAᴴ) ⊗ₖ (UB * τ a * UBᴴ)) ⊗ₖ (WA a * X * (WA a)ᴴ)) *
                (localLiftA U)ᴴ) (a1, b1) (a2, b2) =
              ∑ a : Qubit, (UB * τ a * UBᴴ) b1 b2 *
                partialTraceRight (U_eff * (diagProj2 a ⊗ₖ (WA a * X * (WA a)ᴴ)) * U_effᴴ) a1 a2 := by
            intro b1 b2
            rw [Matrix.mul_sum, Matrix.sum_mul]
            simp only [partialTraceRight, Matrix.sum_apply]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hBlk := congrFun (congrFun
              (blockA_partialTraceRight_localLiftA U ((FA * diagProj2 a * FAᴴ) ⊗ₖ (UB * τ a * UBᴴ))
                (WA a * X * (WA a)ᴴ) b1 b2) a1) a2
            simp only [blockA, partialTraceRight] at hBlk
            rw [hBlk]
            have hBlkEq : blockA ((FA * diagProj2 a * FAᴴ) ⊗ₖ (UB * τ a * UBᴴ)) b1 b2 =
                (UB * τ a * UBᴴ) b1 b2 • (FA * diagProj2 a * FAᴴ) := by
              ext i j; simp [blockA, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
            rw [hBlkEq]
            have hUEq : U * (((UB * τ a * UBᴴ) b1 b2 • (FA * diagProj2 a * FAᴴ)) ⊗ₖ (WA a * X * (WA a)ᴴ)) * Uᴴ =
                (UB * τ a * UBᴴ) b1 b2 • (U_eff * (diagProj2 a ⊗ₖ (WA a * X * (WA a)ᴴ)) * U_effᴴ) := by
              dsimp only [U_eff]
              rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]
              congr 1
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
              calc U * ((FA * diagProj2 a * FAᴴ) ⊗ₖ (WA a * X * (WA a)ᴴ)) * Uᴴ
                  = U * ((FA ⊗ₖ (1 : CMatrix B B)) * (diagProj2 a ⊗ₖ (WA a * X * (WA a)ᴴ)) *
                      (FAᴴ ⊗ₖ (1 : CMatrix B B))) * Uᴴ := by
                    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
                _ = _ := by simp only [Matrix.mul_assoc]
            rw [hUEq]
            simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          simp_rw [hSplitPT]
          have hScalar : ∀ a : Qubit,
              ∑ b1 : Qubit, ∑ b2 : Qubit, star (wB b1) * wB b2 * (UB * τ a * UBᴴ) b1 b2 =
              star vB ⬝ᵥ (τ a).mulVec vB := by
            intro a
            have h1 : ∑ b1 : Qubit, ∑ b2 : Qubit, star (wB b1) * wB b2 * (UB * τ a * UBᴴ) b1 b2 =
                star wB ⬝ᵥ (UB * τ a * UBᴴ).mulVec wB := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring
            rw [h1]
            dsimp only [wB]
            calc star (UB.mulVec vB) ⬝ᵥ (UB * τ a * UBᴴ).mulVec (UB.mulVec vB)
                = star (UB.mulVec vB) ⬝ᵥ (UB * τ a * (UBᴴ * UB)).mulVec vB := by
                    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
              _ = star (UB.mulVec vB) ⬝ᵥ (UB * τ a).mulVec vB := by
                    rw [hUB.1, Matrix.mul_one]
              _ = star vB ⬝ᵥ (UBᴴ * (UB * τ a)).mulVec vB := by
                    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
              _ = star vB ⬝ᵥ (τ a).mulVec vB := by
                    rw [← Matrix.mul_assoc, hUB.1, Matrix.one_mul]
          have hSwapSum :
              ∑ b1 : Qubit, ∑ b2 : Qubit, star (wB b1) * wB b2 *
                ∑ a : Qubit, (UB * τ a * UBᴴ) b1 b2 *
                  partialTraceRight (U_eff * (diagProj2 a ⊗ₖ (WA a * X * (WA a)ᴴ)) * U_effᴴ) a1 a2 =
              ∑ a : Qubit, (∑ b1 : Qubit, ∑ b2 : Qubit, star (wB b1) * wB b2 * (UB * τ a * UBᴴ) b1 b2) *
                partialTraceRight (U_eff * (diagProj2 a ⊗ₖ (WA a * X * (WA a)ᴴ)) * U_effᴴ) a1 a2 := by
            simp_rw [Finset.mul_sum]
            trans ∑ a : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit,
                star (wB b1) * wB b2 * ((UB * τ a * UBᴴ) b1 b2 *
                  partialTraceRight (U_eff * (diagProj2 a ⊗ₖ (WA a * X * (WA a)ᴴ)) * U_effᴴ) a1 a2)
            · trans ∑ b1 : Qubit, ∑ a : Qubit, ∑ b2 : Qubit,
                  star (wB b1) * wB b2 * ((UB * τ a * UBᴴ) b1 b2 *
                    partialTraceRight (U_eff * (diagProj2 a ⊗ₖ (WA a * X * (WA a)ᴴ)) * U_effᴴ) a1 a2)
              · refine Finset.sum_congr rfl fun b1 _ => Finset.sum_comm
              · exact Finset.sum_comm
            · refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun b1 _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun b2 _ => by ring
          rw [hSwapSum]
          simp_rw [hScalar]
          rw [Fin.sum_univ_two, ← hq0_eq, ← hq1_eq]
          simp only [partialTraceRight, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            Finset.sum_add_distrib, Finset.mul_sum]
        ext a1 a2
        simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.zero_apply]
        rw [← hEvalA a1 a2, hQuad a1 a2]
      obtain ⟨FA', W0, W1, hFA', hW0, hW1, hU_ctrl⟩ :=
        p7002_controlled_gate_of_traceless_annihilation U_eff hU_eff.1 hU_eff.2
          1 (by simp) (by simp) q0 q1 hq0_nn hq1_nn hvB
          (WA 0) (WA 1) (hWA 0).2 (hWA 0).1 (hWA 1).2 (hWA 1).1 hAnnA
      let Wnew : Qubit → CMatrix B B := fun a => if a = 0 then W0 * WA 0 else W1 * WA 1
      refine ⟨FA', UB, Wnew, hFA', hUB, ?_, ?_⟩
      · intro a; fin_cases a
        · have h1 : (W0 * WA 0)ᴴ * (W0 * WA 0) = 1 := by
            rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W0ᴴ, hW0.1,
              Matrix.one_mul, (hWA 0).1]
          exact ⟨h1, mul_eq_one_comm.mp h1⟩
        · have h1 : (W1 * WA 1)ᴴ * (W1 * WA 1) = 1 := by
            rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W1ᴴ, hW1.1,
              Matrix.one_mul, (hWA 1).1]
          exact ⟨h1, mul_eq_one_comm.mp h1⟩
      · rw [localCircuitB_append, hPre]
        simp only [localCircuitB, Matrix.one_mul, LocalLetterB.toMatrix, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hU_eq : U = (FA' ⊗ₖ (1 : CMatrix B B)) * (diagProj2 0 ⊗ₖ W0 + diagProj2 1 ⊗ₖ W1) *
            (FAᴴ ⊗ₖ (1 : CMatrix B B)) := by
          have h1 := congrArg (fun M => M * (FAᴴ ⊗ₖ (1 : CMatrix B B))) hU_ctrl
          dsimp only [U_eff] at h1
          rw [Matrix.conjTranspose_one, Matrix.one_kronecker_one, Matrix.mul_one] at h1
          calc U = U * ((FA ⊗ₖ (1 : CMatrix B B)) * (FAᴴ ⊗ₖ (1 : CMatrix B B))) := by
                rw [← Matrix.mul_kronecker_mul, hFA.2, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]
            _ = _ := by simpa only [Matrix.mul_assoc] using h1
        rw [hU_eq]
        have hL_sum : localLiftA ((FA' ⊗ₖ (1 : CMatrix B B)) * (diagProj2 0 ⊗ₖ W0 + diagProj2 1 ⊗ₖ W1) *
            (FAᴴ ⊗ₖ (1 : CMatrix B B))) =
            ((FA' * diagProj2 0 * FAᴴ) ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ W0 +
            ((FA' * diagProj2 1 * FAᴴ) ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ W1 := by
          rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
            Matrix.mul_one, Matrix.mul_one]
          ext ⟨⟨i1, j1⟩, m1⟩ ⟨⟨i2, j2⟩, m2⟩
          simp only [localLiftA_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
          ring
        rw [hL_sum, Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        have hqa : a = 0 ∨ a = 1 := by fin_cases a <;> simp
        rcases hqa with rfl | rfl
        · have h00 : FA' * diagProj2 0 * FAᴴ * (FA * diagProj2 0 * EAᴴ) = FA' * diagProj2 0 * EAᴴ := by
            calc FA' * diagProj2 0 * FAᴴ * (FA * diagProj2 0 * EAᴴ)
                = FA' * diagProj2 0 * (FAᴴ * FA) * diagProj2 0 * EAᴴ := by simp only [Matrix.mul_assoc]
              _ = FA' * (diagProj2 0 * diagProj2 0) * EAᴴ := by rw [hFA.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = FA' * diagProj2 0 * EAᴴ := by
                have : diagProj2 0 * diagProj2 0 = diagProj2 0 := by
                  ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two]
                rw [this]
          have h10 : FA' * diagProj2 1 * FAᴴ * (FA * diagProj2 0 * EAᴴ) = 0 := by
            calc FA' * diagProj2 1 * FAᴴ * (FA * diagProj2 0 * EAᴴ)
                = FA' * (diagProj2 1 * (FAᴴ * FA) * diagProj2 0) * EAᴴ := by simp only [Matrix.mul_assoc]
              _ = FA' * (diagProj2 1 * diagProj2 0) * EAᴴ := by rw [hFA.1, Matrix.mul_one]
              _ = 0 := by
                have : diagProj2 1 * diagProj2 0 = 0 := by
                  ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two]
                rw [this, Matrix.mul_zero, Matrix.zero_mul]
          rw [h00, h10, Matrix.zero_kronecker, Matrix.zero_kronecker, add_zero]
          rfl
        · have h11 : FA' * diagProj2 1 * FAᴴ * (FA * diagProj2 1 * EAᴴ) = FA' * diagProj2 1 * EAᴴ := by
            calc FA' * diagProj2 1 * FAᴴ * (FA * diagProj2 1 * EAᴴ)
                = FA' * diagProj2 1 * (FAᴴ * FA) * diagProj2 1 * EAᴴ := by simp only [Matrix.mul_assoc]
              _ = FA' * (diagProj2 1 * diagProj2 1) * EAᴴ := by rw [hFA.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = FA' * diagProj2 1 * EAᴴ := by
                have : diagProj2 1 * diagProj2 1 = diagProj2 1 := by
                  ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two]
                rw [this]
          have h01 : FA' * diagProj2 0 * FAᴴ * (FA * diagProj2 1 * EAᴴ) = 0 := by
            calc FA' * diagProj2 0 * FAᴴ * (FA * diagProj2 1 * EAᴴ)
                = FA' * (diagProj2 0 * (FAᴴ * FA) * diagProj2 1) * EAᴴ := by simp only [Matrix.mul_assoc]
              _ = FA' * (diagProj2 0 * diagProj2 1) * EAᴴ := by rw [hFA.1, Matrix.mul_one]
              _ = 0 := by
                have : diagProj2 0 * diagProj2 1 = 0 := by
                  ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two]
                rw [this, Matrix.mul_zero, Matrix.zero_mul]
          rw [h11, h01, Matrix.zero_kronecker, Matrix.zero_kronecker, zero_add]
          rfl
    | siteB U =>
      let U_eff : CMatrix (Qubit × B) (Qubit × B) := U * (UB ⊗ₖ (1 : CMatrix B B))
      have hU_eff : U_effᴴ * U_eff = 1 ∧ U_eff * U_effᴴ = 1 := by
        have h1 : U_effᴴ * U_eff = 1 := by
          dsimp only [U_eff]
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
          calc (UBᴴ ⊗ₖ (1 : CMatrix B B)) * Uᴴ * (U * (UB ⊗ₖ 1))
              = (UBᴴ ⊗ₖ 1) * (Uᴴ * U) * (UB ⊗ₖ 1) := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hUnit_l.1, Matrix.mul_one, ← Matrix.mul_kronecker_mul, hUB.1, Matrix.one_mul, Matrix.one_kronecker_one]
        exact ⟨h1, mul_eq_one_comm.mp h1⟩
      -- For each a ∈ {0, 1}, isolating the (a, a) block on site A in basis FA gives annihilation of τ a!
      have hAnnB : ∀ a : Qubit, ∀ X : CMatrix B B, Matrix.trace X = 0 →
          partialTraceRight (U_eff * (τ a ⊗ₖ (WA a * X * (WA a)ᴴ)) * U_effᴴ) = 0 := by
        intro a X hX
        have hZ : partialTraceRight (localLiftB U *
            (∑ k : Qubit, ((FA * diagProj2 k * FAᴴ) ⊗ₖ (UB * τ k * UBᴴ)) ⊗ₖ (WA k * X * (WA k)ᴴ)) *
            (localLiftB U)ᴴ) = 0 := by
          rw [← hPreState X]
          have h := hAnn_full X hX
          simpa only [LocalLetterB.toMatrix, Matrix.conjTranspose_mul, Matrix.mul_assoc] using h
        -- Conjugate hZ on site A by FAᴴ on the left and FA on the right, then take the (a, a) block!
        have hConjZ : ((FAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) *
            partialTraceRight (localLiftB U *
              (∑ k : Qubit, ((FA * diagProj2 k * FAᴴ) ⊗ₖ (UB * τ k * UBᴴ)) ⊗ₖ (WA k * X * (WA k)ᴴ)) *
              (localLiftB U)ᴴ) *
            (FA ⊗ₖ (1 : CMatrix Qubit Qubit))) = 0 := by
          rw [hZ, Matrix.mul_zero, Matrix.zero_mul]
        have hCommB : ∀ k : Qubit,
            ((FAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix B B)) *
              (localLiftB U * (((FA * diagProj2 k * FAᴴ) ⊗ₖ (UB * τ k * UBᴴ)) ⊗ₖ (WA k * X * (WA k)ᴴ)) *
                (localLiftB U)ᴴ) *
              ((FA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix B B)) =
            localLiftB U_eff * ((diagProj2 k ⊗ₖ τ k) ⊗ₖ (WA k * X * (WA k)ᴴ)) * (localLiftB U_eff)ᴴ := by
          intro k
          have hSwapFA := localLiftB_comm_siteA U FAᴴ
          have hSwapFA2 : (localLiftB U)ᴴ * ((FA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix B B)) =
              ((FA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix B B)) * (localLiftB U)ᴴ := by
            have := congrArg Matrix.conjTranspose hSwapFA
            simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
              Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose] using this
          calc ((FAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix B B)) *
                (localLiftB U * (((FA * diagProj2 k * FAᴴ) ⊗ₖ (UB * τ k * UBᴴ)) ⊗ₖ (WA k * X * (WA k)ᴴ)) *
                  (localLiftB U)ᴴ) *
                ((FA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix B B))
              = localLiftB U *
                  (((FAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix B B)) *
                    (((FA * diagProj2 k * FAᴴ) ⊗ₖ (UB * τ k * UBᴴ)) ⊗ₖ (WA k * X * (WA k)ᴴ)) *
                    ((FA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix B B))) *
                  (localLiftB U)ᴴ := by
                    simp only [Matrix.mul_assoc]
                    rw [← Matrix.mul_assoc ((FAᴴ ⊗ₖ 1) ⊗ₖ 1), hSwapFA]
                    simp only [Matrix.mul_assoc, hSwapFA2]
            _ = localLiftB U * ((diagProj2 k ⊗ₖ (UB * τ k * UBᴴ)) ⊗ₖ (WA k * X * (WA k)ᴴ)) *
                  (localLiftB U)ᴴ := by
                    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
                      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
                    simp only [Matrix.one_mul, Matrix.mul_one]
                    have hFAk : FAᴴ * (FA * diagProj2 k * FAᴴ) * FA = diagProj2 k := by
                      calc FAᴴ * (FA * diagProj2 k * FAᴴ) * FA
                          = (FAᴴ * FA) * diagProj2 k * (FAᴴ * FA) := by simp only [Matrix.mul_assoc]
                        _ = diagProj2 k := by rw [hFA.1, Matrix.one_mul, Matrix.mul_one]
                    rw [hFAk]
            _ = localLiftB U_eff * ((diagProj2 k ⊗ₖ τ k) ⊗ₖ (WA k * X * (WA k)ᴴ)) * (localLiftB U_eff)ᴴ := by
                    have hMid : (diagProj2 k ⊗ₖ (UB * τ k * UBᴴ)) ⊗ₖ (WA k * X * (WA k)ᴴ) =
                        localLiftB (UB ⊗ₖ (1 : CMatrix B B)) * ((diagProj2 k ⊗ₖ τ k) ⊗ₖ (WA k * X * (WA k)ᴴ)) *
                          (localLiftB (UB ⊗ₖ (1 : CMatrix B B)))ᴴ := by
                      rw [localLiftB_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker]
                      simp only [Matrix.conjTranspose_one]
                      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
                        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
                      simp only [Matrix.one_mul, Matrix.mul_one]
                    rw [hMid]
                    calc localLiftB U *
                          (localLiftB (UB ⊗ₖ (1 : CMatrix B B)) *
                            ((diagProj2 k ⊗ₖ τ k) ⊗ₖ (WA k * X * (WA k)ᴴ)) *
                            (localLiftB (UB ⊗ₖ (1 : CMatrix B B)))ᴴ) *
                          (localLiftB U)ᴴ
                        = (localLiftB U * localLiftB (UB ⊗ₖ (1 : CMatrix B B))) *
                            ((diagProj2 k ⊗ₖ τ k) ⊗ₖ (WA k * X * (WA k)ᴴ)) *
                            (localLiftB U * localLiftB (UB ⊗ₖ (1 : CMatrix B B)))ᴴ := by
                              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
                      _ = _ := by rw [localLiftB_mul]
        rw [← partialTraceRight_conj_left, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul] at hConjZ
        simp_rw [hCommB] at hConjZ
        ext b1 b2
        have hent := congrFun (congrFun hConjZ (a, b1)) (a, b2)
        simp only [partialTraceRight, Matrix.sum_apply, Matrix.zero_apply] at hent ⊢
        rw [← hent, Finset.sum_comm]
        symm
        rw [Finset.sum_eq_single a]
        · -- Now evaluate blockA of swapped localLiftB!
          have hSwap : partialTraceRight (localLiftB U_eff *
              ((diagProj2 a ⊗ₖ τ a) ⊗ₖ (WA a * X * (WA a)ᴴ)) * (localLiftB U_eff)ᴴ) (a, b1) (a, b2) =
              partialTraceRight (U_eff * (τ a ⊗ₖ (WA a * X * (WA a)ᴴ)) * U_effᴴ) b1 b2 := by
            have hBlk := congrFun (congrFun
              (blockA_partialTraceRight_localLiftA U_eff (τ a ⊗ₖ diagProj2 a) (WA a * X * (WA a)ᴴ) a a) b1) b2
            have hBlkEq : blockA (τ a ⊗ₖ diagProj2 a) a a = τ a := by
              ext i j; simp [blockA, Matrix.kroneckerMap_apply, diagProj2]
            rw [hBlkEq] at hBlk
            rw [← hBlk]
            let Y := WA a * X * (WA a)ᴴ
            change partialTraceRight (localLiftB U_eff * ((diagProj2 a ⊗ₖ τ a) ⊗ₖ Y) * (localLiftB U_eff)ᴴ) (a, b1) (a, b2) =
              blockA (partialTraceRight (localLiftA U_eff * ((τ a ⊗ₖ diagProj2 a) ⊗ₖ Y) * (localLiftA U_eff)ᴴ)) a a b1 b2
            simp only [blockA, partialTraceRight, Matrix.mul_apply,
              Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp_rw [Fintype.sum_prod_type]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun m2 _ => ?_
            simp only [localLiftA_apply, localLiftB_apply]
            have hInnerSum :
                ∑ i1 : Qubit, ∑ j1 : Qubit, ∑ m1 : B,
                  ((if a = i1 then (1 : ℂ) else 0) * U_eff (b1, m) (j1, m1)) *
                    (diagProj2 a i1 i2 * τ a j1 j2 * Y m1 m2) =
                ∑ j1 : Qubit, ∑ i1 : Qubit, ∑ m1 : B,
                  ((if a = i1 then (1 : ℂ) else 0) * U_eff (b1, m) (j1, m1)) *
                    (τ a j1 j2 * diagProj2 a i1 i2 * Y m1 m2) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun i1 _ =>
                Finset.sum_congr rfl fun m1 _ => by ring
            rw [hInnerSum]
          simpa only [partialTraceRight] using hSwap
        · intro k _ hk
          let Y := WA k * X * (WA k)ᴴ
          change ∑ m : B, (localLiftB U_eff * ((diagProj2 k ⊗ₖ τ k) ⊗ₖ Y) * (localLiftB U_eff)ᴴ) ((a, b1), m) ((a, b2), m) = 0
          apply Finset.sum_eq_zero; intro m _
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
          apply Finset.sum_eq_zero; rintro ⟨⟨i2, j2⟩, m2⟩ _
          have h0 : ∑ x : Whole B, localLiftB U_eff ((a, b1), m) x *
              (diagProj2 k x.1.1 i2 * τ k x.1.2 j2 * Y x.2 m2) = 0 := by
            apply Finset.sum_eq_zero; rintro ⟨⟨i1, j1⟩, m1⟩ _
            rw [localLiftB_apply]
            by_cases h1 : a = i1
            · subst h1
              have hd0 : diagProj2 k a i2 = 0 := by simp [diagProj2, hk]
              rw [hd0, zero_mul, zero_mul, mul_zero]
            · simp [h1]
          rw [h0, zero_mul]
        · intro h; exact (h (Finset.mem_univ a)).elim
      -- Now apply p7002_controlled_gate_of_traceless_annihilation to τ 0 (basis E₁) and τ 1 (basis E₂)!
      have hAnnB0 : ∀ X : CMatrix B B, Matrix.trace X = 0 →
          partialTraceRight (U_eff *
            ((p₁ : ℂ) • ((E₁ * diagProj2 0 * E₁ᴴ) ⊗ₖ (WA 0 * X * (WA 0)ᴴ)) +
             (q₁ : ℂ) • ((E₁ * diagProj2 1 * E₁ᴴ) ⊗ₖ (WA 0 * X * (WA 0)ᴴ))) * U_effᴴ) = 0 := by
        intro X hX
        have hEq : (p₁ : ℂ) • ((E₁ * diagProj2 0 * E₁ᴴ) ⊗ₖ (WA 0 * X * (WA 0)ᴴ)) +
            (q₁ : ℂ) • ((E₁ * diagProj2 1 * E₁ᴴ) ⊗ₖ (WA 0 * X * (WA 0)ᴴ)) =
            τ 0 ⊗ₖ (WA 0 * X * (WA 0)ᴴ) := by
          rw [hτ0]
          ext ⟨i, r⟩ ⟨j, s⟩; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]; ring
        rw [hEq]; exact hAnnB 0 X hX
      have hAnnB1 : ∀ X : CMatrix B B, Matrix.trace X = 0 →
          partialTraceRight (U_eff *
            ((p₂ : ℂ) • ((E₂ * diagProj2 0 * E₂ᴴ) ⊗ₖ (WA 1 * X * (WA 1)ᴴ)) +
             (q₂ : ℂ) • ((E₂ * diagProj2 1 * E₂ᴴ) ⊗ₖ (WA 1 * X * (WA 1)ᴴ))) * U_effᴴ) = 0 := by
        intro X hX
        have hEq : (p₂ : ℂ) • ((E₂ * diagProj2 0 * E₂ᴴ) ⊗ₖ (WA 1 * X * (WA 1)ᴴ)) +
            (q₂ : ℂ) • ((E₂ * diagProj2 1 * E₂ᴴ) ⊗ₖ (WA 1 * X * (WA 1)ᴴ)) =
            τ 1 ⊗ₖ (WA 1 * X * (WA 1)ᴴ) := by
          rw [hτ1]
          ext ⟨i, r⟩ ⟨j, s⟩; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]; ring
        rw [hEq]; exact hAnnB 1 X hX
      obtain ⟨F₁, W₁₀, W₁₁, hF1, _, _, hCtrl1⟩ :=
        p7002_controlled_gate_of_traceless_annihilation U_eff hU_eff.1 hU_eff.2 E₁ hE1.1 hE1.2
          p₁ q₁ hp1 hq1 hpq1 (WA 0) (WA 0) (hWA 0).2 (hWA 0).1 (hWA 0).2 (hWA 0).1 hAnnB0
      obtain ⟨F₂, W₂₀, W₂₁, hF2, hW20, _, hCtrl2⟩ :=
        p7002_controlled_gate_of_traceless_annihilation U_eff hU_eff.1 hU_eff.2 E₂ hE2.1 hE2.2
          p₂ q₂ hp2 hq2 hpq2 (WA 1) (WA 1) (hWA 1).2 (hWA 1).1 (hWA 1).2 (hWA 1).1 hAnnB1
      obtain ⟨UB', W', hUB', hW', hFact⟩ :=
        unitary_factors_of_two_incompatible_bases U_eff hU_eff.1 hU_eff.2 E₁ F₁ E₂ F₂
          hE1 hF1 hE2 hF2 W₁₀ W₁₁ W₂₀ W₂₁ hW20 hIncomp hCtrl1 hCtrl2
      refine ⟨FA, UB', fun a => W' * WA a, hFA, hUB', ?_, ?_⟩
      · intro a
        have h1 : (W' * WA a)ᴴ * (W' * WA a) = 1 := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W'ᴴ, hW'.1,
            Matrix.one_mul, (hWA a).1]
        exact ⟨h1, mul_eq_one_comm.mp h1⟩
      · rw [localCircuitB_append, hPre]
        simp only [localCircuitB, Matrix.one_mul, LocalLetterB.toMatrix, Matrix.mul_sum]
        have hU_eq : U = (UB' * UBᴴ) ⊗ₖ W' := by
          have h1 := congrArg (fun M => M * (UBᴴ ⊗ₖ (1 : CMatrix B B))) hFact
          dsimp only [U_eff] at h1
          calc U = U * ((UB ⊗ₖ (1 : CMatrix B B)) * (UBᴴ ⊗ₖ (1 : CMatrix B B))) := by
                rw [← Matrix.mul_kronecker_mul, hUB.2, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]
            _ = (UB' ⊗ₖ W') * (UBᴴ ⊗ₖ (1 : CMatrix B B)) := by simpa only [Matrix.mul_assoc] using h1
            _ = (UB' * UBᴴ) ⊗ₖ W' := by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
        rw [hU_eq, localLiftB_kronecker]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        congr 1; congr 1
        rw [Matrix.mul_assoc, hUB.1, Matrix.mul_one]

/-- **Case `(C, C)` Single-Sector Structure:** When BOTH sites A and B are classical (`ω` diagonal in
product basis `EA ⊗ EB`) and neither factor is scalar (guaranteed by `TO+`), every single-bus circuit
whose prefixes annihilate traceless bus operators has the jointly controlled form! -/
theorem p7002_single_sector_C_C {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B)
    (EA EB : CMatrix Qubit Qubit)
    (hEA : EAᴴ * EA = 1 ∧ EA * EAᴴ = 1) (hEB : EBᴴ * EB = 1 ∧ EB * EBᴴ = 1)
    (p : Qubit → Qubit → ℝ) (hp_nn : ∀ a b, 0 ≤ p a b)
    (hω : ctx.ω.matrix = ∑ a : Qubit, ∑ b : Qubit,
      (p a b : ℂ) • ((EA * diagProj2 a * EAᴴ) ⊗ₖ (EB * diagProj2 b * EBᴴ)))
    (sw : List (LocalLetterB B))
    (hUnit : ∀ l ∈ sw, l.isUnitary)
    (hAnn : ∀ k ≤ sw.length, ∀ X : CMatrix B B, Matrix.trace X = 0 →
      partialTraceRight (localCircuitB (sw.take k) * (ctx.ω.matrix ⊗ₖ X) * (localCircuitB (sw.take k))ᴴ) = 0) :
    ∃ (FA FB : CMatrix Qubit Qubit) (W : Qubit → Qubit → CMatrix B B),
      (FAᴴ * FA = 1 ∧ FA * FAᴴ = 1) ∧
      (FBᴴ * FB = 1 ∧ FB * FBᴴ = 1) ∧
      (∀ a b, (W a b)ᴴ * W a b = 1 ∧ W a b * (W a b)ᴴ = 1) ∧
      localCircuitB sw = ∑ a : Qubit, ∑ b : Qubit,
        ((FA * diagProj2 a * EAᴴ) ⊗ₖ (FB * diagProj2 b * EBᴴ)) ⊗ₖ W a b := by
  -- TO+ guarantees there exists b₀ with p 0 b₀ ≠ p 1 b₀, and a₀ with p a₀ 0 ≠ p a₀ 1!
  have hDiffA : ∃ b₀ : Qubit, p 0 b₀ ≠ p 1 b₀ := by
    by_contra h
    push_neg at h
    let sB : CMatrix Qubit Qubit := ∑ b : Qubit, (p 0 b : ℂ) • (EB * diagProj2 b * EBᴴ)
    have hsB_pos : sB.PosSemidef := by
      apply Matrix.posSemidef_sum; intro b _
      have hPb : (EB * diagProj2 b * EBᴴ).PosSemidef := (diagProj2_pos b).mul_mul_conjTranspose_same EB
      simpa only [Complex.real_smul] using hPb.smul (hp_nn 0 b)
    have hω_sc : ctx.ω.matrix = (1 : CMatrix Qubit Qubit) ⊗ₖ sB := by
      rw [hω]
      have hSumA : (EA * diagProj2 0 * EAᴴ) + (EA * diagProj2 1 * EAᴴ) = 1 := by
        rw [← Matrix.add_mul, ← Matrix.mul_add, diagProj2_sum, Matrix.mul_one, hEA.2]
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [sB, Matrix.sum_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_two, h 0, h 1]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
      have hA := congrFun (congrFun hSumA a1) a2
      simp only [Matrix.add_apply] at hA
      rw [← hA]; ring
    exact toPlus_not_scalar_left ctx sB hsB_pos hω_sc
  have hDiffB : ∃ a₀ : Qubit, p a₀ 0 ≠ p a₀ 1 := by
    by_contra h
    push_neg at h
    let sA : CMatrix Qubit Qubit := ∑ a : Qubit, (p a 0 : ℂ) • (EA * diagProj2 a * EAᴴ)
    have hsA_pos : sA.PosSemidef := by
      apply Matrix.posSemidef_sum; intro a _
      have hPa : (EA * diagProj2 a * EAᴴ).PosSemidef := (diagProj2_pos a).mul_mul_conjTranspose_same EA
      simpa only [Complex.real_smul] using hPa.smul (hp_nn a 0)
    have hω_sc : ctx.swap.ω.matrix = (1 : CMatrix Qubit Qubit) ⊗ₖ sA := by
      change swapPathMatrix ctx.ω.matrix = _
      rw [hω]
      have hSumB : (EB * diagProj2 0 * EBᴴ) + (EB * diagProj2 1 * EBᴴ) = 1 := by
        rw [← Matrix.add_mul, ← Matrix.mul_add, diagProj2_sum, Matrix.mul_one, hEB.2]
      ext ⟨b1, a1⟩ ⟨b2, a2⟩
      simp only [sA, swapPathMatrix, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
        Matrix.kroneckerMap_apply, Fin.sum_univ_two, h 0, h 1]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
      have hB := congrFun (congrFun hSumB b1) b2
      simp only [Matrix.add_apply] at hB
      rw [← hB]; ring
    exact toPlus_not_scalar_left ctx.swap sA hsA_pos hω_sc
  obtain ⟨b₀, hb₀⟩ := hDiffA
  obtain ⟨a₀, ha₀⟩ := hDiffB
  induction sw using List.reverseRecOn with
  | nil =>
    refine ⟨EA, EB, fun _ _ => 1, hEA, hEB, fun _ _ => ⟨by simp, by simp⟩, ?_⟩
    simp only [localCircuitB]
    have hSumA : (∑ a : Qubit, EA * diagProj2 a * EAᴴ) = 1 := by
      rw [Fin.sum_univ_two, ← Matrix.add_mul, ← Matrix.mul_add, diagProj2_sum, Matrix.mul_one, hEA.2]
    have hSumB : (∑ b : Qubit, EB * diagProj2 b * EBᴴ) = 1 := by
      rw [Fin.sum_univ_two, ← Matrix.add_mul, ← Matrix.mul_add, diagProj2_sum, Matrix.mul_one, hEB.2]
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    have hA := congrFun (congrFun hSumA a1) a2
    have hB := congrFun (congrFun hSumB b1) b2
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq] at hA hB ⊢
    calc (if (a1 = a2 ∧ b1 = b2) ∧ m1 = m2 then (1 : ℂ) else 0)
        = (if a1 = a2 then (1 : ℂ) else 0) * (if b1 = b2 then 1 else 0) * (if m1 = m2 then 1 else 0) := by
          by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;> simp [ha, hb, hm]
      _ = (∑ a : Qubit, (EA * diagProj2 a * EAᴴ) a1 a2) *
            (∑ b : Qubit, (EB * diagProj2 b * EBᴴ) b1 b2) *
            (if m1 = m2 then 1 else 0) := by rw [← hA, ← hB]
      _ = ∑ a : Qubit, ∑ b : Qubit, (EA * diagProj2 a * EAᴴ) a1 a2 *
            (EB * diagProj2 b * EBᴴ) b1 b2 * (if m1 = m2 then 1 else 0) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  | append_singleton pre l ih =>
    have hUnit_pre : ∀ x ∈ pre, x.isUnitary := fun x hx => hUnit x (List.mem_append_left [l] hx)
    have hUnit_l : l.isUnitary := hUnit l (List.mem_append_right pre (List.mem_singleton_self l))
    have hAnn_pre : ∀ k ≤ pre.length, ∀ X : CMatrix B B, Matrix.trace X = 0 →
        partialTraceRight (localCircuitB (pre.take k) * (ctx.ω.matrix ⊗ₖ X) *
          (localCircuitB (pre.take k))ᴴ) = 0 := by
      intro k hk X hX
      have ht : (pre ++ [l]).take k = pre.take k := List.take_append_of_le_length hk
      rw [← ht]
      exact hAnn k (by simp; omega) X hX
    obtain ⟨FA, FB, W, hFA, hFB, hW, hPre⟩ := ih hUnit_pre hAnn_pre
    have hAnn_full : ∀ X : CMatrix B B, Matrix.trace X = 0 →
        partialTraceRight ((l.toMatrix * localCircuitB pre) * (ctx.ω.matrix ⊗ₖ X) *
          (l.toMatrix * localCircuitB pre)ᴴ) = 0 := by
      intro X hX
      have h := hAnn (pre ++ [l]).length le_rfl X hX
      rw [List.take_length, localCircuitB_append] at h
      simpa only [localCircuitB, Matrix.one_mul] using h
    -- Express localCircuitB pre * (ω ⊗ X) * (localCircuitB pre)ᴴ cleanly!
    have hPreState : ∀ X : CMatrix B B,
        localCircuitB pre * (ctx.ω.matrix ⊗ₖ X) * (localCircuitB pre)ᴴ =
          ∑ a : Qubit, ∑ b : Qubit,
            (p a b : ℂ) • (((FA * diagProj2 a * FAᴴ) ⊗ₖ (FB * diagProj2 b * FBᴴ)) ⊗ₖ
              (W a b * X * (W a b)ᴴ)) := by
      intro X
      have hDiagMul : ∀ (E : CMatrix Qubit Qubit), Eᴴ * E = 1 → ∀ (i j : Qubit),
          diagProj2 i * (Eᴴ * E) * diagProj2 j = if i = j then diagProj2 i else 0 := by
        intro E hE i j
        rw [hE, Matrix.mul_one]
        ext r s; fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
          simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hPre, hω, Matrix.conjTranspose_sum]
      have hωX : (∑ a : Qubit, ∑ b : Qubit,
            (p a b : ℂ) • ((EA * diagProj2 a * EAᴴ) ⊗ₖ (EB * diagProj2 b * EBᴴ))) ⊗ₖ X =
          ∑ a : Qubit, ∑ b : Qubit,
            (p a b : ℂ) • (((EA * diagProj2 a * EAᴴ) ⊗ₖ (EB * diagProj2 b * EBᴴ)) ⊗ₖ X) := by
        ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_mul, mul_assoc]
      rw [hωX, Matrix.sum_mul]
      have hStep1 : ∀ a1 : Qubit,
          (∑ b1 : Qubit, ((FA * diagProj2 a1 * EAᴴ) ⊗ₖ (FB * diagProj2 b1 * EBᴴ)) ⊗ₖ W a1 b1) *
            (∑ a : Qubit, ∑ b : Qubit,
              (p a b : ℂ) • (((EA * diagProj2 a * EAᴴ) ⊗ₖ (EB * diagProj2 b * EBᴴ)) ⊗ₖ X)) =
          ∑ b1 : Qubit, (p a1 b1 : ℂ) •
            (((FA * diagProj2 a1 * EAᴴ) ⊗ₖ (FB * diagProj2 b1 * EBᴴ)) ⊗ₖ (W a1 b1 * X)) := by
        intro a1
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun b1 _ => ?_
        rw [Matrix.mul_sum, Finset.sum_eq_single a1]
        · rw [Matrix.mul_sum, Finset.sum_eq_single b1]
          · rw [Matrix.mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
            congr 1; congr 1; congr 1
            · calc FA * diagProj2 a1 * EAᴴ * (EA * diagProj2 a1 * EAᴴ)
                  = FA * (diagProj2 a1 * (EAᴴ * EA) * diagProj2 a1) * EAᴴ := by simp only [Matrix.mul_assoc]
                _ = FA * diagProj2 a1 * EAᴴ := by rw [hDiagMul EA hEA.1 a1 a1, if_pos rfl]
            · calc FB * diagProj2 b1 * EBᴴ * (EB * diagProj2 b1 * EBᴴ)
                  = FB * (diagProj2 b1 * (EBᴴ * EB) * diagProj2 b1) * EBᴴ := by simp only [Matrix.mul_assoc]
                _ = FB * diagProj2 b1 * EBᴴ := by rw [hDiagMul EB hEB.1 b1 b1, if_pos rfl]
          · intro b _ hb
            rw [Matrix.mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
            have h0 : FB * diagProj2 b1 * EBᴴ * (EB * diagProj2 b * EBᴴ) = 0 := by
              calc FB * diagProj2 b1 * EBᴴ * (EB * diagProj2 b * EBᴴ)
                  = FB * (diagProj2 b1 * (EBᴴ * EB) * diagProj2 b) * EBᴴ := by simp only [Matrix.mul_assoc]
                _ = 0 := by rw [hDiagMul EB hEB.1 b1 b, if_neg (Ne.symm hb), Matrix.mul_zero, Matrix.zero_mul]
            rw [h0, Matrix.kronecker_zero, Matrix.zero_kronecker, smul_zero]
          · intro h; exact (h (Finset.mem_univ b1)).elim
        · intro a _ ha
          rw [Matrix.mul_sum]; apply Finset.sum_eq_zero; intro b _
          rw [Matrix.mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          have h0 : FA * diagProj2 a1 * EAᴴ * (EA * diagProj2 a * EAᴴ) = 0 := by
            calc FA * diagProj2 a1 * EAᴴ * (EA * diagProj2 a * EAᴴ)
                = FA * (diagProj2 a1 * (EAᴴ * EA) * diagProj2 a) * EAᴴ := by simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hDiagMul EA hEA.1 a1 a, if_neg (Ne.symm ha), Matrix.mul_zero, Matrix.zero_mul]
          rw [h0, Matrix.zero_kronecker, Matrix.zero_kronecker, smul_zero]
        · intro h; exact (h (Finset.mem_univ a1)).elim
      simp_rw [hStep1]
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      rw [Matrix.mul_sum, Finset.sum_eq_single a1]
      · rw [Matrix.conjTranspose_sum, Matrix.mul_sum, Finset.sum_eq_single b1]
        · rw [Matrix.smul_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          congr 1; congr 1; congr 1
          · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              (diagProj2_herm a1).eq]
            calc FA * diagProj2 a1 * EAᴴ * (EA * (diagProj2 a1 * FAᴴ))
                = FA * (diagProj2 a1 * (EAᴴ * EA) * diagProj2 a1) * FAᴴ := by simp only [Matrix.mul_assoc]
              _ = FA * diagProj2 a1 * FAᴴ := by rw [hDiagMul EA hEA.1 a1 a1, if_pos rfl]
          · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              (diagProj2_herm b1).eq]
            calc FB * diagProj2 b1 * EBᴴ * (EB * (diagProj2 b1 * FBᴴ))
                = FB * (diagProj2 b1 * (EBᴴ * EB) * diagProj2 b1) * FBᴴ := by simp only [Matrix.mul_assoc]
              _ = FB * diagProj2 b1 * FBᴴ := by rw [hDiagMul EB hEB.1 b1 b1, if_pos rfl]
        · intro b2 _ hb2
          rw [Matrix.smul_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          have h0 : FB * diagProj2 b1 * EBᴴ * (FB * diagProj2 b2 * EBᴴ)ᴴ = 0 := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              (diagProj2_herm b2).eq]
            calc FB * diagProj2 b1 * EBᴴ * (EB * (diagProj2 b2 * FBᴴ))
                = FB * (diagProj2 b1 * (EBᴴ * EB) * diagProj2 b2) * FBᴴ := by simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hDiagMul EB hEB.1 b1 b2, if_neg (Ne.symm hb2), Matrix.mul_zero, Matrix.zero_mul]
          rw [h0, Matrix.kronecker_zero, Matrix.zero_kronecker, smul_zero]
        · intro h; exact (h (Finset.mem_univ b1)).elim
      · intro a2 _ ha2
        rw [Matrix.conjTranspose_sum, Matrix.mul_sum]; apply Finset.sum_eq_zero; intro b2 _
        rw [Matrix.smul_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        have h0 : FA * diagProj2 a1 * EAᴴ * (FA * diagProj2 a2 * EAᴴ)ᴴ = 0 := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            (diagProj2_herm a2).eq]
          calc FA * diagProj2 a1 * EAᴴ * (EA * (diagProj2 a2 * FAᴴ))
              = FA * (diagProj2 a1 * (EAᴴ * EA) * diagProj2 a2) * FAᴴ := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hDiagMul EA hEA.1 a1 a2, if_neg (Ne.symm ha2), Matrix.mul_zero, Matrix.zero_mul]
        rw [h0, Matrix.zero_kronecker, Matrix.zero_kronecker, smul_zero]
      · intro h; exact (h (Finset.mem_univ a1)).elim
    cases l with
    | siteA U =>
      let U_eff : CMatrix (Qubit × B) (Qubit × B) := U * (FA ⊗ₖ (1 : CMatrix B B))
      have hU_eff : U_effᴴ * U_eff = 1 ∧ U_eff * U_effᴴ = 1 := by
        have h1 : U_effᴴ * U_eff = 1 := by
          dsimp only [U_eff]
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
          calc (FAᴴ ⊗ₖ (1 : CMatrix B B)) * Uᴴ * (U * (FA ⊗ₖ 1))
              = (FAᴴ ⊗ₖ 1) * (Uᴴ * U) * (FA ⊗ₖ 1) := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hUnit_l.1, Matrix.mul_one, ← Matrix.mul_kronecker_mul, hFA.1, Matrix.one_mul, Matrix.one_kronecker_one]
        exact ⟨h1, mul_eq_one_comm.mp h1⟩
      -- Isolate (b₀, b₀) on site B in basis FB!
      have hAnnA : ∀ X : CMatrix B B, Matrix.trace X = 0 →
          partialTraceRight (U_eff *
            ((p 0 b₀ : ℂ) • (((1 : CMatrix Qubit Qubit) * diagProj2 0 * (1 : CMatrix Qubit Qubit)ᴴ) ⊗ₖ (W 0 b₀ * X * (W 0 b₀)ᴴ)) +
             (p 1 b₀ : ℂ) • (((1 : CMatrix Qubit Qubit) * diagProj2 1 * (1 : CMatrix Qubit Qubit)ᴴ) ⊗ₖ (W 1 b₀ * X * (W 1 b₀)ᴴ))) *
            U_effᴴ) = 0 := by
        intro X hX
        have hZ : partialTraceRight (localLiftA U *
            (∑ a : Qubit, ∑ b : Qubit, (p a b : ℂ) •
              (((FA * diagProj2 a * FAᴴ) ⊗ₖ (FB * diagProj2 b * FBᴴ)) ⊗ₖ (W a b * X * (W a b)ᴴ))) *
            (localLiftA U)ᴴ) = 0 := by
          rw [← hPreState X]
          have h := hAnn_full X hX
          simpa only [LocalLetterB.toMatrix, Matrix.conjTranspose_mul, Matrix.mul_assoc] using h
        -- Evaluate quadratic form ⟨FB e_{b₀} | · | FB e_{b₀}⟩ on site B!
        let wB : Qubit → ℂ := fun j => FB j b₀
        have hFB_proj : ∀ b : Qubit,
            ∑ b1 : Qubit, ∑ b2 : Qubit, star (wB b1) * wB b2 * (FB * diagProj2 b * FBᴴ) b1 b2 =
              if b = b₀ then 1 else 0 := by
          intro b
          have h1 : ∑ b1 : Qubit, ∑ b2 : Qubit, star (wB b1) * wB b2 * (FB * diagProj2 b * FBᴴ) b1 b2 =
              (FBᴴ * (FB * diagProj2 b * FBᴴ) * FB) b₀ b₀ := by
            simp only [wB, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring
          rw [h1]
          have h2 : FBᴴ * (FB * diagProj2 b * FBᴴ) * FB = diagProj2 b := by
            calc FBᴴ * (FB * diagProj2 b * FBᴴ) * FB
                = (FBᴴ * FB) * diagProj2 b * (FBᴴ * FB) := by simp only [Matrix.mul_assoc]
              _ = diagProj2 b := by rw [hFB.1, Matrix.one_mul, Matrix.mul_one]
          rw [h2]; simp [diagProj2, Matrix.single_apply]
        ext a1 a2
        simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.zero_apply]
        have hQuad : ∑ b1 : Qubit, ∑ b2 : Qubit, star (wB b1) * wB b2 *
            partialTraceRight (localLiftA U *
              (∑ a : Qubit, ∑ b : Qubit, (p a b : ℂ) •
                (((FA * diagProj2 a * FAᴴ) ⊗ₖ (FB * diagProj2 b * FBᴴ)) ⊗ₖ (W a b * X * (W a b)ᴴ))) *
              (localLiftA U)ᴴ) (a1, b1) (a2, b2) = 0 := by
          apply Finset.sum_eq_zero; intro b1 _
          apply Finset.sum_eq_zero; intro b2 _
          have hz := congrFun (congrFun hZ (a1, b1)) (a2, b2)
          simp only [Matrix.zero_apply] at hz
          rw [hz, mul_zero]
        rw [← hQuad]
        have hSplitPT : ∀ b1 b2 : Qubit,
            partialTraceRight (localLiftA U *
              (∑ a : Qubit, ∑ b : Qubit, (p a b : ℂ) •
                (((FA * diagProj2 a * FAᴴ) ⊗ₖ (FB * diagProj2 b * FBᴴ)) ⊗ₖ (W a b * X * (W a b)ᴴ))) *
              (localLiftA U)ᴴ) (a1, b1) (a2, b2) =
            ∑ a : Qubit, ∑ b : Qubit, (p a b : ℂ) * (FB * diagProj2 b * FBᴴ) b1 b2 *
              partialTraceRight (U_eff * (diagProj2 a ⊗ₖ (W a b * X * (W a b)ᴴ)) * U_effᴴ) a1 a2 := by
          intro b1 b2
          rw [Matrix.mul_sum, Matrix.sum_mul]
          simp only [partialTraceRight, Matrix.sum_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
          simp only [Matrix.sum_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Matrix.mul_smul, Matrix.smul_mul]
          simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          have hBlk := congrFun (congrFun
            (blockA_partialTraceRight_localLiftA U ((FA * diagProj2 a * FAᴴ) ⊗ₖ (FB * diagProj2 b * FBᴴ))
              (W a b * X * (W a b)ᴴ) b1 b2) a1) a2
          simp only [blockA, partialTraceRight] at hBlk
          rw [hBlk]
          have hBlkEq : blockA ((FA * diagProj2 a * FAᴴ) ⊗ₖ (FB * diagProj2 b * FBᴴ)) b1 b2 =
              (FB * diagProj2 b * FBᴴ) b1 b2 • (FA * diagProj2 a * FAᴴ) := by
            ext i j; simp [blockA, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
          rw [hBlkEq]
          have hUEq : U * (((FB * diagProj2 b * FBᴴ) b1 b2 • (FA * diagProj2 a * FAᴴ)) ⊗ₖ (W a b * X * (W a b)ᴴ)) * Uᴴ =
              (FB * diagProj2 b * FBᴴ) b1 b2 • (U_eff * (diagProj2 a ⊗ₖ (W a b * X * (W a b)ᴴ)) * U_effᴴ) := by
            dsimp only [U_eff]
            rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]
            congr 1
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
            calc U * ((FA * diagProj2 a * FAᴴ) ⊗ₖ (W a b * X * (W a b)ᴴ)) * Uᴴ
                = U * ((FA ⊗ₖ (1 : CMatrix B B)) * (diagProj2 a ⊗ₖ (W a b * X * (W a b)ᴴ)) *
                    (FAᴴ ⊗ₖ (1 : CMatrix B B))) * Uᴴ := by
                  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
              _ = _ := by simp only [Matrix.mul_assoc]
          rw [hUEq]
          simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          ring
        simp_rw [hSplitPT]
        have hRearr :
            ∑ b1 : Qubit, ∑ b2 : Qubit, star (wB b1) * wB b2 *
              ∑ a : Qubit, ∑ b : Qubit, (p a b : ℂ) * (FB * diagProj2 b * FBᴴ) b1 b2 *
                partialTraceRight (U_eff * (diagProj2 a ⊗ₖ (W a b * X * (W a b)ᴴ)) * U_effᴴ) a1 a2 =
            ∑ a : Qubit, ∑ b : Qubit,
              (∑ b1 : Qubit, ∑ b2 : Qubit, star (wB b1) * wB b2 * (FB * diagProj2 b * FBᴴ) b1 b2) *
              ((p a b : ℂ) * partialTraceRight (U_eff * (diagProj2 a ⊗ₖ (W a b * X * (W a b)ᴴ)) * U_effᴴ) a1 a2) := by
          simp_rw [Finset.mul_sum]
          trans ∑ a : Qubit, ∑ b : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit,
              star (wB b1) * wB b2 * ((p a b : ℂ) * (FB * diagProj2 b * FBᴴ) b1 b2 *
                partialTraceRight (U_eff * (diagProj2 a ⊗ₖ (W a b * X * (W a b)ᴴ)) * U_effᴴ) a1 a2)
          · trans ∑ b1 : Qubit, ∑ a : Qubit, ∑ b : Qubit, ∑ b2 : Qubit,
                star (wB b1) * wB b2 * ((p a b : ℂ) * (FB * diagProj2 b * FBᴴ) b1 b2 *
                  partialTraceRight (U_eff * (diagProj2 a ⊗ₖ (W a b * X * (W a b)ᴴ)) * U_effᴴ) a1 a2)
            · refine Finset.sum_congr rfl fun b1 _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b1 _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b2 _ => by ring
        rw [hRearr]
        simp_rw [hFB_proj]
        have hPick : ∀ a : Qubit,
            ∑ b : Qubit, (if b = b₀ then (1 : ℂ) else 0) *
              ((p a b : ℂ) * partialTraceRight (U_eff * (diagProj2 a ⊗ₖ (W a b * X * (W a b)ᴴ)) * U_effᴴ) a1 a2) =
            (p a b₀ : ℂ) * partialTraceRight (U_eff * (diagProj2 a ⊗ₖ (W a b₀ * X * (W a b₀)ᴴ)) * U_effᴴ) a1 a2 := by
          intro a; rw [Finset.sum_eq_single b₀]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact (h (Finset.mem_univ b₀)).elim
        simp_rw [hPick]
        rw [Fin.sum_univ_two]
        simp only [partialTraceRight, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, Finset.mul_sum]
      obtain ⟨FA', W0, W1, hFA', hW0, hW1, hU_ctrl⟩ :=
        p7002_controlled_gate_of_traceless_annihilation U_eff hU_eff.1 hU_eff.2
          1 (by simp) (by simp) (p 0 b₀) (p 1 b₀) (hp_nn 0 b₀) (hp_nn 1 b₀) hb₀
          (W 0 b₀) (W 1 b₀) (hW 0 b₀).2 (hW 0 b₀).1 (hW 1 b₀).2 (hW 1 b₀).1 hAnnA
      let Wnew : Qubit → Qubit → CMatrix B B := fun a b => (if a = 0 then W0 else W1) * W a b
      refine ⟨FA', FB, Wnew, hFA', hFB, ?_, ?_⟩
      · intro a b
        have hWa : (if a = 0 then W0 else W1)ᴴ * (if a = 0 then W0 else W1) = 1 := by
          fin_cases a <;> simp [hW0.1, hW1.1]
        have h1 : (Wnew a b)ᴴ * Wnew a b = 1 := by
          dsimp only [Wnew]
          rw [Matrix.conjTranspose_mul]
          calc (W a b)ᴴ * (if a = 0 then W0 else W1)ᴴ * ((if a = 0 then W0 else W1) * W a b)
              = (W a b)ᴴ * ((if a = 0 then W0 else W1)ᴴ * (if a = 0 then W0 else W1)) * W a b := by
                simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hWa, Matrix.mul_one, (hW a b).1]
        exact ⟨h1, mul_eq_one_comm.mp h1⟩
      · rw [localCircuitB_append, hPre]
        simp only [localCircuitB, Matrix.one_mul, LocalLetterB.toMatrix, Matrix.mul_sum]
        have hU_eq : U = (FA' ⊗ₖ (1 : CMatrix B B)) * (diagProj2 0 ⊗ₖ W0 + diagProj2 1 ⊗ₖ W1) *
            (FAᴴ ⊗ₖ (1 : CMatrix B B)) := by
          have h1 := congrArg (fun M => M * (FAᴴ ⊗ₖ (1 : CMatrix B B))) hU_ctrl
          dsimp only [U_eff] at h1
          rw [Matrix.conjTranspose_one, Matrix.one_kronecker_one, Matrix.mul_one] at h1
          calc U = U * ((FA ⊗ₖ (1 : CMatrix B B)) * (FAᴴ ⊗ₖ (1 : CMatrix B B))) := by
                rw [← Matrix.mul_kronecker_mul, hFA.2, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]
            _ = _ := by simpa only [Matrix.mul_assoc] using h1
        rw [hU_eq]
        have hL_sum : localLiftA ((FA' ⊗ₖ (1 : CMatrix B B)) * (diagProj2 0 ⊗ₖ W0 + diagProj2 1 ⊗ₖ W1) *
            (FAᴴ ⊗ₖ (1 : CMatrix B B))) =
            ((FA' * diagProj2 0 * FAᴴ) ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ W0 +
            ((FA' * diagProj2 1 * FAᴴ) ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ W1 := by
          rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
            Matrix.mul_one, Matrix.mul_one]
          ext ⟨⟨i1, j1⟩, m1⟩ ⟨⟨i2, j2⟩, m2⟩
          simp only [localLiftA_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
          ring
        rw [hL_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        have hqa : a = 0 ∨ a = 1 := by fin_cases a <;> simp
        rcases hqa with rfl | rfl
        · have h00 : FA' * diagProj2 0 * FAᴴ * (FA * diagProj2 0 * EAᴴ) = FA' * diagProj2 0 * EAᴴ := by
            calc FA' * diagProj2 0 * FAᴴ * (FA * diagProj2 0 * EAᴴ)
                = FA' * diagProj2 0 * (FAᴴ * FA) * diagProj2 0 * EAᴴ := by simp only [Matrix.mul_assoc]
              _ = FA' * (diagProj2 0 * diagProj2 0) * EAᴴ := by rw [hFA.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = FA' * diagProj2 0 * EAᴴ := by
                have : diagProj2 0 * diagProj2 0 = diagProj2 0 := by
                  ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two]
                rw [this]
          have h10 : FA' * diagProj2 1 * FAᴴ * (FA * diagProj2 0 * EAᴴ) = 0 := by
            calc FA' * diagProj2 1 * FAᴴ * (FA * diagProj2 0 * EAᴴ)
                = FA' * (diagProj2 1 * (FAᴴ * FA) * diagProj2 0) * EAᴴ := by simp only [Matrix.mul_assoc]
              _ = FA' * (diagProj2 1 * diagProj2 0) * EAᴴ := by rw [hFA.1, Matrix.mul_one]
              _ = 0 := by
                have : diagProj2 1 * diagProj2 0 = 0 := by
                  ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two]
                rw [this, Matrix.mul_zero, Matrix.zero_mul]
          rw [h00, h10, Matrix.zero_kronecker, Matrix.zero_kronecker, add_zero]
          rfl
        · have h11 : FA' * diagProj2 1 * FAᴴ * (FA * diagProj2 1 * EAᴴ) = FA' * diagProj2 1 * EAᴴ := by
            calc FA' * diagProj2 1 * FAᴴ * (FA * diagProj2 1 * EAᴴ)
                = FA' * diagProj2 1 * (FAᴴ * FA) * diagProj2 1 * EAᴴ := by simp only [Matrix.mul_assoc]
              _ = FA' * (diagProj2 1 * diagProj2 1) * EAᴴ := by rw [hFA.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = FA' * diagProj2 1 * EAᴴ := by
                have : diagProj2 1 * diagProj2 1 = diagProj2 1 := by
                  ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two]
                rw [this]
          have h01 : FA' * diagProj2 0 * FAᴴ * (FA * diagProj2 1 * EAᴴ) = 0 := by
            calc FA' * diagProj2 0 * FAᴴ * (FA * diagProj2 1 * EAᴴ)
                = FA' * (diagProj2 0 * (FAᴴ * FA) * diagProj2 1) * EAᴴ := by simp only [Matrix.mul_assoc]
              _ = FA' * (diagProj2 0 * diagProj2 1) * EAᴴ := by rw [hFA.1, Matrix.mul_one]
              _ = 0 := by
                have : diagProj2 0 * diagProj2 1 = 0 := by
                  ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two]
                rw [this, Matrix.mul_zero, Matrix.zero_mul]
          rw [h11, h01, Matrix.zero_kronecker, Matrix.zero_kronecker, zero_add]
          rfl
    | siteB U =>
      let U_eff : CMatrix (Qubit × B) (Qubit × B) := U * (FB ⊗ₖ (1 : CMatrix B B))
      have hU_eff : U_effᴴ * U_eff = 1 ∧ U_eff * U_effᴴ = 1 := by
        have h1 : U_effᴴ * U_eff = 1 := by
          dsimp only [U_eff]
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
          calc (FBᴴ ⊗ₖ (1 : CMatrix B B)) * Uᴴ * (U * (FB ⊗ₖ 1))
              = (FBᴴ ⊗ₖ 1) * (Uᴴ * U) * (FB ⊗ₖ 1) := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hUnit_l.1, Matrix.mul_one, ← Matrix.mul_kronecker_mul, hFB.1, Matrix.one_mul, Matrix.one_kronecker_one]
        exact ⟨h1, mul_eq_one_comm.mp h1⟩
      -- Isolate (a₀, a₀) on site A in basis FA!
      have hAnnB : ∀ X : CMatrix B B, Matrix.trace X = 0 →
          partialTraceRight (U_eff *
            ((p a₀ 0 : ℂ) • (((1 : CMatrix Qubit Qubit) * diagProj2 0 * (1 : CMatrix Qubit Qubit)ᴴ) ⊗ₖ (W a₀ 0 * X * (W a₀ 0)ᴴ)) +
             (p a₀ 1 : ℂ) • (((1 : CMatrix Qubit Qubit) * diagProj2 1 * (1 : CMatrix Qubit Qubit)ᴴ) ⊗ₖ (W a₀ 1 * X * (W a₀ 1)ᴴ))) *
            U_effᴴ) = 0 := by
        intro X hX
        have hZ : partialTraceRight (localLiftB U *
            (∑ a : Qubit, ∑ b : Qubit, (p a b : ℂ) •
              (((FA * diagProj2 a * FAᴴ) ⊗ₖ (FB * diagProj2 b * FBᴴ)) ⊗ₖ (W a b * X * (W a b)ᴴ))) *
            (localLiftB U)ᴴ) = 0 := by
          rw [← hPreState X]
          have h := hAnn_full X hX
          simpa only [LocalLetterB.toMatrix, Matrix.conjTranspose_mul, Matrix.mul_assoc] using h
        let wA : Qubit → ℂ := fun i => FA i a₀
        have hFA_proj : ∀ a : Qubit,
            ∑ a1 : Qubit, ∑ a2 : Qubit, star (wA a1) * wA a2 * (FA * diagProj2 a * FAᴴ) a1 a2 =
              if a = a₀ then 1 else 0 := by
          intro a
          have h1 : ∑ a1 : Qubit, ∑ a2 : Qubit, star (wA a1) * wA a2 * (FA * diagProj2 a * FAᴴ) a1 a2 =
              (FAᴴ * (FA * diagProj2 a * FAᴴ) * FA) a₀ a₀ := by
            simp only [wA, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => by ring
          rw [h1]
          have h2 : FAᴴ * (FA * diagProj2 a * FAᴴ) * FA = diagProj2 a := by
            calc FAᴴ * (FA * diagProj2 a * FAᴴ) * FA
                = (FAᴴ * FA) * diagProj2 a * (FAᴴ * FA) := by simp only [Matrix.mul_assoc]
              _ = diagProj2 a := by rw [hFA.1, Matrix.one_mul, Matrix.mul_one]
          rw [h2]; simp [diagProj2, Matrix.single_apply]
        ext b1 b2
        simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.zero_apply]
        have hQuad : ∑ a1 : Qubit, ∑ a2 : Qubit, star (wA a1) * wA a2 *
            partialTraceRight (localLiftB U *
              (∑ a : Qubit, ∑ b : Qubit, (p a b : ℂ) •
                (((FA * diagProj2 a * FAᴴ) ⊗ₖ (FB * diagProj2 b * FBᴴ)) ⊗ₖ (W a b * X * (W a b)ᴴ))) *
              (localLiftB U)ᴴ) (a1, b1) (a2, b2) = 0 := by
          apply Finset.sum_eq_zero; intro a1 _
          apply Finset.sum_eq_zero; intro a2 _
          have hz := congrFun (congrFun hZ (a1, b1)) (a2, b2)
          simp only [Matrix.zero_apply] at hz
          rw [hz, mul_zero]
        rw [← hQuad]
        have hSplitPT : ∀ a1 a2 : Qubit,
            partialTraceRight (localLiftB U *
              (∑ a : Qubit, ∑ b : Qubit, (p a b : ℂ) •
                (((FA * diagProj2 a * FAᴴ) ⊗ₖ (FB * diagProj2 b * FBᴴ)) ⊗ₖ (W a b * X * (W a b)ᴴ))) *
              (localLiftB U)ᴴ) (a1, b1) (a2, b2) =
            ∑ a : Qubit, ∑ b : Qubit, (p a b : ℂ) * (FA * diagProj2 a * FAᴴ) a1 a2 *
              partialTraceRight (U_eff * (diagProj2 b ⊗ₖ (W a b * X * (W a b)ᴴ)) * U_effᴴ) b1 b2 := by
          intro a1 a2
          rw [Matrix.mul_sum, Matrix.sum_mul]
          simp only [partialTraceRight, Matrix.sum_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
          simp only [Matrix.sum_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Matrix.mul_smul, Matrix.smul_mul]
          simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          have hSwapPT : partialTraceRight (localLiftB U *
              (((FA * diagProj2 a * FAᴴ) ⊗ₖ (FB * diagProj2 b * FBᴴ)) ⊗ₖ (W a b * X * (W a b)ᴴ)) *
              (localLiftB U)ᴴ) (a1, b1) (a2, b2) =
              (FA * diagProj2 a * FAᴴ) a1 a2 *
                partialTraceRight (U_eff * (diagProj2 b ⊗ₖ (W a b * X * (W a b)ᴴ)) * U_effᴴ) b1 b2 := by
            have hBlk := congrFun (congrFun
              (blockA_partialTraceRight_localLiftA U ((FB * diagProj2 b * FBᴴ) ⊗ₖ (FA * diagProj2 a * FAᴴ))
                (W a b * X * (W a b)ᴴ) a1 a2) b1) b2
            have hBlkEq : blockA ((FB * diagProj2 b * FBᴴ) ⊗ₖ (FA * diagProj2 a * FAᴴ)) a1 a2 =
                (FA * diagProj2 a * FAᴴ) a1 a2 • (FB * diagProj2 b * FBᴴ) := by
              ext i j; simp [blockA, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
            rw [hBlkEq] at hBlk
            have hUEq : U * (((FA * diagProj2 a * FAᴴ) a1 a2 • (FB * diagProj2 b * FBᴴ)) ⊗ₖ (W a b * X * (W a b)ᴴ)) * Uᴴ =
                (FA * diagProj2 a * FAᴴ) a1 a2 • (U_eff * (diagProj2 b ⊗ₖ (W a b * X * (W a b)ᴴ)) * U_effᴴ) := by
              dsimp only [U_eff]
              rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]
              congr 1
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
              calc U * ((FB * diagProj2 b * FBᴴ) ⊗ₖ (W a b * X * (W a b)ᴴ)) * Uᴴ
                  = U * ((FB ⊗ₖ (1 : CMatrix B B)) * (diagProj2 b ⊗ₖ (W a b * X * (W a b)ᴴ)) *
                      (FBᴴ ⊗ₖ (1 : CMatrix B B))) * Uᴴ := by
                    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
                _ = _ := by simp only [Matrix.mul_assoc]
            rw [hUEq] at hBlk
            have hEqL : partialTraceRight (localLiftB U *
                (((FA * diagProj2 a * FAᴴ) ⊗ₖ (FB * diagProj2 b * FBᴴ)) ⊗ₖ (W a b * X * (W a b)ᴴ)) *
                (localLiftB U)ᴴ) (a1, b1) (a2, b2) =
                blockA (partialTraceRight (localLiftA U *
                  (((FB * diagProj2 b * FBᴴ) ⊗ₖ (FA * diagProj2 a * FAᴴ)) ⊗ₖ (W a b * X * (W a b)ᴴ)) *
                  (localLiftA U)ᴴ)) a1 a2 b1 b2 := by
              let PA := FA * diagProj2 a * FAᴴ
              let PB := FB * diagProj2 b * FBᴴ
              let Y := W a b * X * (W a b)ᴴ
              change partialTraceRight (localLiftB U * ((PA ⊗ₖ PB) ⊗ₖ Y) * (localLiftB U)ᴴ) (a1, b1) (a2, b2) =
                blockA (partialTraceRight (localLiftA U * ((PB ⊗ₖ PA) ⊗ₖ Y) * (localLiftA U)ᴴ)) a1 a2 b1 b2
              simp only [blockA, partialTraceRight, Matrix.mul_apply,
                Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
              refine Finset.sum_congr rfl fun m _ => ?_
              simp_rw [Fintype.sum_prod_type]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun m2 _ => ?_
              simp only [localLiftA_apply, localLiftB_apply]
              have hIn : ∑ i1 : Qubit, ∑ j1 : Qubit, ∑ m1 : B,
                    ((if a1 = i1 then (1 : ℂ) else 0) * U (b1, m) (j1, m1)) *
                      (PA i1 i2 * PB j1 j2 * Y m1 m2) =
                  ∑ j1 : Qubit, ∑ i1 : Qubit, ∑ m1 : B,
                    ((if a1 = i1 then (1 : ℂ) else 0) * U (b1, m) (j1, m1)) *
                      (PB j1 j2 * PA i1 i2 * Y m1 m2) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun i1 _ =>
                  Finset.sum_congr rfl fun m1 _ => by ring
              rw [hIn]
            rw [hEqL, hBlk]
            simp only [partialTraceRight, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          simpa only [partialTraceRight, mul_assoc] using congrArg ((p a b : ℂ) * ·) hSwapPT
        simp_rw [hSplitPT]
        have hRearr :
            ∑ a1 : Qubit, ∑ a2 : Qubit, star (wA a1) * wA a2 *
              ∑ a : Qubit, ∑ b : Qubit, (p a b : ℂ) * (FA * diagProj2 a * FAᴴ) a1 a2 *
                partialTraceRight (U_eff * (diagProj2 b ⊗ₖ (W a b * X * (W a b)ᴴ)) * U_effᴴ) b1 b2 =
            ∑ a : Qubit, ∑ b : Qubit,
              (∑ a1 : Qubit, ∑ a2 : Qubit, star (wA a1) * wA a2 * (FA * diagProj2 a * FAᴴ) a1 a2) *
              ((p a b : ℂ) * partialTraceRight (U_eff * (diagProj2 b ⊗ₖ (W a b * X * (W a b)ᴴ)) * U_effᴴ) b1 b2) := by
          simp_rw [Finset.mul_sum]
          trans ∑ a : Qubit, ∑ b : Qubit, ∑ a1 : Qubit, ∑ a2 : Qubit,
              star (wA a1) * wA a2 * ((p a b : ℂ) * (FA * diagProj2 a * FAᴴ) a1 a2 *
                partialTraceRight (U_eff * (diagProj2 b ⊗ₖ (W a b * X * (W a b)ᴴ)) * U_effᴴ) b1 b2)
          · trans ∑ a1 : Qubit, ∑ a : Qubit, ∑ b : Qubit, ∑ a2 : Qubit,
                star (wA a1) * wA a2 * ((p a b : ℂ) * (FA * diagProj2 a * FAᴴ) a1 a2 *
                  partialTraceRight (U_eff * (diagProj2 b ⊗ₖ (W a b * X * (W a b)ᴴ)) * U_effᴴ) b1 b2)
            · refine Finset.sum_congr rfl fun a1 _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a1 _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a2 _ => by ring
        rw [hRearr]
        simp_rw [hFA_proj]
        rw [Finset.sum_eq_single a₀]
        · simp only [ite_true, one_mul, Fin.sum_univ_two, partialTraceRight, Matrix.mul_add,
            Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply,
            smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
        · intro a _ ha; apply Finset.sum_eq_zero; intro b _; simp [ha]
        · intro h; exact (h (Finset.mem_univ a₀)).elim
      obtain ⟨FB', W0, W1, hFB', hW0, hW1, hU_ctrl⟩ :=
        p7002_controlled_gate_of_traceless_annihilation U_eff hU_eff.1 hU_eff.2
          1 (by simp) (by simp) (p a₀ 0) (p a₀ 1) (hp_nn a₀ 0) (hp_nn a₀ 1) ha₀
          (W a₀ 0) (W a₀ 1) (hW a₀ 0).2 (hW a₀ 0).1 (hW a₀ 1).2 (hW a₀ 1).1 hAnnB
      let Wnew : Qubit → Qubit → CMatrix B B := fun a b => (if b = 0 then W0 else W1) * W a b
      refine ⟨FA, FB', Wnew, hFA, hFB', ?_, ?_⟩
      · intro a b
        have hWb : (if b = 0 then W0 else W1)ᴴ * (if b = 0 then W0 else W1) = 1 := by
          fin_cases b <;> simp [hW0.1, hW1.1]
        have h1 : (Wnew a b)ᴴ * Wnew a b = 1 := by
          dsimp only [Wnew]
          rw [Matrix.conjTranspose_mul]
          calc (W a b)ᴴ * (if b = 0 then W0 else W1)ᴴ * ((if b = 0 then W0 else W1) * W a b)
              = (W a b)ᴴ * ((if b = 0 then W0 else W1)ᴴ * (if b = 0 then W0 else W1)) * W a b := by
                simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hWb, Matrix.mul_one, (hW a b).1]
        exact ⟨h1, mul_eq_one_comm.mp h1⟩
      · rw [localCircuitB_append, hPre]
        simp only [localCircuitB, Matrix.one_mul, LocalLetterB.toMatrix, Matrix.mul_sum]
        have hU_eq : U = (FB' ⊗ₖ (1 : CMatrix B B)) * (diagProj2 0 ⊗ₖ W0 + diagProj2 1 ⊗ₖ W1) *
            (FBᴴ ⊗ₖ (1 : CMatrix B B)) := by
          have h1 := congrArg (fun M => M * (FBᴴ ⊗ₖ (1 : CMatrix B B))) hU_ctrl
          dsimp only [U_eff] at h1
          rw [Matrix.conjTranspose_one, Matrix.one_kronecker_one, Matrix.mul_one] at h1
          calc U = U * ((FB ⊗ₖ (1 : CMatrix B B)) * (FBᴴ ⊗ₖ (1 : CMatrix B B))) := by
                rw [← Matrix.mul_kronecker_mul, hFB.2, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]
            _ = _ := by simpa only [Matrix.mul_assoc] using h1
        rw [hU_eq]
        have hL_sum : localLiftB ((FB' ⊗ₖ (1 : CMatrix B B)) * (diagProj2 0 ⊗ₖ W0 + diagProj2 1 ⊗ₖ W1) *
            (FBᴴ ⊗ₖ (1 : CMatrix B B))) =
            ((1 : CMatrix Qubit Qubit) ⊗ₖ (FB' * diagProj2 0 * FBᴴ)) ⊗ₖ W0 +
            ((1 : CMatrix Qubit Qubit) ⊗ₖ (FB' * diagProj2 1 * FBᴴ)) ⊗ₖ W1 := by
          rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
            Matrix.mul_one, Matrix.mul_one]
          ext ⟨⟨i1, j1⟩, m1⟩ ⟨⟨i2, j2⟩, m2⟩
          simp only [localLiftB_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
          ring
        rw [hL_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        have hqb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
        rcases hqb with rfl | rfl
        · have h00 : FB' * diagProj2 0 * FBᴴ * (FB * diagProj2 0 * EBᴴ) = FB' * diagProj2 0 * EBᴴ := by
            calc FB' * diagProj2 0 * FBᴴ * (FB * diagProj2 0 * EBᴴ)
                = FB' * diagProj2 0 * (FBᴴ * FB) * diagProj2 0 * EBᴴ := by simp only [Matrix.mul_assoc]
              _ = FB' * (diagProj2 0 * diagProj2 0) * EBᴴ := by rw [hFB.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = FB' * diagProj2 0 * EBᴴ := by
                have : diagProj2 0 * diagProj2 0 = diagProj2 0 := by
                  ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two]
                rw [this]
          have h10 : FB' * diagProj2 1 * FBᴴ * (FB * diagProj2 0 * EBᴴ) = 0 := by
            calc FB' * diagProj2 1 * FBᴴ * (FB * diagProj2 0 * EBᴴ)
                = FB' * (diagProj2 1 * (FBᴴ * FB) * diagProj2 0) * EBᴴ := by simp only [Matrix.mul_assoc]
              _ = FB' * (diagProj2 1 * diagProj2 0) * EBᴴ := by rw [hFB.1, Matrix.mul_one]
              _ = 0 := by
                have : diagProj2 1 * diagProj2 0 = 0 := by
                  ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two]
                rw [this, Matrix.mul_zero, Matrix.zero_mul]
          rw [h00, h10, Matrix.kronecker_zero, Matrix.zero_kronecker, add_zero]
          rfl
        · have h11 : FB' * diagProj2 1 * FBᴴ * (FB * diagProj2 1 * EBᴴ) = FB' * diagProj2 1 * EBᴴ := by
            calc FB' * diagProj2 1 * FBᴴ * (FB * diagProj2 1 * EBᴴ)
                = FB' * diagProj2 1 * (FBᴴ * FB) * diagProj2 1 * EBᴴ := by simp only [Matrix.mul_assoc]
              _ = FB' * (diagProj2 1 * diagProj2 1) * EBᴴ := by rw [hFB.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = FB' * diagProj2 1 * EBᴴ := by
                have : diagProj2 1 * diagProj2 1 = diagProj2 1 := by
                  ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two]
                rw [this]
          have h01 : FB' * diagProj2 0 * FBᴴ * (FB * diagProj2 1 * EBᴴ) = 0 := by
            calc FB' * diagProj2 0 * FBᴴ * (FB * diagProj2 1 * EBᴴ)
                = FB' * (diagProj2 0 * (FBᴴ * FB) * diagProj2 1) * EBᴴ := by simp only [Matrix.mul_assoc]
              _ = FB' * (diagProj2 0 * diagProj2 1) * EBᴴ := by rw [hFB.1, Matrix.mul_one]
              _ = 0 := by
                have : diagProj2 0 * diagProj2 1 = 0 := by
                  ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two]
                rw [this, Matrix.mul_zero, Matrix.zero_mul]
          rw [h11, h01, Matrix.kronecker_zero, Matrix.zero_kronecker, zero_add]
          rfl

/-- Helper: trace of a PSD matrix is a nonnegative real scalar. -/
private theorem trace_posSemidef_eq_ofReal {M : Type*} [Fintype M] [DecidableEq M]
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef) :
    ∃ r : ℝ, 0 ≤ r ∧ Matrix.trace ρ = (r : ℂ) := by
  refine ⟨∑ m : M, (ρ m m).re, ?_, ?_⟩
  · apply Finset.sum_nonneg; intro m _
    exact (Complex.nonneg_iff.mp (hρ.diag_nonneg (i := m))).1
  · simp only [Matrix.trace, Matrix.diag_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hnn := Complex.nonneg_iff.mp (hρ.diag_nonneg (i := m))
    exact Complex.ext rfl hnn.2.symm

/-- **All 4 Cases Combined — Single-Sector `P7002` Separability:**
For any `ctx : QFTContext B` and any unitary single-bus circuit `sw` whose prefixes annihilate
traceless bus operators, `Tr_B(localCircuitB sw * (ctx.ω ⊗ ρ) * (localCircuitB sw)ᴴ)` is
`IsPSDProductSum` for EVERY PSD `ρ : CMatrix B B`! -/
theorem p7002_single_sector_separable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B)
    (sw : List (LocalLetterB B))
    (hUnit : ∀ l ∈ sw, l.isUnitary)
    (hAnn : ∀ k ≤ sw.length, ∀ X : CMatrix B B, Matrix.trace X = 0 →
      partialTraceRight (localCircuitB (sw.take k) * (ctx.ω.matrix ⊗ₖ X) *
        (localCircuitB (sw.take k))ᴴ) = 0)
    (ρ : CMatrix B B) (hρ : ρ.PosSemidef) :
    IsPSDProductSum (partialTraceRight (localCircuitB sw * (ctx.ω.matrix ⊗ₖ ρ) *
      (localCircuitB sw)ᴴ)) := by
  obtain ⟨r, hr_nn, hr_tr⟩ := trace_posSemidef_eq_ofReal ρ hρ
  have hTrUnit : ∀ (W : CMatrix B B), Wᴴ * W = 1 → Matrix.trace (W * ρ * Wᴴ) = (r : ℂ) := by
    intro W hW
    calc Matrix.trace (W * ρ * Wᴴ) = Matrix.trace (Wᴴ * (W * ρ)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Wᴴ * W) * ρ) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ρ := by rw [hW, Matrix.one_mul]
      _ = (r : ℂ) := hr_tr
  have hPT_kron : ∀ (A : CMatrix Path Path) (Y : CMatrix B B),
      partialTraceRight (A ⊗ₖ Y) = Matrix.trace Y • A := by
    intro A Y; ext p q
    simp only [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.trace, Matrix.diag_apply]
    rw [← Finset.mul_sum, mul_comm]
  rcases qft_siteA_classical_or_noncommuting ctx with hCA | hNCA
  · rcases qft_siteA_classical_or_noncommuting ctx.swap with hCB | hNCB
    · -- Case (C, C)
      obtain ⟨EA, τ, hEA, hτ, hωA⟩ := hCA
      obtain ⟨EB, σ, hEB, hσ, hωB⟩ := hCB
      -- Diagonalize ω in EA ⊗ EB: ω = ∑ a b, p a b • ((EA |a⟩⟨a| EAᴴ) ⊗ (EB |b⟩⟨b| EBᴴ))
      let ω' : CMatrix Path Path := (EAᴴ ⊗ₖ EBᴴ) * ctx.ω.matrix * (EA ⊗ₖ EB)
      have hω'_pos : ω'.PosSemidef := by
        have hEq : ω' = (EAᴴ ⊗ₖ EBᴴ) * ctx.ω.matrix * (EAᴴ ⊗ₖ EBᴴ)ᴴ := by
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
        rw [hEq]; exact ctx.ω.positive.mul_mul_conjTranspose_same _
      have hω'_diag : ∀ a1 a2 b1 b2 : Qubit, (a1 ≠ a2 ∨ b1 ≠ b2) → ω' (a1, b1) (a2, b2) = 0 := by
        intro a1 a2 b1 b2 hne
        rcases hne with ha | hb
        · have hA : ω' = ∑ a : Qubit, diagProj2 a ⊗ₖ (EBᴴ * τ a * EB) := by
            dsimp only [ω']; rw [hωA, Matrix.mul_sum, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
            congr 1
            calc EAᴴ * (EA * diagProj2 a * EAᴴ) * EA
                = (EAᴴ * EA) * diagProj2 a * (EAᴴ * EA) := by simp only [Matrix.mul_assoc]
              _ = diagProj2 a := by rw [hEA.1, Matrix.one_mul, Matrix.mul_one]
          rw [hA]; simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, diagProj2, Matrix.single_apply]
          apply Finset.sum_eq_zero; intro a _
          by_cases h1 : a = a1
          · subst h1; simp [ha]
          · simp [h1]
        · have hB : ω' = ∑ b : Qubit, (EAᴴ * σ b * EA) ⊗ₖ diagProj2 b := by
            have hωB' : ctx.ω.matrix = ∑ b : Qubit, σ b ⊗ₖ (EB * diagProj2 b * EBᴴ) := by
              have h := congrArg swapPathMatrix hωB
              change swapPathMatrix (swapPathMatrix ctx.ω.matrix) = _ at h
              rw [swapPathMatrix_involutive] at h
              rw [h]
              ext ⟨x1, y1⟩ ⟨x2, y2⟩
              simp [swapPathMatrix, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_comm]
            dsimp only [ω']; rw [hωB', Matrix.mul_sum, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
            congr 1
            calc EBᴴ * (EB * diagProj2 b * EBᴴ) * EB
                = (EBᴴ * EB) * diagProj2 b * (EBᴴ * EB) := by simp only [Matrix.mul_assoc]
              _ = diagProj2 b := by rw [hEB.1, Matrix.one_mul, Matrix.mul_one]
          rw [hB]; simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, diagProj2, Matrix.single_apply]
          apply Finset.sum_eq_zero; intro b _
          by_cases h1 : b = b1
          · subst h1; simp [hb]
          · simp [h1]
      let p : Qubit → Qubit → ℝ := fun a b => (ω' (a, b) (a, b)).re
      have hp_nn : ∀ a b, 0 ≤ p a b := fun a b =>
        (Complex.nonneg_iff.mp (hω'_pos.diag_nonneg (i := (a, b)))).1
      have hp_eq : ∀ a b, (p a b : ℂ) = ω' (a, b) (a, b) := fun a b =>
        Complex.ext rfl (Complex.nonneg_iff.mp (hω'_pos.diag_nonneg (i := (a, b)))).2
      have hωCC : ctx.ω.matrix = ∑ a : Qubit, ∑ b : Qubit,
          (p a b : ℂ) • ((EA * diagProj2 a * EAᴴ) ⊗ₖ (EB * diagProj2 b * EBᴴ)) := by
        have hω'_eq : ω' = ∑ a : Qubit, ∑ b : Qubit, (p a b : ℂ) • (diagProj2 a ⊗ₖ diagProj2 b) := by
          ext ⟨a1, b1⟩ ⟨a2, b2⟩
          by_cases ha : a1 = a2
          · subst ha
            by_cases hb : b1 = b2
            · subst hb
              rw [← hp_eq a1 b1]
              simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
                diagProj2, Matrix.single_apply]
              rw [Finset.sum_eq_single a1]
              · rw [Finset.sum_eq_single b1]
                · simp
                · intro b _ hb; simp [hb]
                · intro h; exact (h (Finset.mem_univ b1)).elim
              · intro a _ ha; apply Finset.sum_eq_zero; intro b _; simp [ha]
              · intro h; exact (h (Finset.mem_univ a1)).elim
            · rw [hω'_diag a1 a1 b1 b2 (Or.inr hb)]
              symm; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
                smul_eq_mul, diagProj2, Matrix.single_apply]
              apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro b _
              by_cases h1 : b = b1
              · subst h1; simp [hb]
              · simp [h1]
          · rw [hω'_diag a1 a2 b1 b2 (Or.inl ha)]
            symm; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
              smul_eq_mul, diagProj2, Matrix.single_apply]
            apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro b _
            by_cases h1 : a = a1
            · subst h1; simp [ha]
            · simp [h1]
        calc ctx.ω.matrix = (EA ⊗ₖ EB) * ω' * (EAᴴ ⊗ₖ EBᴴ) := by
              dsimp only [ω']
              calc ctx.ω.matrix = ((EA ⊗ₖ EB) * (EAᴴ ⊗ₖ EBᴴ)) * ctx.ω.matrix * ((EA ⊗ₖ EB) * (EAᴴ ⊗ₖ EBᴴ)) := by
                    rw [← Matrix.mul_kronecker_mul, hEA.2, hEB.2, Matrix.one_kronecker_one,
                      Matrix.one_mul, Matrix.mul_one]
                _ = _ := by simp only [Matrix.mul_assoc]
          _ = (EA ⊗ₖ EB) * (∑ a : Qubit, ∑ b : Qubit, (p a b : ℂ) • (diagProj2 a ⊗ₖ diagProj2 b)) * (EAᴴ ⊗ₖ EBᴴ) := by
                rw [hω'_eq]
          _ = _ := by
                rw [Matrix.mul_sum, Matrix.sum_mul]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Matrix.mul_sum, Matrix.sum_mul]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      obtain ⟨FA, FB, W, hFA, hFB, hW, hCirc⟩ :=
        p7002_single_sector_C_C ctx EA EB hEA hEB p hp_nn hωCC sw hUnit hAnn
      have hOut : partialTraceRight (localCircuitB sw * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuitB sw)ᴴ) =
          ∑ a : Qubit, ∑ b : Qubit, ((r * p a b : ℝ) : ℂ) •
            ((FA * diagProj2 a * FAᴴ) ⊗ₖ (FB * diagProj2 b * FBᴴ)) := by
        -- Use exact orthogonality of EA and EB projectors
        have hDiagMul : ∀ (E : CMatrix Qubit Qubit), Eᴴ * E = 1 → ∀ (i j : Qubit),
            diagProj2 i * (Eᴴ * E) * diagProj2 j = if i = j then diagProj2 i else 0 := by
          intro E hE i j; rw [hE, Matrix.mul_one]
          ext x y; fin_cases i <;> fin_cases j <;> fin_cases x <;> fin_cases y <;>
            simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two]
        have hState : localCircuitB sw * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuitB sw)ᴴ =
            ∑ a : Qubit, ∑ b : Qubit, (p a b : ℂ) •
              (((FA * diagProj2 a * FAᴴ) ⊗ₖ (FB * diagProj2 b * FBᴴ)) ⊗ₖ (W a b * ρ * (W a b)ᴴ)) := by
          rw [hCirc, hωCC, Matrix.conjTranspose_sum]
          have hωρ : (∑ a : Qubit, ∑ b : Qubit,
                (p a b : ℂ) • ((EA * diagProj2 a * EAᴴ) ⊗ₖ (EB * diagProj2 b * EBᴴ))) ⊗ₖ ρ =
              ∑ a : Qubit, ∑ b : Qubit,
                (p a b : ℂ) • (((EA * diagProj2 a * EAᴴ) ⊗ₖ (EB * diagProj2 b * EBᴴ)) ⊗ₖ ρ) := by
            ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
            simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
              Finset.sum_mul, mul_assoc]
          rw [hωρ, Matrix.sum_mul]
          have hS1 : ∀ a1 : Qubit,
              (∑ b1 : Qubit, ((FA * diagProj2 a1 * EAᴴ) ⊗ₖ (FB * diagProj2 b1 * EBᴴ)) ⊗ₖ W a1 b1) *
                (∑ a : Qubit, ∑ b : Qubit,
                  (p a b : ℂ) • (((EA * diagProj2 a * EAᴴ) ⊗ₖ (EB * diagProj2 b * EBᴴ)) ⊗ₖ ρ)) =
              ∑ b1 : Qubit, (p a1 b1 : ℂ) •
                (((FA * diagProj2 a1 * EAᴴ) ⊗ₖ (FB * diagProj2 b1 * EBᴴ)) ⊗ₖ (W a1 b1 * ρ)) := by
            intro a1; rw [Matrix.sum_mul]
            refine Finset.sum_congr rfl fun b1 _ => ?_
            rw [Matrix.mul_sum, Finset.sum_eq_single a1]
            · rw [Matrix.mul_sum, Finset.sum_eq_single b1]
              · rw [Matrix.mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
                congr 1; congr 1; congr 1
                · calc FA * diagProj2 a1 * EAᴴ * (EA * diagProj2 a1 * EAᴴ)
                      = FA * (diagProj2 a1 * (EAᴴ * EA) * diagProj2 a1) * EAᴴ := by simp only [Matrix.mul_assoc]
                    _ = FA * diagProj2 a1 * EAᴴ := by rw [hDiagMul EA hEA.1 a1 a1, if_pos rfl]
                · calc FB * diagProj2 b1 * EBᴴ * (EB * diagProj2 b1 * EBᴴ)
                      = FB * (diagProj2 b1 * (EBᴴ * EB) * diagProj2 b1) * EBᴴ := by simp only [Matrix.mul_assoc]
                    _ = FB * diagProj2 b1 * EBᴴ := by rw [hDiagMul EB hEB.1 b1 b1, if_pos rfl]
              · intro b _ hb
                rw [Matrix.mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
                have h0 : FB * diagProj2 b1 * EBᴴ * (EB * diagProj2 b * EBᴴ) = 0 := by
                  calc FB * diagProj2 b1 * EBᴴ * (EB * diagProj2 b * EBᴴ)
                      = FB * (diagProj2 b1 * (EBᴴ * EB) * diagProj2 b) * EBᴴ := by simp only [Matrix.mul_assoc]
                    _ = 0 := by rw [hDiagMul EB hEB.1 b1 b, if_neg (Ne.symm hb), Matrix.mul_zero, Matrix.zero_mul]
                rw [h0, Matrix.kronecker_zero, Matrix.zero_kronecker, smul_zero]
              · intro h; exact (h (Finset.mem_univ b1)).elim
            · intro a _ ha
              rw [Matrix.mul_sum]; apply Finset.sum_eq_zero; intro b _
              rw [Matrix.mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
              have h0 : FA * diagProj2 a1 * EAᴴ * (EA * diagProj2 a * EAᴴ) = 0 := by
                calc FA * diagProj2 a1 * EAᴴ * (EA * diagProj2 a * EAᴴ)
                    = FA * (diagProj2 a1 * (EAᴴ * EA) * diagProj2 a) * EAᴴ := by simp only [Matrix.mul_assoc]
                  _ = 0 := by rw [hDiagMul EA hEA.1 a1 a, if_neg (Ne.symm ha), Matrix.mul_zero, Matrix.zero_mul]
              rw [h0, Matrix.zero_kronecker, Matrix.zero_kronecker, smul_zero]
            · intro h; exact (h (Finset.mem_univ a1)).elim
          simp_rw [hS1]
          rw [Matrix.sum_mul]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [Matrix.sum_mul]
          refine Finset.sum_congr rfl fun b1 _ => ?_
          rw [Matrix.mul_sum, Finset.sum_eq_single a1]
          · rw [Matrix.conjTranspose_sum, Matrix.mul_sum, Finset.sum_eq_single b1]
            · rw [Matrix.smul_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
                ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
              congr 1; congr 1; congr 1
              · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                  (diagProj2_herm a1).eq]
                calc FA * diagProj2 a1 * EAᴴ * (EA * (diagProj2 a1 * FAᴴ))
                    = FA * (diagProj2 a1 * (EAᴴ * EA) * diagProj2 a1) * FAᴴ := by simp only [Matrix.mul_assoc]
                  _ = FA * diagProj2 a1 * FAᴴ := by rw [hDiagMul EA hEA.1 a1 a1, if_pos rfl]
              · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                  (diagProj2_herm b1).eq]
                calc FB * diagProj2 b1 * EBᴴ * (EB * (diagProj2 b1 * FBᴴ))
                    = FB * (diagProj2 b1 * (EBᴴ * EB) * diagProj2 b1) * FBᴴ := by simp only [Matrix.mul_assoc]
                  _ = FB * diagProj2 b1 * FBᴴ := by rw [hDiagMul EB hEB.1 b1 b1, if_pos rfl]
            · intro b2 _ hb2
              rw [Matrix.smul_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
                ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
              have h0 : FB * diagProj2 b1 * EBᴴ * (FB * diagProj2 b2 * EBᴴ)ᴴ = 0 := by
                rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                  (diagProj2_herm b2).eq]
                calc FB * diagProj2 b1 * EBᴴ * (EB * (diagProj2 b2 * FBᴴ))
                    = FB * (diagProj2 b1 * (EBᴴ * EB) * diagProj2 b2) * FBᴴ := by simp only [Matrix.mul_assoc]
                  _ = 0 := by rw [hDiagMul EB hEB.1 b1 b2, if_neg (Ne.symm hb2), Matrix.mul_zero, Matrix.zero_mul]
              rw [h0, Matrix.kronecker_zero, Matrix.zero_kronecker, smul_zero]
            · intro h; exact (h (Finset.mem_univ b1)).elim
          · intro a2 _ ha2
            rw [Matrix.conjTranspose_sum, Matrix.mul_sum]; apply Finset.sum_eq_zero; intro b2 _
            rw [Matrix.smul_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
              ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
            have h0 : FA * diagProj2 a1 * EAᴴ * (FA * diagProj2 a2 * EAᴴ)ᴴ = 0 := by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                (diagProj2_herm a2).eq]
              calc FA * diagProj2 a1 * EAᴴ * (EA * (diagProj2 a2 * FAᴴ))
                  = FA * (diagProj2 a1 * (EAᴴ * EA) * diagProj2 a2) * FAᴴ := by simp only [Matrix.mul_assoc]
                _ = 0 := by rw [hDiagMul EA hEA.1 a1 a2, if_neg (Ne.symm ha2), Matrix.mul_zero, Matrix.zero_mul]
            rw [h0, Matrix.zero_kronecker, Matrix.zero_kronecker, smul_zero]
          · intro h; exact (h (Finset.mem_univ a1)).elim
        rw [hState]
        ext x y
        simp only [partialTraceRight, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.kroneckerMap_apply, Complex.ofReal_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hT := hTrUnit (W a b) (hW a b).1
        simp only [Matrix.trace, Matrix.diag_apply] at hT
        calc ∑ m : B, (p a b : ℂ) * ((FA * diagProj2 a * FAᴴ) x.1 y.1 *
              (FB * diagProj2 b * FBᴴ) x.2 y.2 * (W a b * ρ * (W a b)ᴴ) m m)
            = (∑ m : B, (W a b * ρ * (W a b)ᴴ) m m) *
                ((p a b : ℂ) * ((FA * diagProj2 a * FAᴴ) x.1 y.1 * (FB * diagProj2 b * FBᴴ) x.2 y.2)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
          _ = _ := by rw [hT]; ring
      rw [hOut, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have hTerm : ∀ a b : Qubit,
          IsPSDProductSum (((r * p a b : ℝ) : ℂ) •
            ((FA * diagProj2 a * FAᴴ) ⊗ₖ (FB * diagProj2 b * FBᴴ))) := by
        intro a b
        have h1 : IsPSDProductSum ((FA * diagProj2 a * FAᴴ) ⊗ₖ (FB * diagProj2 b * FBᴴ)) :=
          isPSDProductSum_single ((diagProj2_pos a).mul_mul_conjTranspose_same FA)
            ((diagProj2_pos b).mul_mul_conjTranspose_same FB)
        simpa only [Complex.real_smul] using isPSDProductSum_smul (mul_nonneg hr_nn (hp_nn a b)) h1
      exact isPSDProductSum_add (isPSDProductSum_add (hTerm 0 0) (hTerm 0 1))
        (isPSDProductSum_add (hTerm 1 0) (hTerm 1 1))
    · -- Case (C, NC)
      obtain ⟨EA, τ, hEA, hτ, hωA⟩ := hCA
      obtain ⟨FA, UB, WA, hFA, hUB, hWA, hCirc⟩ :=
        p7002_single_sector_C_NC ctx.ω.matrix EA hEA τ hτ hωA hNCB sw hUnit hAnn
      have hState : localCircuitB sw * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuitB sw)ᴴ =
          ∑ a : Qubit, ((FA * diagProj2 a * FAᴴ) ⊗ₖ (UB * τ a * UBᴴ)) ⊗ₖ (WA a * ρ * (WA a)ᴴ) := by
        have hDiagMul : ∀ i j : Qubit,
            diagProj2 i * (EAᴴ * EA) * diagProj2 j = if i = j then diagProj2 i else 0 := by
          intro i j; rw [hEA.1, Matrix.mul_one]
          ext x y; fin_cases i <;> fin_cases j <;> fin_cases x <;> fin_cases y <;>
            simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hCirc, hωA, Matrix.conjTranspose_sum]
        have hωρ : (∑ a : Qubit, (EA * diagProj2 a * EAᴴ) ⊗ₖ τ a) ⊗ₖ ρ =
            ∑ a : Qubit, ((EA * diagProj2 a * EAᴴ) ⊗ₖ τ a) ⊗ₖ ρ := by
          ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
          simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
        rw [hωρ, Matrix.sum_mul]
        have hS1 : ∀ a1 : Qubit,
            (((FA * diagProj2 a1 * EAᴴ) ⊗ₖ UB) ⊗ₖ WA a1) *
              (∑ a : Qubit, ((EA * diagProj2 a * EAᴴ) ⊗ₖ τ a) ⊗ₖ ρ) =
            (((FA * diagProj2 a1 * EAᴴ) ⊗ₖ (UB * τ a1)) ⊗ₖ (WA a1 * ρ)) := by
          intro a1; rw [Matrix.mul_sum, Finset.sum_eq_single a1]
          · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
            congr 1; congr 1
            calc FA * diagProj2 a1 * EAᴴ * (EA * diagProj2 a1 * EAᴴ)
                = FA * (diagProj2 a1 * (EAᴴ * EA) * diagProj2 a1) * EAᴴ := by simp only [Matrix.mul_assoc]
              _ = FA * diagProj2 a1 * EAᴴ := by rw [hDiagMul a1 a1, if_pos rfl]
          · intro a _ ha
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
            have h0 : FA * diagProj2 a1 * EAᴴ * (EA * diagProj2 a * EAᴴ) = 0 := by
              calc FA * diagProj2 a1 * EAᴴ * (EA * diagProj2 a * EAᴴ)
                  = FA * (diagProj2 a1 * (EAᴴ * EA) * diagProj2 a) * EAᴴ := by simp only [Matrix.mul_assoc]
                _ = 0 := by rw [hDiagMul a1 a, if_neg (Ne.symm ha), Matrix.mul_zero, Matrix.zero_mul]
            rw [h0, Matrix.zero_kronecker, Matrix.zero_kronecker]
          · intro h; exact (h (Finset.mem_univ a1)).elim
        simp_rw [hS1, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Matrix.mul_sum, Finset.sum_eq_single a1]
        · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          congr 1; congr 1
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            (diagProj2_herm a1).eq]
          calc FA * diagProj2 a1 * EAᴴ * (EA * (diagProj2 a1 * FAᴴ))
              = FA * (diagProj2 a1 * (EAᴴ * EA) * diagProj2 a1) * FAᴴ := by simp only [Matrix.mul_assoc]
            _ = FA * diagProj2 a1 * FAᴴ := by rw [hDiagMul a1 a1, if_pos rfl]
        · intro a2 _ ha2
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          have h0 : FA * diagProj2 a1 * EAᴴ * (FA * diagProj2 a2 * EAᴴ)ᴴ = 0 := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              (diagProj2_herm a2).eq]
            calc FA * diagProj2 a1 * EAᴴ * (EA * (diagProj2 a2 * FAᴴ))
                = FA * (diagProj2 a1 * (EAᴴ * EA) * diagProj2 a2) * FAᴴ := by simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hDiagMul a1 a2, if_neg (Ne.symm ha2), Matrix.mul_zero, Matrix.zero_mul]
          rw [h0, Matrix.zero_kronecker, Matrix.zero_kronecker]
        · intro h; exact (h (Finset.mem_univ a1)).elim
      have hOut : partialTraceRight (localCircuitB sw * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuitB sw)ᴴ) =
          r • (((FA * diagProj2 0 * FAᴴ) ⊗ₖ (UB * τ 0 * UBᴴ)) +
               ((FA * diagProj2 1 * FAᴴ) ⊗ₖ (UB * τ 1 * UBᴴ))) := by
        rw [hState]
        ext x y
        simp only [partialTraceRight, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply,
          Complex.real_smul, Matrix.kroneckerMap_apply, Fin.sum_univ_two]
        rw [Finset.sum_add_distrib]
        have hT0 := hTrUnit (WA 0) (hWA 0).1
        have hT1 := hTrUnit (WA 1) (hWA 1).1
        simp only [Matrix.trace, Matrix.diag_apply] at hT0 hT1
        rw [← Finset.mul_sum, ← Finset.mul_sum, hT0, hT1]; ring
      rw [hOut]
      exact isPSDProductSum_smul hr_nn (isPSDProductSum_add
        (isPSDProductSum_single ((diagProj2_pos 0).mul_mul_conjTranspose_same FA)
          ((hτ 0).mul_mul_conjTranspose_same UB))
        (isPSDProductSum_single ((diagProj2_pos 1).mul_mul_conjTranspose_same FA)
          ((hτ 1).mul_mul_conjTranspose_same UB)))
  · rcases qft_siteA_classical_or_noncommuting ctx.swap with hCB | hNCB
    · -- Case (NC, C): apply Case (C, NC) to ctx.swap and sw.map LocalLetterB.swap!
      obtain ⟨EB, σ, hEB, hσ, hωB⟩ := hCB
      have hNC_swap : HasTwoNonCommutingInSpanA (swapPathMatrix ctx.swap.ω.matrix) := by
        change HasTwoNonCommutingInSpanA (swapPathMatrix (swapPathMatrix ctx.ω.matrix))
        rwa [swapPathMatrix_involutive]
      have hUnit_sw : ∀ l ∈ sw.map LocalLetterB.swap, l.isUnitary := by
        intro l hl
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
        have hux := hUnit x hx
        cases x with
        | siteA U => exact hux
        | siteB U => exact hux
      have hAnn_sw : ∀ k ≤ (sw.map LocalLetterB.swap).length, ∀ X : CMatrix B B, Matrix.trace X = 0 →
          partialTraceRight (localCircuitB ((sw.map LocalLetterB.swap).take k) *
            (ctx.swap.ω.matrix ⊗ₖ X) * (localCircuitB ((sw.map LocalLetterB.swap).take k))ᴴ) = 0 := by
        intro k hk X hX
        rw [List.length_map] at hk
        rw [← List.map_take, ← localCircuitB_swap]
        have hEq : partialTraceRight (swapWholeMatrix (localCircuitB (sw.take k)) *
            (swapPathMatrix ctx.ω.matrix ⊗ₖ X) * (swapWholeMatrix (localCircuitB (sw.take k)))ᴴ) =
            swapPathMatrix (partialTraceRight (localCircuitB (sw.take k) * (ctx.ω.matrix ⊗ₖ X) *
              (localCircuitB (sw.take k))ᴴ)) := by
          rw [← swapWholeMatrix_conjTranspose]
          have hIn : swapWholeMatrix (localCircuitB (sw.take k)) * (swapPathMatrix ctx.ω.matrix ⊗ₖ X) *
              swapWholeMatrix (localCircuitB (sw.take k))ᴴ =
              swapWholeMatrix (localCircuitB (sw.take k) * (ctx.ω.matrix ⊗ₖ X) *
                (localCircuitB (sw.take k))ᴴ) := by
            rw [swapWholeMatrix_mul, swapWholeMatrix_mul]; rfl
          rw [hIn]
          ext ⟨a1, b1⟩ ⟨a2, b2⟩
          simp [partialTraceRight, swapPathMatrix, swapWholeMatrix, swapWholeEquiv]
        change partialTraceRight (swapWholeMatrix (localCircuitB (sw.take k)) *
            (swapPathMatrix ctx.ω.matrix ⊗ₖ X) * (swapWholeMatrix (localCircuitB (sw.take k)))ᴴ) = 0
        rw [hEq, hAnn k hk X hX]; ext p q; rfl
      obtain ⟨FB, UA, WB, hFB, hUA, hWB, hCirc⟩ :=
        p7002_single_sector_C_NC ctx.swap.ω.matrix EB hEB σ hσ hωB hNC_swap
          (sw.map LocalLetterB.swap) hUnit_sw hAnn_sw
      have hSwapOut : swapPathMatrix (partialTraceRight (localCircuitB sw * (ctx.ω.matrix ⊗ₖ ρ) *
            (localCircuitB sw)ᴴ)) =
          partialTraceRight (localCircuitB (sw.map LocalLetterB.swap) * (ctx.swap.ω.matrix ⊗ₖ ρ) *
            (localCircuitB (sw.map LocalLetterB.swap))ᴴ) := by
        rw [← localCircuitB_swap, ← swapWholeMatrix_conjTranspose]
        have hIn : swapWholeMatrix (localCircuitB sw) * (ctx.swap.ω.matrix ⊗ₖ ρ) *
            swapWholeMatrix (localCircuitB sw)ᴴ =
            swapWholeMatrix (localCircuitB sw * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuitB sw)ᴴ) := by
          rw [swapWholeMatrix_mul, swapWholeMatrix_mul]; rfl
        rw [hIn]
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp [partialTraceRight, swapPathMatrix, swapWholeMatrix, swapWholeEquiv]
      -- Compute the swapped output directly using hCirc (same 20-line formula as (C, NC)), then swap back!
      have hDiagMul : ∀ i j : Qubit,
          diagProj2 i * (EBᴴ * EB) * diagProj2 j = if i = j then diagProj2 i else 0 := by
        intro i j; rw [hEB.1, Matrix.mul_one]
        ext x y; fin_cases i <;> fin_cases j <;> fin_cases x <;> fin_cases y <;>
          simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two]
      have hState : localCircuitB (sw.map LocalLetterB.swap) * (ctx.swap.ω.matrix ⊗ₖ ρ) *
          (localCircuitB (sw.map LocalLetterB.swap))ᴴ =
          ∑ b : Qubit, ((FB * diagProj2 b * FBᴴ) ⊗ₖ (UA * σ b * UAᴴ)) ⊗ₖ (WB b * ρ * (WB b)ᴴ) := by
        rw [hCirc, hωB, Matrix.conjTranspose_sum]
        have hωρ : (∑ b : Qubit, (EB * diagProj2 b * EBᴴ) ⊗ₖ σ b) ⊗ₖ ρ =
            ∑ b : Qubit, ((EB * diagProj2 b * EBᴴ) ⊗ₖ σ b) ⊗ₖ ρ := by
          ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
          simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
        rw [hωρ, Matrix.sum_mul]
        have hS1 : ∀ b1 : Qubit,
            (((FB * diagProj2 b1 * EBᴴ) ⊗ₖ UA) ⊗ₖ WB b1) *
              (∑ b : Qubit, ((EB * diagProj2 b * EBᴴ) ⊗ₖ σ b) ⊗ₖ ρ) =
            (((FB * diagProj2 b1 * EBᴴ) ⊗ₖ (UA * σ b1)) ⊗ₖ (WB b1 * ρ)) := by
          intro b1; rw [Matrix.mul_sum, Finset.sum_eq_single b1]
          · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
            congr 1; congr 1
            calc FB * diagProj2 b1 * EBᴴ * (EB * diagProj2 b1 * EBᴴ)
                = FB * (diagProj2 b1 * (EBᴴ * EB) * diagProj2 b1) * EBᴴ := by simp only [Matrix.mul_assoc]
              _ = FB * diagProj2 b1 * EBᴴ := by rw [hDiagMul b1 b1, if_pos rfl]
          · intro b _ hb
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
            have h0 : FB * diagProj2 b1 * EBᴴ * (EB * diagProj2 b * EBᴴ) = 0 := by
              calc FB * diagProj2 b1 * EBᴴ * (EB * diagProj2 b * EBᴴ)
                  = FB * (diagProj2 b1 * (EBᴴ * EB) * diagProj2 b) * EBᴴ := by simp only [Matrix.mul_assoc]
                _ = 0 := by rw [hDiagMul b1 b, if_neg (Ne.symm hb), Matrix.mul_zero, Matrix.zero_mul]
            rw [h0, Matrix.zero_kronecker, Matrix.zero_kronecker]
          · intro h; exact (h (Finset.mem_univ b1)).elim
        simp_rw [hS1, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun b1 _ => ?_
        rw [Matrix.mul_sum, Finset.sum_eq_single b1]
        · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          congr 1; congr 1
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            (diagProj2_herm b1).eq]
          calc FB * diagProj2 b1 * EBᴴ * (EB * (diagProj2 b1 * FBᴴ))
              = FB * (diagProj2 b1 * (EBᴴ * EB) * diagProj2 b1) * FBᴴ := by simp only [Matrix.mul_assoc]
            _ = FB * diagProj2 b1 * FBᴴ := by rw [hDiagMul b1 b1, if_pos rfl]
        · intro b2 _ hb2
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          have h0 : FB * diagProj2 b1 * EBᴴ * (FB * diagProj2 b2 * EBᴴ)ᴴ = 0 := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              (diagProj2_herm b2).eq]
            calc FB * diagProj2 b1 * EBᴴ * (EB * (diagProj2 b2 * FBᴴ))
                = FB * (diagProj2 b1 * (EBᴴ * EB) * diagProj2 b2) * FBᴴ := by simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hDiagMul b1 b2, if_neg (Ne.symm hb2), Matrix.mul_zero, Matrix.zero_mul]
          rw [h0, Matrix.zero_kronecker, Matrix.zero_kronecker]
        · intro h; exact (h (Finset.mem_univ b1)).elim
      have hSwappedSep : IsPSDProductSum (swapPathMatrix (partialTraceRight (localCircuitB sw *
          (ctx.ω.matrix ⊗ₖ ρ) * (localCircuitB sw)ᴴ))) := by
        rw [hSwapOut, hState]
        have hOut : partialTraceRight (∑ b : Qubit,
              ((FB * diagProj2 b * FBᴴ) ⊗ₖ (UA * σ b * UAᴴ)) ⊗ₖ (WB b * ρ * (WB b)ᴴ)) =
            r • (((FB * diagProj2 0 * FBᴴ) ⊗ₖ (UA * σ 0 * UAᴴ)) +
                 ((FB * diagProj2 1 * FBᴴ) ⊗ₖ (UA * σ 1 * UAᴴ))) := by
          ext x y
          simp only [partialTraceRight, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply,
            Complex.real_smul, Matrix.kroneckerMap_apply, Fin.sum_univ_two]
          rw [Finset.sum_add_distrib]
          have hT0 := hTrUnit (WB 0) (hWB 0).1
          have hT1 := hTrUnit (WB 1) (hWB 1).1
          simp only [Matrix.trace, Matrix.diag_apply] at hT0 hT1
          rw [← Finset.mul_sum, ← Finset.mul_sum, hT0, hT1]; ring
        rw [hOut]
        exact isPSDProductSum_smul hr_nn (isPSDProductSum_add
          (isPSDProductSum_single ((diagProj2_pos 0).mul_mul_conjTranspose_same FB)
            ((hσ 0).mul_mul_conjTranspose_same UA))
          (isPSDProductSum_single ((diagProj2_pos 1).mul_mul_conjTranspose_same FB)
            ((hσ 1).mul_mul_conjTranspose_same UA)))
      simpa only [swapPathMatrix_involutive] using isPSDProductSum_swap hSwappedSep
    · -- Case (NC, NC)
      obtain ⟨UA, UB, WB, hUA, hUB, hWB, hCirc⟩ :=
        p7002_single_sector_NC_NC ctx.ω.matrix hNCA hNCB sw hUnit hAnn
      have hOut : partialTraceRight (localCircuitB sw * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuitB sw)ᴴ) =
          r • ((UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ) := by
        rw [hCirc, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, hPT_kron, hTrUnit WB hWB.1]
        rfl
      rw [hOut]
      exact isPSDProductSum_smul hr_nn (isPSDProductSum_conj_local UA UB
        (isPSDProductSum_of_separable ctx.hSep))

/-- **Master Section 2B Theorem (`P7002` Complete Transported-Order Closure):**
For any `ctx : QFTContext B` and any local word `word` whose letters lie in `ctx.G` and whose
prefixes ALL satisfy `TransportsOrder`, the terminal AB marginal on EVERY PSD mediator state `ρ_M`
is `IsPSDProductSum` (hence PPT, contradicting `GIE+`)! -/
theorem qft_transported_order_separable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B)
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hTrans : TransportsOrderPrefixes word)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    IsPSDProductSum (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) *
      (localCircuit word)ᴴ)) := by
  have hUnit : ∀ l ∈ word, l.isUnitary := fun l hl => LocalLetter.isUnitary_of_mem_G ctx l (hMem l hl)
  obtain ⟨sw, hLen, hUnit_sw, hFrame⟩ := sector_decouple_word word hUnit hTrans
  -- Every prefix of word lies in ctx.G
  have hPrefixMem : ∀ k ≤ word.length, localCircuit (word.take k) ∈ ctx.G := by
    have hSub : ∀ ws : List (LocalLetter B), (∀ l ∈ ws, l.toMatrix ∈ ctx.G) → localCircuit ws ∈ ctx.G := by
      intro ws hws
      induction ws with
      | nil => exact ctx.hG_one
      | cons l s ih =>
        exact ctx.hG_mul _ (ih (fun x hx => hws x (List.mem_cons_of_mem l hx))) _
          (hws l (List.mem_cons_self ..))
    intro k _
    exact hSub (word.take k) (fun l hl => hMem l (List.mem_of_mem_take hl))
  -- Therefore every prefix of each single-bus sector word sw c annihilates traceless bus X!
  have hSectorAnn : ∀ c : Qubit, ∀ k ≤ (sw c).length, ∀ X : CMatrix B B, Matrix.trace X = 0 →
      partialTraceRight (localCircuitB ((sw c).take k) * (ctx.ω.matrix ⊗ₖ X) *
        (localCircuitB ((sw c).take k))ᴴ) = 0 := by
    intro c k hk X hX
    rw [hLen c] at hk
    obtain ⟨Ek, hEk, hFk⟩ := hFrame k hk
    rw [← partialTraceRight_of_sector_frame (localCircuit (word.take k)) Ek hEk
      (fun c' => localCircuitB ((sw c').take k)) hFk ctx.ω.matrix c X]
    apply ctx.hAnn _ (hPrefixMem k hk) (diagProj2 c ⊗ₖ X)
    intro c'
    have hMul : orderProj c' * (diagProj2 c ⊗ₖ X) =
        (if c' = c then diagProj2 c else 0) ⊗ₖ X := by
      have hOP : orderProj c' = diagProj2 c' ⊗ₖ (1 : CMatrix B B) := by
        ext ⟨i1, b1⟩ ⟨i2, b2⟩
        simp only [orderProj, Matrix.diagonal_apply, diagProj2, Matrix.kroneckerMap_apply,
          Matrix.single_apply, Matrix.one_apply, Prod.mk.injEq]
        by_cases h1 : c' = i1 <;> by_cases h2 : c' = i2 <;> by_cases hb : b1 = b2
        · subst h1; subst h2; subst hb; simp
        · simp [hb]
        · subst h1; simp [h2]
        · simp [hb]
        · subst h2; simp [h1, Ne.symm h1]
        · simp [hb]
        · by_cases hi : i1 = i2 <;> simp [h1, h2, Ne.symm h2, hi]
        · simp [hb]
      rw [hOP, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      congr 1
      ext i j; fin_cases c' <;> fin_cases c <;> fin_cases i <;> fin_cases j <;>
        simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hMul]
    by_cases hcc : c' = c
    · subst hcc
      simp only [ite_true, Matrix.trace, Matrix.diag_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, show (∑ b : B, X b b) = Matrix.trace X from rfl, hX, mul_zero,
        Finset.sum_const_zero]
    · simp [hcc]
  -- Split ρM into diagonal order blocks ρ_0, ρ_1 (both PSD) plus an off-diagonal X_off (annihilated by ctx.hAnn)!
  let ρc : Qubit → CMatrix B B := fun c b1 b2 => ρM (c, b1) (c, b2)
  have hρc_pos : ∀ c, (ρc c).PosSemidef := by
    intro c
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext b1 b2
      have h := congrFun (congrFun hρM.isHermitian.eq (c, b1)) (c, b2)
      simpa only [ρc, Matrix.conjTranspose_apply] using h
    · intro v
      let w : Qubit × B → ℂ := fun p => if p.1 = c then v p.2 else 0
      have hnn := hρM.dotProduct_mulVec_nonneg w
      have hEq : star w ⬝ᵥ ρM.mulVec w = star v ⬝ᵥ (ρc c).mulVec v := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, w, ρc, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single c]
        · refine Finset.sum_congr rfl fun b1 _ => ?_
          simp only [ite_true]; congr 1
          rw [Finset.sum_eq_single c]
          · simp
          · intro x _ hx; simp [hx]
          · intro h; exact (h (Finset.mem_univ c)).elim
        · intro x _ hx; simp [hx]
        · intro h; exact (h (Finset.mem_univ c)).elim
      rwa [hEq] at hnn
  let X_off : CMatrix (Qubit × B) (Qubit × B) :=
    ρM - (diagProj2 0 ⊗ₖ ρc 0 + diagProj2 1 ⊗ₖ ρc 1)
  have hXoff_tr : ∀ c : Qubit, Matrix.trace (orderProj c * X_off) = 0 := by
    intro c
    rw [trace_orderProj_mul]
    apply Finset.sum_eq_zero; intro b _
    fin_cases c <;> simp [X_off, ρc, diagProj2]
  have hAnn_off : partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ X_off) *
      (localCircuit word)ᴴ) = 0 := by
    have hWmem : localCircuit word ∈ ctx.G := by
      have h := hPrefixMem word.length le_rfl
      rwa [List.take_length] at h
    exact ctx.hAnn _ hWmem X_off hXoff_tr
  have hDecomp : partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ) =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ (diagProj2 0 ⊗ₖ ρc 0)) * (localCircuit word)ᴴ) +
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ (diagProj2 1 ⊗ₖ ρc 1)) * (localCircuit word)ᴴ) := by
    have hρM_eq : ρM = diagProj2 0 ⊗ₖ ρc 0 + diagProj2 1 ⊗ₖ ρc 1 + X_off := by
      dsimp only [X_off]; abel
    have hPT_add : ∀ A1 A2 : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)),
        partialTraceRight (A1 + A2) = partialTraceRight A1 + partialTraceRight A2 := by
      intro A1 A2; ext p q; simp [partialTraceRight, Finset.sum_add_distrib]
    have hKron_add : ∀ M1 M2 : CMatrix (Qubit × B) (Qubit × B),
        ctx.ω.matrix ⊗ₖ (M1 + M2) = ctx.ω.matrix ⊗ₖ M1 + ctx.ω.matrix ⊗ₖ M2 := by
      intro M1 M2; ext ⟨p1, m1⟩ ⟨p2, m2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.add_apply]; ring
    conv_lhs => rw [hρM_eq, hKron_add, hKron_add, Matrix.mul_add, Matrix.mul_add,
      Matrix.add_mul, Matrix.add_mul, hPT_add, hPT_add, hAnn_off, add_zero]
  obtain ⟨Ef, hEf, hFf⟩ := hFrame word.length le_rfl
  have hFf' : ∀ (p q : Path) (c1 c2 : Qubit) (b1 b2 : B),
      (((1 : CMatrix Path Path) ⊗ₖ Efᴴ) * localCircuit word) (p, (c1, b1)) (q, (c2, b2)) =
        if c1 = c2 then localCircuitB (sw c1) (p, b1) (q, b2) else 0 := by
    intro p q c1 c2 b1 b2
    have h := hFf p q c1 c2 b1 b2
    rw [List.take_length, show (sw c1).take word.length = sw c1 from by rw [← hLen c1]; exact List.take_length] at h
    exact h
  rw [hDecomp,
    partialTraceRight_of_sector_frame (localCircuit word) Ef hEf (fun c => localCircuitB (sw c)) hFf' ctx.ω.matrix 0 (ρc 0),
    partialTraceRight_of_sector_frame (localCircuit word) Ef hEf (fun c => localCircuitB (sw c)) hFf' ctx.ω.matrix 1 (ρc 1)]
  exact isPSDProductSum_add
    (p7002_single_sector_separable ctx (sw 0) (hUnit_sw 0) (hSectorAnn 0) (ρc 0) (hρc_pos 0))
    (p7002_single_sector_separable ctx (sw 1) (hUnit_sw 1) (hSectorAnn 1) (ρc 1) (hρc_pos 1))

end P7002TransportedOrder


/-! ### Section 3: Operator-Schmidt Rank-1 (Product State) Closure -/

section QFTProductExclusion

private theorem qubit_eq_zero_or_one (a : Qubit) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-- Spectral decomposition of a `2 × 2` PSD matrix `σ = p₀ • (E |0⟩⟨0| Eᴴ) + p₁ • (E |1⟩⟨1| Eᴴ)`
with `E` unitary and `0 ≤ p₀, 0 ≤ p₁`. -/
theorem exists_orthonormal_eigenbasis_psd_qubit (σ : CMatrix Qubit Qubit) (hσ : σ.PosSemidef) :
    ∃ (E : CMatrix Qubit Qubit) (p0 p1 : ℝ),
      Eᴴ * E = 1 ∧ E * Eᴴ = 1 ∧ 0 ≤ p0 ∧ 0 ≤ p1 ∧
      σ = (p0 : ℂ) • (E * diagProj2 0 * Eᴴ) + (p1 : ℂ) • (E * diagProj2 1 * Eᴴ) := by
  let hH := hσ.isHermitian
  let E : CMatrix Qubit Qubit := (hH.eigenvectorUnitary : CMatrix Qubit Qubit)
  have hE1 : Eᴴ * E = 1 := by
    simpa only [E, Matrix.star_eq_conjTranspose] using (Unitary.coe_star_mul_self hH.eigenvectorUnitary)
  have hE2 : E * Eᴴ = 1 := mul_eq_one_comm.mp hE1
  refine ⟨E, hH.eigenvalues 0, hH.eigenvalues 1, hE1, hE2, hσ.eigenvalues_nonneg 0,
    hσ.eigenvalues_nonneg 1, ?_⟩
  have hspec : σ = E * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Eᴴ := by
    simpa only [E, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hDiag : Matrix.diagonal (fun i : Qubit => (hH.eigenvalues i : ℂ)) =
      (hH.eigenvalues 0 : ℂ) • diagProj2 0 + (hH.eigenvalues 1 : ℂ) • diagProj2 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2]
  conv_lhs => rw [hspec, hDiag]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]

/-- Any finite family of pairwise orthogonal nonzero vectors in `κ → ℂ` has cardinality at most
`Fintype.card κ`. Replaces all Choi-matrix / `Matrix.rank` machinery in 15 lines! -/
theorem card_le_of_pairwise_orthogonal_nonzero {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (v : ι → κ → ℂ)
    (hNonzero : ∀ i, star (v i) ⬝ᵥ v i ≠ 0)
    (hOrth : ∀ i j, i ≠ j → star (v i) ⬝ᵥ v j = 0) :
    Fintype.card ι ≤ Fintype.card κ := by
  have hLI : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : star (v i) ⬝ᵥ (∑ j : ι, c j • v j) = 0 := by rw [hc, dotProduct_zero]
    have h1 : star (v i) ⬝ᵥ (∑ j : ι, c j • v j) = c i * (star (v i) ⬝ᵥ v i) := by
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun k _ => by ring
      · intro j _ hji
        have ho := hOrth i j (Ne.symm hji)
        simp only [dotProduct] at ho
        calc ∑ x : κ, star (v i) x * (c j * v j x)
            = c j * ∑ x : κ, star (v i) x * v j x := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
          _ = 0 := by rw [ho, mul_zero]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [h1] at h0
    exact (mul_eq_zero.mp h0).resolve_right (hNonzero i)
  exact hLI.fintype_card_le_finrank.trans_eq (Module.finrank_fintype_fun_eq_card ℂ)

/-- Positive `TO+` on a product state `ω = rA ⊗ₖ rB` forbids scalar factors (`p₀ ≠ p₁`) AND
forces strictly distinct branch outputs `LA 0 * rA * (LA 0)ᴴ ≠ LA 1 * rA * (LA 1)ᴴ` and
`LB 0 * rB * (LB 0)ᴴ ≠ LB 1 * rB * (LB 1)ᴴ`. -/
theorem toPlus_distinct_branch_outputs_product {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (rA rB : CMatrix Qubit Qubit)
    (hrA : rA.PosSemidef) (hrB : rB.PosSemidef)
    (hrA_tr : Matrix.trace rA = 1) (hrB_tr : Matrix.trace rB = 1)
    (hProd : ctx.ω.matrix = rA ⊗ₖ rB) :
    ctx.LA 0 * rA * (ctx.LA 0)ᴴ ≠ ctx.LA 1 * rA * (ctx.LA 1)ᴴ ∧
    ctx.LB 0 * rB * (ctx.LB 0)ᴴ ≠ ctx.LB 1 * rB * (ctx.LB 1)ᴴ := by
  have hLeft : ∀ (c' : QFTContext B) (sA sB : CMatrix Qubit Qubit),
      sA.PosSemidef → sB.PosSemidef → Matrix.trace sA = 1 →
      c'.ω.matrix = sA ⊗ₖ sB →
      c'.LA 0 * sA * (c'.LA 0)ᴴ ≠ c'.LA 1 * sA * (c'.LA 1)ᴴ := by
    intro c' sA sB hsA hsB hsA_tr hP hEq
    obtain ⟨E, p0, p1, hE1, hE2, hp0, hp1, hsA_diag⟩ :=
      exists_orthonormal_eigenbasis_psd_qubit sA hsA
    have hp_ne : p0 ≠ p1 := by
      intro hpp
      subst hpp
      have hsA_sc : sA = (p0 : ℂ) • (1 : CMatrix Qubit Qubit) := by
        rw [hsA_diag, ← smul_add, ← Matrix.add_mul, ← Matrix.mul_add, diagProj2_sum,
          Matrix.mul_one, hE2]
      have hω_sc : c'.ω.matrix = (1 : CMatrix Qubit Qubit) ⊗ₖ ((p0 : ℂ) • sB) := by
        rw [hP, hsA_sc, Matrix.smul_kronecker, ← Matrix.kronecker_smul]
      have hsB' : ((p0 : ℂ) • sB).PosSemidef := by
        simpa only [Complex.real_smul] using hsB.smul hp0
      exact toPlus_not_scalar_left c' ((p0 : ℂ) • sB) hsB' hω_sc
    -- R := (LA 1)ᴴ * LA 0 commutes with sA, hence is diagonal in eigenbasis E!
    let R := (c'.LA 1)ᴴ * c'.LA 0
    have hRcomm : R * sA = sA * R := by
      dsimp only [R]
      calc (c'.LA 1)ᴴ * c'.LA 0 * sA
          = (c'.LA 1)ᴴ * (c'.LA 0 * sA * (c'.LA 0)ᴴ) * c'.LA 0 := by
              simp only [Matrix.mul_assoc, (c'.hLA_unit 0).1, Matrix.mul_one]
        _ = (c'.LA 1)ᴴ * (c'.LA 1 * sA * (c'.LA 1)ᴴ) * c'.LA 0 := by rw [hEq]
        _ = ((c'.LA 1)ᴴ * c'.LA 1) * sA * ((c'.LA 1)ᴴ * c'.LA 0) := by simp only [Matrix.mul_assoc]
        _ = sA * ((c'.LA 1)ᴴ * c'.LA 0) := by rw [(c'.hLA_unit 1).1, Matrix.one_mul]
    let D := Eᴴ * R * E
    have hD_diag : D 0 1 = 0 ∧ D 1 0 = 0 := by
      let Λ := Matrix.diagonal (fun i : Qubit => if i = 0 then (p0 : ℂ) else (p1 : ℂ))
      have hsA_Λ : sA = E * Λ * Eᴴ := by
        have hΛ : Λ = (p0 : ℂ) • diagProj2 0 + (p1 : ℂ) • diagProj2 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Λ, diagProj2]
        rw [hsA_diag, hΛ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.smul_mul]
      have hDΛ : D * Λ = Λ * D := by
        dsimp only [D]
        calc Eᴴ * R * E * Λ = Eᴴ * R * (E * Λ * Eᴴ) * E := by
              simp only [Matrix.mul_assoc, hE1, Matrix.mul_one]
          _ = Eᴴ * (R * sA) * E := by rw [← hsA_Λ]; simp only [Matrix.mul_assoc]
          _ = Eᴴ * (sA * R) * E := by rw [hRcomm]
          _ = Eᴴ * (E * Λ * Eᴴ) * R * E := by rw [hsA_Λ]; simp only [Matrix.mul_assoc]
          _ = (Eᴴ * E) * Λ * (Eᴴ * R * E) := by simp only [Matrix.mul_assoc]
          _ = Λ * (Eᴴ * R * E) := by rw [hE1, Matrix.one_mul]
      have h01 := congrFun (congrFun hDΛ 0) 1
      have h10 := congrFun (congrFun hDΛ 1) 0
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Λ, ite_true, Fin.reduceEq, ite_false] at h01 h10
      have hne : (p0 : ℂ) - (p1 : ℂ) ≠ 0 := sub_ne_zero.mpr (fun h => hp_ne (Complex.ofReal_injective h))
      have h1 : ((p0 : ℂ) - (p1 : ℂ)) * D 0 1 = 0 := by linear_combination -h01
      have h2 : ((p0 : ℂ) - (p1 : ℂ)) * D 1 0 = 0 := by linear_combination h10
      exact ⟨(mul_eq_zero.mp h1).resolve_left hne, (mul_eq_zero.mp h2).resolve_left hne⟩
    -- Each column u i := E · i is an eigenvector of R, so LA 0 *ᵥ u i = D i i • LA 1 *ᵥ u i!
    let u : Qubit → Qubit → ℂ := fun i a => E a i
    let τ : Qubit → CMatrix Qubit Qubit := fun i => (if i = 0 then (p0 : ℂ) else (p1 : ℂ)) • sB
    have hτ : ∀ i, (τ i).PosSemidef := by
      intro i; fin_cases i
      · simpa only [τ, ite_true, Complex.real_smul] using hsB.smul hp0
      · simpa only [τ, Fin.reduceEq, ite_false, Complex.real_smul] using hsB.smul hp1
    have hω_dec : c'.ω.matrix = ∑ i : Qubit, Matrix.vecMulVec (u i) (star (u i)) ⊗ₖ τ i := by
      rw [hP, hsA_diag, Fin.sum_univ_two]
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [u, τ, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, diagProj2, Matrix.mul_apply,
        Matrix.single_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, and_self, and_false,
        false_and, ite_true, Fin.reduceEq, ite_false]
      ring
    have hSame : ∀ i : Qubit, ∃ μ : ℂ, (c'.LA 0).mulVec (u i) = μ • (c'.LA 1).mulVec (u i) := by
      intro i
      refine ⟨D i i, ?_⟩
      have hRu : R.mulVec (u i) = D i i • u i := by
        have hED : R * E = E * D := by
          dsimp only [D]
          calc R * E = (E * Eᴴ) * R * E := by rw [hE2, Matrix.one_mul]
            _ = E * (Eᴴ * R * E) := by simp only [Matrix.mul_assoc]
        ext a
        have hcol := congrFun (congrFun hED a) i
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, u] at hcol ⊢
        rw [hcol, Fin.sum_univ_two]
        rcases qubit_eq_zero_or_one i with rfl | rfl
        · rw [hD_diag.2]; ring
        · rw [hD_diag.1]; ring
      have hL1 := congrArg (c'.LA 1).mulVec hRu
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_smul] at hL1
      dsimp only [R] at hL1
      rwa [← Matrix.mul_assoc, (c'.hLA_unit 1).2, Matrix.one_mul] at hL1
    exact c'.hTO_not_same_ray_A u τ hτ hω_dec hSame
  refine ⟨hLeft ctx rA rB hrA hrB hrA_tr hProd, ?_⟩
  have hSwapProd : ctx.swap.ω.matrix = rB ⊗ₖ rA := by
    change swapPathMatrix ctx.ω.matrix = rB ⊗ₖ rA
    rw [hProd, swapPathMatrix_kronecker]
  exact hLeft ctx.swap rB rA hrB hrA hrB_tr hSwapProd

/-- Linear independence of two distinct unit-trace `2 × 2` matrices: if `M₀ ⊗ₖ σ₀ + M₁ ⊗ₖ σ₁ = 0`
with `Tr σ₀ = Tr σ₁ = 1` and `σ₀ ≠ σ₁`, then `M₀ = 0` and `M₁ = 0`. -/
theorem kronecker_sum_eq_zero_of_distinct_unit_trace
    (M₀ M₁ σ₀ σ₁ : CMatrix Qubit Qubit)
    (hT0 : Matrix.trace σ₀ = 1) (hT1 : Matrix.trace σ₁ = 1) (hne : σ₀ ≠ σ₁)
    (hZero : M₀ ⊗ₖ σ₀ + M₁ ⊗ₖ σ₁ = 0) :
    M₀ = 0 ∧ M₁ = 0 := by
  have hEntry : ∀ a1 a2 : Qubit, M₀ a1 a2 = 0 ∧ M₁ a1 a2 = 0 := by
    intro a1 a2
    have hLin : M₀ a1 a2 • σ₀ + M₁ a1 a2 • σ₁ = 0 := by
      ext b1 b2
      have h := congrFun (congrFun hZero (a1, b1)) (a2, b2)
      simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        smul_eq_mul, Matrix.zero_apply] using h
    have hTr := congrArg Matrix.trace hLin
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hT0, hT1, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, Matrix.trace_zero] at hTr
    have hM1 : M₁ a1 a2 = -M₀ a1 a2 := eq_neg_of_add_eq_zero_right hTr
    rw [hM1, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hLin
    have hsub : σ₀ - σ₁ ≠ 0 := sub_ne_zero.mpr hne
    have hM0 : M₀ a1 a2 = 0 := (smul_eq_zero.mp hLin).resolve_right hsub
    exact ⟨hM0, by rw [hM1, hM0, neg_zero]⟩
  exact ⟨by ext i j; exact (hEntry i j).1, by ext i j; exact (hEntry i j).2⟩

/-- Unnormalized output-order channel `Φ_t(Z) = Tr_{B}(P_t g (rA ⊗ Z) gᴴ P_t)` for a local A–M gate `g`. -/
def outputOrderMap {B : Type} [Fintype B] [DecidableEq B]
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (rA : CMatrix Qubit Qubit) (t : Qubit) (Z : CMatrix (Qubit × B) (Qubit × B)) :
    CMatrix Qubit Qubit :=
  fun a1 a2 => ∑ b : B, (g * (rA ⊗ₖ Z) * gᴴ) (a1, (t, b)) (a2, (t, b))

/-- **Spectator Output-Order Isolation:** On a product state `ω = rA ⊗ₖ rB`, appending the actual
shared temporal word `D` after any local-A gate `g` (`localLiftA g ∈ ctx.G`) isolates each physical
output order `t ∈ {0, 1}`, forcing `outputOrderMap g rA t Z = 0` on every zero-order-weight `Z`. -/
theorem spectator_output_order_isolation {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (rA rB : CMatrix Qubit Qubit)
    (hrA : rA.PosSemidef) (hrB : rB.PosSemidef)
    (hrA_tr : Matrix.trace rA = 1) (hrB_tr : Matrix.trace rB = 1)
    (hProd : ctx.ω.matrix = rA ⊗ₖ rB)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (Z : CMatrix (Qubit × B) (Qubit × B))
    (hZ : ∀ c : Qubit, Matrix.trace (orderProj c * Z) = 0)
    (t : Qubit) :
    outputOrderMap g rA t Z = 0 := by
  have hDistinct := (toPlus_distinct_branch_outputs_product ctx rA rB hrA hrB hrA_tr hrB_tr hProd).2
  have hWmem : sharedTemporalOp (B := B) ctx.LA ctx.LB * localLiftA g ∈ ctx.G :=
    ctx.hG_mul _ ctx.hD_mem _ hg
  have hAnn := ctx.hAnn _ hWmem Z hZ
  rw [hProd] at hAnn
  -- Compute partialTraceRight (D * localLiftA g * ((rA ⊗ rB) ⊗ Z) * (D * localLiftA g)ᴴ)
  -- = ∑ t, (LA t * outputOrderMap g rA t Z * (LA t)ᴴ) ⊗ₖ (LB t * rB * (LB t)ᴴ)
  have hExpand : partialTraceRight
      ((sharedTemporalOp (B := B) ctx.LA ctx.LB * localLiftA g) * ((rA ⊗ₖ rB) ⊗ₖ Z) *
        (sharedTemporalOp (B := B) ctx.LA ctx.LB * localLiftA g)ᴴ) =
      (ctx.LA 0 * outputOrderMap g rA 0 Z * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0 * rB * (ctx.LB 0)ᴴ) +
      (ctx.LA 1 * outputOrderMap g rA 1 Z * (ctx.LA 1)ᴴ) ⊗ₖ (ctx.LB 1 * rB * (ctx.LB 1)ᴴ) := by
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    -- First show localLiftA g * ((rA ⊗ rB) ⊗ Z) * (localLiftA g)ᴴ has clean entry formula!
    let S : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) :=
      localLiftA g * ((rA ⊗ₖ rB) ⊗ₖ Z) * (localLiftA g)ᴴ
    have hS_entry : ∀ a1 b1 a2 b2 : Qubit, ∀ m1 m2 : Qubit × B,
        S ((a1, b1), m1) ((a2, b2), m2) = rB b1 b2 * (g * (rA ⊗ₖ Z) * gᴴ) (a1, m1) (a2, m2) := by
      intro a1 b1 a2 b2 m1 m2
      dsimp only [S]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
      rw [Fintype.sum_prod_type (f := fun x : Path × (Qubit × B) => _)]
      simp_rw [Fintype.sum_prod_type (f := fun p : Qubit × Qubit => _)]
      rw [Fintype.sum_prod_type (f := fun x : Qubit × (Qubit × B) => _)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a2' _ => ?_
      rw [Finset.sum_eq_single b2]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m2' _ => ?_
        simp only [localLiftA_apply, ite_true, one_mul]
        rw [Fintype.sum_prod_type (f := fun y : Path × (Qubit × B) => _)]
        simp_rw [Fintype.sum_prod_type (f := fun p : Qubit × Qubit => _)]
        rw [Fintype.sum_prod_type (f := fun y : Qubit × (Qubit × B) => _)]
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a1' _ => ?_
        rw [Finset.sum_eq_single b1]
        · rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m1' _ => ?_
          simp only [localLiftA_apply, ite_true, one_mul]; ring
        · intro d1 _ hd1; apply Finset.sum_eq_zero; intro m1' _
          simp [localLiftA_apply, Ne.symm hd1]
        · intro h; exact (h (Finset.mem_univ b1)).elim
      · intro d2 _ hd2; apply Finset.sum_eq_zero; intro m2' _
        simp [localLiftA_apply, Ne.symm hd2]
      · intro h; exact (h (Finset.mem_univ b2)).elim
    have hDS : (D * localLiftA g) * ((rA ⊗ₖ rB) ⊗ₖ Z) * (D * localLiftA g)ᴴ = D * S * Dᴴ := by
      dsimp only [S]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hDS]
    -- Expand D * S * Dᴴ using D = ∑ c, (LA c ⊗ LB c) ⊗ orderProj c
    have hD_apply : ∀ (p q : Path) (c1 c2 : Qubit) (s1 s2 : B),
        D (p, (c1, s1)) (q, (c2, s2)) =
          if (c1, s1) = (c2, s2) then (ctx.LA c1 ⊗ₖ ctx.LB c1) p q else 0 := by
      intro p q c1 c2 s1 s2
      dsimp only [D, sharedTemporalOp]
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single c1]
      · by_cases h : (c1, s1) = (c2, s2) <;> simp [h]
      · intro c _ hc
        by_cases h : (c1, s1) = (c2, s2) <;> simp [h, Ne.symm hc]
      · intro h; exact (h (Finset.mem_univ c1)).elim
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [partialTraceRight, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    rw [Fin.sum_univ_two]
    have hSec : ∀ c : Qubit,
        ∑ s : B, ∑ r2 : Qubit, ∑ d2 : Qubit, ∑ c2 : Qubit, ∑ s2 : B,
          (∑ r1 : Qubit, ∑ d1 : Qubit, ∑ c1 : Qubit, ∑ s1 : B,
            D ((a1, b1), (c, s)) ((r1, d1), (c1, s1)) * S ((r1, d1), (c1, s1)) ((r2, d2), (c2, s2))) *
          star (D ((a2, b2), (c, s)) ((r2, d2), (c2, s2))) =
        (∑ r2 : Qubit, (∑ r1 : Qubit, ctx.LA c a1 r1 * outputOrderMap g rA c Z r1 r2) *
            star (ctx.LA c a2 r2)) *
        (∑ d2 : Qubit, (∑ d1 : Qubit, ctx.LB c b1 d1 * rB d1 d2) * star (ctx.LB c b2 d2)) := by
      intro c
      have hInner : ∀ s : B,
          ∑ r2 : Qubit, ∑ d2 : Qubit, ∑ c2 : Qubit, ∑ s2 : B,
            (∑ r1 : Qubit, ∑ d1 : Qubit, ∑ c1 : Qubit, ∑ s1 : B,
              D ((a1, b1), (c, s)) ((r1, d1), (c1, s1)) * S ((r1, d1), (c1, s1)) ((r2, d2), (c2, s2))) *
            star (D ((a2, b2), (c, s)) ((r2, d2), (c2, s2))) =
          (∑ r2 : Qubit, (∑ r1 : Qubit, ctx.LA c a1 r1 * (g * (rA ⊗ₖ Z) * gᴴ) (r1, (c, s)) (r2, (c, s))) *
              star (ctx.LA c a2 r2)) *
          (∑ d2 : Qubit, (∑ d1 : Qubit, ctx.LB c b1 d1 * rB d1 d2) * star (ctx.LB c b2 d2)) := by
        intro s
        have hDrop2 : ∀ r2 d2 : Qubit,
            ∑ c2 : Qubit, ∑ s2 : B,
              (∑ r1 : Qubit, ∑ d1 : Qubit, ∑ c1 : Qubit, ∑ s1 : B,
                D ((a1, b1), (c, s)) ((r1, d1), (c1, s1)) * S ((r1, d1), (c1, s1)) ((r2, d2), (c2, s2))) *
              star (D ((a2, b2), (c, s)) ((r2, d2), (c2, s2))) =
            (∑ r1 : Qubit, ∑ d1 : Qubit,
              (ctx.LA c a1 r1 * ctx.LB c b1 d1) *
                (rB d1 d2 * (g * (rA ⊗ₖ Z) * gᴴ) (r1, (c, s)) (r2, (c, s)))) *
            star (ctx.LA c a2 r2 * ctx.LB c b2 d2) := by
          intro r2 d2
          rw [Finset.sum_eq_single c]
          · rw [Finset.sum_eq_single s]
            · rw [hD_apply (a2, b2) (r2, d2) c c s s, if_pos rfl, Matrix.kroneckerMap_apply]
              congr 1
              refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun d1 _ => ?_
              rw [Finset.sum_eq_single c]
              · rw [Finset.sum_eq_single s]
                · rw [hD_apply (a1, b1) (r1, d1) c c s s, if_pos rfl, Matrix.kroneckerMap_apply,
                    hS_entry r1 d1 r2 d2 (c, s) (c, s)]
                · intro s1 _ hs1; rw [hD_apply, if_neg (by simp [Ne.symm hs1]), zero_mul]
                · intro h; exact (h (Finset.mem_univ s)).elim
              · intro c1 _ hc1; apply Finset.sum_eq_zero; intro s1 _
                rw [hD_apply, if_neg (by simp [Ne.symm hc1]), zero_mul]
              · intro h; exact (h (Finset.mem_univ c)).elim
            · intro s2 _ hs2; rw [hD_apply, if_neg (by simp [Ne.symm hs2]), star_zero, mul_zero]
            · intro h; exact (h (Finset.mem_univ s)).elim
          · intro c2 _ hc2; apply Finset.sum_eq_zero; intro s2 _
            rw [hD_apply, if_neg (by simp [Ne.symm hc2]), star_zero, mul_zero]
          · intro h; exact (h (Finset.mem_univ c)).elim
        simp_rw [hDrop2, star_mul]
        simp only [Fin.sum_univ_two]; ring
      simp_rw [hInner, ← Finset.sum_mul]
      congr 1
      simp only [outputOrderMap, Fin.sum_univ_two, Finset.mul_sum, Finset.sum_add_distrib]
      simp_rw [← Finset.sum_mul, ← Finset.sum_add_distrib]
    rw [hSec 0, hSec 1]
  rw [hExpand] at hAnn
  have hTrB : ∀ c : Qubit, Matrix.trace (ctx.LB c * rB * (ctx.LB c)ᴴ) = 1 := by
    intro c
    calc Matrix.trace (ctx.LB c * rB * (ctx.LB c)ᴴ)
        = Matrix.trace ((ctx.LB c)ᴴ * (ctx.LB c * rB)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (((ctx.LB c)ᴴ * ctx.LB c) * rB) := by rw [Matrix.mul_assoc]
      _ = 1 := by rw [(ctx.hLB_unit c).1, Matrix.one_mul, hrB_tr]
  have hBoth := kronecker_sum_eq_zero_of_distinct_unit_trace _ _ _ _ (hTrB 0) (hTrB 1) hDistinct hAnn
  have hAt : ctx.LA t * outputOrderMap g rA t Z * (ctx.LA t)ᴴ = 0 := by
    rcases qubit_eq_zero_or_one t with rfl | rfl
    · exact hBoth.1
    · exact hBoth.2
  calc outputOrderMap g rA t Z
      = ((ctx.LA t)ᴴ * ctx.LA t) * outputOrderMap g rA t Z * ((ctx.LA t)ᴴ * ctx.LA t) := by
          rw [(ctx.hLA_unit t).1, Matrix.one_mul, Matrix.mul_one]
    _ = (ctx.LA t)ᴴ * (ctx.LA t * outputOrderMap g rA t Z * (ctx.LA t)ᴴ) * ctx.LA t := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hAt, Matrix.mul_zero, Matrix.zero_mul]

/-- Output-order channel formula on arbitrary `Z`:
`outputOrderMap g rA t Z = Tr(P₀ Z) • σ_{t,0} + Tr(P₁ Z) • σ_{t,1}`,
with `σ_{t,c} := b⁻¹ • outputOrderMap g rA t (orderProj c)` PSD and `Tr σ_{0,c} + Tr σ_{1,c} = 1`. -/
theorem outputOrderMap_formula {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (rA rB : CMatrix Qubit Qubit)
    (hrA : rA.PosSemidef) (hrB : rB.PosSemidef)
    (hrA_tr : Matrix.trace rA = 1) (hrB_tr : Matrix.trace rB = 1)
    (hProd : ctx.ω.matrix = rA ⊗ₖ rB)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) :
    let σ : Qubit → Qubit → CMatrix Qubit Qubit := fun t c =>
      ((Fintype.card B : ℂ)⁻¹) • outputOrderMap g rA t (orderProj c)
    (∀ t c, (σ t c).PosSemidef) ∧
    (∀ c, Matrix.trace (σ 0 c) + Matrix.trace (σ 1 c) = 1) ∧
    (∀ t Z, outputOrderMap g rA t Z =
      Matrix.trace (orderProj 0 * Z) • σ t 0 + Matrix.trace (orderProj 1 * Z) • σ t 1) := by
  intro σ
  have hb_pos : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hb_ne : (Fintype.card B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
  have hTrP : ∀ c d : Qubit, Matrix.trace (orderProj c * orderProj (B := B) d) =
      if c = d then (Fintype.card B : ℂ) else 0 := by
    intro c d
    rw [trace_orderProj_mul]
    by_cases hcd : c = d
    · subst hcd; simp [orderProj]
    · simp [orderProj, hcd]
  have hLinear : ∀ t Z₁ Z₂, outputOrderMap g rA t (Z₁ + Z₂) =
      outputOrderMap g rA t Z₁ + outputOrderMap g rA t Z₂ := by
    intro t Z₁ Z₂; ext a1 a2
    have hK : rA ⊗ₖ (Z₁ + Z₂) = rA ⊗ₖ Z₁ + rA ⊗ₖ Z₂ := by
      ext ⟨i1, m1⟩ ⟨i2, m2⟩; simp only [Matrix.kroneckerMap_apply, Matrix.add_apply]; ring
    simp only [outputOrderMap, hK, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
      Finset.sum_add_distrib]
  have hSmul : ∀ t (α : ℂ) Z, outputOrderMap g rA t (α • Z) = α • outputOrderMap g rA t Z := by
    intro t α Z; ext a1 a2
    have hK : rA ⊗ₖ (α • Z) = α • (rA ⊗ₖ Z) := by
      ext ⟨i1, m1⟩ ⟨i2, m2⟩; simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]; ring
    simp only [outputOrderMap, hK, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
  have hUnit : gᴴ * g = 1 ∧ g * gᴴ = 1 := by
    have hU := ctx.hG_unit _ hg
    have h1 : gᴴ * g = 1 := by
      have hL := hU.1
      rw [localLiftA_conjTranspose, localLiftA_mul] at hL
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      simpa only [localLiftA_apply, Matrix.one_apply, ite_true, one_mul, Prod.mk.injEq, and_true] using
        congrFun (congrFun hL ((a1, 0), m1)) ((a2, 0), m2)
    exact ⟨h1, mul_eq_one_comm.mp h1⟩
  refine ⟨?_, ?_, ?_⟩
  · -- PSD of σ t c
    intro t c
    have hOP_pos : (orderProj (B := B) c).PosSemidef := by
      rw [orderProj]
      exact Matrix.posSemidef_diagonal_iff.mpr fun p => by split_ifs <;> simp
    have hM_pos : (g * (rA ⊗ₖ orderProj c) * gᴴ).PosSemidef :=
      (hrA.kronecker hOP_pos).mul_mul_conjTranspose_same g
    have hOut_pos : (outputOrderMap g rA t (orderProj c)).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, ?_⟩
      · ext a1 a2
        simp only [outputOrderMap, Matrix.conjTranspose_apply, star_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hh := congrFun (congrFun hM_pos.isHermitian.eq (a1, (t, b))) (a2, (t, b))
        simpa only [Matrix.conjTranspose_apply] using hh
      · intro v
        let M0 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := g * (rA ⊗ₖ orderProj (B := B) c) * gᴴ
        have hSum : star v ⬝ᵥ (outputOrderMap g rA t (orderProj c)).mulVec v =
            ∑ b : B, star (fun p : Qubit × (Qubit × B) => if p.2 = (t, b) then v p.1 else 0) ⬝ᵥ
              M0.mulVec (fun p : Qubit × (Qubit × B) => if p.2 = (t, b) then v p.1 else 0) := by
          simp only [outputOrderMap, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
          trans ∑ b : B, ∑ a1 : Qubit, ∑ a2 : Qubit,
              star (v a1) * (M0 (a1, (t, b)) (a2, (t, b)) * v a2)
          · trans ∑ a1 : Qubit, ∑ b : B, ∑ a2 : Qubit,
                star (v a1) * (M0 (a1, (t, b)) (a2, (t, b)) * v a2)
            · refine Finset.sum_congr rfl fun a1 _ => ?_
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_comm
            · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun b _ => ?_
            rw [Fintype.sum_prod_type (f := fun p : Qubit × (Qubit × B) => _)]
            refine Finset.sum_congr rfl fun a1 _ => ?_
            rw [Finset.sum_eq_single (t, b)]
            · simp only [ite_true]
              rw [Fintype.sum_prod_type (f := fun p : Qubit × (Qubit × B) => _)]
              refine Finset.sum_congr rfl fun a2 _ => ?_
              rw [Finset.sum_eq_single (t, b)]
              · simp
              · intro m _ hm; simp [hm]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro m _ hm; simp [hm]
            · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hSum]
        exact Finset.sum_nonneg fun b _ => hM_pos.dotProduct_mulVec_nonneg _
    have hInv : (0 : ℝ) ≤ ((Fintype.card B : ℝ)⁻¹) := inv_nonneg.mpr hb_pos.le
    have hCast : ((Fintype.card B : ℂ)⁻¹) = (((Fintype.card B : ℝ)⁻¹ : ℝ) : ℂ) := by
      simp [Complex.ofReal_inv]
    dsimp only [σ]
    rw [hCast]
    simpa only [Complex.real_smul] using hOut_pos.smul hInv
  · -- Trace preservation: Tr (σ 0 c) + Tr (σ 1 c) = 1
    intro c
    dsimp only [σ]
    rw [Matrix.trace_smul, Matrix.trace_smul, ← smul_add, smul_eq_mul]
    have hSumTr : Matrix.trace (outputOrderMap g rA 0 (orderProj c)) +
        Matrix.trace (outputOrderMap g rA 1 (orderProj c)) =
        Matrix.trace (g * (rA ⊗ₖ orderProj c) * gᴴ) := by
      simp only [Matrix.trace, Matrix.diag_apply, outputOrderMap, Fintype.sum_prod_type]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fin.sum_univ_two]
    rw [hSumTr]
    have hTrUnit : Matrix.trace (g * (rA ⊗ₖ orderProj (B := B) c) * gᴴ) =
        Matrix.trace (rA ⊗ₖ orderProj (B := B) c) := by
      calc Matrix.trace (g * (rA ⊗ₖ orderProj c) * gᴴ)
          = Matrix.trace (gᴴ * (g * (rA ⊗ₖ orderProj c))) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((gᴴ * g) * (rA ⊗ₖ orderProj c)) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace (rA ⊗ₖ orderProj c) := by rw [hUnit.1, Matrix.one_mul]
    rw [hTrUnit]
    have hTrK : Matrix.trace (rA ⊗ₖ orderProj (B := B) c) = (Fintype.card B : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      have hS : (∑ x : Qubit, ∑ y : B, orderProj (B := B) c (x, y) (x, y)) = (Fintype.card B : ℂ) := by
        rw [Finset.sum_eq_single c]
        · simp [orderProj]
        · intro x _ hx; apply Finset.sum_eq_zero; intro y _; simp [orderProj, hx]
        · intro h; exact (h (Finset.mem_univ c)).elim
      rw [hS, ← Finset.sum_mul, show (∑ a : Qubit, rA a a) = Matrix.trace rA from rfl, hrA_tr, one_mul]
    rw [hTrK, inv_mul_cancel₀ hb_ne]
  · -- Linear formula on arbitrary Z
    intro t Z
    let Z0 := Z - ((Matrix.trace (orderProj 0 * Z) * (Fintype.card B : ℂ)⁻¹) • orderProj 0 +
                   (Matrix.trace (orderProj 1 * Z) * (Fintype.card B : ℂ)⁻¹) • orderProj 1)
    have hZ0 : ∀ c : Qubit, Matrix.trace (orderProj c * Z0) = 0 := by
      intro c
      dsimp only [Z0]
      rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        hTrP c 0, hTrP c 1]
      rcases qubit_eq_zero_or_one c with rfl | rfl
      · simp [smul_eq_mul]
      · simp [smul_eq_mul]
    have hAnn0 := spectator_output_order_isolation ctx rA rB hrA hrB hrA_tr hrB_tr hProd g hg Z0 hZ0 t
    have hZeq : Z = Z0 +
        ((Matrix.trace (orderProj 0 * Z) * (Fintype.card B : ℂ)⁻¹) • orderProj 0 +
         (Matrix.trace (orderProj 1 * Z) * (Fintype.card B : ℂ)⁻¹) • orderProj 1) := by
      dsimp only [Z0]; abel
    conv_lhs => rw [hZeq]
    rw [hLinear, hLinear, hAnn0, zero_add, hSmul, hSmul]
    dsimp only [σ]
    rw [smul_smul, smul_smul]

/-- Helper: trace of `orderProj c * Matrix.single (c2, s2) (c1, s1) 1`. -/
private theorem trace_orderProj_single {B : Type} [Fintype B] [DecidableEq B]
    (c c1 c2 : Qubit) (s1 s2 : B) :
    Matrix.trace (orderProj c * Matrix.single (c2, s2) (c1, s1) (1 : ℂ)) =
      if (c2, s2) = (c1, s1) ∧ c2 = c then 1 else 0 := by
  rw [trace_orderProj_mul]
  by_cases h1 : (c2, s2) = (c1, s1)
  · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    by_cases h2 : c2 = c
    · subst h2
      simp only [and_self, ite_true]
      rw [Finset.sum_eq_single s2]
      · simp
      · intro s _ hs; simp [Ne.symm hs]
      · intro h; exact (h (Finset.mem_univ s2)).elim
    · simp only [h2, and_false, ite_false]
      apply Finset.sum_eq_zero; intro s _
      simp [h2]
  · simp only [h1, false_and, ite_false]
    apply Finset.sum_eq_zero; intro s _
    by_cases he : (c2, s2) = (c, s)
    · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
      simp [Ne.symm h1]
    · simp [he]

/-- Helper: positive-eigenvalue count bound from `outputOrderMap_formula` via
`card_le_of_pairwise_orthogonal_nonzero` (no Choi matrix / `Matrix.rank` needed!). -/
private theorem outputOrderMap_pos_eigen_count {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (E : CMatrix Qubit Qubit) (p0 p1 : ℝ) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1)
    (rA : CMatrix Qubit Qubit)
    (hrA_eq : rA = (p0 : ℂ) • (E * diagProj2 0 * Eᴴ) + (p1 : ℂ) • (E * diagProj2 1 * Eᴴ))
    (t : Qubit) (σ : Qubit → CMatrix Qubit Qubit)
    (hForm : ∀ Z : CMatrix (Qubit × B) (Qubit × B),
      outputOrderMap g rA t Z =
        Matrix.trace (orderProj 0 * Z) • σ 0 + Matrix.trace (orderProj 1 * Z) • σ 1)
    (F : Qubit → CMatrix Qubit Qubit) (lam : Qubit → Qubit → ℝ)
    (hF_unit : ∀ c, (F c)ᴴ * F c = 1 ∧ F c * (F c)ᴴ = 1)
    (hσ_diag : ∀ c, σ c = (lam c 0 : ℂ) • (F c * diagProj2 0 * (F c)ᴴ) +
                          (lam c 1 : ℂ) • (F c * diagProj2 1 * (F c)ᴴ)) :
    (∑ c : Qubit, ∑ j : Qubit, if 0 < lam c j then 1 else 0) ≤ 2 ∧
    (p1 = 0 → (∑ c : Qubit, ∑ j : Qubit, if 0 < lam c j then 1 else 0) ≤ 1) := by
  let p : Qubit → ℝ := fun x => if x = 0 then p0 else p1
  have hp_nn : ∀ x, 0 ≤ p x := fun x => by rcases qubit_eq_zero_or_one x with rfl | rfl <;> simpa [p]
  have hrA_entry : ∀ a1' a2' : Qubit,
      rA a1' a2' = ∑ x : Qubit, (p x : ℂ) * E a1' x * star (E a2' x) := by
    intro a1' a2'
    rw [hrA_eq, Fin.sum_univ_two]
    simp [p, diagProj2, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hFσF : ∀ c j1 j2 : Qubit,
      ((F c)ᴴ * σ c * F c) j1 j2 = if j1 = j2 then (lam c j1 : ℂ) else 0 := by
    intro c j1 j2
    rw [hσ_diag c]
    have hD : (F c)ᴴ * ((lam c 0 : ℂ) • (F c * diagProj2 0 * (F c)ᴴ) +
        (lam c 1 : ℂ) • (F c * diagProj2 1 * (F c)ᴴ)) * F c =
        (lam c 0 : ℂ) • diagProj2 0 + (lam c 1 : ℂ) • diagProj2 1 := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
      congr 1
      · congr 1
        calc (F c)ᴴ * (F c * diagProj2 0 * (F c)ᴴ) * F c
            = ((F c)ᴴ * F c) * diagProj2 0 * ((F c)ᴴ * F c) := by simp only [Matrix.mul_assoc]
          _ = diagProj2 0 := by rw [(hF_unit c).1, Matrix.one_mul, Matrix.mul_one]
      · congr 1
        calc (F c)ᴴ * (F c * diagProj2 1 * (F c)ᴴ) * F c
            = ((F c)ᴴ * F c) * diagProj2 1 * ((F c)ᴴ * F c) := by simp only [Matrix.mul_assoc]
          _ = diagProj2 1 := by rw [(hF_unit c).1, Matrix.one_mul, Matrix.mul_one]
    rw [hD]
    rcases qubit_eq_zero_or_one j1 with rfl | rfl <;>
    rcases qubit_eq_zero_or_one j2 with rfl | rfl <;>
      simp [diagProj2]
  -- Evaluate outputOrderMap on single matrix unit |c2, s2⟩⟨c1, s1|
  have hOutSingle : ∀ (c1 c2 : Qubit) (s1 s2 : B) (a1 a2 : Qubit),
      outputOrderMap g rA t (Matrix.single (c2, s2) (c1, s1) 1) a2 a1 =
        ∑ b : B, ∑ x : Qubit, (p x : ℂ) *
          (∑ a2' : Qubit, g (a2, (t, b)) (a2', (c2, s2)) * E a2' x) *
          star (∑ a1' : Qubit, g (a1, (t, b)) (a1', (c1, s1)) * E a1' x) := by
    intro c1 c2 s1 s2 a1 a2
    simp only [outputOrderMap, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type (f := fun z : Qubit × (Qubit × B) => _)]
    have hPick1 : ∀ a1' : Qubit,
        ∑ m1 : Qubit × B,
          (∑ y : Qubit × (Qubit × B),
            g (a2, (t, b)) y * (rA y.1 a1' * Matrix.single (c2, s2) (c1, s1) (1 : ℂ) y.2 m1)) *
          star (g (a1, (t, b)) (a1', m1)) =
        (∑ a2' : Qubit, g (a2, (t, b)) (a2', (c2, s2)) * rA a2' a1') *
          star (g (a1, (t, b)) (a1', (c1, s1))) := by
      intro a1'
      rw [Finset.sum_eq_single (c1, s1)]
      · congr 1
        rw [Fintype.sum_prod_type (f := fun y : Qubit × (Qubit × B) => _)]
        refine Finset.sum_congr rfl fun a2' _ => ?_
        rw [Finset.sum_eq_single (c2, s2)]
        · simp
        · intro m2 _ hm2; simp [Ne.symm hm2]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro m1 _ hm1
        have h0 : ∑ y : Qubit × (Qubit × B),
            g (a2, (t, b)) y * (rA y.1 a1' * Matrix.single (c2, s2) (c1, s1) (1 : ℂ) y.2 m1) = 0 := by
          apply Finset.sum_eq_zero; intro y _
          simp [Ne.symm hm1]
        rw [h0, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hPick1, hrA_entry, star_sum, star_mul]
    simp only [Fin.sum_univ_two]; ring
  let Idx := { q : (Qubit × B) × Qubit // 0 < lam q.1.1 q.2 }
  have hCardIdx : Fintype.card Idx =
      Fintype.card B * (∑ c : Qubit, ∑ j : Qubit, if 0 < lam c j then 1 else 0) := by
    have h1 : Fintype.card Idx =
        ∑ q : (Qubit × B) × Qubit, if 0 < lam q.1.1 q.2 then 1 else 0 := by
      rw [Fintype.card_subtype, Finset.card_filter]
    rw [h1, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  -- Define general vectors in (Qubit × B) → ℂ
  let v : Idx → (Qubit × B) → ℂ := fun q xb =>
    (Real.sqrt (p xb.1) : ℂ) *
      ∑ a : Qubit, ∑ a' : Qubit, star (F q.1.1.1 a q.1.2) * g (a, (t, xb.2)) (a', q.1.1) * E a' xb.1
  have hInner : ∀ q1 q2 : Idx,
      star (v q1) ⬝ᵥ v q2 =
        if q1 = q2 then (lam q1.1.1.1 q1.1.2 : ℂ) else 0 := by
    intro ⟨⟨⟨c1, s1⟩, j1⟩, h1⟩ ⟨⟨⟨c2, s2⟩, j2⟩, h2⟩
    have hDot : star (v ⟨⟨⟨c1, s1⟩, j1⟩, h1⟩) ⬝ᵥ v ⟨⟨⟨c2, s2⟩, j2⟩, h2⟩ =
        ((F c2)ᴴ * outputOrderMap g rA t (Matrix.single (c2, s2) (c1, s1) 1) * F c1) j2 j1 := by
      simp only [dotProduct, Pi.star_apply, v, Fintype.sum_prod_type, star_mul,
        Matrix.mul_apply, Matrix.conjTranspose_apply, hOutSingle]
      have hSqrt : ∀ x : Qubit, star (Real.sqrt (p x) : ℂ) * (Real.sqrt (p x) : ℂ) = (p x : ℂ) := by
        intro x
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp_nn x)]
      trans ∑ b : B, ∑ x : Qubit, (p x : ℂ) *
          (∑ a2 : Qubit, star (F c2 a2 j2) * ∑ a2' : Qubit, g (a2, (t, b)) (a2', (c2, s2)) * E a2' x) *
          star (∑ a1 : Qubit, star (F c1 a1 j1) * ∑ a1' : Qubit, g (a1, (t, b)) (a1', (c1, s1)) * E a1' x)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => ?_
        have hS1 : (∑ a1 : Qubit, ∑ a1' : Qubit, star (F c1 a1 j1) * g (a1, (t, b)) (a1', (c1, s1)) * E a1' x) =
            ∑ a1 : Qubit, star (F c1 a1 j1) * ∑ a1' : Qubit, g (a1, (t, b)) (a1', (c1, s1)) * E a1' x := by
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a1' _ => by ring
        have hS2 : (∑ a2 : Qubit, ∑ a2' : Qubit, star (F c2 a2 j2) * g (a2, (t, b)) (a2', (c2, s2)) * E a2' x) =
            ∑ a2 : Qubit, star (F c2 a2 j2) * ∑ a2' : Qubit, g (a2, (t, b)) (a2', (c2, s2)) * E a2' x := by
          refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a2' _ => by ring
        rw [hS1, hS2]
        calc star (∑ a1 : Qubit, star (F c1 a1 j1) * ∑ a1' : Qubit, g (a1, (t, b)) (a1', (c1, s1)) * E a1' x) *
                star (Real.sqrt (p x) : ℂ) *
                ((Real.sqrt (p x) : ℂ) *
                  (∑ a2 : Qubit, star (F c2 a2 j2) * ∑ a2' : Qubit, g (a2, (t, b)) (a2', (c2, s2)) * E a2' x))
            = (star (Real.sqrt (p x) : ℂ) * (Real.sqrt (p x) : ℂ)) *
                (∑ a2 : Qubit, star (F c2 a2 j2) * ∑ a2' : Qubit, g (a2, (t, b)) (a2', (c2, s2)) * E a2' x) *
                star (∑ a1 : Qubit, star (F c1 a1 j1) * ∑ a1' : Qubit, g (a1, (t, b)) (a1', (c1, s1)) * E a1' x) := by ring
          _ = _ := by rw [hSqrt x]
      · trans ∑ b : B, ∑ a1 : Qubit, ∑ a2 : Qubit,
            star (F c2 a2 j2) *
              (∑ x : Qubit, (p x : ℂ) *
                (∑ a2' : Qubit, g (a2, (t, b)) (a2', (c2, s2)) * E a2' x) *
                star (∑ a1' : Qubit, g (a1, (t, b)) (a1', (c1, s1)) * E a1' x)) *
              F c1 a1 j1
        · refine Finset.sum_congr rfl fun b _ => ?_
          have hStar : ∀ x : Qubit,
              star (∑ a1 : Qubit, star (F c1 a1 j1) * ∑ a1' : Qubit, g (a1, (t, b)) (a1', (c1, s1)) * E a1' x) =
              ∑ a1 : Qubit, F c1 a1 j1 * star (∑ a1' : Qubit, g (a1, (t, b)) (a1', (c1, s1)) * E a1' x) := by
            intro x
            rw [star_sum]
            refine Finset.sum_congr rfl fun a1 _ => ?_
            rw [star_mul, star_star, mul_comm]
          simp_rw [hStar]
          let S2 : Qubit → Qubit → ℂ := fun a2 x => ∑ a2' : Qubit, g (a2, (t, b)) (a2', (c2, s2)) * E a2' x
          let S1 : Qubit → Qubit → ℂ := fun a1 x => star (∑ a1' : Qubit, g (a1, (t, b)) (a1', (c1, s1)) * E a1' x)
          change ∑ x : Qubit, (p x : ℂ) * (∑ a2 : Qubit, star (F c2 a2 j2) * S2 a2 x) *
                (∑ a1 : Qubit, F c1 a1 j1 * S1 a1 x) =
              ∑ a1 : Qubit, ∑ a2 : Qubit, star (F c2 a2 j2) *
                (∑ x : Qubit, (p x : ℂ) * S2 a2 x * S1 a1 x) * F c1 a1 j1
          calc ∑ x : Qubit, (p x : ℂ) * (∑ a2 : Qubit, star (F c2 a2 j2) * S2 a2 x) *
                  (∑ a1 : Qubit, F c1 a1 j1 * S1 a1 x)
              = ∑ x : Qubit, ∑ a1 : Qubit, ∑ a2 : Qubit,
                  star (F c2 a2 j2) * ((p x : ℂ) * S2 a2 x * S1 a1 x) * F c1 a1 j1 := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a1 _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun a2 _ => by ring
            _ = ∑ a1 : Qubit, ∑ x : Qubit, ∑ a2 : Qubit,
                  star (F c2 a2 j2) * ((p x : ℂ) * S2 a2 x * S1 a1 x) * F c1 a1 j1 :=
                Finset.sum_comm
            _ = ∑ a1 : Qubit, ∑ a2 : Qubit, ∑ x : Qubit,
                  star (F c2 a2 j2) * ((p x : ℂ) * S2 a2 x * S1 a1 x) * F c1 a1 j1 :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ a1 : Qubit, ∑ a2 : Qubit, star (F c2 a2 j2) *
                  (∑ x : Qubit, (p x : ℂ) * S2 a2 x * S1 a1 x) * F c1 a1 j1 := by
                refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
        · let T : B → Qubit → Qubit → ℂ := fun b a2 a1 =>
              ∑ x : Qubit, (p x : ℂ) *
                (∑ a2' : Qubit, g (a2, (t, b)) (a2', (c2, s2)) * E a2' x) *
                star (∑ a1' : Qubit, g (a1, (t, b)) (a1', (c1, s1)) * E a1' x)
          change ∑ b : B, ∑ a1 : Qubit, ∑ a2 : Qubit, star (F c2 a2 j2) * T b a2 a1 * F c1 a1 j1 =
              ∑ a1 : Qubit, (∑ a2 : Qubit, star (F c2 a2 j2) * ∑ b : B, T b a2 a1) * F c1 a1 j1
          calc ∑ b : B, ∑ a1 : Qubit, ∑ a2 : Qubit, star (F c2 a2 j2) * T b a2 a1 * F c1 a1 j1
              = ∑ a1 : Qubit, ∑ b : B, ∑ a2 : Qubit, star (F c2 a2 j2) * T b a2 a1 * F c1 a1 j1 :=
                Finset.sum_comm
            _ = ∑ a1 : Qubit, ∑ a2 : Qubit, ∑ b : B, star (F c2 a2 j2) * T b a2 a1 * F c1 a1 j1 :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ a1 : Qubit, (∑ a2 : Qubit, star (F c2 a2 j2) * ∑ b : B, T b a2 a1) * F c1 a1 j1 := by
                refine Finset.sum_congr rfl fun a1 _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a2 _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
    rw [hDot, hForm, trace_orderProj_single, trace_orderProj_single]
    by_cases hcs : (c2, s2) = (c1, s1)
    · rcases Prod.mk.inj hcs with ⟨rfl, rfl⟩
      simp only [true_and]
      have hOut : ((F c2)ᴴ * ((if c2 = 0 then (1 : ℂ) else 0) • σ 0 +
          (if c2 = 1 then (1 : ℂ) else 0) • σ 1) * F c2) j2 j1 =
          ((F c2)ᴴ * σ c2 * F c2) j2 j1 := by
        rcases qubit_eq_zero_or_one c2 with rfl | rfl <;> simp
      rw [hOut, hFσF c2 j2 j1]
      by_cases hj : j1 = j2
      · subst hj; simp
      · have hne : (⟨⟨⟨c2, s2⟩, j1⟩, h1⟩ : Idx) ≠ ⟨⟨⟨c2, s2⟩, j2⟩, h2⟩ :=
          fun heq => hj (congrArg (fun q : Idx => q.1.2) heq)
        rw [if_neg (Ne.symm hj), if_neg hne]
    · have hne : (⟨⟨⟨c1, s1⟩, j1⟩, h1⟩ : Idx) ≠ ⟨⟨⟨c2, s2⟩, j2⟩, h2⟩ := by
        intro heq; apply hcs
        have h' := congrArg (fun q : Idx => q.1.1) heq
        exact h'.symm
      simp [hcs, hne]
  have hNonzero : ∀ q : Idx, star (v q) ⬝ᵥ v q ≠ 0 := fun q => by
    rw [hInner q q, if_pos rfl]
    exact Complex.ofReal_ne_zero.mpr q.2.ne'
  have hOrth : ∀ q1 q2 : Idx, q1 ≠ q2 → star (v q1) ⬝ᵥ v q2 = 0 := fun q1 q2 hne => by
    rw [hInner q1 q2, if_neg hne]
  have hBound2 : (∑ c : Qubit, ∑ j : Qubit, if 0 < lam c j then 1 else 0) ≤ 2 := by
    have hC := card_le_of_pairwise_orthogonal_nonzero v hNonzero hOrth
    rw [hCardIdx, Fintype.card_prod, Fintype.card_fin] at hC
    have hb : 0 < Fintype.card B := Fintype.card_pos
    nlinarith
  refine ⟨hBound2, ?_⟩
  intro hp1_zero
  -- When p1 = 0, v q (1, b) = 0, so restrict to B → ℂ!
  let w : Idx → B → ℂ := fun q b => v q (0, b)
  have hw_dot : ∀ q1 q2 : Idx, star (w q1) ⬝ᵥ w q2 = star (v q1) ⬝ᵥ v q2 := by
    intro q1 q2
    simp only [dotProduct, Pi.star_apply, w, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hv1 : ∀ q : Idx, ∀ b : B, v q (1, b) = 0 := by
      intro q b; simp [v, p, hp1_zero]
    simp [hv1]
  have hC1 := card_le_of_pairwise_orthogonal_nonzero w
    (fun q => by rw [hw_dot]; exact hNonzero q)
    (fun q1 q2 hne => by rw [hw_dot]; exact hOrth q1 q2 hne)
  rw [hCardIdx] at hC1
  have hb : 0 < Fintype.card B := Fintype.card_pos
  nlinarith

/-- Helper: if `A : CMatrix ι ι` satisfies `Matrix.trace (Aᴴ * A) = 0`, then `A = 0`. -/
theorem eq_zero_of_trace_conjTranspose_mul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : CMatrix ι ι) (h : Matrix.trace (Aᴴ * A) = 0) : A = 0 := by
  have hRe : ∑ i : ι, ∑ j : ι, Complex.normSq (A j i) = 0 := by
    have h1 := congrArg Complex.re h
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.zero_re] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  ext j i
  have hnn : ∀ i' ∈ Finset.univ, 0 ≤ ∑ j' : ι, Complex.normSq (A j' i') := fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hRe i (Finset.mem_univ i)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp hi j (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp hj

/-- **10-Line Projection-Trace Equality Lemma:**
If `M, Q` are Hermitian projections (`Pᴴ = P, P * P = P`) with `Tr((1 - Q) * M) = 0` and
`Tr M = Tr Q`, then `M = Q`! -/
theorem proj_eq_of_trace_complement_mul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M Q : CMatrix ι ι)
    (hMH : M.IsHermitian) (hM2 : M * M = M)
    (hQH : Q.IsHermitian) (hQ2 : Q * Q = Q)
    (hComp : Matrix.trace ((1 - Q) * M) = 0)
    (hTr : Matrix.trace M = Matrix.trace Q) :
    M = Q := by
  have h1Q_H : (1 - Q).IsHermitian := Matrix.isHermitian_one.sub hQH
  have h1Q_2 : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.one_mul, Matrix.mul_one, hQ2]; abel
  have hProd0 : (1 - Q) * M = 0 := by
    apply eq_zero_of_trace_conjTranspose_mul_eq_zero
    rw [Matrix.conjTranspose_mul, hMH.eq, h1Q_H.eq]
    calc Matrix.trace (M * (1 - Q) * ((1 - Q) * M))
        = Matrix.trace ((1 - Q) * M * (M * (1 - Q))) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((1 - Q) * (M * M) * (1 - Q)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (((1 - Q) * M) * (1 - Q)) := by rw [hM2]
      _ = Matrix.trace ((1 - Q) * ((1 - Q) * M)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (((1 - Q) * (1 - Q)) * M) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [h1Q_2, hComp]
  have hQM : Q * M = M := by
    have h := hProd0
    rw [Matrix.sub_mul, Matrix.one_mul] at h
    exact (sub_eq_zero.mp h).symm
  have hMQ : M * Q = M := by
    have h := congrArg Matrix.conjTranspose hQM
    rw [Matrix.conjTranspose_mul, hMH.eq, hQH.eq] at h
    exact h
  have hDiff_H : (Q - M).IsHermitian := hQH.sub hMH
  have hDiff_2 : (Q - M) * (Q - M) = Q - M := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQ2, hQM, hMQ, hM2]; abel
  have hDiff0 : Q - M = 0 := by
    apply eq_zero_of_trace_conjTranspose_mul_eq_zero
    rw [hDiff_H.eq, hDiff_2, Matrix.trace_sub, hTr, sub_self]
  exact (sub_eq_zero.mp hDiff0).symm

/-- Helper: `Tr((P ⊗ₖ orderProj t) * M) = Tr(P * (fun a1 a2 => ∑ b, M (a1, (t, b)) (a2, (t, b))))`. -/
theorem trace_proj_orderProj_mul_any {B : Type} [Fintype B] [DecidableEq B]
    (P : CMatrix Qubit Qubit) (t : Qubit)
    (M : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) :
    Matrix.trace ((P ⊗ₖ orderProj (B := B) t) * M) =
      Matrix.trace (P * Matrix.of (fun a1 a2 => ∑ b : B, M (a1, (t, b)) (a2, (t, b)))) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    orderProj, Matrix.diagonal_apply, Matrix.of_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [Finset.sum_eq_single t]
  · simp_rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) Finset.sum_comm
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.sum_eq_single t]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro b2 _ hb2; simp [Ne.symm hb2]
      · intro h; exact (h (Finset.mem_univ b)).elim
    · intro t2 _ ht2; apply Finset.sum_eq_zero; intro b2 _; simp [Ne.symm ht2]
    · intro h; exact (h (Finset.mem_univ t)).elim
  · intro t' _ ht'
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro a2 _
    apply Finset.sum_eq_zero; intro t2 _
    apply Finset.sum_eq_zero; intro b2 _
    simp [ht']
  · intro h; exact (h (Finset.mem_univ t)).elim

/-- Helper: trace of `(P ⊗ₖ orderProj t) * (g * (rA ⊗ₖ Z) * gᴴ)` equals `Tr(P * outputOrderMap g rA t Z)`. -/
private theorem trace_proj_orderProj_mul_conj {B : Type} [Fintype B] [DecidableEq B]
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (rA P : CMatrix Qubit Qubit) (Z : CMatrix (Qubit × B) (Qubit × B)) (t : Qubit) :
    Matrix.trace ((P ⊗ₖ orderProj (B := B) t) * (g * (rA ⊗ₖ Z) * gᴴ)) =
      Matrix.trace (P * outputOrderMap g rA t Z) :=
  trace_proj_orderProj_mul_any P t (g * (rA ⊗ₖ Z) * gᴴ)

/-- Helper: `orderProj 0 + orderProj 1 = 1` and `orderProj c * orderProj d = if c = d then orderProj c else 0`. -/
theorem orderProj_add_sum {B : Type} [DecidableEq B] :
    orderProj (B := B) 0 + orderProj (B := B) 1 = 1 := by
  ext ⟨c1, b1⟩ ⟨c2, b2⟩
  rcases qubit_eq_zero_or_one c1 with rfl | rfl <;>
  rcases qubit_eq_zero_or_one c2 with rfl | rfl <;>
  by_cases hb : b1 = b2 <;>
    simp [orderProj, Matrix.one_apply, Prod.mk.injEq, hb]

theorem orderProj_herm {B : Type} [DecidableEq B] (c : Qubit) :
    (orderProj (B := B) c).IsHermitian := by
  ext ⟨c1, b1⟩ ⟨c2, b2⟩
  by_cases h : (c1, b1) = (c2, b2)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    by_cases hc : c1 = c <;> simp [orderProj, hc]
  · simp [orderProj, h, Ne.symm h]

theorem orderProj_mul {B : Type} [Fintype B] [DecidableEq B] (c d : Qubit) :
    orderProj (B := B) c * orderProj (B := B) d = if c = d then orderProj (B := B) c else 0 := by
  ext ⟨c1, b1⟩ ⟨c2, b2⟩
  simp only [orderProj, Matrix.diagonal_mul, Matrix.diagonal_apply]
  by_cases h : (c1, b1) = (c2, b2)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    rcases qubit_eq_zero_or_one c with rfl | rfl <;>
    rcases qubit_eq_zero_or_one d with rfl | rfl <;>
    rcases qubit_eq_zero_or_one c1 with rfl | rfl <;> simp
  · by_cases hcd : c = d <;> simp [h, hcd]

theorem trace_orderProj_self {B : Type} [Fintype B] [DecidableEq B] (c : Qubit) :
    Matrix.trace (orderProj (B := B) c) = (Fintype.card B : ℂ) := by
  have h := trace_orderProj_mul (B := B) c 1
  rw [Matrix.mul_one] at h; rw [h]; simp

/-- Helper: trace of a Kronecker product `Matrix.trace (A ⊗ₖ B) = Matrix.trace A * Matrix.trace B`. -/
theorem trace_kronecker_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : CMatrix ι ι) (B : CMatrix κ κ) :
    Matrix.trace (A ⊗ₖ B) = Matrix.trace A * Matrix.trace B := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- **Pure-Site Local Action (`product_pure_local_action`):**
On a product state `ω = rA ⊗ₖ rB` where `rA = E * diagProj2 0 * Eᴴ` is pure, every local-A gate
`g` (`localLiftA g ∈ ctx.G`) maps each block `rA ⊗ₖ orderProj c` onto `P c ⊗ₖ orderProj (π c)` for
a bijection `π : Qubit → Qubit` and rank-1 projectors `P c` (`P c = F c * diagProj2 0 * (F c)ᴴ`). -/
theorem product_pure_local_action {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (rA rB : CMatrix Qubit Qubit)
    (E : CMatrix Qubit Qubit) (hE : Eᴴ * E = 1 ∧ E * Eᴴ = 1)
    (hrA_eq : rA = E * diagProj2 0 * Eᴴ)
    (hrB : rB.PosSemidef) (hrB_tr : Matrix.trace rB = 1)
    (hProd : ctx.ω.matrix = rA ⊗ₖ rB)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) :
    ∃ (π : Qubit → Qubit) (P : Qubit → CMatrix Qubit Qubit),
      Function.Bijective π ∧
      (∀ c, (P c).IsHermitian ∧ P c * P c = P c ∧ Matrix.trace (P c) = 1) ∧
      (∀ c, g * (rA ⊗ₖ orderProj (B := B) c) * gᴴ = P c ⊗ₖ orderProj (B := B) (π c)) := by
  have hrA : rA.PosSemidef := by
    rw [hrA_eq]; exact (diagProj2_pos 0).mul_mul_conjTranspose_same E
  have hrA_tr : Matrix.trace rA = 1 := by
    rw [hrA_eq]
    calc Matrix.trace (E * diagProj2 0 * Eᴴ)
        = Matrix.trace (Eᴴ * (E * diagProj2 0)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Eᴴ * E) * diagProj2 0) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (diagProj2 0) := by rw [hE.1, Matrix.one_mul]
      _ = 1 := by simp [Matrix.trace, diagProj2]
  have hrA_2 : rA * rA = rA := by
    rw [hrA_eq]
    calc E * diagProj2 0 * Eᴴ * (E * diagProj2 0 * Eᴴ)
        = E * diagProj2 0 * (Eᴴ * E) * diagProj2 0 * Eᴴ := by simp only [Matrix.mul_assoc]
      _ = E * (diagProj2 0 * diagProj2 0) * Eᴴ := by rw [hE.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = E * diagProj2 0 * Eᴴ := by
          have : diagProj2 0 * diagProj2 0 = diagProj2 0 := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two]
          rw [this]
  have hUnit : gᴴ * g = 1 ∧ g * gᴴ = 1 := by
    have hU := ctx.hG_unit _ hg
    have h1 : gᴴ * g = 1 := by
      have hL := hU.1
      rw [localLiftA_conjTranspose, localLiftA_mul] at hL
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      simpa only [localLiftA_apply, Matrix.one_apply, ite_true, one_mul, Prod.mk.injEq, and_true] using
        congrFun (congrFun hL ((a1, 0), m1)) ((a2, 0), m2)
    exact ⟨h1, mul_eq_one_comm.mp h1⟩
  obtain ⟨hσ_pos, hσ_tr, hForm⟩ :=
    outputOrderMap_formula ctx rA rB hrA hrB hrA_tr hrB_tr hProd g hg
  let σ : Qubit → Qubit → CMatrix Qubit Qubit := fun t c =>
    ((Fintype.card B : ℂ)⁻¹) • outputOrderMap g rA t (orderProj c)
  have hDiag : ∀ t c, ∃ (F : CMatrix Qubit Qubit) (l0 l1 : ℝ),
      (Fᴴ * F = 1 ∧ F * Fᴴ = 1) ∧ 0 ≤ l0 ∧ 0 ≤ l1 ∧
      σ t c = (l0 : ℂ) • (F * diagProj2 0 * Fᴴ) + (l1 : ℂ) • (F * diagProj2 1 * Fᴴ) := by
    intro t c
    obtain ⟨F, l0, l1, h1, h2, hl0, hl1, heq⟩ :=
      exists_orthonormal_eigenbasis_psd_qubit (σ t c) (hσ_pos t c)
    exact ⟨F, l0, l1, ⟨h1, h2⟩, hl0, hl1, heq⟩
  choose F l0 l1 hF_unit hl0 hl1 hσ_diag using hDiag
  let lam : Qubit → Qubit → Qubit → ℝ := fun t c j => if j = 0 then l0 t c else l1 t c
  have hlam_nn : ∀ t c j, 0 ≤ lam t c j := fun t c j => by
    rcases qubit_eq_zero_or_one j with rfl | rfl <;> simp [lam, hl0, hl1]
  have hTr_σ : ∀ t c, Matrix.trace (σ t c) = ((lam t c 0 + lam t c 1 : ℝ) : ℂ) := by
    intro t c
    rw [hσ_diag t c, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
    have hTrD : ∀ j : Qubit, Matrix.trace (F t c * diagProj2 j * (F t c)ᴴ) = 1 := by
      intro j
      calc Matrix.trace (F t c * diagProj2 j * (F t c)ᴴ)
          = Matrix.trace ((F t c)ᴴ * (F t c * diagProj2 j)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (((F t c)ᴴ * F t c) * diagProj2 j) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace (diagProj2 j) := by rw [(hF_unit t c).1, Matrix.one_mul]
        _ = 1 := by rcases qubit_eq_zero_or_one j with rfl | rfl <;> simp [Matrix.trace, diagProj2]
    rw [hTrD 0, hTrD 1]; simp [lam, smul_eq_mul]
  have hSum1 : ∀ c : Qubit, lam 0 c 0 + lam 0 c 1 + (lam 1 c 0 + lam 1 c 1) = 1 := by
    intro c
    have h := hσ_tr c
    change Matrix.trace (σ 0 c) + Matrix.trace (σ 1 c) = 1 at h
    rw [hTr_σ 0 c, hTr_σ 1 c, ← Complex.ofReal_add] at h
    exact Complex.ofReal_injective (by simpa using h)
  have hrA_diag : rA = ((1 : ℝ) : ℂ) • (E * diagProj2 0 * Eᴴ) + ((0 : ℝ) : ℂ) • (E * diagProj2 1 * Eᴴ) := by
    simp [hrA_eq]
  have hCnt : ∀ t : Qubit, (∑ c : Qubit, ∑ j : Qubit, if 0 < lam t c j then 1 else 0) ≤ 1 := by
    intro t
    exact (outputOrderMap_pos_eigen_count g E 1 0 zero_le_one le_rfl rA hrA_diag t (σ t) (hForm t)
      (F t) (lam t) (hF_unit t) (fun c => by simpa [lam] using hσ_diag t c)).2 rfl
  have hPosExists : ∀ c : Qubit, ∃ t : Qubit, ∃ j : Qubit, 0 < lam t c j := by
    intro c
    by_contra h
    push_neg at h
    have h0 : lam 0 c 0 = 0 := le_antisymm (h 0 0) (hlam_nn 0 c 0)
    have h1 : lam 0 c 1 = 0 := le_antisymm (h 0 1) (hlam_nn 0 c 1)
    have h2 : lam 1 c 0 = 0 := le_antisymm (h 1 0) (hlam_nn 1 c 0)
    have h3 : lam 1 c 1 = 0 := le_antisymm (h 1 1) (hlam_nn 1 c 1)
    linarith [hSum1 c]
  have hUniqT : ∀ t c1 c2 j1 j2 : Qubit, 0 < lam t c1 j1 → 0 < lam t c2 j2 → c1 = c2 ∧ j1 = j2 := by
    intro t c1 c2 j1 j2 h1 h2
    have hc := hCnt t
    simp only [Fin.sum_univ_two] at hc
    rcases qubit_eq_zero_or_one c1 with rfl | rfl <;>
    rcases qubit_eq_zero_or_one c2 with rfl | rfl <;>
    rcases qubit_eq_zero_or_one j1 with rfl | rfl <;>
    rcases qubit_eq_zero_or_one j2 with rfl | rfl <;>
      first | exact ⟨rfl, rfl⟩ | (split_ifs at hc <;> omega)
  choose π jStar hStar using hPosExists
  have hπ_inj : Function.Injective π := by
    intro c1 c2 heq
    have h2 : 0 < lam (π c1) c2 (jStar c2) := by rw [heq]; exact hStar c2
    exact (hUniqT (π c1) c1 c2 (jStar c1) (jStar c2) (hStar c1) h2).1
  have hπ_bij : Function.Bijective π := Finite.injective_iff_bijective.mp hπ_inj
  have hOtherZero : ∀ c t : Qubit, t ≠ π c → σ t c = 0 := by
    intro c t ht
    obtain ⟨c', hc'⟩ := hπ_bij.2 t
    have hcc' : c' ≠ c := fun h => ht (by rw [← hc', h])
    have h0 : ∀ j : Qubit, lam t c j = 0 := by
      intro j
      by_contra hne
      have hpos : 0 < lam t c j := lt_of_le_of_ne (hlam_nn t c j) (Ne.symm hne)
      have hpos' : 0 < lam t c' (jStar c') := by rw [← hc']; exact hStar c'
      exact hcc' (hUniqT t c' c (jStar c') j hpos' hpos).1
    rw [hσ_diag t c]
    have hl0' : l0 t c = 0 := by simpa [lam] using h0 0
    have hl1' : l1 t c = 0 := by simpa [lam] using h0 1
    simp [hl0', hl1']
  have hMainEq : ∀ c : Qubit, σ (π c) c = F (π c) c * diagProj2 (jStar c) * (F (π c) c)ᴴ := by
    intro c
    have hOtherJ : ∀ j : Qubit, j ≠ jStar c → lam (π c) c j = 0 := by
      intro j hj
      by_contra hne
      have hpos : 0 < lam (π c) c j := lt_of_le_of_ne (hlam_nn (π c) c j) (Ne.symm hne)
      exact hj (hUniqT (π c) c c (jStar c) j (hStar c) hpos).2.symm
    have hLam1 : lam (π c) c (jStar c) = 1 := by
      have hS := hSum1 c
      have hOtherT : ∀ t : Qubit, t ≠ π c → lam t c 0 + lam t c 1 = 0 := by
        intro t ht
        have hz := congrArg Matrix.trace (hOtherZero c t ht)
        rw [hTr_σ t c, Matrix.trace_zero] at hz
        exact Complex.ofReal_injective (by simpa using hz)
      rcases qubit_eq_zero_or_one (π c) with hπ0 | hπ1
      · have h1 := hOtherT 1 (by rw [hπ0]; decide)
        rw [hπ0] at hOtherJ ⊢
        rcases qubit_eq_zero_or_one (jStar c) with hj0 | hj1
        · have := hOtherJ 1 (by rw [hj0]; decide); rw [hj0]; linarith
        · have := hOtherJ 0 (by rw [hj1]; decide); rw [hj1]; linarith
      · have h0 := hOtherT 0 (by rw [hπ1]; decide)
        rw [hπ1] at hOtherJ ⊢
        rcases qubit_eq_zero_or_one (jStar c) with hj0 | hj1
        · have := hOtherJ 1 (by rw [hj0]; decide); rw [hj0]; linarith
        · have := hOtherJ 0 (by rw [hj1]; decide); rw [hj1]; linarith
    rw [hσ_diag (π c) c]
    rcases qubit_eq_zero_or_one (jStar c) with hj0 | hj1
    · rw [hj0] at hLam1 hOtherJ ⊢
      have hl0' : l0 (π c) c = 1 := by simpa [lam] using hLam1
      have hl1' : l1 (π c) c = 0 := by simpa [lam] using hOtherJ 1 (by decide)
      simp [hl0', hl1']
    · rw [hj1] at hLam1 hOtherJ ⊢
      have hl1' : l1 (π c) c = 1 := by simpa [lam] using hLam1
      have hl0' : l0 (π c) c = 0 := by simpa [lam] using hOtherJ 0 (by decide)
      simp [hl0', hl1']
  let P : Qubit → CMatrix Qubit Qubit := fun c => F (π c) c * diagProj2 (jStar c) * (F (π c) c)ᴴ
  have hP_props : ∀ c, (P c).IsHermitian ∧ P c * P c = P c ∧ Matrix.trace (P c) = 1 := by
    intro c
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [P]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, (diagProj2_herm (jStar c)).eq, Matrix.mul_assoc]
    · dsimp only [P]
      calc F (π c) c * diagProj2 (jStar c) * (F (π c) c)ᴴ * (F (π c) c * diagProj2 (jStar c) * (F (π c) c)ᴴ)
          = F (π c) c * diagProj2 (jStar c) * ((F (π c) c)ᴴ * F (π c) c) * diagProj2 (jStar c) * (F (π c) c)ᴴ := by
              simp only [Matrix.mul_assoc]
        _ = F (π c) c * (diagProj2 (jStar c) * diagProj2 (jStar c)) * (F (π c) c)ᴴ := by
              rw [(hF_unit (π c) c).1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = F (π c) c * diagProj2 (jStar c) * (F (π c) c)ᴴ := by
              have : diagProj2 (jStar c) * diagProj2 (jStar c) = diagProj2 (jStar c) := by
                rcases qubit_eq_zero_or_one (jStar c) with h0 | h1
                · rw [h0]; ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two]
                · rw [h1]; ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two]
              rw [this]
    · dsimp only [P]
      calc Matrix.trace (F (π c) c * diagProj2 (jStar c) * (F (π c) c)ᴴ)
          = Matrix.trace ((F (π c) c)ᴴ * (F (π c) c * diagProj2 (jStar c))) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (((F (π c) c)ᴴ * F (π c) c) * diagProj2 (jStar c)) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace (diagProj2 (jStar c)) := by rw [(hF_unit (π c) c).1, Matrix.one_mul]
        _ = 1 := by
            rcases qubit_eq_zero_or_one (jStar c) with h0 | h1
            · rw [h0]; simp [Matrix.trace, diagProj2]
            · rw [h1]; simp [Matrix.trace, diagProj2]
  refine ⟨π, P, hπ_bij, hP_props, ?_⟩
  intro c
  let M := g * (rA ⊗ₖ orderProj (B := B) c) * gᴴ
  let Q := P c ⊗ₖ orderProj (B := B) (π c)
  have hMH : M.IsHermitian := by
    dsimp only [M]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker,
      hrA.isHermitian.eq, (orderProj_herm c).eq, Matrix.mul_assoc]
  have hM2 : M * M = M := by
    dsimp only [M]
    calc g * (rA ⊗ₖ orderProj c) * gᴴ * (g * (rA ⊗ₖ orderProj c) * gᴴ)
        = g * (rA ⊗ₖ orderProj c) * (gᴴ * g) * (rA ⊗ₖ orderProj c) * gᴴ := by simp only [Matrix.mul_assoc]
      _ = g * ((rA ⊗ₖ orderProj c) * (rA ⊗ₖ orderProj c)) * gᴴ := by rw [hUnit.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = g * (rA ⊗ₖ orderProj c) * gᴴ := by rw [← Matrix.mul_kronecker_mul, hrA_2, orderProj_mul, if_pos rfl]
  have hQH : Q.IsHermitian := by
    dsimp only [Q]; rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, (hP_props c).1.eq, (orderProj_herm (π c)).eq]
  have hQ2 : Q * Q = Q := by
    dsimp only [Q]; rw [← Matrix.mul_kronecker_mul, (hP_props c).2.1, orderProj_mul, if_pos rfl]
  have hTrM : Matrix.trace M = (Fintype.card B : ℂ) := by
    dsimp only [M]
    calc Matrix.trace (g * (rA ⊗ₖ orderProj c) * gᴴ)
        = Matrix.trace (gᴴ * (g * (rA ⊗ₖ orderProj c))) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((gᴴ * g) * (rA ⊗ₖ orderProj c)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (rA ⊗ₖ orderProj c) := by rw [hUnit.1, Matrix.one_mul]
      _ = (Fintype.card B : ℂ) := by rw [trace_kronecker_eq, hrA_tr, trace_orderProj_self, one_mul]
  have hTrQ : Matrix.trace Q = (Fintype.card B : ℂ) := by
    dsimp only [Q]; rw [trace_kronecker_eq, (hP_props c).2.2, trace_orderProj_self, one_mul]
  have hComp : Matrix.trace ((1 - Q) * M) = 0 := by
    let t1 : Qubit := if π c = 0 then 1 else 0
    have ht1_ne : t1 ≠ π c := by
      rcases qubit_eq_zero_or_one (π c) with h0 | h1
      · simp [t1, h0]
      · simp [t1, h1]
    have h1Q : (1 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) - Q =
        ((1 - P c) ⊗ₖ orderProj (B := B) (π c)) + ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t1) := by
      have hSumOP : orderProj (B := B) (π c) + orderProj (B := B) t1 = 1 := by
        rcases qubit_eq_zero_or_one (π c) with h0 | h1
        · dsimp only [t1]; rw [h0, if_pos rfl]; exact orderProj_add_sum
        · dsimp only [t1]; rw [h1, if_neg (by decide), add_comm]; exact orderProj_add_sum
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      have hS := congrFun (congrFun hSumOP m1) m2
      simp only [Q, Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Prod.mk.injEq] at hS ⊢
      by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2
      · subst ha; subst hm; simp only [ite_true, and_self] at hS ⊢; linear_combination -hS
      · subst ha; simp only [hm, ite_false, and_false, ite_true] at hS ⊢; linear_combination -hS
      · subst hm; simp only [ha, ite_false, false_and, ite_true] at hS ⊢; ring
      · simp only [ha, hm, ite_false, and_self] at hS ⊢; ring
    rw [h1Q, Matrix.add_mul, Matrix.trace_add]
    dsimp only [M]
    rw [trace_proj_orderProj_mul_conj, trace_proj_orderProj_mul_conj]
    have hOut_π : outputOrderMap g rA (π c) (orderProj c) = (Fintype.card B : ℂ) • P c := by
      rw [hForm (π c) (orderProj c)]
      have hT : ∀ d : Qubit, Matrix.trace (orderProj d * orderProj (B := B) c) =
          if d = c then (Fintype.card B : ℂ) else 0 := by
        intro d; rw [orderProj_mul]; split_ifs with h <;> simp [trace_orderProj_self]
      rw [hT 0, hT 1]
      rcases qubit_eq_zero_or_one c with rfl | rfl
      · simp only [ite_true, Fin.reduceEq, ite_false, zero_smul, add_zero]
        change (Fintype.card B : ℂ) • σ (π 0) 0 = _; rw [hMainEq 0]
      · simp only [Fin.reduceEq, ite_false, ite_true, zero_smul, zero_add]
        change (Fintype.card B : ℂ) • σ (π 1) 1 = _; rw [hMainEq 1]
    have hOut_t1 : outputOrderMap g rA t1 (orderProj c) = 0 := by
      rw [hForm t1 (orderProj c)]
      have hT : ∀ d : Qubit, Matrix.trace (orderProj d * orderProj (B := B) c) =
          if d = c then (Fintype.card B : ℂ) else 0 := by
        intro d; rw [orderProj_mul]; split_ifs with h <;> simp [trace_orderProj_self]
      rw [hT 0, hT 1]
      rcases qubit_eq_zero_or_one c with rfl | rfl
      · simp only [ite_true, Fin.reduceEq, ite_false, zero_smul, add_zero]
        change (Fintype.card B : ℂ) • σ t1 0 = 0; rw [hOtherZero 0 t1 ht1_ne, smul_zero]
      · simp only [Fin.reduceEq, ite_false, ite_true, zero_smul, zero_add]
        change (Fintype.card B : ℂ) • σ t1 1 = 0; rw [hOtherZero 1 t1 ht1_ne, smul_zero]
    rw [hOut_π, hOut_t1, Matrix.mul_zero, Matrix.trace_zero, add_zero, Matrix.mul_smul,
      Matrix.sub_mul, Matrix.one_mul, (hP_props c).2.1, sub_self, smul_zero, Matrix.trace_zero]
  exact proj_eq_of_trace_complement_mul_eq_zero M Q hMH hM2 hQH hQ2 hComp (hTrM.trans hTrQ.symm)

/-! #### Section 3 Part 2: Unified Product-State Site Classification & Closure -/

/-- Helper: a PSD matrix with trace `0` is `0`. -/
theorem eq_zero_of_posSemidef_trace_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : CMatrix ι ι) (hA : A.PosSemidef) (hTr : Matrix.trace A = 0) : A = 0 := by
  have hH := hA.isHermitian
  let U : CMatrix ι ι := (hH.eigenvectorUnitary : CMatrix ι ι)
  have hU1 : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using hH.eigenvectorUnitary.prop.1
  have hSpec : A = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hSum : ∑ i : ι, hH.eigenvalues i = 0 := by
    have hT : Matrix.trace A = ∑ i : ι, (hH.eigenvalues i : ℂ) := by
      conv_lhs => rw [hSpec]
      calc Matrix.trace (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ)
          = Matrix.trace (Uᴴ * (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)))) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Uᴴ * U) * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) := by
              rw [Matrix.mul_assoc]
        _ = Matrix.trace (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) := by
              rw [hU1, Matrix.one_mul]
        _ = ∑ i : ι, (hH.eigenvalues i : ℂ) := by simp [Matrix.trace]
    rw [hT, ← Complex.ofReal_sum] at hTr
    exact Complex.ofReal_injective (by simpa using hTr)
  have hEig0 : ∀ i : ι, hH.eigenvalues i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hA.eigenvalues_nonneg j)).mp hSum i (Finset.mem_univ i)
  rw [hSpec]
  have hD0 : Matrix.diagonal (fun i : ι => (hH.eigenvalues i : ℂ)) = 0 := by
    ext i j; simp [Matrix.diagonal_apply, hEig0]
  rw [hD0, Matrix.mul_zero, Matrix.zero_mul]

/-- Helper: extract unitarity of `g` from `localLiftA g ∈ ctx.G`. -/
theorem localLiftA_unitary_of_mem_G {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) : gᴴ * g = 1 ∧ g * gᴴ = 1 :=
  LocalLetter.isUnitary_of_mem_G ctx (.siteA g) hg

/-- Helper: `Q a := E * diagProj2 a * Eᴴ` basic properties. -/
theorem basisProj_props (E : CMatrix Qubit Qubit) (hE : Eᴴ * E = 1 ∧ E * Eᴴ = 1) :
    let Q : Qubit → CMatrix Qubit Qubit := fun a => E * diagProj2 a * Eᴴ
    (∀ a, (Q a).IsHermitian) ∧
    (∀ a, (Q a).PosSemidef) ∧
    (∀ a b, Q a * Q b = if a = b then Q a else 0) ∧
    (∀ a, Matrix.trace (Q a) = 1) ∧
    Q 0 + Q 1 = 1 := by
  intro Q
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a; dsimp only [Q]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (diagProj2_herm a).eq, Matrix.mul_assoc]
  · intro a; dsimp only [Q]; exact (diagProj2_pos a).mul_mul_conjTranspose_same E
  · intro a b; dsimp only [Q]
    calc E * diagProj2 a * Eᴴ * (E * diagProj2 b * Eᴴ)
        = E * diagProj2 a * (Eᴴ * E) * diagProj2 b * Eᴴ := by simp only [Matrix.mul_assoc]
      _ = E * (diagProj2 a * diagProj2 b) * Eᴴ := by rw [hE.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = if a = b then E * diagProj2 a * Eᴴ else 0 := by
          have hd : diagProj2 a * diagProj2 b = if a = b then diagProj2 a else 0 := by
            rcases qubit_eq_zero_or_one a with rfl | rfl <;>
            rcases qubit_eq_zero_or_one b with rfl | rfl <;>
            (ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two])
          rw [hd]; split_ifs <;> simp
  · intro a; dsimp only [Q]
    calc Matrix.trace (E * diagProj2 a * Eᴴ)
        = Matrix.trace (Eᴴ * (E * diagProj2 a)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Eᴴ * E) * diagProj2 a) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (diagProj2 a) := by rw [hE.1, Matrix.one_mul]
      _ = 1 := by rcases qubit_eq_zero_or_one a with rfl | rfl <;> simp [Matrix.trace, diagProj2]
  · dsimp only [Q]
    rw [← Matrix.add_mul, ← Matrix.mul_add, diagProj2_sum, Matrix.mul_one, hE.2]

/-- Helper: every `2 × 2` Hermitian idempotent of trace `1` has the form `vecMulVec u (star u)`
for a unit vector `u : Qubit → ℂ` (`star u ⬝ᵥ u = 1`). -/
theorem rank1_proj_eq_vecMulVec (P : CMatrix Qubit Qubit)
    (hH : P.IsHermitian) (h2 : P * P = P) (hTr : Matrix.trace P = 1) :
    ∃ u : Qubit → ℂ, star u ⬝ᵥ u = 1 ∧ P = Matrix.vecMulVec u (star u) := by
  have hPos : P.PosSemidef := by
    have hPeq : P = Pᴴ * P := by rw [hH.eq, h2]
    rw [hPeq]; exact Matrix.posSemidef_conjTranspose_mul_self P
  obtain ⟨F, l0, l1, hF1, hF2, hl0, hl1, hDiag⟩ := exists_orthonormal_eigenbasis_psd_qubit P hPos
  have hEig : l0 * l0 = l0 ∧ l1 * l1 = l1 := by
    have hD2 : (Fᴴ * P * F) * (Fᴴ * P * F) = Fᴴ * P * F := by
      calc (Fᴴ * P * F) * (Fᴴ * P * F)
          = Fᴴ * P * (F * Fᴴ) * P * F := by simp only [Matrix.mul_assoc]
        _ = Fᴴ * (P * P) * F := by rw [hF2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Fᴴ * P * F := by rw [h2]
    have hFPF : Fᴴ * P * F = Matrix.diagonal (fun i : Qubit => if i = 0 then (l0 : ℂ) else (l1 : ℂ)) := by
      rw [hDiag]
      have h0 : Fᴴ * ((l0 : ℂ) • (F * diagProj2 0 * Fᴴ)) * F = (l0 : ℂ) • diagProj2 0 := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        calc Fᴴ * (F * diagProj2 0 * Fᴴ) * F = (Fᴴ * F) * diagProj2 0 * (Fᴴ * F) := by simp only [Matrix.mul_assoc]
          _ = diagProj2 0 := by rw [hF1, Matrix.one_mul, Matrix.mul_one]
      have h1 : Fᴴ * ((l1 : ℂ) • (F * diagProj2 1 * Fᴴ)) * F = (l1 : ℂ) • diagProj2 1 := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        calc Fᴴ * (F * diagProj2 1 * Fᴴ) * F = (Fᴴ * F) * diagProj2 1 * (Fᴴ * F) := by simp only [Matrix.mul_assoc]
          _ = diagProj2 1 := by rw [hF1, Matrix.one_mul, Matrix.mul_one]
      rw [Matrix.mul_add, Matrix.add_mul, h0, h1]
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2]
    rw [hFPF] at hD2
    have e0 := congrFun (congrFun hD2 0) 0
    have e1 := congrFun (congrFun hD2 1) 1
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, ite_true, Fin.reduceEq,
      ite_false, mul_zero, add_zero, zero_add] at e0 e1
    exact ⟨Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using e0),
      Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using e1)⟩
  have hSum : l0 + l1 = 1 := by
    have hB := basisProj_props F ⟨hF1, hF2⟩
    have hT := hTr
    rw [hDiag, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hB.2.2.2.1 0, hB.2.2.2.1 1,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add] at hT
    exact Complex.ofReal_injective (by simpa using hT)
  have hCase : (l0 = 1 ∧ l1 = 0) ∨ (l0 = 0 ∧ l1 = 1) := by
    have h0 : l0 = 0 ∨ l0 = 1 := by
      have : l0 * (l0 - 1) = 0 := by linarith [hEig.1]
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    rcases h0 with h0 | h0
    · exact Or.inr ⟨h0, by linarith⟩
    · exact Or.inl ⟨h0, by linarith⟩
  have hCol : ∀ j : Qubit,
      star (fun a => F a j) ⬝ᵥ (fun a => F a j) = 1 ∧
      F * diagProj2 j * Fᴴ = Matrix.vecMulVec (fun a => F a j) (star (fun a => F a j)) := by
    intro j
    constructor
    · have h1 := congrFun (congrFun hF1 j) j
      simpa only [dotProduct, Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, ite_true] using h1
    · ext a b
      rcases qubit_eq_zero_or_one j with rfl | rfl <;>
      simp [diagProj2, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
        Fin.sum_univ_two]
  rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨fun a => F a 0, (hCol 0).1, ?_⟩
    rw [hDiag, ← (hCol 0).2]; simp
  · refine ⟨fun a => F a 1, (hCol 1).1, ?_⟩
    rw [hDiag, ← (hCol 1).2]; simp

/-- Helper: if `P` is a `2 × 2` rank-1 projector and `Q a = E * diagProj2 a * Eᴴ`, then:
- `Tr(Q 0 * P) = 0 ↔ P = Q 1`,
- `Tr(Q 0 * P) = 1 ↔ P = Q 0`,
- if `P ≠ Q 0` and `P ≠ Q 1`, then any PSD `X` with `Tr(X * Q 0) = 0` and `Tr(X * P) = 0` is `0`. -/
theorem rank1_proj_not_diag_properties (E P : CMatrix Qubit Qubit)
    (hE : Eᴴ * E = 1 ∧ E * Eᴴ = 1)
    (hPH : P.IsHermitian) (hP2 : P * P = P) (hPTr : Matrix.trace P = 1)
    (hne0 : P ≠ E * diagProj2 0 * Eᴴ) (hne1 : P ≠ E * diagProj2 1 * Eᴴ) :
    Matrix.trace ((E * diagProj2 0 * Eᴴ) * P) ≠ 0 ∧
    ∀ X : CMatrix Qubit Qubit, X.PosSemidef →
      Matrix.trace (X * (E * diagProj2 0 * Eᴴ)) = 0 →
      Matrix.trace (X * P) = 0 → X = 0 := by
  let M : CMatrix Qubit Qubit := Eᴴ * P * E
  have hMH : M.IsHermitian := by
    dsimp only [M]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hPH.eq, Matrix.mul_assoc]
  have hM2 : M * M = M := by
    dsimp only [M]
    calc Eᴴ * P * E * (Eᴴ * P * E) = Eᴴ * P * (E * Eᴴ) * P * E := by simp only [Matrix.mul_assoc]
      _ = Eᴴ * (P * P) * E := by rw [hE.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Eᴴ * P * E := by rw [hP2]
  have hMTr : Matrix.trace M = 1 := by
    dsimp only [M]
    calc Matrix.trace (Eᴴ * P * E) = Matrix.trace (E * (Eᴴ * P)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((E * Eᴴ) * P) := by rw [Matrix.mul_assoc]
      _ = 1 := by rw [hE.2, Matrix.one_mul, hPTr]
  have hP_from_M : P = E * M * Eᴴ := by
    dsimp only [M]
    calc P = (E * Eᴴ) * P * (E * Eᴴ) := by rw [hE.2, Matrix.one_mul, Matrix.mul_one]
      _ = E * (Eᴴ * P * E) * Eᴴ := by simp only [Matrix.mul_assoc]
  have hM_ne0 : M ≠ diagProj2 0 := fun h => hne0 (by rw [hP_from_M, h])
  have hM_ne1 : M ≠ diagProj2 1 := fun h => hne1 (by rw [hP_from_M, h])
  have hM10 : M 1 0 = star (M 0 1) := by
    have h := congrFun (congrFun hMH.eq 1) 0
    simpa only [Matrix.conjTranspose_apply] using h.symm
  have hM00_sq : M 0 0 * M 0 0 + M 0 1 * star (M 0 1) = M 0 0 := by
    have h := congrFun (congrFun hM2 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hM10] at h
    exact h
  have hM11_eq : M 1 1 = 1 - M 0 0 := by
    have h := hMTr
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at h
    linear_combination h
  have hM00_ne0 : M 0 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at hM00_sq
    have h01 : M 0 1 = 0 := by
      have hre : (M 0 1 * star (M 0 1)).re = 0 := by rw [hM00_sq]; rfl
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_zero] at hre
      exact hre
    apply hM_ne1
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2, h0, h01, hM10, hM11_eq]
  have hM11_ne0 : M 1 1 ≠ 0 := by
    intro h1
    have h0 : M 0 0 = 1 := by linear_combination hM11_eq - h1
    rw [h0, one_mul] at hM00_sq
    have h01' : M 0 1 * star (M 0 1) = 0 := by linear_combination hM00_sq
    have h01 : M 0 1 = 0 := by
      have hre : (M 0 1 * star (M 0 1)).re = 0 := by rw [h01']; rfl
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_zero] at hre
      exact hre
    apply hM_ne0
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2, h0, h1, h01, hM10]
  constructor
  · have hTrEq : Matrix.trace ((E * diagProj2 0 * Eᴴ) * P) = M 0 0 := by
      rw [hP_from_M]
      calc Matrix.trace ((E * diagProj2 0 * Eᴴ) * (E * M * Eᴴ))
          = Matrix.trace ((E * diagProj2 0 * (Eᴴ * E) * M) * Eᴴ) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Eᴴ * (E * diagProj2 0 * (Eᴴ * E) * M)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Eᴴ * E) * diagProj2 0 * (Eᴴ * E) * M) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (diagProj2 0 * M) := by rw [hE.1, Matrix.one_mul, Matrix.mul_one]
        _ = M 0 0 := by simp [Matrix.trace, Matrix.mul_apply, diagProj2, Fin.sum_univ_two]
    rw [hTrEq]; exact hM00_ne0
  · intro X hX hTX0 hTXP
    let Y : CMatrix Qubit Qubit := Eᴴ * X * E
    have hY_pos : Y.PosSemidef := by
      dsimp only [Y]; simpa only [Matrix.conjTranspose_conjTranspose] using hX.mul_mul_conjTranspose_same Eᴴ
    have hY00 : Y 0 0 = 0 := by
      have hT : Matrix.trace (X * (E * diagProj2 0 * Eᴴ)) = Y 0 0 := by
        calc Matrix.trace (X * (E * diagProj2 0 * Eᴴ))
            = Matrix.trace ((X * (E * diagProj2 0)) * Eᴴ) := by simp only [Matrix.mul_assoc]
          _ = Matrix.trace (Eᴴ * (X * (E * diagProj2 0))) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace ((Eᴴ * X * E) * diagProj2 0) := by simp only [Matrix.mul_assoc]
          _ = Y 0 0 := by simp [Y, Matrix.trace, Matrix.mul_apply, diagProj2, Fin.sum_univ_two]
      rw [← hT]; exact hTX0
    have hY_zero_row0 : Y 0 1 = 0 ∧ Y 1 0 = 0 := by
      have hYH : Y 1 0 = star (Y 0 1) := by
        have h := congrFun (congrFun hY_pos.isHermitian.eq 1) 0
        simpa only [Matrix.conjTranspose_apply] using h.symm
      have h01 : Y 0 1 = 0 := by
        by_contra hne
        let t : ℝ := (Y 1 1).re / (2 * Complex.normSq (Y 0 1)) + 1
        let v : Qubit → ℂ := fun i => if i = 0 then -(t : ℂ) * Y 0 1 else 1
        have hnn := hY_pos.dotProduct_mulVec_nonneg v
        have hVal : star v ⬝ᵥ Y.mulVec v =
            (((Y 1 1).re - 2 * t * Complex.normSq (Y 0 1) : ℝ) : ℂ) := by
          have hY11_im : (Y 1 1).im = 0 := by
            have h := congrFun (congrFun hY_pos.isHermitian.eq 1) 1
            simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
            exact Complex.conj_eq_iff_im.mp h
          have hY11_eq : Y 1 1 = ((Y 1 1).re : ℂ) := by
            apply Complex.ext <;> simp [hY11_im]
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, v, ite_true,
            Fin.reduceEq, ite_false, hY00, hYH, zero_mul, zero_add, mul_one, one_mul, star_one,
            star_neg, star_mul]
          have hStarT : star (t : ℂ) = (t : ℂ) := by simp
          have hns : (Complex.normSq (Y 0 1) : ℂ) = Y 0 1 * star (Y 0 1) := by
            rw [Complex.star_def]; exact (Complex.mul_conj (Y 0 1)).symm
          conv_lhs => rw [hY11_eq]
          rw [hStarT]; push_cast; rw [hns]; ring
        rw [hVal] at hnn
        have hle : (0 : ℝ) ≤ (Y 1 1).re - 2 * t * Complex.normSq (Y 0 1) := by
          rw [Complex.nonneg_iff] at hnn; exact hnn.1
        have hns_pos : 0 < Complex.normSq (Y 0 1) := Complex.normSq_pos.mpr hne
        have hcalc : (Y 1 1).re - 2 * t * Complex.normSq (Y 0 1) = -2 * Complex.normSq (Y 0 1) := by
          dsimp only [t]; field_simp [hns_pos.ne']; ring
        linarith
      exact ⟨h01, by rw [hYH, h01, star_zero]⟩
    have hY11 : Y 1 1 = 0 := by
      have hT : Matrix.trace (X * P) = Y 1 1 * M 1 1 := by
        rw [hP_from_M]
        calc Matrix.trace (X * (E * M * Eᴴ))
            = Matrix.trace ((X * (E * M)) * Eᴴ) := by simp only [Matrix.mul_assoc]
          _ = Matrix.trace (Eᴴ * (X * (E * M))) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace (Y * M) := by dsimp only [Y]; simp only [Matrix.mul_assoc]
          _ = Y 1 1 * M 1 1 := by
              simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, hY00, hY_zero_row0.1, hY_zero_row0.2]
      rw [hT] at hTXP
      exact (mul_eq_zero.mp hTXP).resolve_right hM11_ne0
    have hY0 : Y = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hY00, hY11, hY_zero_row0.1, hY_zero_row0.2]
    calc X = (E * Eᴴ) * X * (E * Eᴴ) := by rw [hE.2, Matrix.one_mul, Matrix.mul_one]
      _ = E * Y * Eᴴ := by dsimp only [Y]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hY0, Matrix.mul_zero, Matrix.zero_mul]

/-- Helper: if a rank-1 projector `P` commutes with `a0 • Q 0 + a1 • Q 1` (`a0 ≠ a1`),
then `P = Q 0 ∨ P = Q 1`. -/
theorem rank1_proj_comm_diag_distinct (E P : CMatrix Qubit Qubit)
    (hE : Eᴴ * E = 1 ∧ E * Eᴴ = 1) (a0 a1 : ℝ) (hne : a0 ≠ a1)
    (_hPH : P.IsHermitian) (hP2 : P * P = P) (hPTr : Matrix.trace P = 1)
    (hComm : P * ((a0 : ℂ) • (E * diagProj2 0 * Eᴴ) + (a1 : ℂ) • (E * diagProj2 1 * Eᴴ)) =
      ((a0 : ℂ) • (E * diagProj2 0 * Eᴴ) + (a1 : ℂ) • (E * diagProj2 1 * Eᴴ)) * P) :
    P = E * diagProj2 0 * Eᴴ ∨ P = E * diagProj2 1 * Eᴴ := by
  let M : CMatrix Qubit Qubit := Eᴴ * P * E
  let D : CMatrix Qubit Qubit := Matrix.diagonal (fun i : Qubit => if i = 0 then (a0 : ℂ) else (a1 : ℂ))
  have hD_eq : (a0 : ℂ) • (E * diagProj2 0 * Eᴴ) + (a1 : ℂ) • (E * diagProj2 1 * Eᴴ) = E * D * Eᴴ := by
    have hD : D = (a0 : ℂ) • diagProj2 0 + (a1 : ℂ) • diagProj2 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, diagProj2]
    rw [hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  have hMD : M * D = D * M := by
    dsimp only [M]
    calc Eᴴ * P * E * D = Eᴴ * P * (E * D * Eᴴ) * E := by simp only [Matrix.mul_assoc, hE.1, Matrix.mul_one]
      _ = Eᴴ * (P * (E * D * Eᴴ)) * E := by simp only [Matrix.mul_assoc]
      _ = Eᴴ * ((E * D * Eᴴ) * P) * E := by rw [← hD_eq, hComm]
      _ = (Eᴴ * E) * D * (Eᴴ * P * E) := by simp only [Matrix.mul_assoc]
      _ = D * (Eᴴ * P * E) := by rw [hE.1, Matrix.one_mul]
  have h01 : M 0 1 = 0 := by
    have h := congrFun (congrFun hMD 0) 1
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, D, ite_true, Fin.reduceEq, ite_false] at h
    have hd : (a0 : ℂ) - (a1 : ℂ) ≠ 0 := sub_ne_zero.mpr (fun heq => hne (Complex.ofReal_injective heq))
    have hm : ((a0 : ℂ) - (a1 : ℂ)) * M 0 1 = 0 := by linear_combination -h
    exact (mul_eq_zero.mp hm).resolve_left hd
  have h10 : M 1 0 = 0 := by
    have h := congrFun (congrFun hMD 1) 0
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, D, ite_true, Fin.reduceEq, ite_false] at h
    have hd : (a0 : ℂ) - (a1 : ℂ) ≠ 0 := sub_ne_zero.mpr (fun heq => hne (Complex.ofReal_injective heq))
    have hm : ((a0 : ℂ) - (a1 : ℂ)) * M 1 0 = 0 := by linear_combination h
    exact (mul_eq_zero.mp hm).resolve_left hd
  have hM2 : M * M = M := by
    dsimp only [M]
    calc Eᴴ * P * E * (Eᴴ * P * E) = Eᴴ * P * (E * Eᴴ) * P * E := by simp only [Matrix.mul_assoc]
      _ = Eᴴ * (P * P) * E := by rw [hE.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Eᴴ * P * E := by rw [hP2]
  have hMTr : Matrix.trace M = 1 := by
    dsimp only [M]
    calc Matrix.trace (Eᴴ * P * E) = Matrix.trace (E * (Eᴴ * P)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((E * Eᴴ) * P) := by rw [Matrix.mul_assoc]
      _ = 1 := by rw [hE.2, Matrix.one_mul, hPTr]
  have h00_sq : M 0 0 * M 0 0 = M 0 0 := by
    have h := congrFun (congrFun hM2 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, mul_zero, add_zero] at h
    exact h
  have h11_eq : M 1 1 = 1 - M 0 0 := by
    have h := hMTr; simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at h
    linear_combination h
  have h00_or : M 0 0 = 0 ∨ M 0 0 = 1 := by
    have : M 0 0 * (M 0 0 - 1) = 0 := by linear_combination h00_sq
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have hP_from_M : P = E * M * Eᴴ := by
    dsimp only [M]
    calc P = (E * Eᴴ) * P * (E * Eᴴ) := by rw [hE.2, Matrix.one_mul, Matrix.mul_one]
      _ = E * (Eᴴ * P * E) * Eᴴ := by simp only [Matrix.mul_assoc]
  rcases h00_or with h0 | h1
  · right
    have hM1 : M = diagProj2 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2, h0, h01, h10, h11_eq]
    rw [hP_from_M, hM1]
  · left
    have hM0 : M = diagProj2 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2, h1, h01, h10, h11_eq]
    rw [hP_from_M, hM0]

/-- Unified 3-way site predicates on site A of `ctx : QFTContext B` for a product state `ω = rA ⊗ₖ rB`. -/
def SiteTrans {B : Type} [Fintype B] [DecidableEq B] [Nonempty B] (ctx : QFTContext B) : Prop :=
  ∀ g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)), localLiftA g ∈ ctx.G →
    ∃ π : Qubit → Qubit, Function.Bijective π ∧
      ∀ c : Qubit, g * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * gᴴ =
        (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) (π c)

def SiteGlobalDiag {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (rA : CMatrix Qubit Qubit) : Prop :=
  ∃ (E : CMatrix Qubit Qubit) (p0 p1 : ℝ),
    (Eᴴ * E = 1 ∧ E * Eᴴ = 1) ∧ 0 ≤ p0 ∧ 0 ≤ p1 ∧
    rA = (p0 : ℂ) • (E * diagProj2 0 * Eᴴ) + (p1 : ℂ) • (E * diagProj2 1 * Eᴴ) ∧
    ∀ g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)), localLiftA g ∈ ctx.G →
      ∃ π : Qubit → Qubit, Function.Bijective π ∧
        ∀ a : Qubit, g * ((E * diagProj2 a * Eᴴ) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * gᴴ =
          (E * diagProj2 (π a) * Eᴴ) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))

def SitePureBlockPerm {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (rA : CMatrix Qubit Qubit) : Prop :=
  ∃ E : CMatrix Qubit Qubit,
    (Eᴴ * E = 1 ∧ E * Eᴴ = 1) ∧
    rA = E * diagProj2 0 * Eᴴ ∧
    ∀ g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)), localLiftA g ∈ ctx.G →
      ∀ a c : Qubit, ∃ a' c' : Qubit,
        g * ((E * diagProj2 a * Eᴴ) ⊗ₖ orderProj (B := B) c) * gᴴ =
          (E * diagProj2 a' * Eᴴ) ⊗ₖ orderProj (B := B) c'

/-- **Pure-Site Classification (`pure_site_classification`):**
On a product state `ω = rA ⊗ₖ rB` with pure `rA = E * diagProj2 0 * Eᴴ`, site A satisfies
`SiteTrans ctx ∨ SiteGlobalDiag ctx rA ∨ SitePureBlockPerm ctx rA`. -/
theorem pure_site_classification {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (rA rB : CMatrix Qubit Qubit)
    (E : CMatrix Qubit Qubit) (hE : Eᴴ * E = 1 ∧ E * Eᴴ = 1)
    (hrA_eq : rA = E * diagProj2 0 * Eᴴ)
    (hrB : rB.PosSemidef) (hrB_tr : Matrix.trace rB = 1)
    (hProd : ctx.ω.matrix = rA ⊗ₖ rB) :
    SiteTrans ctx ∨ SiteGlobalDiag ctx rA ∨ SitePureBlockPerm ctx rA := by
  let Q : Qubit → CMatrix Qubit Qubit := fun a => E * diagProj2 a * Eᴴ
  obtain ⟨hQH, hQPos, hQMul, hQTr, hQSum⟩ := basisProj_props E hE
  let Attained : CMatrix Qubit Qubit → Qubit → Prop := fun P c =>
    ∃ g, localLiftA g ∈ ctx.G ∧ ∃ c₀, g * (Q 0 ⊗ₖ orderProj (B := B) c₀) * gᴴ = P ⊗ₖ orderProj (B := B) c
  by_cases hNonOrth : ∃ P c₁, Attained P c₁ ∧ P ≠ Q 0 ∧ P ≠ Q 1
  · -- Case 1: Some attained block is neither Q 0 nor Q 1 ⟹ SiteTrans ctx!
    left
    rcases hNonOrth with ⟨P, c₁, ⟨h, hhG, c₀, hhEq⟩, hPne0, hPne1⟩
    obtain ⟨πh, Ph, _, hPh_props, hPh_eq⟩ :=
      product_pure_local_action ctx rA rB E hE hrA_eq hrB hrB_tr hProd h hhG
    have hP_is_Ph : P = Ph c₀ := by
      have hEq : Ph c₀ ⊗ₖ orderProj (B := B) (πh c₀) = P ⊗ₖ orderProj (B := B) c₁ := by
        rw [← hPh_eq c₀, hrA_eq]; exact hhEq
      obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
      ext a1 a2
      have he := congrFun (congrFun hEq (a1, (c₁, b₀))) (a2, (c₁, b₀))
      simp only [Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply, ite_true, mul_one] at he
      by_cases hπ : πh c₀ = c₁
      · rw [hπ] at he; simpa using he.symm
      · exfalso
        have hLHS : Matrix.trace (Ph c₀ ⊗ₖ orderProj (B := B) (πh c₀)) = (Fintype.card B : ℂ) := by
          rw [trace_kronecker_eq, (hPh_props c₀).2.2, trace_orderProj_self, one_mul]
        have hProd0 : (Ph c₀ ⊗ₖ orderProj (B := B) (πh c₀)) * (P ⊗ₖ orderProj (B := B) c₁) = 0 := by
          rw [← Matrix.mul_kronecker_mul, orderProj_mul, if_neg hπ, Matrix.kronecker_zero]
        have hM2 : (Ph c₀ ⊗ₖ orderProj (B := B) (πh c₀)) * (Ph c₀ ⊗ₖ orderProj (B := B) (πh c₀)) =
            Ph c₀ ⊗ₖ orderProj (B := B) (πh c₀) := by
          rw [← Matrix.mul_kronecker_mul, (hPh_props c₀).2.1, orderProj_mul, if_pos rfl]
        rw [← hEq, hM2] at hProd0
        have hb : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have hTr0 := congrArg Matrix.trace hProd0
        rw [hLHS, Matrix.trace_zero] at hTr0
        exact hb hTr0
    have hPH : P.IsHermitian := hP_is_Ph ▸ (hPh_props c₀).1
    have hP2 : P * P = P := hP_is_Ph ▸ (hPh_props c₀).2.1
    have hPTr : Matrix.trace P = 1 := hP_is_Ph ▸ (hPh_props c₀).2.2
    obtain ⟨hTrQ0P_ne0, hPSD_kill⟩ := rank1_proj_not_diag_properties E P hE hPH hP2 hPTr hPne0 hPne1
    intro g hgG
    have hgU := localLiftA_unitary_of_mem_G ctx g hgG
    obtain ⟨π, Pg, hπ_bij, hPg_props, hPg_eq⟩ :=
      product_pure_local_action ctx rA rB E hE hrA_eq hrB hrB_tr hProd g hgG
    have hghG : localLiftA (g * h) ∈ ctx.G := by
      rw [← localLiftA_mul]; exact ctx.hG_mul _ hgG _ hhG
    obtain ⟨π', P', _, _, hP'_eq⟩ :=
      product_pure_local_action ctx rA rB E hE hrA_eq hrB hrB_tr hProd (g * h) hghG
    have hgP : g * (P ⊗ₖ orderProj (B := B) c₁) * gᴴ = P' c₀ ⊗ₖ orderProj (B := B) (π' c₀) := by
      calc g * (P ⊗ₖ orderProj (B := B) c₁) * gᴴ
          = g * (h * (Q 0 ⊗ₖ orderProj (B := B) c₀) * hᴴ) * gᴴ := by rw [← hhEq]
        _ = (g * h) * (rA ⊗ₖ orderProj (B := B) c₀) * (g * h)ᴴ := by
              rw [Matrix.conjTranspose_mul, show Q 0 = rA from hrA_eq.symm]; simp only [Matrix.mul_assoc]
        _ = P' c₀ ⊗ₖ orderProj (B := B) (π' c₀) := hP'_eq c₀
    have hSameOut : π' c₀ = π c₁ := by
      by_contra hne
      have hTr1 : Matrix.trace ((g * (Q 0 ⊗ₖ orderProj (B := B) c₁) * gᴴ) *
          (g * (P ⊗ₖ orderProj (B := B) c₁) * gᴴ)) =
          Matrix.trace (Q 0 * P) * (Fintype.card B : ℂ) := by
        calc Matrix.trace ((g * (Q 0 ⊗ₖ orderProj c₁) * gᴴ) * (g * (P ⊗ₖ orderProj c₁) * gᴴ))
            = Matrix.trace (g * (Q 0 ⊗ₖ orderProj c₁) * (gᴴ * g) * (P ⊗ₖ orderProj c₁) * gᴴ) := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.trace (gᴴ * (g * ((Q 0 ⊗ₖ orderProj c₁) * (P ⊗ₖ orderProj c₁)))) := by
                rw [hgU.1, Matrix.mul_one, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
          _ = Matrix.trace (((gᴴ * g) * ((Q 0 * P) ⊗ₖ (orderProj c₁ * orderProj c₁)))) := by
                rw [← Matrix.mul_kronecker_mul]; simp only [Matrix.mul_assoc]
          _ = Matrix.trace ((Q 0 * P) ⊗ₖ orderProj (B := B) c₁) := by
                rw [hgU.1, Matrix.one_mul, orderProj_mul, if_pos rfl]
          _ = Matrix.trace (Q 0 * P) * (Fintype.card B : ℂ) := by
                rw [trace_kronecker_eq, trace_orderProj_self]
      have hTr2 : Matrix.trace ((g * (Q 0 ⊗ₖ orderProj (B := B) c₁) * gᴴ) *
          (g * (P ⊗ₖ orderProj (B := B) c₁) * gᴴ)) = 0 := by
        rw [show Q 0 = rA from hrA_eq.symm, hPg_eq c₁, hgP, ← Matrix.mul_kronecker_mul,
          orderProj_mul, if_neg (Ne.symm hne), Matrix.kronecker_zero, Matrix.trace_zero]
      rw [hTr2] at hTr1
      have hb : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      exact hTrQ0P_ne0 ((mul_eq_zero.mp hTr1.symm).resolve_right hb)
    -- Let t1 be the other output order; show Tr((1 ⊗ orderProj t1) * g (1 ⊗ orderProj c1) gᴴ) = 0!
    let t1 : Qubit := if π c₁ = 0 then 1 else 0
    have ht1_ne : t1 ≠ π c₁ := by
      rcases qubit_eq_zero_or_one (π c₁) with h0 | h1
      · simp [t1, h0]
      · simp [t1, h1]
    let N : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) :=
      gᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t1) * g
    have hN_pos : N.PosSemidef := by
      have hOP : (orderProj (B := B) t1).PosSemidef := by
        rw [orderProj]; exact Matrix.posSemidef_diagonal_iff.mpr fun p => by split_ifs <;> simp
      have hK : ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t1).PosSemidef :=
        Matrix.PosSemidef.one.kronecker hOP
      simpa only [N, Matrix.conjTranspose_conjTranspose] using hK.mul_mul_conjTranspose_same gᴴ
    let X : CMatrix Qubit Qubit := Matrix.of fun a1 a2 => ∑ b : B, N (a1, (c₁, b)) (a2, (c₁, b))
    have hX_pos : X.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, ?_⟩
      · ext a1 a2
        simp only [X, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hh := congrFun (congrFun hN_pos.isHermitian.eq (a1, (c₁, b))) (a2, (c₁, b))
        simpa only [Matrix.conjTranspose_apply] using hh
      · intro v
        have hSum : star v ⬝ᵥ X.mulVec v =
            ∑ b : B, star (fun p : Qubit × (Qubit × B) => if p.2 = (c₁, b) then v p.1 else 0) ⬝ᵥ
              N.mulVec (fun p : Qubit × (Qubit × B) => if p.2 = (c₁, b) then v p.1 else 0) := by
          simp only [X, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
          trans ∑ b : B, ∑ a1 : Qubit, ∑ a2 : Qubit,
              star (v a1) * (N (a1, (c₁, b)) (a2, (c₁, b)) * v a2)
          · trans ∑ a1 : Qubit, ∑ b : B, ∑ a2 : Qubit,
                star (v a1) * (N (a1, (c₁, b)) (a2, (c₁, b)) * v a2)
            · refine Finset.sum_congr rfl fun a1 _ => ?_
              simp_rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
            · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun b _ => ?_
            rw [Fintype.sum_prod_type (f := fun p : Qubit × (Qubit × B) => _)]
            refine Finset.sum_congr rfl fun a1 _ => ?_
            rw [Finset.sum_eq_single (c₁, b)]
            · simp only [ite_true]
              rw [Fintype.sum_prod_type (f := fun p : Qubit × (Qubit × B) => _)]
              refine Finset.sum_congr rfl fun a2 _ => ?_
              rw [Finset.sum_eq_single (c₁, b)]
              · simp
              · intro m _ hm; simp [hm]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro m _ hm; simp [hm]
            · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hSum]
        exact Finset.sum_nonneg fun b _ => hN_pos.dotProduct_mulVec_nonneg _
    have hTrX : ∀ R : CMatrix Qubit Qubit,
        Matrix.trace (X * R) = Matrix.trace (((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t1) *
          (g * (R ⊗ₖ orderProj (B := B) c₁) * gᴴ)) := by
      intro R
      rw [Matrix.trace_mul_comm X R, ← trace_proj_orderProj_mul_any R c₁ N]
      dsimp only [N]
      calc Matrix.trace ((R ⊗ₖ orderProj c₁) * (gᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj t1) * g))
          = Matrix.trace (((R ⊗ₖ orderProj c₁) * (gᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj t1))) * g) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace (g * ((R ⊗ₖ orderProj c₁) * (gᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj t1)))) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((g * (R ⊗ₖ orderProj c₁) * gᴴ) * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj t1)) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace (((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj t1) * (g * (R ⊗ₖ orderProj c₁) * gᴴ)) :=
              Matrix.trace_mul_comm _ _
    have hTXQ0 : Matrix.trace (X * Q 0) = 0 := by
      rw [hTrX (Q 0), show Q 0 = rA from hrA_eq.symm, hPg_eq c₁, ← Matrix.mul_kronecker_mul,
        orderProj_mul, if_neg ht1_ne, Matrix.kronecker_zero, Matrix.trace_zero]
    have hTXP : Matrix.trace (X * P) = 0 := by
      rw [hTrX P, hgP, hSameOut, ← Matrix.mul_kronecker_mul,
        orderProj_mul, if_neg ht1_ne, Matrix.kronecker_zero, Matrix.trace_zero]
    have hX0 : X = 0 := hPSD_kill X hX_pos hTXQ0 hTXP
    have hComp : Matrix.trace ((1 - ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) (π c₁))) *
        (g * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c₁) * gᴴ)) = 0 := by
      have h1sub : (1 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) -
          ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) (π c₁)) =
          (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t1 := by
        have hS : orderProj (B := B) (π c₁) + orderProj (B := B) t1 = 1 := by
          rcases qubit_eq_zero_or_one (π c₁) with h0 | h1
          · dsimp only [t1]; rw [h0, if_pos rfl]; exact orderProj_add_sum
          · dsimp only [t1]; rw [h1, if_neg (by decide), add_comm]; exact orderProj_add_sum
        ext ⟨a1, m1⟩ ⟨a2, m2⟩
        have hs := congrFun (congrFun hS m1) m2
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Prod.mk.injEq] at hs ⊢
        by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2
        · subst ha; subst hm; simp only [ite_true, and_self] at hs ⊢; linear_combination -hs
        · subst ha; simp only [hm, ite_false, and_false, ite_true] at hs ⊢; linear_combination -hs
        · subst hm; simp only [ha, ite_false, false_and, ite_true] at hs ⊢; ring
        · simp only [ha, hm, ite_false, and_self] at hs ⊢; ring
      rw [h1sub, ← hTrX 1, hX0, Matrix.zero_mul, Matrix.trace_zero]
    have hEq_c1 : g * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c₁) * gᴴ =
        (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) (π c₁) := by
      let M1 := g * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c₁) * gᴴ
      let Q1 := (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) (π c₁)
      have hOP_H : ∀ d : Qubit, ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) d).IsHermitian := fun d => by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (orderProj_herm d).eq]
      have hOP_2 : ∀ d : Qubit, ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) d) *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) d) = (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) d :=
        fun d => by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, orderProj_mul, if_pos rfl]
      have hM1H : M1.IsHermitian := by
        dsimp only [M1]
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, (hOP_H c₁).eq, Matrix.mul_assoc]
      have hM12 : M1 * M1 = M1 := by
        dsimp only [M1]
        calc g * (1 ⊗ₖ orderProj c₁) * gᴴ * (g * (1 ⊗ₖ orderProj c₁) * gᴴ)
            = g * (1 ⊗ₖ orderProj c₁) * (gᴴ * g) * (1 ⊗ₖ orderProj c₁) * gᴴ := by simp only [Matrix.mul_assoc]
          _ = g * ((1 ⊗ₖ orderProj c₁) * (1 ⊗ₖ orderProj c₁)) * gᴴ := by
                rw [hgU.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = g * (1 ⊗ₖ orderProj c₁) * gᴴ := by rw [hOP_2 c₁]
      have hTrM1 : Matrix.trace M1 = Matrix.trace Q1 := by
        dsimp only [M1, Q1]
        calc Matrix.trace (g * (1 ⊗ₖ orderProj c₁) * gᴴ)
            = Matrix.trace (gᴴ * (g * (1 ⊗ₖ orderProj c₁))) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace ((gᴴ * g) * (1 ⊗ₖ orderProj c₁)) := by rw [Matrix.mul_assoc]
          _ = Matrix.trace ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c₁) := by rw [hgU.1, Matrix.one_mul]
          _ = Matrix.trace ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) (π c₁)) := by
                rw [trace_kronecker_eq, trace_kronecker_eq, trace_orderProj_self, trace_orderProj_self]
      exact proj_eq_of_trace_complement_mul_eq_zero M1 Q1 hM1H hM12 (hOP_H (π c₁)) (hOP_2 (π c₁)) hComp hTrM1
    refine ⟨π, hπ_bij, fun c => ?_⟩
    by_cases hc : c = c₁
    · subst hc; exact hEq_c1
    · have hSumIn : ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c₁) +
          ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) = 1 := by
        have hS : orderProj (B := B) c₁ + orderProj (B := B) c = 1 := by
          rcases qubit_eq_zero_or_one c₁ with rfl | rfl <;>
          rcases qubit_eq_zero_or_one c with rfl | rfl
          · exact (hc rfl).elim
          · exact orderProj_add_sum
          · rw [add_comm]; exact orderProj_add_sum
          · exact (hc rfl).elim
        rw [← Matrix.kronecker_add, hS, Matrix.one_kronecker_one]
      have hSumOut : ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) (π c₁)) +
          ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) (π c)) = 1 := by
        have hπne : π c ≠ π c₁ := fun heq => hc (hπ_bij.1 heq)
        have hS : orderProj (B := B) (π c₁) + orderProj (B := B) (π c) = 1 := by
          rcases qubit_eq_zero_or_one (π c₁) with h0 | h1 <;>
          rcases qubit_eq_zero_or_one (π c) with k0 | k1
          · exact (hπne (k0.trans h0.symm)).elim
          · rw [h0, k1]; exact orderProj_add_sum
          · rw [h1, k0, add_comm]; exact orderProj_add_sum
          · exact (hπne (k1.trans h1.symm)).elim
        rw [← Matrix.kronecker_add, hS, Matrix.one_kronecker_one]
      have hSubIn : ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) =
          1 - ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c₁) := eq_sub_of_add_eq' hSumIn
      have hSubOut : ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) (π c)) =
          1 - ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) (π c₁)) := eq_sub_of_add_eq' hSumOut
      rw [hSubIn, hSubOut, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hgU.2, hEq_c1]
  · -- Case 2: Every attained P is Q 0 or Q 1!
    push_neg at hNonOrth
    have hAtt_or : ∀ P c, Attained P c → P = Q 0 ∨ P = Q 1 := by
      intro P c hA
      by_cases h0 : P = Q 0
      · exact Or.inl h0
      · exact Or.inr (hNonOrth P c hA h0)
    by_cases hQ1_att : ∃ c₁, Attained (Q 1) c₁
    · -- Subcase 2b: Q 1 is attained ⟹ SitePureBlockPerm ctx rA!
      right; right
      refine ⟨E, hE, hrA_eq, ?_⟩
      intro g hgG a c
      have hgU := localLiftA_unitary_of_mem_G ctx g hgG
      have hMapAtt : ∀ a₀ c₀, Attained (Q a₀) c₀ →
          ∃ a' c', Attained (Q a') c' ∧
            g * (Q a₀ ⊗ₖ orderProj (B := B) c₀) * gᴴ = Q a' ⊗ₖ orderProj (B := B) c' := by
        intro a₀ c₀ ⟨h, hhG, d₀, hhEq⟩
        have hghG : localLiftA (g * h) ∈ ctx.G := by
          rw [← localLiftA_mul]; exact ctx.hG_mul _ hgG _ hhG
        obtain ⟨π', P', _, _, hP'_eq⟩ :=
          product_pure_local_action ctx rA rB E hE hrA_eq hrB hrB_tr hProd (g * h) hghG
        have hEq : g * (Q a₀ ⊗ₖ orderProj (B := B) c₀) * gᴴ = P' d₀ ⊗ₖ orderProj (B := B) (π' d₀) := by
          calc g * (Q a₀ ⊗ₖ orderProj c₀) * gᴴ
              = g * (h * (Q 0 ⊗ₖ orderProj d₀) * hᴴ) * gᴴ := by rw [← hhEq]
            _ = (g * h) * (rA ⊗ₖ orderProj d₀) * (g * h)ᴴ := by
                  rw [Matrix.conjTranspose_mul, show Q 0 = rA from hrA_eq.symm]; simp only [Matrix.mul_assoc]
            _ = P' d₀ ⊗ₖ orderProj (π' d₀) := hP'_eq d₀
        have hAtt' : Attained (P' d₀) (π' d₀) :=
          ⟨g * h, hghG, d₀, by simpa only [hrA_eq] using hP'_eq d₀⟩
        rcases hAtt_or _ _ hAtt' with h0 | h1
        · exact ⟨0, π' d₀, h0 ▸ hAtt', h0 ▸ hEq⟩
        · exact ⟨1, π' d₀, h1 ▸ hAtt', h1 ▸ hEq⟩
      have hAtt0 : ∀ d : Qubit, Attained (Q 0) d := fun d =>
        ⟨1, by rw [localLiftA_one]; exact ctx.hG_one, d, by simp⟩
      by_cases hAc : Attained (Q a) c
      · obtain ⟨a', c', _, hEq⟩ := hMapAtt a c hAc
        exact ⟨a', c', hEq⟩
      · -- Only possible when a = 1 and ¬ Attained (Q 1) c, while Attained (Q 1) c₁ holds!
        obtain ⟨c₁, hAc1⟩ := hQ1_att
        have ha1 : a = 1 := by
          rcases qubit_eq_zero_or_one a with rfl | rfl
          · exact (hAc (hAtt0 c)).elim
          · rfl
        subst ha1
        have hc_ne : c ≠ c₁ := fun heq => hAc (heq ▸ hAc1)
        -- The 3 blocks {(0,0), (0,1), (1,c₁)} are all attained, and g maps each into the same 3-set!
        let Blk : Qubit × Qubit → CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) :=
          fun p => Q p.1 ⊗ₖ orderProj (B := B) p.2
        have hBlk_orth : ∀ p q : Qubit × Qubit,
            Matrix.trace (Blk p * Blk q) = if p = q then (Fintype.card B : ℂ) else 0 := by
          intro ⟨a1, d1⟩ ⟨a2, d2⟩
          dsimp only [Blk, Q]
          rw [← Matrix.mul_kronecker_mul, hQMul a1 a2, orderProj_mul]
          by_cases ha : a1 = a2 <;> by_cases hd : d1 = d2
          · subst ha; subst hd; simp [trace_kronecker_eq, hQTr, trace_orderProj_self]
          · subst ha; simp [hd]
          · subst hd; simp [ha]
          · simp [ha, hd]
        let S3 : Finset (Qubit × Qubit) := {(0, 0), (0, 1), (1, c₁)}
        have hS3_att : ∀ p ∈ S3, Attained (Q p.1) p.2 := by
          intro p hp
          simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · exact hAtt0 0
          · exact hAtt0 1
          · exact hAc1
        have hMapS3 : ∀ p : { x // x ∈ S3 }, ∃ q : { x // x ∈ S3 },
            g * Blk p.1 * gᴴ = Blk q.1 := by
          intro ⟨p, hp⟩
          obtain ⟨a', c', hAtt', hEq⟩ := hMapAtt p.1 p.2 (hS3_att p hp)
          have hmem : (a', c') ∈ S3 := by
            rcases qubit_eq_zero_or_one a' with rfl | rfl
            · rcases qubit_eq_zero_or_one c' with rfl | rfl <;> simp [S3]
            · have hc' : c' = c₁ := by
                by_contra hne
                have hcc' : c' = c := by
                  rcases qubit_eq_zero_or_one c₁ with rfl | rfl <;>
                  rcases qubit_eq_zero_or_one c with rfl | rfl <;>
                  rcases qubit_eq_zero_or_one c' with rfl | rfl <;> first | rfl | exact (hc_ne rfl).elim | exact (hne rfl).elim
                exact hAc (hcc' ▸ hAtt')
              subst hc'; simp [S3]
          exact ⟨⟨(a', c'), hmem⟩, hEq⟩
        choose f hf using hMapS3
        have hf_inj : Function.Injective f := by
          intro p1 p2 heq
          by_contra hne
          have hne' : p1.1 ≠ p2.1 := fun h => hne (Subtype.ext h)
          have hTr0 : Matrix.trace ((g * Blk p1.1 * gᴴ) * (g * Blk p2.1 * gᴴ)) = 0 := by
            calc Matrix.trace ((g * Blk p1.1 * gᴴ) * (g * Blk p2.1 * gᴴ))
                = Matrix.trace ((g * Blk p1.1 * ((gᴴ * g) * Blk p2.1)) * gᴴ) := by simp only [Matrix.mul_assoc]
              _ = Matrix.trace (gᴴ * (g * Blk p1.1 * ((gᴴ * g) * Blk p2.1))) := Matrix.trace_mul_comm _ _
              _ = Matrix.trace (((gᴴ * g) * Blk p1.1) * ((gᴴ * g) * Blk p2.1)) := by simp only [Matrix.mul_assoc]
              _ = Matrix.trace (Blk p1.1 * Blk p2.1) := by rw [hgU.1, Matrix.one_mul, Matrix.one_mul]
              _ = 0 := by rw [hBlk_orth, if_neg hne']
          rw [hf p1, hf p2, heq, hBlk_orth, if_pos rfl] at hTr0
          exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hTr0
        have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
        have hSumFix : g * (∑ p ∈ S3, Blk p) * gᴴ = ∑ p ∈ S3, Blk p := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          calc ∑ p ∈ S3, g * Blk p * gᴴ
              = ∑ p : { x // x ∈ S3 }, g * Blk p.1 * gᴴ := (Finset.sum_attach S3 (fun p => g * Blk p * gᴴ)).symm
            _ = ∑ p : { x // x ∈ S3 }, Blk (f p).1 := Finset.sum_congr rfl fun p _ => hf p
            _ = ∑ q : { x // x ∈ S3 }, Blk q.1 := Fintype.sum_bijective f hf_bij _ _ (fun _ => rfl)
            _ = ∑ p ∈ S3, Blk p := Finset.sum_attach S3 Blk
        have hSumAll : (∑ p ∈ S3, Blk p) + Blk (1, c) = 1 := by
          have hS : Blk (0, 0) + Blk (0, 1) + (Blk (1, c₁) + Blk (1, c)) = 1 := by
            have hOPc : orderProj (B := B) c₁ + orderProj (B := B) c = 1 := by
              rcases qubit_eq_zero_or_one c₁ with rfl | rfl <;>
              rcases qubit_eq_zero_or_one c with rfl | rfl
              · exact (hc_ne rfl).elim
              · exact orderProj_add_sum
              · rw [add_comm]; exact orderProj_add_sum
              · exact (hc_ne rfl).elim
            simp only [Blk, ← Matrix.kronecker_add, orderProj_add_sum, hOPc]
            rw [← Matrix.add_kronecker, hQSum, Matrix.one_kronecker_one]
          have hS3_eq : ∑ p ∈ S3, Blk p = Blk (0, 0) + Blk (0, 1) + Blk (1, c₁) := by
            simp [S3, add_assoc]
          rw [hS3_eq, add_assoc, hS]
        have hBlk1c : Blk (1, c) = 1 - ∑ p ∈ S3, Blk p := eq_sub_of_add_eq' hSumAll
        refine ⟨1, c, ?_⟩
        change g * Blk (1, c) * gᴴ = Blk (1, c)
        rw [hBlk1c, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hgU.2, hSumFix]
    · -- Subcase 2a: Q 1 is NEVER attained ⟹ every g ∈ G_A fixes Q 0 ⊗ 1 ⟹ SiteGlobalDiag ctx rA!
      right; left
      push_neg at hQ1_att
      refine ⟨E, 1, 0, hE, zero_le_one, le_rfl, by simp [hrA_eq], ?_⟩
      intro g hgG
      have hgU := localLiftA_unitary_of_mem_G ctx g hgG
      obtain ⟨π, Pg, hπ_bij, _, hPg_eq⟩ :=
        product_pure_local_action ctx rA rB E hE hrA_eq hrB hrB_tr hProd g hgG
      have hPg0 : ∀ c : Qubit, Pg c = Q 0 := by
        intro c
        have hAtt : Attained (Pg c) (π c) := ⟨g, hgG, c, by simpa only [hrA_eq] using hPg_eq c⟩
        rcases hAtt_or _ _ hAtt with h0 | h1
        · exact h0
        · exact (hQ1_att (π c) (h1 ▸ hAtt)).elim
      have hFix0 : g * (Q 0 ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * gᴴ =
          Q 0 ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)) := by
        have hSumOut : orderProj (B := B) (π 0) + orderProj (B := B) (π 1) = 1 := by
          have hne : π 0 ≠ π 1 := fun h => by have := hπ_bij.1 h; exact absurd this (by decide)
          rcases qubit_eq_zero_or_one (π 0) with h0 | h1 <;>
          rcases qubit_eq_zero_or_one (π 1) with k0 | k1
          · exact (hne (h0.trans k0.symm)).elim
          · rw [h0, k1]; exact orderProj_add_sum
          · rw [h1, k0, add_comm]; exact orderProj_add_sum
          · exact (hne (h1.trans k1.symm)).elim
        calc g * (Q 0 ⊗ₖ 1) * gᴴ
            = g * (Q 0 ⊗ₖ (orderProj (B := B) 0 + orderProj (B := B) 1)) * gᴴ := by rw [orderProj_add_sum]
          _ = g * (rA ⊗ₖ orderProj 0) * gᴴ + g * (rA ⊗ₖ orderProj 1) * gᴴ := by
                rw [Matrix.kronecker_add, hrA_eq, Matrix.mul_add, Matrix.add_mul]
          _ = Q 0 ⊗ₖ orderProj (π 0) + Q 0 ⊗ₖ orderProj (π 1) := by
                rw [hPg_eq 0, hPg_eq 1, hPg0 0, hPg0 1]
          _ = Q 0 ⊗ₖ 1 := by rw [← Matrix.kronecker_add, hSumOut]
      refine ⟨id, Function.bijective_id, fun a => ?_⟩
      rcases qubit_eq_zero_or_one a with rfl | rfl
      · exact hFix0
      · have hQ1_eq : Q 1 ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)) =
            1 - (Q 0 ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) := by
          apply eq_sub_of_add_eq'
          rw [← Matrix.add_kronecker, hQSum, Matrix.one_kronecker_one]
        change g * (Q 1 ⊗ₖ 1) * gᴴ = Q 1 ⊗ₖ 1
        rw [hQ1_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hgU.2, hFix0]

/-- Helper 1 for faithful site dichotomy: every local-A gate `u ∈ G` is either an exact order
transporter, or has rank-1 output-order projectors `P t c` (`P t 0 + P t 1 = 1`) with
`(1 ⊗ orderProj t) * u * (1 ⊗ orderProj c) * uᴴ * (1 ⊗ orderProj t) = P t c ⊗ orderProj t`. -/
private theorem faithful_gate_blocks {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (rA rB : CMatrix Qubit Qubit)
    (E : CMatrix Qubit Qubit) (p0 p1 : ℝ)
    (hE : Eᴴ * E = 1 ∧ E * Eᴴ = 1) (hp0 : 0 < p0) (hp1 : 0 < p1) (hp_sum : p0 + p1 = 1)
    (hrA_eq : rA = (p0 : ℂ) • (E * diagProj2 0 * Eᴴ) + (p1 : ℂ) • (E * diagProj2 1 * Eᴴ))
    (hrB : rB.PosSemidef) (hrB_tr : Matrix.trace rB = 1)
    (hProd : ctx.ω.matrix = rA ⊗ₖ rB)
    (u : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (huG : localLiftA u ∈ ctx.G) :
    (∃ π : Qubit → Qubit, Function.Bijective π ∧
      ∀ c : Qubit, u * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * uᴴ =
        (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) (π c)) ∨
    (∃ P : Qubit → Qubit → CMatrix Qubit Qubit,
      (∀ t c, (P t c).IsHermitian ∧ P t c * P t c = P t c ∧ Matrix.trace (P t c) = 1) ∧
      (∀ t, P t 0 + P t 1 = 1) ∧
      (∀ t c, ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) * u *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * uᴴ *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) = P t c ⊗ₖ orderProj (B := B) t)) := by
  let Q : Qubit → CMatrix Qubit Qubit := fun a => E * diagProj2 a * Eᴴ
  obtain ⟨hQH, hQPos, hQMul, hQTr, hQSum⟩ := basisProj_props E hE
  have hrA_pos : rA.PosSemidef := by
    rw [hrA_eq]
    have h0 : ((p0 : ℂ) • Q 0).PosSemidef := by simpa only [Complex.real_smul] using (hQPos 0).smul hp0.le
    have h1 : ((p1 : ℂ) • Q 1).PosSemidef := by simpa only [Complex.real_smul] using (hQPos 1).smul hp1.le
    exact h0.add h1
  have hrA_tr : Matrix.trace rA = 1 := by
    rw [hrA_eq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hQTr 0, hQTr 1,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add, hp_sum, Complex.ofReal_one]
  let m : ℝ := min p0 p1
  have hm_pos : 0 < m := lt_min hp0 hp1
  have hrA_ge_m : (rA - (m : ℂ) • (1 : CMatrix Qubit Qubit)).PosSemidef := by
    have hEq : rA - (m : ℂ) • (1 : CMatrix Qubit Qubit) =
        ((p0 - m : ℝ) : ℂ) • Q 0 + ((p1 - m : ℝ) : ℂ) • Q 1 := by
      rw [hrA_eq, ← hQSum, smul_add]; push_cast
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hEq]
    have h0 : (((p0 - m : ℝ) : ℂ) • Q 0).PosSemidef := by
      simpa only [Complex.real_smul] using (hQPos 0).smul (sub_nonneg.mpr (min_le_left p0 p1))
    have h1 : (((p1 - m : ℝ) : ℂ) • Q 1).PosSemidef := by
      simpa only [Complex.real_smul] using (hQPos 1).smul (sub_nonneg.mpr (min_le_right p0 p1))
    exact h0.add h1
  have huU := localLiftA_unitary_of_mem_G ctx u huG
  obtain ⟨hσ_pos, hσ_tr, hForm⟩ :=
    outputOrderMap_formula ctx rA rB hrA_pos hrB hrA_tr hrB_tr hProd u huG
  let σ : Qubit → Qubit → CMatrix Qubit Qubit := fun t c =>
      ((Fintype.card B : ℂ)⁻¹) • outputOrderMap u rA t (orderProj c)
  have hDiag : ∀ t c, ∃ (F : CMatrix Qubit Qubit) (l0 l1 : ℝ),
      (Fᴴ * F = 1 ∧ F * Fᴴ = 1) ∧ 0 ≤ l0 ∧ 0 ≤ l1 ∧
      σ t c = (l0 : ℂ) • (F * diagProj2 0 * Fᴴ) + (l1 : ℂ) • (F * diagProj2 1 * Fᴴ) := by
    intro t c
    obtain ⟨F, l0, l1, h1, h2, hl0, hl1, heq⟩ := exists_orthonormal_eigenbasis_psd_qubit (σ t c) (hσ_pos t c)
    exact ⟨F, l0, l1, ⟨h1, h2⟩, hl0, hl1, heq⟩
  choose F l0 l1 hF_unit hl0 hl1 hσ_diag using hDiag
  let lam : Qubit → Qubit → Qubit → ℝ := fun t c j => if j = 0 then l0 t c else l1 t c
  have hlam_nn : ∀ t c j, 0 ≤ lam t c j := fun t c j => by
    rcases qubit_eq_zero_or_one j with rfl | rfl <;> simp [lam, hl0, hl1]
  have hCnt : ∀ t : Qubit, (∑ c : Qubit, ∑ j : Qubit, if 0 < lam t c j then 1 else 0) ≤ 2 := by
    intro t
    exact (outputOrderMap_pos_eigen_count u E p0 p1 hp0.le hp1.le rA hrA_eq t (σ t) (hForm t)
      (F t) (lam t) (hF_unit t) (fun c => by simpa [lam] using hσ_diag t c)).1
  -- Helper: if Tr((1 ⊗ orderProj t) * u * (rA ⊗ orderProj c) * uᴴ) = 0, then u is a transporter!
  have hZeroToTrans : ∀ t c : Qubit, σ t c = 0 →
      ∃ π : Qubit → Qubit, Function.Bijective π ∧
        ∀ d : Qubit, u * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) d) * uᴴ =
          (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) (π d) := by
    intro t c hσ0
    have hOut0 : outputOrderMap u rA t (orderProj c) = 0 := by
      have hb : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have h : ((Fintype.card B : ℂ)⁻¹) • outputOrderMap u rA t (orderProj c) = 0 := hσ0
      exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero hb)
    have hDiffPos : (u * ((rA - (m : ℂ) • 1) ⊗ₖ orderProj (B := B) c) * uᴴ).PosSemidef := by
      have hOP : (orderProj (B := B) c).PosSemidef := by
        rw [orderProj]; exact Matrix.posSemidef_diagonal_iff.mpr fun p => by split_ifs <;> simp
      exact (hrA_ge_m.kronecker hOP).mul_mul_conjTranspose_same u
    have hT_rA : Matrix.trace (((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) *
        (u * (rA ⊗ₖ orderProj (B := B) c) * uᴴ)) = 0 := by
      rw [trace_proj_orderProj_mul_conj, hOut0, Matrix.mul_zero, Matrix.trace_zero]
    have hTr_nn : ∀ M : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)),
        M.PosSemidef → 0 ≤ (Matrix.trace (((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) * M)).re ∧
          (Matrix.trace (((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) * M)).im = 0 := by
      intro M hM
      have hP : ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) =
          (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, orderProj_mul, if_pos rfl]
      have hPH : ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (orderProj_herm t).eq]
      have hS : Matrix.trace (((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) * M) =
          Matrix.trace (((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) * M *
            ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t)ᴴ) := by
        symm
        rw [hPH.eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP]
      rw [hS]
      have hMP : (((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) * M *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t)ᴴ).PosSemidef :=
        hM.mul_mul_conjTranspose_same _
      have hT := hMP.trace_nonneg
      rw [Complex.nonneg_iff] at hT
      exact ⟨hT.1, hT.2.symm⟩
    have hOP_pos : (orderProj (B := B) c).PosSemidef := by
      rw [orderProj]; exact Matrix.posSemidef_diagonal_iff.mpr fun p => by split_ifs <;> simp
    have h1_pos : (u * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * uᴴ).PosSemidef :=
      (Matrix.PosSemidef.one.kronecker hOP_pos).mul_mul_conjTranspose_same u
    have hSplit : Matrix.trace (((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) *
          (u * (rA ⊗ₖ orderProj (B := B) c) * uᴴ)) -
        (m : ℂ) * Matrix.trace (((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) *
          (u * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * uᴴ)) =
        Matrix.trace (((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) *
          (u * ((rA - (m : ℂ) • 1) ⊗ₖ orderProj (B := B) c) * uᴴ)) := by
      have hK : (rA - (m : ℂ) • 1) ⊗ₖ orderProj (B := B) c =
          rA ⊗ₖ orderProj (B := B) c - (m : ℂ) • ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) := by
        ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hK, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hnn1 := hTr_nn _ h1_pos
    have hnnD := hTr_nn _ hDiffPos
    have hRe := congrArg Complex.re hSplit
    rw [hT_rA] at hRe
    simp only [zero_sub, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hRe
    have hTr1_re : (Matrix.trace (((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) *
        (u * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * uᴴ))).re = 0 := by
      nlinarith [hnn1.1, hnnD.1, hm_pos]
    have hTr1_0 : Matrix.trace (((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) *
        (u * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * uᴴ)) = 0 :=
      Complex.ext hTr1_re hnn1.2
    let t' : Qubit := if t = 0 then 1 else 0
    have ht'_ne : t' ≠ t := by rcases qubit_eq_zero_or_one t with rfl | rfl <;> simp [t']
    have h1sub : (1 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) -
        ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t') =
        (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t := by
      have hS : orderProj (B := B) t' + orderProj (B := B) t = 1 := by
        rcases qubit_eq_zero_or_one t with rfl | rfl
        · dsimp only [t']; rw [if_pos rfl, add_comm]; exact orderProj_add_sum
        · dsimp only [t']; rw [if_neg (by decide)]; exact orderProj_add_sum
      symm; apply eq_sub_of_add_eq'
      rw [← Matrix.kronecker_add, hS, Matrix.one_kronecker_one]
    have hEq_c : u * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * uᴴ =
        (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t' := by
      have hH_op : ∀ d, ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) d).IsHermitian := fun d => by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (orderProj_herm d).eq]
      have h2_op : ∀ d, ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) d) *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) d) =
          (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) d := fun d => by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, orderProj_mul, if_pos rfl]
      refine proj_eq_of_trace_complement_mul_eq_zero _ _ ?_ ?_ (hH_op t') (h2_op t') (by rw [h1sub]; exact hTr1_0) ?_
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, (hH_op c).eq, Matrix.mul_assoc]
      · calc u * (1 ⊗ₖ orderProj c) * uᴴ * (u * (1 ⊗ₖ orderProj c) * uᴴ)
            = u * (1 ⊗ₖ orderProj c) * (uᴴ * u) * (1 ⊗ₖ orderProj c) * uᴴ := by simp only [Matrix.mul_assoc]
          _ = u * ((1 ⊗ₖ orderProj c) * (1 ⊗ₖ orderProj c)) * uᴴ := by
                rw [huU.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = u * (1 ⊗ₖ orderProj c) * uᴴ := by rw [h2_op c]
      · calc Matrix.trace (u * (1 ⊗ₖ orderProj c) * uᴴ)
            = Matrix.trace (uᴴ * (u * (1 ⊗ₖ orderProj c))) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace ((uᴴ * u) * (1 ⊗ₖ orderProj c)) := by rw [Matrix.mul_assoc]
          _ = Matrix.trace ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) := by rw [huU.1, Matrix.one_mul]
          _ = Matrix.trace ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t') := by
                rw [trace_kronecker_eq, trace_kronecker_eq, trace_orderProj_self, trace_orderProj_self]
    let π : Qubit → Qubit := fun d => if d = c then t' else t
    have hπ_bij : Function.Bijective π := by
      apply Finite.injective_iff_bijective.mp
      intro d1 d2 heq
      by_cases h1 : d1 = c <;> by_cases h2 : d2 = c
      · exact h1.trans h2.symm
      · simp [π, h1, h2] at heq; exact (ht'_ne heq).elim
      · simp [π, h1, h2] at heq; exact (ht'_ne heq.symm).elim
      · rcases qubit_eq_zero_or_one c with rfl | rfl <;>
        rcases qubit_eq_zero_or_one d1 with rfl | rfl <;>
        rcases qubit_eq_zero_or_one d2 with rfl | rfl <;> first | rfl | exact (h1 rfl).elim | exact (h2 rfl).elim
    refine ⟨π, hπ_bij, fun d => ?_⟩
    by_cases hd : d = c
    · subst hd; simp only [π, ite_true]; exact hEq_c
    · simp only [π, hd, ite_false]
      have hIn : ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) d) =
          1 - ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) := by
        have hS : orderProj (B := B) c + orderProj (B := B) d = 1 := by
          rcases qubit_eq_zero_or_one c with rfl | rfl <;>
          rcases qubit_eq_zero_or_one d with rfl | rfl
          · exact (hd rfl).elim
          · exact orderProj_add_sum
          · rw [add_comm]; exact orderProj_add_sum
          · exact (hd rfl).elim
        apply eq_sub_of_add_eq'; rw [← Matrix.kronecker_add, hS, Matrix.one_kronecker_one]
      rw [hIn, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, huU.2, hEq_c, h1sub]
  by_cases hAnyZero : ∃ t c : Qubit, σ t c = 0
  · obtain ⟨t, c, h0⟩ := hAnyZero
    exact Or.inl (hZeroToTrans t c h0)
  · -- Every σ t c is nonzero, AND for each t the total number of positive eigenvalues across c = 0, 1 is ≤ 2!
    -- Therefore EACH σ t c has EXACTLY ONE positive eigenvalue (rank-1)!
    push_neg at hAnyZero
    right
    have hRank1 : ∀ t c : Qubit, ∃ P : CMatrix Qubit Qubit,
        (P.IsHermitian ∧ P * P = P ∧ Matrix.trace P = 1) ∧
        (1 - P) * σ t c = 0 := by
      intro t c
      have hPosEach : ∀ d : Qubit, ∃ j : Qubit, 0 < lam t d j := by
        intro d
        by_contra h
        push_neg at h
        have h0 : lam t d 0 = 0 := le_antisymm (h 0) (hlam_nn t d 0)
        have h1 : lam t d 1 = 0 := le_antisymm (h 1) (hlam_nn t d 1)
        apply hAnyZero t d
        rw [hσ_diag t d]
        have hl0' : l0 t d = 0 := by simpa [lam] using h0
        have hl1' : l1 t d = 0 := by simpa [lam] using h1
        simp [hl0', hl1']
      obtain ⟨j0, hj0⟩ := hPosEach 0
      obtain ⟨j1, hj1⟩ := hPosEach 1
      let jc : Qubit := if c = 0 then j0 else j1
      have hjc_pos : 0 < lam t c jc := by rcases qubit_eq_zero_or_one c with rfl | rfl <;> simp [jc, hj0, hj1]
      have hOther0 : ∀ j : Qubit, j ≠ jc → lam t c j = 0 := by
        intro j hj
        by_contra hne
        have hpos : 0 < lam t c j := lt_of_le_of_ne (hlam_nn t c j) (Ne.symm hne)
        have hc := hCnt t
        simp only [Fin.sum_univ_two] at hc
        rcases qubit_eq_zero_or_one c with rfl | rfl <;>
        rcases qubit_eq_zero_or_one j0 with rfl | rfl <;>
        rcases qubit_eq_zero_or_one j1 with rfl | rfl <;>
        rcases qubit_eq_zero_or_one j with rfl | rfl <;>
          simp [jc] at hj ⊢ <;> (split_ifs at hc <;> omega)
      let P : CMatrix Qubit Qubit := F t c * diagProj2 jc * (F t c)ᴴ
      have hFB := basisProj_props (F t c) (hF_unit t c)
      refine ⟨P, ⟨hFB.1 jc, by simpa using hFB.2.2.1 jc jc, hFB.2.2.2.1 jc⟩, ?_⟩
      have hσ_eq : σ t c = (lam t c jc : ℂ) • P := by
        rw [hσ_diag t c]
        dsimp only [P]
        rcases qubit_eq_zero_or_one jc with h0 | h1
        · rw [h0] at hOther0 ⊢
          have h1' : l1 t c = 0 := by simpa [lam] using hOther0 1 (by decide)
          simp [lam, h1']
        · rw [h1] at hOther0 ⊢
          have h0' : l0 t c = 0 := by simpa [lam] using hOther0 0 (by decide)
          simp [lam, h0']
      rw [hσ_eq, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul,
        show P * P = P by simpa using hFB.2.2.1 jc jc, sub_self, smul_zero]
    choose P hP_props hP_kill using hRank1
    let Mblk : Qubit → Qubit → CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := fun t c =>
      ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) * u *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c)
    -- Show ((1 - P t c) ⊗ orderProj t) * Mblk t c = 0!
    have hKillM : ∀ t c : Qubit,
        (((1 - P t c) ⊗ₖ orderProj (B := B) t) * Mblk t c) = 0 := by
      intro t c
      have h1P_H : (1 - P t c).IsHermitian := Matrix.isHermitian_one.sub (hP_props t c).1
      have h1P_2 : (1 - P t c) * (1 - P t c) = 1 - P t c := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, (hP_props t c).2.1]; abel
      have h1P_pos : (1 - P t c).PosSemidef := by
        have hEq : 1 - P t c = (1 - P t c)ᴴ * (1 - P t c) := by rw [h1P_H.eq, h1P_2]
        rw [hEq]; exact Matrix.posSemidef_conjTranspose_mul_self _
      have hOP_pos : ∀ d, (orderProj (B := B) d).PosSemidef := fun d => by
        rw [orderProj]; exact Matrix.posSemidef_diagonal_iff.mpr fun p => by split_ifs <;> simp
      have hProj_H : ((1 - P t c) ⊗ₖ orderProj (B := B) t).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, h1P_H.eq, (orderProj_herm t).eq]
      have hProj_2 : ((1 - P t c) ⊗ₖ orderProj (B := B) t) * ((1 - P t c) ⊗ₖ orderProj (B := B) t) =
          (1 - P t c) ⊗ₖ orderProj (B := B) t := by
        rw [← Matrix.mul_kronecker_mul, h1P_2, orderProj_mul, if_pos rfl]
      have hTr_rA0 : Matrix.trace (((1 - P t c) ⊗ₖ orderProj (B := B) t) *
          (u * (rA ⊗ₖ orderProj (B := B) c) * uᴴ)) = 0 := by
        rw [trace_proj_orderProj_mul_conj]
        have hOut : outputOrderMap u rA t (orderProj c) = (Fintype.card B : ℂ) • σ t c := by
          have hb : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          dsimp only [σ]; rw [smul_smul, mul_inv_cancel₀ hb, one_smul]
        rw [hOut, Matrix.mul_smul, hP_kill t c, smul_zero, Matrix.trace_zero]
      have hTr_nn : ∀ M : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)),
          M.PosSemidef → 0 ≤ (Matrix.trace (((1 - P t c) ⊗ₖ orderProj (B := B) t) * M)).re ∧
            (Matrix.trace (((1 - P t c) ⊗ₖ orderProj (B := B) t) * M)).im = 0 := by
        intro M hM
        have hS : Matrix.trace (((1 - P t c) ⊗ₖ orderProj (B := B) t) * M) =
            Matrix.trace (((1 - P t c) ⊗ₖ orderProj (B := B) t) * M *
              ((1 - P t c) ⊗ₖ orderProj (B := B) t)ᴴ) := by
          symm
          rw [hProj_H.eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hProj_2]
        rw [hS]
        have hT := (hM.mul_mul_conjTranspose_same ((1 - P t c) ⊗ₖ orderProj (B := B) t)).trace_nonneg
        rw [Complex.nonneg_iff] at hT; exact ⟨hT.1, hT.2.symm⟩
      have hDiffPos : (u * ((rA - (m : ℂ) • 1) ⊗ₖ orderProj (B := B) c) * uᴴ).PosSemidef :=
        (hrA_ge_m.kronecker (hOP_pos c)).mul_mul_conjTranspose_same u
      have h1Pos : (u * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * uᴴ).PosSemidef :=
        (Matrix.PosSemidef.one.kronecker (hOP_pos c)).mul_mul_conjTranspose_same u
      have hSplit : Matrix.trace (((1 - P t c) ⊗ₖ orderProj (B := B) t) *
            (u * (rA ⊗ₖ orderProj (B := B) c) * uᴴ)) -
          (m : ℂ) * Matrix.trace (((1 - P t c) ⊗ₖ orderProj (B := B) t) *
            (u * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * uᴴ)) =
          Matrix.trace (((1 - P t c) ⊗ₖ orderProj (B := B) t) *
            (u * ((rA - (m : ℂ) • 1) ⊗ₖ orderProj (B := B) c) * uᴴ)) := by
        have hK : (rA - (m : ℂ) • 1) ⊗ₖ orderProj (B := B) c =
            rA ⊗ₖ orderProj (B := B) c - (m : ℂ) • ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) := by
          ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [hK, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have hnn1 := hTr_nn _ h1Pos
      have hnnD := hTr_nn _ hDiffPos
      have hRe := congrArg Complex.re hSplit
      rw [hTr_rA0] at hRe
      simp only [zero_sub, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hRe
      have hTr1_0 : Matrix.trace (((1 - P t c) ⊗ₖ orderProj (B := B) t) *
          (u * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * uᴴ)) = 0 :=
        Complex.ext (by simp only [Complex.zero_re]; nlinarith [hnn1.1, hnnD.1, hm_pos]) hnn1.2
      apply eq_zero_of_trace_conjTranspose_mul_eq_zero
      let Pt : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t
      let Pc : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c
      let Qt : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := (1 - P t c) ⊗ₖ orderProj (B := B) t
      have hPt_H : Ptᴴ = Pt := by
        dsimp only [Pt]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (orderProj_herm t).eq]
      have hPc_H : Pcᴴ = Pc := by
        dsimp only [Pc]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (orderProj_herm c).eq]
      have hPc_2 : Pc * Pc = Pc := by
        dsimp only [Pc]; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, orderProj_mul, if_pos rfl]
      have hQt_H : Qtᴴ = Qt := hProj_H.eq
      have hQt_2 : Qt * Qt = Qt := hProj_2
      have hAbs : Pt * Qt = Qt := by
        dsimp only [Pt, Qt]; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, orderProj_mul, if_pos rfl]
      have hAbs2 : Qt * Pt = Qt := by
        dsimp only [Pt, Qt]; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, orderProj_mul, if_pos rfl]
      have hSimpl : (Qt * (Pt * u * Pc))ᴴ * (Qt * (Pt * u * Pc)) = Pc * uᴴ * Qt * u * Pc := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQt_H, hPt_H, hPc_H]
        calc (Pc * (uᴴ * Pt) * Qt) * (Qt * (Pt * u * Pc))
            = Pc * uᴴ * ((Pt * Qt) * (Qt * Pt)) * u * Pc := by simp only [Matrix.mul_assoc]
          _ = Pc * uᴴ * Qt * u * Pc := by rw [hAbs, hAbs2, hQt_2]
      change Matrix.trace ((Qt * (Pt * u * Pc))ᴴ * (Qt * (Pt * u * Pc))) = 0
      rw [hSimpl]
      calc Matrix.trace (Pc * uᴴ * Qt * u * Pc)
          = Matrix.trace (Pc * (Pc * uᴴ * Qt * u)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Pc * Pc * uᴴ) * (Qt * u)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((Qt * u) * (Pc * Pc * uᴴ)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (Qt * (u * (Pc * Pc) * uᴴ)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Qt * (u * Pc * uᴴ)) := by rw [hPc_2]
        _ = 0 := hTr1_0
    -- Now Mblk t c * (Mblk t c)ᴴ ≤ P t c ⊗ orderProj t, and summing over c gives 1 ⊗ orderProj t!
    have hMM_le : ∀ t c : Qubit,
        ((P t c ⊗ₖ orderProj (B := B) t) - Mblk t c * (Mblk t c)ᴴ).PosSemidef := by
      intro t c
      let Pt : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t
      let Pc : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c
      let Rt : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := P t c ⊗ₖ orderProj (B := B) t
      have hPM : Rt * Mblk t c = Mblk t c := by
        have h1 := hKillM t c
        have hSub : (1 - P t c) ⊗ₖ orderProj (B := B) t = Pt - Rt := by
          ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp only [Pt, Rt, Matrix.kroneckerMap_apply, Matrix.sub_apply]; ring
        have hAbs : Pt * Mblk t c = Mblk t c := by
          dsimp only [Pt, Mblk]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
            Matrix.one_mul, orderProj_mul, if_pos rfl]
        rw [hSub, Matrix.sub_mul, hAbs] at h1
        exact (sub_eq_zero.mp h1).symm
      have hMM_eq : Mblk t c * (Mblk t c)ᴴ = Rt * (u * Pc * uᴴ) * Rtᴴ := by
        have hRH : Rtᴴ = Rt := by
          dsimp only [Rt]; rw [Matrix.conjTranspose_kronecker, (hP_props t c).1.eq, (orderProj_herm t).eq]
        have hPt_H : Ptᴴ = Pt := by
          dsimp only [Pt]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (orderProj_herm t).eq]
        have hPc_H : Pcᴴ = Pc := by
          dsimp only [Pc]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (orderProj_herm c).eq]
        have hPc_2 : Pc * Pc = Pc := by
          dsimp only [Pc]; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, orderProj_mul, if_pos rfl]
        have hPabs : Rt * Pt = Rt := by
          dsimp only [Rt, Pt]; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, orderProj_mul, if_pos rfl]
        have hPabs' : Pt * Rt = Rt := by
          dsimp only [Rt, Pt]; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, orderProj_mul, if_pos rfl]
        calc Mblk t c * (Mblk t c)ᴴ
            = (Rt * Mblk t c) * (Rt * Mblk t c)ᴴ := by rw [hPM]
          _ = Rt * (Mblk t c * (Mblk t c)ᴴ) * Rtᴴ := by
                rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = Rt * (u * Pc * uᴴ) * Rtᴴ := by
                change Rt * ((Pt * u * Pc) * (Pt * u * Pc)ᴴ) * Rtᴴ = Rt * (u * Pc * uᴴ) * Rtᴴ
                rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPt_H, hPc_H, hRH]
                calc Rt * ((Pt * u * Pc) * (Pc * (uᴴ * Pt))) * Rt
                    = (Rt * Pt) * u * (Pc * Pc) * uᴴ * (Pt * Rt) := by simp only [Matrix.mul_assoc]
                  _ = Rt * (u * Pc * uᴴ) * Rt := by rw [hPabs, hPabs', hPc_2]; simp only [Matrix.mul_assoc]
      let c' : Qubit := if c = 0 then 1 else 0
      have hc'_sum : orderProj (B := B) c + orderProj (B := B) c' = 1 := by
        rcases qubit_eq_zero_or_one c with rfl | rfl
        · dsimp only [c']; rw [if_pos rfl]; exact orderProj_add_sum
        · dsimp only [c']; rw [if_neg (by decide), add_comm]; exact orderProj_add_sum
      have hDiffEq : Rt - Mblk t c * (Mblk t c)ᴴ =
          Rt * (u * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c') * uᴴ) * Rtᴴ := by
        let Pc' : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c'
        have hRH : Rtᴴ = Rt := by
          dsimp only [Rt]; rw [Matrix.conjTranspose_kronecker, (hP_props t c).1.eq, (orderProj_herm t).eq]
        have hP2 : Rt * Rtᴴ = Rt := by
          rw [hRH]; dsimp only [Rt]; rw [← Matrix.mul_kronecker_mul, (hP_props t c).2.1, orderProj_mul, if_pos rfl]
        have h1sub : Pc' = 1 - Pc := by
          dsimp only [Pc', Pc]; apply eq_sub_of_add_eq'; rw [← Matrix.kronecker_add, hc'_sum, Matrix.one_kronecker_one]
        change Rt - Mblk t c * (Mblk t c)ᴴ = Rt * (u * Pc' * uᴴ) * Rtᴴ
        rw [hMM_eq, h1sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, huU.2,
          Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hP2]
      change (Rt - Mblk t c * (Mblk t c)ᴴ).PosSemidef
      rw [hDiffEq]
      have hOPc' : (orderProj (B := B) c').PosSemidef := by
        rw [orderProj]; exact Matrix.posSemidef_diagonal_iff.mpr fun p => by split_ifs <;> simp
      exact ((Matrix.PosSemidef.one.kronecker hOPc').mul_mul_conjTranspose_same u).mul_mul_conjTranspose_same Rt
    have hSumMM : ∀ t : Qubit,
        Mblk t 0 * (Mblk t 0)ᴴ + Mblk t 1 * (Mblk t 1)ᴴ =
          (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t := by
      intro t
      let Pt : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t
      let P0 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) 0
      let P1 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) 1
      have hPt_H : Ptᴴ = Pt := by
        dsimp only [Pt]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (orderProj_herm t).eq]
      have hPt_2 : Pt * Pt = Pt := by
        dsimp only [Pt]; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, orderProj_mul, if_pos rfl]
      have hSimpl : ∀ c : Qubit,
          let Pc : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c
          Mblk t c * (Mblk t c)ᴴ = Pt * u * Pc * uᴴ * Pt := by
        intro c Pc
        have hPc_H : Pcᴴ = Pc := by
          dsimp only [Pc]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (orderProj_herm c).eq]
        have hPc_2 : Pc * Pc = Pc := by
          dsimp only [Pc]; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, orderProj_mul, if_pos rfl]
        change (Pt * u * Pc) * (Pt * u * Pc)ᴴ = Pt * u * Pc * uᴴ * Pt
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPt_H, hPc_H]
        calc (Pt * u * Pc) * (Pc * (uᴴ * Pt))
            = Pt * u * (Pc * Pc) * uᴴ * Pt := by simp only [Matrix.mul_assoc]
          _ = Pt * u * Pc * uᴴ * Pt := by rw [hPc_2]
      have hP01 : P0 + P1 = 1 := by
        dsimp only [P0, P1]; rw [← Matrix.kronecker_add, orderProj_add_sum, Matrix.one_kronecker_one]
      change Mblk t 0 * (Mblk t 0)ᴴ + Mblk t 1 * (Mblk t 1)ᴴ = Pt
      rw [hSimpl 0, hSimpl 1]
      calc Pt * u * P0 * uᴴ * Pt + Pt * u * P1 * uᴴ * Pt
          = Pt * u * (P0 + P1) * uᴴ * Pt := by simp only [Matrix.mul_add, Matrix.add_mul]
        _ = Pt * (u * uᴴ) * Pt := by rw [hP01, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Pt := by rw [huU.2, Matrix.mul_one, hPt_2]
    have hEqMM : ∀ t c : Qubit, Mblk t c * (Mblk t c)ᴴ = P t c ⊗ₖ orderProj (B := B) t := by
      intro t c
      have hSumDiff : ((P t 0 ⊗ₖ orderProj (B := B) t) - Mblk t 0 * (Mblk t 0)ᴴ) +
          ((P t 1 ⊗ₖ orderProj (B := B) t) - Mblk t 1 * (Mblk t 1)ᴴ) = 0 := by
        apply eq_zero_of_posSemidef_trace_zero _ ((hMM_le t 0).add (hMM_le t 1))
        have hRearr : ((P t 0 ⊗ₖ orderProj (B := B) t) - Mblk t 0 * (Mblk t 0)ᴴ) +
            ((P t 1 ⊗ₖ orderProj (B := B) t) - Mblk t 1 * (Mblk t 1)ᴴ) =
            ((P t 0 ⊗ₖ orderProj (B := B) t) + (P t 1 ⊗ₖ orderProj (B := B) t)) -
              (Mblk t 0 * (Mblk t 0)ᴴ + Mblk t 1 * (Mblk t 1)ᴴ) := by abel
        rw [hRearr, hSumMM t, Matrix.trace_sub, Matrix.trace_add,
          trace_kronecker_eq, trace_kronecker_eq, trace_kronecker_eq,
          (hP_props t 0).2.2, (hP_props t 1).2.2, trace_orderProj_self]
        have hTr1 : Matrix.trace (1 : CMatrix Qubit Qubit) = 2 := by simp [Matrix.trace]
        rw [hTr1]; ring
      -- Both summands are PSD with sum 0, so each is 0!
      have h0_zero : (P t 0 ⊗ₖ orderProj (B := B) t) - Mblk t 0 * (Mblk t 0)ᴴ = 0 := by
        apply eq_zero_of_posSemidef_trace_zero _ (hMM_le t 0)
        have hT := congrArg Matrix.trace hSumDiff
        rw [Matrix.trace_add, Matrix.trace_zero] at hT
        have h0n := (hMM_le t 0).trace_nonneg
        have h1n := (hMM_le t 1).trace_nonneg
        rw [Complex.nonneg_iff] at h0n h1n
        have hre := congrArg Complex.re hT
        simp only [Complex.add_re, Complex.zero_re] at hre
        exact Complex.ext (by simp only [Complex.zero_re]; linarith) h0n.2.symm
      have h1_zero : (P t 1 ⊗ₖ orderProj (B := B) t) - Mblk t 1 * (Mblk t 1)ᴴ = 0 := by
        rw [h0_zero, zero_add] at hSumDiff; exact hSumDiff
      rcases qubit_eq_zero_or_one c with rfl | rfl
      · exact (sub_eq_zero.mp h0_zero).symm
      · exact (sub_eq_zero.mp h1_zero).symm
    have hPsum : ∀ t : Qubit, P t 0 + P t 1 = 1 := by
      intro t
      have hS := hSumMM t
      rw [hEqMM t 0, hEqMM t 1, ← Matrix.add_kronecker] at hS
      obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
      ext a1 a2
      have h := congrFun (congrFun hS (a1, (t, b₀))) (a2, (t, b₀))
      simpa only [Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply, ite_true, mul_one] using h
    refine ⟨P, hP_props, hPsum, fun t c => ?_⟩
    have h1OP_H : ∀ d, ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) d).IsHermitian := fun d => by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (orderProj_herm d).eq]
    have h := hEqMM t c
    dsimp only [Mblk] at h
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (h1OP_H t).eq, (h1OP_H c).eq] at h
    calc (1 ⊗ₖ orderProj t) * u * (1 ⊗ₖ orderProj c) * uᴴ * (1 ⊗ₖ orderProj t)
        = (1 ⊗ₖ orderProj t) * u * ((1 ⊗ₖ orderProj c) * (1 ⊗ₖ orderProj c)) * uᴴ * (1 ⊗ₖ orderProj t) := by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, orderProj_mul, if_pos rfl]
      _ = (1 ⊗ₖ orderProj t) * u * (1 ⊗ₖ orderProj c) * ((1 ⊗ₖ orderProj c) * (uᴴ * (1 ⊗ₖ orderProj t))) := by
            simp only [Matrix.mul_assoc]
      _ = P t c ⊗ₖ orderProj t := h

/-- Helper 2 for faithful site dichotomy: rank-1 block projectors `Pu, Hu` of a non-transporter
local-A gate `u ∈ G` satisfy `Hu 0 0 = Hu 1 1 = Q a₀` and `Hu 0 1 = Hu 1 0 = Q (1 - a₀)`. -/
private theorem faithful_blocks_to_eigen {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (rA rB : CMatrix Qubit Qubit)
    (E : CMatrix Qubit Qubit) (p0 p1 : ℝ)
    (hE : Eᴴ * E = 1 ∧ E * Eᴴ = 1) (hp0 : 0 < p0) (hp1 : 0 < p1) (hp_sum : p0 + p1 = 1)
    (hp_ne : p0 ≠ p1)
    (hrA_eq : rA = (p0 : ℂ) • (E * diagProj2 0 * Eᴴ) + (p1 : ℂ) • (E * diagProj2 1 * Eᴴ))
    (hrB : rB.PosSemidef) (hrB_tr : Matrix.trace rB = 1)
    (hProd : ctx.ω.matrix = rA ⊗ₖ rB)
    (u : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (Pu Hu : Qubit → Qubit → CMatrix Qubit Qubit)
    (huG : localLiftA u ∈ ctx.G)
    (hPu : ∀ t c, (Pu t c).IsHermitian ∧ Pu t c * Pu t c = Pu t c ∧ Matrix.trace (Pu t c) = 1)
    (hHu : ∀ c t, (Hu c t).IsHermitian ∧ Hu c t * Hu c t = Hu c t ∧ Matrix.trace (Hu c t) = 1)
    (hHu_sum : ∀ c, Hu c 0 + Hu c 1 = 1)
    (hPu_blk : ∀ t c, ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) * u *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * uᴴ *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) = Pu t c ⊗ₖ orderProj (B := B) t)
    (hHu_blk : ∀ c t, ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * uᴴ *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) * u *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) = Hu c t ⊗ₖ orderProj (B := B) c) :
    ∃ a₀ : Qubit,
      Hu 0 0 = E * diagProj2 a₀ * Eᴴ ∧ Hu 1 1 = E * diagProj2 a₀ * Eᴴ ∧
      Hu 0 1 = E * diagProj2 (if a₀ = 0 then 1 else 0) * Eᴴ ∧
      Hu 1 0 = E * diagProj2 (if a₀ = 0 then 1 else 0) * Eᴴ := by
  let Q : Qubit → CMatrix Qubit Qubit := fun a => E * diagProj2 a * Eᴴ
  obtain ⟨hQH, hQPos, hQMul, hQTr, hQSum⟩ := basisProj_props E hE
  have hrA_pos : rA.PosSemidef := by
    rw [hrA_eq]
    have h0 : ((p0 : ℂ) • Q 0).PosSemidef := by simpa only [Complex.real_smul] using (hQPos 0).smul hp0.le
    have h1 : ((p1 : ℂ) • Q 1).PosSemidef := by simpa only [Complex.real_smul] using (hQPos 1).smul hp1.le
    exact h0.add h1
  have hrA_tr : Matrix.trace rA = 1 := by
    rw [hrA_eq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hQTr 0, hQTr 1,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add, hp_sum, Complex.ofReal_one]
  obtain ⟨_, _, hFormU⟩ := outputOrderMap_formula ctx rA rB hrA_pos hrB hrA_tr hrB_tr hProd u huG
  have hCross : ∀ t : Qubit, Hu 0 t * rA * Hu 1 t = 0 := by
    intro t
    obtain ⟨p0v, hp0n, hp0eq⟩ := rank1_proj_eq_vecMulVec (Pu t 0) (hPu t 0).1 (hPu t 0).2.1 (hPu t 0).2.2
    obtain ⟨p1v, hp1n, hp1eq⟩ := rank1_proj_eq_vecMulVec (Pu t 1) (hPu t 1).1 (hPu t 1).2.1 (hPu t 1).2.2
    obtain ⟨h0v, hh0n, hh0eq⟩ := rank1_proj_eq_vecMulVec (Hu 0 t) (hHu 0 t).1 (hHu 0 t).2.1 (hHu 0 t).2.2
    obtain ⟨h1v, hh1n, hh1eq⟩ := rank1_proj_eq_vecMulVec (Hu 1 t) (hHu 1 t).1 (hHu 1 t).2.1 (hHu 1 t).2.2
    -- Factor M_c := (1 ⊗ orderProj t) * u * (1 ⊗ orderProj c) as |p_c⟩⟨h_c| ⊗ |t⟩⟨c| ⊗ V_c with V_c unitary!
    let M : Qubit → CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := fun c =>
      ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) * u * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c)
    have hM_left : ∀ c : Qubit, (Pu t c ⊗ₖ orderProj (B := B) t) * M c = M c := by
      intro c
      have h1 : (((1 - Pu t c) ⊗ₖ orderProj (B := B) t) * M c) = 0 := by
        apply eq_zero_of_trace_conjTranspose_mul_eq_zero
        let Pt : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t
        let Pc : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c
        let Qt : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := (1 - Pu t c) ⊗ₖ orderProj (B := B) t
        have h1PH : (1 - Pu t c).IsHermitian := Matrix.isHermitian_one.sub (hPu t c).1
        have h1P2 : (1 - Pu t c) * (1 - Pu t c) = 1 - Pu t c := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, (hPu t c).2.1]; abel
        have hQt_H : Qtᴴ = Qt := by
          dsimp only [Qt]; rw [Matrix.conjTranspose_kronecker, h1PH.eq, (orderProj_herm t).eq]
        have hQt_2 : Qt * Qt = Qt := by
          dsimp only [Qt]; rw [← Matrix.mul_kronecker_mul, h1P2, orderProj_mul, if_pos rfl]
        have hTr : Matrix.trace ((Qt * M c)ᴴ * (Qt * M c)) = Matrix.trace (Qt * (M c * (M c)ᴴ)) := by
          rw [Matrix.conjTranspose_mul, hQt_H]
          calc Matrix.trace ((M c)ᴴ * Qt * (Qt * M c))
              = Matrix.trace ((M c)ᴴ * ((Qt * Qt) * M c)) := by simp only [Matrix.mul_assoc]
            _ = Matrix.trace ((Qt * M c) * (M c)ᴴ) := by rw [hQt_2, Matrix.trace_mul_comm]
            _ = Matrix.trace (Qt * (M c * (M c)ᴴ)) := by simp only [Matrix.mul_assoc]
        have hMM : M c * (M c)ᴴ = Pu t c ⊗ₖ orderProj (B := B) t := by
          have hPt_H : Ptᴴ = Pt := by
            dsimp only [Pt]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (orderProj_herm t).eq]
          have hPc_H : Pcᴴ = Pc := by
            dsimp only [Pc]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (orderProj_herm c).eq]
          have hPc_2 : Pc * Pc = Pc := by
            dsimp only [Pc]; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, orderProj_mul, if_pos rfl]
          change (Pt * u * Pc) * (Pt * u * Pc)ᴴ = Pu t c ⊗ₖ orderProj (B := B) t
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPt_H, hPc_H]
          calc (Pt * u * Pc) * (Pc * (uᴴ * Pt))
              = Pt * u * (Pc * Pc) * uᴴ * Pt := by simp only [Matrix.mul_assoc]
            _ = Pt * u * Pc * uᴴ * Pt := by rw [hPc_2]
            _ = Pu t c ⊗ₖ orderProj (B := B) t := hPu_blk t c
        change Matrix.trace ((Qt * M c)ᴴ * (Qt * M c)) = 0
        rw [hTr, hMM]
        dsimp only [Qt]
        rw [← Matrix.mul_kronecker_mul, Matrix.sub_mul, Matrix.one_mul, (hPu t c).2.1, sub_self,
          Matrix.zero_kronecker, Matrix.trace_zero]
      have hSub : (1 - Pu t c) ⊗ₖ orderProj (B := B) t =
          ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) - (Pu t c ⊗ₖ orderProj (B := B) t) := by
        ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply]; ring
      have hAbs : ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) * M c = M c := by
        dsimp only [M]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, orderProj_mul, if_pos rfl]
      rw [hSub, Matrix.sub_mul, hAbs] at h1
      exact (sub_eq_zero.mp h1).symm
    have hM_right : ∀ c : Qubit, M c * (Hu c t ⊗ₖ orderProj (B := B) c) = M c := by
      intro c
      have h1 : (M c * ((1 - Hu c t) ⊗ₖ orderProj (B := B) c)) = 0 := by
        apply eq_zero_of_trace_conjTranspose_mul_eq_zero
        let Pt : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t
        let Pc : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c
        let Qc : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := (1 - Hu c t) ⊗ₖ orderProj (B := B) c
        have h1HH : (1 - Hu c t).IsHermitian := Matrix.isHermitian_one.sub (hHu c t).1
        have h1H2 : (1 - Hu c t) * (1 - Hu c t) = 1 - Hu c t := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, (hHu c t).2.1]; abel
        have hQc_H : Qcᴴ = Qc := by
          dsimp only [Qc]; rw [Matrix.conjTranspose_kronecker, h1HH.eq, (orderProj_herm c).eq]
        have hQc_2 : Qc * Qc = Qc := by
          dsimp only [Qc]; rw [← Matrix.mul_kronecker_mul, h1H2, orderProj_mul, if_pos rfl]
        have hMM : (M c)ᴴ * M c = Hu c t ⊗ₖ orderProj (B := B) c := by
          have hPt_H : Ptᴴ = Pt := by
            dsimp only [Pt]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (orderProj_herm t).eq]
          have hPc_H : Pcᴴ = Pc := by
            dsimp only [Pc]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (orderProj_herm c).eq]
          have hPt_2 : Pt * Pt = Pt := by
            dsimp only [Pt]; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, orderProj_mul, if_pos rfl]
          change (Pt * u * Pc)ᴴ * (Pt * u * Pc) = Hu c t ⊗ₖ orderProj (B := B) c
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPt_H, hPc_H]
          calc (Pc * (uᴴ * Pt)) * (Pt * u * Pc)
              = Pc * uᴴ * (Pt * Pt) * u * Pc := by simp only [Matrix.mul_assoc]
            _ = Pc * uᴴ * Pt * u * Pc := by rw [hPt_2]
            _ = Hu c t ⊗ₖ orderProj (B := B) c := hHu_blk c t
        change Matrix.trace ((M c * Qc)ᴴ * (M c * Qc)) = 0
        rw [Matrix.conjTranspose_mul, hQc_H]
        calc Matrix.trace (Qc * (M c)ᴴ * (M c * Qc))
            = Matrix.trace ((Qc * (M c)ᴴ * M c) * Qc) := by simp only [Matrix.mul_assoc]
          _ = Matrix.trace (Qc * (Qc * (M c)ᴴ * M c)) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace ((Qc * Qc) * ((M c)ᴴ * M c)) := by simp only [Matrix.mul_assoc]
          _ = Matrix.trace (Qc * (Hu c t ⊗ₖ orderProj (B := B) c)) := by rw [hQc_2, hMM]
          _ = 0 := by
                dsimp only [Qc]
                rw [← Matrix.mul_kronecker_mul, Matrix.sub_mul, Matrix.one_mul, (hHu c t).2.1, sub_self,
                  Matrix.zero_kronecker, Matrix.trace_zero]
      have hSub : (1 - Hu c t) ⊗ₖ orderProj (B := B) c =
          ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) - (Hu c t ⊗ₖ orderProj (B := B) c) := by
        ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply]; ring
      have hAbs : M c * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) = M c := by
        dsimp only [M]; rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, orderProj_mul, if_pos rfl]
      rw [hSub, Matrix.mul_sub, hAbs] at h1
      exact (sub_eq_zero.mp h1).symm
    -- Define V0, V1 : CMatrix B B and show u (a, (t, b)) (a', (c, s)) = p_c a * star (h_c a') * V_c b s!
    let V0 : CMatrix B B := Matrix.of fun b s =>
      ∑ a1 : Qubit, ∑ a2 : Qubit, star (p0v a1) * u (a1, (t, b)) (a2, (0, s)) * h0v a2
    let V1 : CMatrix B B := Matrix.of fun b s =>
      ∑ a1 : Qubit, ∑ a2 : Qubit, star (p1v a1) * u (a1, (t, b)) (a2, (1, s)) * h1v a2
    have hM_entry : ∀ c : Qubit, ∀ a1 a2 : Qubit, ∀ b s : B,
        M c (a1, (t, b)) (a2, (c, s)) = u (a1, (t, b)) (a2, (c, s)) := by
      intro c a1 a2 b s
      dsimp only [M]
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, orderProj,
        Matrix.diagonal_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a2]
      · rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single s]
          · simp only [ite_true, mul_one]
            rw [Finset.sum_eq_single a1]
            · rw [Finset.sum_eq_single t]
              · rw [Finset.sum_eq_single b]
                · simp
                · intro b' _ hb'; simp [Ne.symm hb']
                · intro h; exact (h (Finset.mem_univ b)).elim
              · intro t' _ ht'; apply Finset.sum_eq_zero; intro b' _; simp [Ne.symm ht']
              · intro h; exact (h (Finset.mem_univ t)).elim
            · intro a' _ ha'; apply Finset.sum_eq_zero; intro t' _; apply Finset.sum_eq_zero; intro b' _; simp [Ne.symm ha']
            · intro h; exact (h (Finset.mem_univ a1)).elim
          · intro s' _ hs'; simp [hs']
          · intro h; exact (h (Finset.mem_univ s)).elim
        · intro c' _ hc'; apply Finset.sum_eq_zero; intro s' _; simp [hc']
        · intro h; exact (h (Finset.mem_univ c)).elim
      · intro a' _ ha'; apply Finset.sum_eq_zero; intro c' _; apply Finset.sum_eq_zero; intro s' _; simp [ha']
      · intro h; exact (h (Finset.mem_univ a2)).elim
    have hFactor : ∀ (c : Qubit) (pv hv : Qubit → ℂ) (V : CMatrix B B),
        Pu t c = Matrix.vecMulVec pv (star pv) → Hu c t = Matrix.vecMulVec hv (star hv) →
        (∀ b s, V b s = ∑ a1 : Qubit, ∑ a2 : Qubit, star (pv a1) * u (a1, (t, b)) (a2, (c, s)) * hv a2) →
        (∀ a1 a2 : Qubit, ∀ b s : B, u (a1, (t, b)) (a2, (c, s)) = pv a1 * star (hv a2) * V b s) ∧
        Vᴴ * V = 1 := by
      intro c pv hv V hPeq hHeq hVeq
      have hPMH : (Pu t c ⊗ₖ orderProj (B := B) t) * M c * (Hu c t ⊗ₖ orderProj (B := B) c) = M c := by
        rw [hM_left c, hM_right c]
      have hEnt : ∀ a1 a2 : Qubit, ∀ b s : B,
          u (a1, (t, b)) (a2, (c, s)) = pv a1 * star (hv a2) * V b s := by
        intro a1 a2 b s
        rw [← hM_entry c a1 a2 b s, ← hPMH]
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply,
          Fintype.sum_prod_type]
        trans (∑ a' : Qubit, (∑ a0 : Qubit, Pu t c a1 a0 * M c (a0, (t, b)) (a', (c, s))) * Hu c t a' a2)
        · refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_eq_single c]
          · rw [Finset.sum_eq_single s]
            · simp only [ite_true, mul_one]
              congr 1
              refine Finset.sum_congr rfl fun a0 _ => ?_
              rw [Finset.sum_eq_single t]
              · rw [Finset.sum_eq_single b]
                · simp
                · intro b0 _ hb0; simp [Ne.symm hb0]
                · intro h; exact (h (Finset.mem_univ b)).elim
              · intro t0 _ ht0; apply Finset.sum_eq_zero; intro b0 _; simp [Ne.symm ht0]
              · intro h; exact (h (Finset.mem_univ t)).elim
            · intro s' _ hs'; simp [hs']
            · intro h; exact (h (Finset.mem_univ s)).elim
          · intro c' _ hc'; apply Finset.sum_eq_zero; intro s' _; simp [hc']
          · intro h; exact (h (Finset.mem_univ c)).elim
        · simp_rw [hM_entry, hPeq, hHeq, Matrix.vecMulVec_apply, Pi.star_apply, hVeq]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a' _ => by ring
      refine ⟨hEnt, ?_⟩
      -- Prove Vᴴ * V = 1 from (M c)ᴴ * M c = Hu c t ⊗ orderProj c!
      have hMM : ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * uᴴ *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) * u *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) = Hu c t ⊗ₖ orderProj (B := B) c := hHu_blk c t
      have hpNorm : star pv ⬝ᵥ pv = 1 := by
        have hT := (hPu t c).2.2
        rw [hPeq] at hT
        simpa only [dotProduct, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
          Pi.star_apply, mul_comm] using hT
      have hhNorm : star hv ⬝ᵥ hv = 1 := by
        have hT := (hHu c t).2.2
        rw [hHeq] at hT
        simpa only [dotProduct, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
          Pi.star_apply, mul_comm] using hT
      have hSumEq : ∀ s1 s2 : B,
          (∑ a : Qubit, ∑ b : B, star (u (a, (t, b)) (0, (c, s1))) * u (a, (t, b)) (0, (c, s2)) +
           ∑ a : Qubit, ∑ b : B, star (u (a, (t, b)) (1, (c, s1))) * u (a, (t, b)) (1, (c, s2))) =
          if s1 = s2 then 1 else 0 := by
        intro s1 s2
        have hEntry := fun a : Qubit => congrFun (congrFun hMM (a, (c, s1))) (a, (c, s2))
        have hRHS : Hu c t 0 0 * orderProj (B := B) c (c, s1) (c, s2) +
            Hu c t 1 1 * orderProj (B := B) c (c, s1) (c, s2) = if s1 = s2 then 1 else 0 := by
          rw [← add_mul]
          have hT : Hu c t 0 0 + Hu c t 1 1 = 1 := by
            simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using (hHu c t).2.2
          rw [hT, one_mul]; by_cases hs : s1 = s2 <;> simp [orderProj, hs]
        rw [← hRHS]
        have hLHS : ∀ a : Qubit,
            (((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * uᴴ *
              ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) * u *
              ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c)) (a, (c, s1)) (a, (c, s2)) =
            ∑ a' : Qubit, ∑ b : B, star (u (a', (t, b)) (a, (c, s1))) * u (a', (t, b)) (a, (c, s2)) := by
          intro a
          -- Compute ((1 ⊗ P_c) uᴴ (1 ⊗ P_t) u (1 ⊗ P_c)) = (M c)ᴴ * M c!
          have hEqM : ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * uᴴ *
              ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) * u *
              ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) = (M c)ᴴ * M c := by
            let Pt : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t
            let Pc : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c
            have hPt_H : Ptᴴ = Pt := by
              dsimp only [Pt]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (orderProj_herm t).eq]
            have hPc_H : Pcᴴ = Pc := by
              dsimp only [Pc]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (orderProj_herm c).eq]
            have hPt_2 : Pt * Pt = Pt := by
              dsimp only [Pt]; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, orderProj_mul, if_pos rfl]
            change Pc * uᴴ * Pt * u * Pc = (Pt * u * Pc)ᴴ * (Pt * u * Pc)
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPt_H, hPc_H]
            calc Pc * uᴴ * Pt * u * Pc
                = Pc * uᴴ * (Pt * Pt) * u * Pc := by rw [hPt_2]
              _ = (Pc * (uᴴ * Pt)) * (Pt * u * Pc) := by simp only [Matrix.mul_assoc]
          rw [hEqM, Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single t]
          · refine Finset.sum_congr rfl fun b _ => by
              simp only [Matrix.conjTranspose_apply, hM_entry]
          · intro t' _ ht'
            apply Finset.sum_eq_zero; intro b _
            have hZero : M c (a', (t', b)) (a, (c, s2)) = 0 := by
              dsimp only [M]
              simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, orderProj,
                Matrix.diagonal_apply, Fintype.sum_prod_type]
              apply Finset.sum_eq_zero; intro a3 _; apply Finset.sum_eq_zero; intro c3 _
              apply Finset.sum_eq_zero; intro s3 _
              apply mul_eq_zero_of_left
              apply Finset.sum_eq_zero; intro a4 _; apply Finset.sum_eq_zero; intro t4 _
              apply Finset.sum_eq_zero; intro b4 _
              simp [ht']
            rw [hZero, mul_zero]
          · intro h; exact (h (Finset.mem_univ t)).elim
        rw [← hLHS 0, ← hLHS 1, hEntry 0, hEntry 1]; rfl
      ext s1 s2
      have hS := hSumEq s1 s2
      simp_rw [hEnt, star_mul, star_star] at hS
      have hRed : (∑ a : Qubit, ∑ b : B,
            (star (V b s1) * (hv 0 * star (pv a))) * (pv a * star (hv 0) * V b s2) +
          ∑ a : Qubit, ∑ b : B,
            (star (V b s1) * (hv 1 * star (pv a))) * (pv a * star (hv 1) * V b s2)) =
          (star pv ⬝ᵥ pv) * (star hv ⬝ᵥ hv) * (Vᴴ * V) s1 s2 := by
        simp only [dotProduct, Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hRed, hpNorm, hhNorm, one_mul, one_mul] at hS
      simpa only [Matrix.one_apply] using hS
    obtain ⟨hEnt0, hV0U⟩ := hFactor 0 p0v h0v V0 hp0eq hh0eq (fun _ _ => rfl)
    obtain ⟨hEnt1, hV1U⟩ := hFactor 1 p1v h1v V1 hp1eq hh1eq (fun _ _ => rfl)
    -- Now evaluate outputOrderMap u rA t (Matrix.single (0, s1) (1, s2) 1) = 0!
    have hSc : ∀ s1 s2 : B,
        (∑ a1' : Qubit, ∑ a2' : Qubit, star (h0v a1') * rA a1' a2' * h1v a2') * (V1ᴴ * V0) s2 s1 = 0 := by
      intro s1 s2
      let Z : CMatrix (Qubit × B) (Qubit × B) := Matrix.single (0, s1) (1, s2) 1
      have hOut0 : outputOrderMap u rA t Z = 0 := by
        rw [hFormU t Z, trace_orderProj_single, trace_orderProj_single]; simp
      have hOutEq : ∀ a1 a2 : Qubit,
          outputOrderMap u rA t Z a1 a2 =
          p0v a1 * star (p1v a2) *
            (∑ a1' : Qubit, ∑ a2' : Qubit, star (h0v a1') * rA a1' a2' * h1v a2') *
            (V1ᴴ * V0) s2 s1 := by
        intro a1 a2
        simp only [outputOrderMap, Matrix.mul_apply, Matrix.kroneckerMap_apply,
          Matrix.conjTranspose_apply, Z, Matrix.single_apply, Fintype.sum_prod_type]
        trans (∑ b : B, p0v a1 * star (p1v a2) *
            (∑ a1' : Qubit, ∑ a2' : Qubit, star (h0v a1') * rA a1' a2' * h1v a2') *
            (star (V1 b s2) * V0 b s1))
        · refine Finset.sum_congr rfl fun b _ => ?_
          trans (∑ a2' : Qubit, (∑ a1' : Qubit, u (a1, (t, b)) (a1', (0, s1)) * rA a1' a2') *
              star (u (a2, (t, b)) (a2', (1, s2))))
          · refine Finset.sum_congr rfl fun a2' _ => ?_
            rw [Finset.sum_eq_single 1]
            · rw [Finset.sum_eq_single s2]
              · congr 1
                refine Finset.sum_congr rfl fun a1' _ => ?_
                rw [Finset.sum_eq_single 0]
                · rw [Finset.sum_eq_single s1]
                  · simp
                  · intro b1 _ hb1; simp [Ne.symm hb1]
                  · intro h; exact (h (Finset.mem_univ s1)).elim
                · intro c1 _ hc1; apply Finset.sum_eq_zero; intro b1 _; simp [Ne.symm hc1]
                · intro h; exact (h (Finset.mem_univ 0)).elim
              · intro b2 _ hb2; apply mul_eq_zero_of_left
                apply Finset.sum_eq_zero; intro a1' _; apply Finset.sum_eq_zero; intro c1 _
                apply Finset.sum_eq_zero; intro b1 _; simp [Ne.symm hb2]
              · intro h; exact (h (Finset.mem_univ s2)).elim
            · intro c2 _ hc2; apply Finset.sum_eq_zero; intro b2 _
              apply mul_eq_zero_of_left
              apply Finset.sum_eq_zero; intro a1' _; apply Finset.sum_eq_zero; intro c1 _
              apply Finset.sum_eq_zero; intro b1 _; simp [Ne.symm hc2]
            · intro h; exact (h (Finset.mem_univ 1)).elim
          · simp_rw [hEnt0, hEnt1, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a1' _ => Finset.sum_congr rfl fun a2' _ => by ring
        · rw [← Finset.mul_sum]
      -- Pick a1, a2 with p0v a1 ≠ 0 and p1v a2 ≠ 0!
      have hp0_ne : ∃ a1 : Qubit, p0v a1 ≠ 0 := by
        by_contra h; push_neg at h
        simp [dotProduct, h] at hp0n
      have hp1_ne : ∃ a2 : Qubit, p1v a2 ≠ 0 := by
        by_contra h; push_neg at h
        simp [dotProduct, h] at hp1n
      obtain ⟨a1, ha1⟩ := hp0_ne
      obtain ⟨a2, ha2⟩ := hp1_ne
      have h0 := congrFun (congrFun hOut0 a1) a2
      rw [hOutEq a1 a2, Matrix.zero_apply] at h0
      have h1 : p0v a1 * star (p1v a2) ≠ 0 := mul_ne_zero ha1 (star_ne_zero.mpr ha2)
      have h2 : (p0v a1 * star (p1v a2)) *
          ((∑ a1' : Qubit, ∑ a2' : Qubit, star (h0v a1') * rA a1' a2' * h1v a2') * (V1ᴴ * V0) s2 s1) = 0 := by
        linear_combination h0
      exact (mul_eq_zero.mp h2).resolve_left h1
    have hV_ne0 : ∃ s1 s2 : B, (V1ᴴ * V0) s2 s1 ≠ 0 := by
      by_contra h; push_neg at h
      have hZero : V1ᴴ * V0 = 0 := by ext s2 s1; exact h s1 s2
      have h1 : (V1ᴴ * V0)ᴴ * (V1ᴴ * V0) = 1 := by
        have hV1R : V1 * V1ᴴ = 1 := mul_eq_one_comm.mp hV1U
        calc (V1ᴴ * V0)ᴴ * (V1ᴴ * V0) = V0ᴴ * (V1 * V1ᴴ) * V0 := by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hV1R, Matrix.mul_one, hV0U]
      rw [hZero, Matrix.mul_zero] at h1
      obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
      have hb := congrFun (congrFun h1 b₀) b₀
      simp at hb
    obtain ⟨s1, s2, hs12⟩ := hV_ne0
    have hInner0 : ∑ a1' : Qubit, ∑ a2' : Qubit, star (h0v a1') * rA a1' a2' * h1v a2' = 0 :=
      (mul_eq_zero.mp (hSc s1 s2)).resolve_right hs12
    rw [hh0eq, hh1eq]
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
    calc ∑ x : Qubit, (∑ y : Qubit, h0v i * star (h0v y) * rA y x) * (h1v x * star (h1v j))
        = h0v i * star (h1v j) * ∑ y : Qubit, ∑ x : Qubit, star (h0v y) * rA y x * h1v x := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
      _ = 0 := by rw [hInner0, mul_zero]
  -- Now Hu 1 0 * rA^2 * Hu 1 1 = 0 ⟹ Hu 1 0 commutes with rA^2 ⟹ Hu 1 0 ∈ {Q 0, Q 1}!
  have hCrossAdj : Hu 1 0 * rA * Hu 0 0 = 0 := by
    have h := congrArg Matrix.conjTranspose (hCross 0)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hHu 0 0).1.eq, (hHu 1 0).1.eq,
      hrA_pos.isHermitian.eq, Matrix.conjTranspose_zero] at h
    simpa only [Matrix.mul_assoc] using h
  have hSq0 : Hu 1 0 * (rA * rA) * Hu 1 1 = 0 := by
    calc Hu 1 0 * (rA * rA) * Hu 1 1
        = Hu 1 0 * rA * (Hu 0 0 + Hu 0 1) * rA * Hu 1 1 := by rw [hHu_sum 0, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Hu 1 0 * rA * Hu 0 0) * rA * Hu 1 1 + Hu 1 0 * rA * (Hu 0 1 * rA * Hu 1 1) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hCrossAdj, hCross 1, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  have hCommR2 : Hu 1 0 * (rA * rA) = (rA * rA) * Hu 1 0 := by
    have hH11 : Hu 1 1 = 1 - Hu 1 0 := eq_sub_of_add_eq' (hHu_sum 1)
    rw [hH11, Matrix.mul_sub, Matrix.mul_one] at hSq0
    have hEq1 : Hu 1 0 * (rA * rA) = Hu 1 0 * (rA * rA) * Hu 1 0 := sub_eq_zero.mp hSq0
    have hEq2 := congrArg Matrix.conjTranspose hEq1
    simp only [Matrix.conjTranspose_mul, (hHu 1 0).1.eq, hrA_pos.isHermitian.eq, Matrix.mul_assoc] at hEq2
    calc Hu 1 0 * (rA * rA) = Hu 1 0 * (rA * rA) * Hu 1 0 := hEq1
      _ = (rA * rA) * Hu 1 0 := by simpa only [Matrix.mul_assoc] using hEq2.symm
  have hrA_eq' : rA = (p0 : ℂ) • Q 0 + (p1 : ℂ) • Q 1 := hrA_eq
  have hrA2 : rA * rA = ((p0 * p0 : ℝ) : ℂ) • Q 0 + ((p1 * p1 : ℝ) : ℂ) • Q 1 := by
    rw [hrA_eq', Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      hQMul 0 0, hQMul 0 1, hQMul 1 0, hQMul 1 1]
    simp only [ite_true, show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, ite_false,
      smul_zero, add_zero, zero_add, smul_smul, Complex.ofReal_mul]; rfl
  have hp2_ne : p0 * p0 ≠ p1 * p1 := by
    intro heq; apply hp_ne
    have h : (p0 - p1) * (p0 + p1) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by linarith))
  rw [hrA2] at hCommR2
  have hH10_or := rank1_proj_comm_diag_distinct E (Hu 1 0) hE (p0 * p0) (p1 * p1) hp2_ne
    (hHu 1 0).1 (hHu 1 0).2.1 (hHu 1 0).2.2 hCommR2
  -- Deduce all four Hu c t from Hu 1 0!
  have hFromH10 : ∀ b : Qubit, Hu 1 0 = Q b →
      let a₀ : Qubit := if b = 0 then 1 else 0
      Hu 0 0 = Q a₀ ∧ Hu 1 1 = Q a₀ ∧ Hu 0 1 = Q b ∧ Hu 1 0 = Q b := by
    intro b hb a₀
    have ha0_sum : Q a₀ + Q b = 1 := by
      rcases qubit_eq_zero_or_one b with rfl | rfl
      · dsimp only [a₀]; rw [if_pos rfl, add_comm]; exact hQSum
      · dsimp only [a₀]; rw [if_neg (by decide)]; exact hQSum
    have hH11 : Hu 1 1 = Q a₀ := by
      have h1 : Hu 1 1 = 1 - Q b := by rw [← hb]; exact eq_sub_of_add_eq' (hHu_sum 1)
      rw [h1]; exact (eq_sub_of_add_eq ha0_sum).symm
    have hrAQ : ∀ d : Qubit, rA * Q d = ((if d = 0 then p0 else p1 : ℝ) : ℂ) • Q d := by
      intro d; rw [hrA_eq', Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hQMul, hQMul]
      rcases qubit_eq_zero_or_one d with rfl | rfl <;> simp [Q]
    have hH00 : Hu 0 0 = Q a₀ := by
      have h0 := hCross 0
      rw [hb, Matrix.mul_assoc, hrAQ b, Matrix.mul_smul] at h0
      have hp_ne0 : ((if b = 0 then p0 else p1 : ℝ) : ℂ) ≠ 0 := by
        rcases qubit_eq_zero_or_one b with rfl | rfl <;> simp [hp0.ne', hp1.ne']
      have hOrth : Hu 0 0 * Q b = 0 := (smul_eq_zero.mp h0).resolve_left hp_ne0
      have hComp : Matrix.trace ((1 - Q a₀) * Hu 0 0) = 0 := by
        have h1 : 1 - Q a₀ = Q b := (eq_sub_of_add_eq' ha0_sum).symm
        rw [h1, Matrix.trace_mul_comm, hOrth, Matrix.trace_zero]
      exact proj_eq_of_trace_complement_mul_eq_zero (Hu 0 0) (Q a₀)
        (hHu 0 0).1 (hHu 0 0).2.1 (hQH a₀) (by simpa using hQMul a₀ a₀) hComp
        ((hHu 0 0).2.2.trans (hQTr a₀).symm)
    have hH01 : Hu 0 1 = Q b := by
      have h1 : Hu 0 1 = 1 - Q a₀ := by rw [← hH00]; exact eq_sub_of_add_eq' (hHu_sum 0)
      rw [h1]; exact (eq_sub_of_add_eq' ha0_sum).symm
    exact ⟨hH00, hH11, hH01, hb⟩
  rcases hH10_or with h0 | h1
  · obtain ⟨k1, k2, k3, k4⟩ := hFromH10 0 h0
    exact ⟨1, k1, k2, k3, k4⟩
  · obtain ⟨k1, k2, k3, k4⟩ := hFromH10 1 h1
    exact ⟨0, k1, k2, k3, k4⟩

/-- **Faithful-Site Local Gate Dichotomy (`product_faithful_local_dichotomy`):**
On a product state `ω = rA ⊗ₖ rB` where `rA = p0 • Q 0 + p1 • Q 1` is faithful (`0 < p0, 0 < p1, p0 ≠ p1`),
every local-A gate `g` (`localLiftA g ∈ ctx.G`) is EITHER an exact physical-order transporter OR
a non-transporter that permutes `{Q 0 ⊗ 1, Q 1 ⊗ 1}`! -/
theorem product_faithful_local_dichotomy {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (rA rB : CMatrix Qubit Qubit)
    (E : CMatrix Qubit Qubit) (p0 p1 : ℝ)
    (hE : Eᴴ * E = 1 ∧ E * Eᴴ = 1) (hp0 : 0 < p0) (hp1 : 0 < p1) (hp_sum : p0 + p1 = 1)
    (hp_ne : p0 ≠ p1)
    (hrA_eq : rA = (p0 : ℂ) • (E * diagProj2 0 * Eᴴ) + (p1 : ℂ) • (E * diagProj2 1 * Eᴴ))
    (hrB : rB.PosSemidef) (hrB_tr : Matrix.trace rB = 1)
    (hProd : ctx.ω.matrix = rA ⊗ₖ rB)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) :
    (∃ π : Qubit → Qubit, Function.Bijective π ∧
      ∀ c : Qubit, g * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * gᴴ =
        (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) (π c)) ∨
    ((¬ ∃ π : Qubit → Qubit,
        ∀ c : Qubit, g * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * gᴴ =
          (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) (π c)) ∧
      ∃ π : Qubit → Qubit, Function.Bijective π ∧
        ∀ a : Qubit, g * ((E * diagProj2 a * Eᴴ) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * gᴴ =
          (E * diagProj2 (π a) * Eᴴ) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) := by
  let Q : Qubit → CMatrix Qubit Qubit := fun a => E * diagProj2 a * Eᴴ
  obtain ⟨hQH, hQPos, hQMul, hQTr, hQSum⟩ := basisProj_props E hE
  rcases faithful_gate_blocks ctx rA rB E p0 p1 hE hp0 hp1 hp_sum hrA_eq hrB hrB_tr hProd g hg with
    hTrans | ⟨P, hP_props, hP_sum, hP_blk⟩
  · exact Or.inl hTrans
  · right
    have hgU := localLiftA_unitary_of_mem_G ctx g hg
    have hgNotTrans : ¬ ∃ π : Qubit → Qubit,
        ∀ c : Qubit, g * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * gᴴ =
          (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) (π c) := by
      rintro ⟨π, hπ⟩
      let t' : Qubit := if π 0 = 0 then 1 else 0
      have ht'_ne : t' ≠ π 0 := by
        rcases qubit_eq_zero_or_one (π 0) with h0 | h1
        · simp [t', h0]
        · simp [t', h1]
      have h0 := hP_blk t' 0
      have hMul : ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t') * g *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) 0) * gᴴ *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t') = 0 := by
        calc (1 ⊗ₖ orderProj t') * g * (1 ⊗ₖ orderProj 0) * gᴴ * (1 ⊗ₖ orderProj t')
            = (1 ⊗ₖ orderProj t') * (g * (1 ⊗ₖ orderProj 0) * gᴴ) * (1 ⊗ₖ orderProj t') := by
                simp only [Matrix.mul_assoc]
          _ = (1 ⊗ₖ orderProj t') * (1 ⊗ₖ orderProj (π 0)) * (1 ⊗ₖ orderProj t') := by rw [hπ 0]
          _ = 0 := by rw [← Matrix.mul_kronecker_mul, orderProj_mul, if_neg ht'_ne, Matrix.kronecker_zero, Matrix.zero_mul]
      rw [hMul] at h0
      have hT := congrArg Matrix.trace h0
      rw [Matrix.trace_zero, trace_kronecker_eq, (hP_props t' 0).2.2, trace_orderProj_self, one_mul] at hT
      exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hT.symm
    have hgAdjG : localLiftA gᴴ ∈ ctx.G := by
      rw [← localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
    have hH_ex : ∃ H : Qubit → Qubit → CMatrix Qubit Qubit,
        (∀ c t, (H c t).IsHermitian ∧ H c t * H c t = H c t ∧ Matrix.trace (H c t) = 1) ∧
        (∀ c, H c 0 + H c 1 = 1) ∧
        (∀ c t, ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * gᴴ *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) * g *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) = H c t ⊗ₖ orderProj (B := B) c) := by
      rcases faithful_gate_blocks ctx rA rB E p0 p1 hE hp0 hp1 hp_sum hrA_eq hrB hrB_tr hProd gᴴ hgAdjG with
        ⟨π', hπ'_bij, hπ'⟩ | hH
      · exfalso; apply hgNotTrans
        have hSurj : ∀ d : Qubit, ∃ c : Qubit, π' c = d := hπ'_bij.2
        choose σ hσ using hSurj
        refine ⟨σ, fun c => ?_⟩
        calc g * (1 ⊗ₖ orderProj c) * gᴴ
            = g * (gᴴ * (1 ⊗ₖ orderProj (σ c)) * g) * gᴴ := by
                have h := hπ' (σ c); rw [Matrix.conjTranspose_conjTranspose, hσ c] at h; rw [← h]
          _ = (g * gᴴ) * (1 ⊗ₖ orderProj (σ c)) * (g * gᴴ) := by simp only [Matrix.mul_assoc]
          _ = (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) (σ c) := by rw [hgU.2, Matrix.one_mul, Matrix.mul_one]
      · simpa only [Matrix.conjTranspose_conjTranspose] using hH
    obtain ⟨H, hH_props, hH_sum, hH_blk⟩ := hH_ex
    obtain ⟨a₀, hH00, hH11, hH01, hH10⟩ :=
      faithful_blocks_to_eigen ctx rA rB E p0 p1 hE hp0 hp1 hp_sum hp_ne hrA_eq hrB hrB_tr hProd
        g P H hg hP_props hH_props hH_sum hP_blk hH_blk
    obtain ⟨b₀, hP00, hP11, hP01, hP10⟩ :=
      faithful_blocks_to_eigen ctx rA rB E p0 p1 hE hp0 hp1 hp_sum hp_ne hrA_eq hrB hrB_tr hProd
        gᴴ H P hgAdjG hH_props hP_props hP_sum
        (by simpa only [Matrix.conjTranspose_conjTranspose] using hH_blk)
        (by simpa only [Matrix.conjTranspose_conjTranspose] using hP_blk)
    -- Show g * (H c t ⊗ orderProj c) * gᴴ = P t c ⊗ orderProj t!
    have hMapBlk : ∀ c t : Qubit,
        g * (H c t ⊗ₖ orderProj (B := B) c) * gᴴ = P t c ⊗ₖ orderProj (B := B) t := by
      intro c t
      let t' : Qubit := if t = 0 then 1 else 0
      have ht'_ne : t' ≠ t := by rcases qubit_eq_zero_or_one t with rfl | rfl <;> simp [t']
      have hOPt_sum : orderProj (B := B) t + orderProj (B := B) t' = 1 := by
        rcases qubit_eq_zero_or_one t with rfl | rfl
        · dsimp only [t']; rw [if_pos rfl]; exact orderProj_add_sum
        · dsimp only [t']; rw [if_neg (by decide), add_comm]; exact orderProj_add_sum
      have hKillOff : ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t') * g *
          (H c t ⊗ₖ orderProj (B := B) c) = 0 := by
        apply eq_zero_of_trace_conjTranspose_mul_eq_zero
        have h1OP_H : ∀ d, ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) d).IsHermitian := fun d => by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (orderProj_herm d).eq]
        have hHH_k : (H c t ⊗ₖ orderProj (B := B) c).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, (hH_props c t).1.eq, (orderProj_herm c).eq]
        have hAbs : (H c t ⊗ₖ orderProj (B := B) c) * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) =
            H c t ⊗ₖ orderProj (B := B) c := by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, orderProj_mul, if_pos rfl]
        have hAbsL : ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * (H c t ⊗ₖ orderProj (B := B) c) =
            H c t ⊗ₖ orderProj (B := B) c := by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, orderProj_mul, if_pos rfl]
        let Pt' : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t'
        let Pc : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c
        let Hct : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := H c t ⊗ₖ orderProj (B := B) c
        have hPt'_H : Pt'ᴴ = Pt' := (h1OP_H t').eq
        have hPt'_2 : Pt' * Pt' = Pt' := by
          dsimp only [Pt']; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, orderProj_mul, if_pos rfl]
        have hHct_H : Hctᴴ = Hct := hHH_k.eq
        change Matrix.trace ((Pt' * g * Hct)ᴴ * (Pt' * g * Hct)) = 0
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hHct_H, hPt'_H]
        calc Matrix.trace ((Hct * (gᴴ * Pt')) * (Pt' * g * Hct))
            = Matrix.trace (((Hct * Pc) * (gᴴ * Pt')) * (Pt' * g * (Pc * Hct))) := by rw [hAbs, hAbsL]
          _ = Matrix.trace (Hct * (Pc * gᴴ * (Pt' * Pt') * g * Pc) * Hct) := by simp only [Matrix.mul_assoc]
          _ = Matrix.trace (Hct * (H c t' ⊗ₖ orderProj (B := B) c) * Hct) := by
                rw [hPt'_2, hH_blk c t']
          _ = 0 := by
                have hHt_orth : H c t * H c t' = 0 := by
                  have hS : H c t + H c t' = 1 := by
                    rcases qubit_eq_zero_or_one t with rfl | rfl
                    · dsimp only [t']; rw [if_pos rfl]; exact hH_sum c
                    · dsimp only [t']; rw [if_neg (by decide), add_comm]; exact hH_sum c
                  have hSub : H c t' = 1 - H c t := eq_sub_of_add_eq' hS
                  rw [hSub, Matrix.mul_sub, Matrix.mul_one, (hH_props c t).2.1, sub_self]
                dsimp only [Hct]
                rw [← Matrix.mul_kronecker_mul, hHt_orth, Matrix.zero_kronecker, Matrix.zero_mul, Matrix.trace_zero]
      have hG_eq : g * (H c t ⊗ₖ orderProj (B := B) c) =
          ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) * g * (H c t ⊗ₖ orderProj (B := B) c) := by
        have h1 : g * (H c t ⊗ₖ orderProj (B := B) c) =
            ((1 : CMatrix Qubit Qubit) ⊗ₖ (orderProj (B := B) t + orderProj (B := B) t')) * g *
              (H c t ⊗ₖ orderProj (B := B) c) := by
          rw [hOPt_sum, Matrix.one_kronecker_one, Matrix.one_mul]
        rw [h1, Matrix.kronecker_add, Matrix.add_mul, Matrix.add_mul, hKillOff, add_zero]
      have hRight : ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) * g * (H c t ⊗ₖ orderProj (B := B) c) =
          ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) * g * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) := by
        have hKillComp : ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) * g *
            (H c t' ⊗ₖ orderProj (B := B) c) = 0 := by
          apply eq_zero_of_trace_conjTranspose_mul_eq_zero
          let Pt : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t
          let Pc : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c
          let Hct' : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := H c t' ⊗ₖ orderProj (B := B) c
          have hPt_H : Ptᴴ = Pt := by
            dsimp only [Pt]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (orderProj_herm t).eq]
          have hPt_2 : Pt * Pt = Pt := by
            dsimp only [Pt]; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, orderProj_mul, if_pos rfl]
          have hHct'_H : Hct'ᴴ = Hct' := by
            dsimp only [Hct']; rw [Matrix.conjTranspose_kronecker, (hH_props c t').1.eq, (orderProj_herm c).eq]
          have hAbs : Hct' * Pc = Hct' := by
            dsimp only [Hct', Pc]; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, orderProj_mul, if_pos rfl]
          have hAbsL : Pc * Hct' = Hct' := by
            dsimp only [Hct', Pc]; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, orderProj_mul, if_pos rfl]
          change Matrix.trace ((Pt * g * Hct')ᴴ * (Pt * g * Hct')) = 0
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hHct'_H, hPt_H]
          calc Matrix.trace ((Hct' * (gᴴ * Pt)) * (Pt * g * Hct'))
              = Matrix.trace (((Hct' * Pc) * (gᴴ * Pt)) * (Pt * g * (Pc * Hct'))) := by rw [hAbs, hAbsL]
            _ = Matrix.trace (Hct' * (Pc * gᴴ * (Pt * Pt) * g * Pc) * Hct') := by simp only [Matrix.mul_assoc]
            _ = Matrix.trace (Hct' * (H c t ⊗ₖ orderProj (B := B) c) * Hct') := by
                  rw [hPt_2, hH_blk c t]
            _ = 0 := by
                  have hHt_orth : H c t' * H c t = 0 := by
                    have hS : H c t' + H c t = 1 := by
                      rcases qubit_eq_zero_or_one t with rfl | rfl
                      · dsimp only [t']; rw [if_pos rfl, add_comm]; exact hH_sum c
                      · dsimp only [t']; rw [if_neg (by decide)]; exact hH_sum c
                    have hSub : H c t = 1 - H c t' := eq_sub_of_add_eq' hS
                    rw [hSub, Matrix.mul_sub, Matrix.mul_one, (hH_props c t').2.1, sub_self]
                  dsimp only [Hct']
                  rw [← Matrix.mul_kronecker_mul, hHt_orth, Matrix.zero_kronecker, Matrix.zero_mul, Matrix.trace_zero]
        have hSumH : H c t + H c t' = 1 := by
          rcases qubit_eq_zero_or_one t with rfl | rfl
          · dsimp only [t']; rw [if_pos rfl]; exact hH_sum c
          · dsimp only [t']; rw [if_neg (by decide), add_comm]; exact hH_sum c
        calc (1 ⊗ₖ orderProj t) * g * (H c t ⊗ₖ orderProj c)
            = (1 ⊗ₖ orderProj t) * g * (H c t ⊗ₖ orderProj c) +
                (1 ⊗ₖ orderProj t) * g * (H c t' ⊗ₖ orderProj c) := by rw [hKillComp, add_zero]
          _ = (1 ⊗ₖ orderProj t) * g * ((H c t + H c t') ⊗ₖ orderProj c) := by
                rw [Matrix.add_kronecker, Matrix.mul_add]
          _ = (1 ⊗ₖ orderProj t) * g * (1 ⊗ₖ orderProj c) := by rw [hSumH]
      have hG_eq' : g * (H c t ⊗ₖ orderProj (B := B) c) =
          ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t) * g * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) :=
        hG_eq.trans hRight
      let Pt : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) t
      let Pc : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c
      let Hct : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := H c t ⊗ₖ orderProj (B := B) c
      have hPt_H : Ptᴴ = Pt := by
        dsimp only [Pt]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (orderProj_herm t).eq]
      have hPc_H : Pcᴴ = Pc := by
        dsimp only [Pc]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (orderProj_herm c).eq]
      have hPc_2 : Pc * Pc = Pc := by
        dsimp only [Pc]; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, orderProj_mul, if_pos rfl]
      have hHct_H : Hctᴴ = Hct := by
        dsimp only [Hct]; rw [Matrix.conjTranspose_kronecker, (hH_props c t).1.eq, (orderProj_herm c).eq]
      have hHct_2 : Hct * Hct = Hct := by
        dsimp only [Hct]; rw [← Matrix.mul_kronecker_mul, (hH_props c t).2.1, orderProj_mul, if_pos rfl]
      change g * Hct * gᴴ = P t c ⊗ₖ orderProj (B := B) t
      calc g * Hct * gᴴ
          = (g * Hct) * (g * Hct)ᴴ := by
              rw [Matrix.conjTranspose_mul, hHct_H]
              calc g * Hct * gᴴ = g * (Hct * Hct) * gᴴ := by rw [hHct_2]
                _ = (g * Hct) * (Hct * gᴴ) := by simp only [Matrix.mul_assoc]
        _ = (Pt * g * Pc) * (Pt * g * Pc)ᴴ := by rw [hG_eq']
        _ = Pt * g * Pc * gᴴ * Pt := by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPt_H, hPc_H]
              calc (Pt * g * Pc) * (Pc * (gᴴ * Pt))
                  = Pt * g * (Pc * Pc) * gᴴ * Pt := by simp only [Matrix.mul_assoc]
                _ = Pt * g * Pc * gᴴ * Pt := by rw [hPc_2]
        _ = P t c ⊗ₖ orderProj (B := B) t := hP_blk t c
    -- Sum (c, t) = (0, 0) and (1, 1) to get g (Q a₀ ⊗ 1) gᴴ = Q b₀ ⊗ 1!
    have hMap_a0 : g * (Q a₀ ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * gᴴ =
        Q b₀ ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)) := by
      calc g * (Q a₀ ⊗ₖ 1) * gᴴ
          = g * (Q a₀ ⊗ₖ (orderProj (B := B) 0 + orderProj (B := B) 1)) * gᴴ := by rw [orderProj_add_sum]
        _ = g * (H 0 0 ⊗ₖ orderProj 0) * gᴴ + g * (H 1 1 ⊗ₖ orderProj 1) * gᴴ := by
              rw [Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul, hH00, hH11]
        _ = P 0 0 ⊗ₖ orderProj 0 + P 1 1 ⊗ₖ orderProj 1 := by rw [hMapBlk 0 0, hMapBlk 1 1]
        _ = Q b₀ ⊗ₖ 1 := by rw [hP00, hP11, ← Matrix.kronecker_add, orderProj_add_sum]
    let π : Qubit → Qubit := fun a => if a = a₀ then b₀ else (if b₀ = 0 then 1 else 0)
    have hπ_bij : Function.Bijective π := by
      apply Finite.injective_iff_bijective.mp
      intro x y heq
      rcases qubit_eq_zero_or_one a₀ with rfl | rfl <;>
      rcases qubit_eq_zero_or_one b₀ with rfl | rfl <;>
      rcases qubit_eq_zero_or_one x with rfl | rfl <;>
      rcases qubit_eq_zero_or_one y with rfl | rfl <;> simp [π] at heq ⊢
    refine ⟨hgNotTrans, π, hπ_bij, fun a => ?_⟩
    by_cases ha : a = a₀
    · subst ha; simp only [π, ite_true]; exact hMap_a0
    · simp only [π, ha, ite_false]
      have hIn : Q a ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)) =
          1 - (Q a₀ ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) := by
        have hS : Q a₀ + Q a = 1 := by
          rcases qubit_eq_zero_or_one a₀ with rfl | rfl <;>
          rcases qubit_eq_zero_or_one a with rfl | rfl
          · exact (ha rfl).elim
          · exact hQSum
          · rw [add_comm]; exact hQSum
          · exact (ha rfl).elim
        apply eq_sub_of_add_eq'; rw [← Matrix.add_kronecker, hS, Matrix.one_kronecker_one]
      have hOut : Q (if b₀ = 0 then 1 else 0) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)) =
          1 - (Q b₀ ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) := by
        have hS : Q b₀ + Q (if b₀ = 0 then 1 else 0) = 1 := by
          rcases qubit_eq_zero_or_one b₀ with rfl | rfl
          · rw [if_pos rfl]; exact hQSum
          · rw [if_neg (by decide), add_comm]; exact hQSum
        apply eq_sub_of_add_eq'; rw [← Matrix.add_kronecker, hS, Matrix.one_kronecker_one]
      change g * (Q a ⊗ₖ 1) * gᴴ = Q (if b₀ = 0 then 1 else 0) ⊗ₖ 1
      rw [hIn, hOut, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hgU.2, hMap_a0]

/-- **Unified Product-State Site Classification (`qft_product_site_classification`):**
On ANY product state `ω = rA ⊗ₖ rB`, site A satisfies `SiteTrans ctx ∨ SiteGlobalDiag ctx rA ∨ SitePureBlockPerm ctx rA`. -/
theorem qft_product_site_classification {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (rA rB : CMatrix Qubit Qubit)
    (hrA : rA.PosSemidef) (hrB : rB.PosSemidef)
    (hrA_tr : Matrix.trace rA = 1) (hrB_tr : Matrix.trace rB = 1)
    (hProd : ctx.ω.matrix = rA ⊗ₖ rB) :
    SiteTrans ctx ∨ SiteGlobalDiag ctx rA ∨ SitePureBlockPerm ctx rA := by
  obtain ⟨E, p0, p1, hE1, hE2, hp0, hp1, hrA_diag⟩ := exists_orthonormal_eigenbasis_psd_qubit rA hrA
  have hB := basisProj_props E ⟨hE1, hE2⟩
  have hp_sum : p0 + p1 = 1 := by
    have hT := hrA_tr
    rw [hrA_diag, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hB.2.2.2.1 0, hB.2.2.2.1 1,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add] at hT
    exact Complex.ofReal_injective (by simpa using hT)
  have hp_ne : p0 ≠ p1 := by
    intro heq; subst heq
    have hrA_sc : rA = (p0 : ℂ) • (1 : CMatrix Qubit Qubit) := by
      rw [hrA_diag, ← smul_add, hB.2.2.2.2]
    have hω_sc : ctx.ω.matrix = (1 : CMatrix Qubit Qubit) ⊗ₖ ((p0 : ℂ) • rB) := by
      rw [hProd, hrA_sc, Matrix.smul_kronecker, ← Matrix.kronecker_smul]
    exact toPlus_not_scalar_left ctx ((p0 : ℂ) • rB) (by simpa only [Complex.real_smul] using hrB.smul hp0) hω_sc
  by_cases hp1_0 : p1 = 0
  · have hp0_1 : p0 = 1 := by linarith
    have hrA_pure : rA = E * diagProj2 0 * Eᴴ := by rw [hrA_diag, hp0_1, hp1_0]; simp
    exact pure_site_classification ctx rA rB E ⟨hE1, hE2⟩ hrA_pure hrB hrB_tr hProd
  · by_cases hp0_0 : p0 = 0
    · have hp1_1 : p1 = 1 := by linarith
      -- Swap columns of E via X = [[0,1],[1,0]] so rA = E' * diagProj2 0 * E'ᴴ!
      let X : CMatrix Qubit Qubit := Matrix.of fun i j => if i = j then 0 else 1
      have hX2 : X * X = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]
      have hXH : Xᴴ = X := by ext i j; fin_cases i <;> fin_cases j <;> simp [X]
      let E' : CMatrix Qubit Qubit := E * X
      have hE' : E'ᴴ * E' = 1 ∧ E' * E'ᴴ = 1 := by
        constructor
        · dsimp only [E']; rw [Matrix.conjTranspose_mul, hXH]
          calc X * Eᴴ * (E * X) = X * (Eᴴ * E) * X := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hE1, Matrix.mul_one, hX2]
        · dsimp only [E']; rw [Matrix.conjTranspose_mul, hXH]
          calc E * X * (X * Eᴴ) = E * (X * X) * Eᴴ := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hX2, Matrix.mul_one, hE2]
      have hrA_pure : rA = E' * diagProj2 0 * E'ᴴ := by
        have hXD : X * diagProj2 0 * X = diagProj2 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [X, diagProj2, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hrA_diag, hp0_0, hp1_1]; simp only [Complex.ofReal_zero, zero_smul, zero_add,
          Complex.ofReal_one, one_smul, E', Matrix.conjTranspose_mul, hXH]
        calc E * diagProj2 1 * Eᴴ = E * (X * diagProj2 0 * X) * Eᴴ := by rw [hXD]
          _ = E * X * diagProj2 0 * (X * Eᴴ) := by simp only [Matrix.mul_assoc]
      exact pure_site_classification ctx rA rB E' hE' hrA_pure hrB hrB_tr hProd
    · -- Faithful: 0 < p0, 0 < p1, p0 ≠ p1!
      have hp0_pos : 0 < p0 := lt_of_le_of_ne hp0 (Ne.symm hp0_0)
      have hp1_pos : 0 < p1 := lt_of_le_of_ne hp1 (Ne.symm hp1_0)
      by_cases hAllTrans : SiteTrans ctx
      · exact Or.inl hAllTrans
      · -- Some transfer T ∈ G_A exists ⟹ EVERY gate in G_A permutes {Q 0 ⊗ 1, Q 1 ⊗ 1} ⟹ SiteGlobalDiag!
        right; left
        refine ⟨E, p0, p1, ⟨hE1, hE2⟩, hp0, hp1, hrA_diag, ?_⟩
        simp only [SiteTrans, not_forall] at hAllTrans
        obtain ⟨T, hTG, hTnotTrans⟩ := hAllTrans
        have hT_dich := product_faithful_local_dichotomy ctx rA rB E p0 p1 ⟨hE1, hE2⟩
          hp0_pos hp1_pos hp_sum hp_ne hrA_diag hrB hrB_tr hProd T hTG
        have hT_tr : (¬ ∃ π : Qubit → Qubit,
            ∀ c : Qubit, T * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * Tᴴ =
              (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) (π c)) ∧
            ∃ πT : Qubit → Qubit, Function.Bijective πT ∧
              ∀ a : Qubit, T * ((E * diagProj2 a * Eᴴ) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * Tᴴ =
                (E * diagProj2 (πT a) * Eᴴ) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)) :=
          hT_dich.resolve_left hTnotTrans
        obtain ⟨hTnot, πT, hπT_bij, hT_perm⟩ := hT_tr
        have hTU := localLiftA_unitary_of_mem_G ctx T hTG
        intro g hgG
        rcases product_faithful_local_dichotomy ctx rA rB E p0 p1 ⟨hE1, hE2⟩
            hp0_pos hp1_pos hp_sum hp_ne hrA_diag hrB hrB_tr hProd g hgG with
          ⟨πg, hπg_bij, hTrans_g⟩ | ⟨_, hPerm_g⟩
        · -- g is a transporter ⟹ T * g is NOT a transporter ⟹ T * g permutes {Q 0 ⊗ 1, Q 1 ⊗ 1}!
          have hTgG : localLiftA (T * g) ∈ ctx.G := by
            rw [← localLiftA_mul]; exact ctx.hG_mul _ hTG _ hgG
          have hTg_not : ¬ ∃ π : Qubit → Qubit, Function.Bijective π ∧
              ∀ c : Qubit, (T * g) * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * (T * g)ᴴ =
                (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) (π c) := by
            rintro ⟨π, _, hπ⟩
            apply hTnot
            choose σ hσ using hπg_bij.2
            refine ⟨fun c => π (σ c), fun c => ?_⟩
            have h := hπ (σ c)
            rw [Matrix.conjTranspose_mul] at h
            calc T * (1 ⊗ₖ orderProj c) * Tᴴ
                = T * (g * (1 ⊗ₖ orderProj (σ c)) * gᴴ) * Tᴴ := by rw [hTrans_g (σ c), hσ c]
              _ = (T * g) * (1 ⊗ₖ orderProj (σ c)) * (gᴴ * Tᴴ) := by simp only [Matrix.mul_assoc]
              _ = (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) (π (σ c)) := h
          have hTg_dich := product_faithful_local_dichotomy ctx rA rB E p0 p1 ⟨hE1, hE2⟩
            hp0_pos hp1_pos hp_sum hp_ne hrA_diag hrB hrB_tr hProd (T * g) hTgG
          obtain ⟨_, πTg, hπTg_bij, hTg_perm⟩ := hTg_dich.resolve_left hTg_not
          -- Conjugate by Tᴴ: g = Tᴴ * (T * g) permutes {Q 0 ⊗ 1, Q 1 ⊗ 1} via πT⁻¹ ∘ πTg!
          choose σT hσT using hπT_bij.2
          have hσT_bij : Function.Bijective σT := by
            apply Finite.injective_iff_bijective.mp
            intro x y hxy; rw [← hσT x, ← hσT y, hxy]
          refine ⟨fun a => σT (πTg a), hσT_bij.comp hπTg_bij, fun a => ?_⟩
          calc g * ((E * diagProj2 a * Eᴴ) ⊗ₖ 1) * gᴴ
              = Tᴴ * ((T * g) * ((E * diagProj2 a * Eᴴ) ⊗ₖ 1) * (T * g)ᴴ) * T := by
                  rw [Matrix.conjTranspose_mul]
                  calc g * ((E * diagProj2 a * Eᴴ) ⊗ₖ 1) * gᴴ
                      = (Tᴴ * T) * g * ((E * diagProj2 a * Eᴴ) ⊗ₖ 1) * gᴴ * (Tᴴ * T) := by
                          rw [hTU.1, Matrix.one_mul, Matrix.mul_one]
                    _ = _ := by simp only [Matrix.mul_assoc]
            _ = Tᴴ * ((E * diagProj2 (πTg a) * Eᴴ) ⊗ₖ 1) * T := by rw [hTg_perm a]
            _ = Tᴴ * (T * ((E * diagProj2 (σT (πTg a)) * Eᴴ) ⊗ₖ 1) * Tᴴ) * T := by
                  rw [hT_perm (σT (πTg a)), hσT (πTg a)]
            _ = (E * diagProj2 (σT (πTg a)) * Eᴴ) ⊗ₖ 1 := by
                  calc Tᴴ * (T * ((E * diagProj2 (σT (πTg a)) * Eᴴ) ⊗ₖ 1) * Tᴴ) * T
                      = (Tᴴ * T) * ((E * diagProj2 (σT (πTg a)) * Eᴴ) ⊗ₖ 1) * (Tᴴ * T) := by
                          simp only [Matrix.mul_assoc]
                    _ = _ := by rw [hTU.1, Matrix.one_mul, Matrix.mul_one]
        · exact hPerm_g

/-- Helper: if a PSD matrix `R` on `Path = Qubit × Qubit` is supported on `Q a ⊗ₖ 1_B`
(i.e. `(Q a ⊗ₖ 1) * R * (Q a ⊗ₖ 1) = R`, where `Q a = E * diagProj2 a * Eᴴ` is rank-1),
then `IsPSDProductSum R`! -/
theorem isPSDProductSum_of_left_proj_support (R : CMatrix Path Path) (hR : R.PosSemidef)
    (E : CMatrix Qubit Qubit) (hE : Eᴴ * E = 1 ∧ E * Eᴴ = 1) (a : Qubit)
    (hSupp : ((E * diagProj2 a * Eᴴ) ⊗ₖ (1 : CMatrix Qubit Qubit)) * R *
      ((E * diagProj2 a * Eᴴ) ⊗ₖ (1 : CMatrix Qubit Qubit)) = R) :
    IsPSDProductSum R := by
  let Q := E * diagProj2 a * Eᴴ
  have hB := basisProj_props E hE
  obtain ⟨u, hun, huEq⟩ := rank1_proj_eq_vecMulVec Q (hB.1 a) (by simpa using hB.2.2.1 a a) (hB.2.2.2.1 a)
  let σB : CMatrix Qubit Qubit := Matrix.of fun b1 b2 =>
    ∑ a1 : Qubit, ∑ a2 : Qubit, star (u a1) * R (a1, b1) (a2, b2) * u a2
  have hσB_pos : σB.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext b1 b2
      simp only [σB, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul, star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
      have hh := congrFun (congrFun hR.isHermitian.eq (a1, b1)) (a2, b2)
      simp only [Matrix.conjTranspose_apply] at hh
      rw [← hh]; ring
    · intro v
      let w : Path → ℂ := fun p => u p.1 * v p.2
      have hnn := hR.dotProduct_mulVec_nonneg w
      have hEq : star v ⬝ᵥ σB.mulVec v = star w ⬝ᵥ R.mulVec w := by
        simp only [σB, w, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_mul,
          Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
        calc ∑ b1 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ a2 : Qubit,
              star (v b1) * (star (u a1) * R (a1, b1) (a2, b2) * u a2 * v b2)
            = ∑ b1 : Qubit, ∑ a1 : Qubit, ∑ b2 : Qubit, ∑ a2 : Qubit,
                star (v b1) * (star (u a1) * R (a1, b1) (a2, b2) * u a2 * v b2) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a1 : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit, ∑ a2 : Qubit,
                star (v b1) * (star (u a1) * R (a1, b1) (a2, b2) * u a2 * v b2) :=
              Finset.sum_comm
          _ = ∑ a1 : Qubit, ∑ b1 : Qubit, ∑ a2 : Qubit, ∑ b2 : Qubit,
                star (v b1) * (star (u a1) * R (a1, b1) (a2, b2) * u a2 * v b2) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ =>
              Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => by ring
      rwa [hEq]
  have hReq : R = Q ⊗ₖ σB := by
    rw [← hSupp]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Q, σB, huEq, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type]
    have h1 : ∀ a2' : Qubit,
        ∑ b2' : Qubit,
          (∑ a1' : Qubit, ∑ b1' : Qubit,
            u a1 * star (u a1') * (if b1 = b1' then (1 : ℂ) else 0) * R (a1', b1') (a2', b2')) *
          (u a2' * star (u a2) * (if b2' = b2 then (1 : ℂ) else 0)) =
        (∑ a1' : Qubit, u a1 * star (u a1') * R (a1', b1) (a2', b2)) * (u a2' * star (u a2)) := by
      intro a2'
      rw [Finset.sum_eq_single b2]
      · simp only [ite_true, mul_one]
        congr 1
        refine Finset.sum_congr rfl fun a1' _ => ?_
        rw [Finset.sum_eq_single b1]
        · simp
        · intro b1' _ hb1'; simp [Ne.symm hb1']
        · intro h; exact (h (Finset.mem_univ b1)).elim
      · intro b2' _ hb2'; simp [hb2']
      · intro h; exact (h (Finset.mem_univ b2)).elim
    simp_rw [h1, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a1' _ => Finset.sum_congr rfl fun a2' _ => by ring
  rw [hReq]
  exact isPSDProductSum_single (hB.2.1 a) hσB_pos

/-- Helper: `partialTraceRight` preserves positive semidefiniteness. -/
theorem partialTraceRight_posSemidef {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {M : CMatrix (α × β) (α × β)} (hM : M.PosSemidef) :
    (partialTraceRight M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext p q
    simp only [partialTraceRight, Matrix.conjTranspose_apply, star_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hh := congrFun (congrFun hM.isHermitian.eq (p, m)) (q, m)
    simpa only [Matrix.conjTranspose_apply] using hh
  · intro v
    have hSum : star v ⬝ᵥ (partialTraceRight M).mulVec v =
        ∑ m : β, star (fun x : α × β => if x.2 = m then v x.1 else 0) ⬝ᵥ
          M.mulVec (fun x : α × β => if x.2 = m then v x.1 else 0) := by
      simp only [partialTraceRight, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      trans ∑ m : β, ∑ p : α, ∑ q : α, star (v p) * (M (p, m) (q, m) * v q)
      · trans ∑ p : α, ∑ m : β, ∑ q : α, star (v p) * (M (p, m) (q, m) * v q)
        · refine Finset.sum_congr rfl fun p _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [Fintype.sum_prod_type (f := fun x : α × β => _)]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single m]
        · simp only [ite_true]
          rw [Fintype.sum_prod_type (f := fun x : α × β => _)]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_eq_single m]
          · simp
          · intro m' _ hm'; simp [hm']
          · intro h; exact (h (Finset.mem_univ m)).elim
        · intro m' _ hm'; simp [hm']
        · intro h; exact (h (Finset.mem_univ m)).elim
    rw [hSum]
    exact Finset.sum_nonneg fun m _ => hM.dotProduct_mulVec_nonneg _

/-- Helper: `localLiftB h` commutes with `(P ⊗ₖ 1_B) ⊗ₖ 1_M`. -/
private theorem localLiftB_comm_left_proj {M : Type*} [Fintype M] [DecidableEq M]
    (h : CMatrix (Qubit × M) (Qubit × M)) (P : CMatrix Qubit Qubit) :
    localLiftB h * ((P ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M)) =
    ((P ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M)) * localLiftB h := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type (f := fun x : Path × M => _),
      Fintype.sum_prod_type (f := fun x : Path × M => _)]
  rw [Fintype.sum_prod_type (f := fun p : Path => _),
      Fintype.sum_prod_type (f := fun p : Path => _)]
  rw [Finset.sum_eq_single a1]
  · rw [Finset.sum_eq_single b2]
    · rw [Finset.sum_eq_single m2]
      · simp only [ite_true, mul_one]
        rw [Finset.sum_eq_single a2]
        · rw [Finset.sum_eq_single b1]
          · rw [Finset.sum_eq_single m1]
            · simp [mul_comm]
            · intro m' _ hm'; simp [Ne.symm hm']
            · intro hh; exact (hh (Finset.mem_univ m1)).elim
          · intro b' _ hb'; apply Finset.sum_eq_zero; intro m' _; simp [Ne.symm hb']
          · intro hh; exact (hh (Finset.mem_univ b1)).elim
        · intro a' _ ha'; apply Finset.sum_eq_zero; intro b' _; apply Finset.sum_eq_zero; intro m' _; simp [ha']
        · intro hh; exact (hh (Finset.mem_univ a2)).elim
      · intro m' _ hm'; simp [hm']
      · intro hh; exact (hh (Finset.mem_univ m2)).elim
    · intro b' _ hb'; apply Finset.sum_eq_zero; intro m' _; simp [hb']
    · intro hh; exact (hh (Finset.mem_univ b2)).elim
  · intro a' _ ha'; apply Finset.sum_eq_zero; intro b' _; apply Finset.sum_eq_zero; intro m' _; simp [Ne.symm ha']
  · intro hh; exact (hh (Finset.mem_univ a1)).elim

/-- Helper: pull `(P ⊗ₖ 1_M)` through `partialTraceRight`. -/
private theorem partialTraceRight_conj_proj_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (P : CMatrix α α) (M : CMatrix (α × β) (α × β)) :
    partialTraceRight ((P ⊗ₖ (1 : CMatrix β β)) * M * (P ⊗ₖ (1 : CMatrix β β))) =
    P * partialTraceRight M * P := by
  ext p q
  simp only [partialTraceRight, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hIn : ∀ m : β,
      (∑ x : α × β,
        (∑ y : α × β, P p y.1 * (if m = y.2 then (1 : ℂ) else 0) * M y x) *
        (P x.1 q * (if x.2 = m then (1 : ℂ) else 0))) =
      ∑ r : α, (∑ s : α, P p s * M (s, m) (r, m)) * P r q := by
    intro m
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single m]
    · simp only [ite_true, mul_one]; congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single m]
      · simp
      · intro m1 _ hm1; simp [Ne.symm hm1]
      · intro h; exact (h (Finset.mem_univ m)).elim
    · intro m2 _ hm2; simp [hm2]
    · intro h; exact (h (Finset.mem_univ m)).elim
  simp_rw [hIn]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Helper: if `SiteGlobalDiag ctx rA` holds on a product state `ω = rA ⊗ₖ rB`, then EVERY local
word in `ctx.G` produces a separable (`IsPSDProductSum`) terminal AB marginal on EVERY PSD `ρM`! -/
theorem product_global_diag_separable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (rA rB : CMatrix Qubit Qubit)
    (hrB : rB.PosSemidef) (hProd : ctx.ω.matrix = rA ⊗ₖ rB)
    (hDiag : SiteGlobalDiag ctx rA)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    IsPSDProductSum (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ)) := by
  obtain ⟨E, p0, p1, hE, hp0, hp1, hrA_eq, hPermA⟩ := hDiag
  let Q : Qubit → CMatrix Qubit Qubit := fun a => E * diagProj2 a * Eᴴ
  have hB := basisProj_props E hE
  -- Every local letter in word permutes {Q a ⊗ 1_B ⊗ 1_M | a ∈ Qubit}!
  have hWordPerm : ∀ ws : List (LocalLetter B), (∀ l ∈ ws, l.toMatrix ∈ ctx.G) →
      ∃ π : Qubit → Qubit, Function.Bijective π ∧
      ∀ a : Qubit, localCircuit ws * ((Q a ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) *
        (localCircuit ws)ᴴ = (Q (π a) ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)) := by
    intro ws hws
    induction ws with
    | nil => exact ⟨id, Function.bijective_id, fun a => by simp [localCircuit]⟩
    | cons l s ih =>
      obtain ⟨πs, hπs_bij, hπs⟩ := ih (fun x hx => hws x (List.mem_cons_of_mem l hx))
      have hlG := hws l (List.mem_cons_self ..)
      have hlPerm : ∃ πl : Qubit → Qubit, Function.Bijective πl ∧
          ∀ a : Qubit, l.toMatrix * ((Q a ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) *
            (l.toMatrix)ᴴ = (Q (πl a) ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)) := by
        cases l with
        | siteA g =>
          obtain ⟨πl, hπl_bij, hπl⟩ := hPermA g hlG
          refine ⟨πl, hπl_bij, fun a => ?_⟩
          have hLift : ∀ R : CMatrix Qubit Qubit,
              localLiftA (R ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
                (R ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)) := by
            intro R; ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
            simp only [localLiftA_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
            by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;> simp [hb, hm]
          change localLiftA g * ((Q a ⊗ₖ 1) ⊗ₖ 1) * (localLiftA g)ᴴ = (Q (πl a) ⊗ₖ 1) ⊗ₖ 1
          rw [← hLift (Q a), ← hLift (Q (πl a)), localLiftA_conjTranspose, localLiftA_mul, localLiftA_mul, hπl a]
        | siteB h =>
          have hU := LocalLetter.isUnitary_of_mem_G ctx (.siteB h) hlG
          refine ⟨id, Function.bijective_id, fun a => ?_⟩
          change localLiftB h * ((Q a ⊗ₖ 1) ⊗ₖ 1) * (localLiftB h)ᴴ = (Q a ⊗ₖ 1) ⊗ₖ 1
          rw [localLiftB_comm_left_proj h (Q a), Matrix.mul_assoc, localLiftB_conjTranspose,
            localLiftB_mul, hU.2, localLiftB_one, Matrix.mul_one]
      obtain ⟨πl, hπl_bij, hπl⟩ := hlPerm
      refine ⟨πs ∘ πl, hπs_bij.comp hπl_bij, fun a => ?_⟩
      simp only [localCircuit, Matrix.conjTranspose_mul, Function.comp_apply]
      calc localCircuit s * l.toMatrix * ((Q a ⊗ₖ 1) ⊗ₖ 1) * (l.toMatrixᴴ * (localCircuit s)ᴴ)
          = localCircuit s * (l.toMatrix * ((Q a ⊗ₖ 1) ⊗ₖ 1) * l.toMatrixᴴ) * (localCircuit s)ᴴ := by
              simp only [Matrix.mul_assoc]
        _ = localCircuit s * ((Q (πl a) ⊗ₖ 1) ⊗ₖ 1) * (localCircuit s)ᴴ := by rw [hπl a]
        _ = (Q (πs (πl a)) ⊗ₖ 1) ⊗ₖ 1 := hπs (πl a)
  obtain ⟨π, _, hπ⟩ := hWordPerm word hMem
  have hDecomp : partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ) =
      partialTraceRight (localCircuit word * ((((p0 : ℂ) • Q 0) ⊗ₖ rB) ⊗ₖ ρM) * (localCircuit word)ᴴ) +
      partialTraceRight (localCircuit word * ((((p1 : ℂ) • Q 1) ⊗ₖ rB) ⊗ₖ ρM) * (localCircuit word)ᴴ) := by
    have h1 : ctx.ω.matrix ⊗ₖ ρM = (((p0 : ℂ) • Q 0) ⊗ₖ rB) ⊗ₖ ρM + (((p1 : ℂ) • Q 1) ⊗ₖ rB) ⊗ₖ ρM := by
      rw [hProd, hrA_eq, Matrix.add_kronecker, Matrix.add_kronecker]
    rw [h1, Matrix.mul_add, Matrix.add_mul]
    ext p q; simp [partialTraceRight, Finset.sum_add_distrib]
  rw [hDecomp]
  have hTerm : ∀ (a : Qubit) (pa : ℝ), 0 ≤ pa →
      IsPSDProductSum (partialTraceRight (localCircuit word * ((((pa : ℂ) • Q a) ⊗ₖ rB) ⊗ₖ ρM) * (localCircuit word)ᴴ)) := by
    intro a pa hpa
    let ρin := (((pa : ℂ) • Q a) ⊗ₖ rB) ⊗ₖ ρM
    have hρin_pos : ρin.PosSemidef := by
      have hQpa : ((pa : ℂ) • Q a).PosSemidef := by simpa only [Complex.real_smul] using (hB.2.1 a).smul hpa
      exact (hQpa.kronecker hrB).kronecker hρM
    let W := localCircuit word
    have hWU : Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
      have hWmem : ∀ ws : List (LocalLetter B), (∀ l ∈ ws, l.toMatrix ∈ ctx.G) → localCircuit ws ∈ ctx.G := by
        intro ws hws
        induction ws with
        | nil => exact ctx.hG_one
        | cons l s ih => exact ctx.hG_mul _ (ih (fun x hx => hws x (List.mem_cons_of_mem l hx))) _ (hws l (List.mem_cons_self ..))
      exact ctx.hG_unit W (hWmem word hMem)
    let R := partialTraceRight (W * ρin * Wᴴ)
    have hR_pos : R.PosSemidef := partialTraceRight_posSemidef (hρin_pos.mul_mul_conjTranspose_same W)
    have hSuppW : ((Q (π a) ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) *
        (W * ρin * Wᴴ) *
        ((Q (π a) ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) = W * ρin * Wᴴ := by
      have hPin : ((Q a ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * ρin *
          ((Q a ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) = ρin := by
        dsimp only [ρin]
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_smul, Matrix.smul_mul, show Q a * Q a = Q a by simpa using hB.2.2.1 a a,
          show Q a * Q a = Q a by simpa using hB.2.2.1 a a]
      rw [← hπ a]
      calc (W * ((Q a ⊗ₖ 1) ⊗ₖ 1) * Wᴴ) * (W * ρin * Wᴴ) * (W * ((Q a ⊗ₖ 1) ⊗ₖ 1) * Wᴴ)
          = W * ((Q a ⊗ₖ 1) ⊗ₖ 1) * (Wᴴ * W) * ρin * (Wᴴ * W) * ((Q a ⊗ₖ 1) ⊗ₖ 1) * Wᴴ := by
              simp only [Matrix.mul_assoc]
        _ = W * (((Q a ⊗ₖ 1) ⊗ₖ 1) * ρin * ((Q a ⊗ₖ 1) ⊗ₖ 1)) * Wᴴ := by
              rw [hWU.1, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = W * ρin * Wᴴ := by rw [hPin]
    have hSuppR : (Q (π a) ⊗ₖ (1 : CMatrix Qubit Qubit)) * R * (Q (π a) ⊗ₖ (1 : CMatrix Qubit Qubit)) = R := by
      dsimp only [R]; rw [← partialTraceRight_conj_proj_one, hSuppW]
    exact isPSDProductSum_of_left_proj_support R hR_pos E hE (π a) hSuppR
  exact isPSDProductSum_add (hTerm 0 p0 hp0) (hTerm 1 p1 hp1)

/-- Helper: if `SitePureBlockPerm ctx rA` holds AND site B satisfies `SiteTrans ctx.swap ∨ SitePureBlockPerm ctx.swap rB`,
then EVERY local word in `ctx.G` produces a separable (`IsPSDProductSum`) terminal AB marginal on EVERY PSD `ρM`! -/
theorem product_pure_block_perm_separable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (rA rB : CMatrix Qubit Qubit)
    (_hrB : rB.PosSemidef) (hProd : ctx.ω.matrix = rA ⊗ₖ rB)
    (hPureA : SitePureBlockPerm ctx rA)
    (hSiteB : SiteTrans ctx.swap ∨ SitePureBlockPerm ctx.swap rB)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    IsPSDProductSum (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ)) := by
  obtain ⟨EA, hEA, hrA_eq, hPermA⟩ := hPureA
  let QA : Qubit → CMatrix Qubit Qubit := fun a => EA * diagProj2 a * EAᴴ
  have hBA := basisProj_props EA hEA
  have hWmem : localCircuit word ∈ ctx.G := by
    induction word with
    | nil => exact ctx.hG_one
    | cons l s ih => exact ctx.hG_mul _ (ih (fun x hx => hMem x (List.mem_cons_of_mem l hx))) _ (hMem l (List.mem_cons_self ..))
  have hWU := ctx.hG_unit _ hWmem
  -- Split ρM = diagProj2 0 ⊗ ρc 0 + diagProj2 1 ⊗ ρc 1 + X_off, where X_off is annihilated by ctx.hAnn!
  let ρc : Qubit → CMatrix B B := fun c b1 b2 => ρM (c, b1) (c, b2)
  have hρc_pos : ∀ c, (ρc c).PosSemidef := by
    intro c
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext b1 b2
      have h := congrFun (congrFun hρM.isHermitian.eq (c, b1)) (c, b2)
      simpa only [ρc, Matrix.conjTranspose_apply] using h
    · intro v
      let w : Qubit × B → ℂ := fun p => if p.1 = c then v p.2 else 0
      have hnn := hρM.dotProduct_mulVec_nonneg w
      have hEq : star w ⬝ᵥ ρM.mulVec w = star v ⬝ᵥ (ρc c).mulVec v := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, w, ρc, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single c]
        · refine Finset.sum_congr rfl fun b1 _ => ?_
          simp only [ite_true]; congr 1
          rw [Finset.sum_eq_single c]
          · simp
          · intro x _ hx; simp [hx]
          · intro h; exact (h (Finset.mem_univ c)).elim
        · intro x _ hx; simp [hx]
        · intro h; exact (h (Finset.mem_univ c)).elim
      rwa [hEq] at hnn
  let X_off : CMatrix (Qubit × B) (Qubit × B) := ρM - (diagProj2 0 ⊗ₖ ρc 0 + diagProj2 1 ⊗ₖ ρc 1)
  have hXoff_tr : ∀ c : Qubit, Matrix.trace (orderProj c * X_off) = 0 := by
    intro c; rw [trace_orderProj_mul]; apply Finset.sum_eq_zero; intro b _
    fin_cases c <;> simp [X_off, ρc, diagProj2]
  have hDecomp : partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ) =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ (diagProj2 0 ⊗ₖ ρc 0)) * (localCircuit word)ᴴ) +
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ (diagProj2 1 ⊗ₖ ρc 1)) * (localCircuit word)ᴴ) := by
    have hρM_eq : ρM = diagProj2 0 ⊗ₖ ρc 0 + diagProj2 1 ⊗ₖ ρc 1 + X_off := by dsimp only [X_off]; abel
    have hPT_add : ∀ A1 A2 : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)),
        partialTraceRight (A1 + A2) = partialTraceRight A1 + partialTraceRight A2 := by
      intro A1 A2; ext p q; simp [partialTraceRight, Finset.sum_add_distrib]
    have hKron_add : ∀ M1 M2 : CMatrix (Qubit × B) (Qubit × B),
        ctx.ω.matrix ⊗ₖ (M1 + M2) = ctx.ω.matrix ⊗ₖ M1 + ctx.ω.matrix ⊗ₖ M2 := by
      intro M1 M2; ext ⟨p1, m1⟩ ⟨p2, m2⟩; simp only [Matrix.kroneckerMap_apply, Matrix.add_apply]; ring
    conv_lhs => rw [hρM_eq, hKron_add, hKron_add, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul,
      Matrix.add_mul, hPT_add, hPT_add, ctx.hAnn _ hWmem X_off hXoff_tr, add_zero]
  rw [hDecomp]
  have hOP_eq : ∀ c : Qubit, orderProj (B := B) c = diagProj2 c ⊗ₖ (1 : CMatrix B B) := by
    intro c; ext ⟨c1, b1⟩ ⟨c2, b2⟩
    rcases qubit_eq_zero_or_one c with rfl | rfl <;>
    rcases qubit_eq_zero_or_one c1 with rfl | rfl <;>
    rcases qubit_eq_zero_or_one c2 with rfl | rfl <;>
    by_cases hb : b1 = b2 <;> simp [orderProj, diagProj2, Matrix.kroneckerMap_apply, Prod.mk.injEq, hb]
  have hCommA_B : ∀ (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (P : CMatrix Qubit Qubit),
      localLiftA g * (((1 : CMatrix Qubit Qubit) ⊗ₖ P) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      (((1 : CMatrix Qubit Qubit) ⊗ₖ P) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * localLiftA g := by
    intro g P
    have h := congrArg swapWholeMatrix (localLiftB_comm_left_proj g P)
    rw [swapWholeMatrix_mul, swapWholeMatrix_mul, localLiftB_swap] at h
    have hSw : swapWholeMatrix ((P ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
        ((1 : CMatrix Qubit Qubit) ⊗ₖ P) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)) := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      simp only [swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply, Equiv.prodCongr_apply,
        Equiv.prodComm_apply, Equiv.refl_apply, Prod.map_apply, Prod.swap_prod_mk,
        Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases ha : a1 = a2 <;> simp [ha, mul_comm]
    rwa [hSw] at h
  have hLiftA_blk : ∀ (PA : CMatrix Qubit Qubit) (M : CMatrix (Qubit × B) (Qubit × B)),
      localLiftA (PA ⊗ₖ M) = (PA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ M := by
    intro PA M; ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    simp only [localLiftA_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hb : b1 = b2 <;> simp [hb]
  have hLiftB_blk : ∀ (PB : CMatrix Qubit Qubit) (M : CMatrix (Qubit × B) (Qubit × B)),
      localLiftB (PB ⊗ₖ M) = ((1 : CMatrix Qubit Qubit) ⊗ₖ PB) ⊗ₖ M := by
    intro PB M; ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    simp only [localLiftB_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases ha : a1 = a2 <;> simp [ha]
  rcases hSiteB with hTransB | hPureB
  · -- Case (SitePureBlockPerm A, SiteTrans B): every letter permutes {(QA a ⊗ 1_B) ⊗ orderProj c}!
    have hWordPerm : ∀ ws : List (LocalLetter B), (∀ l ∈ ws, l.toMatrix ∈ ctx.G) →
        ∀ a c : Qubit, ∃ a' c' : Qubit,
        localCircuit ws * ((QA a ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ orderProj (B := B) c) *
          (localCircuit ws)ᴴ =
        (QA a' ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ orderProj (B := B) c' := by
      intro ws hws
      induction ws with
      | nil => intro a c; exact ⟨a, c, by simp [localCircuit]⟩
      | cons l s ih =>
        intro a c
        have hlG := hws l (List.mem_cons_self ..)
        have hlStep : ∃ a1 c1 : Qubit,
            l.toMatrix * ((QA a ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ orderProj (B := B) c) * (l.toMatrix)ᴴ =
            (QA a1 ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ orderProj (B := B) c1 := by
          cases l with
          | siteA g =>
            obtain ⟨a1, c1, hg⟩ := hPermA g hlG a c
            refine ⟨a1, c1, ?_⟩
            change localLiftA g * ((QA a ⊗ₖ 1) ⊗ₖ orderProj c) * (localLiftA g)ᴴ = (QA a1 ⊗ₖ 1) ⊗ₖ orderProj c1
            rw [← hLiftA_blk, ← hLiftA_blk, localLiftA_conjTranspose, localLiftA_mul, localLiftA_mul, hg]
          | siteB h =>
            have hhSwap : localLiftA h ∈ ctx.swap.G := by
              change swapWholeMatrix (localLiftA h) ∈ ctx.G; rwa [localLiftA_swap]
            obtain ⟨πh, _, hπh⟩ := hTransB h hhSwap
            refine ⟨a, πh c, ?_⟩
            change localLiftB h * ((QA a ⊗ₖ 1) ⊗ₖ orderProj c) * (localLiftB h)ᴴ = (QA a ⊗ₖ 1) ⊗ₖ orderProj (πh c)
            have hSplit : ∀ d : Qubit, (QA a ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ orderProj (B := B) d =
                ((QA a ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) *
                  localLiftB ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) d) := by
              intro d; rw [hLiftB_blk, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
                Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
            calc localLiftB h * ((QA a ⊗ₖ 1) ⊗ₖ orderProj c) * (localLiftB h)ᴴ
                = (localLiftB h * ((QA a ⊗ₖ 1) ⊗ₖ 1)) * localLiftB (1 ⊗ₖ orderProj c) * (localLiftB h)ᴴ := by
                    rw [hSplit c, ← Matrix.mul_assoc]
              _ = ((QA a ⊗ₖ 1) ⊗ₖ 1) * (localLiftB h * localLiftB (1 ⊗ₖ orderProj c) * (localLiftB h)ᴴ) := by
                    rw [localLiftB_comm_left_proj h (QA a)]; simp only [Matrix.mul_assoc]
              _ = ((QA a ⊗ₖ 1) ⊗ₖ 1) * localLiftB (1 ⊗ₖ orderProj (πh c)) := by
                    rw [localLiftB_conjTranspose, localLiftB_mul, localLiftB_mul, hπh c]
              _ = (QA a ⊗ₖ 1) ⊗ₖ orderProj (πh c) := (hSplit (πh c)).symm
        obtain ⟨a1, c1, hlEq⟩ := hlStep
        obtain ⟨a', c', hsEq⟩ := ih (fun x hx => hws x (List.mem_cons_of_mem l hx)) a1 c1
        refine ⟨a', c', ?_⟩
        simp only [localCircuit, Matrix.conjTranspose_mul]
        calc localCircuit s * l.toMatrix * ((QA a ⊗ₖ 1) ⊗ₖ orderProj c) * (l.toMatrixᴴ * (localCircuit s)ᴴ)
            = localCircuit s * (l.toMatrix * ((QA a ⊗ₖ 1) ⊗ₖ orderProj c) * l.toMatrixᴴ) * (localCircuit s)ᴴ := by
                simp only [Matrix.mul_assoc]
          _ = localCircuit s * ((QA a1 ⊗ₖ 1) ⊗ₖ orderProj c1) * (localCircuit s)ᴴ := by rw [hlEq]
          _ = (QA a' ⊗ₖ 1) ⊗ₖ orderProj c' := hsEq
    have hTerm : ∀ c : Qubit,
        IsPSDProductSum (partialTraceRight (localCircuit word *
          (ctx.ω.matrix ⊗ₖ (diagProj2 c ⊗ₖ ρc c)) * (localCircuit word)ᴴ)) := by
      intro c
      obtain ⟨a', c', hWblk⟩ := hWordPerm word hMem 0 c
      let ρin := ctx.ω.matrix ⊗ₖ (diagProj2 c ⊗ₖ ρc c)
      have hρin_pos : ρin.PosSemidef := ctx.ω.positive.kronecker ((diagProj2_pos c).kronecker (hρc_pos c))
      let W := localCircuit word
      let R := partialTraceRight (W * ρin * Wᴴ)
      have hR_pos : R.PosSemidef := partialTraceRight_posSemidef (hρin_pos.mul_mul_conjTranspose_same W)
      have hPin : ((QA 0 ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ orderProj (B := B) c) * ρin *
          ((QA 0 ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ orderProj (B := B) c) = ρin := by
        dsimp only [ρin]
        rw [hProd, hrA_eq, hOP_eq c]
        have hd2 : diagProj2 c * diagProj2 c = diagProj2 c := by
          rcases qubit_eq_zero_or_one c with rfl | rfl <;>
          (ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two])
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, hd2, hd2,
          show QA 0 * QA 0 = QA 0 by simpa using hBA.2.2.1 0 0,
          show QA 0 * QA 0 = QA 0 by simpa using hBA.2.2.1 0 0]
      have hSuppOrder : ((QA a' ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ orderProj (B := B) c') * (W * ρin * Wᴴ) *
          ((QA a' ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ orderProj (B := B) c') = W * ρin * Wᴴ := by
        rw [← hWblk]
        calc (W * ((QA 0 ⊗ₖ 1) ⊗ₖ orderProj c) * Wᴴ) * (W * ρin * Wᴴ) * (W * ((QA 0 ⊗ₖ 1) ⊗ₖ orderProj c) * Wᴴ)
            = W * ((QA 0 ⊗ₖ 1) ⊗ₖ orderProj c) * (Wᴴ * W) * ρin * (Wᴴ * W) * ((QA 0 ⊗ₖ 1) ⊗ₖ orderProj c) * Wᴴ := by
                simp only [Matrix.mul_assoc]
          _ = W * (((QA 0 ⊗ₖ 1) ⊗ₖ orderProj c) * ρin * ((QA 0 ⊗ₖ 1) ⊗ₖ orderProj c)) * Wᴴ := by
                rw [hWU.1, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = W * ρin * Wᴴ := by rw [hPin]
      have hSupp1 : ((QA a' ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) *
          (W * ρin * Wᴴ) *
          ((QA a' ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) = W * ρin * Wᴴ := by
        have hAbsL : ((QA a' ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) *
            ((QA a' ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ orderProj (B := B) c') =
            (QA a' ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ orderProj (B := B) c' := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
            show QA a' * QA a' = QA a' by simpa using hBA.2.2.1 a' a']
        have hAbsR : ((QA a' ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ orderProj (B := B) c') *
            ((QA a' ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
            (QA a' ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ orderProj (B := B) c' := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
            show QA a' * QA a' = QA a' by simpa using hBA.2.2.1 a' a']
        conv_lhs => rw [← hSuppOrder]
        calc ((QA a' ⊗ₖ 1) ⊗ₖ 1) * (((QA a' ⊗ₖ 1) ⊗ₖ orderProj c') * (W * ρin * Wᴴ) * ((QA a' ⊗ₖ 1) ⊗ₖ orderProj c')) *
                ((QA a' ⊗ₖ 1) ⊗ₖ 1)
            = (((QA a' ⊗ₖ 1) ⊗ₖ 1) * ((QA a' ⊗ₖ 1) ⊗ₖ orderProj c')) * (W * ρin * Wᴴ) *
                (((QA a' ⊗ₖ 1) ⊗ₖ orderProj c') * ((QA a' ⊗ₖ 1) ⊗ₖ 1)) := by simp only [Matrix.mul_assoc]
          _ = W * ρin * Wᴴ := by rw [hAbsL, hAbsR, hSuppOrder]
      have hSuppR : (QA a' ⊗ₖ (1 : CMatrix Qubit Qubit)) * R * (QA a' ⊗ₖ (1 : CMatrix Qubit Qubit)) = R := by
        dsimp only [R]; rw [← partialTraceRight_conj_proj_one, hSupp1]
      exact isPSDProductSum_of_left_proj_support R hR_pos EA hEA a' hSuppR
    exact isPSDProductSum_add (hTerm 0) (hTerm 1)
  · -- Case (SitePureBlockPerm A, SitePureBlockPerm B): every letter permutes {(QA a ⊗ QB b) ⊗ orderProj c}!
    obtain ⟨EB, hEB, hrB_eq, hPermB⟩ := hPureB
    let QB : Qubit → CMatrix Qubit Qubit := fun b => EB * diagProj2 b * EBᴴ
    have hBB := basisProj_props EB hEB
    have hWordPerm : ∀ ws : List (LocalLetter B), (∀ l ∈ ws, l.toMatrix ∈ ctx.G) →
        ∀ a b c : Qubit, ∃ a' b' c' : Qubit,
        localCircuit ws * ((QA a ⊗ₖ QB b) ⊗ₖ orderProj (B := B) c) * (localCircuit ws)ᴴ =
        (QA a' ⊗ₖ QB b') ⊗ₖ orderProj (B := B) c' := by
      intro ws hws
      induction ws with
      | nil => intro a b c; exact ⟨a, b, c, by simp [localCircuit]⟩
      | cons l s ih =>
        intro a b c
        have hlG := hws l (List.mem_cons_self ..)
        have hlStep : ∃ a1 b1 c1 : Qubit,
            l.toMatrix * ((QA a ⊗ₖ QB b) ⊗ₖ orderProj (B := B) c) * (l.toMatrix)ᴴ =
            (QA a1 ⊗ₖ QB b1) ⊗ₖ orderProj (B := B) c1 := by
          cases l with
          | siteA g =>
            obtain ⟨a1, c1, hg⟩ := hPermA g hlG a c
            refine ⟨a1, b, c1, ?_⟩
            change localLiftA g * ((QA a ⊗ₖ QB b) ⊗ₖ orderProj c) * (localLiftA g)ᴴ =
              (QA a1 ⊗ₖ QB b) ⊗ₖ orderProj c1
            have hSplit : ∀ a0 c0 : Qubit, (QA a0 ⊗ₖ QB b) ⊗ₖ orderProj (B := B) c0 =
                (((1 : CMatrix Qubit Qubit) ⊗ₖ QB b) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) *
                  localLiftA (QA a0 ⊗ₖ orderProj (B := B) c0) := by
              intro a0 c0; rw [hLiftA_blk, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
                Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
            calc localLiftA g * ((QA a ⊗ₖ QB b) ⊗ₖ orderProj c) * (localLiftA g)ᴴ
                = (localLiftA g * ((1 ⊗ₖ QB b) ⊗ₖ 1)) * localLiftA (QA a ⊗ₖ orderProj c) * (localLiftA g)ᴴ := by
                    rw [hSplit a c, ← Matrix.mul_assoc]
              _ = ((1 ⊗ₖ QB b) ⊗ₖ 1) * (localLiftA g * localLiftA (QA a ⊗ₖ orderProj c) * (localLiftA g)ᴴ) := by
                    rw [hCommA_B g (QB b)]; simp only [Matrix.mul_assoc]
              _ = ((1 ⊗ₖ QB b) ⊗ₖ 1) * localLiftA (QA a1 ⊗ₖ orderProj c1) := by
                    rw [localLiftA_conjTranspose, localLiftA_mul, localLiftA_mul, hg]
              _ = (QA a1 ⊗ₖ QB b) ⊗ₖ orderProj c1 := (hSplit a1 c1).symm
          | siteB h =>
            have hhSwap : localLiftA h ∈ ctx.swap.G := by
              change swapWholeMatrix (localLiftA h) ∈ ctx.G; rwa [localLiftA_swap]
            obtain ⟨b1, c1, hh⟩ := hPermB h hhSwap b c
            refine ⟨a, b1, c1, ?_⟩
            change localLiftB h * ((QA a ⊗ₖ QB b) ⊗ₖ orderProj c) * (localLiftB h)ᴴ =
              (QA a ⊗ₖ QB b1) ⊗ₖ orderProj c1
            have hSplit : ∀ b0 c0 : Qubit, (QA a ⊗ₖ QB b0) ⊗ₖ orderProj (B := B) c0 =
                ((QA a ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) *
                  localLiftB (QB b0 ⊗ₖ orderProj (B := B) c0) := by
              intro b0 c0; rw [hLiftB_blk, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
                Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
            calc localLiftB h * ((QA a ⊗ₖ QB b) ⊗ₖ orderProj c) * (localLiftB h)ᴴ
                = (localLiftB h * ((QA a ⊗ₖ 1) ⊗ₖ 1)) * localLiftB (QB b ⊗ₖ orderProj c) * (localLiftB h)ᴴ := by
                    rw [hSplit b c, ← Matrix.mul_assoc]
              _ = ((QA a ⊗ₖ 1) ⊗ₖ 1) * (localLiftB h * localLiftB (QB b ⊗ₖ orderProj c) * (localLiftB h)ᴴ) := by
                    rw [localLiftB_comm_left_proj h (QA a)]; simp only [Matrix.mul_assoc]
              _ = ((QA a ⊗ₖ 1) ⊗ₖ 1) * localLiftB (QB b1 ⊗ₖ orderProj c1) := by
                    rw [localLiftB_conjTranspose, localLiftB_mul, localLiftB_mul, hh]
              _ = (QA a ⊗ₖ QB b1) ⊗ₖ orderProj c1 := (hSplit b1 c1).symm
        obtain ⟨a1, b1, c1, hlEq⟩ := hlStep
        obtain ⟨a', b', c', hsEq⟩ := ih (fun x hx => hws x (List.mem_cons_of_mem l hx)) a1 b1 c1
        refine ⟨a', b', c', ?_⟩
        simp only [localCircuit, Matrix.conjTranspose_mul]
        calc localCircuit s * l.toMatrix * ((QA a ⊗ₖ QB b) ⊗ₖ orderProj c) * (l.toMatrixᴴ * (localCircuit s)ᴴ)
            = localCircuit s * (l.toMatrix * ((QA a ⊗ₖ QB b) ⊗ₖ orderProj c) * l.toMatrixᴴ) * (localCircuit s)ᴴ := by
                simp only [Matrix.mul_assoc]
          _ = localCircuit s * ((QA a1 ⊗ₖ QB b1) ⊗ₖ orderProj c1) * (localCircuit s)ᴴ := by rw [hlEq]
          _ = (QA a' ⊗ₖ QB b') ⊗ₖ orderProj c' := hsEq
    have hTerm : ∀ c : Qubit,
        IsPSDProductSum (partialTraceRight (localCircuit word *
          (ctx.ω.matrix ⊗ₖ (diagProj2 c ⊗ₖ ρc c)) * (localCircuit word)ᴴ)) := by
      intro c
      obtain ⟨a', b', c', hWblk⟩ := hWordPerm word hMem 0 0 c
      let ρin := ctx.ω.matrix ⊗ₖ (diagProj2 c ⊗ₖ ρc c)
      have hρin_pos : ρin.PosSemidef := ctx.ω.positive.kronecker ((diagProj2_pos c).kronecker (hρc_pos c))
      let W := localCircuit word
      let R := partialTraceRight (W * ρin * Wᴴ)
      have hR_pos : R.PosSemidef := partialTraceRight_posSemidef (hρin_pos.mul_mul_conjTranspose_same W)
      have hPin : ((QA 0 ⊗ₖ QB 0) ⊗ₖ orderProj (B := B) c) * ρin *
          ((QA 0 ⊗ₖ QB 0) ⊗ₖ orderProj (B := B) c) = ρin := by
        dsimp only [ρin]
        rw [hProd, hrA_eq, hrB_eq, hOP_eq c]
        have hd2 : diagProj2 c * diagProj2 c = diagProj2 c := by
          rcases qubit_eq_zero_or_one c with rfl | rfl <;>
          (ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two])
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, Matrix.mul_one, hd2, hd2,
          show QA 0 * QA 0 = QA 0 by simpa using hBA.2.2.1 0 0,
          show QA 0 * QA 0 = QA 0 by simpa using hBA.2.2.1 0 0,
          show QB 0 * QB 0 = QB 0 by simpa using hBB.2.2.1 0 0,
          show QB 0 * QB 0 = QB 0 by simpa using hBB.2.2.1 0 0]
      have hSuppOrder : ((QA a' ⊗ₖ QB b') ⊗ₖ orderProj (B := B) c') * (W * ρin * Wᴴ) *
          ((QA a' ⊗ₖ QB b') ⊗ₖ orderProj (B := B) c') = W * ρin * Wᴴ := by
        rw [← hWblk]
        calc (W * ((QA 0 ⊗ₖ QB 0) ⊗ₖ orderProj c) * Wᴴ) * (W * ρin * Wᴴ) *
                (W * ((QA 0 ⊗ₖ QB 0) ⊗ₖ orderProj c) * Wᴴ)
            = W * ((QA 0 ⊗ₖ QB 0) ⊗ₖ orderProj c) * (Wᴴ * W) * ρin * (Wᴴ * W) *
                ((QA 0 ⊗ₖ QB 0) ⊗ₖ orderProj c) * Wᴴ := by simp only [Matrix.mul_assoc]
          _ = W * (((QA 0 ⊗ₖ QB 0) ⊗ₖ orderProj c) * ρin * ((QA 0 ⊗ₖ QB 0) ⊗ₖ orderProj c)) * Wᴴ := by
                rw [hWU.1, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = W * ρin * Wᴴ := by rw [hPin]
      have hSupp1 : ((QA a' ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) *
          (W * ρin * Wᴴ) *
          ((QA a' ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) = W * ρin * Wᴴ := by
        have hAbsL : ((QA a' ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) *
            ((QA a' ⊗ₖ QB b') ⊗ₖ orderProj (B := B) c') =
            (QA a' ⊗ₖ QB b') ⊗ₖ orderProj (B := B) c' := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
            show QA a' * QA a' = QA a' by simpa using hBA.2.2.1 a' a']
        have hAbsR : ((QA a' ⊗ₖ QB b') ⊗ₖ orderProj (B := B) c') *
            ((QA a' ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
            (QA a' ⊗ₖ QB b') ⊗ₖ orderProj (B := B) c' := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
            show QA a' * QA a' = QA a' by simpa using hBA.2.2.1 a' a']
        conv_lhs => rw [← hSuppOrder]
        calc ((QA a' ⊗ₖ 1) ⊗ₖ 1) * (((QA a' ⊗ₖ QB b') ⊗ₖ orderProj c') * (W * ρin * Wᴴ) *
                ((QA a' ⊗ₖ QB b') ⊗ₖ orderProj c')) * ((QA a' ⊗ₖ 1) ⊗ₖ 1)
            = (((QA a' ⊗ₖ 1) ⊗ₖ 1) * ((QA a' ⊗ₖ QB b') ⊗ₖ orderProj c')) * (W * ρin * Wᴴ) *
                (((QA a' ⊗ₖ QB b') ⊗ₖ orderProj c') * ((QA a' ⊗ₖ 1) ⊗ₖ 1)) := by simp only [Matrix.mul_assoc]
          _ = W * ρin * Wᴴ := by rw [hAbsL, hAbsR, hSuppOrder]
      have hSuppR : (QA a' ⊗ₖ (1 : CMatrix Qubit Qubit)) * R * (QA a' ⊗ₖ (1 : CMatrix Qubit Qubit)) = R := by
        dsimp only [R]; rw [← partialTraceRight_conj_proj_one, hSupp1]
      exact isPSDProductSum_of_left_proj_support R hR_pos EA hEA a' hSuppR
    exact isPSDProductSum_add (hTerm 0) (hTerm 1)

/-- Helper: `swapWholeMatrix (localCircuit word) = localCircuit (word.map LocalLetter.swap)`. -/
theorem localCircuit_swap {B : Type*} [Fintype B] [DecidableEq B]
    (word : List (LocalLetter B)) :
    swapWholeMatrix (localCircuit word) = localCircuit (word.map LocalLetter.swap) := by
  induction word with
  | nil => exact swapWholeMatrix_one
  | cons l s ih =>
    simp only [List.map_cons, localCircuit, swapWholeMatrix_mul, ih]
    congr 1
    cases l with
    | siteA U => exact localLiftA_swap U
    | siteB U => exact localLiftB_swap U

/-- Helper: `partialTraceRight` under `ctx.swap` equals `swapPathMatrix` of the original `partialTraceRight`. -/
theorem partialTraceRight_swap_localCircuit {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (word : List (LocalLetter B))
    (ρM : CMatrix (Qubit × B) (Qubit × B)) :
    partialTraceRight (localCircuit (word.map LocalLetter.swap) * (ctx.swap.ω.matrix ⊗ₖ ρM) *
      (localCircuit (word.map LocalLetter.swap))ᴴ) =
    swapPathMatrix (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ)) := by
  have hInner : localCircuit (word.map LocalLetter.swap) * (ctx.swap.ω.matrix ⊗ₖ ρM) *
      (localCircuit (word.map LocalLetter.swap))ᴴ =
      swapWholeMatrix (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ) := by
    rw [swapWholeMatrix_mul, swapWholeMatrix_mul, swapWholeMatrix_conjTranspose, localCircuit_swap]
    rfl
  rw [hInner]
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp [partialTraceRight, swapPathMatrix, swapWholeMatrix, swapWholeEquiv]

/-- **Section 3 Master Theorem (`qft_product_terminal_separable`):**
For ANY `.qft` `QFTContext B` whose initial matter state `ctx.ω` is a product state `rA ⊗ₖ rB`,
and ANY local circuit `word` whose letters belong to `ctx.G`, the terminal AB marginal on ANY
PSD mediator input `ρM` is separable (`IsPSDProductSum`)! -/
theorem qft_product_terminal_separable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (rA rB : CMatrix Qubit Qubit)
    (hrA : rA.PosSemidef) (hrB : rB.PosSemidef)
    (hrA_tr : Matrix.trace rA = 1) (hrB_tr : Matrix.trace rB = 1)
    (hProd : ctx.ω.matrix = rA ⊗ₖ rB)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    IsPSDProductSum (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ)) := by
  have hSwapProd : ctx.swap.ω.matrix = rB ⊗ₖ rA := by
    change swapPathMatrix ctx.ω.matrix = rB ⊗ₖ rA
    rw [hProd, swapPathMatrix_kronecker]
  have hSwapMem : ∀ l ∈ word.map LocalLetter.swap, l.toMatrix ∈ ctx.swap.G := by
    intro l hl
    rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
    change swapWholeMatrix l₀.swap.toMatrix ∈ ctx.G
    have hEq : swapWholeMatrix l₀.swap.toMatrix = l₀.toMatrix := by
      cases l₀ with
      | siteA U => exact localLiftB_swap U
      | siteB U => exact localLiftA_swap U
    rw [hEq]; exact hMem l₀ hl₀
  have hClassA := qft_product_site_classification ctx rA rB hrA hrB hrA_tr hrB_tr hProd
  have hClassB := qft_product_site_classification ctx.swap rB rA hrB hrA hrB_tr hrA_tr hSwapProd
  rcases hClassA with hTransA | hDiagA | hPureA
  · rcases hClassB with hTransB | hDiagB | hPureB
    · -- (SiteTrans A, SiteTrans B) ⟹ TransportsOrderPrefixes word ⟹ qft_transported_order_separable!
      apply qft_transported_order_separable ctx word hMem _ ρM hρM
      -- Every prefix localCircuit (word.take k) permutes 1_AB ⊗ orderProj c!
      have hPermWord : ∀ ws : List (LocalLetter B), (∀ l ∈ ws, l.toMatrix ∈ ctx.G) →
          ∃ π : Qubit → Qubit, Function.Bijective π ∧
            ∀ c : Qubit, localCircuit ws * ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) c) *
              (localCircuit ws)ᴴ = (1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) (π c) := by
        intro ws hws
        induction ws with
        | nil => exact ⟨id, Function.bijective_id, fun c => by simp [localCircuit]⟩
        | cons l s ih =>
          obtain ⟨πs, hπs_bij, hπs⟩ := ih (fun x hx => hws x (List.mem_cons_of_mem l hx))
          have hlG := hws l (List.mem_cons_self ..)
          have hlPerm : ∃ πl : Qubit → Qubit, Function.Bijective πl ∧
              ∀ c : Qubit, l.toMatrix * ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) c) * (l.toMatrix)ᴴ =
                (1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) (πl c) := by
            have h1A : ∀ M : CMatrix (Qubit × B) (Qubit × B),
                localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ M) = (1 : CMatrix Path Path) ⊗ₖ M := by
              intro M; ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
              simp only [localLiftA_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
              by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
            have h1B : ∀ M : CMatrix (Qubit × B) (Qubit × B),
                localLiftB ((1 : CMatrix Qubit Qubit) ⊗ₖ M) = (1 : CMatrix Path Path) ⊗ₖ M := by
              intro M; ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
              simp only [localLiftB_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
              by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
            cases l with
            | siteA g =>
              obtain ⟨πl, hπl_bij, hπl⟩ := hTransA g hlG
              refine ⟨πl, hπl_bij, fun c => ?_⟩
              change localLiftA g * (1 ⊗ₖ orderProj c) * (localLiftA g)ᴴ = 1 ⊗ₖ orderProj (πl c)
              rw [← h1A, ← h1A, localLiftA_conjTranspose, localLiftA_mul, localLiftA_mul, hπl c]
            | siteB h =>
              have hhSwap : localLiftA h ∈ ctx.swap.G := by
                change swapWholeMatrix (localLiftA h) ∈ ctx.G; rwa [localLiftA_swap]
              obtain ⟨πl, hπl_bij, hπl⟩ := hTransB h hhSwap
              refine ⟨πl, hπl_bij, fun c => ?_⟩
              change localLiftB h * (1 ⊗ₖ orderProj c) * (localLiftB h)ᴴ = 1 ⊗ₖ orderProj (πl c)
              rw [← h1B, ← h1B, localLiftB_conjTranspose, localLiftB_mul, localLiftB_mul, hπl c]
          obtain ⟨πl, hπl_bij, hπl⟩ := hlPerm
          refine ⟨πs ∘ πl, hπs_bij.comp hπl_bij, fun c => ?_⟩
          simp only [localCircuit, Matrix.conjTranspose_mul, Function.comp_apply]
          calc localCircuit s * l.toMatrix * (1 ⊗ₖ orderProj c) * (l.toMatrixᴴ * (localCircuit s)ᴴ)
              = localCircuit s * (l.toMatrix * (1 ⊗ₖ orderProj c) * l.toMatrixᴴ) * (localCircuit s)ᴴ := by
                  simp only [Matrix.mul_assoc]
            _ = localCircuit s * (1 ⊗ₖ orderProj (πl c)) * (localCircuit s)ᴴ := by rw [hπl c]
            _ = 1 ⊗ₖ orderProj (πs (πl c)) := hπs (πl c)
      intro k _
      obtain ⟨π, hπ_bij, hπ⟩ := hPermWord (word.take k) (fun l hl => hMem l (List.mem_of_mem_take hl))
      refine ⟨fun c => orderProj (B := B) (π c), fun c => orderProj_herm (π c),
        fun c => by rw [orderProj_mul, if_pos rfl], ?_, trace_orderProj_self (π 0), hπ⟩
      have hne : π 0 ≠ π 1 := fun h => absurd (hπ_bij.1 h) (by decide)
      dsimp only
      rcases qubit_eq_zero_or_one (π 0) with h0 | h1 <;>
      rcases qubit_eq_zero_or_one (π 1) with k0 | k1
      · exact (hne (h0.trans k0.symm)).elim
      · rw [h0, k1]; exact orderProj_add_sum
      · rw [h1, k0, add_comm]; exact orderProj_add_sum
      · exact (hne (h1.trans k1.symm)).elim
    · -- (SiteTrans A, SiteGlobalDiag B) ⟹ swap!
      have hSw := product_global_diag_separable ctx.swap rB rA hrA hSwapProd hDiagB
        (word.map LocalLetter.swap) hSwapMem ρM hρM
      rw [partialTraceRight_swap_localCircuit] at hSw
      simpa only [swapPathMatrix_involutive] using isPSDProductSum_swap hSw
    · -- (SiteTrans A, SitePureBlockPerm B) ⟹ swap!
      have hTransA_sw : SiteTrans ctx.swap.swap := by
        intro g hgG
        apply hTransA g
        have hEq : swapWholeMatrix (swapWholeMatrix (localLiftA g)) = localLiftA g := swapWholeMatrix_involutive _
        exact hEq ▸ hgG
      have hSw := product_pure_block_perm_separable ctx.swap rB rA hrA hSwapProd hPureB
        (Or.inl hTransA_sw) (word.map LocalLetter.swap) hSwapMem ρM hρM
      rw [partialTraceRight_swap_localCircuit] at hSw
      simpa only [swapPathMatrix_involutive] using isPSDProductSum_swap hSw
  · -- SiteGlobalDiag A!
    exact product_global_diag_separable ctx rA rB hrB hProd hDiagA word hMem ρM hρM
  · -- SitePureBlockPerm A!
    rcases hClassB with hTransB | hDiagB | hPureB
    · exact product_pure_block_perm_separable ctx rA rB hrB hProd hPureA (Or.inl hTransB) word hMem ρM hρM
    · have hSw := product_global_diag_separable ctx.swap rB rA hrA hSwapProd hDiagB
        (word.map LocalLetter.swap) hSwapMem ρM hρM
      rw [partialTraceRight_swap_localCircuit] at hSw
      simpa only [swapPathMatrix_involutive] using isPSDProductSum_swap hSw
    · exact product_pure_block_perm_separable ctx rA rB hrB hProd hPureA (Or.inr hPureB) word hMem ρM hρM

end QFTProductExclusion

/-! ### Section 4: Unified Non-Product Constant-Field Closure (Operator-Schmidt Ranks 2, 3, 4) -/

section QFTNonProductExclusion

private theorem qubit_eq_zero_or_one' (a : Qubit) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private theorem mul_diagProj2_mul_conjTranspose (E : CMatrix Qubit Qubit) (a x y : Qubit) :
    (E * diagProj2 a * Eᴴ) x y = E x a * star (E y a) := by
  simp only [diagProj2, Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  fin_cases a <;> simp

private theorem unitary_pow (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (n : ℕ) :
    (U ^ n)ᴴ * U ^ n = 1 ∧ U ^ n * (U ^ n)ᴴ = 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : (U ^ (k + 1))ᴴ * U ^ (k + 1) = 1 := by
      rw [pow_succ, Matrix.conjTranspose_mul]
      calc Uᴴ * (U ^ k)ᴴ * (U ^ k * U) = Uᴴ * ((U ^ k)ᴴ * U ^ k) * U := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [ih.1, Matrix.mul_one, hU.1]
    exact ⟨h1, mul_eq_one_comm.mp h1⟩

private theorem trace_mul_partialTraceRight {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (P : CMatrix α α) (R : CMatrix (α × β) (α × β)) :
    Matrix.trace (P * partialTraceRight R) = Matrix.trace ((P ⊗ₖ (1 : CMatrix β β)) * R) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceRight, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  trans (∑ a1 : α, ∑ b1 : β, ∑ a2 : α, P a1 a2 * R (a2, b1) (a1, b1))
  · refine Finset.sum_congr rfl fun a1 _ => ?_
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.sum_eq_single b1]
    · simp
    · intro b2 _ hb2; simp [Ne.symm hb2]
    · intro h; exact (h (Finset.mem_univ b1)).elim

private theorem trace_orderProj_mul_single_cross {B : Type} [Fintype B] [DecidableEq B]
    (c : Qubit) (s1 s2 : B) :
    Matrix.trace (orderProj (B := B) c * Matrix.single ((0 : Qubit), s1) ((1 : Qubit), s2) (1 : ℂ)) = 0 := by
  have hOP : orderProj (B := B) c = diagProj2 c ⊗ₖ (1 : CMatrix B B) := by
    ext ⟨e1, u1⟩ ⟨e2, u2⟩
    fin_cases c <;> fin_cases e1 <;> fin_cases e2 <;> by_cases hu : u1 = u2 <;>
      simp [orderProj, diagProj2, hu]
  have hSing : Matrix.single ((0 : Qubit), s1) ((1 : Qubit), s2) (1 : ℂ) =
      Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Matrix.single s1 s2 (1 : ℂ) := by
    ext ⟨e1, u1⟩ ⟨e2, u2⟩
    fin_cases e1 <;> fin_cases e2 <;> by_cases h1 : s1 = u1 <;> by_cases h2 : s2 = u2 <;>
      simp [Matrix.kroneckerMap_apply, h1, h2]
  rw [hOP, hSing, ← Matrix.mul_kronecker_mul, Matrix.one_mul, trace_kronecker_eq]
  have h0 : Matrix.trace (diagProj2 c * Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ)) = 0 := by
    fin_cases c <;> simp [Matrix.trace, diagProj2]
  rw [h0, zero_mul]

/-- A two-qubit matrix `ω` is a product density state if `ω = rA ⊗ₖ rB` for trace-1 PSD `rA, rB`. -/
def IsProductState (ω : CMatrix Path Path) : Prop :=
  ∃ rA rB : CMatrix Qubit Qubit,
    rA.PosSemidef ∧ rB.PosSemidef ∧ Matrix.trace rA = 1 ∧ Matrix.trace rB = 1 ∧ ω = rA ⊗ₖ rB

/-- Concrete complex span of the site-A blocks `blockA ω b1 b2`. -/
def InSpanA (ω : CMatrix Path Path) (Y : CMatrix Qubit Qubit) : Prop :=
  ∃ c : Qubit → Qubit → ℂ, Y = ∑ b1 : Qubit, ∑ b2 : Qubit, c b1 b2 • blockA ω b1 b2

/-- Trace annihilator of the crossed temporal orbit `{ (LA 0)^n * blockA ω b1 b2 * ((LA 1)^n)ᴴ }`. -/
def CrossedAnn {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (H : CMatrix Qubit Qubit) : Prop :=
  ∀ (n : ℕ) (b1 b2 : Qubit),
    Matrix.trace (H * ((ctx.LA 0) ^ n * blockA ctx.ω.matrix b1 b2 * ((ctx.LA 1) ^ n)ᴴ)) = 0

private theorem inSpanA_blockA (ω : CMatrix Path Path) (b1 b2 : Qubit) :
    InSpanA ω (blockA ω b1 b2) := by
  refine ⟨fun i j => if i = b1 ∧ j = b2 then 1 else 0, ?_⟩
  rw [Finset.sum_eq_single b1]
  · rw [Finset.sum_eq_single b2]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact (h (Finset.mem_univ b2)).elim
  · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [hi]
  · intro h; exact (h (Finset.mem_univ b1)).elim

private theorem inSpanA_add {ω : CMatrix Path Path} {Y1 Y2 : CMatrix Qubit Qubit}
    (h1 : InSpanA ω Y1) (h2 : InSpanA ω Y2) : InSpanA ω (Y1 + Y2) := by
  obtain ⟨c1, rfl⟩ := h1
  obtain ⟨c2, rfl⟩ := h2
  refine ⟨fun i j => c1 i j + c2 i j, ?_⟩
  simp_rw [add_smul, Finset.sum_add_distrib]

private theorem inSpanA_smul {ω : CMatrix Path Path} {Y : CMatrix Qubit Qubit} (α : ℂ)
    (h : InSpanA ω Y) : InSpanA ω (α • Y) := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨fun i j => α * c i j, ?_⟩
  simp_rw [Finset.smul_sum, smul_smul]

private theorem inSpanA_sub {ω : CMatrix Path Path} {Y1 Y2 : CMatrix Qubit Qubit}
    (h1 : InSpanA ω Y1) (h2 : InSpanA ω Y2) : InSpanA ω (Y1 - Y2) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ Y2]
  exact inSpanA_add h1 (inSpanA_smul (-1) h2)

private theorem inSpanA_conjTranspose {ω : CMatrix Path Path} (hH : ω.IsHermitian)
    {Y : CMatrix Qubit Qubit} (h : InSpanA ω Y) : InSpanA ω Yᴴ := by
  obtain ⟨c, rfl⟩ := h
  have hBlkAdj : ∀ b1 b2 : Qubit, (blockA ω b1 b2)ᴴ = blockA ω b2 b1 := by
    intro b1 b2; ext a1 a2
    simp only [Matrix.conjTranspose_apply, blockA]
    have hE := congrFun (congrFun hH.eq (a1, b2)) (a2, b1)
    simpa [Matrix.conjTranspose_apply] using hE
  refine ⟨fun i j => star (c j i), ?_⟩
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, hBlkAdj]
  exact Finset.sum_comm

private theorem trace_eq_zero_of_crossedAnn_inSpanA {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) {H Y : CMatrix Qubit Qubit}
    (hAnn : CrossedAnn ctx H) (hY : InSpanA ctx.ω.matrix Y) :
    Matrix.trace (H * Y) = 0 := by
  obtain ⟨c, rfl⟩ := hY
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul]
  apply Finset.sum_eq_zero; intro b1 _
  apply Finset.sum_eq_zero; intro b2 _
  have h0 := hAnn 0 b1 b2
  simp only [pow_zero, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at h0
  rw [h0, smul_zero]

private theorem crossedAnn_step {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) {H : CMatrix Qubit Qubit} (hAnn : CrossedAnn ctx H) :
    CrossedAnn ctx ((ctx.LA 1)ᴴ * H * ctx.LA 0) := by
  intro n b1 b2
  have h1 := hAnn (n + 1) b1 b2
  have hL0 : ctx.LA 0 * (ctx.LA 0) ^ n = (ctx.LA 0) ^ (n + 1) := (pow_succ' _ n).symm
  have hL1 : ((ctx.LA 1) ^ n)ᴴ * (ctx.LA 1)ᴴ = ((ctx.LA 1) ^ (n + 1))ᴴ := by
    rw [← Matrix.conjTranspose_mul, ← pow_succ']
  calc Matrix.trace (((ctx.LA 1)ᴴ * H * ctx.LA 0) * ((ctx.LA 0) ^ n * blockA ctx.ω.matrix b1 b2 * ((ctx.LA 1) ^ n)ᴴ))
      = Matrix.trace ((ctx.LA 1)ᴴ * (H * ((ctx.LA 0 * (ctx.LA 0) ^ n) * blockA ctx.ω.matrix b1 b2 * ((ctx.LA 1) ^ n)ᴴ))) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((H * ((ctx.LA 0 * (ctx.LA 0) ^ n) * blockA ctx.ω.matrix b1 b2 * ((ctx.LA 1) ^ n)ᴴ)) * (ctx.LA 1)ᴴ) :=
          Matrix.trace_mul_comm _ _
    _ = Matrix.trace (H * ((ctx.LA 0) ^ (n + 1) * blockA ctx.ω.matrix b1 b2 * ((ctx.LA 1) ^ (n + 1))ᴴ)) := by
          rw [hL0, ← hL1]; simp only [Matrix.mul_assoc]
    _ = 0 := h1

/-- Reduced site-A density `rA = blockA ω 0 0 + blockA ω 1 1` is PSD with trace 1, and lies in `InSpanA`. -/
private theorem reducedA_props (ω : Density Path) :
    let rA : CMatrix Qubit Qubit := blockA ω.matrix 0 0 + blockA ω.matrix 1 1
    rA.PosSemidef ∧ Matrix.trace rA = 1 ∧ InSpanA ω.matrix rA := by
  intro rA
  have hrA_eq : rA = partialTraceRight ω.matrix := by
    ext a1 a2; simp [rA, partialTraceRight, blockA, Fin.sum_univ_two]
  refine ⟨hrA_eq ▸ partialTraceRight_posSemidef ω.positive, ?_, inSpanA_add (inSpanA_blockA _ 0 0) (inSpanA_blockA _ 1 1)⟩
  have hTr : Matrix.trace rA = Matrix.trace ω.matrix := by
    simp [rA, blockA, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [hTr, ω.trace_one]

/-- If `ω` is NOT a product state, then its reduced site-A density `rA` is strictly positive definite
(both eigenvalues `> 0`), AND `InSpanA ω` contains two linearly independent unit rays `u 0, u 1`
(which are orthonormal whenever `IsClassicalA ω`), with explicit dual vectors `w 0, w 1`. -/
theorem nonproduct_two_pure_rays {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (hNotProd : ¬ IsProductState ctx.ω.matrix) :
    let rA : CMatrix Qubit Qubit := blockA ctx.ω.matrix 0 0 + blockA ctx.ω.matrix 1 1
    (∃ (E : CMatrix Qubit Qubit) (p0 p1 : ℝ),
      Eᴴ * E = 1 ∧ E * Eᴴ = 1 ∧ 0 < p0 ∧ 0 < p1 ∧ p0 + p1 = 1 ∧
      rA = (p0 : ℂ) • (E * diagProj2 0 * Eᴴ) + (p1 : ℂ) • (E * diagProj2 1 * Eᴴ)) ∧
    ∃ (u w : Qubit → Qubit → ℂ),
      (∀ i, star (u i) ⬝ᵥ u i = 1) ∧
      (∀ i j, star (w i) ⬝ᵥ u j = if i = j then 1 else 0) ∧
      (∀ i, InSpanA ctx.ω.matrix (Matrix.vecMulVec (u i) (star (u i)))) ∧
      (IsClassicalA ctx.ω.matrix →
        ∃ (EA : CMatrix Qubit Qubit) (τ : Qubit → CMatrix Qubit Qubit),
          EAᴴ * EA = 1 ∧ EA * EAᴴ = 1 ∧ (∀ i, (τ i).PosSemidef) ∧
          (∀ i, u i = fun a => EA a i) ∧ (∀ i, w i = u i) ∧
          ctx.ω.matrix = ∑ i : Qubit, (EA * diagProj2 i * EAᴴ) ⊗ₖ τ i) := by
  intro rA
  obtain ⟨hrA_pos, hrA_tr, hrA_span⟩ := reducedA_props ctx.ω
  obtain ⟨E, p0, p1, hE1, hE2, hp0_nn, hp1_nn, hrA_diag⟩ := exists_orthonormal_eigenbasis_psd_qubit rA hrA_pos
  have hBE := basisProj_props E ⟨hE1, hE2⟩
  have hp_sum : p0 + p1 = 1 := by
    have hT := congrArg Matrix.trace hrA_diag
    rw [hrA_tr, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hBE.2.2.2.1 0, hBE.2.2.2.1 1,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add] at hT
    exact_mod_cast hT.symm
  -- Neither eigenvalue can be 0 (otherwise ω is supported on a single pure A-ray, making ω a product!)
  have hNoZeroEig : ∀ (a : Qubit), (if a = 0 then p0 else p1) ≠ 0 := by
    intro a ha0
    let a' : Qubit := if a = 0 then 1 else 0
    have hpa' : (if a' = 0 then p0 else p1) = 1 := by
      rcases qubit_eq_zero_or_one' a with rfl | rfl <;> simp [a'] at ha0 ⊢ <;> linarith
    have hrA_eq : rA = E * diagProj2 a' * Eᴴ := by
      rw [hrA_diag]
      rcases qubit_eq_zero_or_one' a with rfl | rfl <;> simp [a'] at ha0 hpa' ⊢ <;> simp [ha0, hpa']
    -- Show ((E * diagProj2 a * Eᴴ) ⊗ₖ 1) * ω = 0, so ω = (E * diagProj2 a' * Eᴴ) ⊗ₖ rB!
    have hQa_tr0 : Matrix.trace (((E * diagProj2 a * Eᴴ) ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix) = 0 := by
      have hT : Matrix.trace (((E * diagProj2 a * Eᴴ) ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix) =
          Matrix.trace ((E * diagProj2 a * Eᴴ) * rA) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        simp only [Fin.sum_univ_two, rA, Matrix.add_apply, blockA]
        simp [mul_add, add_mul]; ring
      rw [hT, hrA_eq, hBE.2.2.1 a a', if_neg (by rcases qubit_eq_zero_or_one' a with rfl | rfl <;> simp [a']),
        Matrix.trace_zero]
    let Pa : CMatrix Path Path := (E * diagProj2 a * Eᴴ) ⊗ₖ (1 : CMatrix Qubit Qubit)
    let Pa' : CMatrix Path Path := (E * diagProj2 a' * Eᴴ) ⊗ₖ (1 : CMatrix Qubit Qubit)
    have hPa_H : Pa.IsHermitian := by
      dsimp only [Pa]; rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, (hBE.1 a).eq, Matrix.conjTranspose_one]
    have hPa_2 : Pa * Pa = Pa := by
      dsimp only [Pa]; rw [← Matrix.mul_kronecker_mul, hBE.2.2.1 a a, if_pos rfl, Matrix.one_mul]
    have hKill : Pa * ctx.ω.matrix * Pa = 0 := by
      apply eq_zero_of_posSemidef_trace_zero _ (by simpa only [hPa_H.eq] using ctx.ω.positive.mul_mul_conjTranspose_same Pa)
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPa_2]; exact hQa_tr0
    -- Even better: Pa * ω = 0 because (Pa * ω)ᴴ * (Pa * ω) has trace 0!
    -- Actually, use isPSDProductSum_of_left_proj_support? Even simpler: ω = Pa' * ω * Pa'!
    have hSupp : Pa' * ctx.ω.matrix * Pa' = ctx.ω.matrix := by
      have hPa_left : Pa * ctx.ω.matrix = 0 := by
        -- Use √ω or simply: for every x, ⟨x, Pa ω Pa x⟩ = 0 ⟹ ω (Pa x) = 0 (since ω ≥ 0)!
        -- Or: for any y, ‖Pa ω y‖² = ... wait: (Pa ω)(Pa ω)ᴴ = Pa ω² Pa ≤ Tr(ω) Pa ω Pa = 0!
        have hDiff : (ctx.ω.matrix - ctx.ω.matrix * ctx.ω.matrix).PosSemidef := by
          let hHerm := ctx.ω.positive.isHermitian
          let U : CMatrix Path Path := (hHerm.eigenvectorUnitary : CMatrix Path Path)
          let d := hHerm.eigenvalues
          have hd_nn : ∀ i, 0 ≤ d i := ctx.ω.positive.eigenvalues_nonneg
          have hU1 : Uᴴ * U = 1 := by
            simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
          have hd_sum : ∑ i : Path, d i = 1 := by
            have hTr := congrArg Matrix.trace hHerm.spectral_theorem
            simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hTr
            rw [ctx.ω.trace_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul,
              Matrix.trace_diagonal] at hTr
            simpa [Complex.ofReal_re] using (congrArg Complex.re hTr).symm
          have hd_le1 : ∀ i, d i ≤ 1 := fun i => by
            have h := Finset.single_le_sum (fun j _ => hd_nn j) (Finset.mem_univ i); linarith
          have hEq : ctx.ω.matrix = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := by
            simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hHerm.spectral_theorem
          have hSq : ctx.ω.matrix * ctx.ω.matrix = U * Matrix.diagonal (fun i => ((d i * d i : ℝ) : ℂ)) * Uᴴ := by
            rw [hEq]
            calc U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ * (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ)
                = U * (Matrix.diagonal (fun i => (d i : ℂ)) * (Uᴴ * U) * Matrix.diagonal (fun i => (d i : ℂ))) * Uᴴ := by
                    simp only [Matrix.mul_assoc]
              _ = U * Matrix.diagonal (fun i => ((d i * d i : ℝ) : ℂ)) * Uᴴ := by
                    rw [hU1, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
                    congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Complex.ofReal_mul]
          have hSub : ctx.ω.matrix - ctx.ω.matrix * ctx.ω.matrix =
              U * Matrix.diagonal (fun i => ((d i - d i * d i : ℝ) : ℂ)) * Uᴴ := by
            rw [hSq, hEq, ← Matrix.sub_mul, ← Matrix.mul_sub]
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
          rw [hSub]
          have hDpos : (Matrix.diagonal (fun i : Path => ((d i - d i * d i : ℝ) : ℂ))).PosSemidef :=
            Matrix.posSemidef_diagonal_iff.mpr fun i => by
              rw [Complex.nonneg_iff]
              exact ⟨by simp only [Complex.ofReal_re]; nlinarith [hd_nn i, hd_le1 i], by simp⟩
          exact hDpos.mul_mul_conjTranspose_same U
        have hLe : (Pa * ctx.ω.matrix * Pa - (Pa * ctx.ω.matrix) * (Pa * ctx.ω.matrix)ᴴ).PosSemidef := by
          have hEq : Pa * ctx.ω.matrix * Pa - (Pa * ctx.ω.matrix) * (Pa * ctx.ω.matrix)ᴴ =
              Pa * (ctx.ω.matrix - ctx.ω.matrix * ctx.ω.matrix) * Paᴴ := by
            rw [Matrix.conjTranspose_mul, hPa_H.eq, ctx.ω.positive.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul]
            simp only [Matrix.mul_assoc]
          rw [hEq]; exact hDiff.mul_mul_conjTranspose_same Pa
        rw [hKill, zero_sub] at hLe
        -- Now -((Pa * ω) * (Pa * ω)ᴴ) ≥ 0 AND (Pa * ω) * (Pa * ω)ᴴ ≥ 0 ⟹ Tr = 0 ⟹ Pa * ω = 0!
        apply eq_zero_of_trace_conjTranspose_mul_eq_zero
        rw [Matrix.trace_mul_comm]
        have hP1Pos : ((Pa * ctx.ω.matrix) * (Pa * ctx.ω.matrix)ᴴ).PosSemidef := by
          simpa only [Matrix.mul_one] using Matrix.PosSemidef.one.mul_mul_conjTranspose_same (Pa * ctx.ω.matrix)
        have hP1 := hP1Pos.trace_nonneg
        have hP2 := hLe.trace_nonneg
        rw [Matrix.trace_neg] at hP2
        rw [Complex.nonneg_iff] at hP1 hP2
        simp only [Complex.neg_re, Complex.neg_im] at hP2
        exact Complex.ext (by simp only [Complex.zero_re]; linarith) (by simp only [Complex.zero_im]; linarith)
      have hPa_right : ctx.ω.matrix * Pa = 0 := by
        have h := congrArg Matrix.conjTranspose hPa_left
        rw [Matrix.conjTranspose_mul, hPa_H.eq, ctx.ω.positive.isHermitian.eq, Matrix.conjTranspose_zero] at h
        exact h
      have hSumP : Pa' + Pa = 1 := by
        dsimp only [Pa', Pa]; rw [← Matrix.add_kronecker]
        have hS : E * diagProj2 a' * Eᴴ + E * diagProj2 a * Eᴴ = 1 := by
          rcases qubit_eq_zero_or_one' a with rfl | rfl
          · dsimp only [a']; rw [if_pos rfl, add_comm]; exact hBE.2.2.2.2
          · dsimp only [a']; rw [if_neg (by decide)]; exact hBE.2.2.2.2
        rw [hS, Matrix.one_kronecker_one]
      have hPa' : Pa' = 1 - Pa := eq_sub_of_add_eq hSumP
      rw [hPa', Matrix.sub_mul, Matrix.one_mul, hPa_left, sub_zero, Matrix.mul_sub, Matrix.mul_one, hPa_right, sub_zero]
    -- Now extract rB = ∑ a1 a2, star (E a1 a') * E a2 a' * blockB ... and show ω = (E |a'⟩⟨a'| Eᴴ) ⊗ₖ rB!
    let rB : CMatrix Qubit Qubit := fun b1 b2 =>
      ∑ a1 : Qubit, ∑ a2 : Qubit, star (E a1 a') * ctx.ω.matrix (a1, b1) (a2, b2) * E a2 a'
    have hω_prod : ctx.ω.matrix = (E * diagProj2 a' * Eᴴ) ⊗ₖ rB := by
      rw [← hSupp]; ext ⟨a1, b1⟩ ⟨a2, b2⟩
      let Q := E * diagProj2 a' * Eᴴ
      have hPa'_eq : Pa' = Q ⊗ₖ (1 : CMatrix Qubit Qubit) := rfl
      rw [hPa'_eq]
      change (∑ x : Path, (∑ y : Path, (Q ⊗ₖ (1 : CMatrix Qubit Qubit)) (a1, b1) y * ctx.ω.matrix y x) *
        (Q ⊗ₖ (1 : CMatrix Qubit Qubit)) x (a2, b2)) = Q a1 a2 * rB b1 b2
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, rB,
        mul_diagProj2_mul_conjTranspose, Q]
      rw [Finset.sum_comm, Finset.sum_eq_single b2]
      · simp only [ite_true, mul_one]
        trans (∑ x1 : Qubit, (∑ y1 : Qubit, E a1 a' * star (E y1 a') * ctx.ω.matrix (y1, b1) (x1, b2)) *
            (E x1 a' * star (E a2 a')))
        · refine Finset.sum_congr rfl fun x1 _ => ?_
          congr 1; rw [Finset.sum_comm, Finset.sum_eq_single b1]
          · simp
          · intro d _ hd; apply Finset.sum_eq_zero; intro y1 _; simp [Ne.symm hd]
          · intro h; exact (h (Finset.mem_univ b1)).elim
        · simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun x1 _ => by ring
      · intro d _ hd; apply Finset.sum_eq_zero; intro x1 _; simp [hd]
      · intro h; exact (h (Finset.mem_univ b2)).elim
    have hrB_pos : rB.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun y => ?_⟩
      · ext b1 b2; simp only [Matrix.conjTranspose_apply, rB, star_sum, star_mul', star_star]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
        have hH := congrFun (congrFun ctx.ω.positive.isHermitian.eq (a1, b1)) (a2, b2)
        simp only [Matrix.conjTranspose_apply] at hH; rw [hH]; ring
      · let z : Path → ℂ := fun p => E p.1 a' * y p.2
        have hz := ctx.ω.positive.dotProduct_mulVec_nonneg z
        have hEq : star y ⬝ᵥ rB.mulVec y = star z ⬝ᵥ ctx.ω.matrix.mulVec z := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, rB, z, Fintype.sum_prod_type,
            Fin.sum_univ_two, star_mul']
          ring
        rw [hEq]; exact hz
    have hrB_tr : Matrix.trace rB = 1 := by
      have hT := congrArg Matrix.trace hω_prod
      rw [ctx.ω.trace_one, trace_kronecker_eq, hBE.2.2.2.1 a', one_mul] at hT; exact hT.symm
    exact hNotProd ⟨E * diagProj2 a' * Eᴴ, rB, hBE.2.1 a', hrB_pos, hBE.2.2.2.1 a', hrB_tr, hω_prod⟩
  have hp0_pos : 0 < p0 := lt_of_le_of_ne hp0_nn (Ne.symm (by simpa using hNoZeroEig 0))
  have hp1_pos : 0 < p1 := lt_of_le_of_ne hp1_nn (Ne.symm (by simpa using hNoZeroEig 1))
  refine ⟨⟨E, p0, p1, hE1, hE2, hp0_pos, hp1_pos, hp_sum, hrA_diag⟩, ?_⟩
  -- Now branch on IsClassicalA ctx.ω.matrix!
  by_cases hCls : IsClassicalA ctx.ω.matrix
  · -- Classical A: use the orthonormal classical basis EA directly!
    obtain ⟨EA, τ, hEA, hτ, hω_cls⟩ := hCls
    let u : Qubit → Qubit → ℂ := fun i a => EA a i
    have hu_orth : ∀ i j : Qubit, star (u i) ⬝ᵥ u j = if i = j then 1 else 0 := by
      intro i j
      have h := congrFun (congrFun hEA.1 i) j
      simpa [u, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.one_apply] using h
    have hu_proj : ∀ i : Qubit, Matrix.vecMulVec (u i) (star (u i)) = EA * diagProj2 i * EAᴴ := by
      intro i; ext a1 a2; rw [mul_diagProj2_mul_conjTranspose]; rfl
    -- Show τ 0 and τ 1 are linearly independent (otherwise ω is a product!)
    have hτ_li : ∀ c0 c1 : ℂ, c0 • τ 0 + c1 • τ 1 = 0 → c0 = 0 ∧ c1 = 0 := by
      intro c0 c1 hlin
      by_contra hne
      push_neg at hne
      have hProd : IsProductState ctx.ω.matrix := by
        -- Either τ 0 = 0, or τ 1 = 0, or τ 1 = μ • τ 0!
        by_cases hc0 : c0 = 0
        · have hc1 : c1 ≠ 0 := hne hc0
          have hτ1 : τ 1 = 0 := by
            rw [hc0, zero_smul, zero_add] at hlin
            exact (smul_eq_zero.mp hlin).resolve_left hc1
          have hω1 : ctx.ω.matrix = (EA * diagProj2 0 * EAᴴ) ⊗ₖ τ 0 := by
            rw [hω_cls, Fin.sum_univ_two, hτ1, Matrix.kronecker_zero, add_zero]
          have hT0 : Matrix.trace (τ 0) = 1 := by
            have hT := congrArg Matrix.trace hω1
            rw [ctx.ω.trace_one, trace_kronecker_eq, (basisProj_props EA hEA).2.2.2.1 0, one_mul] at hT
            exact hT.symm
          exact ⟨EA * diagProj2 0 * EAᴴ, τ 0, (basisProj_props EA hEA).2.1 0, hτ 0,
            (basisProj_props EA hEA).2.2.2.1 0, hT0, hω1⟩
        · have hτ0 : τ 0 = (-c1 / c0) • τ 1 := by
            have h1 : c0 • τ 0 = (-c1) • τ 1 := by
              rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hlin
            calc τ 0 = c0⁻¹ • (c0 • τ 0) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
              _ = (-c1 / c0) • τ 1 := by rw [h1, smul_smul]; ring_nf
          have hω1 : ctx.ω.matrix = (((-c1 / c0) • (EA * diagProj2 0 * EAᴴ) + EA * diagProj2 1 * EAᴴ)) ⊗ₖ τ 1 := by
            rw [hω_cls, Fin.sum_univ_two, hτ0, Matrix.kronecker_smul, ← Matrix.smul_kronecker,
              ← Matrix.add_kronecker]
          -- Trace τ 1 must be nonzero since Tr ω = 1!
          have hTr1_ne : Matrix.trace (τ 1) ≠ 0 := by
            intro h0
            have hT := congrArg Matrix.trace hω1
            rw [ctx.ω.trace_one, trace_kronecker_eq, h0, mul_zero] at hT
            exact one_ne_zero hT
          let t1 : ℝ := (Matrix.trace (τ 1)).re
          have ht1_nn := (hτ 1).trace_nonneg
          rw [Complex.nonneg_iff] at ht1_nn
          have ht1_pos : 0 < t1 := by
            have hne0 : t1 ≠ 0 := fun h0 => hTr1_ne (Complex.ext h0 ht1_nn.2.symm)
            exact lt_of_le_of_ne ht1_nn.1 (Ne.symm hne0)
          have hTr1_eq : Matrix.trace (τ 1) = (t1 : ℂ) := Complex.ext rfl ht1_nn.2.symm
          let sB : CMatrix Qubit Qubit := ((t1⁻¹ : ℝ) : ℂ) • τ 1
          have hsB_pos : sB.PosSemidef := by
            simpa only [sB, Complex.real_smul] using (hτ 1).smul (inv_nonneg.mpr ht1_pos.le)
          have hsB_tr : Matrix.trace sB = 1 := by
            simp only [sB, Matrix.trace_smul, hTr1_eq, smul_eq_mul]
            exact_mod_cast inv_mul_cancel₀ ht1_pos.ne'
          let sA : CMatrix Qubit Qubit := (t1 : ℂ) • ((-c1 / c0) • (EA * diagProj2 0 * EAᴴ) + EA * diagProj2 1 * EAᴴ)
          have hω2 : ctx.ω.matrix = sA ⊗ₖ sB := by
            dsimp only [sA, sB]
            rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
              show (t1 : ℂ) * ((t1⁻¹ : ℝ) : ℂ) = 1 from by exact_mod_cast mul_inv_cancel₀ ht1_pos.ne', one_smul]
            exact hω1
          have hsA_eq : sA = rA := by
            ext a1 a2
            have h := congrFun (congrFun (congrArg partialTraceRight hω2) a1) a2
            have hPT : partialTraceRight (sA ⊗ₖ sB) = Matrix.trace sB • sA := by
              ext x y
              simp only [partialTraceRight, Matrix.trace, Matrix.diag_apply, Matrix.kroneckerMap_apply,
                Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
              ring
            have hrA_pt : partialTraceRight ctx.ω.matrix = rA := by
              ext x y; simp [rA, partialTraceRight, blockA, Fin.sum_univ_two]
            rw [hrA_pt, hPT, hsB_tr, one_smul] at h; exact h.symm
          exact ⟨rA, sB, hrA_pos, hsB_pos, hrA_tr, hsB_tr, hsA_eq ▸ hω2⟩
      exact hNotProd hProd
    -- Since τ 0, τ 1 are linearly independent 2×2 matrices, there exist dual functionals on (b1, b2) isolating each!
    have hInSpan_u : ∀ i : Qubit, InSpanA ctx.ω.matrix (Matrix.vecMulVec (u i) (star (u i))) := by
      have hBlk : ∀ b1 b2 : Qubit,
          blockA ctx.ω.matrix b1 b2 = τ 0 b1 b2 • (EA * diagProj2 0 * EAᴴ) + τ 1 b1 b2 • (EA * diagProj2 1 * EAᴴ) := by
        intro b1 b2; ext a1 a2
        simp [blockA, hω_cls, Fin.sum_univ_two, Matrix.kroneckerMap_apply, mul_comm]
      -- Pick (b1, b2) and (d1, d2) with det [[τ 0 b1 b2, τ 1 b1 b2], [τ 0 d1 d2, τ 1 d1 d2]] ≠ 0!
      have hExistDet : ∃ (p q : Path), τ 0 p.1 p.2 * τ 1 q.1 q.2 - τ 1 p.1 p.2 * τ 0 q.1 q.2 ≠ 0 := by
        by_contra h; push_neg at h
        have hτ0_ne : ∃ p : Path, τ 0 p.1 p.2 ≠ 0 := by
          by_contra h0; push_neg at h0
          have hZ : τ 0 = 0 := by ext i j; exact h0 (i, j)
          exact one_ne_zero (hτ_li 1 0 (by simp [hZ])).1
        obtain ⟨p, hp⟩ := hτ0_ne
        have hDep : (-(τ 1 p.1 p.2)) • τ 0 + (τ 0 p.1 p.2) • τ 1 = 0 := by
          ext i j
          have hij := sub_eq_zero.mp (h p (i, j))
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
          linear_combination hij
        exact hp (hτ_li _ _ hDep).2
      obtain ⟨p, q, hdet⟩ := hExistDet
      let Δ := τ 0 p.1 p.2 * τ 1 q.1 q.2 - τ 1 p.1 p.2 * τ 0 q.1 q.2
      intro i; rw [hu_proj i]
      rcases qubit_eq_zero_or_one' i with rfl | rfl
      · have hEq : EA * diagProj2 0 * EAᴴ =
            (τ 1 q.1 q.2 / Δ) • blockA ctx.ω.matrix p.1 p.2 + (-(τ 1 p.1 p.2) / Δ) • blockA ctx.ω.matrix q.1 q.2 := by
          rw [hBlk p.1 p.2, hBlk q.1 q.2]
          ext a1 a2; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          field_simp [Δ, hdet]; ring
        rw [hEq]; exact inSpanA_add (inSpanA_smul _ (inSpanA_blockA _ _ _)) (inSpanA_smul _ (inSpanA_blockA _ _ _))
      · have hEq : EA * diagProj2 1 * EAᴴ =
            (-(τ 0 q.1 q.2) / Δ) • blockA ctx.ω.matrix p.1 p.2 + (τ 0 p.1 p.2 / Δ) • blockA ctx.ω.matrix q.1 q.2 := by
          rw [hBlk p.1 p.2, hBlk q.1 q.2]
          ext a1 a2; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          field_simp [Δ, hdet]; ring
        rw [hEq]; exact inSpanA_add (inSpanA_smul _ (inSpanA_blockA _ _ _)) (inSpanA_smul _ (inSpanA_blockA _ _ _))
    refine ⟨u, u, fun i => by simpa using hu_orth i i, hu_orth, hInSpan_u,
      fun _ => ⟨EA, τ, hEA.1, hEA.2, hτ, fun _ => rfl, fun _ => rfl, hω_cls⟩⟩
  · -- Non-classical A: find H ∈ InSpanA Hermitian not proportional to rA, diagonalize rA^{-1/2} H rA^{-1/2}!
    have hExistH : ∃ H : CMatrix Qubit Qubit, InSpanA ctx.ω.matrix H ∧ H.IsHermitian ∧ ∀ c : ℂ, H ≠ c • rA := by
      by_contra hAll
      push_neg at hAll
      -- Every element of InSpanA is a sum of two Hermitian elements H1 = (Y+Yᴴ)/2, H2 = (i(Y-Yᴴ))/2!
      have hAllProp : ∀ Y : CMatrix Qubit Qubit, InSpanA ctx.ω.matrix Y → ∃ c : ℂ, Y = c • rA := by
        intro Y hY
        have hYadj := inSpanA_conjTranspose ctx.ω.positive.isHermitian hY
        let H1 := ((2 : ℂ)⁻¹) • (Y + Yᴴ)
        let H2 := ((2 : ℂ)⁻¹ * Complex.I) • (Y - Yᴴ)
        have hH1_span : InSpanA ctx.ω.matrix H1 := inSpanA_smul _ (inSpanA_add hY hYadj)
        have hH2_span : InSpanA ctx.ω.matrix H2 := inSpanA_smul _ (inSpanA_sub hY hYadj)
        have hH1_herm : H1.IsHermitian := by
          dsimp only [H1]; rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
            Matrix.conjTranspose_conjTranspose, add_comm]
          congr 1; simp
        have hH2_herm : H2.IsHermitian := by
          dsimp only [H2]; rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
            Matrix.conjTranspose_conjTranspose]
          ext i j; simp; ring
        obtain ⟨c1, hc1⟩ := hAll H1 hH1_span hH1_herm
        obtain ⟨c2, hc2⟩ := hAll H2 hH2_span hH2_herm
        refine ⟨c1 - Complex.I * c2, ?_⟩
        ext i j
        have h1 := congrFun (congrFun hc1 i) j
        have h2 := congrFun (congrFun hc2 i) j
        simp only [H1, H2, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul] at h1 h2 ⊢
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination h1 - Complex.I * h2 + ((2 : ℂ)⁻¹ * (Y i j - Yᴴ i j)) * hI2
      choose cB hcB using fun b1 b2 => hAllProp (blockA ctx.ω.matrix b1 b2) (inSpanA_blockA _ b1 b2)
      let rB : CMatrix Qubit Qubit := fun b1 b2 => cB b1 b2
      have hω_prod : ctx.ω.matrix = rA ⊗ₖ rB := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        have h := congrFun (congrFun (hcB b1 b2) a1) a2
        simpa [blockA, rB, Matrix.kroneckerMap_apply, mul_comm] using h
      have hrB_pos : rB.PosSemidef := by
        -- rB = partialTraceLeft (rA ⊗ rB) / Tr rA = partialTraceLeft ω (since Tr rA = 1)!
        have hEq : rB = partialTraceRight (swapPathMatrix ctx.ω.matrix) := by
          ext b1 b2
          simp only [partialTraceRight, swapPathMatrix, Matrix.submatrix_apply, Equiv.prodComm_apply,
            Prod.swap_prod_mk, hω_prod, Matrix.kroneckerMap_apply, ← Finset.sum_mul]
          have hT : ∑ a : Qubit, rA a a = 1 := by simpa [Matrix.trace] using hrA_tr
          rw [hT, one_mul]
        rw [hEq]
        exact partialTraceRight_posSemidef (ctx.ω.reindex (Equiv.prodComm Qubit Qubit)).positive
      have hrB_tr : Matrix.trace rB = 1 := by
        have hT := congrArg Matrix.trace hω_prod
        rw [ctx.ω.trace_one, trace_kronecker_eq, hrA_tr, one_mul] at hT; exact hT.symm
      exact hNotProd ⟨rA, rB, hrA_pos, hrB_pos, hrA_tr, hrB_tr, hω_prod⟩
    obtain ⟨H, hH_span, hH_herm, hH_not_prop⟩ := hExistH
    -- Construct rA^{1/2} and rA^{-1/2} explicitly from E, √p0, √p1!
    let s0 : ℝ := Real.sqrt p0
    let s1 : ℝ := Real.sqrt p1
    have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr hp0_pos
    have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr hp1_pos
    let Dhalf : CMatrix Qubit Qubit := Matrix.diagonal fun i => if i = 0 then (s0 : ℂ) else (s1 : ℂ)
    let Dinv : CMatrix Qubit Qubit := Matrix.diagonal fun i => if i = 0 then (s0⁻¹ : ℂ) else (s1⁻¹ : ℂ)
    let S : CMatrix Qubit Qubit := E * Dhalf * Eᴴ
    let Sinv : CMatrix Qubit Qubit := E * Dinv * Eᴴ
    have hDhalf_H : Dhalfᴴ = Dhalf := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Dhalf]
    have hDinv_H : Dinvᴴ = Dinv := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Dinv]
    have hS_H : Sᴴ = S := by
      dsimp only [S]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hDhalf_H, Matrix.mul_assoc]
    have hSinv_H : Sinvᴴ = Sinv := by
      dsimp only [Sinv]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hDinv_H, Matrix.mul_assoc]
    have hSSinv : S * Sinv = 1 := by
      dsimp only [S, Sinv]
      have hDD : Dhalf * Dinv = 1 := by
        dsimp only [Dhalf, Dinv]; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; ext i; rcases qubit_eq_zero_or_one' i with rfl | rfl
        · simp only [ite_true]; exact mul_inv_cancel₀ (by exact_mod_cast hs0_pos.ne')
        · simp only [show (1 : Qubit) ≠ 0 by decide, ite_false]; exact mul_inv_cancel₀ (by exact_mod_cast hs1_pos.ne')
      calc E * Dhalf * Eᴴ * (E * Dinv * Eᴴ) = E * (Dhalf * (Eᴴ * E) * Dinv) * Eᴴ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hE1, Matrix.mul_one, hDD, Matrix.mul_one, hE2]
    have hSinvS : Sinv * S = 1 := mul_eq_one_comm.mp hSSinv
    have hS_sq : S * S = rA := by
      dsimp only [S]
      have hDD : Dhalf * Dhalf = (p0 : ℂ) • diagProj2 0 + (p1 : ℂ) • diagProj2 1 := by
        dsimp only [Dhalf]; rw [Matrix.diagonal_mul_diagonal]
        ext i j; rcases qubit_eq_zero_or_one' i with rfl | rfl <;> rcases qubit_eq_zero_or_one' j with rfl | rfl <;>
          simp [diagProj2, s0, s1]
        · exact_mod_cast Real.mul_self_sqrt hp0_pos.le
        · exact_mod_cast Real.mul_self_sqrt hp1_pos.le
      calc E * Dhalf * Eᴴ * (E * Dhalf * Eᴴ) = E * (Dhalf * (Eᴴ * E) * Dhalf) * Eᴴ := by simp only [Matrix.mul_assoc]
        _ = E * ((p0 : ℂ) • diagProj2 0 + (p1 : ℂ) • diagProj2 1) * Eᴴ := by rw [hE1, Matrix.mul_one, hDD]
        _ = rA := by rw [hrA_diag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
    -- Diagonalize Hermitian M := Sinv * H * Sinv!
    let M : CMatrix Qubit Qubit := Sinv * H * Sinv
    have hM_herm : M.IsHermitian := by
      simp only [M, Matrix.IsHermitian, Matrix.conjTranspose_mul, hSinv_H, hH_herm.eq, Matrix.mul_assoc]
    let F : CMatrix Qubit Qubit := (hM_herm.eigenvectorUnitary : CMatrix Qubit Qubit)
    let μ := hM_herm.eigenvalues
    have hF1 : Fᴴ * F = 1 := by
      simpa [F, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM_herm.eigenvectorUnitary
    have hF2 : F * Fᴴ = 1 := mul_eq_one_comm.mp hF1
    have hM_diag : M = (μ 0 : ℂ) • (F * diagProj2 0 * Fᴴ) + (μ 1 : ℂ) • (F * diagProj2 1 * Fᴴ) := by
      have hspec : M = F * Matrix.diagonal (fun i => (μ i : ℂ)) * Fᴴ := by
        simpa [F, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hM_herm.spectral_theorem
      have hD : Matrix.diagonal (fun i : Qubit => (μ i : ℂ)) = (μ 0 : ℂ) • diagProj2 0 + (μ 1 : ℂ) • diagProj2 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2]
      rw [hspec, hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
    have hμ_ne : μ 0 ≠ μ 1 := by
      intro heq
      have hM_sc : M = (μ 0 : ℂ) • 1 := by
        rw [hM_diag, heq, ← smul_add, (basisProj_props F ⟨hF1, hF2⟩).2.2.2.2]
      apply hH_not_prop (μ 0 : ℂ)
      calc H = S * M * S := by
            dsimp only [M]; calc H = (S * Sinv) * H * (Sinv * S) := by rw [hSSinv, hSinvS, Matrix.one_mul, Matrix.mul_one]
              _ = S * (Sinv * H * Sinv) * S := by simp only [Matrix.mul_assoc]
        _ = (μ 0 : ℂ) • rA := by rw [hM_sc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hS_sq]
    -- Define unnormalized v_i = S * F * e_i, normalized u_i = n_i⁻¹ • v_i, dual w_i = n_i • (Sinv * F * e_i)!
    let v : Qubit → Qubit → ℂ := fun i a => (S * F) a i
    have hv_norm_pos : ∀ i : Qubit, 0 < (star (v i) ⬝ᵥ v i).re ∧ (star (v i) ⬝ᵥ v i).im = 0 := by
      intro i
      have hEq : star (v i) ⬝ᵥ v i = ((S * F)ᴴ * (S * F)) i i := by
        simp only [v, dotProduct, Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      have hSF_eq : (S * F)ᴴ * (S * F) = Fᴴ * rA * F := by
        rw [Matrix.conjTranspose_mul, hS_H]
        calc Fᴴ * S * (S * F) = Fᴴ * (S * S) * F := by simp only [Matrix.mul_assoc]
          _ = Fᴴ * rA * F := by rw [hS_sq]
      rw [hEq, hSF_eq]
      have hPos : (Fᴴ * rA * F).PosSemidef := by
        simpa only [Matrix.conjTranspose_conjTranspose] using hrA_pos.mul_mul_conjTranspose_same Fᴴ
      have hDiagNN := hPos.diag_nonneg (i := i)
      rw [Complex.nonneg_iff] at hDiagNN
      refine ⟨lt_of_le_of_ne hDiagNN.1 (Ne.symm ?_), hDiagNN.2.symm⟩
      intro h0
      have hZero : star (v i) ⬝ᵥ v i = 0 := by rw [hEq, hSF_eq]; exact Complex.ext h0 hDiagNN.2.symm
      have hv0 : v i = 0 := by
        funext a
        have hSum : ∑ k : Qubit, Complex.normSq (v i k) = 0 := by
          have hRe := congrArg Complex.re hZero
          simpa [dotProduct, Complex.star_def, Complex.mul_conj] using hRe
        have hA : Complex.normSq (v i a) = 0 :=
          le_antisymm (hSum ▸ Finset.single_le_sum (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ a))
            (Complex.normSq_nonneg _)
        exact Complex.normSq_eq_zero.mp hA
      -- Contradicts S * F invertible!
      have h2 : (Fᴴ * (Sinv * (S * F))) i i = 1 := by
        rw [← Matrix.mul_assoc Sinv, hSinvS, Matrix.one_mul, hF1]; simp
      have h3 : (Fᴴ * (Sinv * (S * F))) i i = 0 := by
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero; intro a _
        rw [Matrix.mul_apply]; apply mul_eq_zero_of_right
        apply Finset.sum_eq_zero; intro b _
        have hv0b : (S * F) b i = 0 := congrFun hv0 b
        rw [hv0b, mul_zero]
      rw [h3] at h2; exact zero_ne_one h2
    let normv : Qubit → ℝ := fun i => Real.sqrt (star (v i) ⬝ᵥ v i).re
    have hnormv_pos : ∀ i, 0 < normv i := fun i => Real.sqrt_pos.mpr (hv_norm_pos i).1
    let u : Qubit → Qubit → ℂ := fun i a => ((normv i)⁻¹ : ℂ) * v i a
    let w : Qubit → Qubit → ℂ := fun i a => (normv i : ℂ) * (Sinv * F) a i
    have hu_norm : ∀ i, star (u i) ⬝ᵥ u i = 1 := by
      intro i
      have hEq : star (u i) ⬝ᵥ u i = (((normv i)⁻¹ * (normv i)⁻¹ : ℝ) : ℂ) * (star (v i) ⬝ᵥ v i) := by
        simp only [u, dotProduct, Pi.star_apply, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal,
          Complex.ofReal_mul, Complex.ofReal_inv, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hEq, Complex.ext_iff]
      have hv_eq : star (v i) ⬝ᵥ v i = ((star (v i) ⬝ᵥ v i).re : ℂ) := Complex.ext rfl (hv_norm_pos i).2
      rw [hv_eq]
      have hSq : normv i * normv i = (star (v i) ⬝ᵥ v i).re := Real.mul_self_sqrt (hv_norm_pos i).1.le
      constructor
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re]
        rw [← hSq]; field_simp [(hnormv_pos i).ne']
      · simp
    have hwu : ∀ i j : Qubit, star (w i) ⬝ᵥ u j = if i = j then 1 else 0 := by
      intro i j
      have hEq : star (w i) ⬝ᵥ u j = ((normv i * (normv j)⁻¹ : ℝ) : ℂ) * ((Sinv * F)ᴴ * (S * F)) i j := by
        have hMatProd : ((Sinv * F)ᴴ * (S * F)) i j = ∑ a : Qubit, star ((Sinv * F) a i) * (S * F) a j := rfl
        rw [hMatProd]
        simp only [w, u, v, dotProduct, Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
          Complex.ofReal_mul, Complex.ofReal_inv, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      have hProd1 : (Sinv * F)ᴴ * (S * F) = 1 := by
        rw [Matrix.conjTranspose_mul, hSinv_H]
        calc Fᴴ * Sinv * (S * F) = Fᴴ * (Sinv * S) * F := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hSinvS, Matrix.mul_one, hF1]
      rw [hEq, hProd1, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp only [ite_true, mul_one]; exact_mod_cast mul_inv_cancel₀ (hnormv_pos i).ne'
      · simp [hij]
    -- Show |u i⟩⟨u i| ∈ InSpanA!
    have hInSpan_u : ∀ i : Qubit, InSpanA ctx.ω.matrix (Matrix.vecMulVec (u i) (star (u i))) := by
      have hA : ∀ i : Qubit, S * (F * diagProj2 i * Fᴴ) * S = Matrix.vecMulVec (v i) (star (v i)) := by
        intro i; ext a1 a2
        have hEq : S * (F * diagProj2 i * Fᴴ) * S = (S * F) * diagProj2 i * (S * F)ᴴ := by
          rw [Matrix.conjTranspose_mul, hS_H]; simp only [Matrix.mul_assoc]
        rw [hEq, mul_diagProj2_mul_conjTranspose]; rfl
      have hH_eq : H = (μ 0 : ℂ) • Matrix.vecMulVec (v 0) (star (v 0)) +
          (μ 1 : ℂ) • Matrix.vecMulVec (v 1) (star (v 1)) := by
        calc H = S * M * S := by
              dsimp only [M]; calc H = (S * Sinv) * H * (Sinv * S) := by rw [hSSinv, hSinvS, Matrix.one_mul, Matrix.mul_one]
                _ = S * (Sinv * H * Sinv) * S := by simp only [Matrix.mul_assoc]
          _ = (μ 0 : ℂ) • (S * (F * diagProj2 0 * Fᴴ) * S) + (μ 1 : ℂ) • (S * (F * diagProj2 1 * Fᴴ) * S) := by
                rw [hM_diag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
          _ = _ := by rw [hA 0, hA 1]
      have hrA_eq' : rA = Matrix.vecMulVec (v 0) (star (v 0)) + Matrix.vecMulVec (v 1) (star (v 1)) := by
        calc rA = S * (F * diagProj2 0 * Fᴴ + F * diagProj2 1 * Fᴴ) * S := by
              rw [(basisProj_props F ⟨hF1, hF2⟩).2.2.2.2, Matrix.mul_one, hS_sq]
          _ = _ := by rw [Matrix.mul_add, Matrix.add_mul, hA 0, hA 1]
      have hμ_diff : (μ 0 : ℂ) - (μ 1 : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hμ_ne
      have hv_span : ∀ i : Qubit, InSpanA ctx.ω.matrix (Matrix.vecMulVec (v i) (star (v i))) := by
        intro i; rcases qubit_eq_zero_or_one' i with rfl | rfl
        · have hEq : Matrix.vecMulVec (v 0) (star (v 0)) =
              (((μ 0 : ℂ) - (μ 1 : ℂ))⁻¹) • (H - (μ 1 : ℂ) • rA) := by
            rw [hH_eq, hrA_eq']; ext a1 a2
            simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            field_simp [hμ_diff]; ring
          rw [hEq]; exact inSpanA_smul _ (inSpanA_sub hH_span (inSpanA_smul _ hrA_span))
        · have hEq : Matrix.vecMulVec (v 1) (star (v 1)) =
              (((μ 0 : ℂ) - (μ 1 : ℂ))⁻¹) • ((μ 0 : ℂ) • rA - H) := by
            rw [hH_eq, hrA_eq']; ext a1 a2
            simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            field_simp [hμ_diff]; ring
          rw [hEq]; exact inSpanA_smul _ (inSpanA_sub (inSpanA_smul _ hrA_span) hH_span)
      intro i
      have hScale : Matrix.vecMulVec (u i) (star (u i)) =
          (((normv i)⁻¹ * (normv i)⁻¹ : ℝ) : ℂ) • Matrix.vecMulVec (v i) (star (v i)) := by
        ext a1 a2
        simp only [u, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul,
          star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_inv]; ring
      rw [hScale]; exact inSpanA_smul _ (hv_span i)
    exact ⟨u, w, hu_norm, hwu, hInSpan_u, fun h => (hCls h).elim⟩

/-- **Unified Crossed-Orbit Non-Diagonality (All Non-Product Ranks 2, 3, 4):**
For any non-product `ω` and linearly independent rays `u 0, u 1` (`|u i⟩⟨u i| ∈ InSpanA`),
the crossed temporal blocks `LA 0 * blockA ω b1 b2 * (LA 1)ᴴ` CANNOT all lie in `span{|u 0⟩⟨u 0|, |u 1⟩⟨u 1|}`! -/
theorem no_crossed_diag_in_two_rays {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (u w : Qubit → Qubit → ℂ)
    (hwu : ∀ i j, star (w i) ⬝ᵥ u j = if i = j then 1 else 0)
    (hu_span : ∀ i, InSpanA ctx.ω.matrix (Matrix.vecMulVec (u i) (star (u i))))
    (hDiag : ∀ b1 b2 : Qubit, ∃ c0 c1 : ℂ,
      ctx.LA 0 * blockA ctx.ω.matrix b1 b2 * (ctx.LA 1)ᴴ =
        c0 • Matrix.vecMulVec (u 0) (star (u 0)) + c1 • Matrix.vecMulVec (u 1) (star (u 1))) :
    False := by
  let U : CMatrix Qubit Qubit := Matrix.of fun a i => u i a
  let W : CMatrix Qubit Qubit := Matrix.of fun a i => w i a
  have hWU : Wᴴ * U = 1 := by
    ext i j; simpa [U, W, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.one_apply] using hwu i j
  have hUW : U * Wᴴ = 1 := mul_eq_one_comm.mp hWU
  have hL0 := ctx.hLA_unit 0
  have hL1 := ctx.hLA_unit 1
  -- Show any Y ∈ InSpanA has LA 0 * Y * LA 1ᴴ ∈ span{|u 0⟩⟨u 0|, |u 1⟩⟨u 1|}!
  have hDiagSpan : ∀ Y : CMatrix Qubit Qubit, InSpanA ctx.ω.matrix Y →
      ∃ c0 c1 : ℂ, ctx.LA 0 * Y * (ctx.LA 1)ᴴ =
        c0 • Matrix.vecMulVec (u 0) (star (u 0)) + c1 • Matrix.vecMulVec (u 1) (star (u 1)) := by
    rintro Y ⟨c, rfl⟩
    choose c0 c1 hc using hDiag
    refine ⟨∑ b1 : Qubit, ∑ b2 : Qubit, c b1 b2 * c0 b1 b2, ∑ b1 : Qubit, ∑ b2 : Qubit, c b1 b2 * c1 b1 b2, ?_⟩
    simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hc, smul_add, smul_smul,
      Finset.sum_add_distrib, Finset.sum_smul]
  -- Extract coefficients for M_i = LA 0 * |u i⟩⟨u i| * LA 1ᴴ!
  have hM : ∀ i : Qubit, ∃ a0 a1 : ℂ,
      ctx.LA 0 * Matrix.vecMulVec (u i) (star (u i)) * (ctx.LA 1)ᴴ =
        a0 • Matrix.vecMulVec (u 0) (star (u 0)) + a1 • Matrix.vecMulVec (u 1) (star (u 1)) :=
    fun i => hDiagSpan _ (hu_span i)
  choose a0 a1 ha using hM
  -- Show |u i⟩⟨u i| = U * diagProj2 i * Uᴴ, so Wᴴ * (c0 |u 0⟩⟨u 0| + c1 |u 1⟩⟨u 1|) * W = diag(c0, c1)!
  have hProjU : ∀ i : Qubit, Matrix.vecMulVec (u i) (star (u i)) = U * diagProj2 i * Uᴴ := by
    intro i; ext x y; rw [mul_diagProj2_mul_conjTranspose]; rfl
  -- Show each M_i has rank 1, hence a0 i * a1 i = 0!
  have hProd0 : ∀ i : Qubit, a0 i * a1 i = 0 := by
    intro i
    have hEq := ha i
    let v0 := (ctx.LA 0).mulVec (u i)
    let v1 := (ctx.LA 1).mulVec (u i)
    have hLHS : ctx.LA 0 * Matrix.vecMulVec (u i) (star (u i)) * (ctx.LA 1)ᴴ = Matrix.vecMulVec v0 (star v1) := by
      ext x y
      simp only [v0, v1, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul']
      ring
    have hConj : Wᴴ * Matrix.vecMulVec v0 (star v1) * W =
        Matrix.vecMulVec (Wᴴ.mulVec v0) (star (Wᴴ.mulVec v1)) := by
      ext x y
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul', star_star]
      ring
    have hRHS : Wᴴ * (a0 i • Matrix.vecMulVec (u 0) (star (u 0)) + a1 i • Matrix.vecMulVec (u 1) (star (u 1))) * W =
        a0 i • diagProj2 0 + a1 i • diagProj2 1 := by
      rw [hProjU 0, hProjU 1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul]
      have hC : ∀ j : Qubit, Wᴴ * (U * diagProj2 j * Uᴴ) * W = diagProj2 j := fun j => by
        calc Wᴴ * (U * diagProj2 j * Uᴴ) * W = (Wᴴ * U) * diagProj2 j * (Wᴴ * U)ᴴ := by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
          _ = diagProj2 j := by rw [hWU, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      rw [hC 0, hC 1]
    have hDiagEq : Matrix.vecMulVec (Wᴴ.mulVec v0) (star (Wᴴ.mulVec v1)) = a0 i • diagProj2 0 + a1 i • diagProj2 1 := by
      rw [← hConj, ← hLHS, hEq, hRHS]
    have h00 := congrFun (congrFun hDiagEq 0) 0
    have h11 := congrFun (congrFun hDiagEq 1) 1
    have h01 := congrFun (congrFun hDiagEq 0) 1
    have h10 := congrFun (congrFun hDiagEq 1) 0
    simp only [Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply, diagProj2, Matrix.single_apply,
      smul_eq_mul, ite_true, show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, ite_false,
      and_self, and_true, and_false, mul_one, mul_zero, add_zero, zero_add] at h00 h11 h01 h10
    calc a0 i * a1 i = (Wᴴ.mulVec v0 0 * star (Wᴴ.mulVec v1) 0) * (Wᴴ.mulVec v0 1 * star (Wᴴ.mulVec v1) 1) := by
          rw [← h00, ← h11]
      _ = (Wᴴ.mulVec v0 0 * star (Wᴴ.mulVec v1) 1) * (Wᴴ.mulVec v0 1 * star (Wᴴ.mulVec v1) 0) := by ring
      _ = 0 := by rw [h01, h10, mul_zero]
  -- Next: show (a0 0, a1 0) and (a0 1, a1 1) are linearly independent, so {M 0, M 1} spans { |u 0⟩⟨u 0|, |u 1⟩⟨u 1| }!
  have hDetM : a0 0 * a1 1 - a1 0 * a0 1 ≠ 0 := by
    intro h0
    -- Either a0 0 = a1 0 = 0 (impossible since M 0 ≠ 0!), or M 1 is a scalar multiple of M 0!
    have hM_ne0 : ∀ i : Qubit, a0 i ≠ 0 ∨ a1 i ≠ 0 := by
      intro i; by_contra h; push_neg at h
      have hZ := ha i; rw [h.1, h.2, zero_smul, zero_smul, add_zero] at hZ
      have hU0 : Matrix.vecMulVec (u i) (star (u i)) = 0 := by
        calc Matrix.vecMulVec (u i) (star (u i))
            = (ctx.LA 0)ᴴ * (ctx.LA 0 * Matrix.vecMulVec (u i) (star (u i)) * (ctx.LA 1)ᴴ) * ctx.LA 1 := by
                calc _ = ((ctx.LA 0)ᴴ * ctx.LA 0) * Matrix.vecMulVec (u i) (star (u i)) * ((ctx.LA 1)ᴴ * ctx.LA 1) := by
                      rw [hL0.1, hL1.1, Matrix.one_mul, Matrix.mul_one]
                  _ = _ := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hZ, Matrix.mul_zero, Matrix.zero_mul]
      have h1 : (Wᴴ * (U * diagProj2 i * Uᴴ) * W) i i = 1 := by
        have hC : Wᴴ * (U * diagProj2 i * Uᴴ) * W = diagProj2 i := by
          calc Wᴴ * (U * diagProj2 i * Uᴴ) * W = (Wᴴ * U) * diagProj2 i * (Wᴴ * U)ᴴ := by
                rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
            _ = diagProj2 i := by rw [hWU, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
        rw [hC]; simp [diagProj2]
      rw [← hProjU i, hU0, Matrix.mul_zero, Matrix.zero_mul] at h1; exact zero_ne_one h1
    -- Linear dependence of (a0 0, a1 0) and (a0 1, a1 1) gives non-trivial α0 • M 0 + α1 • M 1 = 0!
    have hLin : ∃ α0 α1 : ℂ, (α0 ≠ 0 ∨ α1 ≠ 0) ∧
        α0 • (ctx.LA 0 * Matrix.vecMulVec (u 0) (star (u 0)) * (ctx.LA 1)ᴴ) +
        α1 • (ctx.LA 0 * Matrix.vecMulVec (u 1) (star (u 1)) * (ctx.LA 1)ᴴ) = 0 := by
      rcases hM_ne0 0 with h00 | h10
      · refine ⟨-(a0 1), a0 0, Or.inr h00, ?_⟩
        rw [ha 0, ha 1, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
        linear_combination Matrix.vecMulVec (u 1) (star (u 1)) x y * h0
      · refine ⟨-(a1 1), a1 0, Or.inr h10, ?_⟩
        rw [ha 0, ha 1, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
        linear_combination -(Matrix.vecMulVec (u 0) (star (u 0)) x y * h0)
    obtain ⟨α0, α1, hαne, hZ⟩ := hLin
    have hZ' : α0 • Matrix.vecMulVec (u 0) (star (u 0)) + α1 • Matrix.vecMulVec (u 1) (star (u 1)) = 0 := by
      have h1 : ctx.LA 0 * (α0 • Matrix.vecMulVec (u 0) (star (u 0)) + α1 • Matrix.vecMulVec (u 1) (star (u 1))) * (ctx.LA 1)ᴴ = 0 := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]; exact hZ
      calc α0 • Matrix.vecMulVec (u 0) (star (u 0)) + α1 • Matrix.vecMulVec (u 1) (star (u 1))
          = (ctx.LA 0)ᴴ * (ctx.LA 0 * (α0 • Matrix.vecMulVec (u 0) (star (u 0)) + α1 • Matrix.vecMulVec (u 1) (star (u 1))) * (ctx.LA 1)ᴴ) * ctx.LA 1 := by
              calc _ = ((ctx.LA 0)ᴴ * ctx.LA 0) * _ * ((ctx.LA 1)ᴴ * ctx.LA 1) := by rw [hL0.1, hL1.1, Matrix.one_mul, Matrix.mul_one]
                _ = _ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.zero_mul]
    have hDiag0 : Wᴴ * (α0 • Matrix.vecMulVec (u 0) (star (u 0)) + α1 • Matrix.vecMulVec (u 1) (star (u 1))) * W = 0 := by
      rw [hZ', Matrix.mul_zero, Matrix.zero_mul]
    rw [hProjU 0, hProjU 1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul] at hDiag0
    have hC : ∀ j : Qubit, Wᴴ * (U * diagProj2 j * Uᴴ) * W = diagProj2 j := fun j => by
      calc Wᴴ * (U * diagProj2 j * Uᴴ) * W = (Wᴴ * U) * diagProj2 j * (Wᴴ * U)ᴴ := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
        _ = diagProj2 j := by rw [hWU, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rw [hC 0, hC 1] at hDiag0
    have h00 := congrFun (congrFun hDiag0 0) 0
    have h11 := congrFun (congrFun hDiag0 1) 1
    simp [diagProj2] at h00 h11
    rcases hαne with h | h <;> exact h (by assumption)
  -- Therefore EVERY blockA ω b1 b2 lies in span{|u 0⟩⟨u 0|, |u 1⟩⟨u 1|}, so ω = ∑ i, |u i⟩⟨u i| ⊗ τ i with τ i ≥ 0!
  let τ : Qubit → CMatrix Qubit Qubit := fun i b1 b2 =>
    ∑ x : Qubit, ∑ y : Qubit, star (w i x) * ctx.ω.matrix (x, b1) (y, b2) * w i y
  have hτ_pos : ∀ i : Qubit, (τ i).PosSemidef := by
    intro i; rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun y => ?_⟩
    · ext b1 b2
      simp only [Matrix.conjTranspose_apply, τ, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
      have hH := congrFun (congrFun ctx.ω.positive.isHermitian.eq (x, b1)) (z, b2)
      simp only [Matrix.conjTranspose_apply] at hH; rw [hH]; ring
    · let v : Path → ℂ := fun p => w i p.1 * y p.2
      have hv := ctx.ω.positive.dotProduct_mulVec_nonneg v
      have hEq : star y ⬝ᵥ (τ i).mulVec y = star v ⬝ᵥ ctx.ω.matrix.mulVec v := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, τ, v, Fintype.sum_prod_type,
          Fin.sum_univ_two, star_mul']
        ring
      rw [hEq]; exact hv
  have hω_decomp : ctx.ω.matrix = ∑ i : Qubit, Matrix.vecMulVec (u i) (star (u i)) ⊗ₖ τ i := by
    have hBlkSpan : ∀ b1 b2 : Qubit, ∃ d0 d1 : ℂ,
        blockA ctx.ω.matrix b1 b2 = d0 • Matrix.vecMulVec (u 0) (star (u 0)) + d1 • Matrix.vecMulVec (u 1) (star (u 1)) := by
      intro b1 b2
      obtain ⟨c0, c1, hc⟩ := hDiag b1 b2
      let Δ := a0 0 * a1 1 - a1 0 * a0 1
      let d0 := (a1 1 * c0 - a0 1 * c1) / Δ
      let d1 := (-a1 0 * c0 + a0 0 * c1) / Δ
      refine ⟨d0, d1, ?_⟩
      have hEq : ctx.LA 0 * blockA ctx.ω.matrix b1 b2 * (ctx.LA 1)ᴴ =
          ctx.LA 0 * (d0 • Matrix.vecMulVec (u 0) (star (u 0)) + d1 • Matrix.vecMulVec (u 1) (star (u 1))) * (ctx.LA 1)ᴴ := by
        have hDist : ctx.LA 0 * (d0 • Matrix.vecMulVec (u 0) (star (u 0)) + d1 • Matrix.vecMulVec (u 1) (star (u 1))) * (ctx.LA 1)ᴴ =
            d0 • (ctx.LA 0 * Matrix.vecMulVec (u 0) (star (u 0)) * (ctx.LA 1)ᴴ) +
            d1 • (ctx.LA 0 * Matrix.vecMulVec (u 1) (star (u 1)) * (ctx.LA 1)ᴴ) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
        rw [hDist, hc, ha 0, ha 1]
        have hΔ : Δ ≠ 0 := hDetM
        ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, d0, d1]
        field_simp [hΔ]; dsimp only [Δ]; ring
      calc blockA ctx.ω.matrix b1 b2
          = (ctx.LA 0)ᴴ * (ctx.LA 0 * blockA ctx.ω.matrix b1 b2 * (ctx.LA 1)ᴴ) * ctx.LA 1 := by
              calc _ = ((ctx.LA 0)ᴴ * ctx.LA 0) * blockA ctx.ω.matrix b1 b2 * ((ctx.LA 1)ᴴ * ctx.LA 1) := by
                    rw [hL0.1, hL1.1, Matrix.one_mul, Matrix.mul_one]
                _ = _ := by simp only [Matrix.mul_assoc]
        _ = (ctx.LA 0)ᴴ * (ctx.LA 0 * (d0 • Matrix.vecMulVec (u 0) (star (u 0)) + d1 • Matrix.vecMulVec (u 1) (star (u 1))) * (ctx.LA 1)ᴴ) * ctx.LA 1 := by rw [hEq]
        _ = _ := by
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hL0.1, Matrix.one_mul, Matrix.mul_assoc, hL1.1, Matrix.mul_one]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    obtain ⟨d0, d1, hd⟩ := hBlkSpan b1 b2
    have hτ_val : ∀ i : Qubit, τ i b1 b2 = if i = 0 then d0 else d1 := by
      intro i
      have h1 : τ i b1 b2 = (Wᴴ * blockA ctx.ω.matrix b1 b2 * W) i i := by
        simp only [τ, W, blockA, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two]; ring
      rw [h1, hd, hProjU 0, hProjU 1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul]
      have hC : ∀ j : Qubit, Wᴴ * (U * diagProj2 j * Uᴴ) * W = diagProj2 j := fun j => by
        calc Wᴴ * (U * diagProj2 j * Uᴴ) * W = (Wᴴ * U) * diagProj2 j * (Wᴴ * U)ᴴ := by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
          _ = diagProj2 j := by rw [hWU, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      rw [hC 0, hC 1]
      rcases qubit_eq_zero_or_one' i with rfl | rfl <;> simp [diagProj2]
    have hEnt := congrFun (congrFun hd a1) a2
    simp only [blockA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hEnt
    simp only [Matrix.sum_apply, Fin.sum_univ_two, Matrix.kroneckerMap_apply, hτ_val 0, hτ_val 1,
      ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false]
    rw [hEnt]; ring
  -- Finally: for each i, since a0 i * a1 i = 0, LA 0 u_i and LA 1 u_i lie on the SAME ray!
  have hSameRay : ∀ i : Qubit, ∃ μ : ℂ, (ctx.LA 0).mulVec (u i) = μ • (ctx.LA 1).mulVec (u i) := by
    intro i
    have hEq := ha i
    -- Pick j ∈ {0, 1} such that M_i = α • |u j⟩⟨u j| with α ≠ 0!
    have hSingle : ∃ (j : Qubit) (α : ℂ), α ≠ 0 ∧
        ctx.LA 0 * Matrix.vecMulVec (u i) (star (u i)) * (ctx.LA 1)ᴴ = α • Matrix.vecMulVec (u j) (star (u j)) := by
      rcases mul_eq_zero.mp (hProd0 i) with h0 | h1
      · refine ⟨1, a1 i, ?_, by rw [hEq, h0, zero_smul, zero_add]⟩
        intro h1'
        have hDet0 : a0 0 * a1 1 - a1 0 * a0 1 = 0 := by
          rcases qubit_eq_zero_or_one' i with rfl | rfl <;> simp [h0, h1']
        exact hDetM hDet0
      · refine ⟨0, a0 i, ?_, by rw [hEq, h1, zero_smul, add_zero]⟩
        intro h0'
        have hDet0 : a0 0 * a1 1 - a1 0 * a0 1 = 0 := by
          rcases qubit_eq_zero_or_one' i with rfl | rfl <;> simp [h0', h1]
        exact hDetM hDet0
    obtain ⟨j, α, hα, hM_eq⟩ := hSingle
    -- Let v0 = LA 0 u_i, v1 = LA 1 u_i. Then |v0⟩⟨v1| = α • |u j⟩⟨u j|!
    let v0 := (ctx.LA 0).mulVec (u i)
    let v1 := (ctx.LA 1).mulVec (u i)
    have hVV : Matrix.vecMulVec v0 (star v1) = α • Matrix.vecMulVec (u j) (star (u j)) := by
      rw [← hM_eq]; ext x y
      simp only [v0, v1, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul']
      ring
    -- Apply to w j on right: (⟨v1, w j⟩) • v0 = α • u j (since ⟨u j, w j⟩ = 1)!
    -- Apply w j on left: (⟨w j, v0⟩) • star v1 = α • star (u j)!
    let cR : ℂ := star v1 ⬝ᵥ w j
    let cL : ℂ := star (w j) ⬝ᵥ v0
    have hR : cR • v0 = α • u j := by
      funext x
      have h1 : (Matrix.vecMulVec v0 (star v1)).mulVec (w j) x = (α • Matrix.vecMulVec (u j) (star (u j))).mulVec (w j) x := by
        rw [hVV]
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
        Pi.smul_apply, Pi.star_apply] at h1 ⊢
      have hSumL : ∑ y : Qubit, v0 x * star (v1 y) * w j y = cR * v0 x := by
        simp only [cR, dotProduct, Pi.star_apply, Fin.sum_univ_two]; ring
      have hSumR : ∑ y : Qubit, α * (u j x * star (u j y)) * w j y = α * u j x := by
        have h1' : star (u j) ⬝ᵥ w j = 1 := by
          have h := congrArg star (hwu j j)
          simp only [ite_true, star_one, dotProduct, Pi.star_apply, star_sum, star_mul', star_star] at h
          simpa [dotProduct, Pi.star_apply, mul_comm] using h
        calc ∑ y : Qubit, α * (u j x * star (u j y)) * w j y
            = α * u j x * (star (u j) ⬝ᵥ w j) := by
                simp only [dotProduct, Pi.star_apply, Fin.sum_univ_two]; ring
          _ = α * u j x := by rw [h1', mul_one]
      rw [hSumL, hSumR] at h1; exact h1
    have hL : star cL • v1 = star α • u j := by
      funext y
      have h1 : (Matrix.vecMulVec v0 (star v1))ᴴ.mulVec (w j) y = (α • Matrix.vecMulVec (u j) (star (u j)))ᴴ.mulVec (w j) y := by
        rw [hVV]
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
        Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Pi.star_apply,
        star_mul', star_star] at h1 ⊢
      have hSumL : ∑ x : Qubit, star (v0 x) * v1 y * w j x = star cL * v1 y := by
        simp only [cL, dotProduct, Pi.star_apply, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      have hSumR : ∑ x : Qubit, star α * (star (u j x) * u j y) * w j x = star α * u j y := by
        have h1' : star (u j) ⬝ᵥ w j = 1 := by
          have h := congrArg star (hwu j j)
          simp only [ite_true, star_one, dotProduct, Pi.star_apply, star_sum, star_mul', star_star] at h
          simpa [dotProduct, Pi.star_apply, mul_comm] using h
        calc ∑ x : Qubit, star α * (star (u j x) * u j y) * w j x
            = star α * u j y * (star (u j) ⬝ᵥ w j) := by
                simp only [dotProduct, Pi.star_apply, Fin.sum_univ_two]; ring
          _ = star α * u j y := by rw [h1', mul_one]
      rw [hSumL, hSumR] at h1; exact h1
    have hcR_ne : cR ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hR
      have hu_ne : u j ≠ 0 := by
        intro hz; have h := hwu j j; simp [hz] at h
      exact hu_ne ((smul_eq_zero.mp hR.symm).resolve_left hα)
    refine ⟨(α / star α) * (star cL / cR), ?_⟩
    funext a
    have hRa := congrFun hR a
    have hLa := congrFun hL a
    simp only [Pi.smul_apply, smul_eq_mul] at hRa hLa ⊢
    have hαs : star α ≠ 0 := star_ne_zero.mpr hα
    field_simp [hcR_ne, hαs]
    linear_combination star α * hRa - α * hLa
  exact ctx.hTO_not_same_ray_A u τ hτ_pos hω_decomp hSameRay

/-- **Crossed Annihilator Dimension ≤ 1 (All Non-Product Ranks 2, 3, 4):**
Any two matrices `H1, H2` satisfying `CrossedAnn ctx` are linearly dependent! -/
theorem crossed_span_annihilator_rank_le_one {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (hNotProd : ¬ IsProductState ctx.ω.matrix)
    (H1 H2 : CMatrix Qubit Qubit) (h1 : CrossedAnn ctx H1) (h2 : CrossedAnn ctx H2) :
    ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ α • H1 + β • H2 = 0 := by
  obtain ⟨_, u, w, _, hwu, hu_span, _⟩ := nonproduct_two_pure_rays ctx hNotProd
  -- Find (b1, b2) such that Y2 := LA 0 * blockA ω b1 b2 * LA 1ᴴ ∉ span{|u 0⟩⟨u 0|, |u 1⟩⟨u 1|}!
  have hExistY2 : ∃ b1 b2 : Qubit, ∀ c0 c1 : ℂ,
      ctx.LA 0 * blockA ctx.ω.matrix b1 b2 * (ctx.LA 1)ᴴ ≠
        c0 • Matrix.vecMulVec (u 0) (star (u 0)) + c1 • Matrix.vecMulVec (u 1) (star (u 1)) := by
    by_contra h; push_neg at h
    exact no_crossed_diag_in_two_rays ctx u w hwu hu_span h
  obtain ⟨b1, b2, hY2_not_diag⟩ := hExistY2
  let Y2 := ctx.LA 0 * blockA ctx.ω.matrix b1 b2 * (ctx.LA 1)ᴴ
  let U : CMatrix Qubit Qubit := Matrix.of fun a i => u i a
  let W : CMatrix Qubit Qubit := Matrix.of fun a i => w i a
  have hWU : Wᴴ * U = 1 := by
    ext i j; simpa [U, W, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.one_apply] using hwu i j
  have hUW : U * Wᴴ = 1 := mul_eq_one_comm.mp hWU
  have hUH : Uᴴ * W = 1 := by
    have h := congrArg Matrix.conjTranspose hWU
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h
  have hWH : W * Uᴴ = 1 := mul_eq_one_comm.mp hUH
  -- Write M_k := Uᴴ * H_k * U and Z := Wᴴ * Y2 * W!
  let M1 := Uᴴ * H1 * U
  let M2 := Uᴴ * H2 * U
  let Z := Wᴴ * Y2 * W
  have hDiag0 : ∀ (H : CMatrix Qubit Qubit), CrossedAnn ctx H →
      (Uᴴ * H * U) 0 0 = 0 ∧ (Uᴴ * H * U) 1 1 = 0 ∧ Matrix.trace ((Uᴴ * H * U) * Z) = 0 := by
    intro H hH
    have hDiagEntry : ∀ i : Qubit, (Uᴴ * H * U) i i = Matrix.trace (H * Matrix.vecMulVec (u i) (star (u i))) := by
      intro i
      have hP : Matrix.vecMulVec (u i) (star (u i)) = U * diagProj2 i * Uᴴ := by
        ext x y; rw [mul_diagProj2_mul_conjTranspose]; rfl
      rw [hP]
      calc (Uᴴ * H * U) i i = Matrix.trace (diagProj2 i * (Uᴴ * H * U)) := by
            fin_cases i <;> simp [Matrix.trace, Matrix.mul_apply, diagProj2, Fin.sum_univ_two]
        _ = Matrix.trace ((diagProj2 i * (Uᴴ * H)) * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (U * (diagProj2 i * (Uᴴ * H))) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((U * diagProj2 i * Uᴴ) * H) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (H * (U * diagProj2 i * Uᴴ)) := Matrix.trace_mul_comm _ _
    refine ⟨by rw [hDiagEntry 0]; exact trace_eq_zero_of_crossedAnn_inSpanA ctx hH (hu_span 0),
            by rw [hDiagEntry 1]; exact trace_eq_zero_of_crossedAnn_inSpanA ctx hH (hu_span 1), ?_⟩
    calc Matrix.trace ((Uᴴ * H * U) * (Wᴴ * Y2 * W))
        = Matrix.trace (Uᴴ * (H * (U * Wᴴ) * Y2 * W)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((H * Y2 * W) * Uᴴ) := by rw [hUW, Matrix.mul_one, Matrix.trace_mul_comm]
      _ = Matrix.trace (H * Y2 * (W * Uᴴ)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (H * Y2) := by rw [hWH, Matrix.mul_one]
      _ = 0 := by simpa [Y2] using hH 1 b1 b2
  have hZ_off : Z 0 1 ≠ 0 ∨ Z 1 0 ≠ 0 := by
    by_contra h; push_neg at h
    apply hY2_not_diag (Z 0 0) (Z 1 1)
    have hZ_diag : Z = Z 0 0 • diagProj2 0 + Z 1 1 • diagProj2 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagProj2, h.1, h.2]
    have hP : ∀ i : Qubit, U * diagProj2 i * Uᴴ = Matrix.vecMulVec (u i) (star (u i)) := by
      intro i; ext x y; rw [mul_diagProj2_mul_conjTranspose]; rfl
    calc Y2 = (U * Wᴴ) * Y2 * (W * Uᴴ) := by rw [hUW, hWH, Matrix.one_mul, Matrix.mul_one]
      _ = U * Z * Uᴴ := by dsimp only [Z]; simp only [Matrix.mul_assoc]
      _ = Z 0 0 • (U * diagProj2 0 * Uᴴ) + Z 1 1 • (U * diagProj2 1 * Uᴴ) := by
            conv_lhs => rw [hZ_diag]
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
      _ = _ := by rw [hP 0, hP 1]
  obtain ⟨h100, h111, h1Z⟩ := hDiag0 H1 h1
  obtain ⟨h200, h211, h2Z⟩ := hDiag0 H2 h2
  change M1 0 0 = 0 at h100
  change M1 1 1 = 0 at h111
  change M2 0 0 = 0 at h200
  change M2 1 1 = 0 at h211
  have hEq1 : M1 0 1 * Z 1 0 + M1 1 0 * Z 0 1 = 0 := by
    change Matrix.trace (M1 * Z) = 0 at h1Z
    simpa [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, h100, h111] using h1Z
  have hEq2 : M2 0 1 * Z 1 0 + M2 1 0 * Z 0 1 = 0 := by
    change Matrix.trace (M2 * Z) = 0 at h2Z
    simpa [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, h200, h211] using h2Z
  -- Since (Z 0 1, Z 1 0) ≠ (0, 0), M1 0 1 * M2 1 0 - M1 1 0 * M2 0 1 = 0!
  have hDet : M1 0 1 * M2 1 0 - M1 1 0 * M2 0 1 = 0 := by
    rcases hZ_off with h01 | h10
    · have h : (M1 0 1 * M2 1 0 - M1 1 0 * M2 0 1) * Z 0 1 = 0 := by
        linear_combination M1 0 1 * hEq2 - M2 0 1 * hEq1
      exact (mul_eq_zero.mp h).resolve_right h01
    · have h : (M1 0 1 * M2 1 0 - M1 1 0 * M2 0 1) * Z 1 0 = 0 := by
        linear_combination M2 1 0 * hEq1 - M1 1 0 * hEq2
      exact (mul_eq_zero.mp h).resolve_right h10
  have hMLin : ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ α • M1 + β • M2 = 0 := by
    by_cases h1a : M1 0 1 ≠ 0
    · refine ⟨-(M2 0 1), M1 0 1, Or.inr h1a, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [h100, h111, h200, h211]
      · ring
      · linear_combination hDet
    · by_cases h1b : M1 1 0 ≠ 0
      · refine ⟨-(M2 1 0), M1 1 0, Or.inr h1b, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [h100, h111, h200, h211]
        · linear_combination -hDet
        · ring
      · push_neg at h1a h1b
        refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [h100, h111, h1a, h1b]
  obtain ⟨α, β, hne, hMZ⟩ := hMLin
  refine ⟨α, β, hne, ?_⟩
  calc α • H1 + β • H2
      = (W * Uᴴ) * (α • H1 + β • H2) * (U * Wᴴ) := by rw [hWH, hUW, Matrix.one_mul, Matrix.mul_one]
    _ = W * (α • M1 + β • M2) * Wᴴ := by
          dsimp only [M1, M2]
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hMZ, Matrix.mul_zero, Matrix.zero_mul]

/-! #### Subsection 4.2: P7018 Frobenius Finite-Sum Spectator Norm Lemma -/

/-- Unitary invariance of the finite-sum Frobenius squared norm of a linear map `Λ : CMatrix B B → CMatrix Qubit Qubit`
under two-sided unitary pre-composition `X ↦ V * X * Wᴴ`. -/
private theorem frobenius_sum_unitary_invariant {B : Type} [Fintype B] [DecidableEq B]
    (Λ : CMatrix B B → CMatrix Qubit Qubit)
    (hAdd : ∀ X Y, Λ (X + Y) = Λ X + Λ Y)
    (hSmul : ∀ (c : ℂ) X, Λ (c • X) = c • Λ X)
    (V W : CMatrix B B) (hV : V * Vᴴ = 1) (hW : W * Wᴴ = 1) :
    (∑ r : B, ∑ s : B, Matrix.trace ((Λ (V * Matrix.single r s 1 * Wᴴ))ᴴ * Λ (V * Matrix.single r s 1 * Wᴴ))) =
    (∑ r : B, ∑ s : B, Matrix.trace ((Λ (Matrix.single r s 1))ᴴ * Λ (Matrix.single r s 1))) := by
  have hLinSum : ∀ (f : B → CMatrix B B), Λ (∑ i, f i) = ∑ i, Λ (f i) := by
    intro f
    induction (Finset.univ : Finset B) using Finset.cons_induction with
    | empty =>
      have h0 : Λ 0 = 0 := by simpa using hSmul 0 0
      simpa using h0
    | cons a s ha ih => rw [Finset.sum_cons, hAdd, ih, Finset.sum_cons]
  have hExpand : ∀ r s : B,
      Λ (V * Matrix.single r s 1 * Wᴴ) =
        ∑ p : B, ∑ q : B, (V p r * star (W q s)) • Λ (Matrix.single p q 1) := by
    intro r s
    have hMat : V * Matrix.single r s 1 * Wᴴ =
        ∑ p : B, ∑ q : B, (V p r * star (W q s)) • Matrix.single p q 1 := by
      ext p q
      simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single r]
        · simp only [ite_true, and_self, mul_one]
          symm
          rw [Finset.sum_eq_single p]
          · rw [Finset.sum_eq_single q]
            · simp
            · intro q' _ hq'; simp [hq']
            · intro h; exact (h (Finset.mem_univ q)).elim
          · intro p' _ hp'; apply Finset.sum_eq_zero; intro q' _; simp [hp']
          · intro h; exact (h (Finset.mem_univ p)).elim
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact (h (Finset.mem_univ r)).elim
      · intro y _ hy; apply mul_eq_zero_of_left; apply Finset.sum_eq_zero; intro x _; simp [Ne.symm hy]
      · intro h; exact (h (Finset.mem_univ s)).elim
    rw [hMat, hLinSum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hLinSum]
    refine Finset.sum_congr rfl fun q _ => hSmul _ _
  simp_rw [hExpand, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  -- Swap sums: bring ∑ p1 q1 p2 q2 outside ∑ r s!
  trans (∑ p1 : B, ∑ q1 : B, ∑ p2 : B, ∑ q2 : B,
      ((V * Vᴴ) p2 p1 * star ((W * Wᴴ) q2 q1)) *
        Matrix.trace ((Λ (Matrix.single p1 q1 1))ᴴ * Λ (Matrix.single p2 q2 1)))
  · have hIn : ∀ r s : B,
        (∑ p1 : B, ∑ q1 : B, ∑ p2 : B, ∑ q2 : B,
          star (V p1 r * star (W q1 s)) * ((V p2 r * star (W q2 s)) *
            Matrix.trace ((Λ (Matrix.single p1 q1 1))ᴴ * Λ (Matrix.single p2 q2 1)))) =
        ∑ p1 : B, ∑ q1 : B, ∑ p2 : B, ∑ q2 : B,
          (V p2 r * star (V p1 r)) * (star (W q2 s) * W q1 s) *
            Matrix.trace ((Λ (Matrix.single p1 q1 1))ᴴ * Λ (Matrix.single p2 q2 1)) := by
      intro r s
      refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun q1 _ =>
        Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun q2 _ => ?_
      simp only [star_mul', star_star]; ring
    simp_rw [hIn]
    -- Commute (r, s) inside (p1, q1, p2, q2) cleanly via nested Finset.sum_comm!
    trans (∑ p1 : B, ∑ q1 : B, ∑ p2 : B, ∑ q2 : B, ∑ r : B, ∑ s : B,
        (V p2 r * star (V p1 r)) * (star (W q2 s) * W q1 s) *
          Matrix.trace ((Λ (Matrix.single p1 q1 1))ᴴ * Λ (Matrix.single p2 q2 1)))
    · trans (∑ r : B, ∑ p1 : B, ∑ q1 : B, ∑ p2 : B, ∑ q2 : B, ∑ s : B,
          (V p2 r * star (V p1 r)) * (star (W q2 s) * W q1 s) *
            Matrix.trace ((Λ (Matrix.single p1 q1 1))ᴴ * Λ (Matrix.single p2 q2 1)))
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q1 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p2 _ => Finset.sum_comm
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q1 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p2 _ => Finset.sum_comm
    · refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun q1 _ =>
        Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun q2 _ => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
  · simp_rw [hV, hW, Matrix.one_apply]
    refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun q1 _ => ?_
    rw [Finset.sum_eq_single p1]
    · rw [Finset.sum_eq_single q1]
      · simp
      · intro q2 _ hq2; simp [hq2]
      · intro h; exact (h (Finset.mem_univ q1)).elim
    · intro p2 _ hp2; apply Finset.sum_eq_zero; intro q2 _; simp [hp2]
    · intro h; exact (h (Finset.mem_univ p1)).elim

/-- **P7018 Two-Spectator Frobenius Norm Law:**
If two linear maps `Λ 0, Λ 1 : CMatrix B B → CMatrix Qubit Qubit` satisfy
`p 0 j • Λ 0 (V 0 j * X * (W 0 j)ᴴ) + p 1 j • Λ 1 (V 1 j * X * (W 1 j)ᴴ) = 0` for `j = 0, 1`
with `p i j ≥ 0` and `p 0 0 * p 1 1 ≠ p 0 1 * p 1 0` (non-product classical probability array!),
then BOTH `Λ 0 = 0` and `Λ 1 = 0` identically! -/
theorem p7018_two_spectator_zero {B : Type} [Fintype B] [DecidableEq B]
    (Λ : Qubit → CMatrix B B → CMatrix Qubit Qubit)
    (hAdd : ∀ i X Y, Λ i (X + Y) = Λ i X + Λ i Y)
    (hSmul : ∀ i (c : ℂ) X, Λ i (c • X) = c • Λ i X)
    (p : Qubit → Qubit → ℝ) (hp_nn : ∀ i j, 0 ≤ p i j)
    (hp_det : p 0 0 * p 1 1 ≠ p 0 1 * p 1 0)
    (V W : Qubit → Qubit → CMatrix B B)
    (hV : ∀ i j, V i j * (V i j)ᴴ = 1) (hW : ∀ i j, W i j * (W i j)ᴴ = 1)
    (hEq : ∀ j : Qubit, ∀ X : CMatrix B B,
      (p 0 j : ℂ) • Λ 0 (V 0 j * X * (W 0 j)ᴴ) + (p 1 j : ℂ) • Λ 1 (V 1 j * X * (W 1 j)ᴴ) = 0) :
    ∀ (i : Qubit) (X : CMatrix B B), Λ i X = 0 := by
  let N : Qubit → ℝ := fun i =>
    (∑ r : B, ∑ s : B, Matrix.trace ((Λ i (Matrix.single r s 1))ᴴ * Λ i (Matrix.single r s 1))).re
  have hN_nn : ∀ i : Qubit, 0 ≤ N i := by
    intro i; dsimp only [N]
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun r _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun s _ => ?_
    have hP := (Matrix.posSemidef_conjTranspose_mul_self (Λ i (Matrix.single r s 1))).trace_nonneg
    rw [Complex.nonneg_iff] at hP; exact hP.1
  have hNormEq : ∀ j : Qubit, (p 0 j * p 0 j) * N 0 = (p 1 j * p 1 j) * N 1 := by
    intro j
    have hTerm : ∀ r s : B,
        ((p 0 j * p 0 j : ℝ) : ℂ) * Matrix.trace ((Λ 0 (V 0 j * Matrix.single r s 1 * (W 0 j)ᴴ))ᴴ *
            Λ 0 (V 0 j * Matrix.single r s 1 * (W 0 j)ᴴ)) =
        ((p 1 j * p 1 j : ℝ) : ℂ) * Matrix.trace ((Λ 1 (V 1 j * Matrix.single r s 1 * (W 1 j)ᴴ))ᴴ *
            Λ 1 (V 1 j * Matrix.single r s 1 * (W 1 j)ᴴ)) := by
      intro r s
      have h1 : (p 0 j : ℂ) • Λ 0 (V 0 j * Matrix.single r s 1 * (W 0 j)ᴴ) =
          -((p 1 j : ℂ) • Λ 1 (V 1 j * Matrix.single r s 1 * (W 1 j)ᴴ)) :=
        eq_neg_of_add_eq_zero_left (hEq j (Matrix.single r s 1))
      have h2 := congrArg (fun M : CMatrix Qubit Qubit => Matrix.trace (Mᴴ * M)) h1
      simp only [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h2
      simpa [mul_assoc, Complex.ofReal_mul] using h2
    have hSum : ((p 0 j * p 0 j : ℝ) : ℂ) *
          (∑ r : B, ∑ s : B, Matrix.trace ((Λ 0 (Matrix.single r s 1))ᴴ * Λ 0 (Matrix.single r s 1))) =
        ((p 1 j * p 1 j : ℝ) : ℂ) *
          (∑ r : B, ∑ s : B, Matrix.trace ((Λ 1 (Matrix.single r s 1))ᴴ * Λ 1 (Matrix.single r s 1))) := by
      rw [← frobenius_sum_unitary_invariant (Λ 0) (hAdd 0) (hSmul 0) (V 0 j) (W 0 j) (hV 0 j) (hW 0 j),
          ← frobenius_sum_unitary_invariant (Λ 1) (hAdd 1) (hSmul 1) (V 1 j) (W 1 j) (hV 1 j) (hW 1 j)]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => hTerm r s
    have hRe := congrArg Complex.re hSum
    simpa [N, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hRe
  have hDetSq : (p 0 0 * p 0 0) * (p 1 1 * p 1 1) ≠ (p 0 1 * p 0 1) * (p 1 0 * p 1 0) := by
    intro hSq; apply hp_det
    have h1 : (p 0 0 * p 1 1 - p 0 1 * p 1 0) * (p 0 0 * p 1 1 + p 0 1 * p 1 0) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with hsub | hadd
    · exact sub_eq_zero.mp hsub
    · have ha : 0 ≤ p 0 0 * p 1 1 := mul_nonneg (hp_nn 0 0) (hp_nn 1 1)
      have hb : 0 ≤ p 0 1 * p 1 0 := mul_nonneg (hp_nn 0 1) (hp_nn 1 0)
      linarith
  have hN0 : N 0 = 0 := by
    have h0 := hNormEq 0; have h1 := hNormEq 1
    have hProd : ((p 0 0 * p 0 0) * (p 1 1 * p 1 1) - (p 0 1 * p 0 1) * (p 1 0 * p 1 0)) * N 0 = 0 := by
      linear_combination (p 1 1 * p 1 1) * h0 - (p 1 0 * p 1 0) * h1
    exact (mul_eq_zero.mp hProd).resolve_left (sub_ne_zero.mpr hDetSq)
  have hN1 : N 1 = 0 := by
    have h0 := hNormEq 0; have h1 := hNormEq 1
    have hProd : ((p 0 0 * p 0 0) * (p 1 1 * p 1 1) - (p 0 1 * p 0 1) * (p 1 0 * p 1 0)) * N 1 = 0 := by
      linear_combination (p 0 1 * p 0 1) * h0 - (p 0 0 * p 0 0) * h1
    exact (mul_eq_zero.mp hProd).resolve_left (sub_ne_zero.mpr hDetSq)
  have hEach0 : ∀ (i : Qubit) (r s : B), Λ i (Matrix.single r s 1) = 0 := by
    intro i r s
    have hNi : N i = 0 := by rcases qubit_eq_zero_or_one' i with rfl | rfl <;> assumption
    have hTrRe : (Matrix.trace ((Λ i (Matrix.single r s 1))ᴴ * Λ i (Matrix.single r s 1))).re = 0 := by
      have hTermNN : ∀ a b : B, 0 ≤ (Matrix.trace ((Λ i (Matrix.single a b 1))ᴴ * Λ i (Matrix.single a b 1))).re :=
        fun a b => (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
      have hSum0 : ∑ a : B, ∑ b : B, (Matrix.trace ((Λ i (Matrix.single a b 1))ᴴ * Λ i (Matrix.single a b 1))).re = 0 := by
        simpa [N, Complex.re_sum] using hNi
      have hRow0 : ∑ b : B, (Matrix.trace ((Λ i (Matrix.single r b 1))ᴴ * Λ i (Matrix.single r b 1))).re = 0 :=
        le_antisymm (hSum0 ▸ Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hTermNN a b) (Finset.mem_univ r))
          (Finset.sum_nonneg fun b _ => hTermNN r b)
      exact le_antisymm (hRow0 ▸ Finset.single_le_sum (fun b _ => hTermNN r b) (Finset.mem_univ s)) (hTermNN r s)
    have hTrIm := (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (Λ i (Matrix.single r s 1))).trace_nonneg).2
    exact eq_zero_of_trace_conjTranspose_mul_eq_zero _ (Complex.ext hTrRe hTrIm.symm)
  intro i X
  have hLinSum : ∀ (f : B → CMatrix B B), Λ i (∑ k, f k) = ∑ k, Λ i (f k) := by
    intro f
    induction (Finset.univ : Finset B) using Finset.cons_induction with
    | empty => simpa using hSmul i 0 0
    | cons a s ha ih => rw [Finset.sum_cons, hAdd i, ih, Finset.sum_cons]
  have hX : X = ∑ r : B, ∑ s : B, X r s • Matrix.single r s 1 := by
    ext r s; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · simp
      · intro s' _ hs'; simp [hs']
      · intro h; exact (h (Finset.mem_univ s)).elim
    · intro r' _ hr'; apply Finset.sum_eq_zero; intro s' _; simp [hr']
    · intro h; exact (h (Finset.mem_univ r)).elim
  rw [hX, hLinSum]
  apply Finset.sum_eq_zero; intro r _
  rw [hLinSum]
  apply Finset.sum_eq_zero; intro s _
  rw [hSmul i, hEach0 i r s, smul_zero]

/-! #### Subsection 4.3: P7006 Exclusion of Bare Complete Order Transfers (All Non-Product Ranks 2, 3, 4) -/

/-- Helper: powers of `sharedTemporalOp LA LB` act as `((LA c)^n ⊗ (LB c)^n) ⊗ orderProj c`. -/
private theorem sharedTemporalOp_pow {B : Type} [Fintype B] [DecidableEq B]
    (LA LB : Qubit → CMatrix Qubit Qubit) (n : ℕ) :
    (sharedTemporalOp (B := B) LA LB) ^ n =
      sharedTemporalOp (B := B) (fun c => (LA c) ^ n) (fun c => (LB c) ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero, sharedTemporalOp, Matrix.one_kronecker_one, Fin.sum_univ_two,
      ← Matrix.kronecker_add, orderProj_add_sum]
  | succ k ih =>
    rw [pow_succ, ih, sharedTemporalOp, sharedTemporalOp, sharedTemporalOp]
    simp only [Fin.sum_univ_two, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
      orderProj_mul, ite_true, show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide,
      ite_false, Matrix.kronecker_zero, add_zero, zero_add, pow_succ]

/-- Helper: `sharedTemporalOp LA LB ^ n ∈ ctx.G` for all `n : ℕ`. -/
private theorem sharedTemporalOp_pow_mem_G {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (n : ℕ) : (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n ∈ ctx.G := by
  induction n with
  | zero => simpa using ctx.hG_one
  | succ k ih => rw [pow_succ]; exact ctx.hG_mul _ ih _ ctx.hD_mem

/-- Helper: tensor Gram scaling lemma: if `(H0 ⊗ₖ K0)` is unitary (`(H0 ⊗ₖ K0)ᴴ * (H0 ⊗ₖ K0) = 1`),
then there exist unitaries `H, K` with `H = c • H0` (`c ≠ 0`) and `H ⊗ₖ K = H0 ⊗ₖ K0`. -/
private theorem tensor_gram_unitary_rescale {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (H0 : CMatrix Qubit Qubit) (K0 : CMatrix B B)
    (hU : (H0 ⊗ₖ K0)ᴴ * (H0 ⊗ₖ K0) = 1) :
    ∃ (c : ℝ) (H : CMatrix Qubit Qubit) (K : CMatrix B B),
      0 < c ∧ H = (c : ℂ) • H0 ∧
      (Hᴴ * H = 1 ∧ H * Hᴴ = 1) ∧ (Kᴴ * K = 1 ∧ K * Kᴴ = 1) ∧ H ⊗ₖ K = H0 ⊗ₖ K0 := by
  have hProd : (H0ᴴ * H0) ⊗ₖ (K0ᴴ * K0) = (1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix B B) := by
    rw [Matrix.mul_kronecker_mul, ← Matrix.conjTranspose_kronecker, hU, Matrix.one_kronecker_one]
  obtain ⟨s0⟩ := (inferInstance : Nonempty B)
  have hDiag : (H0ᴴ * H0) 0 0 * (K0ᴴ * K0) s0 s0 = 1 := by
    have h := congrFun (congrFun hProd (0, s0)) (0, s0)
    simpa [Matrix.kroneckerMap_apply] using h
  have hKnn := (Matrix.posSemidef_conjTranspose_mul_self K0).diag_nonneg (i := s0)
  rw [Complex.nonneg_iff] at hKnn
  let κ : ℝ := ((K0ᴴ * K0) s0 s0).re
  have hκ_pos : 0 < κ := by
    have hne : (K0ᴴ * K0) s0 s0 ≠ 0 := fun hz => by rw [hz, mul_zero] at hDiag; exact zero_ne_one hDiag
    exact lt_of_le_of_ne hKnn.1 (Ne.symm fun h0 => hne (Complex.ext h0 hKnn.2.symm))
  have hKeq : (K0ᴴ * K0) s0 s0 = (κ : ℂ) := Complex.ext rfl hKnn.2.symm
  let c : ℝ := Real.sqrt κ
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hκ_pos
  have hc_sq : c * c = κ := Real.mul_self_sqrt hκ_pos.le
  let H : CMatrix Qubit Qubit := (c : ℂ) • H0
  let K : CMatrix B B := (c⁻¹ : ℂ) • K0
  have hH_unit : Hᴴ * H = 1 := by
    ext a1 a2
    have h := congrFun (congrFun hProd (a1, s0)) (a2, s0)
    simp only [Matrix.kroneckerMap_apply, hKeq, Matrix.one_apply, ite_true, mul_one] at h
    simp only [H, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hcsq : (c : ℂ) * (c : ℂ) = (κ : ℂ) := by exact_mod_cast hc_sq
    linear_combination (H0ᴴ * H0) a1 a2 * hcsq + h
  have hHK : H ⊗ₖ K = H0 ⊗ₖ K0 := by
    dsimp only [H, K]
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      show (c : ℂ) * (c⁻¹ : ℂ) = 1 from by exact_mod_cast mul_inv_cancel₀ hc_pos.ne', one_smul]
  have hK_unit : Kᴴ * K = 1 := by
    have hProd' : (Hᴴ * H) ⊗ₖ (Kᴴ * K) = (1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix B B) := by
      rw [Matrix.mul_kronecker_mul, ← Matrix.conjTranspose_kronecker, hHK, hU, Matrix.one_kronecker_one]
    rw [hH_unit] at hProd'
    ext s1 s2
    have h := congrFun (congrFun hProd' (0, s1)) (0, s2)
    simpa [Matrix.kroneckerMap_apply] using h
  exact ⟨c, H, K, hc_pos, rfl, ⟨hH_unit, mul_eq_one_comm.mp hH_unit⟩, ⟨hK_unit, mul_eq_one_comm.mp hK_unit⟩, hHK⟩

/-- Helper (P7006 Step 0): From complete order transfer `g * (1_A ⊗ₖ orderProj c) * gᴴ = |f c⟩⟨f c| ⊗ₖ 1_M`,
extract unitaries `N 0, N 1 : CMatrix (Qubit × B) (Qubit × B)` with `g (a, m) (a', (c, s)) = f c a * N c m (a', s)`. -/
private theorem p7006_extract_N {B : Type} [Fintype B] [DecidableEq B]
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hgU : gᴴ * g = 1 ∧ g * gᴴ = 1)
    (f : Qubit → Qubit → ℂ)
    (hf_orth : ∀ c d, star (f c) ⬝ᵥ f d = if c = d then 1 else 0)
    (hTrans : ∀ c : Qubit, g * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * gᴴ =
      Matrix.vecMulVec (f c) (star (f c)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) :
    ∃ N : Qubit → CMatrix (Qubit × B) (Qubit × B),
      (∀ c, (N c)ᴴ * N c = 1 ∧ N c * (N c)ᴴ = 1) ∧
      (∀ (c a a' : Qubit) (m : Qubit × B) (s : B), g (a, m) (a', (c, s)) = f c a * N c m (a', s)) := by
  let N : Qubit → CMatrix (Qubit × B) (Qubit × B) := fun c m p =>
    ∑ a : Qubit, star (f c a) * g (a, m) (p.1, (c, p.2))
  have hg_factor : ∀ (c a a' : Qubit) (m : Qubit × B) (s : B),
      g (a, m) (a', (c, s)) = f c a * N c m (a', s) := by
    intro c a a' m s
    let Gc := g * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c)
    have hLeft : (Matrix.vecMulVec (f c) (star (f c)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * Gc = Gc := by
      have hPc2 : ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) =
          (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, orderProj_mul, if_pos rfl]
      dsimp only [Gc]
      calc _ = (g * (1 ⊗ₖ orderProj c) * gᴴ) * (g * (1 ⊗ₖ orderProj c)) := by rw [hTrans c]
        _ = g * ((1 ⊗ₖ orderProj c) * (gᴴ * g) * (1 ⊗ₖ orderProj c)) := by simp only [Matrix.mul_assoc]
        _ = g * (1 ⊗ₖ orderProj c) := by rw [hgU.1, Matrix.mul_one, hPc2]
    have hGc_apply : ∀ x : Qubit, Gc (x, m) (a', (c, s)) = g (x, m) (a', (c, s)) := by
      intro x; dsimp only [Gc]
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, orderProj, Matrix.diagonal_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a']
      · rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single s]; · simp
          · intro s' _ hs'; simp [hs']
          · intro h; exact (h (Finset.mem_univ s)).elim
        · intro c' _ hc'; apply Finset.sum_eq_zero; intro s' _; simp [hc']
        · intro h; exact (h (Finset.mem_univ c)).elim
      · intro a0 _ ha0; apply Finset.sum_eq_zero; intro c' _; apply Finset.sum_eq_zero; intro s' _; simp [ha0]
      · intro h; exact (h (Finset.mem_univ a')).elim
    have hEnt := congrFun (congrFun hLeft (a, m)) (a', (c, s))
    rw [hGc_apply a] at hEnt; rw [← hEnt]
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.one_apply, N, Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a0 _ => ?_
    rw [Finset.sum_eq_single m]
    · simp only [ite_true, mul_one, hGc_apply a0]; ring
    · intro m' _ hm'; simp [Ne.symm hm']
    · intro h; exact (h (Finset.mem_univ m)).elim
  have hN_unit : ∀ c : Qubit, (N c)ᴴ * N c = 1 ∧ N c * (N c)ᴴ = 1 := by
    intro c
    have hR : N c * (N c)ᴴ = 1 := by
      have hf_ne : ∃ a0 : Qubit, f c a0 ≠ 0 := by
        by_contra h; push_neg at h
        have h1 := hf_orth c c; simp [dotProduct, h] at h1
      obtain ⟨a0, ha0⟩ := hf_ne
      ext m1 m2
      have hE := congrFun (congrFun (hTrans c) (a0, m1)) (a0, m2)
      simp only [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply] at hE
      have hLHS : (g * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * gᴴ) (a0, m1) (a0, m2) =
          (f c a0 * star (f c a0)) * (N c * (N c)ᴴ) m1 m2 := by
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, orderProj, Matrix.diagonal_apply,
          Matrix.conjTranspose_apply, Fintype.sum_prod_type]
        trans (∑ a' : Qubit, ∑ s : B, g (a0, m1) (a', (c, s)) * star (g (a0, m2) (a', (c, s))))
        · refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_eq_single c]
          · refine Finset.sum_congr rfl fun s _ => ?_
            congr 1
            rw [Finset.sum_eq_single a']
            · rw [Finset.sum_eq_single c]
              · rw [Finset.sum_eq_single s]; · simp
                · intro s' _ hs'; simp [hs']
                · intro h; exact (h (Finset.mem_univ s)).elim
              · intro c' _ hc'; apply Finset.sum_eq_zero; intro s' _; simp [hc']
              · intro h; exact (h (Finset.mem_univ c)).elim
            · intro a1 _ ha1; apply Finset.sum_eq_zero; intro c' _; apply Finset.sum_eq_zero; intro s' _; simp [ha1]
            · intro h; exact (h (Finset.mem_univ a')).elim
          · intro c' _ hc'; apply Finset.sum_eq_zero; intro s _
            apply mul_eq_zero_of_left
            apply Finset.sum_eq_zero; intro a1 _; apply Finset.sum_eq_zero; intro c1 _
            apply Finset.sum_eq_zero; intro s1 _
            by_cases hcc : c1 = c' <;> simp [hcc, hc']
          · intro h; exact (h (Finset.mem_univ c)).elim
        · simp_rw [hg_factor, star_mul', Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun s _ => by ring
      rw [hLHS] at hE
      exact mul_left_cancel₀ (mul_ne_zero ha0 (star_ne_zero.mpr ha0)) hE
    exact ⟨mul_eq_one_comm.mp hR, hR⟩
  exact ⟨N, hN_unit, hg_factor⟩

/-- Helper (P7006 Cross-Slice Formula): Evaluates `blockA (partialTraceRight ((1 ⊗ₖ M) * (localLiftA g * D^n) * (ω ⊗ₖ E_{(0,s1),(1,s2)}) * ...))`. -/
private theorem p7006_cross_slice {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (f : Qubit → Qubit → ℂ)
    (N : Qubit → CMatrix (Qubit × B) (Qubit × B))
    (hg_factor : ∀ (c a a' : Qubit) (m : Qubit × B) (s : B), g (a, m) (a', (c, s)) = f c a * N c m (a', s))
    (M : CMatrix (Qubit × B) (Qubit × B)) (n : ℕ) (s1 s2 : B) (b1 b2 : Qubit) :
    blockA (partialTraceRight (((1 : CMatrix Path Path) ⊗ₖ M) *
        ((localLiftA g * (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n) *
          (ctx.ω.matrix ⊗ₖ Matrix.single ((0 : Qubit), s1) ((1 : Qubit), s2) (1 : ℂ)) *
          (localLiftA g * (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n)ᴴ))) b1 b2 =
    (∑ d1 : Qubit, ∑ d2 : Qubit, ((ctx.LB 0) ^ n) b1 d1 * star (((ctx.LB 1) ^ n) b2 d2) *
        Matrix.trace ((Matrix.of fun a2' a1' => ((N 1)ᴴ * M * N 0) (a2', s2) (a1', s1)) *
          ((ctx.LA 0) ^ n * blockA ctx.ω.matrix d1 d2 * ((ctx.LA 1) ^ n)ᴴ))) •
      Matrix.vecMulVec (f 0) (star (f 1)) := by
  let X : CMatrix (Qubit × B) (Qubit × B) := Matrix.single ((0 : Qubit), s1) ((1 : Qubit), s2) (1 : ℂ)
  let ωn : CMatrix Path Path := (((ctx.LA 0) ^ n) ⊗ₖ ((ctx.LB 0) ^ n)) * ctx.ω.matrix * (((ctx.LA 1) ^ n) ⊗ₖ ((ctx.LB 1) ^ n))ᴴ
  have hD_conj : (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n * (ctx.ω.matrix ⊗ₖ X) *
      ((sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n)ᴴ = ωn ⊗ₖ X := by
    rw [sharedTemporalOp_pow, sharedTemporalOp]
    simp only [Fin.sum_univ_two, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
      (orderProj_herm 0).eq, (orderProj_herm 1).eq, Matrix.add_mul, Matrix.mul_add,
      ← Matrix.mul_kronecker_mul]
    have hOP_single : ∀ c d : Qubit, orderProj (B := B) c * X * orderProj (B := B) d =
        if c = 0 ∧ d = 1 then X else 0 := by
      intro c d
      have hOP : ∀ e : Qubit, orderProj (B := B) e = diagProj2 e ⊗ₖ (1 : CMatrix B B) := fun e => by
        ext ⟨e1, u1⟩ ⟨e2, u2⟩
        fin_cases e <;> fin_cases e1 <;> fin_cases e2 <;> by_cases hu : u1 = u2 <;>
          simp [orderProj, diagProj2, hu]
      have hSing : X = Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Matrix.single s1 s2 (1 : ℂ) := by
        ext ⟨e1, u1⟩ ⟨e2, u2⟩
        fin_cases e1 <;> fin_cases e2 <;> by_cases h1 : s1 = u1 <;> by_cases h2 : s2 = u2 <;>
          simp [X, Matrix.kroneckerMap_apply, h1, h2]
      rw [hOP c, hOP d, hSing, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one]
      have hQ : diagProj2 c * Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) * diagProj2 d =
          if c = 0 ∧ d = 1 then Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) else 0 := by
        fin_cases c <;> fin_cases d <;> ext i j <;> fin_cases i <;> fin_cases j <;>
          simp [diagProj2, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hQ]; split_ifs <;> simp
    simp_rw [hOP_single]
    simp [ωn, Matrix.conjTranspose_kronecker]
  have hAssoc : (localLiftA g * (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n) * (ctx.ω.matrix ⊗ₖ X) *
      (localLiftA g * (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n)ᴴ =
      localLiftA g * (ωn ⊗ₖ X) * (localLiftA g)ᴴ := by
    rw [Matrix.conjTranspose_mul, ← hD_conj]; simp only [Matrix.mul_assoc]
  change blockA (partialTraceRight (((1 : CMatrix Path Path) ⊗ₖ M) *
      ((localLiftA g * (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n) * (ctx.ω.matrix ⊗ₖ X) *
        (localLiftA g * (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n)ᴴ))) b1 b2 = _
  rw [hAssoc]
  have hBlk_ωn : blockA ωn b1 b2 =
      ∑ d1 : Qubit, ∑ d2 : Qubit, (((ctx.LB 0) ^ n) b1 d1 * star (((ctx.LB 1) ^ n) b2 d2)) •
        ((ctx.LA 0) ^ n * blockA ctx.ω.matrix d1 d2 * ((ctx.LA 1) ^ n)ᴴ) := by
    have hωn_eq : ωn = (((ctx.LA 0) ^ n) ⊗ₖ ((ctx.LB 0) ^ n)) * ctx.ω.matrix * ((((ctx.LA 1) ^ n)ᴴ) ⊗ₖ (((ctx.LB 1) ^ n)ᴴ)) := by
      dsimp only [ωn]; rw [Matrix.conjTranspose_kronecker]
    rw [hωn_eq]; ext a1 a2
    simp only [blockA, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.conjTranspose_apply, smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  have hPullM : blockA (partialTraceRight (((1 : CMatrix Path Path) ⊗ₖ M) *
        (localLiftA g * (ωn ⊗ₖ X) * (localLiftA g)ᴴ))) b1 b2 =
      partialTraceRight (((1 : CMatrix Qubit Qubit) ⊗ₖ M) * (g * (blockA ωn b1 b2 ⊗ₖ X) * gᴴ)) := by
    let gM := ((1 : CMatrix Qubit Qubit) ⊗ₖ M) * g
    have hLiftM : ((1 : CMatrix Path Path) ⊗ₖ M) * localLiftA g = localLiftA gM := by
      dsimp only [gM]; rw [← localLiftA_mul]; congr 1
      ext ⟨⟨a1, d1⟩, m1⟩ ⟨⟨a2, d2⟩, m2⟩
      simp only [localLiftA_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases ha : a1 = a2 <;> by_cases hd : d1 = d2 <;> simp [ha, hd]
    have hAssoc1 : ((1 : CMatrix Path Path) ⊗ₖ M) * (localLiftA g * (ωn ⊗ₖ X) * (localLiftA g)ᴴ) =
        localLiftA gM * (ωn ⊗ₖ X) * (localLiftA g)ᴴ := by
      rw [← hLiftM]; simp only [Matrix.mul_assoc]
    have hAssoc2 : ((1 : CMatrix Qubit Qubit) ⊗ₖ M) * (g * (blockA ωn b1 b2 ⊗ₖ X) * gᴴ) =
        gM * (blockA ωn b1 b2 ⊗ₖ X) * gᴴ := by
      dsimp only [gM]; simp only [Matrix.mul_assoc]
    rw [hAssoc1, hAssoc2]
    ext a1 a2
    simp only [blockA, partialTraceRight, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun m1 _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_comm]; rw [Finset.sum_eq_single b2]
    · simp only [localLiftA_apply, ite_true, one_mul]
      refine Finset.sum_congr rfl fun a2' _ => Finset.sum_congr rfl fun m2 _ => ?_
      congr 1
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b1]
      · simp only [localLiftA_apply, ite_true, one_mul]
        rw [Fintype.sum_prod_type]
      · intro d1 _ hd1; apply Finset.sum_eq_zero; intro a1' _; apply Finset.sum_eq_zero; intro m3 _
        simp [localLiftA_apply, Ne.symm hd1]
      · intro h; exact (h (Finset.mem_univ b1)).elim
    · intro d2 _ hd2; apply Finset.sum_eq_zero; intro a2' _; apply Finset.sum_eq_zero; intro m2 _
      simp [localLiftA_apply, Ne.symm hd2]
    · intro h; exact (h (Finset.mem_univ b2)).elim
  rw [hPullM, hBlk_ωn]
  have hEvalY : ∀ Y : CMatrix Qubit Qubit,
      partialTraceRight (((1 : CMatrix Qubit Qubit) ⊗ₖ M) * (g * (Y ⊗ₖ X) * gᴴ)) =
        Matrix.trace ((Matrix.of fun a2' a1' => ((N 1)ᴴ * M * N 0) (a2', s2) (a1', s1)) * Y) •
          Matrix.vecMulVec (f 0) (star (f 1)) := by
    intro Y; ext a1 a2
    let R := g * (Y ⊗ₖ X) * gᴴ
    have hR : ∀ (x1 x2 : Qubit) (m2 m1 : Qubit × B),
        R (x1, m2) (x2, m1) =
          ∑ a1' : Qubit, ∑ a2' : Qubit, g (x1, m2) (a1', (0, s1)) * Y a1' a2' * star (g (x2, m1) (a2', (1, s2))) := by
      intro x1 x2 m2 m1
      simp only [R, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, X, Matrix.single_apply]
      rw [Fintype.sum_prod_type]
      trans (∑ a2' : Qubit, (∑ a1' : Qubit, g (x1, m2) (a1', (0, s1)) * Y a1' a2') * star (g (x2, m1) (a2', (1, s2))))
      · refine Finset.sum_congr rfl fun a2' _ => ?_
        rw [Finset.sum_eq_single ((1 : Qubit), s2)]
        · congr 1
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a1' _ => ?_
          rw [Finset.sum_eq_single ((0 : Qubit), s1)]
          · simp
          · intro m _ hm; simp [Ne.symm hm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro m _ hm; apply mul_eq_zero_of_left
          apply Finset.sum_eq_zero; intro p _; simp [Ne.symm hm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    change partialTraceRight (((1 : CMatrix Qubit Qubit) ⊗ₖ M) * R) a1 a2 = _
    simp only [partialTraceRight, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    trans (∑ m1 : Qubit × B, ∑ m2 : Qubit × B, M m1 m2 * R (a1, m2) (a2, m1))
    · refine Finset.sum_congr rfl fun m1 _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a1]
      · simp only [ite_true, one_mul]
      · intro a' _ ha'; apply Finset.sum_eq_zero; intro m2 _; simp [Ne.symm ha']
      · intro h; exact (h (Finset.mem_univ a1)).elim
    · simp_rw [hR, hg_factor, star_mul']
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
        Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
      trans (∑ a2' : Qubit, ∑ a1' : Qubit, ∑ m1 : Qubit × B, ∑ m2 : Qubit × B,
          (star (N 1 m1 (a2', s2)) * M m1 m2 * N 0 m2 (a1', s1)) * Y a1' a2' * (f 0 a1 * star (f 1 a2)))
      · rw [Finset.sum_comm]
        trans (∑ m2 : Qubit × B, ∑ a1' : Qubit, ∑ a2' : Qubit, ∑ m1 : Qubit × B,
            (star (N 1 m1 (a2', s2)) * M m1 m2 * N 0 m2 (a1', s1)) * Y a1' a2' * (f 0 a1 * star (f 1 a2)))
        · refine Finset.sum_congr rfl fun m2 _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a1' _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a2' _ => Finset.sum_congr rfl fun m1 _ => by ring
        · rw [Finset.sum_comm]
          trans (∑ a1' : Qubit, ∑ a2' : Qubit, ∑ m1 : Qubit × B, ∑ m2 : Qubit × B,
              (star (N 1 m1 (a2', s2)) * M m1 m2 * N 0 m2 (a1', s1)) * Y a1' a2' * (f 0 a1 * star (f 1 a2)))
          · refine Finset.sum_congr rfl fun a1' _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a2' _ => Finset.sum_comm
          · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun a2' _ => Finset.sum_congr rfl fun a1' _ => ?_
        rw [Finset.sum_comm]
  have hPT_add : ∀ A1 A2 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)),
      partialTraceRight (A1 + A2) = partialTraceRight A1 + partialTraceRight A2 := by
    intro A1 A2; ext x y; simp [partialTraceRight, Finset.sum_add_distrib]
  have hLin : ∀ (f' : Qubit → Qubit → CMatrix Qubit Qubit),
      partialTraceRight (((1 : CMatrix Qubit Qubit) ⊗ₖ M) * (g * ((∑ d1, ∑ d2, f' d1 d2) ⊗ₖ X) * gᴴ)) =
      ∑ d1 : Qubit, ∑ d2 : Qubit, partialTraceRight (((1 : CMatrix Qubit Qubit) ⊗ₖ M) * (g * (f' d1 d2 ⊗ₖ X) * gᴴ)) := by
    intro f'
    simp only [Fin.sum_univ_two, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, hPT_add]
  have hSmul' : ∀ (c : ℂ) (Y : CMatrix Qubit Qubit),
      partialTraceRight (((1 : CMatrix Qubit Qubit) ⊗ₖ M) * (g * ((c • Y) ⊗ₖ X) * gᴴ)) =
      c • partialTraceRight (((1 : CMatrix Qubit Qubit) ⊗ₖ M) * (g * (Y ⊗ₖ X) * gᴴ)) := by
    intro c Y
    rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
    ext a1 a2; simp [partialTraceRight, Finset.mul_sum]
  rw [hLin]
  simp_rw [hSmul', hEvalY, smul_smul, ← Finset.sum_smul]

/-- Helper (P7006 Step 2): `(N c)ᴴ * orderProj 0 * N c` cannot be `1_A ⊗ₖ E`. -/
private theorem p7006_no_bus_only_P0 {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hgG : localLiftA g ∈ ctx.G)
    (f : Qubit → Qubit → ℂ)
    (hf_orth : ∀ c d, star (f c) ⬝ᵥ f d = if c = d then 1 else 0)
    (hTrans : ∀ c : Qubit, g * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * gᴴ =
      Matrix.vecMulVec (f c) (star (f c)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)))
    (N : Qubit → CMatrix (Qubit × B) (Qubit × B))
    (hN_unit : ∀ c, (N c)ᴴ * N c = 1 ∧ N c * (N c)ᴴ = 1)
    (hg_factor : ∀ (c a a' : Qubit) (m : Qubit × B) (s : B), g (a, m) (a', (c, s)) = f c a * N c m (a', s))
    (c : Qubit) (E : CMatrix B B)
    (hE_eq : (N c)ᴴ * orderProj (B := B) 0 * N c = (1 : CMatrix Qubit Qubit) ⊗ₖ E) :
    False := by
  have hgU := localLiftA_unitary_of_mem_G ctx g hgG
  have hE_2 : E * E = E := by
    have h1 : ((1 : CMatrix Qubit Qubit) ⊗ₖ E) * ((1 : CMatrix Qubit Qubit) ⊗ₖ E) = (1 : CMatrix Qubit Qubit) ⊗ₖ E := by
      rw [← hE_eq]
      calc (N c)ᴴ * orderProj 0 * N c * ((N c)ᴴ * orderProj 0 * N c)
          = (N c)ᴴ * (orderProj 0 * (N c * (N c)ᴴ) * orderProj 0) * N c := by simp only [Matrix.mul_assoc]
        _ = (N c)ᴴ * orderProj 0 * N c := by rw [(hN_unit c).2, Matrix.mul_one, orderProj_mul, if_pos rfl]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul] at h1
    ext s1 s2; simpa [Matrix.kroneckerMap_apply] using congrFun (congrFun h1 (0, s1)) (0, s2)
  have hE_tr : 2 * Matrix.trace E = (Fintype.card B : ℂ) := by
    have hT := congrArg Matrix.trace hE_eq
    rw [trace_kronecker_eq, show Matrix.trace (1 : CMatrix Qubit Qubit) = 2 by simp [Matrix.trace]] at hT
    have hL : Matrix.trace ((N c)ᴴ * orderProj (B := B) 0 * N c) = (Fintype.card B : ℂ) := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (hN_unit c).2, Matrix.one_mul, trace_orderProj_self]
    rw [hL] at hT; exact hT.symm
  let X_B : CMatrix B B := E - ((2 : ℂ)⁻¹) • (1 : CMatrix B B)
  have hXB_tr : Matrix.trace X_B = 0 := by
    dsimp only [X_B]
    rw [Matrix.trace_sub, Matrix.trace_smul, show Matrix.trace (1 : CMatrix B B) = (Fintype.card B : ℂ) by simp [Matrix.trace],
      smul_eq_mul, ← hE_tr]; ring
  let X_M : CMatrix (Qubit × B) (Qubit × B) := diagProj2 c ⊗ₖ X_B
  have hXM_tr : ∀ d : Qubit, Matrix.trace (orderProj (B := B) d * X_M) = 0 := by
    intro d
    have hOP_eq : orderProj (B := B) d = diagProj2 d ⊗ₖ (1 : CMatrix B B) := by
      ext ⟨d1, s1⟩ ⟨d2, s2⟩
      fin_cases d <;> fin_cases d1 <;> fin_cases d2 <;> by_cases hs : s1 = s2 <;>
        simp [orderProj, diagProj2, hs]
    rw [hOP_eq, show X_M = diagProj2 c ⊗ₖ X_B from rfl, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      trace_kronecker_eq, hXB_tr, mul_zero]
  have hG2_mem : localLiftA (g * g) ∈ ctx.G := by
    rw [← localLiftA_mul]; exact ctx.hG_mul _ hgG _ hgG
  have hAnn2 := ctx.hAnn _ hG2_mem X_M hXM_tr
  let rA : CMatrix Qubit Qubit := blockA ctx.ω.matrix 0 0 + blockA ctx.ω.matrix 1 1
  have hrA_tr : Matrix.trace rA = 1 := (reducedA_props ctx.ω).2.1
  have hZeroA : partialTraceRight ((g * g) * (rA ⊗ₖ X_M) * (g * g)ᴴ) = 0 := by
    have hB0 := congrArg (fun R => blockA R 0 0) hAnn2
    have hB1 := congrArg (fun R => blockA R 1 1) hAnn2
    dsimp only at hB0 hB1
    rw [blockA_partialTraceRight_localLiftA] at hB0 hB1
    have hSum := congrArg₂ (· + ·) hB0 hB1
    dsimp only at hSum
    have hLin : partialTraceRight ((g * g) * (blockA ctx.ω.matrix 0 0 ⊗ₖ X_M) * (g * g)ᴴ) +
        partialTraceRight ((g * g) * (blockA ctx.ω.matrix 1 1 ⊗ₖ X_M) * (g * g)ᴴ) =
        partialTraceRight ((g * g) * (rA ⊗ₖ X_M) * (g * g)ᴴ) := by
      dsimp only [rA]; rw [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul]
      ext a1 a2; simp [partialTraceRight, Finset.sum_add_distrib]
    rw [hLin] at hSum
    have h00 : blockA (0 : CMatrix Path Path) 0 0 = 0 := rfl
    have h11 : blockA (0 : CMatrix Path Path) 1 1 = 0 := rfl
    rw [h00, h11, add_zero] at hSum
    exact hSum
  have hTr0 : Matrix.trace (Matrix.vecMulVec (f 0) (star (f 0)) *
      partialTraceRight ((g * g) * (rA ⊗ₖ X_M) * (g * g)ᴴ)) = 0 := by
    rw [hZeroA, Matrix.mul_zero, Matrix.trace_zero]
  rw [trace_mul_partialTraceRight] at hTr0
  have hPullG : gᴴ * (Matrix.vecMulVec (f 0) (star (f 0)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * g =
      (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) 0 := by
    rw [← hTrans 0]
    calc gᴴ * (g * (1 ⊗ₖ orderProj 0) * gᴴ) * g = (gᴴ * g) * (1 ⊗ₖ orderProj 0) * (gᴴ * g) := by simp only [Matrix.mul_assoc]
      _ = 1 ⊗ₖ orderProj 0 := by rw [hgU.1, Matrix.one_mul, Matrix.mul_one]
  have hStep1 : Matrix.trace ((Matrix.vecMulVec (f 0) (star (f 0)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) *
        ((g * g) * (rA ⊗ₖ X_M) * (g * g)ᴴ)) =
      Matrix.trace (((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) 0) * (g * (rA ⊗ₖ X_M) * gᴴ)) := by
    let P0f := Matrix.vecMulVec (f 0) (star (f 0)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))
    let ρ := g * (rA ⊗ₖ X_M) * gᴴ
    have hGG : (g * g) * (rA ⊗ₖ X_M) * (g * g)ᴴ = g * ρ * gᴴ := by
      dsimp only [ρ]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hGG]
    calc Matrix.trace (P0f * (g * ρ * gᴴ))
        = Matrix.trace ((P0f * g * ρ) * gᴴ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (gᴴ * (P0f * g * ρ)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((gᴴ * P0f * g) * ρ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) 0) * ρ) := by rw [hPullG]
  rw [hStep1] at hTr0
  have hStep2 : Matrix.trace (((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) 0) * (g * (rA ⊗ₖ X_M) * gᴴ)) =
      Matrix.trace (((N c)ᴴ * orderProj (B := B) 0 * N c) * (rA ⊗ₖ X_B)) := by
    have hCyc : Matrix.trace (((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) 0) * (g * (rA ⊗ₖ X_M) * gᴴ)) =
        Matrix.trace ((gᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) 0) * g) * (rA ⊗ₖ X_M)) := by
      calc Matrix.trace (((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) 0) * (g * (rA ⊗ₖ X_M) * gᴴ))
          = Matrix.trace ((((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) 0) * g * (rA ⊗ₖ X_M)) * gᴴ) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (gᴴ * (((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) 0) * g * (rA ⊗ₖ X_M))) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((gᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) 0) * g) * (rA ⊗ₖ X_M)) := by simp only [Matrix.mul_assoc]
    rw [hCyc]
    have hBlk : ∀ a1 a2 : Qubit, ∀ s1 s2 : B,
        (gᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) 0) * g) (a1, (c, s1)) (a2, (c, s2)) =
        ((N c)ᴴ * orderProj (B := B) 0 * N c) (a1, s1) (a2, s2) := by
      intro a1 a2 s1 s2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      trans (∑ a : Qubit, ∑ m2 : Qubit × B, ∑ m1 : Qubit × B,
          star (g (a, m1) (a1, (c, s1))) * orderProj (B := B) 0 m1 m2 * g (a, m2) (a2, (c, s2)))
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m2 _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
        · simp only [ite_true, one_mul, Finset.sum_mul]
        · intro a' _ ha'; apply Finset.sum_eq_zero; intro m1 _; simp [ha']
        · intro h; exact (h (Finset.mem_univ a)).elim
      · simp_rw [hg_factor, star_mul']
        have hNorm : ∑ a : Qubit, star (f c a) * f c a = 1 := by
          have h := hf_orth c c
          simpa only [dotProduct, Pi.star_apply, ite_true] using h
        trans ((∑ a : Qubit, star (f c a) * f c a) *
            ∑ m2 : Qubit × B, ∑ m1 : Qubit × B,
              star (N c m1 (a1, s1)) * orderProj (B := B) 0 m1 m2 * N c m2 (a2, s2))
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m2 _ => Finset.sum_congr rfl fun m1 _ => by ring
        · rw [hNorm, one_mul]
          refine Finset.sum_congr rfl fun m2 _ => ?_
          rw [Finset.sum_mul]
    dsimp only [X_M]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      diagProj2, Matrix.single_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    conv_lhs => rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single c]
    · refine Finset.sum_congr rfl fun s1 _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a2 _ => ?_
      conv_lhs => rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single c]
      · refine Finset.sum_congr rfl fun s2 _ => by
          simp only [ite_true, and_self, one_mul]; congr 1; exact hBlk a1 a2 s1 s2
      · intro d _ hd; apply Finset.sum_eq_zero; intro s2 _; simp [Ne.symm hd]
      · intro h; exact (h (Finset.mem_univ c)).elim
    · intro d _ hd; apply Finset.sum_eq_zero; intro s1 _; apply Finset.sum_eq_zero; intro x _
      simp [Ne.symm hd]
    · intro h; exact (h (Finset.mem_univ c)).elim
  rw [hStep2, hE_eq, ← Matrix.mul_kronecker_mul, Matrix.one_mul, trace_kronecker_eq, hrA_tr, one_mul] at hTr0
  have hEX : Matrix.trace (E * X_B) = (Fintype.card B : ℂ) / 4 := by
    dsimp only [X_B]
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hE_2, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    have hTrE : Matrix.trace E = (Fintype.card B : ℂ) / 2 := by linear_combination hE_tr / 2
    rw [hTrE]; ring
  rw [hEX] at hTr0
  have hb_ne : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact hb_ne (by linear_combination 4 * hTr0)

/-- Helper (P7006 Step 3a): Post-temporal word `D^ℓ * g * D^{n0}` preserves `J = |f 0⟩⟨f 1|` up to nonzero scalar. -/
private theorem p7006_post_temporal_ray {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hgG : localLiftA g ∈ ctx.G)
    (f : Qubit → Qubit → ℂ)
    (hf_orth : ∀ c d, star (f c) ⬝ᵥ f d = if c = d then 1 else 0)
    (N : Qubit → CMatrix (Qubit × B) (Qubit × B))
    (hg_factor : ∀ (c a a' : Qubit) (m : Qubit × B) (s : B), g (a, m) (a', (c, s)) = f c a * N c m (a', s))
    (n0 : ℕ) (s1z s2z : B)
    (hZB_ne : (fun b1 b2 => ∑ d1 : Qubit, ∑ d2 : Qubit, ((ctx.LB 0) ^ n0) b1 d1 * star (((ctx.LB 1) ^ n0) b2 d2) *
      Matrix.trace ((Matrix.of fun a2' a1' => ((N 1)ᴴ * orderProj (B := B) 0 * N 0) (a2', s2z) (a1', s1z)) *
        ((ctx.LA 0) ^ n0 * blockA ctx.ω.matrix d1 d2 * ((ctx.LA 1) ^ n0)ᴴ))) ≠ (0 : CMatrix Qubit Qubit))
    (ℓ : ℕ) :
    let J : CMatrix Qubit Qubit := Matrix.vecMulVec (f 0) (star (f 1))
    ∃ μ : ℂ, μ ≠ 0 ∧ (ctx.LA 0) ^ ℓ * J * ((ctx.LA 0) ^ ℓ)ᴴ = μ • ((ctx.LA 1) ^ ℓ * J * ((ctx.LA 1) ^ ℓ)ᴴ) := by
  intro J
  have hF01_ne : J ≠ 0 := by
    intro h0
    have hf0 : ∃ a1, f 0 a1 ≠ 0 := by by_contra h; push_neg at h; have h1 := hf_orth 0 0; simp [dotProduct, h] at h1
    have hf1 : ∃ a2, f 1 a2 ≠ 0 := by by_contra h; push_neg at h; have h1 := hf_orth 1 1; simp [dotProduct, h] at h1
    obtain ⟨a1, ha1⟩ := hf0; obtain ⟨a2, ha2⟩ := hf1
    have hE := congrFun (congrFun h0 a1) a2
    simp only [J, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply] at hE
    exact mul_ne_zero ha1 (star_ne_zero.mpr ha2) hE
  have hCrossSlice := p7006_cross_slice ctx g f N hg_factor
  let Z : CMatrix Qubit Qubit := fun b1 b2 =>
    ∑ d1 : Qubit, ∑ d2 : Qubit, ((ctx.LB 0) ^ n0) b1 d1 * star (((ctx.LB 1) ^ n0) b2 d2) *
      Matrix.trace ((Matrix.of fun a2' a1' => ((N 1)ᴴ * orderProj (B := B) 0 * N 0) (a2', s2z) (a1', s1z)) *
        ((ctx.LA 0) ^ n0 * blockA ctx.ω.matrix d1 d2 * ((ctx.LA 1) ^ n0)ᴴ))
  let W := localLiftA g * (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n0
  let X : CMatrix (Qubit × B) (Qubit × B) := Matrix.single ((0 : Qubit), s1z) ((1 : Qubit), s2z) (1 : ℂ)
  let ρ := W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ
  have hX_tr : ∀ c : Qubit, Matrix.trace (orderProj (B := B) c * X) = 0 :=
    fun c => trace_orderProj_mul_single_cross c s1z s2z
  have hWmem : W ∈ ctx.G := ctx.hG_mul _ hgG _ (sharedTemporalOp_pow_mem_G ctx n0)
  have hAnnW : partialTraceRight ρ = 0 := ctx.hAnn _ hWmem X hX_tr
  have hAnnDW : partialTraceRight (((sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ ℓ) * ρ *
      ((sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ ℓ)ᴴ) = 0 := by
    have hMem := ctx.hG_mul _ (sharedTemporalOp_pow_mem_G ctx ℓ) _ hWmem
    have hEq : ((sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ ℓ * W) * (ctx.ω.matrix ⊗ₖ X) *
        ((sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ ℓ * W)ᴴ =
        ((sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ ℓ) * ρ *
        ((sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ ℓ)ᴴ := by
      dsimp only [ρ]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [← hEq]; exact ctx.hAnn _ hMem X hX_tr
  have hρ0 : partialTraceRight (((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 0) * ρ) = J ⊗ₖ Z := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    have h := congrFun (congrFun (hCrossSlice (orderProj (B := B) 0) n0 s1z s2z b1 b2) a1) a2
    change (partialTraceRight (((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 0) * ρ)) (a1, b1) (a2, b2) =
      Z b1 b2 * J a1 a2 at h
    rw [Matrix.kroneckerMap_apply, h, mul_comm]
  have hρ1 : partialTraceRight (((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 1) * ρ) = -(J ⊗ₖ Z) := by
    have hSum : partialTraceRight (((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 0) * ρ) +
        partialTraceRight (((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 1) * ρ) = partialTraceRight ρ := by
      have h1 : (((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 0) * ρ) +
          (((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 1) * ρ) = ρ := by
        rw [← Matrix.add_mul, ← Matrix.kronecker_add, orderProj_add_sum, Matrix.one_kronecker_one, Matrix.one_mul]
      conv_rhs => rw [← h1]
      ext p q; simp [partialTraceRight, Matrix.add_apply, Finset.sum_add_distrib]
    rw [hρ0, hAnnW] at hSum
    exact eq_neg_of_add_eq_zero_right hSum
  have hExpD : partialTraceRight (((sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ ℓ) * ρ *
        ((sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ ℓ)ᴴ) =
      (((ctx.LA 0) ^ ℓ) ⊗ₖ ((ctx.LB 0) ^ ℓ)) * (J ⊗ₖ Z) * (((ctx.LA 0) ^ ℓ) ⊗ₖ ((ctx.LB 0) ^ ℓ))ᴴ -
      (((ctx.LA 1) ^ ℓ) ⊗ₖ ((ctx.LB 1) ^ ℓ)) * (J ⊗ₖ Z) * (((ctx.LA 1) ^ ℓ) ⊗ₖ ((ctx.LB 1) ^ ℓ))ᴴ := by
    have hSec : ∀ c : Qubit,
        partialTraceRight ((((((ctx.LA c) ^ ℓ) ⊗ₖ ((ctx.LB c) ^ ℓ)) ⊗ₖ orderProj (B := B) c) * ρ) *
          ((((ctx.LA c) ^ ℓ) ⊗ₖ ((ctx.LB c) ^ ℓ)) ⊗ₖ orderProj (B := B) c)ᴴ) =
        (((ctx.LA c) ^ ℓ) ⊗ₖ ((ctx.LB c) ^ ℓ)) *
          partialTraceRight (((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) c) * ρ) *
          (((ctx.LA c) ^ ℓ) ⊗ₖ ((ctx.LB c) ^ ℓ))ᴴ := by
      intro c
      let U := ((ctx.LA c) ^ ℓ) ⊗ₖ ((ctx.LB c) ^ ℓ)
      have hEq1 : (U ⊗ₖ orderProj (B := B) c) * ρ * (U ⊗ₖ orderProj (B := B) c)ᴴ =
          (U ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) *
            (((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) c) * ρ *
              ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) c)) *
            (Uᴴ ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) := by
        conv_lhs => rw [Matrix.conjTranspose_kronecker, (orderProj_herm c).eq]
        calc (U ⊗ₖ orderProj c) * ρ * (Uᴴ ⊗ₖ orderProj c)
            = ((U ⊗ₖ 1) * (1 ⊗ₖ orderProj c)) * ρ * ((1 ⊗ₖ orderProj c) * (Uᴴ ⊗ₖ 1)) := by
                rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
                  Matrix.one_mul, Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [hEq1, partialTraceRight_conj_left]
      congr 2; ext p q
      simp only [partialTraceRight]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single (q, m)]
      · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_true, one_mul, orderProj, Matrix.diagonal_apply]
        by_cases hmc : m.1 = c
        · simp [hmc]
        · simp only [hmc, ite_false, mul_zero]
          symm
          simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]
          apply Finset.sum_eq_zero; intro x _; simp [hmc]
      · rintro ⟨q', m'⟩ _ hne
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, orderProj, Matrix.diagonal_apply]
        by_cases hq : q' = q
        · subst hq; have hm : m' ≠ m := fun hm => hne (by subst hm; rfl); simp [hm]
        · simp [hq]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hCross0 : ∀ c d : Qubit, c ≠ d →
        partialTraceRight ((((((ctx.LA c) ^ ℓ) ⊗ₖ ((ctx.LB c) ^ ℓ)) ⊗ₖ orderProj (B := B) c) * ρ) *
          ((((ctx.LA d) ^ ℓ) ⊗ₖ ((ctx.LB d) ^ ℓ)) ⊗ₖ orderProj (B := B) d)ᴴ) = 0 := by
      intro c d hcd; ext p q
      simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        orderProj, Matrix.diagonal_apply, Matrix.zero_apply]
      apply Finset.sum_eq_zero; intro m _; apply Finset.sum_eq_zero; intro x _
      by_cases hm : m.1 = d
      · apply mul_eq_zero_of_left
        apply Finset.sum_eq_zero; intro y _
        simp [hm, Ne.symm hcd]
      · simp [hm]
    rw [sharedTemporalOp_pow, sharedTemporalOp]
    simp only [Fin.sum_univ_two, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
    have hPT_add : ∀ A1 A2 : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)),
        partialTraceRight (A1 + A2) = partialTraceRight A1 + partialTraceRight A2 := by
      intro A1 A2; ext p q; simp [partialTraceRight, Finset.sum_add_distrib]
    rw [hPT_add, hPT_add, hPT_add, hCross0 0 1 (by decide), hCross0 1 0 (by decide),
      add_zero, zero_add, hSec 0, hSec 1, hρ0, hρ1, Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]
  rw [hExpD] at hAnnDW
  have hEqKron : ((ctx.LA 0) ^ ℓ * J * ((ctx.LA 0) ^ ℓ)ᴴ) ⊗ₖ ((ctx.LB 0) ^ ℓ * Z * ((ctx.LB 0) ^ ℓ)ᴴ) =
      ((ctx.LA 1) ^ ℓ * J * ((ctx.LA 1) ^ ℓ)ᴴ) ⊗ₖ ((ctx.LB 1) ^ ℓ * Z * ((ctx.LB 1) ^ ℓ)ᴴ) := by
    have h1 := sub_eq_zero.mp hAnnDW
    simpa only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul] using h1
  have hPowU : ∀ c : Qubit, ((ctx.LB c) ^ ℓ)ᴴ * (ctx.LB c) ^ ℓ = 1 ∧ (ctx.LB c) ^ ℓ * ((ctx.LB c) ^ ℓ)ᴴ = 1 :=
    fun c => unitary_pow (ctx.LB c) (ctx.hLB_unit c) ℓ
  have hB0_ne : (ctx.LB 0) ^ ℓ * Z * ((ctx.LB 0) ^ ℓ)ᴴ ≠ 0 := by
    intro h0; apply hZB_ne
    calc Z = ((ctx.LB 0) ^ ℓ)ᴴ * ((ctx.LB 0) ^ ℓ * Z * ((ctx.LB 0) ^ ℓ)ᴴ) * (ctx.LB 0) ^ ℓ := by
          calc _ = (((ctx.LB 0) ^ ℓ)ᴴ * (ctx.LB 0) ^ ℓ) * Z * (((ctx.LB 0) ^ ℓ)ᴴ * (ctx.LB 0) ^ ℓ) := by
                rw [(hPowU 0).1, Matrix.one_mul, Matrix.mul_one]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have hExistB : ∃ b1 b2 : Qubit, ((ctx.LB 0) ^ ℓ * Z * ((ctx.LB 0) ^ ℓ)ᴴ) b1 b2 ≠ 0 := by
    by_contra h; push_neg at h; apply hB0_ne; ext b1 b2; exact h b1 b2
  obtain ⟨b1, b2, hb_ne⟩ := hExistB
  let z0 := ((ctx.LB 0) ^ ℓ * Z * ((ctx.LB 0) ^ ℓ)ᴴ) b1 b2
  let z1 := ((ctx.LB 1) ^ ℓ * Z * ((ctx.LB 1) ^ ℓ)ᴴ) b1 b2
  have hEqA : z0 • ((ctx.LA 0) ^ ℓ * J * ((ctx.LA 0) ^ ℓ)ᴴ) = z1 • ((ctx.LA 1) ^ ℓ * J * ((ctx.LA 1) ^ ℓ)ᴴ) := by
    ext a1 a2
    have h := congrFun (congrFun hEqKron (a1, b1)) (a2, b2)
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, z0, z1] at h ⊢
    linear_combination h
  have hz1_ne : z1 ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hEqA
    have hLA0 := (smul_eq_zero.mp hEqA).resolve_left hb_ne
    have hPowA : ((ctx.LA 0) ^ ℓ)ᴴ * (ctx.LA 0) ^ ℓ = 1 :=
      (unitary_pow (ctx.LA 0) (ctx.hLA_unit 0) ℓ).1
    apply hF01_ne
    calc J = ((ctx.LA 0) ^ ℓ)ᴴ * ((ctx.LA 0) ^ ℓ * J * ((ctx.LA 0) ^ ℓ)ᴴ) * (ctx.LA 0) ^ ℓ := by
          calc _ = (((ctx.LA 0) ^ ℓ)ᴴ * (ctx.LA 0) ^ ℓ) * J * (((ctx.LA 0) ^ ℓ)ᴴ * (ctx.LA 0) ^ ℓ) := by
                rw [hPowA, Matrix.one_mul, Matrix.mul_one]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hLA0, Matrix.mul_zero, Matrix.zero_mul]
  refine ⟨z1 / z0, div_ne_zero hz1_ne hb_ne, ?_⟩
  calc (ctx.LA 0) ^ ℓ * J * ((ctx.LA 0) ^ ℓ)ᴴ
      = z0⁻¹ • (z0 • ((ctx.LA 0) ^ ℓ * J * ((ctx.LA 0) ^ ℓ)ᴴ)) := by rw [smul_smul, inv_mul_cancel₀ hb_ne, one_smul]
    _ = (z1 / z0) • ((ctx.LA 1) ^ ℓ * J * ((ctx.LA 1) ^ ℓ)ᴴ) := by rw [hEqA, smul_smul]; ring_nf

/-- Helper (P7006 Step 3): Post-temporal word `D^ℓ * g * D^{n0}` forces `L := Fᴴ * LA 1 * F` to be diagonal or anti-diagonal. -/
private theorem p7006_post_temporal_perm {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hgG : localLiftA g ∈ ctx.G)
    (f : Qubit → Qubit → ℂ)
    (hf_orth : ∀ c d, star (f c) ⬝ᵥ f d = if c = d then 1 else 0)
    (N : Qubit → CMatrix (Qubit × B) (Qubit × B))
    (hg_factor : ∀ (c a a' : Qubit) (m : Qubit × B) (s : B), g (a, m) (a', (c, s)) = f c a * N c m (a', s))
    (n0 : ℕ) (s1z s2z : B)
    (hZB_ne : (fun b1 b2 => ∑ d1 : Qubit, ∑ d2 : Qubit, ((ctx.LB 0) ^ n0) b1 d1 * star (((ctx.LB 1) ^ n0) b2 d2) *
      Matrix.trace ((Matrix.of fun a2' a1' => ((N 1)ᴴ * orderProj (B := B) 0 * N 0) (a2', s2z) (a1', s1z)) *
        ((ctx.LA 0) ^ n0 * blockA ctx.ω.matrix d1 d2 * ((ctx.LA 1) ^ n0)ᴴ))) ≠ (0 : CMatrix Qubit Qubit)) :
    let F : CMatrix Qubit Qubit := Matrix.of fun a c => f c a
    let L : CMatrix Qubit Qubit := Fᴴ * ctx.LA 1 * F
    (L 0 1 = 0 ∧ L 1 0 = 0) ∨ (L 0 0 = 0 ∧ L 1 1 = 0) := by
  intro F
  have hF1 : Fᴴ * F = 1 := by
    ext c d; simpa [F, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.one_apply] using hf_orth c d
  have hF2 : F * Fᴴ = 1 := mul_eq_one_comm.mp hF1
  let J : CMatrix Qubit Qubit := Matrix.vecMulVec (f 0) (star (f 1))
  have hPostTemp : ∀ ℓ : ℕ, ∃ μ : ℂ, μ ≠ 0 ∧
      (ctx.LA 0) ^ ℓ * J * ((ctx.LA 0) ^ ℓ)ᴴ = μ • ((ctx.LA 1) ^ ℓ * J * ((ctx.LA 1) ^ ℓ)ᴴ) :=
    p7006_post_temporal_ray ctx g hgG f hf_orth N hg_factor n0 s1z s2z hZB_ne
  -- Deduce L := Fᴴ * LA 1 * F is diagonal OR anti-diagonal!
  have hM_diag : ∀ ℓ : ℕ,
      let M := Fᴴ * (((ctx.LA 1) ^ ℓ)ᴴ * (ctx.LA 0) ^ ℓ) * F
      M 0 1 = 0 ∧ M 1 0 = 0 := by
    intro ℓ M
    obtain ⟨μ, hμ_ne, hJ_eq⟩ := hPostTemp ℓ
    have hPowLA : ∀ c : Qubit, ((ctx.LA c) ^ ℓ)ᴴ * (ctx.LA c) ^ ℓ = 1 ∧ (ctx.LA c) ^ ℓ * ((ctx.LA c) ^ ℓ)ᴴ = 1 :=
      fun c => unitary_pow (ctx.LA c) (ctx.hLA_unit c) ℓ
    let R := ((ctx.LA 1) ^ ℓ)ᴴ * (ctx.LA 0) ^ ℓ
    have hRU : Rᴴ * R = 1 ∧ R * Rᴴ = 1 := by
      have h1 : Rᴴ * R = 1 := by
        dsimp only [R]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc ((ctx.LA 0) ^ ℓ)ᴴ * (ctx.LA 1) ^ ℓ * (((ctx.LA 1) ^ ℓ)ᴴ * (ctx.LA 0) ^ ℓ)
            = ((ctx.LA 0) ^ ℓ)ᴴ * ((ctx.LA 1) ^ ℓ * ((ctx.LA 1) ^ ℓ)ᴴ) * (ctx.LA 0) ^ ℓ := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [(hPowLA 1).2, Matrix.mul_one, (hPowLA 0).1]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
    have hRJ : R * J = μ • (J * R) := by
      have h1 : R * J * Rᴴ = μ • J := by
        dsimp only [R]
        calc ((ctx.LA 1) ^ ℓ)ᴴ * (ctx.LA 0) ^ ℓ * J * (((ctx.LA 1) ^ ℓ)ᴴ * (ctx.LA 0) ^ ℓ)ᴴ
            = ((ctx.LA 1) ^ ℓ)ᴴ * ((ctx.LA 0) ^ ℓ * J * ((ctx.LA 0) ^ ℓ)ᴴ) * (ctx.LA 1) ^ ℓ := by
                rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
          _ = ((ctx.LA 1) ^ ℓ)ᴴ * (μ • ((ctx.LA 1) ^ ℓ * J * ((ctx.LA 1) ^ ℓ)ᴴ)) * (ctx.LA 1) ^ ℓ := by rw [hJ_eq]
          _ = μ • ((((ctx.LA 1) ^ ℓ)ᴴ * (ctx.LA 1) ^ ℓ) * J * (((ctx.LA 1) ^ ℓ)ᴴ * (ctx.LA 1) ^ ℓ)) := by
                rw [Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
          _ = μ • J := by rw [(hPowLA 1).1, Matrix.one_mul, Matrix.mul_one]
      calc R * J = (R * J * Rᴴ) * R := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hRU.1, Matrix.mul_one]
        _ = μ • (J * R) := by rw [h1, Matrix.smul_mul]
    have hFJ : Fᴴ * J * F = Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) := by
      ext c d
      have h1 : J = F * Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) * Fᴴ := by
        ext a1 a2
        simp [J, F, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      rw [h1]
      calc (Fᴴ * (F * Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) * Fᴴ) * F) c d
          = ((Fᴴ * F) * Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) * (Fᴴ * F)) c d := by simp only [Matrix.mul_assoc]
        _ = Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) c d := by rw [hF1, Matrix.one_mul, Matrix.mul_one]
    have hME : M * Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) = μ • (Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) * M) := by
      dsimp only [M]; rw [← hFJ]
      calc Fᴴ * R * F * (Fᴴ * J * F) = Fᴴ * (R * (F * Fᴴ) * J) * F := by simp only [Matrix.mul_assoc]
        _ = Fᴴ * (R * J) * F := by rw [hF2, Matrix.mul_one]
        _ = μ • (Fᴴ * (J * (F * Fᴴ) * R) * F) := by rw [hRJ, hF2, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
        _ = μ • (Fᴴ * J * F * (Fᴴ * R * F)) := by simp only [Matrix.mul_assoc]
    have h10 : M 1 0 = 0 := by
      have h := congrFun (congrFun hME 1) 1
      simp [Matrix.mul_apply, Matrix.single_apply] at h; exact h
    have hMU : Mᴴ * M = 1 ∧ M * Mᴴ = 1 := by
      have h1 : Mᴴ * M = 1 := by
        dsimp only [M]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc Fᴴ * (Rᴴ * F) * (Fᴴ * R * F) = Fᴴ * (Rᴴ * (F * Fᴴ) * R) * F := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hF2, Matrix.mul_one, hRU.1, Matrix.mul_one, hF1]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
    have h01 : M 0 1 = 0 := by
      have h00 := congrFun (congrFun hMU.1 0) 0
      have h01' := congrFun (congrFun hMU.1 0) 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
        h10, star_zero, zero_mul, add_zero, ite_true, show (0 : Qubit) ≠ 1 by decide, ite_false] at h00 h01'
      have hs00 : star (M 0 0) ≠ 0 := fun hz => by rw [hz, zero_mul] at h00; exact zero_ne_one h00
      exact (mul_eq_zero.mp h01').resolve_left hs00
    exact ⟨h01, h10⟩
  let L : CMatrix Qubit Qubit := Fᴴ * ctx.LA 1 * F
  have hLU : Lᴴ * L = 1 ∧ L * Lᴴ = 1 := by
    have h1 : Lᴴ * L = 1 := by
      dsimp only [L]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc Fᴴ * ((ctx.LA 1)ᴴ * F) * (Fᴴ * ctx.LA 1 * F)
          = Fᴴ * ((ctx.LA 1)ᴴ * (F * Fᴴ) * ctx.LA 1) * F := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hF2, Matrix.mul_one, (ctx.hLA_unit 1).1, Matrix.mul_one, hF1]
    exact ⟨h1, mul_eq_one_comm.mp h1⟩
  have hL_perm : (L 0 1 = 0 ∧ L 1 0 = 0) ∨ (L 0 0 = 0 ∧ L 1 1 = 0) := by
    let M1 := Fᴴ * ((ctx.LA 1)ᴴ * ctx.LA 0) * F
    let M2 := Fᴴ * (((ctx.LA 1) ^ 2)ᴴ * (ctx.LA 0) ^ 2) * F
    have hM1_off : M1 0 1 = 0 ∧ M1 1 0 = 0 := by simpa [M1] using hM_diag 1
    have hM2_off : M2 0 1 = 0 ∧ M2 1 0 = 0 := by simpa [M2] using hM_diag 2
    have hM1_dist : M1 0 0 ≠ M1 1 1 := by
      intro heq
      apply ctx.hTO_not_prop.1 (M1 0 0)
      have hM1_sc : M1 = M1 0 0 • 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hM1_off.1, hM1_off.2, heq]
      have hR1 : (ctx.LA 1)ᴴ * ctx.LA 0 = M1 0 0 • 1 := by
        calc (ctx.LA 1)ᴴ * ctx.LA 0 = F * M1 * Fᴴ := by
              dsimp only [M1]; calc _ = (F * Fᴴ) * ((ctx.LA 1)ᴴ * ctx.LA 0) * (F * Fᴴ) := by rw [hF2, Matrix.one_mul, Matrix.mul_one]
                _ = _ := by simp only [Matrix.mul_assoc]
          _ = M1 0 0 • 1 := by conv_lhs => rw [hM1_sc]; rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hF2]
      calc ctx.LA 0 = ctx.LA 1 * ((ctx.LA 1)ᴴ * ctx.LA 0) := by rw [← Matrix.mul_assoc, (ctx.hLA_unit 1).2, Matrix.one_mul]
        _ = M1 0 0 • ctx.LA 1 := by rw [hR1, Matrix.mul_smul, Matrix.mul_one]
    -- M2 = Lᴴ * M1 * L * M1, so (Lᴴ * M1 * L) 0 1 * M1 1 1 = M2 0 1 = 0!
    have hM2_eq : M2 = Lᴴ * M1 * L * M1 := by
      dsimp only [M2, M1, L]
      rw [sq, sq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      calc Fᴴ * ((ctx.LA 1)ᴴ * (ctx.LA 1)ᴴ * (ctx.LA 0 * ctx.LA 0)) * F
          = Fᴴ * (ctx.LA 1)ᴴ * (F * Fᴴ) * (ctx.LA 1)ᴴ * ctx.LA 0 * (F * Fᴴ) * ctx.LA 1 * (F * Fᴴ) *
              ((ctx.LA 1)ᴴ * ctx.LA 0) * F := by
                rw [hF2, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
                calc Fᴴ * ((ctx.LA 1)ᴴ * (ctx.LA 1)ᴴ * (ctx.LA 0 * ctx.LA 0)) * F
                    = Fᴴ * (ctx.LA 1)ᴴ * (ctx.LA 1)ᴴ * ctx.LA 0 * (ctx.LA 1 * (ctx.LA 1)ᴴ) * ctx.LA 0 * F := by
                        rw [(ctx.hLA_unit 1).2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
                  _ = _ := by simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    have hM1_unit : M1ᴴ * M1 = 1 := by
      dsimp only [M1]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
      calc Fᴴ * (((ctx.LA 0)ᴴ * ctx.LA 1) * F) * (Fᴴ * ((ctx.LA 1)ᴴ * ctx.LA 0) * F)
          = Fᴴ * (ctx.LA 0)ᴴ * (ctx.LA 1 * (F * Fᴴ) * (ctx.LA 1)ᴴ) * ctx.LA 0 * F := by simp only [Matrix.mul_assoc]
        _ = Fᴴ * ((ctx.LA 0)ᴴ * ctx.LA 0) * F := by
              rw [hF2, Matrix.mul_one, (ctx.hLA_unit 1).2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [(ctx.hLA_unit 0).1, Matrix.mul_one, hF1]
    have hM1_11_ne : M1 1 1 ≠ 0 := by
      intro h0
      have h := congrFun (congrFun hM1_unit 1) 1
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hM1_off.1, h0] at h
    have hLM1L_01 : (Lᴴ * M1 * L) 0 1 = 0 := by
      have h := congrFun (congrFun hM2_eq 0) 1
      rw [hM2_off.1, Matrix.mul_apply] at h
      simp only [Fin.sum_univ_two, hM1_off.1, mul_zero, zero_add] at h
      exact (mul_eq_zero.mp h.symm).resolve_right hM1_11_ne
    have hOrth01 := congrFun (congrFun hLU.1 0) 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
      show (0 : Qubit) ≠ 1 by decide, ite_false] at hOrth01
    have hExp : star (L 0 0) * M1 0 0 * L 0 1 + star (L 1 0) * M1 1 1 * L 1 1 = 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hM1_off.1, hM1_off.2] using hLM1L_01
    have hProd : (M1 0 0 - M1 1 1) * (star (L 0 0) * L 0 1) = 0 := by
      linear_combination hExp - M1 1 1 * hOrth01
    have hZero : star (L 0 0) * L 0 1 = 0 := (mul_eq_zero.mp hProd).resolve_left (sub_ne_zero.mpr hM1_dist)
    rcases mul_eq_zero.mp hZero with h00s | h01
    · have h00 : L 0 0 = 0 := star_eq_zero.mp h00s
      have h10_ne : L 1 0 ≠ 0 := by
        intro h10; have h := congrFun (congrFun hLU.1 0) 0
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h00, h10] at h
      have h11 : L 1 1 = 0 := by
        rw [h00, star_zero, zero_mul, zero_add] at hOrth01
        exact (mul_eq_zero.mp hOrth01).resolve_left (star_ne_zero.mpr h10_ne)
      exact Or.inr ⟨h00, h11⟩
    · have h00_ne : L 0 0 ≠ 0 := by
        intro h00; have h := congrFun (congrFun hLU.2 0) 0
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h00, h01] at h
      have h10 : L 1 0 = 0 := by
        have h := congrFun (congrFun hLU.2 0) 1
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
          h01, zero_mul, add_zero, show (0 : Qubit) ≠ 1 by decide, ite_false] at h
        exact star_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h00_ne)
      exact Or.inl ⟨h01, h10⟩
  exact hL_perm

/-- Helper (P7006 Step 4): `(localLiftA g)^2 * D^n ∈ ctx.G` forces `HF 1 0 = 0`. -/
private theorem p7006_step4_HF10 {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hgG : localLiftA g ∈ ctx.G)
    (hgU : gᴴ * g = 1 ∧ g * gᴴ = 1)
    (f : Qubit → Qubit → ℂ)
    (hf_orth : ∀ c d, star (f c) ⬝ᵥ f d = if c = d then 1 else 0)
    (hTrans : ∀ c : Qubit, g * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * gᴴ =
      Matrix.vecMulVec (f c) (star (f c)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)))
    (N : Qubit → CMatrix (Qubit × B) (Qubit × B))
    (hN_unit : ∀ c, (N c)ᴴ * N c = 1 ∧ N c * (N c)ᴴ = 1)
    (hg_factor : ∀ (c a a' : Qubit) (m : Qubit × B) (s : B), g (a, m) (a', (c, s)) = f c a * N c m (a', s))
    (H : CMatrix Qubit Qubit) (K : CMatrix B B)
    (hH_unit : Hᴴ * H = 1 ∧ H * Hᴴ = 1)
    (hK_unit : Kᴴ * K = 1 ∧ K * Kᴴ = 1)
    (hN10_eq : (N 1)ᴴ * N 0 = H ⊗ₖ K)
    (hAnnFromSlice : ∀ (M : CMatrix (Qubit × B) (Qubit × B)),
      (∀ (n : ℕ) (s1 s2 : B) (b1 b2 : Qubit),
        ∑ d1 : Qubit, ∑ d2 : Qubit, ((ctx.LB 0) ^ n) b1 d1 * star (((ctx.LB 1) ^ n) b2 d2) *
          Matrix.trace ((Matrix.of fun a2' a1' => ((N 1)ᴴ * M * N 0) (a2', s2) (a1', s1)) *
            ((ctx.LA 0) ^ n * blockA ctx.ω.matrix d1 d2 * ((ctx.LA 1) ^ n)ᴴ)) = 0) →
      ∀ (s1 s2 : B), CrossedAnn ctx (Matrix.of fun a2' a1' => ((N 1)ᴴ * M * N 0) (a2', s2) (a1', s1)))
    (hFactorOfAnnH : ∀ (T : CMatrix (Qubit × B) (Qubit × B)),
      (∀ s1 s2 : B, CrossedAnn ctx (Matrix.of fun a2' a1' => T (a2', s2) (a1', s1))) →
      ∃ K' : CMatrix B B, T = H ⊗ₖ K')
    (hNoBusOnlyP0 : ∀ (c : Qubit) (E : CMatrix B B),
      (N c)ᴴ * orderProj (B := B) 0 * N c ≠ (1 : CMatrix Qubit Qubit) ⊗ₖ E) :
    let F : CMatrix Qubit Qubit := Matrix.of fun a c => f c a
    (Fᴴ * H * F) 1 0 = 0 := by
  intro F
  let HF : CMatrix Qubit Qubit := Fᴴ * H * F
  let J : CMatrix Qubit Qubit := Matrix.vecMulVec (f 0) (star (f 1))
  have hF1 : Fᴴ * F = 1 := by
    ext c d; simpa [F, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.one_apply] using hf_orth c d
  have hF2 : F * Fᴴ = 1 := mul_eq_one_comm.mp hF1
  have hf_proj : ∀ c : Qubit, Matrix.vecMulVec (f c) (star (f c)) = F * diagProj2 c * Fᴴ := by
    intro c; ext a1 a2; rw [mul_diagProj2_mul_conjTranspose]; rfl
  have hBF := basisProj_props F ⟨hF1, hF2⟩
  have hCrossSlice := p7006_cross_slice ctx g f N hg_factor
  by_contra hHF10_ne
  let V : CMatrix (Qubit × B) (Qubit × B) := Matrix.of fun m1 m2 =>
    if m1.1 = 1 ∧ m2.1 = 0 then K m1.2 m2.2 else 0
  have hV_ann : ∀ (n : ℕ) (s1 s2 : B) (b1 b2 : Qubit),
      ∑ d1 : Qubit, ∑ d2 : Qubit, ((ctx.LB 0) ^ n) b1 d1 * star (((ctx.LB 1) ^ n) b2 d2) *
        Matrix.trace ((Matrix.of fun a2' a1' => ((N 1)ᴴ * V * N 0) (a2', s2) (a1', s1)) *
          ((ctx.LA 0) ^ n * blockA ctx.ω.matrix d1 d2 * ((ctx.LA 1) ^ n)ᴴ)) = 0 := by
    intro n s1 s2 b1 b2
    let W2 := localLiftA g * (localLiftA g * (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n)
    have hW2_mem : W2 ∈ ctx.G := ctx.hG_mul _ hgG _ (ctx.hG_mul _ hgG _ (sharedTemporalOp_pow_mem_G ctx n))
    let X : CMatrix (Qubit × B) (Qubit × B) := Matrix.single ((0 : Qubit), s1) ((1 : Qubit), s2) (1 : ℂ)
    have hX_tr : ∀ c : Qubit, Matrix.trace (orderProj (B := B) c * X) = 0 :=
      fun c => trace_orderProj_mul_single_cross c s1 s2
    have hAnn2 := ctx.hAnn _ hW2_mem X hX_tr
    let ρ1 := (localLiftA g * (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n) * (ctx.ω.matrix ⊗ₖ X) *
        (localLiftA g * (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n)ᴴ
    have hW2_eq : W2 * (ctx.ω.matrix ⊗ₖ X) * W2ᴴ = localLiftA g * ρ1 * (localLiftA g)ᴴ := by
      dsimp only [W2, ρ1]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hW2_eq] at hAnn2
    have hTrJ : Matrix.trace (Jᴴ * blockA (partialTraceRight (localLiftA g * ρ1 * (localLiftA g)ᴴ)) b1 b2) = 0 := by
      rw [hAnn2, show blockA (0 : CMatrix Path Path) b1 b2 = 0 from rfl, Matrix.mul_zero, Matrix.trace_zero]
    have hInner : Matrix.trace (Jᴴ * blockA (partialTraceRight (localLiftA g * ρ1 * (localLiftA g)ᴴ)) b1 b2) =
        HF 1 0 * (∑ d1 : Qubit, ∑ d2 : Qubit, ((ctx.LB 0) ^ n) b1 d1 * star (((ctx.LB 1) ^ n) b2 d2) *
          Matrix.trace ((Matrix.of fun a2' a1' => ((N 1)ᴴ * V * N 0) (a2', s2) (a1', s1)) *
            ((ctx.LA 0) ^ n * blockA ctx.ω.matrix d1 d2 * ((ctx.LA 1) ^ n)ᴴ))) := by
      have hSlV := hCrossSlice V n s1 s2 b1 b2
      have hTrV : Matrix.trace (Jᴴ * blockA (partialTraceRight (((1 : CMatrix Path Path) ⊗ₖ V) * ρ1)) b1 b2) =
          ∑ d1 : Qubit, ∑ d2 : Qubit, ((ctx.LB 0) ^ n) b1 d1 * star (((ctx.LB 1) ^ n) b2 d2) *
            Matrix.trace ((Matrix.of fun a2' a1' => ((N 1)ᴴ * V * N 0) (a2', s2) (a1', s1)) *
              ((ctx.LA 0) ^ n * blockA ctx.ω.matrix d1 d2 * ((ctx.LA 1) ^ n)ᴴ)) := by
        dsimp only [ρ1, X]; rw [hSlV, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        have hJJ : Matrix.trace (Jᴴ * Matrix.vecMulVec (f 0) (star (f 1))) = 1 := by
          have h1 : Jᴴ * J = Matrix.vecMulVec (f 1) (star (f 1)) := by
            ext a1 a2; simp only [J, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
              Pi.star_apply, star_mul', star_star]
            trans ((star (f 0) ⬝ᵥ f 0) * (f 1 a1 * star (f 1 a2)))
            · simp only [dotProduct, Pi.star_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
            · rw [hf_orth 0 0, if_pos rfl, one_mul]
          change Matrix.trace (Jᴴ * J) = 1
          rw [h1]; simpa [Matrix.trace, Matrix.vecMulVec_apply, dotProduct, mul_comm] using hf_orth 1 1
        rw [hJJ, mul_one]
      rw [← hTrV]
      have hPullJ : gᴴ * (Jᴴ ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * g = H ⊗ₖ V := by
        ext ⟨a1, ⟨c1, t1⟩⟩ ⟨a2, ⟨c2, t2⟩⟩
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          J, Matrix.vecMulVec_apply, Pi.star_apply, star_mul', star_star]
        trans ((∑ a : Qubit, star (f c1 a) * f 1 a) * (∑ a' : Qubit, star (f 0 a') * f c2 a') *
            ∑ m : Qubit × B, star (N c1 m (a1, t1)) * N c2 m (a2, t2))
        · trans (∑ a' : Qubit, ∑ m : Qubit × B,
              (∑ a : Qubit, star (g (a, m) (a1, (c1, t1))) * (f 1 a * star (f 0 a'))) * g (a', m) (a2, (c2, t2)))
          · rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun m _ => ?_
            congr 1
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single m]
            · simp [mul_comm]
            · intro m' _ hm'; simp [hm']
            · intro h; exact (h (Finset.mem_univ m)).elim
          · conv_lhs => simp only [hg_factor, star_mul', Finset.sum_mul, Finset.mul_sum]
            trans (∑ a' : Qubit, ∑ a : Qubit, ∑ m : Qubit × B,
                (star (f c1 a) * f 1 a) * (star (f 0 a') * f c2 a') * (star (N c1 m (a1, t1)) * N c2 m (a2, t2)))
            · refine Finset.sum_congr rfl fun a' _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => by ring
            · rw [Finset.sum_comm]
              trans ((∑ a : Qubit, star (f c1 a) * f 1 a) *
                  ∑ a' : Qubit, ∑ m : Qubit × B, (star (f 0 a') * f c2 a') * (star (N c1 m (a1, t1)) * N c2 m (a2, t2)))
              · rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => ?_
                simp_rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun m _ => by ring
              · rw [mul_assoc]; congr 1
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a' _ => ?_
                rw [Finset.mul_sum]
        · have h1 : ∑ a : Qubit, star (f c1 a) * f 1 a = if c1 = 1 then 1 else 0 := by simpa [dotProduct] using hf_orth c1 1
          have h2 : ∑ a' : Qubit, star (f 0 a') * f c2 a' = if 0 = c2 then 1 else 0 := by simpa [dotProduct] using hf_orth 0 c2
          rw [h1, h2]
          by_cases hc1 : c1 = 1 <;> by_cases hc2 : c2 = 0
          · subst hc1; subst hc2
            simp only [ite_true, one_mul, V, Matrix.of_apply, and_self]
            have hN := congrFun (congrFun hN10_eq (a1, t1)) (a2, t2)
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply] using hN
          · simp [V, hc1, hc2, eq_comm]
          · simp [V, hc1, hc2]
          · simp [V, hc1, hc2]
      have hLHS_eq : Matrix.trace (Jᴴ * blockA (partialTraceRight (localLiftA g * ρ1 * (localLiftA g)ᴴ)) b1 b2) =
          Matrix.trace ((H ⊗ₖ V) * (Matrix.of fun (x : Qubit × (Qubit × B)) (y : Qubit × (Qubit × B)) =>
            ρ1 ((x.1, b1), x.2) ((y.1, b2), y.2))) := by
        let R : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) :=
          Matrix.of fun x y => ρ1 ((x.1, b1), x.2) ((y.1, b2), y.2)
        have hBlkG : blockA (partialTraceRight (localLiftA g * ρ1 * (localLiftA g)ᴴ)) b1 b2 =
            partialTraceRight (g * R * gᴴ) := by
          ext a1 a2
          simp only [blockA, partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Fintype.sum_prod_type, R, Matrix.of_apply]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_comm, Finset.sum_eq_single b2]
          · simp only [localLiftA_apply, ite_true, one_mul]
            refine Finset.sum_congr rfl fun a2' _ => Finset.sum_congr rfl fun c2 _ => Finset.sum_congr rfl fun t2 _ => ?_
            congr 1; rw [Finset.sum_comm, Finset.sum_eq_single b1]
            · simp only [ite_true, one_mul]
            · intro d _ hd; apply Finset.sum_eq_zero; intro a1' _; apply Finset.sum_eq_zero; intro c1 _
              apply Finset.sum_eq_zero; intro t1 _; simp [Ne.symm hd]
            · intro h; exact (h (Finset.mem_univ b1)).elim
          · intro d _ hd; apply Finset.sum_eq_zero; intro a2' _; apply Finset.sum_eq_zero; intro c2 _
            apply Finset.sum_eq_zero; intro t2 _; simp [localLiftA_apply, Ne.symm hd]
          · intro h; exact (h (Finset.mem_univ b2)).elim
        rw [hBlkG, trace_mul_partialTraceRight, ← hPullJ]
        calc Matrix.trace ((Jᴴ ⊗ₖ 1) * (g * R * gᴴ))
            = Matrix.trace (((Jᴴ ⊗ₖ 1) * g * R) * gᴴ) := by simp only [Matrix.mul_assoc]
          _ = Matrix.trace (gᴴ * ((Jᴴ ⊗ₖ 1) * g * R)) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace ((gᴴ * (Jᴴ ⊗ₖ 1) * g) * R) := by simp only [Matrix.mul_assoc]
      have hR_factor : ∀ a1 a2 : Qubit, ∀ m1 m2 : Qubit × B,
          ρ1 ((a1, b1), m1) ((a2, b2), m2) =
            f 0 a1 * star (f 1 a2) * (∑ x1 : Qubit, ∑ x2 : Qubit, star (f 0 x1) * f 1 x2 * ρ1 ((x1, b1), m1) ((x2, b2), m2)) := by
        intro a1 a2 m1 m2
        have hP0 : ((Matrix.vecMulVec (f 0) (star (f 0)) ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ
            (1 : CMatrix (Qubit × B) (Qubit × B))) * ρ1 *
            ((Matrix.vecMulVec (f 1) (star (f 1)) ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ
            (1 : CMatrix (Qubit × B) (Qubit × B))) = ρ1 := by
          have hL0 : localLiftA (Matrix.vecMulVec (f 0) (star (f 0)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) *
              localLiftA g * ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 0) =
              localLiftA g * ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 0) := by
            have hLiftP : (1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 0 =
                localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) 0) := by
              ext ⟨⟨x1, y1⟩, m1'⟩ ⟨⟨x2, y2⟩, m2'⟩
              simp only [localLiftA_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
              by_cases hx : x1 = x2 <;> by_cases hy : y1 = y2 <;> simp [hx, hy]
            rw [hLiftP, localLiftA_mul, localLiftA_mul, localLiftA_mul]; congr 1
            have hPc2 : ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) 0) *
                ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) 0) =
                (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) 0 := by
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, orderProj_mul, if_pos rfl]
            calc (Matrix.vecMulVec (f 0) (star (f 0)) ⊗ₖ 1) * g * (1 ⊗ₖ orderProj 0)
                = (g * (1 ⊗ₖ orderProj 0) * gᴴ) * g * (1 ⊗ₖ orderProj 0) := by rw [hTrans 0]
              _ = g * ((1 ⊗ₖ orderProj 0) * (gᴴ * g) * (1 ⊗ₖ orderProj 0)) := by simp only [Matrix.mul_assoc]
              _ = g * (1 ⊗ₖ orderProj 0) := by rw [hgU.1, Matrix.mul_one, hPc2]
          have hR1 : ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 1) * (localLiftA g)ᴴ *
              localLiftA (Matrix.vecMulVec (f 1) (star (f 1)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
              ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 1) * (localLiftA g)ᴴ := by
            have h1 := congrArg Matrix.conjTranspose (show localLiftA (Matrix.vecMulVec (f 1) (star (f 1)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) *
                localLiftA g * ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 1) =
                localLiftA g * ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 1) from by
              have hLiftP : (1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 1 =
                  localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) 1) := by
                ext ⟨⟨x1, y1⟩, m1'⟩ ⟨⟨x2, y2⟩, m2'⟩
                simp only [localLiftA_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
                by_cases hx : x1 = x2 <;> by_cases hy : y1 = y2 <;> simp [hx, hy]
              rw [hLiftP, localLiftA_mul, localLiftA_mul, localLiftA_mul]; congr 1
              have hPc2 : ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) 1) *
                  ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) 1) =
                  (1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) 1 := by
                rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, orderProj_mul, if_pos rfl]
              calc (Matrix.vecMulVec (f 1) (star (f 1)) ⊗ₖ 1) * g * (1 ⊗ₖ orderProj 1)
                  = (g * (1 ⊗ₖ orderProj 1) * gᴴ) * g * (1 ⊗ₖ orderProj 1) := by rw [hTrans 1]
                _ = g * ((1 ⊗ₖ orderProj 1) * (gᴴ * g) * (1 ⊗ₖ orderProj 1)) := by simp only [Matrix.mul_assoc]
                _ = g * (1 ⊗ₖ orderProj 1) := by rw [hgU.1, Matrix.mul_one, hPc2])
            have hPfH : (localLiftA (Matrix.vecMulVec (f 1) (star (f 1)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))))ᴴ =
                localLiftA (Matrix.vecMulVec (f 1) (star (f 1)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) := by
              rw [localLiftA_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hf_proj 1, (hBF.1 1).eq]
            have hOP1H : ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 1)ᴴ = (1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 1 := by
              rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (orderProj_herm 1).eq]
            simpa [Matrix.conjTranspose_mul, hPfH, hOP1H, Matrix.mul_assoc] using h1
          have hLiftPf : ∀ c : Qubit,
              ((Matrix.vecMulVec (f c) (star (f c)) ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ
                (1 : CMatrix (Qubit × B) (Qubit × B))) =
              localLiftA (Matrix.vecMulVec (f c) (star (f c)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) := by
            intro c; ext ⟨⟨x1, y1⟩, m1'⟩ ⟨⟨x2, y2⟩, m2'⟩
            simp only [localLiftA_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
            by_cases hy : y1 = y2 <;> by_cases hm : m1' = m2' <;> simp [hy, hm]
          have hMid : (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n * (ctx.ω.matrix ⊗ₖ X) *
              ((sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n)ᴴ =
              ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 0) *
                ((sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n * (ctx.ω.matrix ⊗ₖ X) *
                  ((sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n)ᴴ) *
                ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 1) := by
            have hOPX : orderProj (B := B) 0 * X * orderProj (B := B) 1 = X := by
              have hOP_eq : ∀ d : Qubit, orderProj (B := B) d = diagProj2 d ⊗ₖ (1 : CMatrix B B) := by
                intro d; ext ⟨d1, t1⟩ ⟨d2, t2⟩
                fin_cases d <;> fin_cases d1 <;> fin_cases d2 <;> by_cases ht : t1 = t2 <;>
                  simp [orderProj, diagProj2, ht]
              have hX_eq : X = Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Matrix.single s1 s2 (1 : ℂ) := by
                ext ⟨d1, t1⟩ ⟨d2, t2⟩
                simp only [X, Matrix.kroneckerMap_apply, Matrix.single_apply, Prod.mk.injEq]
                by_cases h1 : (0 : Qubit) = d1 <;> by_cases h2 : s1 = t1 <;>
                  by_cases h3 : (1 : Qubit) = d2 <;> by_cases h4 : s2 = t2 <;> simp [h1, h2, h3, h4]
              rw [hOP_eq 0, hOP_eq 1, hX_eq, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
                Matrix.one_mul, Matrix.mul_one]
              congr 1
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [diagProj2, Matrix.mul_apply, Matrix.single_apply]
            have hDcomm : ∀ c : Qubit,
                ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) c) * (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n =
                (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n * ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) c) := by
              intro c; rw [sharedTemporalOp_pow, sharedTemporalOp]
              simp only [Fin.sum_univ_two, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
                Matrix.one_mul, Matrix.mul_one, orderProj_mul]
              rcases qubit_eq_zero_or_one' c with rfl | rfl <;> simp
            let D0 := (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n
            have hDcommH : ∀ c : Qubit, D0ᴴ * ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) c) =
                ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) c) * D0ᴴ := by
              intro c
              have h := congrArg Matrix.conjTranspose (hDcomm c)
              have hOPH : ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) c)ᴴ = (1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) c := by
                rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (orderProj_herm c).eq]
              simpa [D0, Matrix.conjTranspose_mul, hOPH] using h
            change D0 * (ctx.ω.matrix ⊗ₖ X) * D0ᴴ =
              ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 0) * (D0 * (ctx.ω.matrix ⊗ₖ X) * D0ᴴ) *
                ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 1)
            calc D0 * (ctx.ω.matrix ⊗ₖ X) * D0ᴴ
                = D0 * (((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 0) * (ctx.ω.matrix ⊗ₖ X) *
                    ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 1)) * D0ᴴ := by
                      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hOPX]
              _ = ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 0) * (D0 * (ctx.ω.matrix ⊗ₖ X) * D0ᴴ) *
                    ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 1) := by
                      calc _ = (D0 * (1 ⊗ₖ orderProj 0)) * (ctx.ω.matrix ⊗ₖ X) * ((1 ⊗ₖ orderProj 1) * D0ᴴ) := by
                            simp only [Matrix.mul_assoc]
                        _ = ((1 ⊗ₖ orderProj 0) * D0) * (ctx.ω.matrix ⊗ₖ X) * (D0ᴴ * (1 ⊗ₖ orderProj 1)) := by
                            rw [← hDcomm 0, ← hDcommH 1]
                        _ = _ := by simp only [Matrix.mul_assoc]
          let M0 := (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n * (ctx.ω.matrix ⊗ₖ X) *
              ((sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n)ᴴ
          have hρ1_eq : ρ1 = localLiftA g * M0 * (localLiftA g)ᴴ := by
            dsimp only [ρ1, M0]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          change M0 = ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 0) * M0 *
              ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 1) at hMid
          rw [hLiftPf 0, hLiftPf 1, hρ1_eq]
          conv_lhs => rw [hMid]
          calc localLiftA (Matrix.vecMulVec (f 0) (star (f 0)) ⊗ₖ 1) *
                (localLiftA g * (((1 ⊗ₖ orderProj 0) * M0 * (1 ⊗ₖ orderProj 1))) * (localLiftA g)ᴴ) *
                localLiftA (Matrix.vecMulVec (f 1) (star (f 1)) ⊗ₖ 1)
              = (localLiftA (Matrix.vecMulVec (f 0) (star (f 0)) ⊗ₖ 1) * localLiftA g * (1 ⊗ₖ orderProj 0)) * M0 *
                ((1 ⊗ₖ orderProj 1) * (localLiftA g)ᴴ * localLiftA (Matrix.vecMulVec (f 1) (star (f 1)) ⊗ₖ 1)) := by
                  simp only [Matrix.mul_assoc]
            _ = (localLiftA g * (1 ⊗ₖ orderProj 0)) * M0 * ((1 ⊗ₖ orderProj 1) * (localLiftA g)ᴴ) := by rw [hL0, hR1]
            _ = localLiftA g * ((1 ⊗ₖ orderProj 0) * M0 * (1 ⊗ₖ orderProj 1)) * (localLiftA g)ᴴ := by simp only [Matrix.mul_assoc]
            _ = localLiftA g * M0 * (localLiftA g)ᴴ := by rw [← hMid]
        have hEnt := congrFun (congrFun hP0 ((a1, b1), m1)) ((a2, b2), m2)
        rw [← hEnt]
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply,
          Matrix.one_apply]
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m2]
        · simp only [ite_true, mul_one]
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b2]
          · simp only [ite_true, mul_one]
            trans (∑ x2 : Qubit, (∑ x1 : Qubit, f 0 a1 * star (f 0 x1) * ρ1 ((x1, b1), m1) ((x2, b2), m2)) *
                (f 1 x2 * star (f 1 a2)))
            · refine Finset.sum_congr rfl fun x2 _ => ?_
              congr 1
              rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m1]
              · simp only [ite_true, mul_one]
                rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b1]
                · simp
                · intro d _ hd; apply Finset.sum_eq_zero; intro x1 _; simp [Ne.symm hd]
                · intro h; exact (h (Finset.mem_univ b1)).elim
              · intro m _ hm; apply Finset.sum_eq_zero; intro p _; simp [Ne.symm hm]
              · intro h; exact (h (Finset.mem_univ m1)).elim
            · simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => by ring
          · intro d _ hd; apply Finset.sum_eq_zero; intro x2 _; simp [hd]
          · intro h; exact (h (Finset.mem_univ b2)).elim
        · intro m _ hm; apply Finset.sum_eq_zero; intro p _; simp [hm]
        · intro h; exact (h (Finset.mem_univ m2)).elim
      rw [hLHS_eq]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
        blockA, partialTraceRight, Matrix.one_apply, J, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, star_mul', star_star]
      have hRHS_eq :
          (∑ a1 : Qubit, ∑ a2 : Qubit, (star (f 0 a2) * f 1 a1) *
            ∑ m1 : Qubit × B, ∑ x : Path × (Qubit × B),
              ((if (a2, b1) = x.1 then (1 : ℂ) else 0) * V m1 x.2) * ρ1 x ((a1, b2), m1)) =
          ∑ m1 : Qubit × B, ∑ m2 : Qubit × B, V m1 m2 *
            (∑ x1 : Qubit, ∑ x2 : Qubit, star (f 0 x1) * f 1 x2 * ρ1 ((x1, b1), m2) ((x2, b2), m1)) := by
        trans (∑ a1 : Qubit, ∑ a2 : Qubit, (star (f 0 a2) * f 1 a1) *
            ∑ m1 : Qubit × B, ∑ m2 : Qubit × B, V m1 m2 * ρ1 ((a2, b1), m2) ((a1, b2), m1))
        · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun m1 _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_eq_single (a2, b1)]
          · simp only [ite_true, one_mul]
          · intro p _ hp; apply Finset.sum_eq_zero; intro m2 _; simp [Ne.symm hp]
          · intro h; exact (h (Finset.mem_univ (a2, b1))).elim
        · simp_rw [Finset.mul_sum]
          trans (∑ m1 : Qubit × B, ∑ m2 : Qubit × B, ∑ a2 : Qubit, ∑ a1 : Qubit,
              V m1 m2 * (star (f 0 a2) * f 1 a1 * ρ1 ((a2, b1), m2) ((a1, b2), m1)))
          · trans (∑ a1 : Qubit, ∑ m1 : Qubit × B, ∑ m2 : Qubit × B, ∑ a2 : Qubit,
                V m1 m2 * (star (f 0 a2) * f 1 a1 * ρ1 ((a2, b1), m2) ((a1, b2), m1)))
            · refine Finset.sum_congr rfl fun a1 _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m1 _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m2 _ => Finset.sum_congr rfl fun a2 _ => by ring
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m1 _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m2 _ => ?_
              exact Finset.sum_comm
          · rfl
      rw [hRHS_eq]
      have hHF10_sum : HF 1 0 = ∑ a1 : Qubit, ∑ a2 : Qubit, star (f 1 a1) * H a1 a2 * f 0 a2 := by
        simp only [HF, F, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hHF10_sum]
      let S : (Qubit × B) → (Qubit × B) → ℂ := fun m1 m2 =>
        ∑ x1 : Qubit, ∑ x2 : Qubit, star (f 0 x1) * f 1 x2 * ρ1 ((x1, b1), m2) ((x2, b2), m1)
      change (∑ x : Qubit × (Qubit × B), ∑ y : Qubit × (Qubit × B),
          (H x.1 y.1 * V x.2 y.2) * ρ1 ((y.1, b1), y.2) ((x.1, b2), x.2)) =
        (∑ a1 : Qubit, ∑ a2 : Qubit, star (f 1 a1) * H a1 a2 * f 0 a2) *
          ∑ m1 : Qubit × B, ∑ m2 : Qubit × B, V m1 m2 * S m1 m2
      trans (∑ m1 : Qubit × B, ∑ m2 : Qubit × B,
          (∑ a1 : Qubit, ∑ a2 : Qubit, star (f 1 a1) * H a1 a2 * f 0 a2) * (V m1 m2 * S m1 m2))
      · rw [Fintype.sum_prod_type]
        trans (∑ a1 : Qubit, ∑ m1 : Qubit × B, ∑ a2 : Qubit, ∑ m2 : Qubit × B,
            (H a1 a2 * V m1 m2) * (f 0 a2 * star (f 1 a1) * S m1 m2))
        · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun m1 _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun m2 _ => ?_
          rw [hR_factor a2 a1 m2 m1]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m1 _ => ?_
          trans (∑ a1 : Qubit, ∑ m2 : Qubit × B, ∑ a2 : Qubit,
              (H a1 a2 * V m1 m2) * (f 0 a2 * star (f 1 a1) * S m1 m2))
          · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m2 _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a1 _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a2 _ => by ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m1 _ => ?_
        rw [Finset.mul_sum]
    rw [hInner] at hTrJ
    exact (mul_eq_zero.mp hTrJ).resolve_left hHF10_ne
  have hAnnV := hAnnFromSlice V hV_ann
  obtain ⟨K'', hK''⟩ := hFactorOfAnnH ((N 1)ᴴ * V * N 0) hAnnV
  have hN0V : (N 0)ᴴ * V * N 0 = (1 : CMatrix Qubit Qubit) ⊗ₖ (Kᴴ * K'') := by
    calc (N 0)ᴴ * V * N 0
        = ((N 1)ᴴ * N 0)ᴴ * ((N 1)ᴴ * V * N 0) := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            calc (N 0)ᴴ * V * N 0 = (N 0)ᴴ * (N 1 * (N 1)ᴴ) * V * N 0 := by rw [(hN_unit 1).2, Matrix.mul_one]
              _ = _ := by simp only [Matrix.mul_assoc]
      _ = (H ⊗ₖ K)ᴴ * (H ⊗ₖ K'') := by rw [hN10_eq, hK'']
      _ = (1 : CMatrix Qubit Qubit) ⊗ₖ (Kᴴ * K'') := by
            rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hH_unit.1]
  have hVV : Vᴴ * V = orderProj (B := B) 0 := by
    ext ⟨c1, t1⟩ ⟨c2, t2⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply, orderProj,
      Matrix.diagonal_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single 1]
    · rcases qubit_eq_zero_or_one' c1 with rfl | rfl <;> rcases qubit_eq_zero_or_one' c2 with rfl | rfl
      · have h := congrFun (congrFun hK_unit.1 t1) t2
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      · simp
      · simp
      · simp
    · intro c _ hc; apply Finset.sum_eq_zero; intro t _; simp [hc]
    · intro h; exact (h (Finset.mem_univ 1)).elim
  apply hNoBusOnlyP0 0 ((Kᴴ * K'')ᴴ * (Kᴴ * K''))
  calc (N 0)ᴴ * orderProj (B := B) 0 * N 0
      = ((N 0)ᴴ * V * N 0)ᴴ * ((N 0)ᴴ * V * N 0) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          calc (N 0)ᴴ * orderProj 0 * N 0 = (N 0)ᴴ * (Vᴴ * (N 0 * (N 0)ᴴ) * V) * N 0 := by
                rw [(hN_unit 0).2, Matrix.mul_one, hVV]
            _ = _ := by simp only [Matrix.mul_assoc]
    _ = (1 : CMatrix Qubit Qubit) ⊗ₖ ((Kᴴ * K'')ᴴ * (Kᴴ * K'')) := by
          rw [hN0V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Helper (P7006 Step 5): From `L := Fᴴ * LA 1 * F` diagonal/anti-diagonal, `HF := Fᴴ * H * F`
with `HF 1 0 = 0`, `CrossedAnn ctx H`, and `(LA 1)ᴴ * H * LA 0 = lam • H`, derive `False` via `TO+`. -/
private theorem p7006_step5_final {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B)
    (F H : CMatrix Qubit Qubit)
    (hF1 : Fᴴ * F = 1) (hF2 : F * Fᴴ = 1)
    (hH_unit : Hᴴ * H = 1 ∧ H * Hᴴ = 1)
    (hH_ann : CrossedAnn ctx H)
    (lam : ℂ) (hlam : (ctx.LA 1)ᴴ * H * ctx.LA 0 = lam • H)
    (hL_perm : let L := Fᴴ * ctx.LA 1 * F; (L 0 1 = 0 ∧ L 1 0 = 0) ∨ (L 0 0 = 0 ∧ L 1 1 = 0))
    (hHF_10 : (Fᴴ * H * F) 1 0 = 0) :
    False := by
  let L : CMatrix Qubit Qubit := Fᴴ * ctx.LA 1 * F
  let HF : CMatrix Qubit Qubit := Fᴴ * H * F
  change (L 0 1 = 0 ∧ L 1 0 = 0) ∨ (L 0 0 = 0 ∧ L 1 1 = 0) at hL_perm
  change HF 1 0 = 0 at hHF_10
  have hHF_unit : HFᴴ * HF = 1 ∧ HF * HFᴴ = 1 := by
    have h1 : HFᴴ * HF = 1 := by
      dsimp only [HF]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc Fᴴ * (Hᴴ * F) * (Fᴴ * H * F) = Fᴴ * (Hᴴ * (F * Fᴴ) * H) * F := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hF2, Matrix.mul_one, hH_unit.1, Matrix.mul_one, hF1]
    exact ⟨h1, mul_eq_one_comm.mp h1⟩
  have hHF_01 : HF 0 1 = 0 := by
    have h00 := congrFun (congrFun hHF_unit.1 0) 0
    have h01 := congrFun (congrFun hHF_unit.1 0) 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
      hHF_10, star_zero, zero_mul, add_zero, ite_true, show (0 : Qubit) ≠ 1 by decide, ite_false] at h00 h01
    have hs00 : star (HF 0 0) ≠ 0 := fun hz => by rw [hz, zero_mul] at h00; exact zero_ne_one h00
    exact (mul_eq_zero.mp h01).resolve_left hs00
  have hHF_norm0 : star (HF 0 0) * HF 0 0 = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hHF_10] using congrFun (congrFun hHF_unit.1 0) 0
  have hHF_norm1 : star (HF 1 1) * HF 1 1 = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hHF_01] using congrFun (congrFun hHF_unit.1 1) 1
  have hHF_opp : HF 1 1 = -HF 0 0 := by
    let rA : CMatrix Qubit Qubit := blockA ctx.ω.matrix 0 0 + blockA ctx.ω.matrix 1 1
    obtain ⟨hrA_pos, hrA_tr, hrA_span⟩ := reducedA_props ctx.ω
    have hTrHrA : Matrix.trace (H * rA) = 0 := trace_eq_zero_of_crossedAnn_inSpanA ctx hH_ann hrA_span
    let R := Fᴴ * rA * F
    have hR_pos : R.PosSemidef := by
      dsimp only [R]; simpa only [Matrix.conjTranspose_conjTranspose] using hrA_pos.mul_mul_conjTranspose_same Fᴴ
    have hR_tr : R 0 0 + R 1 1 = 1 := by
      have h1 : Matrix.trace R = 1 := by
        dsimp only [R]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hF2, Matrix.one_mul, hrA_tr]
      simpa [Matrix.trace, Fin.sum_univ_two] using h1
    have hTrHFR : Matrix.trace (HF * R) = 0 := by
      dsimp only [HF, R]
      calc Matrix.trace ((Fᴴ * H * F) * (Fᴴ * rA * F))
          = Matrix.trace (Fᴴ * (H * (F * Fᴴ) * rA) * F) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (F * (Fᴴ * (H * rA))) := by rw [hF2, Matrix.mul_one, Matrix.trace_mul_comm]
        _ = Matrix.trace ((F * Fᴴ) * (H * rA)) := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hF2, Matrix.one_mul, hTrHrA]
    have hEq0 : HF 0 0 * R 0 0 + HF 1 1 * R 1 1 = 0 := by
      simpa [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, hHF_01, hHF_10] using hTrHFR
    have hw0 := hR_pos.diag_nonneg (i := 0); have hw1 := hR_pos.diag_nonneg (i := 1)
    rw [Complex.nonneg_iff] at hw0 hw1
    let w0 : ℝ := (R 0 0).re; let w1 : ℝ := (R 1 1).re
    have hR0 : R 0 0 = (w0 : ℂ) := Complex.ext rfl hw0.2.symm
    have hR1 : R 1 1 = (w1 : ℂ) := Complex.ext rfl hw1.2.symm
    have hw_sum : w0 + w1 = 1 := by
      have h := congrArg Complex.re hR_tr; simpa [w0, w1] using h
    have hNS0 : Complex.normSq (HF 0 0) = 1 := by
      have h := congrArg Complex.re hHF_norm0
      simpa [Complex.star_def, mul_comm, Complex.mul_conj] using h
    have hNS1 : Complex.normSq (HF 1 1) = 1 := by
      have h := congrArg Complex.re hHF_norm1
      simpa [Complex.star_def, mul_comm, Complex.mul_conj] using h
    have hEq_neg : HF 0 0 * (w0 : ℂ) = -(HF 1 1 * (w1 : ℂ)) := by
      rw [← hR0, ← hR1]; exact eq_neg_of_add_eq_zero_left hEq0
    have hNS_eq := congrArg Complex.normSq hEq_neg
    simp only [Complex.normSq_neg, map_mul, hNS0, hNS1, one_mul, Complex.normSq_ofReal] at hNS_eq
    have hw_eq : w0 = w1 := by
      have h1 : (w0 - w1) * (w0 + w1) = 0 := by linear_combination hNS_eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (by linarith))
    have hw0_ne : (w0 : ℂ) ≠ 0 := by exact_mod_cast (by linarith : w0 ≠ 0)
    have hSumH : (HF 0 0 + HF 1 1) * (w0 : ℂ) = 0 := by
      rw [hR0, hR1, ← hw_eq] at hEq0; linear_combination hEq0
    exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hSumH).resolve_right hw0_ne)
  have hHF_conj_L : HFᴴ * L * HF = L ∨ HFᴴ * L * HF = -L := by
    rcases hL_perm with ⟨h01, h10⟩ | ⟨h00, h11⟩
    · left; ext i j
      rcases qubit_eq_zero_or_one' i with rfl | rfl <;> rcases qubit_eq_zero_or_one' j with rfl | rfl <;>
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          hHF_01, hHF_10, h01, h10, star_zero, mul_zero, zero_mul, add_zero, zero_add]
      · linear_combination L 0 0 * hHF_norm0
      · linear_combination L 1 1 * hHF_norm1
    · right; ext i j
      rcases qubit_eq_zero_or_one' i with rfl | rfl <;> rcases qubit_eq_zero_or_one' j with rfl | rfl <;>
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.neg_apply, Fin.sum_univ_two,
          hHF_01, hHF_10, h00, h11, hHF_opp, star_zero, star_neg, mul_zero, zero_mul, add_zero, zero_add,
          neg_mul, mul_neg, neg_zero]
      · linear_combination -(L 0 1 * hHF_norm0)
      · linear_combination -(L 1 0 * hHF_norm0)
  have hLA0_eq : ctx.LA 0 = lam • (Hᴴ * ctx.LA 1 * H) := by
    calc ctx.LA 0 = (Hᴴ * ctx.LA 1) * ((ctx.LA 1)ᴴ * H * ctx.LA 0) := by
          calc _ = (Hᴴ * (ctx.LA 1 * (ctx.LA 1)ᴴ) * H) * ctx.LA 0 := by
                rw [(ctx.hLA_unit 1).2, Matrix.mul_one, hH_unit.1, Matrix.one_mul]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = lam • (Hᴴ * ctx.LA 1 * H) := by rw [hlam, Matrix.mul_smul]
  have hH_conj : Hᴴ * ctx.LA 1 * H = ctx.LA 1 ∨ Hᴴ * ctx.LA 1 * H = -ctx.LA 1 := by
    have hLink : F * (HFᴴ * L * HF) * Fᴴ = Hᴴ * ctx.LA 1 * H := by
      dsimp only [HF, L]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc F * (Fᴴ * (Hᴴ * F) * (Fᴴ * ctx.LA 1 * F) * (Fᴴ * H * F)) * Fᴴ
          = (F * Fᴴ) * Hᴴ * (F * Fᴴ) * ctx.LA 1 * (F * Fᴴ) * H * (F * Fᴴ) := by simp only [Matrix.mul_assoc]
        _ = Hᴴ * ctx.LA 1 * H := by rw [hF2, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
    rcases hHF_conj_L with hpos | hneg
    · left; rw [← hLink, hpos]; dsimp only [L]
      calc F * (Fᴴ * ctx.LA 1 * F) * Fᴴ = (F * Fᴴ) * ctx.LA 1 * (F * Fᴴ) := by simp only [Matrix.mul_assoc]
        _ = ctx.LA 1 := by rw [hF2, Matrix.one_mul, Matrix.mul_one]
    · right; rw [← hLink, hneg, Matrix.mul_neg, Matrix.neg_mul]; dsimp only [L]
      congr 1
      calc F * (Fᴴ * ctx.LA 1 * F) * Fᴴ = (F * Fᴴ) * ctx.LA 1 * (F * Fᴴ) := by simp only [Matrix.mul_assoc]
        _ = ctx.LA 1 := by rw [hF2, Matrix.one_mul, Matrix.mul_one]
  rcases hH_conj with hpos | hneg
  · exact ctx.hTO_not_prop.1 lam (by rw [hLA0_eq, hpos])
  · exact ctx.hTO_not_prop.1 (-lam) (by rw [hLA0_eq, hneg, smul_neg, neg_smul])

/-- **P7006 Bare Complete Order Transfer Exclusion (All Non-Product Ranks 2, 3, 4):**
No bare local A-letter `g` (`localLiftA g ∈ ctx.G`) can execute a complete order transfer
`g * (1_A ⊗ₖ orderProj c) * gᴴ = |f c⟩⟨f c| ⊗ₖ 1_M` (`f 0, f 1` orthonormal)! -/
theorem p7006_no_bare_complete_transfer {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (hNotProd : ¬ IsProductState ctx.ω.matrix)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hgG : localLiftA g ∈ ctx.G)
    (f : Qubit → Qubit → ℂ)
    (hf_orth : ∀ c d, star (f c) ⬝ᵥ f d = if c = d then 1 else 0)
    (hTrans : ∀ c : Qubit, g * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * gᴴ =
      Matrix.vecMulVec (f c) (star (f c)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) :
    False := by
  have hgU := localLiftA_unitary_of_mem_G ctx g hgG
  let F : CMatrix Qubit Qubit := Matrix.of fun a c => f c a
  have hF1 : Fᴴ * F = 1 := by
    ext c d; simpa [F, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.one_apply] using hf_orth c d
  have hF2 : F * Fᴴ = 1 := mul_eq_one_comm.mp hF1
  have hf_proj : ∀ c : Qubit, Matrix.vecMulVec (f c) (star (f c)) = F * diagProj2 c * Fᴴ := by
    intro c; ext a1 a2; rw [mul_diagProj2_mul_conjTranspose]; rfl
  have hBF := basisProj_props F ⟨hF1, hF2⟩
  obtain ⟨N, hN_unit, hg_factor⟩ := p7006_extract_N g hgU f hf_orth hTrans
  have hCrossSlice := p7006_cross_slice ctx g f N hg_factor
  have hAnnFromSlice : ∀ (M : CMatrix (Qubit × B) (Qubit × B)),
      (∀ (n : ℕ) (s1 s2 : B) (b1 b2 : Qubit),
        ∑ d1 : Qubit, ∑ d2 : Qubit, ((ctx.LB 0) ^ n) b1 d1 * star (((ctx.LB 1) ^ n) b2 d2) *
          Matrix.trace ((Matrix.of fun a2' a1' => ((N 1)ᴴ * M * N 0) (a2', s2) (a1', s1)) *
            ((ctx.LA 0) ^ n * blockA ctx.ω.matrix d1 d2 * ((ctx.LA 1) ^ n)ᴴ)) = 0) →
      ∀ (s1 s2 : B), CrossedAnn ctx (Matrix.of fun a2' a1' => ((N 1)ᴴ * M * N 0) (a2', s2) (a1', s1)) := by
    intro M hZero s1 s2 n d1 d2
    let S : CMatrix Qubit Qubit := Matrix.of fun d1' d2' =>
      Matrix.trace ((Matrix.of fun a2' a1' => ((N 1)ᴴ * M * N 0) (a2', s2) (a1', s1)) *
        ((ctx.LA 0) ^ n * blockA ctx.ω.matrix d1' d2' * ((ctx.LA 1) ^ n)ᴴ))
    have hMat0 : (ctx.LB 0) ^ n * S * ((ctx.LB 1) ^ n)ᴴ = 0 := by
      ext b1 b2
      have h := hZero n s1 s2 b1 b2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply, S, Matrix.of_apply,
        Fin.sum_univ_two] at h ⊢
      linear_combination h
    have hPowU : ∀ c : Qubit, ((ctx.LB c) ^ n)ᴴ * (ctx.LB c) ^ n = 1 := fun c =>
      (unitary_pow (ctx.LB c) (ctx.hLB_unit c) n).1
    have hS0 : S = 0 := by
      calc S = ((ctx.LB 0) ^ n)ᴴ * ((ctx.LB 0) ^ n * S * ((ctx.LB 1) ^ n)ᴴ) * (ctx.LB 1) ^ n := by
            calc _ = (((ctx.LB 0) ^ n)ᴴ * (ctx.LB 0) ^ n) * S * (((ctx.LB 1) ^ n)ᴴ * (ctx.LB 1) ^ n) := by
                  rw [hPowU 0, hPowU 1, Matrix.one_mul, Matrix.mul_one]
              _ = _ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hMat0, Matrix.mul_zero, Matrix.zero_mul]
    exact congrFun (congrFun hS0 d1) d2
  have hF01_ne : Matrix.vecMulVec (f 0) (star (f 1)) ≠ 0 := by
    intro h0
    have hf0 : ∃ a1, f 0 a1 ≠ 0 := by by_contra h; push_neg at h; have h1 := hf_orth 0 0; simp [dotProduct, h] at h1
    have hf1 : ∃ a2, f 1 a2 ≠ 0 := by by_contra h; push_neg at h; have h1 := hf_orth 1 1; simp [dotProduct, h] at h1
    obtain ⟨a1, ha1⟩ := hf0; obtain ⟨a2, ha2⟩ := hf1
    have hE := congrFun (congrFun h0 a1) a2
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply] at hE
    exact mul_ne_zero ha1 (star_ne_zero.mpr ha2) hE
  have hAnn_N10 : ∀ s1 s2 : B, CrossedAnn ctx (Matrix.of fun a2' a1' => ((N 1)ᴴ * N 0) (a2', s2) (a1', s1)) := by
    have hZ : ∀ (n : ℕ) (s1 s2 : B) (b1 b2 : Qubit),
        ∑ d1 : Qubit, ∑ d2 : Qubit, ((ctx.LB 0) ^ n) b1 d1 * star (((ctx.LB 1) ^ n) b2 d2) *
          Matrix.trace ((Matrix.of fun a2' a1' => ((N 1)ᴴ * (1 : CMatrix (Qubit × B) (Qubit × B)) * N 0) (a2', s2) (a1', s1)) *
            ((ctx.LA 0) ^ n * blockA ctx.ω.matrix d1 d2 * ((ctx.LA 1) ^ n)ᴴ)) = 0 := by
      intro n s1 s2 b1 b2
      have hWmem : localLiftA g * (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n ∈ ctx.G :=
        ctx.hG_mul _ hgG _ (sharedTemporalOp_pow_mem_G ctx n)
      have hX_tr : ∀ c : Qubit, Matrix.trace (orderProj (B := B) c * Matrix.single ((0 : Qubit), s1) ((1 : Qubit), s2) (1 : ℂ)) = 0 :=
        fun c => trace_orderProj_mul_single_cross c s1 s2
      have hAnn := ctx.hAnn _ hWmem _ hX_tr
      have hSl := hCrossSlice 1 n s1 s2 b1 b2
      rw [Matrix.one_kronecker_one, Matrix.one_mul, hAnn] at hSl
      have hBlk0 : blockA (0 : CMatrix Path Path) b1 b2 = 0 := rfl
      rw [hBlk0] at hSl
      exact (smul_eq_zero.mp hSl.symm).resolve_right hF01_ne
    intro s1 s2
    simpa [Matrix.mul_one] using hAnnFromSlice 1 hZ s1 s2
  have hExist_slice : ∃ s10 s20 : B, (Matrix.of fun a2' a1' => ((N 1)ᴴ * N 0) (a2', s20) (a1', s10)) ≠ 0 := by
    by_contra h; push_neg at h
    have hZ : (N 1)ᴴ * N 0 = 0 := by
      ext ⟨a2', s2⟩ ⟨a1', s1⟩; exact congrFun (congrFun (h s1 s2) a2') a1'
    have h1 : ((N 1)ᴴ * N 0)ᴴ * ((N 1)ᴴ * N 0) = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc (N 0)ᴴ * N 1 * ((N 1)ᴴ * N 0) = (N 0)ᴴ * (N 1 * (N 1)ᴴ) * N 0 := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [(hN_unit 1).2, Matrix.mul_one, (hN_unit 0).1]
    rw [hZ, Matrix.mul_zero] at h1
    obtain ⟨b0⟩ := (inferInstance : Nonempty B)
    exact (zero_ne_one (α := ℂ)) (by simpa using congrFun (congrFun h1 (0, b0)) (0, b0))
  obtain ⟨s10, s20, hH0_ne⟩ := hExist_slice
  let H0 : CMatrix Qubit Qubit := Matrix.of fun a2' a1' => ((N 1)ᴴ * N 0) (a2', s20) (a1', s10)
  have hH0_ann : CrossedAnn ctx H0 := hAnn_N10 s10 s20
  have hFactorOfAnn : ∀ (T : CMatrix (Qubit × B) (Qubit × B)),
      (∀ s1 s2 : B, CrossedAnn ctx (Matrix.of fun a2' a1' => T (a2', s2) (a1', s1))) →
      ∃ K' : CMatrix B B, T = H0 ⊗ₖ K' := by
    intro T hTann
    have hEach : ∀ s2 s1 : B, ∃ k : ℂ, (Matrix.of fun a2' a1' => T (a2', s2) (a1', s1)) = k • H0 := by
      intro s2 s1
      obtain ⟨α, β, hne, hlin⟩ := crossed_span_annihilator_rank_le_one ctx hNotProd H0
        (Matrix.of fun a2' a1' => T (a2', s2) (a1', s1)) hH0_ann (hTann s1 s2)
      have hβ_ne : β ≠ 0 := by
        intro h0; subst h0; rw [zero_smul, add_zero] at hlin
        exact hH0_ne ((smul_eq_zero.mp hlin).resolve_left (hne.resolve_right (not_not.mpr rfl)))
      refine ⟨-α / β, ?_⟩
      have h1 : β • (Matrix.of fun a2' a1' => T (a2', s2) (a1', s1)) = (-α) • H0 := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hlin
      calc Matrix.of (fun a2' a1' => T (a2', s2) (a1', s1))
          = β⁻¹ • (β • Matrix.of fun a2' a1' => T (a2', s2) (a1', s1)) := by rw [smul_smul, inv_mul_cancel₀ hβ_ne, one_smul]
        _ = (-α / β) • H0 := by rw [h1, smul_smul]; ring_nf
    choose K' hK' using hEach
    refine ⟨K', ?_⟩
    ext ⟨a2', s2⟩ ⟨a1', s1⟩
    have h := congrFun (congrFun (hK' s2 s1) a2') a1'
    simpa [Matrix.kroneckerMap_apply, mul_comm] using h
  obtain ⟨K0, hN10_eq0⟩ := hFactorOfAnn ((N 1)ᴴ * N 0) hAnn_N10
  have hN10_unit : ((N 1)ᴴ * N 0)ᴴ * ((N 1)ᴴ * N 0) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (N 0)ᴴ * N 1 * ((N 1)ᴴ * N 0) = (N 0)ᴴ * (N 1 * (N 1)ᴴ) * N 0 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [(hN_unit 1).2, Matrix.mul_one, (hN_unit 0).1]
  obtain ⟨cScale, H, K, hcScale_pos, hH_eq, hH_unit, hK_unit, hHK_eq⟩ :=
    tensor_gram_unitary_rescale H0 K0 (hN10_eq0 ▸ hN10_unit)
  have hN10_eq : (N 1)ᴴ * N 0 = H ⊗ₖ K := hN10_eq0.trans hHK_eq.symm
  have hH_ann : CrossedAnn ctx H := by
    intro n b1 b2; rw [hH_eq, Matrix.smul_mul, Matrix.trace_smul, hH0_ann n b1 b2, smul_zero]
  have hH_ne : H ≠ 0 := by
    intro h0; have h := hH_unit.1; rw [h0, Matrix.mul_zero] at h
    exact (zero_ne_one (α := ℂ)) (by simpa using congrFun (congrFun h 0) 0)
  have hFactorOfAnnH : ∀ (T : CMatrix (Qubit × B) (Qubit × B)),
      (∀ s1 s2 : B, CrossedAnn ctx (Matrix.of fun a2' a1' => T (a2', s2) (a1', s1))) →
      ∃ K' : CMatrix B B, T = H ⊗ₖ K' := by
    intro T hT
    obtain ⟨K0', hK0'⟩ := hFactorOfAnn T hT
    refine ⟨((cScale : ℂ)⁻¹) • K0', ?_⟩
    rw [hK0', hH_eq, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      show (cScale : ℂ) * (cScale : ℂ)⁻¹ = 1 from mul_inv_cancel₀ (by exact_mod_cast hcScale_pos.ne'), one_smul]
  have hEigH : ∃ lam : ℂ, (ctx.LA 1)ᴴ * H * ctx.LA 0 = lam • H := by
    obtain ⟨α, β, hne, hlin⟩ := crossed_span_annihilator_rank_le_one ctx hNotProd H
      ((ctx.LA 1)ᴴ * H * ctx.LA 0) hH_ann (crossedAnn_step ctx hH_ann)
    have hβ_ne : β ≠ 0 := by
      intro h0; subst h0; rw [zero_smul, add_zero] at hlin
      exact hH_ne ((smul_eq_zero.mp hlin).resolve_left (hne.resolve_right (not_not.mpr rfl)))
    refine ⟨-α / β, ?_⟩
    have h1 : β • ((ctx.LA 1)ᴴ * H * ctx.LA 0) = (-α) • H := by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hlin
    calc (ctx.LA 1)ᴴ * H * ctx.LA 0
        = β⁻¹ • (β • ((ctx.LA 1)ᴴ * H * ctx.LA 0)) := by rw [smul_smul, inv_mul_cancel₀ hβ_ne, one_smul]
      _ = (-α / β) • H := by rw [h1, smul_smul]; ring_nf
  obtain ⟨lam, hlam⟩ := hEigH
  have hNoBusOnlyP0 : ∀ (c : Qubit) (E : CMatrix B B),
      (N c)ᴴ * orderProj (B := B) 0 * N c ≠ (1 : CMatrix Qubit Qubit) ⊗ₖ E :=
    fun c E hE => p7006_no_bus_only_P0 ctx g hgG f hf_orth hTrans N hN_unit hg_factor c E hE
  let ZB : ℕ → B → B → CMatrix Qubit Qubit := fun n s1 s2 b1 b2 =>
    ∑ d1 : Qubit, ∑ d2 : Qubit, ((ctx.LB 0) ^ n) b1 d1 * star (((ctx.LB 1) ^ n) b2 d2) *
      Matrix.trace ((Matrix.of fun a2' a1' => ((N 1)ᴴ * orderProj (B := B) 0 * N 0) (a2', s2) (a1', s1)) *
        ((ctx.LA 0) ^ n * blockA ctx.ω.matrix d1 d2 * ((ctx.LA 1) ^ n)ᴴ))
  have hExistZB : ∃ n s1 s2, ZB n s1 s2 ≠ 0 := by
    by_contra hAll0; push_neg at hAll0
    have hAnnP0 := hAnnFromSlice (orderProj (B := B) 0) fun n s1 s2 b1 b2 => congrFun (congrFun (hAll0 n s1 s2) b1) b2
    obtain ⟨K', hK'⟩ := hFactorOfAnnH ((N 1)ᴴ * orderProj (B := B) 0 * N 0) hAnnP0
    apply hNoBusOnlyP0 0 (Kᴴ * K')
    calc (N 0)ᴴ * orderProj (B := B) 0 * N 0
        = ((N 1)ᴴ * N 0)ᴴ * ((N 1)ᴴ * orderProj (B := B) 0 * N 0) := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            calc (N 0)ᴴ * orderProj 0 * N 0 = (N 0)ᴴ * (N 1 * (N 1)ᴴ) * orderProj 0 * N 0 := by rw [(hN_unit 1).2, Matrix.mul_one]
              _ = _ := by simp only [Matrix.mul_assoc]
      _ = (H ⊗ₖ K)ᴴ * (H ⊗ₖ K') := by rw [hN10_eq, hK']
      _ = (1 : CMatrix Qubit Qubit) ⊗ₖ (Kᴴ * K') := by
            rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hH_unit.1]
  obtain ⟨n0, s1z, s2z, hZB_ne⟩ := hExistZB
  let J : CMatrix Qubit Qubit := Matrix.vecMulVec (f 0) (star (f 1))
  let L : CMatrix Qubit Qubit := Fᴴ * ctx.LA 1 * F
  have hL_perm : (L 0 1 = 0 ∧ L 1 0 = 0) ∨ (L 0 0 = 0 ∧ L 1 1 = 0) :=
    p7006_post_temporal_perm ctx g hgG f hf_orth N hg_factor n0 s1z s2z hZB_ne
  -- Step 4 (P7006 §4): (localLiftA g)^2 * D^n ∈ ctx.G forces ⟨f 1, H f 0⟩ = 0!
  have hHF_10 : (Fᴴ * H * F) 1 0 = 0 :=
    p7006_step4_HF10 ctx g hgG hgU f hf_orth hTrans N hN_unit hg_factor H K hH_unit hK_unit hN10_eq
      hAnnFromSlice hFactorOfAnnH hNoBusOnlyP0
  exact p7006_step5_final ctx F H hF1 hF2 hH_unit hH_ann lam hlam hL_perm hHF_10

end QFTNonProductExclusion


/-! ### Subsection 4.4: Pure-Ray Factorization & Prefix Induction for Non-Product Constant Fields -/

section QFTNonProductPrefixInduction

private theorem qubit_eq_0_or_1 (a : Qubit) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private theorem kronecker_sub_right {α β γ δ : Type*}
    (A : CMatrix α γ) (B C : CMatrix β δ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply, mul_sub]

private theorem kronecker_sum_right {α β γ δ ι : Type*} (s : Finset ι)
    (A : CMatrix α γ) (B : ι → CMatrix β δ) :
    A ⊗ₖ (∑ i ∈ s, B i) = ∑ i ∈ s, (A ⊗ₖ B i) := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

private theorem kronecker_sum_left {α β γ δ ι : Type*} (s : Finset ι)
    (A : ι → CMatrix α γ) (B : CMatrix β δ) :
    (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, (A i ⊗ₖ B) := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

private theorem trace_diagProj2_mul_single_eq_zero (c c1 c2 : Qubit) (hne : c1 ≠ c2) :
    Matrix.trace (diagProj2 c * Matrix.single c1 c2 (1 : ℂ)) = 0 := by
  fin_cases c <;> fin_cases c1 <;> fin_cases c2 <;>
    simp_all [Matrix.trace, diagProj2]

private theorem diagProj2_mul (a b : Qubit) :
    diagProj2 a * diagProj2 b = if a = b then diagProj2 a else 0 := by
  ext x y
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
    simp [diagProj2, Matrix.mul_apply]

private theorem diagProj2_mul_single_mul_diagProj2 (jl jr k1 k2 : Qubit) :
    diagProj2 jl * Matrix.single k1 k2 (1 : ℂ) * diagProj2 jr =
      if jl = k1 ∧ jr = k2 then Matrix.single k1 k2 (1 : ℂ) else 0 := by
  ext x y
  fin_cases jl <;> fin_cases jr <;> fin_cases k1 <;> fin_cases k2 <;> fin_cases x <;> fin_cases y <;>
    simp [diagProj2, Matrix.mul_apply, Matrix.single_apply]

private theorem mul_diagProj2_conj (E : CMatrix Qubit Qubit) (a x y : Qubit) :
    (E * diagProj2 a * Eᴴ) x y = E x a * star (E y a) := by
  simp only [diagProj2, Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  fin_cases a <;> simp

private theorem vecMulVec_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : ι → ℂ) :
    (Matrix.vecMulVec ψ (star ψ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · have hEq : star x ⬝ᵥ (Matrix.vecMulVec ψ (star ψ)).mulVec x =
        star (star ψ ⬝ᵥ x) * (star ψ ⬝ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hEq, Complex.nonneg_iff]
    refine ⟨?_, ?_⟩
    · simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
      nlinarith
    · simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring

private theorem trace_vecMulVec_self {ι : Type*} [Fintype ι] (ψ : ι → ℂ) :
    Matrix.trace (Matrix.vecMulVec ψ (star ψ)) = star ψ ⬝ᵥ ψ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem vec_eq_zero_of_star_dot_self_eq_zero {ι : Type*} [Fintype ι] (v : ι → ℂ)
    (h0 : star v ⬝ᵥ v = 0) : v = 0 := by
  ext i
  have hre : (star v ⬝ᵥ v).re = 0 := by rw [h0]; rfl
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add] at hre
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ (v j).re * (v j).re + (v j).im * (v j).im := fun j _ => by nlinarith
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hre i (Finset.mem_univ i)
  exact Complex.ext (by simp only [Pi.zero_apply, Complex.zero_re]; nlinarith)
    (by simp only [Pi.zero_apply, Complex.zero_im]; nlinarith)

private theorem exists_nonzero_of_star_dot_self_eq_one {ι : Type*} [Fintype ι] (v : ι → ℂ)
    (h1 : star v ⬝ᵥ v = 1) : ∃ i, v i ≠ 0 := by
  by_contra h; push_neg at h
  have h0 : star v ⬝ᵥ v = 0 := by simp [dotProduct, h]
  exact zero_ne_one (h0.symm.trans h1)

/-- **Pure-Ray Sector Factorization:**
If a unitary `gt` on `A × (order × B)` annihilates within-order traceless bus operators on
`|v c⟩⟨v c| ⊗ (|c⟩⟨c| ⊗ Y)` and arbitrary cross-order bus operators on `|v 0⟩⟨v 1| ⊗ (|0⟩⟨1| ⊗ Y)`,
then `gt` factors cleanly on both rays: `gt (v c ⊗ |c, s⟩) = f c ⊗ K c |s⟩` with unit `f c`,
isometries `K c` (`(K c)ᴴ * K c = 1`, `(K 0)ᴴ * K 1 = 0`), and complementary rank-`b`
projections `K 0 * (K 0)ᴴ + K 1 * (K 1)ᴴ = 1`! -/
private theorem pure_ray_sector_factorization {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (gt : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hgtU : gtᴴ * gt = 1 ∧ gt * gtᴴ = 1)
    (v : Qubit → Qubit → ℂ)
    (hv_norm : ∀ c : Qubit, star (v c) ⬝ᵥ v c = 1)
    (hWithin : ∀ (c : Qubit) (Y : CMatrix B B), Matrix.trace Y = 0 →
      partialTraceRight (gt * (Matrix.vecMulVec (v c) (star (v c)) ⊗ₖ (diagProj2 c ⊗ₖ Y)) * gtᴴ) = 0)
    (hCross : ∀ (Y : CMatrix B B),
      partialTraceRight (gt * (Matrix.vecMulVec (v 0) (star (v 1)) ⊗ₖ
        (Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Y)) * gtᴴ) = 0) :
    ∃ (f : Qubit → Qubit → ℂ) (K : Qubit → CMatrix (Qubit × B) B),
      (∀ c, star (f c) ⬝ᵥ f c = 1) ∧
      (∀ c, (K c)ᴴ * K c = 1) ∧
      (K 0)ᴴ * K 1 = 0 ∧
      K 0 * (K 0)ᴴ + K 1 * (K 1)ᴴ = 1 ∧
      ∀ (c a : Qubit) (m : Qubit × B) (s : B),
        ∑ a' : Qubit, gt (a, m) (a', (c, s)) * v c a' = f c a * K c m s := by
  let ψ : Qubit → B → (Qubit × (Qubit × B)) → ℂ := fun c s am =>
    ∑ a' : Qubit, gt am (a', (c, s)) * v c a'
  have hψ_mat : ∀ (c1 c2 : Qubit) (s1 s2 : B),
      Matrix.vecMulVec (ψ c1 s1) (star (ψ c2 s2)) =
        gt * (Matrix.vecMulVec (v c1) (star (v c2)) ⊗ₖ
          (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ Matrix.single s1 s2 (1 : ℂ))) * gtᴴ := by
    intro c1 c2 s1 s2; ext ⟨a1, m1⟩ ⟨a2, m2⟩
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, ψ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.single_apply, star_sum, star_mul']
    trans (∑ a1' : Qubit, ∑ a2' : Qubit,
        gt (a1, m1) (a1', (c1, s1)) * (v c1 a1' * star (v c2 a2')) * star (gt (a2, m2) (a2', (c2, s2))))
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a1' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a2' _ => by ring
    · symm
      rw [Fintype.sum_prod_type]
      trans (∑ a2' : Qubit, ∑ a1' : Qubit,
          gt (a1, m1) (a1', (c1, s1)) * (v c1 a1' * star (v c2 a2')) * star (gt (a2, m2) (a2', (c2, s2))))
      · refine Finset.sum_congr rfl fun a2' _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single c2]
        · rw [Finset.sum_eq_single s2]
          · rw [Finset.sum_mul, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a1' _ => ?_
            rw [Fintype.sum_prod_type, Finset.sum_eq_single c1]
            · rw [Finset.sum_eq_single s1]
              · simp only [and_self, ite_true, mul_one]
              · intro t _ ht; simp [Ne.symm ht]
              · intro h; exact (h (Finset.mem_univ s1)).elim
            · intro d _ hd; apply Finset.sum_eq_zero; intro t _; simp [Ne.symm hd]
            · intro h; exact (h (Finset.mem_univ c1)).elim
          · intro t _ ht; apply mul_eq_zero_of_left; apply Finset.sum_eq_zero; intro x _; simp [Ne.symm ht]
          · intro h; exact (h (Finset.mem_univ s2)).elim
        · intro d _ hd; apply Finset.sum_eq_zero; intro t _
          apply mul_eq_zero_of_left; apply Finset.sum_eq_zero; intro x _; simp [Ne.symm hd]
        · intro h; exact (h (Finset.mem_univ c2)).elim
      · exact Finset.sum_comm
  have hψ_orth : ∀ (c1 c2 : Qubit) (s1 s2 : B),
      star (ψ c1 s1) ⬝ᵥ ψ c2 s2 = if c1 = c2 ∧ s1 = s2 then 1 else 0 := by
    intro c1 c2 s1 s2
    have hEq : star (ψ c1 s1) ⬝ᵥ ψ c2 s2 =
        ∑ a1' : Qubit, ∑ a2' : Qubit, star (v c1 a1') * (gtᴴ * gt) (a1', (c1, s1)) (a2', (c2, s2)) * v c2 a2' := by
      simp only [dotProduct, Pi.star_apply, ψ, star_sum, star_mul', Matrix.mul_apply, Matrix.conjTranspose_apply]
      trans (∑ am : Qubit × (Qubit × B), ∑ a1' : Qubit, ∑ a2' : Qubit,
          star (v c1 a1') * (star (gt am (a1', (c1, s1))) * gt am (a2', (c2, s2))) * v c2 a2')
      · refine Finset.sum_congr rfl fun am _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a1' _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a2' _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a1' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a2' _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    rw [hEq, hgtU.1]
    by_cases hcs : c1 = c2 ∧ s1 = s2
    · rcases hcs with ⟨rfl, rfl⟩
      simp only [ite_true, and_self]
      trans (star (v c1) ⬝ᵥ v c1)
      · refine Finset.sum_congr rfl fun a1' _ => ?_
        rw [Finset.sum_eq_single a1']
        · simp
        · intro a2' _ ha2'; simp [Ne.symm ha2']
        · intro h; exact (h (Finset.mem_univ a1')).elim
      · exact hv_norm c1
    · simp only [hcs, ite_false]
      apply Finset.sum_eq_zero; intro a1' _
      apply Finset.sum_eq_zero; intro a2' _
      have hne : (a1', (c1, s1)) ≠ (a2', (c2, s2)) := by
        intro he; apply hcs; exact Prod.mk.inj (Prod.mk.inj he).2
      simp [hne]
  have hb_ne : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let σ : Qubit → CMatrix Qubit Qubit := fun c =>
    (Fintype.card B : ℂ)⁻¹ • partialTraceRight (gt * (Matrix.vecMulVec (v c) (star (v c)) ⊗ₖ
      (diagProj2 c ⊗ₖ (1 : CMatrix B B))) * gtᴴ)
  have hPT_within : ∀ (c : Qubit) (s1 s2 : B),
      partialTraceRight (Matrix.vecMulVec (ψ c s1) (star (ψ c s2))) =
        if s1 = s2 then σ c else 0 := by
    intro c s1 s2
    let Y : CMatrix B B := Matrix.single s1 s2 (1 : ℂ) -
      (if s1 = s2 then (Fintype.card B : ℂ)⁻¹ else 0) • (1 : CMatrix B B)
    have hY_tr : Matrix.trace Y = 0 := by
      dsimp only [Y]
      rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
        show Matrix.trace (1 : CMatrix B B) = (Fintype.card B : ℂ) by simp [Matrix.trace],
        show Matrix.trace (Matrix.single s1 s2 (1 : ℂ)) = if s1 = s2 then 1 else 0 by
          by_cases h : s1 = s2
          · subst h; simp
          · simp [h]]
      by_cases h : s1 = s2
      · simp [h, hb_ne]
      · simp [h]
    have h0 := hWithin c Y hY_tr
    have hExp : partialTraceRight (gt * (Matrix.vecMulVec (v c) (star (v c)) ⊗ₖ (diagProj2 c ⊗ₖ Y)) * gtᴴ) =
        partialTraceRight (Matrix.vecMulVec (ψ c s1) (star (ψ c s2))) -
          (if s1 = s2 then σ c else 0) := by
      have hSub : gt * (Matrix.vecMulVec (v c) (star (v c)) ⊗ₖ (diagProj2 c ⊗ₖ Y)) * gtᴴ =
          Matrix.vecMulVec (ψ c s1) (star (ψ c s2)) -
            (if s1 = s2 then (Fintype.card B : ℂ)⁻¹ else 0) •
              (gt * (Matrix.vecMulVec (v c) (star (v c)) ⊗ₖ (diagProj2 c ⊗ₖ (1 : CMatrix B B))) * gtᴴ) := by
        rw [hψ_mat c c s1 s2]
        have hDP : diagProj2 c = Matrix.single c c (1 : ℂ) := rfl
        rw [← hDP]; dsimp only [Y]
        rw [kronecker_sub_right, Matrix.kronecker_smul, kronecker_sub_right, Matrix.kronecker_smul,
          Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hSub]
      ext a1 a2
      by_cases h : s1 = s2
      · simp [h, σ, partialTraceRight, Finset.sum_sub_distrib, Finset.mul_sum]
      · simp [h, partialTraceRight]
    rw [hExp] at h0
    exact sub_eq_zero.mp h0
  have hPT_cross : ∀ (c1 c2 : Qubit) (s1 s2 : B), c1 ≠ c2 →
      partialTraceRight (Matrix.vecMulVec (ψ c1 s1) (star (ψ c2 s2))) = 0 := by
    intro c1 c2 s1 s2 hne
    rcases qubit_eq_0_or_1 c1 with rfl | rfl <;> rcases qubit_eq_0_or_1 c2 with rfl | rfl
    · exact (hne rfl).elim
    · rw [hψ_mat 0 1 s1 s2]; exact hCross (Matrix.single s1 s2 (1 : ℂ))
    · have h0 := hCross (Matrix.single s2 s1 (1 : ℂ))
      rw [← hψ_mat 0 1 s2 s1] at h0
      have hAdj : (partialTraceRight (Matrix.vecMulVec (ψ 0 s2) (star (ψ 1 s1))))ᴴ =
          partialTraceRight (Matrix.vecMulVec (ψ 1 s1) (star (ψ 0 s2))) := by
        ext a1 a2
        simp only [Matrix.conjTranspose_apply, partialTraceRight, Matrix.vecMulVec_apply, Pi.star_apply,
          star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun m _ => mul_comm _ _
      rw [← hAdj, h0, Matrix.conjTranspose_zero]
    · exact (hne rfl).elim
  obtain ⟨s0⟩ := (inferInstance : Nonempty B)
  have hσ_eq : ∀ c : Qubit, σ c = partialTraceRight (Matrix.vecMulVec (ψ c s0) (star (ψ c s0))) := fun c => by
    have h := hPT_within c s0 s0; simp only [ite_true] at h; exact h.symm
  have hσ_pos : ∀ c : Qubit, (σ c).PosSemidef := fun c => by
    rw [hσ_eq c]; exact partialTraceRight_posSemidef (vecMulVec_posSemidef (ψ c s0))
  have hσ_tr : ∀ c : Qubit, Matrix.trace (σ c) = 1 := fun c => by
    rw [hσ_eq c]
    have h1 : Matrix.trace (partialTraceRight (Matrix.vecMulVec (ψ c s0) (star (ψ c s0)))) =
        Matrix.trace (Matrix.vecMulVec (ψ c s0) (star (ψ c s0))) := by
      simp [Matrix.trace, partialTraceRight, Fintype.sum_prod_type]
    rw [h1, trace_vecMulVec_self, hψ_orth c c s0 s0]; simp
  -- Diagonalize σ 0 and σ 1!
  have hDiag : ∀ c : Qubit, ∃ (E : CMatrix Qubit Qubit) (p : Qubit → ℝ),
      Eᴴ * E = 1 ∧ E * Eᴴ = 1 ∧ (∀ k, 0 ≤ p k) ∧ p 0 + p 1 = 1 ∧
      σ c = (p 0 : ℂ) • (E * diagProj2 0 * Eᴴ) + (p 1 : ℂ) • (E * diagProj2 1 * Eᴴ) := by
    intro c
    obtain ⟨E, p0, p1, hE1, hE2, hp0, hp1, hEq⟩ := exists_orthonormal_eigenbasis_psd_qubit (σ c) (hσ_pos c)
    have hBE := basisProj_props E ⟨hE1, hE2⟩
    have hsum : p0 + p1 = 1 := by
      have hT := congrArg Matrix.trace hEq
      rw [hσ_tr c, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hBE.2.2.2.1 0, hBE.2.2.2.1 1,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hT
      have hre := congrArg Complex.re hT
      simpa using hre.symm
    refine ⟨E, fun k => if k = 0 then p0 else p1, hE1, hE2, fun k => by rcases qubit_eq_0_or_1 k with rfl | rfl <;> simpa,
      by simpa using hsum, by simpa using hEq⟩
  choose E p hE1 hE2 hp_nn hp_sum hσ_diag using hDiag
  -- Define mediator vectors ξ (c, k, s) m = ∑ a, star (E c a k) * ψ c s (a, m)!
  let ξ : (Qubit × Qubit × B) → (Qubit × B) → ℂ := fun ⟨c, k, s⟩ m =>
    ∑ a : Qubit, star (E c a k) * ψ c s (a, m)
  have hξ_ip : ∀ (c1 k1 c2 k2 : Qubit) (s1 s2 : B),
      star (ξ (c1, k1, s1)) ⬝ᵥ ξ (c2, k2, s2) =
        if c1 = c2 ∧ k1 = k2 ∧ s1 = s2 then (p c1 k1 : ℂ) else 0 := by
    intro c1 k1 c2 k2 s1 s2
    have h1 : star (ξ (c1, k1, s1)) ⬝ᵥ ξ (c2, k2, s2) =
        ∑ a2 : Qubit, ∑ a1 : Qubit, star (E c2 a2 k2) *
          (partialTraceRight (Matrix.vecMulVec (ψ c2 s2) (star (ψ c1 s1)))) a2 a1 * E c1 a1 k1 := by
      simp only [dotProduct, Pi.star_apply, ξ, star_sum, star_mul', star_star, partialTraceRight,
        Matrix.vecMulVec_apply]
      trans (∑ m : Qubit × B, ∑ a2 : Qubit, ∑ a1 : Qubit,
          star (E c2 a2 k2) * (ψ c2 s2 (a2, m) * star (ψ c1 s1 (a1, m))) * E c1 a1 k1)
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a1 _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    rw [h1]
    by_cases hc : c1 = c2
    · subst hc
      rw [hPT_within c1 s2 s1]
      by_cases hs : s1 = s2
      · subst hs
        simp only [ite_true, true_and]
        have hQuad : (∑ a2 : Qubit, ∑ a1 : Qubit, star (E c1 a2 k2) * σ c1 a2 a1 * E c1 a1 k1) =
            ((E c1)ᴴ * σ c1 * E c1) k2 k1 := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
        rw [hQuad, hσ_diag c1]
        have hConj : (E c1)ᴴ * ((p c1 0 : ℂ) • (E c1 * diagProj2 0 * (E c1)ᴴ) +
              (p c1 1 : ℂ) • (E c1 * diagProj2 1 * (E c1)ᴴ)) * E c1 =
            (p c1 0 : ℂ) • diagProj2 0 + (p c1 1 : ℂ) • diagProj2 1 := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
          have hStep : ∀ d : Qubit, (E c1)ᴴ * (E c1 * diagProj2 d * (E c1)ᴴ) * E c1 = diagProj2 d := fun d => by
            calc (E c1)ᴴ * (E c1 * diagProj2 d * (E c1)ᴴ) * E c1
                = ((E c1)ᴴ * E c1) * diagProj2 d * ((E c1)ᴴ * E c1) := by simp only [Matrix.mul_assoc]
              _ = diagProj2 d := by rw [hE1 c1, Matrix.one_mul, Matrix.mul_one]
          rw [hStep 0, hStep 1]
        rw [hConj]
        rcases qubit_eq_0_or_1 k1 with rfl | rfl <;> rcases qubit_eq_0_or_1 k2 with rfl | rfl <;>
          simp [diagProj2]
      · simp [hs, eq_comm]
    · rw [hPT_cross c2 c1 s2 s1 (Ne.symm hc)]
      simp [hc]
  -- Count strictly positive eigenvalues of σ 0 and σ 1 using card_le_of_pairwise_orthogonal_nonzero!
  let S : Finset (Qubit × Qubit × B) := Finset.univ.filter fun x => 0 < p x.1 x.2.1
  have hS_card : S.card ≤ Fintype.card (Qubit × B) := by
    rw [← Fintype.card_coe S]
    apply card_le_of_pairwise_orthogonal_nonzero (fun (x : { y // y ∈ S }) => ξ x.1)
    · rintro ⟨⟨c, k, s⟩, hx⟩ h0
      have hp : 0 < p c k := (Finset.mem_filter.mp hx).2
      have hip := hξ_ip c k c k s s
      rw [h0, if_pos ⟨rfl, rfl, rfl⟩] at hip
      have hre := congrArg Complex.re hip
      simp at hre; linarith
    · rintro ⟨⟨c1, k1, s1⟩, _⟩ ⟨⟨c2, k2, s2⟩, _⟩ hne
      rw [hξ_ip c1 k1 c2 k2 s1 s2, if_neg]
      rintro ⟨rfl, rfl, rfl⟩; exact hne rfl
  let Kpos : Finset (Qubit × Qubit) := Finset.univ.filter fun ck => 0 < p ck.1 ck.2
  have hS_eq : S.card = Kpos.card * Fintype.card B := by
    have hBi : S.card = (Kpos ×ˢ (Finset.univ : Finset B)).card := by
      refine Finset.card_bij (fun x _ => ((x.1, x.2.1), x.2.2)) ?_ ?_ ?_
      · rintro ⟨c, k, s⟩ hx; simp [S, Kpos] at hx ⊢; exact hx
      · rintro ⟨c1, k1, s1⟩ _ ⟨c2, k2, s2⟩ _ h; rcases Prod.mk.inj h with ⟨h1, rfl⟩
        rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rfl
      · rintro ⟨⟨c, k⟩, s⟩ hx; simp [Kpos] at hx
        exact ⟨(c, k, s), by simp [S, hx], rfl⟩
    rw [hBi, Finset.card_product, Finset.card_univ]
  have hKpos_le : Kpos.card ≤ 2 := by
    rw [hS_eq, Fintype.card_prod, show Fintype.card Qubit = 2 by rfl] at hS_card
    exact Nat.le_of_mul_le_mul_right hS_card Fintype.card_pos
  have hEachPos : ∀ c : Qubit, ∃ k : Qubit, p c k = 1 ∧ p c (if k = 0 then 1 else 0) = 0 := by
    have hBothZero : ∀ c : Qubit, ¬ (p c 0 = 0 ∧ p c 1 = 0) := fun c ⟨h0, h1⟩ => by linarith [hp_sum c]
    have hNotBothPos : ∀ c : Qubit, ¬ (0 < p c 0 ∧ 0 < p c 1) := by
      intro c ⟨hp0, hp1⟩
      let c' : Qubit := if c = 0 then 1 else 0
      have hc' : c' ≠ c := by rcases qubit_eq_0_or_1 c with rfl | rfl <;> decide
      have hEx' : ∃ k' : Qubit, 0 < p c' k' := by
        by_contra h; push_neg at h
        have h0 : p c' 0 = 0 := le_antisymm (h 0) (hp_nn c' 0)
        have h1 : p c' 1 = 0 := le_antisymm (h 1) (hp_nn c' 1)
        exact hBothZero c' ⟨h0, h1⟩
      obtain ⟨k', hk'⟩ := hEx'
      have hSub : ({(c, (0 : Qubit)), (c, (1 : Qubit)), (c', k')} : Finset (Qubit × Qubit)) ⊆ Kpos := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [Kpos, hp0, hp1, hk']
      have h3 : ({(c, (0 : Qubit)), (c, (1 : Qubit)), (c', k')} : Finset (Qubit × Qubit)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Ne.symm hc']
        · simp [Ne.symm hc']
      have hle := Finset.card_le_card hSub
      omega
    intro c
    by_cases h0 : 0 < p c 0
    · have h1 : p c 1 = 0 := by
        by_contra h1ne; exact hNotBothPos c ⟨h0, lt_of_le_of_ne (hp_nn c 1) (Ne.symm h1ne)⟩
      exact ⟨0, by linarith [hp_sum c], by simpa using h1⟩
    · have hp0 : p c 0 = 0 := le_antisymm (not_lt.mp h0) (hp_nn c 0)
      exact ⟨1, by linarith [hp_sum c], by simpa using hp0⟩
  choose kc hkc_one hkc_zero using hEachPos
  let f : Qubit → Qubit → ℂ := fun c a => E c a (kc c)
  let K : Qubit → CMatrix (Qubit × B) B := fun c m s => ξ (c, kc c, s) m
  have hf_norm : ∀ c : Qubit, star (f c) ⬝ᵥ f c = 1 := fun c => by
    have h := congrFun (congrFun (hE1 c) (kc c)) (kc c)
    simpa [f, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using h
  have hK_iso : ∀ c : Qubit, (K c)ᴴ * K c = 1 := fun c => by
    ext s1 s2
    have h := hξ_ip c (kc c) c (kc c) s1 s2
    simp only [hkc_one c, Complex.ofReal_one, true_and] at h
    simpa [K, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.one_apply] using h
  have hK_orth : (K 0)ᴴ * K 1 = 0 := by
    ext s1 s2
    have h := hξ_ip 0 (kc 0) 1 (kc 1) s1 s2
    simp only [show (0 : Qubit) ≠ 1 by decide, false_and, ite_false] at h
    simpa [K, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using h
  have hQ_sum : K 0 * (K 0)ᴴ + K 1 * (K 1)ᴴ = 1 := by
    let Q : Qubit → CMatrix (Qubit × B) (Qubit × B) := fun c => K c * (K c)ᴴ
    have hQH : ∀ c, (Q c)ᴴ = Q c := fun c => by
      dsimp only [Q]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hQ2 : ∀ c, Q c * Q c = Q c := fun c => by
      dsimp only [Q]
      calc K c * (K c)ᴴ * (K c * (K c)ᴴ) = K c * ((K c)ᴴ * K c) * (K c)ᴴ := by simp only [Matrix.mul_assoc]
        _ = K c * (K c)ᴴ := by rw [hK_iso c, Matrix.mul_one]
    have hQ01 : Q 0 * Q 1 = 0 := by
      dsimp only [Q]
      calc K 0 * (K 0)ᴴ * (K 1 * (K 1)ᴴ) = K 0 * ((K 0)ᴴ * K 1) * (K 1)ᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hK_orth, Matrix.mul_zero, Matrix.zero_mul]
    have hQ10 : Q 1 * Q 0 = 0 := by
      have h := congrArg Matrix.conjTranspose hQ01
      rw [Matrix.conjTranspose_mul, hQH 0, hQH 1, Matrix.conjTranspose_zero] at h; exact h
    let P := (1 : CMatrix (Qubit × B) (Qubit × B)) - (Q 0 + Q 1)
    have hPH : Pᴴ = P := by
      dsimp only [P]; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_add, hQH 0, hQH 1]
    have hP2 : P * P = P := by
      dsimp only [P]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.add_mul, Matrix.mul_add, hQ2 0, hQ2 1, hQ01, hQ10]
      abel
    have hTrQ : ∀ c, Matrix.trace (Q c) = (Fintype.card B : ℂ) := fun c => by
      dsimp only [Q]; rw [Matrix.trace_mul_comm, hK_iso c]; simp [Matrix.trace]
    have hTrP : Matrix.trace (Pᴴ * P) = 0 := by
      rw [hPH, hP2]; dsimp only [P]
      rw [Matrix.trace_sub, Matrix.trace_add, hTrQ 0, hTrQ 1,
        show Matrix.trace (1 : CMatrix (Qubit × B) (Qubit × B)) = 2 * (Fintype.card B : ℂ) by
          simp [Matrix.trace, Fintype.card_prod]]
      ring
    have hP0 : P = 0 := eq_zero_of_trace_conjTranspose_mul_eq_zero P hTrP
    exact (sub_eq_zero.mp hP0).symm
  have hFactor : ∀ (c a : Qubit) (m : Qubit × B) (s : B),
      ∑ a' : Qubit, gt (a, m) (a', (c, s)) * v c a' = f c a * K c m s := by
    intro c a m s
    let k' : Qubit := if kc c = 0 then 1 else 0
    have hξ_zero : ξ (c, k', s) = 0 := by
      apply vec_eq_zero_of_star_dot_self_eq_zero
      rw [hξ_ip c k' c k' s s, if_pos ⟨rfl, rfl, rfl⟩, hkc_zero c, Complex.ofReal_zero]
    have hξ0 : ξ (c, k', s) m = 0 := congrFun hξ_zero m
    have hRecon : ψ c s (a, m) = E c a 0 * ξ (c, 0, s) m + E c a 1 * ξ (c, 1, s) m := by
      dsimp only [ξ]
      trans (∑ a1 : Qubit, (E c * (E c)ᴴ) a a1 * ψ c s (a1, m))
      · rw [hE2 c, Finset.sum_eq_single a]
        · simp
        · intro a1 _ ha1; simp [Ne.symm ha1]
        · intro h; exact (h (Finset.mem_univ a)).elim
      · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring
    change ψ c s (a, m) = f c a * K c m s
    rw [hRecon]
    rcases qubit_eq_0_or_1 (kc c) with hkc | hkc
    · have hk' : k' = 1 := by simp [k', hkc]
      rw [hk'] at hξ0
      simp [f, K, hkc, hξ0]
    · have hk' : k' = 0 := by simp [k', hkc]
      rw [hk'] at hξ0
      simp [f, K, hkc, hξ0]
  exact ⟨f, K, hf_norm, hK_iso, hK_orth, hQ_sum, hFactor⟩

/-! #### Unified 4-Case Prefix Extraction (`(NC, NC)`, `(C, NC)`, `(NC, C)`, `(C, C)`) -/

private theorem not_prod_classical_det_ne_zero
    (EA EB : CMatrix Qubit Qubit)
    (hEA : EAᴴ * EA = 1 ∧ EA * EAᴴ = 1) (hEB : EBᴴ * EB = 1 ∧ EB * EBᴴ = 1)
    (p : Qubit → Qubit → ℝ) (hp_nn : ∀ a b, 0 ≤ p a b)
    (ω : Density Path)
    (hω : ω.matrix = ∑ a : Qubit, ∑ b : Qubit,
      (p a b : ℂ) • ((EA * diagProj2 a * EAᴴ) ⊗ₖ (EB * diagProj2 b * EBᴴ)))
    (hNotProd : ¬ IsProductState ω.matrix) :
    p 0 0 * p 1 1 ≠ p 0 1 * p 1 0 := by
  intro hdet
  have hBEA := basisProj_props EA hEA
  have hBEB := basisProj_props EB hEB
  have hSum1 : p 0 0 + p 0 1 + p 1 0 + p 1 1 = 1 := by
    have hT := congrArg Matrix.trace hω
    rw [ω.trace_one] at hT
    simp only [Fin.sum_univ_two, Matrix.trace_add, Matrix.trace_smul, trace_kronecker_eq,
      hBEA.2.2.2.1, hBEB.2.2.2.1, mul_one, smul_eq_mul] at hT
    have hre := congrArg Complex.re hT
    simp only [Complex.one_re, Complex.add_re, Complex.ofReal_re] at hre
    linarith
  let pA : Qubit → ℝ := fun a => p a 0 + p a 1
  let pB : Qubit → ℝ := fun b => p 0 b + p 1 b
  have hp_eq : ∀ a b : Qubit, p a b = pA a * pB b := by
    intro a b; rcases qubit_eq_0_or_1 a with rfl | rfl <;> rcases qubit_eq_0_or_1 b with rfl | rfl <;>
      dsimp only [pA, pB]
    · have := congrArg (p 0 0 * ·) hSum1; linarith [hdet]
    · have := congrArg (p 0 1 * ·) hSum1; linarith [hdet]
    · have := congrArg (p 1 0 * ·) hSum1; linarith [hdet]
    · have := congrArg (p 1 1 * ·) hSum1; linarith [hdet]
  let rA : CMatrix Qubit Qubit := ∑ a : Qubit, (pA a : ℂ) • (EA * diagProj2 a * EAᴴ)
  let rB : CMatrix Qubit Qubit := ∑ b : Qubit, (pB b : ℂ) • (EB * diagProj2 b * EBᴴ)
  have hrA_pos : rA.PosSemidef := by
    apply Matrix.posSemidef_sum; intro a _
    simpa only [Complex.real_smul] using (hBEA.2.1 a).smul (add_nonneg (hp_nn a 0) (hp_nn a 1))
  have hrB_pos : rB.PosSemidef := by
    apply Matrix.posSemidef_sum; intro b _
    simpa only [Complex.real_smul] using (hBEB.2.1 b).smul (add_nonneg (hp_nn 0 b) (hp_nn 1 b))
  have hrA_tr : Matrix.trace rA = 1 := by
    simp only [rA, Fin.sum_univ_two, Matrix.trace_add, Matrix.trace_smul, hBEA.2.2.2.1, smul_eq_mul, mul_one, pA]
    exact_mod_cast (by linarith : p 0 0 + p 0 1 + (p 1 0 + p 1 1) = 1)
  have hrB_tr : Matrix.trace rB = 1 := by
    simp only [rB, Fin.sum_univ_two, Matrix.trace_add, Matrix.trace_smul, hBEB.2.2.2.1, smul_eq_mul, mul_one, pB]
    exact_mod_cast (by linarith : p 0 0 + p 1 0 + (p 0 1 + p 1 1) = 1)
  have hω_prod : ω.matrix = rA ⊗ₖ rB := by
    rw [hω]; dsimp only [rA, rB]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      smul_eq_mul, hp_eq, Complex.ofReal_mul]
    ring
  exact hNotProd ⟨rA, rB, hrA_pos, hrB_pos, hrA_tr, hrB_tr, hω_prod⟩

private theorem classical_both_diagonal_form {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B)
    (EA EB : CMatrix Qubit Qubit)
    (hEA : EAᴴ * EA = 1 ∧ EA * EAᴴ = 1) (hEB : EBᴴ * EB = 1 ∧ EB * EBᴴ = 1)
    (τ : Qubit → CMatrix Qubit Qubit) (hτ : ∀ a, (τ a).PosSemidef)
    (hωA : ctx.ω.matrix = ∑ a : Qubit, (EA * diagProj2 a * EAᴴ) ⊗ₖ τ a)
    (σ : Qubit → CMatrix Qubit Qubit)
    (hωB : swapPathMatrix ctx.ω.matrix = ∑ b : Qubit, (EB * diagProj2 b * EBᴴ) ⊗ₖ σ b) :
    ∃ p : Qubit → Qubit → ℝ, (∀ a b, 0 ≤ p a b) ∧
      ctx.ω.matrix = ∑ a : Qubit, ∑ b : Qubit,
        (p a b : ℂ) • ((EA * diagProj2 a * EAᴴ) ⊗ₖ (EB * diagProj2 b * EBᴴ)) := by
  let p : Qubit → Qubit → ℝ := fun a b => ((EBᴴ * τ a * EB) b b).re
  have hp_nn : ∀ a b, 0 ≤ p a b := fun a b => by
    have hP : (EBᴴ * τ a * EB).PosSemidef := by
      simpa only [Matrix.conjTranspose_conjTranspose] using (hτ a).mul_mul_conjTranspose_same EBᴴ
    have hd := hP.diag_nonneg (i := b)
    rw [Complex.nonneg_iff] at hd; exact hd.1
  have hDiag : ∀ a : Qubit, τ a = ∑ b : Qubit, (p a b : ℂ) • (EB * diagProj2 b * EBᴴ) := by
    intro a
    -- First show (EBᴴ * τ a * EB) is diagonal!
    have hOff : ∀ b1 b2 : Qubit, b1 ≠ b2 → (EBᴴ * τ a * EB) b1 b2 = 0 := by
      intro b1 b2 hne
      have hω1 : ctx.ω.matrix = ∑ b : Qubit, σ b ⊗ₖ (EB * diagProj2 b * EBᴴ) := by
        have h := congrArg swapPathMatrix hωB
        rw [swapPathMatrix_involutive] at h; rw [h]
        ext ⟨a1, d1⟩ ⟨a2, d2⟩
        simp [swapPathMatrix, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_comm]
      have hBoth := congrArg (fun M : CMatrix Path Path =>
          ((EAᴴ ⊗ₖ EBᴴ) * M * (EA ⊗ₖ EB)) (a, b1) (a, b2)) (hωA.symm.trans hω1)
      have hL : ((EAᴴ ⊗ₖ EBᴴ) * (∑ a' : Qubit, (EA * diagProj2 a' * EAᴴ) ⊗ₖ τ a') * (EA ⊗ₖ EB)) (a, b1) (a, b2) =
          (EBᴴ * τ a * EB) b1 b2 := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, ← Matrix.mul_kronecker_mul, Matrix.sum_apply,
          Matrix.kroneckerMap_apply]
        rw [Finset.sum_eq_single a]
        · have hA : EAᴴ * (EA * diagProj2 a * EAᴴ) * EA = diagProj2 a := by
            calc EAᴴ * (EA * diagProj2 a * EAᴴ) * EA = (EAᴴ * EA) * diagProj2 a * (EAᴴ * EA) := by simp only [Matrix.mul_assoc]
              _ = diagProj2 a := by rw [hEA.1, Matrix.one_mul, Matrix.mul_one]
          rw [hA]; simp [diagProj2]
        · intro a' _ ha'
          have hA : EAᴴ * (EA * diagProj2 a' * EAᴴ) * EA = diagProj2 a' := by
            calc EAᴴ * (EA * diagProj2 a' * EAᴴ) * EA = (EAᴴ * EA) * diagProj2 a' * (EAᴴ * EA) := by simp only [Matrix.mul_assoc]
              _ = diagProj2 a' := by rw [hEA.1, Matrix.one_mul, Matrix.mul_one]
          rw [hA]; simp [diagProj2, ha']
        · intro h; exact (h (Finset.mem_univ a)).elim
      have hR : ((EAᴴ ⊗ₖ EBᴴ) * (∑ b : Qubit, σ b ⊗ₖ (EB * diagProj2 b * EBᴴ)) * (EA ⊗ₖ EB)) (a, b1) (a, b2) = 0 := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, ← Matrix.mul_kronecker_mul, Matrix.sum_apply,
          Matrix.kroneckerMap_apply]
        apply Finset.sum_eq_zero; intro b _
        have hB : EBᴴ * (EB * diagProj2 b * EBᴴ) * EB = diagProj2 b := by
          calc EBᴴ * (EB * diagProj2 b * EBᴴ) * EB = (EBᴴ * EB) * diagProj2 b * (EBᴴ * EB) := by simp only [Matrix.mul_assoc]
            _ = diagProj2 b := by rw [hEB.1, Matrix.one_mul, Matrix.mul_one]
        rw [hB]
        have hZ : diagProj2 b b1 b2 = 0 := by
          rcases qubit_eq_0_or_1 b with rfl | rfl <;> rcases qubit_eq_0_or_1 b1 with rfl | rfl <;>
            rcases qubit_eq_0_or_1 b2 with rfl | rfl <;> simp_all [diagProj2]
        rw [hZ, mul_zero]
      dsimp only at hBoth
      rw [hL, hR] at hBoth; exact hBoth
    have hD : EBᴴ * τ a * EB = ∑ b : Qubit, (p a b : ℂ) • diagProj2 b := by
      have hP : (EBᴴ * τ a * EB).PosSemidef := by
        simpa only [Matrix.conjTranspose_conjTranspose] using (hτ a).mul_mul_conjTranspose_same EBᴴ
      ext b1 b2
      by_cases hb : b1 = b2
      · subst hb
        have hd := hP.diag_nonneg (i := b1); rw [Complex.nonneg_iff] at hd
        have hEq : (EBᴴ * τ a * EB) b1 b1 = (p a b1 : ℂ) := Complex.ext rfl hd.2.symm
        rw [hEq]
        rcases qubit_eq_0_or_1 b1 with rfl | rfl <;> simp [diagProj2, Fin.sum_univ_two]
      · rw [hOff b1 b2 hb]
        rcases qubit_eq_0_or_1 b1 with rfl | rfl <;> rcases qubit_eq_0_or_1 b2 with rfl | rfl <;>
          simp_all [diagProj2, Fin.sum_univ_two]
    calc τ a = EB * (EBᴴ * τ a * EB) * EBᴴ := by
          calc _ = (EB * EBᴴ) * τ a * (EB * EBᴴ) := by rw [hEB.2, Matrix.one_mul, Matrix.mul_one]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = EB * (∑ b : Qubit, (p a b : ℂ) • diagProj2 b) * EBᴴ := by rw [hD]
      _ = ∑ b : Qubit, (p a b : ℂ) • (EB * diagProj2 b * EBᴴ) := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨p, hp_nn, ?_⟩
  rw [hωA]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hDiag a, kronecker_sum_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.kronecker_smul]

private theorem partialTraceRight_sum {α β ι : Type*} [Fintype β] (s : Finset ι)
    (f : ι → CMatrix (α × β) (α × β)) :
    partialTraceRight (∑ i ∈ s, f i) = ∑ i ∈ s, partialTraceRight (f i) := by
  ext a1 a2
  simp only [partialTraceRight, Matrix.sum_apply]
  exact Finset.sum_comm

private theorem partialTraceRight_smul {α β : Type*} [Fintype β] (c : ℂ)
    (M : CMatrix (α × β) (α × β)) :
    partialTraceRight (c • M) = c • partialTraceRight M := by
  ext a1 a2
  simp only [partialTraceRight, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

private theorem partialTraceRight_localLiftA_kron_prod {M : Type*} [Fintype M] [DecidableEq M]
    (gt : CMatrix (Qubit × M) (Qubit × M))
    (A B_mat : CMatrix Qubit Qubit) (N : CMatrix M M) :
    partialTraceRight (localLiftA gt * ((A ⊗ₖ B_mat) ⊗ₖ N) * (localLiftA gt)ᴴ) =
      partialTraceRight (gt * (A ⊗ₖ N) * gtᴴ) ⊗ₖ B_mat := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  have hB := congrFun (congrFun (blockA_partialTraceRight_localLiftA gt (A ⊗ₖ B_mat) N b1 b2) a1) a2
  have hBlk : blockA (A ⊗ₖ B_mat) b1 b2 = (B_mat b1 b2) • A := by
    ext x y; simp [blockA, Matrix.kroneckerMap_apply, mul_comm]
  rw [hBlk, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul] at hB
  simpa [blockA, partialTraceRight, Matrix.kroneckerMap_apply, Finset.mul_sum, mul_comm] using hB

private theorem vecMulVec_mulVec_eq {ι : Type*} [Fintype ι] (x y z : ι → ℂ) :
    (Matrix.vecMulVec x (star y)).mulVec z = (star y ⬝ᵥ z) • x := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => mul_comm _ _ |>.trans (by ring)

private theorem conj_vecMulVec_eq (F1 F2 : CMatrix Qubit Qubit) (u1 u2 : Qubit → ℂ) :
    F1 * Matrix.vecMulVec u1 (star u2) * F2ᴴ =
      Matrix.vecMulVec (F1.mulVec u1) (star (F2.mulVec u2)) := by
  ext a1 a2
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul']
  symm
  rw [Finset.sum_mul]
  trans (∑ k1 : Qubit, ∑ k2 : Qubit, F1 a1 k1 * (u1 k1 * star (u2 k2)) * star (F2 a2 k2))
  · refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k2 _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k2 _ => ?_
    rw [Finset.sum_mul]

private theorem dual_basis_sum_eq_one (u w : Qubit → Qubit → ℂ)
    (hwu : ∀ i j, star (w i) ⬝ᵥ u j = if i = j then 1 else 0) :
    Matrix.vecMulVec (u 0) (star (w 0)) + Matrix.vecMulVec (u 1) (star (w 1)) = 1 := by
  let U : CMatrix Qubit Qubit := Matrix.of fun a i => u i a
  let W : CMatrix Qubit Qubit := Matrix.of fun a i => w i a
  have hWU : Wᴴ * U = 1 := by
    ext i j; simpa [U, W, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.one_apply] using hwu i j
  have hUW : U * Wᴴ = 1 := mul_eq_one_comm.mp hWU
  ext a1 a2
  have h := congrFun (congrFun hUW a1) a2
  simpa [U, W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Fin.sum_univ_two] using h

private theorem prefix_case_CC {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (hNotProd : ¬ IsProductState ctx.ω.matrix)
    (sw : Qubit → List (LocalLetterB B))
    (hUnit_sw : ∀ c : Qubit, ∀ l ∈ sw c, l.isUnitary)
    (hSectorAnn : ∀ c : Qubit, ∀ k ≤ (sw c).length, ∀ X : CMatrix B B, Matrix.trace X = 0 →
      partialTraceRight (localCircuitB ((sw c).take k) * (ctx.ω.matrix ⊗ₖ X) *
        (localCircuitB ((sw c).take k))ᴴ) = 0)
    (gt : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hBlockAction : ∀ (c1 c2 : Qubit) (Y : CMatrix B B), (c1 ≠ c2 ∨ Matrix.trace Y = 0) →
      ∀ (ρ_mid : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))),
        (∀ p q c1' c2' s1 s2,
          ρ_mid (p, (c1', s1)) (q, (c2', s2)) =
            if c1' = c1 ∧ c2' = c2 then
              (localCircuitB (sw c1) * (ctx.ω.matrix ⊗ₖ Y) * (localCircuitB (sw c2))ᴴ) (p, s1) (q, s2)
            else 0) →
        partialTraceRight (localLiftA gt * ρ_mid * (localLiftA gt)ᴴ) = 0)
    (u w : Qubit → Qubit → ℂ)
    (EA EB : CMatrix Qubit Qubit) (hEA : EAᴴ * EA = 1 ∧ EA * EAᴴ = 1) (hEB : EBᴴ * EB = 1 ∧ EB * EBᴴ = 1)
    (τ σ : Qubit → CMatrix Qubit Qubit) (hτ_pos : ∀ i, (τ i).PosSemidef)
    (hu_EA : ∀ i, u i = fun a => EA a i) (hw_u : ∀ i, w i = u i)
    (hω_CA : ctx.ω.matrix = ∑ i : Qubit, (EA * diagProj2 i * EAᴴ) ⊗ₖ τ i)
    (hω_CB : swapPathMatrix ctx.ω.matrix = ∑ j : Qubit, (EB * diagProj2 j * EBᴴ) ⊗ₖ σ j) :
    ∃ (FA FB : Qubit → CMatrix Qubit Qubit) (W_bus : Qubit → Qubit → Qubit → CMatrix B B),
      (∀ c, (FA c)ᴴ * FA c = 1 ∧ FA c * (FA c)ᴴ = 1) ∧
      (∀ c, (FB c)ᴴ * FB c = 1 ∧ FB c * (FB c)ᴴ = 1) ∧
      (∀ c i j, (W_bus c i j)ᴴ * W_bus c i j = 1 ∧ W_bus c i j * (W_bus c i j)ᴴ = 1) ∧
      (∀ c, localCircuitB (sw c) = ∑ i : Qubit, ∑ j : Qubit,
        ((FA c * Matrix.vecMulVec (u i) (star (w i))) ⊗ₖ (FB c * diagProj2 j * EBᴴ)) ⊗ₖ W_bus c i j) ∧
      (∀ (i c : Qubit) (Y : CMatrix B B), Matrix.trace Y = 0 →
        partialTraceRight (gt * (Matrix.vecMulVec ((FA c).mulVec (u i)) (star ((FA c).mulVec (u i))) ⊗ₖ
          (diagProj2 c ⊗ₖ Y)) * gtᴴ) = 0) ∧
      (∀ (i : Qubit) (Y : CMatrix B B),
        partialTraceRight (gt * (Matrix.vecMulVec ((FA 0).mulVec (u i)) (star ((FA 1).mulVec (u i))) ⊗ₖ
          (Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Y)) * gtᴴ) = 0) := by
  have hProj_u : ∀ i : Qubit, Matrix.vecMulVec (u i) (star (w i)) = EA * diagProj2 i * EAᴴ := fun i => by
    ext a1 a2; rw [mul_diagProj2_conj, hw_u i, hu_EA i]; rfl
  obtain ⟨p, hp_nn, hω_CC⟩ := classical_both_diagonal_form ctx EA EB hEA hEB τ hτ_pos hω_CA σ hω_CB
  have hp_det := not_prod_classical_det_ne_zero EA EB hEA hEB p hp_nn ctx.ω hω_CC hNotProd
  have hSecCC : ∀ c : Qubit, ∃ (FA0 FB : CMatrix Qubit Qubit) (W : Qubit → Qubit → CMatrix B B),
      (FA0ᴴ * FA0 = 1 ∧ FA0 * FA0ᴴ = 1) ∧ (FBᴴ * FB = 1 ∧ FB * FBᴴ = 1) ∧
      (∀ a b, (W a b)ᴴ * W a b = 1 ∧ W a b * (W a b)ᴴ = 1) ∧
      localCircuitB (sw c) = ∑ a : Qubit, ∑ b : Qubit,
        ((FA0 * diagProj2 a * EAᴴ) ⊗ₖ (FB * diagProj2 b * EBᴴ)) ⊗ₖ W a b :=
    fun c => p7002_single_sector_C_C ctx EA EB hEA hEB p hp_nn hω_CC (sw c) (hUnit_sw c) (hSectorAnn c)
  choose FA0 FB W_bus hFA0U hFBU hWU hSwCC using hSecCC
  let FA : Qubit → CMatrix Qubit Qubit := fun c => FA0 c * EAᴴ
  have hFAU : ∀ c, (FA c)ᴴ * FA c = 1 ∧ FA c * (FA c)ᴴ = 1 := fun c => by
    have h1 : (FA c)ᴴ * FA c = 1 := by
      dsimp only [FA]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc EA * (FA0 c)ᴴ * (FA0 c * EAᴴ) = EA * ((FA0 c)ᴴ * FA0 c) * EAᴴ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [(hFA0U c).1, Matrix.mul_one, hEA.2]
    exact ⟨h1, mul_eq_one_comm.mp h1⟩
  have hSw_unif : ∀ c : Qubit, localCircuitB (sw c) =
      ∑ i : Qubit, ∑ j : Qubit,
        ((FA c * Matrix.vecMulVec (u i) (star (w i))) ⊗ₖ (FB c * diagProj2 j * EBᴴ)) ⊗ₖ W_bus c i j := fun c => by
    rw [hSwCC c]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hProj_u i]; congr 2; dsimp only [FA]
    calc FA0 c * diagProj2 i * EAᴴ = FA0 c * (EAᴴ * EA) * diagProj2 i * EAᴴ := by rw [hEA.1, Matrix.mul_one]
      _ = FA0 c * EAᴴ * (EA * diagProj2 i * EAᴴ) := by simp only [Matrix.mul_assoc]
  have hEqCC : ∀ (c1 c2 : Qubit) (Y : CMatrix B B), (c1 ≠ c2 ∨ Matrix.trace Y = 0) → ∀ j : Qubit,
      (p 0 j : ℂ) • partialTraceRight (gt * (Matrix.vecMulVec ((FA c1).mulVec (u 0)) (star ((FA c2).mulVec (u 0))) ⊗ₖ
          (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ (W_bus c1 0 j * Y * (W_bus c2 0 j)ᴴ))) * gtᴴ) +
      (p 1 j : ℂ) • partialTraceRight (gt * (Matrix.vecMulVec ((FA c1).mulVec (u 1)) (star ((FA c2).mulVec (u 1))) ⊗ₖ
          (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ (W_bus c1 1 j * Y * (W_bus c2 1 j)ᴴ))) * gtᴴ) = 0 := by
    intro c1 c2 Y hcond j
    have hMidExpr : localCircuitB (sw c1) * (ctx.ω.matrix ⊗ₖ Y) * (localCircuitB (sw c2))ᴴ =
        ∑ a : Qubit, ∑ b : Qubit, (p a b : ℂ) •
          ((Matrix.vecMulVec ((FA c1).mulVec (u a)) (star ((FA c2).mulVec (u a))) ⊗ₖ
            (FB c1 * diagProj2 b * (FB c2)ᴴ)) ⊗ₖ (W_bus c1 a b * Y * (W_bus c2 a b)ᴴ)) := by
      rw [hω_CC, kronecker_sum_left]
      simp_rw [kronecker_sum_left, Matrix.smul_kronecker, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      congr 1
      have hLeft : localCircuitB (sw c1) * (((EA * diagProj2 a * EAᴴ) ⊗ₖ (EB * diagProj2 b * EBᴴ)) ⊗ₖ Y) =
          ((FA0 c1 * diagProj2 a * EAᴴ) ⊗ₖ (FB c1 * diagProj2 b * EBᴴ)) ⊗ₖ (W_bus c1 a b * Y) := by
        rw [hSwCC c1, Matrix.sum_mul]
        rw [Finset.sum_eq_single a]
        · rw [Matrix.sum_mul, Finset.sum_eq_single b]
          · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
            congr 1; congr 1
            · calc (FA0 c1 * diagProj2 a * EAᴴ) * (EA * diagProj2 a * EAᴴ)
                  = FA0 c1 * (diagProj2 a * (EAᴴ * EA) * diagProj2 a) * EAᴴ := by simp only [Matrix.mul_assoc]
                _ = FA0 c1 * diagProj2 a * EAᴴ := by rw [hEA.1, Matrix.mul_one, diagProj2_mul, if_pos rfl]
            · calc (FB c1 * diagProj2 b * EBᴴ) * (EB * diagProj2 b * EBᴴ)
                  = FB c1 * (diagProj2 b * (EBᴴ * EB) * diagProj2 b) * EBᴴ := by simp only [Matrix.mul_assoc]
                _ = FB c1 * diagProj2 b * EBᴴ := by rw [hEB.1, Matrix.mul_one, diagProj2_mul, if_pos rfl]
          · intro j1 _ hj1
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
            have h0 : (FB c1 * diagProj2 j1 * EBᴴ) * (EB * diagProj2 b * EBᴴ) = 0 := by
              calc _ = FB c1 * (diagProj2 j1 * (EBᴴ * EB) * diagProj2 b) * EBᴴ := by simp only [Matrix.mul_assoc]
                _ = 0 := by rw [hEB.1, Matrix.mul_one, diagProj2_mul, if_neg hj1, Matrix.mul_zero, Matrix.zero_mul]
            rw [h0, Matrix.kronecker_zero, Matrix.zero_kronecker]
          · intro h; exact (h (Finset.mem_univ b)).elim
        · intro i1 _ hi1
          rw [Matrix.sum_mul]; apply Finset.sum_eq_zero; intro j1 _
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          have h0 : (FA0 c1 * diagProj2 i1 * EAᴴ) * (EA * diagProj2 a * EAᴴ) = 0 := by
            calc _ = FA0 c1 * (diagProj2 i1 * (EAᴴ * EA) * diagProj2 a) * EAᴴ := by simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hEA.1, Matrix.mul_one, diagProj2_mul, if_neg hi1, Matrix.mul_zero, Matrix.zero_mul]
          rw [h0, Matrix.zero_kronecker, Matrix.zero_kronecker]
        · intro h; exact (h (Finset.mem_univ a)).elim
      rw [hLeft, hSwCC c2, Matrix.conjTranspose_sum, Matrix.mul_sum, Finset.sum_eq_single a]
      · rw [Matrix.conjTranspose_sum, Matrix.mul_sum, Finset.sum_eq_single b]
        · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          congr 1; congr 1
          · have hProj_uu : Matrix.vecMulVec (u a) (star (u a)) = EA * diagProj2 a * EAᴴ := by
              ext x y; rw [mul_diagProj2_conj, hu_EA a]; rfl
            rw [← conj_vecMulVec_eq (FA c1) (FA c2) (u a) (u a), hProj_uu]
            dsimp only [FA]
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, (diagProj2_herm a).eq]
            calc FA0 c1 * diagProj2 a * EAᴴ * (EA * (diagProj2 a * (FA0 c2)ᴴ))
                = FA0 c1 * (diagProj2 a * (EAᴴ * EA) * diagProj2 a) * (FA0 c2)ᴴ := by simp only [Matrix.mul_assoc]
              _ = FA0 c1 * diagProj2 a * (FA0 c2)ᴴ := by rw [hEA.1, Matrix.mul_one, diagProj2_mul, if_pos rfl]
              _ = FA0 c1 * ((EAᴴ * EA) * diagProj2 a * (EAᴴ * EA)) * (FA0 c2)ᴴ := by rw [hEA.1, Matrix.one_mul, Matrix.mul_one]
              _ = _ := by simp only [Matrix.mul_assoc]
          · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (diagProj2_herm b).eq]
            calc FB c1 * diagProj2 b * EBᴴ * (EB * (diagProj2 b * (FB c2)ᴴ))
                = FB c1 * (diagProj2 b * (EBᴴ * EB) * diagProj2 b) * (FB c2)ᴴ := by simp only [Matrix.mul_assoc]
              _ = FB c1 * diagProj2 b * (FB c2)ᴴ := by rw [hEB.1, Matrix.mul_one, diagProj2_mul, if_pos rfl]
        · intro j2 _ hj2
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          have h0 : (FB c1 * diagProj2 b * EBᴴ) * (FB c2 * diagProj2 j2 * EBᴴ)ᴴ = 0 := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (diagProj2_herm j2).eq]
            calc _ = FB c1 * (diagProj2 b * (EBᴴ * EB) * diagProj2 j2) * (FB c2)ᴴ := by simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hEB.1, Matrix.mul_one, diagProj2_mul, if_neg (Ne.symm hj2), Matrix.mul_zero, Matrix.zero_mul]
          rw [h0, Matrix.kronecker_zero, Matrix.zero_kronecker]
        · intro h; exact (h (Finset.mem_univ b)).elim
      · intro i2 _ hi2
        rw [Matrix.conjTranspose_sum, Matrix.mul_sum]; apply Finset.sum_eq_zero; intro j2 _
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        have h0 : (FA0 c1 * diagProj2 a * EAᴴ) * (FA0 c2 * diagProj2 i2 * EAᴴ)ᴴ = 0 := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (diagProj2_herm i2).eq]
          calc _ = FA0 c1 * (diagProj2 a * (EAᴴ * EA) * diagProj2 i2) * (FA0 c2)ᴴ := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hEA.1, Matrix.mul_one, diagProj2_mul, if_neg (Ne.symm hi2), Matrix.mul_zero, Matrix.zero_mul]
        rw [h0, Matrix.zero_kronecker, Matrix.zero_kronecker]
      · intro h; exact (h (Finset.mem_univ a)).elim
    let ρ_mid : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) :=
      ∑ i : Qubit, ∑ j' : Qubit, (p i j' : ℂ) •
        ((Matrix.vecMulVec ((FA c1).mulVec (u i)) (star ((FA c2).mulVec (u i))) ⊗ₖ
          (FB c1 * diagProj2 j' * (FB c2)ᴴ)) ⊗ₖ
          (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ (W_bus c1 i j' * Y * (W_bus c2 i j')ᴴ)))
    have hAnn0 : partialTraceRight (localLiftA gt * ρ_mid * (localLiftA gt)ᴴ) = 0 := by
      apply hBlockAction c1 c2 Y hcond ρ_mid
      intro p1 q1 c1' c2' s1 s2
      rw [hMidExpr]; dsimp only [ρ_mid]
      by_cases hcc : c1' = c1 ∧ c2' = c2
      · rcases hcc with ⟨rfl, rfl⟩
        simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply]
      · simp only [hcc, ite_false, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
        apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j' _
        have hne : ¬ (c1 = c1' ∧ c2 = c2') := fun ⟨h1, h2⟩ => hcc ⟨h1.symm, h2.symm⟩
        by_cases h1 : c1 = c1'
        · have h2 : c2 ≠ c2' := fun h2 => hne ⟨h1, h2⟩; simp [h2]
        · simp [h1]
    have hConjB : ((1 : CMatrix Qubit Qubit) ⊗ₖ (FB c1)ᴴ) *
        partialTraceRight (localLiftA gt * ρ_mid * (localLiftA gt)ᴴ) *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ FB c2) = 0 := by
      rw [hAnn0, Matrix.mul_zero, Matrix.zero_mul]
    have hPT_lin : partialTraceRight (localLiftA gt * ρ_mid * (localLiftA gt)ᴴ) =
        ∑ i : Qubit, ∑ j' : Qubit, (p i j' : ℂ) •
          (partialTraceRight (gt * (Matrix.vecMulVec ((FA c1).mulVec (u i)) (star ((FA c2).mulVec (u i))) ⊗ₖ
            (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ (W_bus c1 i j' * Y * (W_bus c2 i j')ᴴ))) * gtᴴ) ⊗ₖ
            (FB c1 * diagProj2 j' * (FB c2)ᴴ)) := by
      dsimp only [ρ_mid]
      simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        partialTraceRight_sum, partialTraceRight_smul, partialTraceRight_localLiftA_kron_prod]
    rw [hPT_lin] at hConjB
    have hCollapse : ∀ j' : Qubit, (FB c1)ᴴ * (FB c1 * diagProj2 j' * (FB c2)ᴴ) * FB c2 = diagProj2 j' := fun j' => by
      calc (FB c1)ᴴ * (FB c1 * diagProj2 j' * (FB c2)ᴴ) * FB c2
          = ((FB c1)ᴴ * FB c1) * diagProj2 j' * ((FB c2)ᴴ * FB c2) := by simp only [Matrix.mul_assoc]
        _ = diagProj2 j' := by rw [(hFBU c1).1, (hFBU c2).1, Matrix.one_mul, Matrix.mul_one]
    simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hCollapse] at hConjB
    have hBlkJ := congrArg (fun R => blockA R j j) hConjB
    dsimp only at hBlkJ
    rw [show blockA (0 : CMatrix Path Path) j j = 0 from rfl] at hBlkJ
    rw [← hBlkJ]; ext a1 a2
    simp only [blockA, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Fin.sum_univ_two, Matrix.add_apply, smul_eq_mul]
    rcases qubit_eq_0_or_1 j with rfl | rfl <;> simp [diagProj2]
  refine ⟨FA, FB, W_bus, hFAU, hFBU, hWU, hSw_unif, ?_, ?_⟩
  · intro i c Y hY
    let Λ : Qubit → CMatrix B B → CMatrix Qubit Qubit := fun i' Z =>
      let Z0 := Z - (Matrix.trace Z / (Fintype.card B : ℂ)) • (1 : CMatrix B B)
      partialTraceRight (gt * (Matrix.vecMulVec ((FA c).mulVec (u i')) (star ((FA c).mulVec (u i'))) ⊗ₖ
        (diagProj2 c ⊗ₖ Z0)) * gtᴴ)
    have hΛ_add : ∀ i' X1 X2, Λ i' (X1 + X2) = Λ i' X1 + Λ i' X2 := by
      intro i' X1 X2; dsimp only [Λ]
      have hSub : (X1 + X2) - (Matrix.trace (X1 + X2) / (Fintype.card B : ℂ)) • (1 : CMatrix B B) =
          (X1 - (Matrix.trace X1 / (Fintype.card B : ℂ)) • 1) +
          (X2 - (Matrix.trace X2 / (Fintype.card B : ℂ)) • 1) := by
        rw [Matrix.trace_add, add_div, add_smul]; abel
      rw [hSub, Matrix.kronecker_add, Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul]
      ext a1 a2; simp [partialTraceRight, Finset.sum_add_distrib]
    have hΛ_smul : ∀ i' (α : ℂ) X1, Λ i' (α • X1) = α • Λ i' X1 := by
      intro i' α X1; dsimp only [Λ]
      have hSub : (α • X1) - (Matrix.trace (α • X1) / (Fintype.card B : ℂ)) • (1 : CMatrix B B) =
          α • (X1 - (Matrix.trace X1 / (Fintype.card B : ℂ)) • 1) := by
        rw [Matrix.trace_smul, smul_eq_mul, mul_div_assoc, smul_sub, smul_smul]
      rw [hSub, Matrix.kronecker_smul, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
      exact partialTraceRight_smul α _
    have hΛ_eq : ∀ j : Qubit, ∀ X : CMatrix B B,
        (p 0 j : ℂ) • Λ 0 (W_bus c 0 j * X * (W_bus c 0 j)ᴴ) +
        (p 1 j : ℂ) • Λ 1 (W_bus c 1 j * X * (W_bus c 1 j)ᴴ) = 0 := by
      intro j X
      let X0 := X - (Matrix.trace X / (Fintype.card B : ℂ)) • (1 : CMatrix B B)
      have hX0_tr : Matrix.trace X0 = 0 := by
        dsimp only [X0]
        rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
          show Matrix.trace (1 : CMatrix B B) = (Fintype.card B : ℂ) by simp [Matrix.trace],
          div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), sub_self]
      have hConj0 : ∀ i', (W_bus c i' j * X * (W_bus c i' j)ᴴ) -
          (Matrix.trace (W_bus c i' j * X * (W_bus c i' j)ᴴ) / (Fintype.card B : ℂ)) • (1 : CMatrix B B) =
          W_bus c i' j * X0 * (W_bus c i' j)ᴴ := fun i' => by
        have hTr : Matrix.trace (W_bus c i' j * X * (W_bus c i' j)ᴴ) = Matrix.trace X := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (hWU c i' j).1, Matrix.one_mul]
        rw [hTr]; dsimp only [X0]
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, (hWU c i' j).2]
      dsimp only [Λ]; rw [hConj0 0, hConj0 1]
      exact hEqCC c c X0 (Or.inr hX0_tr) j
    have h0 := p7018_two_spectator_zero Λ hΛ_add hΛ_smul p hp_nn hp_det
      (W_bus c) (W_bus c) (fun i' j => (hWU c i' j).2) (fun i' j => (hWU c i' j).2) hΛ_eq i Y
    dsimp only [Λ] at h0
    rw [hY, zero_div, zero_smul, sub_zero] at h0
    exact h0
  · intro i Y
    let Λ : Qubit → CMatrix B B → CMatrix Qubit Qubit := fun i' Z =>
      partialTraceRight (gt * (Matrix.vecMulVec ((FA 0).mulVec (u i')) (star ((FA 1).mulVec (u i'))) ⊗ₖ
        (Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Z)) * gtᴴ)
    have hΛ_add : ∀ i' X1 X2, Λ i' (X1 + X2) = Λ i' X1 + Λ i' X2 := fun i' X1 X2 => by
      dsimp only [Λ]; rw [Matrix.kronecker_add, Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul]
      ext a1 a2; simp [partialTraceRight, Finset.sum_add_distrib]
    have hΛ_smul : ∀ i' (α : ℂ) X1, Λ i' (α • X1) = α • Λ i' X1 := fun i' α X1 => by
      dsimp only [Λ]; rw [Matrix.kronecker_smul, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
      exact partialTraceRight_smul α _
    exact p7018_two_spectator_zero Λ hΛ_add hΛ_smul p hp_nn hp_det
      (W_bus 0) (W_bus 1) (fun i' j => (hWU 0 i' j).2) (fun i' j => (hWU 1 i' j).2)
      (fun j X => hEqCC 0 1 X (Or.inl (by decide)) j) i Y

private theorem prefix_case_CNC {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B)
    (sw : Qubit → List (LocalLetterB B))
    (hUnit_sw : ∀ c : Qubit, ∀ l ∈ sw c, l.isUnitary)
    (hSectorAnn : ∀ c : Qubit, ∀ k ≤ (sw c).length, ∀ X : CMatrix B B, Matrix.trace X = 0 →
      partialTraceRight (localCircuitB ((sw c).take k) * (ctx.ω.matrix ⊗ₖ X) *
        (localCircuitB ((sw c).take k))ᴴ) = 0)
    (gt : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hBlockAction : ∀ (c1 c2 : Qubit) (Y : CMatrix B B), (c1 ≠ c2 ∨ Matrix.trace Y = 0) →
      ∀ (ρ_mid : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))),
        (∀ p q c1' c2' s1 s2,
          ρ_mid (p, (c1', s1)) (q, (c2', s2)) =
            if c1' = c1 ∧ c2' = c2 then
              (localCircuitB (sw c1) * (ctx.ω.matrix ⊗ₖ Y) * (localCircuitB (sw c2))ᴴ) (p, s1) (q, s2)
            else 0) →
        partialTraceRight (localLiftA gt * ρ_mid * (localLiftA gt)ᴴ) = 0)
    (u w : Qubit → Qubit → ℂ)
    (hwu : ∀ i j, star (w i) ⬝ᵥ u j = if i = j then 1 else 0)
    (hu_span : ∀ i, InSpanA ctx.ω.matrix (Matrix.vecMulVec (u i) (star (u i))))
    (EA : CMatrix Qubit Qubit) (hEA : EAᴴ * EA = 1 ∧ EA * EAᴴ = 1)
    (τ : Qubit → CMatrix Qubit Qubit) (hτ_pos : ∀ i, (τ i).PosSemidef)
    (hu_EA : ∀ i, u i = fun a => EA a i) (hw_u : ∀ i, w i = u i)
    (hω_CA : ctx.ω.matrix = ∑ i : Qubit, (EA * diagProj2 i * EAᴴ) ⊗ₖ τ i)
    (hNCB : HasTwoNonCommutingInSpanA (swapPathMatrix ctx.ω.matrix)) :
    ∃ (FA FB : Qubit → CMatrix Qubit Qubit) (W_bus : Qubit → Qubit → Qubit → CMatrix B B),
      (∀ c, (FA c)ᴴ * FA c = 1 ∧ FA c * (FA c)ᴴ = 1) ∧
      (∀ c, (FB c)ᴴ * FB c = 1 ∧ FB c * (FB c)ᴴ = 1) ∧
      (∀ c i j, (W_bus c i j)ᴴ * W_bus c i j = 1 ∧ W_bus c i j * (W_bus c i j)ᴴ = 1) ∧
      (∀ c, localCircuitB (sw c) = ∑ i : Qubit, ∑ j : Qubit,
        ((FA c * Matrix.vecMulVec (u i) (star (w i))) ⊗ₖ (FB c * diagProj2 j * (1 : CMatrix Qubit Qubit)ᴴ)) ⊗ₖ W_bus c i j) ∧
      (∀ (i c : Qubit) (Y : CMatrix B B), Matrix.trace Y = 0 →
        partialTraceRight (gt * (Matrix.vecMulVec ((FA c).mulVec (u i)) (star ((FA c).mulVec (u i))) ⊗ₖ
          (diagProj2 c ⊗ₖ Y)) * gtᴴ) = 0) ∧
      (∀ (i : Qubit) (Y : CMatrix B B),
        partialTraceRight (gt * (Matrix.vecMulVec ((FA 0).mulVec (u i)) (star ((FA 1).mulVec (u i))) ⊗ₖ
          (Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Y)) * gtᴴ) = 0) := by
  have hProj_u : ∀ i : Qubit, Matrix.vecMulVec (u i) (star (w i)) = EA * diagProj2 i * EAᴴ := fun i => by
    ext a1 a2; rw [mul_diagProj2_conj, hw_u i, hu_EA i]; rfl
  have hSecCNC : ∀ c : Qubit, ∃ (FA0 UB : CMatrix Qubit Qubit) (WA : Qubit → CMatrix B B),
      (FA0ᴴ * FA0 = 1 ∧ FA0 * FA0ᴴ = 1) ∧ (UBᴴ * UB = 1 ∧ UB * UBᴴ = 1) ∧
      (∀ i, (WA i)ᴴ * WA i = 1 ∧ WA i * (WA i)ᴴ = 1) ∧
      localCircuitB (sw c) = ∑ i : Qubit, ((FA0 * diagProj2 i * EAᴴ) ⊗ₖ UB) ⊗ₖ WA i :=
    fun c => p7002_single_sector_C_NC ctx.ω.matrix EA hEA τ hτ_pos hω_CA hNCB (sw c) (hUnit_sw c) (hSectorAnn c)
  choose FA0 FB WA hFA0U hFBU hWAU hSwCNC using hSecCNC
  let FA : Qubit → CMatrix Qubit Qubit := fun c => FA0 c * EAᴴ
  have hFAU : ∀ c, (FA c)ᴴ * FA c = 1 ∧ FA c * (FA c)ᴴ = 1 := fun c => by
    have h1 : (FA c)ᴴ * FA c = 1 := by
      dsimp only [FA]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc EA * (FA0 c)ᴴ * (FA0 c * EAᴴ) = EA * ((FA0 c)ᴴ * FA0 c) * EAᴴ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [(hFA0U c).1, Matrix.mul_one, hEA.2]
    exact ⟨h1, mul_eq_one_comm.mp h1⟩
  have hSw_unif : ∀ c : Qubit, localCircuitB (sw c) =
      ∑ i : Qubit, ∑ j : Qubit,
        ((FA c * Matrix.vecMulVec (u i) (star (w i))) ⊗ₖ (FB c * diagProj2 j * (1 : CMatrix Qubit Qubit)ᴴ)) ⊗ₖ WA c i := fun c => by
    rw [hSwCNC c]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hSumJ : ∑ j : Qubit, FB c * diagProj2 j * (1 : CMatrix Qubit Qubit)ᴴ = FB c := by
      rw [Matrix.conjTranspose_one]; simp only [Matrix.mul_one, ← Matrix.mul_sum, Fin.sum_univ_two, diagProj2_sum]
    rw [← kronecker_sum_left, ← kronecker_sum_right, hSumJ, hProj_u i]
    congr 2; dsimp only [FA]
    calc FA0 c * diagProj2 i * EAᴴ = FA0 c * (EAᴴ * EA) * diagProj2 i * EAᴴ := by rw [hEA.1, Matrix.mul_one]
      _ = FA0 c * EAᴴ * (EA * diagProj2 i * EAᴴ) := by simp only [Matrix.mul_assoc]
  have hAnnCNC : ∀ (c1 c2 : Qubit) (i : Qubit) (Y : CMatrix B B), (c1 ≠ c2 ∨ Matrix.trace Y = 0) →
      partialTraceRight (gt * (Matrix.vecMulVec ((FA c1).mulVec (u i)) (star ((FA c2).mulVec (u i))) ⊗ₖ
        (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ Y)) * gtᴴ) = 0 := by
    intro c1 c2 i Y hcond
    let Y' := (WA c1 i)ᴴ * Y * WA c2 i
    have hcond' : c1 ≠ c2 ∨ Matrix.trace Y' = 0 := by
      by_cases hcc : c1 = c2
      · subst hcc
        have htr : Matrix.trace Y = 0 := hcond.resolve_left (not_not.mpr rfl)
        right; dsimp only [Y']
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (hWAU c1 i).2, Matrix.one_mul, htr]
      · exact Or.inl hcc
    obtain ⟨coeff, hcoeff⟩ := hu_span i
    have hCoeff_τ : ∀ i' : Qubit, (∑ d1 : Qubit, ∑ d2 : Qubit, coeff d1 d2 * τ i' d1 d2) =
        if i' = i then 1 else 0 := by
      intro i'
      have hBlk : ∀ d1 d2 : Qubit, blockA ctx.ω.matrix d1 d2 =
          τ 0 d1 d2 • Matrix.vecMulVec (u 0) (star (u 0)) +
          τ 1 d1 d2 • Matrix.vecMulVec (u 1) (star (u 1)) := fun d1 d2 => by
        ext a1 a2; rw [hω_CA]
        simp [blockA, Matrix.sum_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_two,
          mul_diagProj2_conj, hu_EA, Matrix.vecMulVec_apply, mul_comm]
      have hSum : (∑ d1 : Qubit, ∑ d2 : Qubit, coeff d1 d2 * τ 0 d1 d2) • Matrix.vecMulVec (u 0) (star (u 0)) +
          (∑ d1 : Qubit, ∑ d2 : Qubit, coeff d1 d2 * τ 1 d1 d2) • Matrix.vecMulVec (u 1) (star (u 1)) =
          Matrix.vecMulVec (u i) (star (u i)) := by
        rw [hcoeff]
        ext a1 a2
        simp only [hBlk, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Fin.sum_univ_two]; ring
      have hEval := congrArg (fun M : CMatrix Qubit Qubit => star (w i') ⬝ᵥ M.mulVec (u i')) hSum
      dsimp only at hEval
      have hQuad : ∀ k : Qubit, star (w i') ⬝ᵥ (Matrix.vecMulVec (u k) (star (u k))).mulVec (u i') =
          if i' = k then 1 else 0 := fun k => by
        rw [vecMulVec_mulVec_eq, dotProduct_smul, smul_eq_mul, hwu i' k, ← hw_u k, hwu k i']
        by_cases h : i' = k <;> simp [h]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hQuad 0, hQuad 1, hQuad i] at hEval
      rcases qubit_eq_0_or_1 i' with rfl | rfl <;> simpa using hEval
    have hMidExpr : localCircuitB (sw c1) * (ctx.ω.matrix ⊗ₖ Y') * (localCircuitB (sw c2))ᴴ =
        ∑ a : Qubit,
          ((Matrix.vecMulVec ((FA c1).mulVec (u a)) (star ((FA c2).mulVec (u a))) ⊗ₖ
            (FB c1 * τ a * (FB c2)ᴴ)) ⊗ₖ (WA c1 a * Y' * (WA c2 a)ᴴ)) := by
      rw [hω_CA, kronecker_sum_left, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hLeft : localCircuitB (sw c1) * (((EA * diagProj2 a * EAᴴ) ⊗ₖ τ a) ⊗ₖ Y') =
          ((FA0 c1 * diagProj2 a * EAᴴ) ⊗ₖ (FB c1 * τ a)) ⊗ₖ (WA c1 a * Y') := by
        rw [hSwCNC c1, Matrix.sum_mul, Finset.sum_eq_single a]
        · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          congr 1; congr 1
          calc (FA0 c1 * diagProj2 a * EAᴴ) * (EA * diagProj2 a * EAᴴ)
              = FA0 c1 * (diagProj2 a * (EAᴴ * EA) * diagProj2 a) * EAᴴ := by simp only [Matrix.mul_assoc]
            _ = FA0 c1 * diagProj2 a * EAᴴ := by rw [hEA.1, Matrix.mul_one, diagProj2_mul, if_pos rfl]
        · intro i1 _ hi1
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          have h0 : (FA0 c1 * diagProj2 i1 * EAᴴ) * (EA * diagProj2 a * EAᴴ) = 0 := by
            calc _ = FA0 c1 * (diagProj2 i1 * (EAᴴ * EA) * diagProj2 a) * EAᴴ := by simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hEA.1, Matrix.mul_one, diagProj2_mul, if_neg hi1, Matrix.mul_zero, Matrix.zero_mul]
          rw [h0, Matrix.zero_kronecker, Matrix.zero_kronecker]
        · intro h; exact (h (Finset.mem_univ a)).elim
      rw [hLeft, hSwCNC c2, Matrix.conjTranspose_sum, Matrix.mul_sum, Finset.sum_eq_single a]
      · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        congr 1; congr 1
        have hProj_uu : Matrix.vecMulVec (u a) (star (u a)) = EA * diagProj2 a * EAᴴ := by
          ext x y; rw [mul_diagProj2_conj, hu_EA a]; rfl
        rw [← conj_vecMulVec_eq (FA c1) (FA c2) (u a) (u a), hProj_uu]
        dsimp only [FA]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, (diagProj2_herm a).eq]
        calc FA0 c1 * diagProj2 a * EAᴴ * (EA * (diagProj2 a * (FA0 c2)ᴴ))
            = FA0 c1 * (diagProj2 a * (EAᴴ * EA) * diagProj2 a) * (FA0 c2)ᴴ := by simp only [Matrix.mul_assoc]
          _ = FA0 c1 * diagProj2 a * (FA0 c2)ᴴ := by rw [hEA.1, Matrix.mul_one, diagProj2_mul, if_pos rfl]
          _ = FA0 c1 * ((EAᴴ * EA) * diagProj2 a * (EAᴴ * EA)) * (FA0 c2)ᴴ := by rw [hEA.1, Matrix.one_mul, Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
      · intro i2 _ hi2
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        have h0 : (FA0 c1 * diagProj2 a * EAᴴ) * (FA0 c2 * diagProj2 i2 * EAᴴ)ᴴ = 0 := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (diagProj2_herm i2).eq]
          calc _ = FA0 c1 * (diagProj2 a * (EAᴴ * EA) * diagProj2 i2) * (FA0 c2)ᴴ := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hEA.1, Matrix.mul_one, diagProj2_mul, if_neg (Ne.symm hi2), Matrix.mul_zero, Matrix.zero_mul]
        rw [h0, Matrix.zero_kronecker, Matrix.zero_kronecker]
      · intro h; exact (h (Finset.mem_univ a)).elim
    let ρ_mid : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) :=
      ∑ i' : Qubit,
        ((Matrix.vecMulVec ((FA c1).mulVec (u i')) (star ((FA c2).mulVec (u i'))) ⊗ₖ
          (FB c1 * τ i' * (FB c2)ᴴ)) ⊗ₖ
          (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ (WA c1 i' * Y' * (WA c2 i')ᴴ)))
    have hAnn0 : partialTraceRight (localLiftA gt * ρ_mid * (localLiftA gt)ᴴ) = 0 := by
      apply hBlockAction c1 c2 Y' hcond' ρ_mid
      intro p1 q1 c1' c2' s1 s2
      rw [hMidExpr]; dsimp only [ρ_mid]
      by_cases hcc : c1' = c1 ∧ c2' = c2
      · rcases hcc with ⟨rfl, rfl⟩; simp [Matrix.sum_apply, Matrix.kroneckerMap_apply]
      · simp only [hcc, ite_false, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
        apply Finset.sum_eq_zero; intro i' _
        have hne : ¬ (c1 = c1' ∧ c2 = c2') := fun ⟨h1, h2⟩ => hcc ⟨h1.symm, h2.symm⟩
        by_cases h1 : c1 = c1'
        · have h2 : c2 ≠ c2' := fun h2 => hne ⟨h1, h2⟩; simp [h2]
        · simp [h1]
    have hConjB : ((1 : CMatrix Qubit Qubit) ⊗ₖ (FB c1)ᴴ) *
        partialTraceRight (localLiftA gt * ρ_mid * (localLiftA gt)ᴴ) *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ FB c2) = 0 := by
      rw [hAnn0, Matrix.mul_zero, Matrix.zero_mul]
    have hPT_lin : partialTraceRight (localLiftA gt * ρ_mid * (localLiftA gt)ᴴ) =
        ∑ i' : Qubit,
          partialTraceRight (gt * (Matrix.vecMulVec ((FA c1).mulVec (u i')) (star ((FA c2).mulVec (u i'))) ⊗ₖ
            (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ (WA c1 i' * Y' * (WA c2 i')ᴴ))) * gtᴴ) ⊗ₖ
            (FB c1 * τ i' * (FB c2)ᴴ) := by
      dsimp only [ρ_mid]
      simp_rw [Matrix.mul_sum, Matrix.sum_mul, partialTraceRight_sum, partialTraceRight_localLiftA_kron_prod]
    rw [hPT_lin] at hConjB
    have hCancelB : ∀ i' : Qubit, (FB c1)ᴴ * (FB c1 * τ i' * (FB c2)ᴴ) * FB c2 = τ i' := fun i' => by
      calc (FB c1)ᴴ * (FB c1 * τ i' * (FB c2)ᴴ) * FB c2
          = ((FB c1)ᴴ * FB c1) * τ i' * ((FB c2)ᴴ * FB c2) := by simp only [Matrix.mul_assoc]
        _ = τ i' := by rw [(hFBU c1).1, (hFBU c2).1, Matrix.one_mul, Matrix.mul_one]
    simp_rw [Matrix.mul_sum, Matrix.sum_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      hCancelB] at hConjB
    have hLinComb : ∑ d1 : Qubit, ∑ d2 : Qubit, coeff d1 d2 •
        blockA (∑ i' : Qubit,
          partialTraceRight (gt * (Matrix.vecMulVec ((FA c1).mulVec (u i')) (star ((FA c2).mulVec (u i'))) ⊗ₖ
            (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ (WA c1 i' * Y' * (WA c2 i')ᴴ))) * gtᴴ) ⊗ₖ τ i') d1 d2 = 0 := by
      rw [hConjB]; ext x y; simp [blockA]
    have hWY : WA c1 i * Y' * (WA c2 i)ᴴ = Y := by
      dsimp only [Y']
      calc WA c1 i * ((WA c1 i)ᴴ * Y * WA c2 i) * (WA c2 i)ᴴ
          = (WA c1 i * (WA c1 i)ᴴ) * Y * (WA c2 i * (WA c2 i)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = Y := by rw [(hWAU c1 i).2, (hWAU c2 i).2, Matrix.one_mul, Matrix.mul_one]
    rw [← hWY, ← hLinComb]
    ext a1 a2
    simp only [Matrix.sum_apply, Matrix.smul_apply, blockA, Matrix.kroneckerMap_apply, smul_eq_mul,
      Fin.sum_univ_two, Matrix.add_apply]
    have h0 := hCoeff_τ 0; have h1 := hCoeff_τ 1
    simp only [Fin.sum_univ_two] at h0 h1
    rcases qubit_eq_0_or_1 i with rfl | rfl
    · simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at h0 h1
      linear_combination -(partialTraceRight (gt * (Matrix.vecMulVec ((FA c1).mulVec (u 0)) (star ((FA c2).mulVec (u 0))) ⊗ₖ
        (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ (WA c1 0 * Y' * (WA c2 0)ᴴ))) * gtᴴ) a1 a2 * h0) -
        partialTraceRight (gt * (Matrix.vecMulVec ((FA c1).mulVec (u 1)) (star ((FA c2).mulVec (u 1))) ⊗ₖ
        (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ (WA c1 1 * Y' * (WA c2 1)ᴴ))) * gtᴴ) a1 a2 * h1
    · simp only [ite_true, show (0 : Qubit) ≠ 1 by decide, ite_false] at h0 h1
      linear_combination -(partialTraceRight (gt * (Matrix.vecMulVec ((FA c1).mulVec (u 0)) (star ((FA c2).mulVec (u 0))) ⊗ₖ
        (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ (WA c1 0 * Y' * (WA c2 0)ᴴ))) * gtᴴ) a1 a2 * h0) -
        partialTraceRight (gt * (Matrix.vecMulVec ((FA c1).mulVec (u 1)) (star ((FA c2).mulVec (u 1))) ⊗ₖ
        (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ (WA c1 1 * Y' * (WA c2 1)ᴴ))) * gtᴴ) a1 a2 * h1
  refine ⟨FA, FB, fun c i _ => WA c i, hFAU, hFBU, fun c i _ => hWAU c i, hSw_unif, ?_, ?_⟩
  · intro i c Y hY; exact hAnnCNC c c i Y (Or.inr hY)
  · intro i Y; exact hAnnCNC 0 1 i Y (Or.inl (by decide))

private theorem prefix_case_NCC {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B)
    (sw : Qubit → List (LocalLetterB B))
    (hUnit_sw : ∀ c : Qubit, ∀ l ∈ sw c, l.isUnitary)
    (hSectorAnn : ∀ c : Qubit, ∀ k ≤ (sw c).length, ∀ X : CMatrix B B, Matrix.trace X = 0 →
      partialTraceRight (localCircuitB ((sw c).take k) * (ctx.ω.matrix ⊗ₖ X) *
        (localCircuitB ((sw c).take k))ᴴ) = 0)
    (gt : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hBlockAction : ∀ (c1 c2 : Qubit) (Y : CMatrix B B), (c1 ≠ c2 ∨ Matrix.trace Y = 0) →
      ∀ (ρ_mid : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))),
        (∀ p q c1' c2' s1 s2,
          ρ_mid (p, (c1', s1)) (q, (c2', s2)) =
            if c1' = c1 ∧ c2' = c2 then
              (localCircuitB (sw c1) * (ctx.ω.matrix ⊗ₖ Y) * (localCircuitB (sw c2))ᴴ) (p, s1) (q, s2)
            else 0) →
        partialTraceRight (localLiftA gt * ρ_mid * (localLiftA gt)ᴴ) = 0)
    (u w : Qubit → Qubit → ℂ)
    (hUW_id : Matrix.vecMulVec (u 0) (star (w 0)) + Matrix.vecMulVec (u 1) (star (w 1)) = 1)
    (hu_span : ∀ i, InSpanA ctx.ω.matrix (Matrix.vecMulVec (u i) (star (u i))))
    (hNCA : HasTwoNonCommutingInSpanA ctx.ω.matrix)
    (EB : CMatrix Qubit Qubit) (σ : Qubit → CMatrix Qubit Qubit)
    (hEB : EBᴴ * EB = 1 ∧ EB * EBᴴ = 1) (hσ_pos : ∀ j, (σ j).PosSemidef)
    (hω_CB : swapPathMatrix ctx.ω.matrix = ∑ j : Qubit, (EB * diagProj2 j * EBᴴ) ⊗ₖ σ j) :
    ∃ (FA FB : Qubit → CMatrix Qubit Qubit) (W_bus : Qubit → Qubit → Qubit → CMatrix B B),
      (∀ c, (FA c)ᴴ * FA c = 1 ∧ FA c * (FA c)ᴴ = 1) ∧
      (∀ c, (FB c)ᴴ * FB c = 1 ∧ FB c * (FB c)ᴴ = 1) ∧
      (∀ c i j, (W_bus c i j)ᴴ * W_bus c i j = 1 ∧ W_bus c i j * (W_bus c i j)ᴴ = 1) ∧
      (∀ c, localCircuitB (sw c) = ∑ i : Qubit, ∑ j : Qubit,
        ((FA c * Matrix.vecMulVec (u i) (star (w i))) ⊗ₖ (FB c * diagProj2 j * EBᴴ)) ⊗ₖ W_bus c i j) ∧
      (∀ (i c : Qubit) (Y : CMatrix B B), Matrix.trace Y = 0 →
        partialTraceRight (gt * (Matrix.vecMulVec ((FA c).mulVec (u i)) (star ((FA c).mulVec (u i))) ⊗ₖ
          (diagProj2 c ⊗ₖ Y)) * gtᴴ) = 0) ∧
      (∀ (i : Qubit) (Y : CMatrix B B),
        partialTraceRight (gt * (Matrix.vecMulVec ((FA 0).mulVec (u i)) (star ((FA 1).mulVec (u i))) ⊗ₖ
          (Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Y)) * gtᴴ) = 0) := by
  have hω_NCC : ctx.ω.matrix = ∑ j : Qubit, σ j ⊗ₖ (EB * diagProj2 j * EBᴴ) := by
    have h := congrArg swapPathMatrix hω_CB
    rw [swapPathMatrix_involutive] at h; rw [h]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [swapPathMatrix, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_comm]
  have hSecNCC : ∀ c : Qubit, ∃ (UA FB : CMatrix Qubit Qubit) (WB : Qubit → CMatrix B B),
      (UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) ∧ (FBᴴ * FB = 1 ∧ FB * FBᴴ = 1) ∧
      (∀ j, (WB j)ᴴ * WB j = 1 ∧ WB j * (WB j)ᴴ = 1) ∧
      localCircuitB (sw c) = ∑ j : Qubit, (UA ⊗ₖ (FB * diagProj2 j * EBᴴ)) ⊗ₖ WB j := by
    intro c
    have hUnitSw : ∀ l ∈ (sw c).map LocalLetterB.swap, l.isUnitary := by
      intro l hl; rcases List.mem_map.mp hl with ⟨l0, hl0, rfl⟩
      have hu := hUnit_sw c l0 hl0; cases l0 <;> exact hu
    have hAnnSw : ∀ k ≤ ((sw c).map LocalLetterB.swap).length, ∀ X : CMatrix B B, Matrix.trace X = 0 →
        partialTraceRight (localCircuitB (((sw c).map LocalLetterB.swap).take k) *
          (swapPathMatrix ctx.ω.matrix ⊗ₖ X) *
          (localCircuitB (((sw c).map LocalLetterB.swap).take k))ᴴ) = 0 := by
      intro k hk X hX
      rw [List.length_map] at hk
      rw [← List.map_take, ← localCircuitB_swap]
      have hSw : swapWholeMatrix (localCircuitB ((sw c).take k)) * (swapPathMatrix ctx.ω.matrix ⊗ₖ X) *
          (swapWholeMatrix (localCircuitB ((sw c).take k)))ᴴ =
          swapWholeMatrix (localCircuitB ((sw c).take k) * (ctx.ω.matrix ⊗ₖ X) *
            (localCircuitB ((sw c).take k))ᴴ) := by
        rw [swapWholeMatrix_mul, swapWholeMatrix_mul, swapWholeMatrix_conjTranspose]; rfl
      rw [hSw]
      have hPT : partialTraceRight (swapWholeMatrix (localCircuitB ((sw c).take k) * (ctx.ω.matrix ⊗ₖ X) *
          (localCircuitB ((sw c).take k))ᴴ)) =
          swapPathMatrix (partialTraceRight (localCircuitB ((sw c).take k) * (ctx.ω.matrix ⊗ₖ X) *
            (localCircuitB ((sw c).take k))ᴴ)) := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [partialTraceRight, swapPathMatrix, swapWholeMatrix, swapWholeEquiv]
      rw [hPT, hSectorAnn c k hk X hX]; ext p q; rfl
    have hNCA_sw : HasTwoNonCommutingInSpanA (swapPathMatrix (swapPathMatrix ctx.ω.matrix)) := by
      rw [swapPathMatrix_involutive]; exact hNCA
    obtain ⟨FB, UA, WB, hFB, hUA, hWB, hEq⟩ :=
      p7002_single_sector_C_NC (swapPathMatrix ctx.ω.matrix) EB hEB σ hσ_pos hω_CB hNCA_sw
        ((sw c).map LocalLetterB.swap) hUnitSw hAnnSw
    refine ⟨UA, FB, WB, hUA, hFB, hWB, ?_⟩
    rw [← localCircuitB_swap] at hEq
    have h := congrArg swapWholeMatrix hEq
    rw [swapWholeMatrix_involutive] at h; rw [h]
    ext ⟨⟨a1, b1⟩, s1⟩ ⟨⟨a2, b2⟩, s2⟩
    simp [swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, mul_comm]
  choose FA FB WB hFAU hFBU hWBU hSwNCC using hSecNCC
  have hSw_unif : ∀ c : Qubit, localCircuitB (sw c) =
      ∑ i : Qubit, ∑ j : Qubit,
        ((FA c * Matrix.vecMulVec (u i) (star (w i))) ⊗ₖ (FB c * diagProj2 j * EBᴴ)) ⊗ₖ WB c j := fun c => by
    rw [hSwNCC c, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← kronecker_sum_left, ← kronecker_sum_left, Fin.sum_univ_two, ← Matrix.mul_add, hUW_id, Matrix.mul_one]
  have hAnnNCC : ∀ (c1 c2 : Qubit) (i : Qubit) (Y : CMatrix B B), (c1 ≠ c2 ∨ Matrix.trace Y = 0) →
      partialTraceRight (gt * (Matrix.vecMulVec ((FA c1).mulVec (u i)) (star ((FA c2).mulVec (u i))) ⊗ₖ
        (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ Y)) * gtᴴ) = 0 := by
    intro c1 c2 i Y hcond
    have hEachJ : ∀ j : Qubit,
        partialTraceRight (gt * ((FA c1 * σ j * (FA c2)ᴴ) ⊗ₖ (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ Y)) * gtᴴ) = 0 := by
      intro j
      let Y' := (WB c1 j)ᴴ * Y * WB c2 j
      have hcond' : c1 ≠ c2 ∨ Matrix.trace Y' = 0 := by
        by_cases hcc : c1 = c2
        · subst hcc
          have htr : Matrix.trace Y = 0 := hcond.resolve_left (not_not.mpr rfl)
          right; dsimp only [Y']
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (hWBU c1 j).2, Matrix.one_mul, htr]
        · exact Or.inl hcc
      have hMidExpr : localCircuitB (sw c1) * (ctx.ω.matrix ⊗ₖ Y') * (localCircuitB (sw c2))ᴴ =
          ∑ b : Qubit,
            (((FA c1 * σ b * (FA c2)ᴴ) ⊗ₖ (FB c1 * diagProj2 b * (FB c2)ᴴ)) ⊗ₖ
              (WB c1 b * Y' * (WB c2 b)ᴴ)) := by
        rw [hω_NCC, kronecker_sum_left, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hLeft : localCircuitB (sw c1) * ((σ b ⊗ₖ (EB * diagProj2 b * EBᴴ)) ⊗ₖ Y') =
            ((FA c1 * σ b) ⊗ₖ (FB c1 * diagProj2 b * EBᴴ)) ⊗ₖ (WB c1 b * Y') := by
          rw [hSwNCC c1, Matrix.sum_mul, Finset.sum_eq_single b]
          · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
            congr 1; congr 1
            calc (FB c1 * diagProj2 b * EBᴴ) * (EB * diagProj2 b * EBᴴ)
                = FB c1 * (diagProj2 b * (EBᴴ * EB) * diagProj2 b) * EBᴴ := by simp only [Matrix.mul_assoc]
              _ = FB c1 * diagProj2 b * EBᴴ := by rw [hEB.1, Matrix.mul_one, diagProj2_mul, if_pos rfl]
          · intro j1 _ hj1
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
            have h0 : (FB c1 * diagProj2 j1 * EBᴴ) * (EB * diagProj2 b * EBᴴ) = 0 := by
              calc _ = FB c1 * (diagProj2 j1 * (EBᴴ * EB) * diagProj2 b) * EBᴴ := by simp only [Matrix.mul_assoc]
                _ = 0 := by rw [hEB.1, Matrix.mul_one, diagProj2_mul, if_neg hj1, Matrix.mul_zero, Matrix.zero_mul]
            rw [h0, Matrix.kronecker_zero, Matrix.zero_kronecker]
          · intro h; exact (h (Finset.mem_univ b)).elim
        rw [hLeft, hSwNCC c2, Matrix.conjTranspose_sum, Matrix.mul_sum, Finset.sum_eq_single b]
        · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          congr 1; congr 1
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (diagProj2_herm b).eq]
          calc FB c1 * diagProj2 b * EBᴴ * (EB * (diagProj2 b * (FB c2)ᴴ))
              = FB c1 * (diagProj2 b * (EBᴴ * EB) * diagProj2 b) * (FB c2)ᴴ := by simp only [Matrix.mul_assoc]
            _ = FB c1 * diagProj2 b * (FB c2)ᴴ := by rw [hEB.1, Matrix.mul_one, diagProj2_mul, if_pos rfl]
        · intro j2 _ hj2
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          have h0 : (FB c1 * diagProj2 b * EBᴴ) * (FB c2 * diagProj2 j2 * EBᴴ)ᴴ = 0 := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (diagProj2_herm j2).eq]
            calc _ = FB c1 * (diagProj2 b * (EBᴴ * EB) * diagProj2 j2) * (FB c2)ᴴ := by simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hEB.1, Matrix.mul_one, diagProj2_mul, if_neg (Ne.symm hj2), Matrix.mul_zero, Matrix.zero_mul]
          rw [h0, Matrix.kronecker_zero, Matrix.zero_kronecker]
        · intro h; exact (h (Finset.mem_univ b)).elim
      let ρ_mid : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) :=
        ∑ j' : Qubit,
          (((FA c1 * σ j' * (FA c2)ᴴ) ⊗ₖ (FB c1 * diagProj2 j' * (FB c2)ᴴ)) ⊗ₖ
            (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ (WB c1 j' * Y' * (WB c2 j')ᴴ)))
      have hAnn0 : partialTraceRight (localLiftA gt * ρ_mid * (localLiftA gt)ᴴ) = 0 := by
        apply hBlockAction c1 c2 Y' hcond' ρ_mid
        intro p1 q1 c1' c2' s1 s2
        rw [hMidExpr]; dsimp only [ρ_mid]
        by_cases hcc : c1' = c1 ∧ c2' = c2
        · rcases hcc with ⟨rfl, rfl⟩; simp [Matrix.sum_apply, Matrix.kroneckerMap_apply]
        · simp only [hcc, ite_false, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
          apply Finset.sum_eq_zero; intro j' _
          have hne : ¬ (c1 = c1' ∧ c2 = c2') := fun ⟨h1, h2⟩ => hcc ⟨h1.symm, h2.symm⟩
          by_cases h1 : c1 = c1'
          · have h2 : c2 ≠ c2' := fun h2 => hne ⟨h1, h2⟩; simp [h2]
          · simp [h1]
      have hConjB : ((1 : CMatrix Qubit Qubit) ⊗ₖ (FB c1)ᴴ) *
          partialTraceRight (localLiftA gt * ρ_mid * (localLiftA gt)ᴴ) *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ FB c2) = 0 := by
        rw [hAnn0, Matrix.mul_zero, Matrix.zero_mul]
      have hPT_lin : partialTraceRight (localLiftA gt * ρ_mid * (localLiftA gt)ᴴ) =
          ∑ j' : Qubit,
            partialTraceRight (gt * ((FA c1 * σ j' * (FA c2)ᴴ) ⊗ₖ
              (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ (WB c1 j' * Y' * (WB c2 j')ᴴ))) * gtᴴ) ⊗ₖ
              (FB c1 * diagProj2 j' * (FB c2)ᴴ) := by
        dsimp only [ρ_mid]
        simp_rw [Matrix.mul_sum, Matrix.sum_mul, partialTraceRight_sum, partialTraceRight_localLiftA_kron_prod]
      rw [hPT_lin] at hConjB
      have hCollapse : ∀ j' : Qubit, (FB c1)ᴴ * (FB c1 * diagProj2 j' * (FB c2)ᴴ) * FB c2 = diagProj2 j' := fun j' => by
        calc (FB c1)ᴴ * (FB c1 * diagProj2 j' * (FB c2)ᴴ) * FB c2
            = ((FB c1)ᴴ * FB c1) * diagProj2 j' * ((FB c2)ᴴ * FB c2) := by simp only [Matrix.mul_assoc]
          _ = diagProj2 j' := by rw [(hFBU c1).1, (hFBU c2).1, Matrix.one_mul, Matrix.mul_one]
      simp_rw [Matrix.mul_sum, Matrix.sum_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        hCollapse] at hConjB
      have hBlkJ := congrArg (fun R => blockA R j j) hConjB
      have hWY : WB c1 j * Y' * (WB c2 j)ᴴ = Y := by
        dsimp only [Y']
        calc WB c1 j * ((WB c1 j)ᴴ * Y * WB c2 j) * (WB c2 j)ᴴ
            = (WB c1 j * (WB c1 j)ᴴ) * Y * (WB c2 j * (WB c2 j)ᴴ) := by simp only [Matrix.mul_assoc]
          _ = Y := by rw [(hWBU c1 j).2, (hWBU c2 j).2, Matrix.one_mul, Matrix.mul_one]
      rw [← hWY]; ext a1 a2
      have hE := congrFun (congrFun hBlkJ a1) a2
      rcases qubit_eq_0_or_1 j with rfl | rfl <;>
        simpa [blockA, Matrix.sum_apply, Matrix.kroneckerMap_apply, diagProj2, Fin.sum_univ_two] using hE
    obtain ⟨coeff, hcoeff⟩ := hu_span i
    have hLin : Matrix.vecMulVec (u i) (star (u i)) =
        (∑ d1 : Qubit, ∑ d2 : Qubit, coeff d1 d2 * (EB * diagProj2 0 * EBᴴ) d1 d2) • σ 0 +
        (∑ d1 : Qubit, ∑ d2 : Qubit, coeff d1 d2 * (EB * diagProj2 1 * EBᴴ) d1 d2) • σ 1 := by
      rw [hcoeff]; ext a1 a2
      simp only [hω_NCC, blockA, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.kroneckerMap_apply, smul_eq_mul, Fin.sum_univ_two]; ring
    rw [← conj_vecMulVec_eq (FA c1) (FA c2) (u i) (u i), hLin,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.smul_kronecker,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
    ext a1 a2
    have h0 := congrFun (congrFun (hEachJ 0) a1) a2
    have h1 := congrFun (congrFun (hEachJ 1) a1) a2
    simp only [partialTraceRight, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at h0 h1 ⊢
    rw [h0, h1]; ring
  refine ⟨FA, FB, fun c _ j => WB c j, hFAU, hFBU, fun c _ j => hWBU c j, hSw_unif, ?_, ?_⟩
  · intro i c Y hY; exact hAnnNCC c c i Y (Or.inr hY)
  · intro i Y; exact hAnnNCC 0 1 i Y (Or.inl (by decide))

private theorem prefix_case_NCNC {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B)
    (sw : Qubit → List (LocalLetterB B))
    (hUnit_sw : ∀ c : Qubit, ∀ l ∈ sw c, l.isUnitary)
    (hSectorAnn : ∀ c : Qubit, ∀ k ≤ (sw c).length, ∀ X : CMatrix B B, Matrix.trace X = 0 →
      partialTraceRight (localCircuitB ((sw c).take k) * (ctx.ω.matrix ⊗ₖ X) *
        (localCircuitB ((sw c).take k))ᴴ) = 0)
    (gt : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hBlockAction : ∀ (c1 c2 : Qubit) (Y : CMatrix B B), (c1 ≠ c2 ∨ Matrix.trace Y = 0) →
      ∀ (ρ_mid : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))),
        (∀ p q c1' c2' s1 s2,
          ρ_mid (p, (c1', s1)) (q, (c2', s2)) =
            if c1' = c1 ∧ c2' = c2 then
              (localCircuitB (sw c1) * (ctx.ω.matrix ⊗ₖ Y) * (localCircuitB (sw c2))ᴴ) (p, s1) (q, s2)
            else 0) →
        partialTraceRight (localLiftA gt * ρ_mid * (localLiftA gt)ᴴ) = 0)
    (u w : Qubit → Qubit → ℂ)
    (hUW_id : Matrix.vecMulVec (u 0) (star (w 0)) + Matrix.vecMulVec (u 1) (star (w 1)) = 1)
    (hu_span : ∀ i, InSpanA ctx.ω.matrix (Matrix.vecMulVec (u i) (star (u i))))
    (hNCA : HasTwoNonCommutingInSpanA ctx.ω.matrix)
    (hNCB : HasTwoNonCommutingInSpanA (swapPathMatrix ctx.ω.matrix)) :
    ∃ (FA FB : Qubit → CMatrix Qubit Qubit) (W_bus : Qubit → Qubit → Qubit → CMatrix B B),
      (∀ c, (FA c)ᴴ * FA c = 1 ∧ FA c * (FA c)ᴴ = 1) ∧
      (∀ c, (FB c)ᴴ * FB c = 1 ∧ FB c * (FB c)ᴴ = 1) ∧
      (∀ c i j, (W_bus c i j)ᴴ * W_bus c i j = 1 ∧ W_bus c i j * (W_bus c i j)ᴴ = 1) ∧
      (∀ c, localCircuitB (sw c) = ∑ i : Qubit, ∑ j : Qubit,
        ((FA c * Matrix.vecMulVec (u i) (star (w i))) ⊗ₖ (FB c * diagProj2 j * (1 : CMatrix Qubit Qubit)ᴴ)) ⊗ₖ W_bus c i j) ∧
      (∀ (i c : Qubit) (Y : CMatrix B B), Matrix.trace Y = 0 →
        partialTraceRight (gt * (Matrix.vecMulVec ((FA c).mulVec (u i)) (star ((FA c).mulVec (u i))) ⊗ₖ
          (diagProj2 c ⊗ₖ Y)) * gtᴴ) = 0) ∧
      (∀ (i : Qubit) (Y : CMatrix B B),
        partialTraceRight (gt * (Matrix.vecMulVec ((FA 0).mulVec (u i)) (star ((FA 1).mulVec (u i))) ⊗ₖ
          (Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Y)) * gtᴴ) = 0) := by
  have hSecNC : ∀ c : Qubit, ∃ (UA UB : CMatrix Qubit Qubit) (WB : CMatrix B B),
      (UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) ∧ (UBᴴ * UB = 1 ∧ UB * UBᴴ = 1) ∧
      (WBᴴ * WB = 1 ∧ WB * WBᴴ = 1) ∧
      localCircuitB (sw c) = (UA ⊗ₖ UB) ⊗ₖ WB :=
    fun c => p7002_single_sector_NC_NC ctx.ω.matrix hNCA hNCB (sw c) (hUnit_sw c) (hSectorAnn c)
  choose FA FB WB hFAU hFBU hWBU hSwNC using hSecNC
  have hSw_unif : ∀ c : Qubit, localCircuitB (sw c) =
      ∑ i : Qubit, ∑ j : Qubit,
        ((FA c * Matrix.vecMulVec (u i) (star (w i))) ⊗ₖ (FB c * diagProj2 j * (1 : CMatrix Qubit Qubit)ᴴ)) ⊗ₖ WB c := fun c => by
    rw [hSwNC c]
    have hSumA : ∑ i : Qubit, FA c * Matrix.vecMulVec (u i) (star (w i)) = FA c := by
      rw [Fin.sum_univ_two, ← Matrix.mul_add, hUW_id, Matrix.mul_one]
    have hSumB : ∑ j : Qubit, FB c * diagProj2 j * (1 : CMatrix Qubit Qubit)ᴴ = FB c := by
      rw [Matrix.conjTranspose_one]; simp only [Matrix.mul_one, ← Matrix.mul_sum, Fin.sum_univ_two, diagProj2_sum]
    trans (((∑ i : Qubit, FA c * Matrix.vecMulVec (u i) (star (w i))) ⊗ₖ
        (∑ j : Qubit, FB c * diagProj2 j * (1 : CMatrix Qubit Qubit)ᴴ)) ⊗ₖ WB c)
    · rw [hSumA, hSumB]
    · rw [kronecker_sum_left, kronecker_sum_left]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [kronecker_sum_right, kronecker_sum_left]
  have hAnnNC : ∀ (c1 c2 : Qubit) (i : Qubit) (Y : CMatrix B B), (c1 ≠ c2 ∨ Matrix.trace Y = 0) →
      partialTraceRight (gt * (Matrix.vecMulVec ((FA c1).mulVec (u i)) (star ((FA c2).mulVec (u i))) ⊗ₖ
        (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ Y)) * gtᴴ) = 0 := by
    intro c1 c2 i Y hcond
    let Y' := (WB c1)ᴴ * Y * WB c2
    have hcond' : c1 ≠ c2 ∨ Matrix.trace Y' = 0 := by
      by_cases hcc : c1 = c2
      · subst hcc
        have htr : Matrix.trace Y = 0 := hcond.resolve_left (not_not.mpr rfl)
        right; dsimp only [Y']
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (hWBU c1).2, Matrix.one_mul, htr]
      · exact Or.inl hcc
    have hMidExpr : localCircuitB (sw c1) * (ctx.ω.matrix ⊗ₖ Y') * (localCircuitB (sw c2))ᴴ =
        ((FA c1 ⊗ₖ FB c1) * ctx.ω.matrix * (FA c2 ⊗ₖ FB c2)ᴴ) ⊗ₖ Y := by
      rw [hSwNC c1, hSwNC c2, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      congr 1; dsimp only [Y']
      calc WB c1 * ((WB c1)ᴴ * Y * WB c2) * (WB c2)ᴴ
          = (WB c1 * (WB c1)ᴴ) * Y * (WB c2 * (WB c2)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = Y := by rw [(hWBU c1).2, (hWBU c2).2, Matrix.one_mul, Matrix.mul_one]
    let ρ_mid : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) :=
      ((FA c1 ⊗ₖ FB c1) * ctx.ω.matrix * (FA c2 ⊗ₖ FB c2)ᴴ) ⊗ₖ (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ Y)
    have hAnn0 : partialTraceRight (localLiftA gt * ρ_mid * (localLiftA gt)ᴴ) = 0 := by
      apply hBlockAction c1 c2 Y' hcond' ρ_mid
      intro p1 q1 c1' c2' s1 s2
      rw [hMidExpr]; dsimp only [ρ_mid]
      by_cases hcc : c1' = c1 ∧ c2' = c2
      · rcases hcc with ⟨rfl, rfl⟩; simp [Matrix.kroneckerMap_apply]
      · simp only [hcc, ite_false, Matrix.kroneckerMap_apply, Matrix.single_apply]
        have hne : ¬ (c1 = c1' ∧ c2 = c2') := fun ⟨h1, h2⟩ => hcc ⟨h1.symm, h2.symm⟩
        by_cases h1 : c1 = c1'
        · have h2 : c2 ≠ c2' := fun h2 => hne ⟨h1, h2⟩; simp [h2]
        · simp [h1]
    have hConjB : ((1 : CMatrix Qubit Qubit) ⊗ₖ (FB c1)ᴴ) *
        partialTraceRight (localLiftA gt * ρ_mid * (localLiftA gt)ᴴ) *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ FB c2) = 0 := by
      rw [hAnn0, Matrix.mul_zero, Matrix.zero_mul]
    have hPullB : ((1 : CMatrix Qubit Qubit) ⊗ₖ (FB c1)ᴴ) *
        partialTraceRight (localLiftA gt * ρ_mid * (localLiftA gt)ᴴ) *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ FB c2) =
        partialTraceRight (localLiftA gt *
          (((FA c1 ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix * (FA c2 ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) ⊗ₖ
            (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ Y)) * (localLiftA gt)ᴴ) := by
      have hC1 := localLiftA_comm_siteB gt (FB c1)ᴴ
      have hC2H : (localLiftA gt)ᴴ * (((1 : CMatrix Qubit Qubit) ⊗ₖ FB c2) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
          (((1 : CMatrix Qubit Qubit) ⊗ₖ FB c2) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * (localLiftA gt)ᴴ := by
        have h := congrArg Matrix.conjTranspose (localLiftA_comm_siteB gt (FB c2)ᴴ)
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_one,
          Matrix.conjTranspose_conjTranspose] at h
        exact h.symm
      rw [← partialTraceRight_conj_left]
      congr 1
      calc (((1 ⊗ₖ (FB c1)ᴴ) ⊗ₖ 1) * (localLiftA gt * ρ_mid * (localLiftA gt)ᴴ)) * ((1 ⊗ₖ FB c2) ⊗ₖ 1)
          = localLiftA gt * (((1 ⊗ₖ (FB c1)ᴴ) ⊗ₖ 1) * ρ_mid * ((1 ⊗ₖ FB c2) ⊗ₖ 1)) * (localLiftA gt)ᴴ := by
            calc _ = (((1 ⊗ₖ (FB c1)ᴴ) ⊗ₖ 1) * localLiftA gt) * ρ_mid * ((localLiftA gt)ᴴ * ((1 ⊗ₖ FB c2) ⊗ₖ 1)) := by
                  simp only [Matrix.mul_assoc]
              _ = (localLiftA gt * ((1 ⊗ₖ (FB c1)ᴴ) ⊗ₖ 1)) * ρ_mid * (((1 ⊗ₖ FB c2) ⊗ₖ 1) * (localLiftA gt)ᴴ) := by
                  rw [← hC1, hC2H]
              _ = _ := by simp only [Matrix.mul_assoc]
        _ = _ := by
            congr 2; dsimp only [ρ_mid]
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
            congr 1
            rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
            calc (1 ⊗ₖ (FB c1)ᴴ) * ((FA c1 ⊗ₖ FB c1) * ctx.ω.matrix * ((FA c2)ᴴ ⊗ₖ (FB c2)ᴴ)) * (1 ⊗ₖ FB c2)
                = ((1 ⊗ₖ (FB c1)ᴴ) * (FA c1 ⊗ₖ FB c1)) * ctx.ω.matrix * (((FA c2)ᴴ ⊗ₖ (FB c2)ᴴ) * (1 ⊗ₖ FB c2)) := by
                    simp only [Matrix.mul_assoc]
              _ = (FA c1 ⊗ₖ 1) * ctx.ω.matrix * ((FA c2)ᴴ ⊗ₖ 1) := by
                    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
                      (hFBU c1).1, (hFBU c2).1]
    rw [hPullB] at hConjB
    obtain ⟨coeff, hcoeff⟩ := hu_span i
    have hEachBlk : ∀ d1 d2 : Qubit,
        partialTraceRight (gt * ((FA c1 * blockA ctx.ω.matrix d1 d2 * (FA c2)ᴴ) ⊗ₖ
          (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ Y)) * gtᴴ) = 0 := by
      intro d1 d2
      have hB := blockA_partialTraceRight_localLiftA gt
        ((FA c1 ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix * (FA c2 ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ)
        (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ Y) d1 d2
      rw [hConjB] at hB
      have hBlkEq : blockA ((FA c1 ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix *
            (FA c2 ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) d1 d2 =
          FA c1 * blockA ctx.ω.matrix d1 d2 * (FA c2)ᴴ := by
        ext a1 a2
        simp only [blockA, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Fintype.sum_prod_type]
        rw [Finset.sum_comm, Finset.sum_eq_single d2]
        · simp only [ite_true, mul_one]
          refine Finset.sum_congr rfl fun k2 _ => ?_
          congr 1; rw [Finset.sum_comm, Finset.sum_eq_single d1]
          · simp
          · intro x _ hx; apply Finset.sum_eq_zero; intro k1 _; simp [Ne.symm hx]
          · intro h; exact (h (Finset.mem_univ d1)).elim
        · intro x _ hx; apply Finset.sum_eq_zero; intro k2 _; simp [Ne.symm hx]
        · intro h; exact (h (Finset.mem_univ d2)).elim
      rw [hBlkEq] at hB
      exact hB.symm
    rw [← conj_vecMulVec_eq (FA c1) (FA c2) (u i) (u i), hcoeff]
    simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      kronecker_sum_left, Matrix.smul_kronecker, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, partialTraceRight_sum, partialTraceRight_smul, hEachBlk,
      smul_zero, Finset.sum_const_zero]
  refine ⟨FA, FB, fun c _ _ => WB c, hFAU, hFBU, fun c _ _ => hWBU c, hSw_unif, ?_, ?_⟩
  · intro i c Y hY; exact hAnnNC c c i Y (Or.inr hY)
  · intro i Y; exact hAnnNC 0 1 i Y (Or.inl (by decide))

/-- **Unified 4-Case Prefix Structure (`prefix_unified_structure`):**
For ANY non-product `ctx`, ANY `TransportsOrderPrefixes` prefix `pre` in `ctx.G`, and ANY next
site-A letter `g` (`localLiftA g ∈ ctx.G`), there exist:
- `E` unitary mediator frame of `pre`, with `gt := g * (1_A ⊗ₖ E)`
- linearly independent unit rays `u, w` (`|u i⟩⟨u i| ∈ InSpanA ctx.ω.matrix`)
- unitaries `EB`, `FA c`, `FB c`, and `W_bus c i j`
such that:
1. `((1_AB ⊗ₖ Eᴴ) * localCircuit pre)` is block-diagonal in `c` with `c`-block
   `∑ i j, ((FA c * |u i⟩⟨w i|) ⊗ₖ (FB c * diagProj2 j * EBᴴ)) ⊗ₖ W_bus c i j`;
2. `gt` satisfies BOTH within-order traceless annihilation and cross-order arbitrary-`Y`
   annihilation on BOTH rays `v i c := (FA c).mulVec (u i)`! -/
private theorem prefix_unified_structure {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (hNotProd : ¬ IsProductState ctx.ω.matrix)
    (pre : List (LocalLetter B))
    (hMem : ∀ l ∈ pre, l.toMatrix ∈ ctx.G)
    (hTrans : TransportsOrderPrefixes pre)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hgG : localLiftA g ∈ ctx.G) :
    ∃ (E : CMatrix (Qubit × B) (Qubit × B))
      (u w : Qubit → Qubit → ℂ)
      (EB : CMatrix Qubit Qubit)
      (FA FB : Qubit → CMatrix Qubit Qubit)
      (W_bus : Qubit → Qubit → Qubit → CMatrix B B),
      (Eᴴ * E = 1 ∧ E * Eᴴ = 1) ∧
      (∀ i, star (u i) ⬝ᵥ u i = 1) ∧
      (∀ i j, star (w i) ⬝ᵥ u j = if i = j then 1 else 0) ∧
      (∀ i, InSpanA ctx.ω.matrix (Matrix.vecMulVec (u i) (star (u i)))) ∧
      (EBᴴ * EB = 1 ∧ EB * EBᴴ = 1) ∧
      (∀ c, (FA c)ᴴ * FA c = 1 ∧ FA c * (FA c)ᴴ = 1) ∧
      (∀ c, (FB c)ᴴ * FB c = 1 ∧ FB c * (FB c)ᴴ = 1) ∧
      (∀ c i j, (W_bus c i j)ᴴ * W_bus c i j = 1 ∧ W_bus c i j * (W_bus c i j)ᴴ = 1) ∧
      (∀ (p q : Path) (c1 c2 : Qubit) (s1 s2 : B),
        (((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * localCircuit pre) (p, (c1, s1)) (q, (c2, s2)) =
          if c1 = c2 then
            (∑ i : Qubit, ∑ j : Qubit,
              ((FA c1 * Matrix.vecMulVec (u i) (star (w i))) ⊗ₖ (FB c1 * diagProj2 j * EBᴴ)) ⊗ₖ W_bus c1 i j)
              (p, s1) (q, s2)
          else 0) ∧
      (let gt := g * ((1 : CMatrix Qubit Qubit) ⊗ₖ E)
       let v : Qubit → Qubit → Qubit → ℂ := fun i c => (FA c).mulVec (u i)
       (∀ (i c : Qubit) (Y : CMatrix B B), Matrix.trace Y = 0 →
         partialTraceRight (gt * (Matrix.vecMulVec (v i c) (star (v i c)) ⊗ₖ (diagProj2 c ⊗ₖ Y)) * gtᴴ) = 0) ∧
       (∀ (i : Qubit) (Y : CMatrix B B),
         partialTraceRight (gt * (Matrix.vecMulVec (v i 0) (star (v i 1)) ⊗ₖ
           (Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Y)) * gtᴴ) = 0)) := by
  have hUnit_pre : ∀ l ∈ pre, l.isUnitary := fun l hl => LocalLetter.isUnitary_of_mem_G ctx l (hMem l hl)
  obtain ⟨sw, hLen, hUnit_sw, hFrame⟩ := sector_decouple_word pre hUnit_pre hTrans
  obtain ⟨E, hEU, hFrameFull⟩ := hFrame pre.length le_rfl
  rw [List.take_length] at hFrameFull
  have hFrameFull' : ∀ (p q : Path) (c1 c2 : Qubit) (s1 s2 : B),
      (((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * localCircuit pre) (p, (c1, s1)) (q, (c2, s2)) =
        if c1 = c2 then localCircuitB (sw c1) (p, s1) (q, s2) else 0 := by
    intro p q c1 c2 s1 s2
    have h := hFrameFull p q c1 c2 s1 s2
    rw [← hLen c1, List.take_length] at h; exact h
  have hPreMem : ∀ k ≤ pre.length, localCircuit (pre.take k) ∈ ctx.G := by
    have hSub : ∀ ws : List (LocalLetter B), (∀ l ∈ ws, l.toMatrix ∈ ctx.G) → localCircuit ws ∈ ctx.G := by
      intro ws hws; induction ws with
      | nil => exact ctx.hG_one
      | cons l s ih => exact ctx.hG_mul _ (ih (fun x hx => hws x (List.mem_cons_of_mem l hx))) _ (hws l (List.mem_cons_self ..))
    intro k _; exact hSub (pre.take k) (fun l hl => hMem l (List.mem_of_mem_take hl))
  have hSectorAnn : ∀ c : Qubit, ∀ k ≤ (sw c).length, ∀ X : CMatrix B B, Matrix.trace X = 0 →
      partialTraceRight (localCircuitB ((sw c).take k) * (ctx.ω.matrix ⊗ₖ X) *
        (localCircuitB ((sw c).take k))ᴴ) = 0 := by
    intro c k hk X hX
    rw [hLen c] at hk
    obtain ⟨Ek, hEk, hFk⟩ := hFrame k hk
    rw [← partialTraceRight_of_sector_frame (localCircuit (pre.take k)) Ek hEk
      (fun c' => localCircuitB ((sw c').take k)) hFk ctx.ω.matrix c X]
    apply ctx.hAnn _ (hPreMem k hk) (diagProj2 c ⊗ₖ X)
    intro c'
    have hOP : orderProj (B := B) c' = diagProj2 c' ⊗ₖ (1 : CMatrix B B) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      fin_cases c' <;> fin_cases a1 <;> fin_cases a2 <;> by_cases hb : b1 = b2 <;>
        simp [orderProj, diagProj2, hb]
    rw [hOP, ← Matrix.mul_kronecker_mul, Matrix.one_mul, trace_kronecker_eq, hX, mul_zero]
  obtain ⟨_, u, w, hu_norm, hwu, hu_span, hCls_u⟩ := nonproduct_two_pure_rays ctx hNotProd
  have hUW_id := dual_basis_sum_eq_one u w hwu
  let gt : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := g * ((1 : CMatrix Qubit Qubit) ⊗ₖ E)
  have hFull_eq : localLiftA g * localCircuit pre =
      localLiftA gt * (((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * localCircuit pre) := by
    have hLiftE : localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ E) = (1 : CMatrix Path Path) ⊗ₖ E := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      simp only [localLiftA_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
    dsimp only [gt]
    rw [← localLiftA_mul, hLiftE]
    calc localLiftA g * localCircuit pre
        = localLiftA g * (((1 : CMatrix Path Path) ⊗ₖ (E * Eᴴ)) * localCircuit pre) := by
            rw [hEU.2, Matrix.one_kronecker_one, Matrix.one_mul]
      _ = localLiftA g * (((1 : CMatrix Path Path) ⊗ₖ E) * ((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * localCircuit pre) := by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      _ = localLiftA g * ((1 : CMatrix Path Path) ⊗ₖ E) * (((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * localCircuit pre) := by
            simp only [Matrix.mul_assoc]
  have hFull_mem : localLiftA g * localCircuit pre ∈ ctx.G :=
    ctx.hG_mul _ hgG _ (by simpa [List.take_length] using hPreMem pre.length le_rfl)
  have hBlockAction : ∀ (c1 c2 : Qubit) (Y : CMatrix B B), (c1 ≠ c2 ∨ Matrix.trace Y = 0) →
      ∀ (ρ_mid : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))),
        (∀ p q c1' c2' s1 s2,
          ρ_mid (p, (c1', s1)) (q, (c2', s2)) =
            if c1' = c1 ∧ c2' = c2 then
              (localCircuitB (sw c1) * (ctx.ω.matrix ⊗ₖ Y) * (localCircuitB (sw c2))ᴴ) (p, s1) (q, s2)
            else 0) →
        partialTraceRight (localLiftA gt * ρ_mid * (localLiftA gt)ᴴ) = 0 := by
    intro c1 c2 Y hcond ρ_mid hρ_mid
    have hTr : ∀ c : Qubit, Matrix.trace (orderProj (B := B) c * (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ Y)) = 0 := by
      intro c
      have hOP : orderProj (B := B) c = diagProj2 c ⊗ₖ (1 : CMatrix B B) := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        fin_cases c <;> fin_cases a1 <;> fin_cases a2 <;> by_cases hb : b1 = b2 <;>
          simp [orderProj, diagProj2, hb]
      rw [hOP, ← Matrix.mul_kronecker_mul, Matrix.one_mul, trace_kronecker_eq]
      rcases hcond with hne | htr
      · rw [trace_diagProj2_mul_single_eq_zero c c1 c2 hne, zero_mul]
      · rw [htr, mul_zero]
    have hAnn := ctx.hAnn _ hFull_mem (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ Y) hTr
    rw [hFull_eq] at hAnn
    have hMid : (((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * localCircuit pre) *
        (ctx.ω.matrix ⊗ₖ (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ Y)) *
        (((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * localCircuit pre)ᴴ = ρ_mid := by
      ext ⟨p, ⟨c1', s1⟩⟩ ⟨q, ⟨c2', s2⟩⟩
      rw [hρ_mid]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.single_apply, hFrameFull']
      by_cases hcc : c1' = c1 ∧ c2' = c2
      · rcases hcc with ⟨rfl, rfl⟩
        simp only [ite_true, and_self]
        rw [Fintype.sum_prod_type]
        symm; rw [Fintype.sum_prod_type]; symm
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single c2']
        · refine Finset.sum_congr rfl fun t2 _ => ?_
          simp only [ite_true]; congr 1
          rw [Fintype.sum_prod_type]
          symm; rw [Fintype.sum_prod_type]; symm
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_eq_single c1']
          · refine Finset.sum_congr rfl fun t1 _ => by simp
          · intro d _ hd; apply Finset.sum_eq_zero; intro t1 _; simp [Ne.symm hd]
          · intro h; exact (h (Finset.mem_univ c1')).elim
        · intro d _ hd; apply Finset.sum_eq_zero; intro t2 _; simp [Ne.symm hd]
        · intro h; exact (h (Finset.mem_univ c2')).elim
      · simp only [hcc, ite_false]
        apply Finset.sum_eq_zero; rintro ⟨r, ⟨d2, t2⟩⟩ _
        by_cases hd2 : c2' = d2
        · subst hd2; apply mul_eq_zero_of_left
          apply Finset.sum_eq_zero; rintro ⟨l, ⟨d1, t1⟩⟩ _
          by_cases hd1 : c1' = d1
          · subst hd1
            have hne : ¬ (c1 = c1' ∧ c2 = c2') := fun ⟨h1, h2⟩ => hcc ⟨h1.symm, h2.symm⟩
            by_cases h1 : c1 = c1'
            · have h2 : c2 ≠ c2' := fun h2 => hne ⟨h1, h2⟩; simp [h2]
            · simp [h1]
          · simp [hd1]
        · simp [hd2]
    have hAssoc : (localLiftA gt * (((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * localCircuit pre)) *
        (ctx.ω.matrix ⊗ₖ (Matrix.single c1 c2 (1 : ℂ) ⊗ₖ Y)) *
        (localLiftA gt * (((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * localCircuit pre))ᴴ =
        localLiftA gt * ρ_mid * (localLiftA gt)ᴴ := by
      rw [Matrix.conjTranspose_mul, ← hMid]; simp only [Matrix.mul_assoc]
    rw [← hAssoc]; exact hAnn
  rcases qft_siteA_classical_or_noncommuting ctx with hCA | hNCA
  · obtain ⟨EA, τ, hEA1, hEA2, hτ_pos, hu_EA, hw_u, hω_CA⟩ := hCls_u hCA
    rcases qft_siteA_classical_or_noncommuting ctx.swap with hCB | hNCB
    · obtain ⟨EB, σ, hEB, _, hω_CB⟩ := hCB
      obtain ⟨FA, FB, W_bus, hFAU, hFBU, hWU, hSw, hW, hC⟩ :=
        prefix_case_CC ctx hNotProd sw hUnit_sw hSectorAnn gt hBlockAction u w EA EB ⟨hEA1, hEA2⟩ hEB
          τ σ hτ_pos hu_EA hw_u hω_CA hω_CB
      exact ⟨E, u, w, EB, FA, FB, W_bus, hEU, hu_norm, hwu, hu_span, hEB, hFAU, hFBU, hWU,
        fun p q c1 c2 s1 s2 => by rw [hFrameFull', hSw c1], hW, hC⟩
    · obtain ⟨FA, FB, W_bus, hFAU, hFBU, hWU, hSw, hW, hC⟩ :=
        prefix_case_CNC ctx sw hUnit_sw hSectorAnn gt hBlockAction u w hwu hu_span EA ⟨hEA1, hEA2⟩
          τ hτ_pos hu_EA hw_u hω_CA hNCB
      exact ⟨E, u, w, 1, FA, FB, W_bus, hEU, hu_norm, hwu, hu_span, ⟨by simp, by simp⟩, hFAU, hFBU, hWU,
        fun p q c1 c2 s1 s2 => by rw [hFrameFull', hSw c1], hW, hC⟩
  · rcases qft_siteA_classical_or_noncommuting ctx.swap with hCB | hNCB
    · obtain ⟨EB, σ, hEB, hσ_pos, hω_CB⟩ := hCB
      obtain ⟨FA, FB, W_bus, hFAU, hFBU, hWU, hSw, hW, hC⟩ :=
        prefix_case_NCC ctx sw hUnit_sw hSectorAnn gt hBlockAction u w hUW_id hu_span hNCA EB σ hEB hσ_pos hω_CB
      exact ⟨E, u, w, EB, FA, FB, W_bus, hEU, hu_norm, hwu, hu_span, hEB, hFAU, hFBU, hWU,
        fun p q c1 c2 s1 s2 => by rw [hFrameFull', hSw c1], hW, hC⟩
    · obtain ⟨FA, FB, W_bus, hFAU, hFBU, hWU, hSw, hW, hC⟩ :=
        prefix_case_NCNC ctx sw hUnit_sw hSectorAnn gt hBlockAction u w hUW_id hu_span hNCA hNCB
      exact ⟨E, u, w, 1, FA, FB, W_bus, hEU, hu_norm, hwu, hu_span, ⟨by simp, by simp⟩, hFAU, hFBU, hWU,
        fun p q c1 c2 s1 s2 => by rw [hFrameFull', hSw c1], hW, hC⟩

/-! #### Step 4.4.3: First-Departure Dichotomy (Eliminates `CNOT(A → order)` via `localLiftA g * pre * D ∈ ctx.G`!) -/

private theorem first_dep_subcaseA {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (pre : List (LocalLetter B))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (E : CMatrix (Qubit × B) (Qubit × B)) (hEU : Eᴴ * E = 1 ∧ E * Eᴴ = 1)
    (gt : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hgt_def : gt = g * ((1 : CMatrix Qubit Qubit) ⊗ₖ E))
    (hgtU : gtᴴ * gt = 1 ∧ gt * gtᴴ = 1)
    (v w' : Qubit → Qubit → Qubit → ℂ)
    (hvw_id : ∀ c : Qubit, Matrix.vecMulVec (v 0 c) (star (w' 0 c)) + Matrix.vecMulVec (v 1 c) (star (w' 1 c)) = 1)
    (f : Qubit → Qubit → Qubit → ℂ) (K : Qubit → Qubit → CMatrix (Qubit × B) B)
    (hf_norm : ∀ i c, star (f i c) ⬝ᵥ f i c = 1)
    (hK_iso : ∀ i c, (K i c)ᴴ * K i c = 1)
    (hK_sum : ∀ i, K i 0 * (K i 0)ᴴ + K i 1 * (K i 1)ᴴ = 1)
    (hgt_act : ∀ (i c a : Qubit) (m : Qubit × B) (s : B),
      ∑ a' : Qubit, gt (a, m) (a', (c, s)) * v i c a' = f i c a * K i c m s)
    (hPre_trans : ∀ c : Qubit,
      localCircuit pre * ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) c) * (localCircuit pre)ᴴ =
        (1 : CMatrix Path Path) ⊗ₖ (E * orderProj (B := B) c * Eᴴ))
    (hQeq : K 0 0 * (K 0 0)ᴴ = K 1 0 * (K 1 0)ᴴ) :
    TransportsOrder (localLiftA g * localCircuit pre) ∧
      (pre = [] →
        ∃ (R : Qubit → CMatrix (Qubit × B) (Qubit × B))
          (u : Qubit → Qubit → ℂ) (f0 : Qubit → Qubit → ℂ) (K0 : Qubit → CMatrix (Qubit × B) B),
          (∀ c, (R c).IsHermitian ∧ R c * R c = R c ∧ Matrix.trace (R c) = (Fintype.card B : ℂ)) ∧
          (∀ c, g * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * gᴴ = (1 : CMatrix Qubit Qubit) ⊗ₖ R c) ∧
          (∀ i, star (f0 i) ⬝ᵥ f0 i = 1) ∧
          (∀ α : ℂ, f0 0 ≠ α • f0 1) ∧
          (∀ i, (K0 i)ᴴ * K0 i = 1) ∧
          (∀ i a m s, ∑ a' : Qubit, g (a, m) (a', ((0 : Qubit), s)) * u i a' = f0 i a * K0 i m s)) := by
  let Qm : Qubit → Qubit → CMatrix (Qubit × B) (Qubit × B) := fun i c => K i c * (K i c)ᴴ
  have hQm_props : ∀ i c : Qubit,
      (Qm i c).IsHermitian ∧ Qm i c * Qm i c = Qm i c ∧ Matrix.trace (Qm i c) = (Fintype.card B : ℂ) := by
    intro i c; refine ⟨?_, ?_, ?_⟩
    · dsimp only [Qm]; rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    · dsimp only [Qm]
      calc K i c * (K i c)ᴴ * (K i c * (K i c)ᴴ) = K i c * ((K i c)ᴴ * K i c) * (K i c)ᴴ := by simp only [Matrix.mul_assoc]
        _ = K i c * (K i c)ᴴ := by rw [hK_iso i c, Matrix.mul_one]
    · dsimp only [Qm]; rw [Matrix.trace_mul_comm, hK_iso i c]; simp [Matrix.trace]
  have hQeq1 : Qm 0 1 = Qm 1 1 := by
    have h0 : Qm 0 0 + Qm 0 1 = 1 := hK_sum 0
    have h1 : Qm 1 0 + Qm 1 1 = 1 := hK_sum 1
    have hQeq' : Qm 0 0 = Qm 1 0 := hQeq
    rw [hQeq'] at h0
    calc Qm 0 1 = (Qm 1 0 + Qm 0 1) - Qm 1 0 := by abel
      _ = (Qm 1 0 + Qm 1 1) - Qm 1 0 := by rw [h0, h1]
      _ = Qm 1 1 := by abel
  let R : Qubit → CMatrix (Qubit × B) (Qubit × B) := fun c => Qm 0 c
  have hRQ : ∀ i c : Qubit, Qm i c = R c := fun i c => by
    rcases qubit_eq_0_or_1 i with rfl | rfl <;> rcases qubit_eq_0_or_1 c with rfl | rfl
    · rfl
    · rfl
    · exact hQeq.symm
    · exact hQeq1.symm
  have hgt_trans : ∀ c : Qubit,
      gt * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * gtᴴ = (1 : CMatrix Qubit Qubit) ⊗ₖ R c := by
    intro c
    have hFix : ((1 : CMatrix Qubit Qubit) ⊗ₖ R c) * gt * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) =
        gt * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) := by
      ext ⟨a, m⟩ ⟨a', ⟨d, s⟩⟩
      have hLHS_col : (((1 : CMatrix Qubit Qubit) ⊗ₖ R c) * gt * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c))
          (a, m) (a', (d, s)) =
          if d = c then ∑ m' : Qubit × B, R c m m' * gt (a, m') (a', (c, s)) else 0 := by
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, orderProj, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single (a', (d, s))]
        · by_cases hdc : d = c
          · rw [hdc]; simp only [ite_true, mul_one]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
            · simp
            · intro x _ hx; apply Finset.sum_eq_zero; intro m' _; simp [Ne.symm hx]
            · intro h; exact (h (Finset.mem_univ a)).elim
          · simp [hdc]
        · rintro ⟨x, ⟨e, t⟩⟩ _ hne
          by_cases hx : x = a'
          · subst hx; have hm : (e, t) ≠ (d, s) := fun hm => hne (by rw [hm]); simp [hm]
          · simp [hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hRHS_col : (gt * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c)) (a, m) (a', (d, s)) =
          if d = c then gt (a, m) (a', (c, s)) else 0 := by
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, orderProj, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single (a', (d, s))]
        · by_cases hdc : d = c <;> simp [hdc]
        · rintro ⟨x, ⟨e, t⟩⟩ _ hne
          by_cases hx : x = a'
          · subst hx; have hm : (e, t) ≠ (d, s) := fun hm => hne (by rw [hm]); simp [hm]
          · simp [hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hLHS_col, hRHS_col]
      by_cases hdc : d = c
      · rw [hdc]; simp only [ite_true]
        have hExpand : ∀ m' : Qubit × B, gt (a, m') (a', (c, s)) =
            star (w' 0 c a') * (f 0 c a * K 0 c m' s) + star (w' 1 c a') * (f 1 c a * K 1 c m' s) := by
          intro m'
          trans (∑ x : Qubit, gt (a, m') (x, (c, s)) * (1 : CMatrix Qubit Qubit) x a')
          · rw [Finset.sum_eq_single a']; simp; intro x _ hx; simp [hx]; intro h; exact (h (Finset.mem_univ a')).elim
          · rw [← hvw_id c]
            simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, mul_add, Finset.sum_add_distrib]
            rw [← hgt_act 0 c a m' s, ← hgt_act 1 c a m' s]
            congr 1 <;> (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring)
        simp_rw [hExpand, mul_add, Finset.sum_add_distrib]
        have hRK : ∀ i : Qubit, ∑ m' : Qubit × B, R c m m' * (star (w' i c a') * (f i c a * K i c m' s)) =
            star (w' i c a') * (f i c a * K i c m s) := by
          intro i
          have hKfix : R c * K i c = K i c := by
            rw [← hRQ i c]; dsimp only [Qm]; rw [Matrix.mul_assoc, hK_iso i c, Matrix.mul_one]
          have hE := congrFun (congrFun hKfix m) s
          simp only [Matrix.mul_apply] at hE
          trans (star (w' i c a') * f i c a * ∑ m' : Qubit × B, R c m m' * K i c m' s)
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m' _ => by ring
          · rw [hE]; ring
        rw [hRK 0, hRK 1]
      · simp [hdc]
    let P1 := (1 : CMatrix Qubit Qubit) ⊗ₖ R c
    let P2 := gt * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * gtᴴ
    have hP1P2 : P1 * P2 = P2 := by
      calc P1 * P2 = (P1 * gt * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c)) * gtᴴ := by
            dsimp only [P1, P2]; simp only [Matrix.mul_assoc]
        _ = P2 := by dsimp only [P1, P2]; rw [hFix]
    have hP2H : P2ᴴ = P2 := by
      dsimp only [P2]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        Matrix.conjTranspose_conjTranspose, (orderProj_herm c).eq, Matrix.mul_assoc]
    have hP1H : P1ᴴ = P1 := by
      dsimp only [P1]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (hQm_props 0 c).1.eq]
    have hP2P1 : P2 * P1 = P2 := by
      have h := congrArg Matrix.conjTranspose hP1P2
      rw [Matrix.conjTranspose_mul, hP1H, hP2H] at h; exact h
    have hP1_2 : P1 * P1 = P1 := by
      dsimp only [P1]; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, (hQm_props 0 c).2.1]
    have hP2_2 : P2 * P2 = P2 := by
      dsimp only [P2]
      calc gt * (1 ⊗ₖ orderProj c) * gtᴴ * (gt * (1 ⊗ₖ orderProj c) * gtᴴ)
          = gt * ((1 ⊗ₖ orderProj c) * (gtᴴ * gt) * (1 ⊗ₖ orderProj c)) * gtᴴ := by simp only [Matrix.mul_assoc]
        _ = gt * (1 ⊗ₖ orderProj c) * gtᴴ := by
            rw [hgtU.1, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, orderProj_mul, if_pos rfl]
    have hDiff0 : P1 - P2 = 0 := by
      apply eq_zero_of_trace_conjTranspose_mul_eq_zero
      rw [Matrix.conjTranspose_sub, hP1H, hP2H, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        hP1_2, hP2_2, hP1P2, hP2P1]
      have hAlg : P1 - P2 - (P2 - P2) = P1 - P2 := by abel
      rw [hAlg, Matrix.trace_sub]
      have hTr1 : Matrix.trace P1 = 2 * (Fintype.card B : ℂ) := by
        dsimp only [P1]; rw [trace_kronecker_eq, show Matrix.trace (1 : CMatrix Qubit Qubit) = 2 by simp [Matrix.trace],
          (hQm_props 0 c).2.2]
      have hTr2 : Matrix.trace P2 = 2 * (Fintype.card B : ℂ) := by
        dsimp only [P2]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hgtU.1, Matrix.one_mul,
          trace_kronecker_eq, show Matrix.trace (1 : CMatrix Qubit Qubit) = 2 by simp [Matrix.trace], trace_orderProj_self]
      rw [hTr1, hTr2, sub_self]
    exact (sub_eq_zero.mp hDiff0).symm
  refine ⟨⟨R, fun c => (hQm_props 0 c).1, fun c => (hQm_props 0 c).2.1, hK_sum 0, (hQm_props 0 0).2.2, ?_⟩, ?_⟩
  · intro c
    rw [Matrix.conjTranspose_mul]
    calc localLiftA g * localCircuit pre * (1 ⊗ₖ orderProj c) * ((localCircuit pre)ᴴ * (localLiftA g)ᴴ)
        = localLiftA g * (localCircuit pre * (1 ⊗ₖ orderProj c) * (localCircuit pre)ᴴ) * (localLiftA g)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = localLiftA g * (1 ⊗ₖ (E * orderProj c * Eᴴ)) * (localLiftA g)ᴴ := by rw [hPre_trans c]
      _ = localLiftA (gt * (1 ⊗ₖ orderProj c) * gtᴴ) := by
            have hLiftQ : (1 : CMatrix Path Path) ⊗ₖ (E * orderProj c * Eᴴ) =
                localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ (E * orderProj c * Eᴴ)) := by
              ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
              simp only [localLiftA_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
              by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
            rw [hLiftQ, localLiftA_conjTranspose, localLiftA_mul, localLiftA_mul]; congr 1
            rw [hgt_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
            calc g * (1 ⊗ₖ (E * orderProj c * Eᴴ)) * gᴴ
                = g * ((1 ⊗ₖ E) * (1 ⊗ₖ orderProj c) * (1 ⊗ₖ Eᴴ)) * gᴴ := by
                    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
              _ = g * (1 ⊗ₖ E) * (1 ⊗ₖ orderProj c) * ((1 ⊗ₖ Eᴴ) * gᴴ) := by simp only [Matrix.mul_assoc]
      _ = (1 : CMatrix Path Path) ⊗ₖ R c := by
            rw [hgt_trans c]
            ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
            simp only [localLiftA_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
            by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
  · intro hNil; subst hNil
    have hQpre_id : ∀ c : Qubit, E * orderProj (B := B) c * Eᴴ = orderProj (B := B) c := fun c => by
      have h := hPre_trans c
      simp only [localCircuit, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at h
      ext m1 m2
      simpa [Matrix.kroneckerMap_apply] using (congrFun (congrFun h ((0, 0), m1)) ((0, 0), m2)).symm
    have hE_comm0 : E * orderProj (B := B) 0 = orderProj (B := B) 0 * E := by
      calc E * orderProj 0 = (E * orderProj 0 * Eᴴ) * E := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hEU.1, Matrix.mul_one]
        _ = orderProj 0 * E := by rw [hQpre_id 0]
    let E0 : CMatrix B B := fun s1 s2 => E (0, s1) (0, s2)
    have hE0_off : ∀ s1 s2 : B, E (1, s1) (0, s2) = 0 := fun s1 s2 => by
      have h := congrFun (congrFun hE_comm0 (1, s1)) (0, s2)
      have hL : (E * orderProj (B := B) 0) (1, s1) (0, s2) = E (1, s1) (0, s2) := by
        simp only [Matrix.mul_apply, orderProj, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single (0, s2)]; simp; intro x _ hx; simp [hx]; intro h'; exact (h' (Finset.mem_univ _)).elim
      have hR : (orderProj (B := B) 0 * E) (1, s1) (0, s2) = 0 := by
        simp only [Matrix.mul_apply, orderProj, Matrix.diagonal_apply]
        apply Finset.sum_eq_zero; intro x _; simp
      rw [hL, hR] at h; exact h
    have hE0_unit : E0ᴴ * E0 = 1 ∧ E0 * E0ᴴ = 1 := by
      have h1 : E0ᴴ * E0 = 1 := by
        ext s1 s2
        have h := congrFun (congrFun hEU.1 (0, s1)) (0, s2)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type] at h ⊢
        rw [Fin.sum_univ_two] at h
        have h0 : ∑ x : B, star (E (1, x) (0, s1)) * E (1, x) (0, s2) = 0 := by
          apply Finset.sum_eq_zero; intro x _; rw [hE0_off x s1, star_zero, zero_mul]
        rw [h0, add_zero] at h
        simpa [E0] using h
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
    have hg_trans : ∀ c, g * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * gᴴ =
        (1 : CMatrix Qubit Qubit) ⊗ₖ R c := fun c => by
      rw [← hgt_trans c, hgt_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      calc g * (1 ⊗ₖ orderProj c) * gᴴ = g * (1 ⊗ₖ (E * orderProj c * Eᴴ)) * gᴴ := by rw [hQpre_id c]
        _ = g * ((1 ⊗ₖ E) * (1 ⊗ₖ orderProj c) * (1 ⊗ₖ Eᴴ)) * gᴴ := by
              rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
        _ = _ := by simp only [Matrix.mul_assoc]
    have hf_not_col : ∀ α : ℂ, f 0 0 ≠ α • f 1 0 := by
      intro α hα
      let fp : Qubit → ℂ := fun a => if a = 0 then -star (f 1 0 1) else star (f 1 0 0)
      have hfp_norm : star fp ⬝ᵥ fp = 1 := by
        have h1 := hf_norm 1 0
        simp only [fp, dotProduct, Pi.star_apply, Fin.sum_univ_two, ite_true,
          show (1 : Qubit) ≠ 0 by decide, ite_false, star_neg, star_star, neg_mul, mul_neg, neg_neg] at h1 ⊢
        linear_combination h1
      have hfp_orth1 : star fp ⬝ᵥ f 1 0 = 0 := by
        simp only [fp, dotProduct, Pi.star_apply, Fin.sum_univ_two, ite_true,
          show (1 : Qubit) ≠ 0 by decide, ite_false, star_neg, star_star]; ring
      have hfp_orth0 : star fp ⬝ᵥ f 0 0 = 0 := by
        rw [hα, dotProduct_smul, hfp_orth1, smul_zero]
      have hKill : (Matrix.vecMulVec fp (star fp) ⊗ₖ R 0) * gt * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) 0) = 0 := by
        ext ⟨a, m⟩ ⟨a', ⟨d, s⟩⟩
        simp only [Matrix.zero_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          orderProj, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single (a', (d, s))]
        · by_cases hd : d = 0
          · subst hd; simp only [ite_true, mul_one]
            have hExpand : ∀ (x : Qubit) (m' : Qubit × B), gt (x, m') (a', (0, s)) =
                star (w' 0 0 a') * (f 0 0 x * K 0 0 m' s) + star (w' 1 0 a') * (f 1 0 x * K 1 0 m' s) := by
              intro x m'
              trans (∑ y : Qubit, gt (x, m') (y, (0, s)) * (1 : CMatrix Qubit Qubit) y a')
              · rw [Finset.sum_eq_single a']; simp; intro y _ hy; simp [hy]; intro h'; exact (h' (Finset.mem_univ a')).elim
              · rw [← hvw_id 0]
                simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, mul_add, Finset.sum_add_distrib]
                rw [← hgt_act 0 0 x m' s, ← hgt_act 1 0 x m' s]
                congr 1 <;> (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring)
            rw [Fintype.sum_prod_type]
            simp_rw [hExpand, Matrix.vecMulVec_apply, Pi.star_apply, mul_add, Finset.sum_add_distrib]
            have hZ : ∀ i : Qubit, ∑ x : Qubit, ∑ m' : Qubit × B,
                fp a * star (fp x) * R 0 m m' * (star (w' i 0 a') * (f i 0 x * K i 0 m' s)) = 0 := by
              intro i
              rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro m' _
              trans ((star fp ⬝ᵥ f i 0) * (fp a * R 0 m m' * star (w' i 0 a') * K i 0 m' s))
              · simp only [dotProduct, Pi.star_apply, Finset.sum_mul]
                refine Finset.sum_congr rfl fun x _ => by ring
              · rcases qubit_eq_0_or_1 i with rfl | rfl
                · rw [hfp_orth0, zero_mul]
                · rw [hfp_orth1, zero_mul]
            rw [hZ 0, hZ 1, add_zero]
          · simp [hd]
        · rintro ⟨x, ⟨e, t⟩⟩ _ hne
          by_cases hx : x = a'
          · subst hx; have hm : (e, t) ≠ (d, s) := fun hm => hne (by rw [hm]); simp [hm]
          · simp [hx]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      have hZeroProd : Matrix.vecMulVec fp (star fp) ⊗ₖ R 0 = 0 := by
        calc Matrix.vecMulVec fp (star fp) ⊗ₖ R 0
            = (Matrix.vecMulVec fp (star fp) ⊗ₖ R 0) * ((1 : CMatrix Qubit Qubit) ⊗ₖ R 0) := by
                rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, (hQm_props 0 0).2.1]
          _ = (Matrix.vecMulVec fp (star fp) ⊗ₖ R 0) * (gt * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) 0) * gtᴴ) := by
                rw [hgt_trans 0]
          _ = ((Matrix.vecMulVec fp (star fp) ⊗ₖ R 0) * gt * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) 0)) * gtᴴ := by
                simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hKill, Matrix.zero_mul]
      have hTr := congrArg Matrix.trace hZeroProd
      rw [Matrix.trace_zero, trace_kronecker_eq, trace_vecMulVec_self, hfp_norm, one_mul, (hQm_props 0 0).2.2] at hTr
      exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hTr
    let K' : Qubit → CMatrix (Qubit × B) B := fun i => K i 0 * E0ᴴ
    refine ⟨R, fun i => v i 0, fun i => f i 0, K', fun c => hQm_props 0 c, hg_trans,
      fun i => hf_norm i 0, hf_not_col, ?_, ?_⟩
    · intro i; dsimp only [K']; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc E0 * (K i 0)ᴴ * (K i 0 * E0ᴴ) = E0 * ((K i 0)ᴴ * K i 0) * E0ᴴ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hK_iso i 0, Matrix.mul_one, hE0_unit.2]
    · intro i a m s
      have h1 : ∀ t : B, ∑ a' : Qubit, ∑ s' : B, g (a, m) (a', ((0 : Qubit), s')) * E0 s' t * v i 0 a' =
          f i 0 a * K i 0 m t := by
        intro t
        rw [← hgt_act i 0 a m t, hgt_def]
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_mul, Fintype.sum_prod_type, Finset.sum_eq_single a']
        · simp only [ite_true, one_mul, Fintype.sum_prod_type, Fin.sum_univ_two]
          have h10 : ∑ s' : B, g (a, m) (a', (1, s')) * E (1, s') (0, t) * v i 0 a' = 0 := by
            apply Finset.sum_eq_zero; intro s' _; rw [hE0_off s' t, mul_zero, zero_mul]
          rw [h10, add_zero]
        · intro x _ hx; apply Finset.sum_eq_zero; intro m' _; simp [hx]
        · intro h'; exact (h' (Finset.mem_univ a')).elim
      have hSum := Finset.sum_congr (s₁ := Finset.univ) rfl fun t (_ : t ∈ Finset.univ) =>
        congrArg (· * E0ᴴ t s) (h1 t)
      have hRHS : ∑ t : B, f i 0 a * K i 0 m t * E0ᴴ t s = f i 0 a * K' i m s := by
        simp only [K', Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      have hLHS : ∑ t : B, (∑ a' : Qubit, ∑ s' : B, g (a, m) (a', (0, s')) * E0 s' t * v i 0 a') * E0ᴴ t s =
          ∑ a' : Qubit, g (a, m) (a', (0, s)) * v i 0 a' := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_comm]
        trans (∑ s' : B, g (a, m) (a', (0, s')) * v i 0 a' * (E0 * E0ᴴ) s' s)
        · refine Finset.sum_congr rfl fun s' _ => ?_
          simp only [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
        · rw [hE0_unit.2, Finset.sum_eq_single s]
          · simp
          · intro s' _ hs'; simp [hs']
          · intro h'; exact (h' (Finset.mem_univ s)).elim
      rw [← hLHS, ← hRHS]; exact hSum

private theorem first_dep_subcaseB1 {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (E : CMatrix (Qubit × B) (Qubit × B))
    (gt : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hgt_def : gt = g * ((1 : CMatrix Qubit Qubit) ⊗ₖ E))
    (hgtU : gtᴴ * gt = 1 ∧ gt * gtᴴ = 1)
    (v w' : Qubit → Qubit → Qubit → ℂ)
    (hvw_id : ∀ c : Qubit, Matrix.vecMulVec (v 0 c) (star (w' 0 c)) + Matrix.vecMulVec (v 1 c) (star (w' 1 c)) = 1)
    (f : Qubit → Qubit → Qubit → ℂ) (K : Qubit → Qubit → CMatrix (Qubit × B) B)
    (hf_norm : ∀ i c, star (f i c) ⬝ᵥ f i c = 1)
    (hgt_act : ∀ (i c a : Qubit) (m : Qubit × B) (s : B),
      ∑ a' : Qubit, gt (a, m) (a', (c, s)) * v i c a' = f i c a * K i c m s)
    (hf00_11 : star (f 0 0) ⬝ᵥ f 1 1 = 0)
    (hf10_01 : star (f 1 0) ⬝ᵥ f 0 1 = 0)
    (α : ℂ) (hα : f 0 0 = α • f 1 0) :
    ∃ h : Qubit → Qubit → ℂ,
      (∀ c d, star (h c) ⬝ᵥ h d = if c = d then 1 else 0) ∧
      (∀ c, g * ((1 : CMatrix Qubit Qubit) ⊗ₖ (E * orderProj (B := B) c * Eᴴ)) * gᴴ =
        Matrix.vecMulVec (h c) (star (h c)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) := by
  have hα_ne : α ≠ 0 := by
    intro h0; subst h0; rw [zero_smul] at hα
    have h1 := hf_norm 0 0; rw [hα] at h1; simp [dotProduct] at h1
  have hf10_11 : star (f 1 0) ⬝ᵥ f 1 1 = 0 := by
    have hS : star (α • f 1 0) = star α • star (f 1 0) := by ext a; simp
    rw [hα, hS, smul_dotProduct, smul_eq_mul] at hf00_11
    exact (mul_eq_zero.mp hf00_11).resolve_left (star_ne_zero.mpr hα_ne)
  let h : Qubit → Qubit → ℂ := fun c => if c = 0 then f 1 0 else f 0 1
  have hh_orth : ∀ c d : Qubit, star (h c) ⬝ᵥ h d = if c = d then 1 else 0 := by
    intro c d; rcases qubit_eq_0_or_1 c with rfl | rfl <;> rcases qubit_eq_0_or_1 d with rfl | rfl
    · simpa [h] using hf_norm 1 0
    · simpa [h] using hf10_01
    · have hAdj : star (f 0 1) ⬝ᵥ f 1 0 = star (star (f 1 0) ⬝ᵥ f 0 1) := by
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun a _ => mul_comm _ _
      simp [h, hAdj, hf10_01]
    · simpa [h] using hf_norm 0 1
  have hh_fix : ∀ (i c : Qubit), (Matrix.vecMulVec (h c) (star (h c))).mulVec (f i c) = f i c := by
    intro i c
    have hH_sum : Matrix.vecMulVec (h 0) (star (h 0)) + Matrix.vecMulVec (h 1) (star (h 1)) = 1 :=
      dual_basis_sum_eq_one h h hh_orth
    have hDecomp : ∀ y : Qubit → ℂ, (star (h 0) ⬝ᵥ y) • h 0 + (star (h 1) ⬝ᵥ y) • h 1 = y := fun y => by
      rw [← vecMulVec_mulVec_eq (h 0) (h 0) y, ← vecMulVec_mulVec_eq (h 1) (h 1) y, ← Matrix.add_mulVec, hH_sum, Matrix.one_mulVec]
    rcases qubit_eq_0_or_1 c with rfl | rfl <;> rcases qubit_eq_0_or_1 i with rfl | rfl
    · have h01 : star (h 1) ⬝ᵥ f 0 0 = 0 := by
        rw [hα, dotProduct_smul, show star (h 1) ⬝ᵥ f 1 0 = 0 from by simpa [h] using hh_orth 1 0, smul_zero]
      have hd := hDecomp (f 0 0); rw [h01, zero_smul, add_zero] at hd; rw [vecMulVec_mulVec_eq, hd]
    · have h01 : star (h 1) ⬝ᵥ f 1 0 = 0 := by simpa [h] using hh_orth 1 0
      have hd := hDecomp (f 1 0); rw [h01, zero_smul, add_zero] at hd; rw [vecMulVec_mulVec_eq, hd]
    · have h10 : star (h 0) ⬝ᵥ f 0 1 = 0 := by simpa [h] using hf10_01
      have hd := hDecomp (f 0 1); rw [h10, zero_smul, zero_add] at hd; rw [vecMulVec_mulVec_eq, hd]
    · have h10 : star (h 0) ⬝ᵥ f 1 1 = 0 := by simpa [h] using hf10_11
      have hd := hDecomp (f 1 1); rw [h10, zero_smul, zero_add] at hd; rw [vecMulVec_mulVec_eq, hd]
  have hgt_comp : ∀ c : Qubit,
      gt * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * gtᴴ =
        Matrix.vecMulVec (h c) (star (h c)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)) := by
    intro c
    have hFix : (Matrix.vecMulVec (h c) (star (h c)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) *
        gt * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) =
        gt * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) := by
      ext ⟨a, m⟩ ⟨a', ⟨d, s⟩⟩
      have hLHS_col : ((Matrix.vecMulVec (h c) (star (h c)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) *
          gt * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c)) (a, m) (a', (d, s)) =
          if d = c then ∑ x : Qubit, Matrix.vecMulVec (h c) (star (h c)) a x * gt (x, m) (a', (c, s)) else 0 := by
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, orderProj, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single (a', (d, s))]
        · by_cases hdc : d = c
          · rw [hdc]; simp only [ite_true, mul_one]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single m]; simp; intro m' _ hm'; simp [Ne.symm hm']
            intro h'; exact (h' (Finset.mem_univ m)).elim
          · simp [hdc]
        · rintro ⟨x, ⟨e, t⟩⟩ _ hne
          by_cases hx : x = a'
          · subst hx; have hm : (e, t) ≠ (d, s) := fun hm => hne (by rw [hm]); simp [hm]
          · simp [hx]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      have hRHS_col : (gt * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c)) (a, m) (a', (d, s)) =
          if d = c then gt (a, m) (a', (c, s)) else 0 := by
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, orderProj, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single (a', (d, s))]
        · by_cases hdc : d = c <;> simp [hdc]
        · rintro ⟨x, ⟨e, t⟩⟩ _ hne
          by_cases hx : x = a'
          · subst hx; have hm : (e, t) ≠ (d, s) := fun hm => hne (by rw [hm]); simp [hm]
          · simp [hx]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      rw [hLHS_col, hRHS_col]
      by_cases hdc : d = c
      · rw [hdc]; simp only [ite_true]
        have hExpand : ∀ x : Qubit, gt (x, m) (a', (c, s)) =
            star (w' 0 c a') * (f 0 c x * K 0 c m s) + star (w' 1 c a') * (f 1 c x * K 1 c m s) := by
          intro x
          trans (∑ y : Qubit, gt (x, m) (y, (c, s)) * (1 : CMatrix Qubit Qubit) y a')
          · rw [Finset.sum_eq_single a']; simp; intro y _ hy; simp [hy]; intro h'; exact (h' (Finset.mem_univ a')).elim
          · rw [← hvw_id c]
            simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, mul_add, Finset.sum_add_distrib]
            rw [← hgt_act 0 c x m s, ← hgt_act 1 c x m s]
            congr 1 <;> (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring)
        simp_rw [hExpand, mul_add, Finset.sum_add_distrib]
        have hHF : ∀ i : Qubit, ∑ x : Qubit, Matrix.vecMulVec (h c) (star (h c)) a x *
            (star (w' i c a') * (f i c x * K i c m s)) =
            star (w' i c a') * (f i c a * K i c m s) := by
          intro i
          have hE := congrFun (hh_fix i c) a
          simp only [Matrix.mulVec, dotProduct] at hE
          trans (star (w' i c a') * K i c m s * ∑ x : Qubit, Matrix.vecMulVec (h c) (star (h c)) a x * f i c x)
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
          · rw [hE]; ring
        rw [hHF 0, hHF 1]
      · simp [hdc]
    let P1 := Matrix.vecMulVec (h c) (star (h c)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))
    let P2 := gt * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * gtᴴ
    have hP1P2 : P1 * P2 = P2 := by
      calc P1 * P2 = (P1 * gt * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c)) * gtᴴ := by
            dsimp only [P1, P2]; simp only [Matrix.mul_assoc]
        _ = P2 := by dsimp only [P1, P2]; rw [hFix]
    have hP1H : P1ᴴ = P1 := by
      dsimp only [P1]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]; congr 1
      ext x y; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    have hP2H : P2ᴴ = P2 := by
      dsimp only [P2]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        Matrix.conjTranspose_conjTranspose, (orderProj_herm c).eq, Matrix.mul_assoc]
    have hP2P1 : P2 * P1 = P2 := by
      have h1 := congrArg Matrix.conjTranspose hP1P2
      rw [Matrix.conjTranspose_mul, hP1H, hP2H] at h1; exact h1
    have hP1_2 : P1 * P1 = P1 := by
      dsimp only [P1]; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]; congr 1
      ext x y
      have h1 : (Matrix.vecMulVec (h c) (star (h c)) * Matrix.vecMulVec (h c) (star (h c))) x y =
          (star (h c) ⬝ᵥ h c) * (h c x * star (h c y)) := by
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, hh_orth c c, if_pos rfl, one_mul]; rfl
    have hP2_2 : P2 * P2 = P2 := by
      dsimp only [P2]
      calc gt * (1 ⊗ₖ orderProj c) * gtᴴ * (gt * (1 ⊗ₖ orderProj c) * gtᴴ)
          = gt * ((1 ⊗ₖ orderProj c) * (gtᴴ * gt) * (1 ⊗ₖ orderProj c)) * gtᴴ := by simp only [Matrix.mul_assoc]
        _ = gt * (1 ⊗ₖ orderProj c) * gtᴴ := by
            rw [hgtU.1, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, orderProj_mul, if_pos rfl]
    have hDiff0 : P1 - P2 = 0 := by
      apply eq_zero_of_trace_conjTranspose_mul_eq_zero
      rw [Matrix.conjTranspose_sub, hP1H, hP2H, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        hP1_2, hP2_2, hP1P2, hP2P1]
      have hAlg : P1 - P2 - (P2 - P2) = P1 - P2 := by abel
      rw [hAlg, Matrix.trace_sub]
      have hTr1 : Matrix.trace P1 = 2 * (Fintype.card B : ℂ) := by
        dsimp only [P1]; rw [trace_kronecker_eq, trace_vecMulVec_self, hh_orth c c, if_pos rfl, one_mul,
          show Matrix.trace (1 : CMatrix (Qubit × B) (Qubit × B)) = 2 * (Fintype.card B : ℂ) by
            simp [Matrix.trace, Fintype.card_prod]]
      have hTr2 : Matrix.trace P2 = 2 * (Fintype.card B : ℂ) := by
        dsimp only [P2]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hgtU.1, Matrix.one_mul,
          trace_kronecker_eq, show Matrix.trace (1 : CMatrix Qubit Qubit) = 2 by simp [Matrix.trace], trace_orderProj_self]
      rw [hTr1, hTr2, sub_self]
    exact (sub_eq_zero.mp hDiff0).symm
  refine ⟨h, hh_orth, fun c => ?_⟩
  rw [← hgt_comp c, hgt_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  calc g * (1 ⊗ₖ (E * orderProj c * Eᴴ)) * gᴴ
      = g * ((1 ⊗ₖ E) * (1 ⊗ₖ orderProj c) * (1 ⊗ₖ Eᴴ)) * gᴴ := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
    _ = _ := by simp only [Matrix.mul_assoc]

private theorem cnot_killer_mid_eq {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (u w : Qubit → Qubit → ℂ)
    (hwu : ∀ i j, star (w i) ⬝ᵥ u j = if i = j then 1 else 0)
    (EB : CMatrix Qubit Qubit) (hEBU : EBᴴ * EB = 1 ∧ EB * EBᴴ = 1)
    (FA FB : Qubit → CMatrix Qubit Qubit)
    (W_bus : Qubit → Qubit → Qubit → CMatrix B B)
    (ωD : CMatrix Path Path) (Y : CMatrix B B) :
    let v : Qubit → Qubit → Qubit → ℂ := fun i c => (FA c).mulVec (u i)
    let ωB : Qubit → Qubit → CMatrix Qubit Qubit := fun j1 j2 =>
      blockA (((1 : CMatrix Qubit Qubit) ⊗ₖ EBᴴ) * ωD * ((1 : CMatrix Qubit Qubit) ⊗ₖ EB)) j1 j2
    let β : Qubit → Qubit → Qubit → Qubit → ℂ := fun i1 i2 j1 j2 =>
      star (w i1) ⬝ᵥ (ωB j1 j2).mulVec (w i2)
    let W0 : CMatrix (Whole B) (Whole B) :=
      ∑ i : Qubit, ∑ j : Qubit, ((FA 0 * Matrix.vecMulVec (u i) (star (w i))) ⊗ₖ (FB 0 * diagProj2 j * EBᴴ)) ⊗ₖ W_bus 0 i j
    let W1 : CMatrix (Whole B) (Whole B) :=
      ∑ i : Qubit, ∑ j : Qubit, ((FA 1 * Matrix.vecMulVec (u i) (star (w i))) ⊗ₖ (FB 1 * diagProj2 j * EBᴴ)) ⊗ₖ W_bus 1 i j
    W0 * (ωD ⊗ₖ Y) * W1ᴴ =
      ∑ k1 : Qubit, ∑ k2 : Qubit, ∑ i1 : Qubit, ∑ i2 : Qubit,
        β i1 i2 k1 k2 •
          ((Matrix.vecMulVec (v i1 0) (star (v i2 1)) ⊗ₖ (FB 0 * Matrix.single k1 k2 (1 : ℂ) * (FB 1)ᴴ)) ⊗ₖ
            (W_bus 0 i1 k1 * Y * (W_bus 1 i2 k2)ᴴ)) := by
  intro v ωB β W0 W1
  have hUW := dual_basis_sum_eq_one u w hwu
  have hωB_exp : ∀ k1 k2 : Qubit,
      ωB k1 k2 = ∑ i1 : Qubit, ∑ i2 : Qubit, β i1 i2 k1 k2 • Matrix.vecMulVec (u i1) (star (u i2)) := by
    intro k1 k2
    calc ωB k1 k2 = (Matrix.vecMulVec (u 0) (star (w 0)) + Matrix.vecMulVec (u 1) (star (w 1))) * ωB k1 k2 *
          (Matrix.vecMulVec (u 0) (star (w 0)) + Matrix.vecMulVec (u 1) (star (w 1)))ᴴ := by
            rw [hUW, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      _ = ∑ i1 : Qubit, ∑ i2 : Qubit, β i1 i2 k1 k2 • Matrix.vecMulVec (u i1) (star (u i2)) := by
            ext a1 a2
            simp only [β, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.sum_apply,
              Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec, dotProduct,
              smul_eq_mul, star_add, star_mul', star_star, Fin.sum_univ_two]
            ring
  have hωD_decomp : ωD = ∑ k1 : Qubit, ∑ k2 : Qubit, ∑ i1 : Qubit, ∑ i2 : Qubit,
      β i1 i2 k1 k2 • (Matrix.vecMulVec (u i1) (star (u i2)) ⊗ₖ (EB * Matrix.single k1 k2 (1 : ℂ) * EBᴴ)) := by
    have h1 : ((1 : CMatrix Qubit Qubit) ⊗ₖ EBᴴ) * ωD * ((1 : CMatrix Qubit Qubit) ⊗ₖ EB) =
        ∑ k1 : Qubit, ∑ k2 : Qubit, ωB k1 k2 ⊗ₖ Matrix.single k1 k2 (1 : ℂ) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [ωB, blockA, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single b1]
      · rw [Finset.sum_eq_single b2]; simp; intro d _ hd; simp [hd]; intro h'; exact (h' (Finset.mem_univ b2)).elim
      · intro d _ hd; apply Finset.sum_eq_zero; intro d2 _; simp [hd]
      · intro h'; exact (h' (Finset.mem_univ b1)).elim
    calc ωD = ((1 : CMatrix Qubit Qubit) ⊗ₖ EB) *
          (((1 : CMatrix Qubit Qubit) ⊗ₖ EBᴴ) * ωD * ((1 : CMatrix Qubit Qubit) ⊗ₖ EB)) *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ EBᴴ) := by
            have hL : ((1 : CMatrix Qubit Qubit) ⊗ₖ EB) * ((1 : CMatrix Qubit Qubit) ⊗ₖ EBᴴ) = 1 := by
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hEBU.2, Matrix.one_kronecker_one]
            calc ωD = 1 * ωD * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
              _ = (((1 ⊗ₖ EB) * (1 ⊗ₖ EBᴴ)) * ωD) * ((1 ⊗ₖ EB) * (1 ⊗ₖ EBᴴ)) := by rw [hL]
              _ = _ := by simp only [Matrix.mul_assoc]
      _ = ((1 : CMatrix Qubit Qubit) ⊗ₖ EB) *
          (∑ k1 : Qubit, ∑ k2 : Qubit, ωB k1 k2 ⊗ₖ Matrix.single k1 k2 (1 : ℂ)) *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ EBᴴ) := by rw [h1]
      _ = ∑ k1 : Qubit, ∑ k2 : Qubit, ∑ i1 : Qubit, ∑ i2 : Qubit,
            β i1 i2 k1 k2 • (Matrix.vecMulVec (u i1) (star (u i2)) ⊗ₖ (EB * Matrix.single k1 k2 (1 : ℂ) * EBᴴ)) := by
            simp_rw [Matrix.mul_sum, Matrix.sum_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
              hωB_exp, kronecker_sum_left, Matrix.smul_kronecker]
  have hVM_left : ∀ il i1 i2 : Qubit,
      Matrix.vecMulVec (u il) (star (w il)) * Matrix.vecMulVec (u i1) (star (u i2)) =
        if il = i1 then Matrix.vecMulVec (u i1) (star (u i2)) else 0 := by
    intro il i1 i2; ext x y
    have hEq : (Matrix.vecMulVec (u il) (star (w il)) * Matrix.vecMulVec (u i1) (star (u i2))) x y =
        (star (w il) ⬝ᵥ u i1) * (u il x * star (u i2 y)) := by
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hEq, hwu il i1]
    by_cases h : il = i1
    · subst h; simp [Matrix.vecMulVec_apply]
    · simp [h]
  have hVM_right : ∀ i1 i2 ir : Qubit,
      Matrix.vecMulVec (u i1) (star (u i2)) * (Matrix.vecMulVec (u ir) (star (w ir)))ᴴ =
        if ir = i2 then Matrix.vecMulVec (u i1) (star (u i2)) else 0 := by
    intro i1 i2 ir; ext x y
    have hEq : (Matrix.vecMulVec (u i1) (star (u i2)) * (Matrix.vecMulVec (u ir) (star (w ir)))ᴴ) x y =
        star (star (w ir) ⬝ᵥ u i2) * (u i1 x * star (u ir y)) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        dotProduct, star_sum, star_mul', star_star, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hEq, hwu ir i2]
    by_cases h : ir = i2
    · subst h; simp [Matrix.vecMulVec_apply]
    · simp [h]
  have hSingle_left : ∀ jl k1 k2 : Qubit,
      diagProj2 jl * Matrix.single k1 k2 (1 : ℂ) = if jl = k1 then Matrix.single k1 k2 (1 : ℂ) else 0 := by
    intro jl k1 k2; ext x y
    fin_cases jl <;> fin_cases k1 <;> fin_cases k2 <;> fin_cases x <;> fin_cases y <;>
      simp [diagProj2, Matrix.mul_apply]
  have hSingle_right : ∀ k1 k2 jr : Qubit,
      Matrix.single k1 k2 (1 : ℂ) * diagProj2 jr = if jr = k2 then Matrix.single k1 k2 (1 : ℂ) else 0 := by
    intro k1 k2 jr; ext x y
    fin_cases k1 <;> fin_cases k2 <;> fin_cases jr <;> fin_cases x <;> fin_cases y <;>
      simp [diagProj2, Matrix.mul_apply]
  rw [hωD_decomp]
  simp_rw [kronecker_sum_left, Matrix.smul_kronecker, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ =>
    Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun i2 _ => ?_
  congr 1
  have hLeft : W0 * ((Matrix.vecMulVec (u i1) (star (u i2)) ⊗ₖ (EB * Matrix.single k1 k2 (1 : ℂ) * EBᴴ)) ⊗ₖ Y) =
      ((FA 0 * Matrix.vecMulVec (u i1) (star (u i2))) ⊗ₖ (FB 0 * Matrix.single k1 k2 (1 : ℂ) * EBᴴ)) ⊗ₖ
        (W_bus 0 i1 k1 * Y) := by
    dsimp only [W0]; rw [Matrix.sum_mul, Finset.sum_eq_single i1]
    · rw [Matrix.sum_mul, Finset.sum_eq_single k1]
      · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        congr 1; congr 1
        · rw [Matrix.mul_assoc, hVM_left i1 i1 i2, if_pos rfl]
        · calc (FB 0 * diagProj2 k1 * EBᴴ) * (EB * Matrix.single k1 k2 1 * EBᴴ)
              = FB 0 * (diagProj2 k1 * (EBᴴ * EB) * Matrix.single k1 k2 1) * EBᴴ := by simp only [Matrix.mul_assoc]
            _ = FB 0 * Matrix.single k1 k2 1 * EBᴴ := by rw [hEBU.1, Matrix.mul_one, hSingle_left, if_pos rfl]
      · intro jl _ hjl
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        have h0 : (FB 0 * diagProj2 jl * EBᴴ) * (EB * Matrix.single k1 k2 (1 : ℂ) * EBᴴ) = 0 := by
          calc _ = FB 0 * (diagProj2 jl * (EBᴴ * EB) * Matrix.single k1 k2 1) * EBᴴ := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hEBU.1, Matrix.mul_one, hSingle_left, if_neg hjl, Matrix.mul_zero, Matrix.zero_mul]
        rw [h0, Matrix.kronecker_zero, Matrix.zero_kronecker]
      · intro h; exact (h (Finset.mem_univ k1)).elim
    · intro il _ hil
      rw [Matrix.sum_mul]; apply Finset.sum_eq_zero; intro jl _
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      have h0 : (FA 0 * Matrix.vecMulVec (u il) (star (w il))) * Matrix.vecMulVec (u i1) (star (u i2)) = 0 := by
        rw [Matrix.mul_assoc, hVM_left il i1 i2, if_neg hil, Matrix.mul_zero]
      rw [h0, Matrix.zero_kronecker, Matrix.zero_kronecker]
    · intro h; exact (h (Finset.mem_univ i1)).elim
  rw [hLeft]; dsimp only [W1]
  rw [Matrix.conjTranspose_sum, Matrix.mul_sum, Finset.sum_eq_single i2]
  · rw [Matrix.conjTranspose_sum, Matrix.mul_sum, Finset.sum_eq_single k2]
    · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      congr 1; congr 1
      · rw [Matrix.conjTranspose_mul, ← conj_vecMulVec_eq (FA 0) (FA 1) (u i1) (u i2)]
        calc FA 0 * Matrix.vecMulVec (u i1) (star (u i2)) * ((Matrix.vecMulVec (u i2) (star (w i2)))ᴴ * (FA 1)ᴴ)
            = FA 0 * (Matrix.vecMulVec (u i1) (star (u i2)) * (Matrix.vecMulVec (u i2) (star (w i2)))ᴴ) * (FA 1)ᴴ := by
                simp only [Matrix.mul_assoc]
          _ = FA 0 * Matrix.vecMulVec (u i1) (star (u i2)) * (FA 1)ᴴ := by rw [hVM_right i1 i2 i2, if_pos rfl]
      · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (diagProj2_herm k2).eq]
        calc FB 0 * Matrix.single k1 k2 1 * EBᴴ * (EB * (diagProj2 k2 * (FB 1)ᴴ))
            = FB 0 * (Matrix.single k1 k2 1 * (EBᴴ * EB) * diagProj2 k2) * (FB 1)ᴴ := by simp only [Matrix.mul_assoc]
          _ = FB 0 * Matrix.single k1 k2 1 * (FB 1)ᴴ := by rw [hEBU.1, Matrix.mul_one, hSingle_right, if_pos rfl]
    · intro jr _ hjr
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      have h0 : (FB 0 * Matrix.single k1 k2 (1 : ℂ) * EBᴴ) * (FB 1 * diagProj2 jr * EBᴴ)ᴴ = 0 := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (diagProj2_herm jr).eq]
        calc _ = FB 0 * (Matrix.single k1 k2 1 * (EBᴴ * EB) * diagProj2 jr) * (FB 1)ᴴ := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hEBU.1, Matrix.mul_one, hSingle_right, if_neg hjr, Matrix.mul_zero, Matrix.zero_mul]
      rw [h0, Matrix.kronecker_zero, Matrix.zero_kronecker]
    · intro h; exact (h (Finset.mem_univ k2)).elim
  · intro ir _ hir
    rw [Matrix.conjTranspose_sum, Matrix.mul_sum]; apply Finset.sum_eq_zero; intro jr _
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    have h0 : (FA 0 * Matrix.vecMulVec (u i1) (star (u i2))) * (FA 1 * Matrix.vecMulVec (u ir) (star (w ir)))ᴴ = 0 := by
      rw [Matrix.conjTranspose_mul]
      calc _ = FA 0 * (Matrix.vecMulVec (u i1) (star (u i2)) * (Matrix.vecMulVec (u ir) (star (w ir)))ᴴ) * (FA 1)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hVM_right i1 i2 ir, if_neg hir, Matrix.mul_zero, Matrix.zero_mul]
    rw [h0, Matrix.zero_kronecker, Matrix.zero_kronecker]
  · intro h; exact (h (Finset.mem_univ i2)).elim

private theorem first_dep_subcaseB2_cnot_killer {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B)
    (pre : List (LocalLetter B))
    (hMem : ∀ l ∈ pre, l.toMatrix ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hgG : localLiftA g ∈ ctx.G)
    (E : CMatrix (Qubit × B) (Qubit × B)) (hEU : Eᴴ * E = 1 ∧ E * Eᴴ = 1)
    (u w : Qubit → Qubit → ℂ)
    (hwu : ∀ i j, star (w i) ⬝ᵥ u j = if i = j then 1 else 0)
    (hu_span : ∀ i, InSpanA ctx.ω.matrix (Matrix.vecMulVec (u i) (star (u i))))
    (EB : CMatrix Qubit Qubit) (hEBU : EBᴴ * EB = 1 ∧ EB * EBᴴ = 1)
    (FA FB : Qubit → CMatrix Qubit Qubit)
    (hFBU : ∀ c, (FB c)ᴴ * FB c = 1 ∧ FB c * (FB c)ᴴ = 1)
    (W_bus : Qubit → Qubit → Qubit → CMatrix B B)
    (hWU : ∀ c i j, (W_bus c i j)ᴴ * W_bus c i j = 1 ∧ W_bus c i j * (W_bus c i j)ᴴ = 1)
    (hFrame : ∀ (p q : Path) (c1 c2 : Qubit) (s1 s2 : B),
      (((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * localCircuit pre) (p, (c1, s1)) (q, (c2, s2)) =
        if c1 = c2 then
          (∑ i : Qubit, ∑ j : Qubit,
            ((FA c1 * Matrix.vecMulVec (u i) (star (w i))) ⊗ₖ (FB c1 * diagProj2 j * EBᴴ)) ⊗ₖ W_bus c1 i j)
            (p, s1) (q, s2)
        else 0)
    (gt : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hgt_def : gt = g * ((1 : CMatrix Qubit Qubit) ⊗ₖ E))
    (f : Qubit → Qubit → Qubit → ℂ) (K : Qubit → Qubit → CMatrix (Qubit × B) B)
    (hf_norm : ∀ i c, star (f i c) ⬝ᵥ f i c = 1)
    (hK_orth : ∀ i, (K i 0)ᴴ * K i 1 = 0)
    (hgt_act : ∀ (i c a : Qubit) (m : Qubit × B) (s : B),
      ∑ a' : Qubit, gt (a, m) (a', (c, s)) * ((FA c).mulVec (u i)) a' = f i c a * K i c m s)
    (hK11_00_ne : (K 1 1)ᴴ * K 0 0 ≠ 0)
    (hK01_10_ne : (K 0 1)ᴴ * K 1 0 ≠ 0)
    (hCol : ∀ α : ℂ, f 0 0 ≠ α • f 1 0) :
    False := by
  let v : Qubit → Qubit → Qubit → ℂ := fun i c => (FA c).mulVec (u i)
  have hLinInd : ∀ c1 c2 : ℂ,
      c1 • Matrix.vecMulVec (f 0 0) (star (f 1 1)) +
      c2 • Matrix.vecMulVec (f 1 0) (star (f 0 1)) = 0 → c1 = 0 ∧ c2 = 0 := by
    intro c1 c2 h0
    have hAct := congrArg (fun M : CMatrix Qubit Qubit => M.mulVec (f 1 1)) h0
    dsimp only at hAct
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.zero_mulVec,
      vecMulVec_mulVec_eq, vecMulVec_mulVec_eq, hf_norm 1 1, one_smul, smul_smul] at hAct
    have hc1 : c1 = 0 := by
      by_contra hc1_ne
      have h1 : c1 • f 0 0 = (-(c2 * (star (f 0 1) ⬝ᵥ f 1 1))) • f 1 0 := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hAct
      apply hCol (c1⁻¹ * -(c2 * (star (f 0 1) ⬝ᵥ f 1 1)))
      calc f 0 0 = c1⁻¹ • (c1 • f 0 0) := by rw [smul_smul, inv_mul_cancel₀ hc1_ne, one_smul]
        _ = (c1⁻¹ * -(c2 * (star (f 0 1) ⬝ᵥ f 1 1))) • f 1 0 := by rw [h1, smul_smul]
    rw [hc1, zero_smul, zero_add] at h0
    have hc2 : c2 = 0 := by
      obtain ⟨a1, ha1⟩ := exists_nonzero_of_star_dot_self_eq_one (f 1 0) (hf_norm 1 0)
      obtain ⟨a2, ha2⟩ := exists_nonzero_of_star_dot_self_eq_one (f 0 1) (hf_norm 0 1)
      have hE := congrFun (congrFun h0 a1) a2
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, Matrix.zero_apply] at hE
      exact (mul_eq_zero.mp hE).resolve_right (mul_ne_zero ha1 (star_ne_zero.mpr ha2))
    exact ⟨hc1, hc2⟩
  have hPreMem : localCircuit pre ∈ ctx.G := by
    have hSub : ∀ ws : List (LocalLetter B), (∀ l ∈ ws, l.toMatrix ∈ ctx.G) → localCircuit ws ∈ ctx.G := by
      intro ws hws; induction ws with
      | nil => exact ctx.hG_one
      | cons l s ih => exact ctx.hG_mul _ (ih (fun x hx => hws x (List.mem_cons_of_mem l hx))) _ (hws l (List.mem_cons_self ..))
    exact hSub pre hMem
  let WD := localLiftA g * localCircuit pre * sharedTemporalOp (B := B) ctx.LA ctx.LB
  have hWD_mem : WD ∈ ctx.G := ctx.hG_mul _ (ctx.hG_mul _ hgG _ hPreMem) _ ctx.hD_mem
  let ωD : CMatrix Path Path := (ctx.LA 0 ⊗ₖ ctx.LB 0) * ctx.ω.matrix * (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ
  let ωB : Qubit → Qubit → CMatrix Qubit Qubit := fun j1 j2 =>
    blockA (((1 : CMatrix Qubit Qubit) ⊗ₖ EBᴴ) * ωD * ((1 : CMatrix Qubit Qubit) ⊗ₖ EB)) j1 j2
  let β : Qubit → Qubit → Qubit → Qubit → ℂ := fun i1 i2 j1 j2 =>
    star (w i1) ⬝ᵥ (ωB j1 j2).mulVec (w i2)
  have hGT_single : ∀ (i1 i2 : Qubit) (Z : CMatrix B B),
      partialTraceRight (gt * (Matrix.vecMulVec (v i1 0) (star (v i2 1)) ⊗ₖ
        (Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Z)) * gtᴴ) =
      Matrix.trace ((K i2 1)ᴴ * K i1 0 * Z) • Matrix.vecMulVec (f i1 0) (star (f i2 1)) := by
    intro i1 i2 Z; ext a1 a2
    simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.trace, Matrix.diag_apply]
    trans (∑ m : Qubit × B, ∑ s1 : B, ∑ s2 : B,
        (∑ a1' : Qubit, gt (a1, m) (a1', (0, s1)) * v i1 0 a1') * Z s1 s2 *
        star (∑ a2' : Qubit, gt (a2, m) (a2', (1, s2)) * v i2 1 a2'))
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Fintype.sum_prod_type]
      trans (∑ a2' : Qubit, ∑ s2 : B,
          (∑ a1' : Qubit, ∑ s1 : B, gt (a1, m) (a1', (0, s1)) * (v i1 0 a1' * star (v i2 1 a2') * Z s1 s2)) *
            star (gt (a2, m) (a2', (1, s2))))
      · refine Finset.sum_congr rfl fun a2' _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single 1]
        · refine Finset.sum_congr rfl fun s2 _ => ?_
          congr 1; rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a1' _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_eq_single 0]
          · refine Finset.sum_congr rfl fun s1 _ => by simp
          · intro d _ hd; apply Finset.sum_eq_zero; intro s1 _; simp [Ne.symm hd]
          · intro h'; exact (h' (Finset.mem_univ 0)).elim
        · intro d _ hd; apply Finset.sum_eq_zero; intro s2 _
          apply mul_eq_zero_of_left; apply Finset.sum_eq_zero; intro x _; simp [Ne.symm hd]
        · intro h'; exact (h' (Finset.mem_univ 1)).elim
      · simp_rw [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        trans (∑ a2' : Qubit, ∑ s2 : B, ∑ s1 : B, ∑ a1' : Qubit,
            gt (a1, m) (a1', (0, s1)) * (v i1 0 a1' * star (v i2 1 a2') * Z s1 s2) * star (gt (a2, m) (a2', (1, s2))))
        · refine Finset.sum_congr rfl fun a2' _ => Finset.sum_congr rfl fun s2 _ => Finset.sum_comm
        · trans (∑ a2' : Qubit, ∑ s1 : B, ∑ s2 : B, ∑ a1' : Qubit,
              gt (a1, m) (a1', (0, s1)) * (v i1 0 a1' * star (v i2 1 a2') * Z s1 s2) * star (gt (a2, m) (a2', (1, s2))))
          · refine Finset.sum_congr rfl fun a2' _ => Finset.sum_comm
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s1 _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s2 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a1' _ => Finset.sum_congr rfl fun a2' _ => by ring
    · dsimp only [v]; simp_rw [hgt_act, star_mul']
      trans (∑ s2 : B, ∑ s1 : B, (∑ m : Qubit × B, star (K i2 1 m s2) * K i1 0 m s1) * Z s1 s2 *
          (f i1 0 a1 * star (f i2 1 a2)))
      · trans (∑ m : Qubit × B, ∑ s2 : B, ∑ s1 : B,
            star (K i2 1 m s2) * K i1 0 m s1 * Z s1 s2 * (f i1 0 a1 * star (f i2 1 a2)))
        · refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s2 _ => Finset.sum_congr rfl fun s1 _ => by ring
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s2 _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s1 _ => ?_
          simp_rw [Finset.sum_mul]
      · simp_rw [Finset.sum_mul]
  have hCrossEq : ∀ (j1 j2 : Qubit) (Y : CMatrix B B),
      (β 0 1 j1 j2 * Matrix.trace ((K 1 1)ᴴ * K 0 0 * (W_bus 0 0 j1 * Y * (W_bus 1 1 j2)ᴴ))) •
        Matrix.vecMulVec (f 0 0) (star (f 1 1)) +
      (β 1 0 j1 j2 * Matrix.trace ((K 0 1)ᴴ * K 1 0 * (W_bus 0 1 j1 * Y * (W_bus 1 0 j2)ᴴ))) •
        Matrix.vecMulVec (f 1 0) (star (f 0 1)) = 0 := by
    intro j1 j2 Y
    let X : CMatrix (Qubit × B) (Qubit × B) := Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Y
    have hX_tr : ∀ c : Qubit, Matrix.trace (orderProj (B := B) c * X) = 0 := by
      intro c
      have hOP : orderProj (B := B) c = diagProj2 c ⊗ₖ (1 : CMatrix B B) := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        fin_cases c <;> fin_cases a1 <;> fin_cases a2 <;> by_cases hb : b1 = b2 <;>
          simp [orderProj, diagProj2, hb]
      rw [hOP]; dsimp only [X]
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, trace_kronecker_eq,
        trace_diagProj2_mul_single_eq_zero c 0 1 (by decide), zero_mul]
    have hAnnD := ctx.hAnn WD hWD_mem X hX_tr
    have hD_conj : sharedTemporalOp (B := B) ctx.LA ctx.LB * (ctx.ω.matrix ⊗ₖ X) *
        (sharedTemporalOp (B := B) ctx.LA ctx.LB)ᴴ = ωD ⊗ₖ X := by
      have hOPX : ∀ c d : Qubit, orderProj (B := B) c * X * orderProj (B := B) d =
          if c = 0 ∧ d = 1 then X else 0 := by
        intro c d
        have hOP : ∀ e : Qubit, orderProj (B := B) e = diagProj2 e ⊗ₖ (1 : CMatrix B B) := fun e => by
          ext ⟨a1, b1⟩ ⟨a2, b2⟩
          fin_cases e <;> fin_cases a1 <;> fin_cases a2 <;> by_cases hb : b1 = b2 <;>
            simp [orderProj, diagProj2, hb]
        rw [hOP c, hOP d]; dsimp only [X]
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
          diagProj2_mul_single_mul_diagProj2]
        by_cases h : c = 0 ∧ d = 1 <;> simp [h]
      dsimp only [sharedTemporalOp, ωD]
      simp only [Fin.sum_univ_two, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
        Matrix.conjTranspose_kronecker, (orderProj_herm _).eq, ← Matrix.mul_kronecker_mul]
      rw [hOPX 0 0, hOPX 0 1, hOPX 1 0, hOPX 1 1]
      simp
    have hWD_eq : WD * (ctx.ω.matrix ⊗ₖ X) * WDᴴ =
        localLiftA gt *
          ((((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * localCircuit pre) * (ωD ⊗ₖ X) *
            (((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * localCircuit pre)ᴴ) * (localLiftA gt)ᴴ := by
      have hLiftE : localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ E) = (1 : CMatrix Path Path) ⊗ₖ E := by
        ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
        simp only [localLiftA_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
        by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
      have hFull_eq : localLiftA g * localCircuit pre =
          localLiftA gt * (((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * localCircuit pre) := by
        rw [hgt_def, ← localLiftA_mul, hLiftE]
        calc localLiftA g * localCircuit pre
            = localLiftA g * (((1 : CMatrix Path Path) ⊗ₖ (E * Eᴴ)) * localCircuit pre) := by
                rw [hEU.2, Matrix.one_kronecker_one, Matrix.one_mul]
          _ = localLiftA g * (((1 : CMatrix Path Path) ⊗ₖ E) * ((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * localCircuit pre) := by
                rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
          _ = localLiftA g * ((1 : CMatrix Path Path) ⊗ₖ E) * (((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * localCircuit pre) := by
                simp only [Matrix.mul_assoc]
      dsimp only [WD]; rw [Matrix.conjTranspose_mul]
      calc localLiftA g * localCircuit pre * sharedTemporalOp ctx.LA ctx.LB * (ctx.ω.matrix ⊗ₖ X) *
            ((sharedTemporalOp ctx.LA ctx.LB)ᴴ * (localLiftA g * localCircuit pre)ᴴ)
          = (localLiftA g * localCircuit pre) *
              (sharedTemporalOp ctx.LA ctx.LB * (ctx.ω.matrix ⊗ₖ X) * (sharedTemporalOp ctx.LA ctx.LB)ᴴ) *
              (localLiftA g * localCircuit pre)ᴴ := by simp only [Matrix.mul_assoc]
        _ = (localLiftA g * localCircuit pre) * (ωD ⊗ₖ X) * (localLiftA g * localCircuit pre)ᴴ := by rw [hD_conj]
        _ = _ := by rw [hFull_eq, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hWD_eq] at hAnnD
    have hConj0 : blockA (((1 : CMatrix Qubit Qubit) ⊗ₖ (FB 0)ᴴ) *
        partialTraceRight (localLiftA gt *
          ((((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * localCircuit pre) * (ωD ⊗ₖ X) *
            (((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * localCircuit pre)ᴴ) * (localLiftA gt)ᴴ) *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ FB 1)) j1 j2 = 0 := by
      rw [hAnnD, Matrix.mul_zero, Matrix.zero_mul]; rfl
    let M_mid : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) :=
      ∑ k1 : Qubit, ∑ k2 : Qubit, ∑ i1 : Qubit, ∑ i2 : Qubit,
        β i1 i2 k1 k2 •
          ((Matrix.vecMulVec (v i1 0) (star (v i2 1)) ⊗ₖ (FB 0 * Matrix.single k1 k2 (1 : ℂ) * (FB 1)ᴴ)) ⊗ₖ
            (Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ (W_bus 0 i1 k1 * Y * (W_bus 1 i2 k2)ᴴ)))
    have hMid_eq : (((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * localCircuit pre) * (ωD ⊗ₖ X) *
        (((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * localCircuit pre)ᴴ = M_mid := by
      ext ⟨p, ⟨c1, s1⟩⟩ ⟨q, ⟨c2, s2⟩⟩
      by_cases hcc : c1 = 0 ∧ c2 = 1
      · rcases hcc with ⟨rfl, rfl⟩
        let W0 : CMatrix (Whole B) (Whole B) :=
          ∑ i : Qubit, ∑ j : Qubit, ((FA 0 * Matrix.vecMulVec (u i) (star (w i))) ⊗ₖ (FB 0 * diagProj2 j * EBᴴ)) ⊗ₖ W_bus 0 i j
        let W1 : CMatrix (Whole B) (Whole B) :=
          ∑ i : Qubit, ∑ j : Qubit, ((FA 1 * Matrix.vecMulVec (u i) (star (w i))) ⊗ₖ (FB 1 * diagProj2 j * EBᴴ)) ⊗ₖ W_bus 1 i j
        have hLHS_blk : ((((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * localCircuit pre) * (ωD ⊗ₖ X) *
            (((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * localCircuit pre)ᴴ) (p, (0, s1)) (q, (1, s2)) =
            (W0 * (ωD ⊗ₖ Y) * W1ᴴ) (p, s1) (q, s2) := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, X,
            Matrix.single_apply, hFrame]
          rw [Fintype.sum_prod_type]
          symm; rw [Fintype.sum_prod_type]; symm
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_eq_single 1]
          · refine Finset.sum_congr rfl fun t2 _ => ?_
            simp only [ite_true]; congr 1
            rw [Fintype.sum_prod_type]
            symm; rw [Fintype.sum_prod_type]; symm
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Fintype.sum_prod_type, Finset.sum_eq_single 0]
            · refine Finset.sum_congr rfl fun t1 _ => by simp [W0]
            · intro d _ hd; apply Finset.sum_eq_zero; intro t1 _; simp [Ne.symm hd]
            · intro h'; exact (h' (Finset.mem_univ 0)).elim
          · intro d _ hd; apply Finset.sum_eq_zero; intro t2 _; simp [Ne.symm hd]
          · intro h'; exact (h' (Finset.mem_univ 1)).elim
        have hMid0 := cnot_killer_mid_eq u w hwu EB hEBU FA FB W_bus ωD Y
        dsimp only at hMid0
        rw [hLHS_blk, hMid0]
        dsimp only [M_mid, v, β, ωB]
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
          and_self, ite_true, one_mul]
      · have hR0 : M_mid (p, (c1, s1)) (q, (c2, s2)) = 0 := by
          dsimp only [M_mid]
          simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
          apply Finset.sum_eq_zero; intro k1 _; apply Finset.sum_eq_zero; intro k2 _
          apply Finset.sum_eq_zero; intro i1 _; apply Finset.sum_eq_zero; intro i2 _
          have hne : ¬ ((0 : Qubit) = c1 ∧ (1 : Qubit) = c2) := fun ⟨h1, h2⟩ => hcc ⟨h1.symm, h2.symm⟩
          by_cases h1 : (0 : Qubit) = c1
          · have h2 : (1 : Qubit) ≠ c2 := fun h2 => hne ⟨h1, h2⟩; simp [h2]
          · simp [h1]
        rw [hR0]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, X,
          Matrix.single_apply, hFrame]
        apply Finset.sum_eq_zero; rintro ⟨r, ⟨d2, t2⟩⟩ _
        by_cases hd2 : c2 = d2
        · subst hd2; apply mul_eq_zero_of_left
          apply Finset.sum_eq_zero; rintro ⟨l, ⟨d1, t1⟩⟩ _
          by_cases hd1 : c1 = d1
          · subst hd1
            have hne : ¬ ((0 : Qubit) = c1 ∧ (1 : Qubit) = c2) := fun ⟨h1, h2⟩ => hcc ⟨h1.symm, h2.symm⟩
            by_cases h1 : (0 : Qubit) = c1
            · have h2 : (1 : Qubit) ≠ c2 := fun h2 => hne ⟨h1, h2⟩; simp [h2]
            · simp [h1]
          · simp [hd1]
        · simp [hd2]
    rw [hMid_eq] at hConj0
    have hPT_M : ((1 : CMatrix Qubit Qubit) ⊗ₖ (FB 0)ᴴ) *
        partialTraceRight (localLiftA gt * M_mid * (localLiftA gt)ᴴ) *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ FB 1) =
        ∑ k1 : Qubit, ∑ k2 : Qubit, ∑ i1 : Qubit, ∑ i2 : Qubit,
          (β i1 i2 k1 k2 * Matrix.trace ((K i2 1)ᴴ * K i1 0 * (W_bus 0 i1 k1 * Y * (W_bus 1 i2 k2)ᴴ))) •
            (Matrix.vecMulVec (f i1 0) (star (f i2 1)) ⊗ₖ Matrix.single k1 k2 (1 : ℂ)) := by
      have h1 : partialTraceRight (localLiftA gt * M_mid * (localLiftA gt)ᴴ) =
          ∑ k1 : Qubit, ∑ k2 : Qubit, ∑ i1 : Qubit, ∑ i2 : Qubit,
            (β i1 i2 k1 k2 * Matrix.trace ((K i2 1)ᴴ * K i1 0 * (W_bus 0 i1 k1 * Y * (W_bus 1 i2 k2)ᴴ))) •
              (Matrix.vecMulVec (f i1 0) (star (f i2 1)) ⊗ₖ (FB 0 * Matrix.single k1 k2 (1 : ℂ) * (FB 1)ᴴ)) := by
        dsimp only [M_mid]
        simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
          partialTraceRight_sum, partialTraceRight_smul, partialTraceRight_localLiftA_kron_prod,
          hGT_single, Matrix.smul_kronecker, smul_smul]
      rw [h1]
      have hCancelB : ∀ k1 k2 : Qubit, (FB 0)ᴴ * (FB 0 * Matrix.single k1 k2 (1 : ℂ) * (FB 1)ᴴ) * FB 1 =
          Matrix.single k1 k2 (1 : ℂ) := fun k1 k2 => by
        calc (FB 0)ᴴ * (FB 0 * Matrix.single k1 k2 (1 : ℂ) * (FB 1)ᴴ) * FB 1
            = ((FB 0)ᴴ * FB 0) * Matrix.single k1 k2 (1 : ℂ) * ((FB 1)ᴴ * FB 1) := by simp only [Matrix.mul_assoc]
          _ = Matrix.single k1 k2 (1 : ℂ) := by rw [(hFBU 0).1, (hFBU 1).1, Matrix.one_mul, Matrix.mul_one]
      simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hCancelB]
    rw [hPT_M] at hConj0
    have hK_diag0 : ∀ i : Qubit, (K i 1)ᴴ * K i 0 = 0 := fun i => by
      have h := congrArg Matrix.conjTranspose (hK_orth i)
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at h; exact h
    rw [← hConj0]; ext a1 a2
    simp only [blockA, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
      Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j1]
    · rw [Finset.sum_eq_single j2]
      · simp only [and_self, ite_true, mul_one, Fin.sum_univ_two, hK_diag0,
          Matrix.trace_zero, mul_zero, zero_mul, zero_add, add_zero]
      · intro k2 _ hk2; apply Finset.sum_eq_zero; intro i1 _; apply Finset.sum_eq_zero; intro i2 _; simp [hk2]
      · intro h'; exact (h' (Finset.mem_univ j2)).elim
    · intro k1 _ hk1; apply Finset.sum_eq_zero; intro k2 _; apply Finset.sum_eq_zero; intro i1 _
      apply Finset.sum_eq_zero; intro i2 _; simp [hk1]
    · intro h'; exact (h' (Finset.mem_univ j1)).elim
  have hβ_off : ∀ j1 j2 : Qubit, β 0 1 j1 j2 = 0 ∧ β 1 0 j1 j2 = 0 := by
    intro j1 j2
    constructor
    · let M : CMatrix B B := (W_bus 1 1 j2)ᴴ * ((K 1 1)ᴴ * K 0 0) * W_bus 0 0 j1
      have hM_ne : M ≠ 0 := by
        intro h0; apply hK11_00_ne
        calc (K 1 1)ᴴ * K 0 0 = W_bus 1 1 j2 * M * (W_bus 0 0 j1)ᴴ := by
              dsimp only [M]
              calc (K 1 1)ᴴ * K 0 0
                  = (W_bus 1 1 j2 * (W_bus 1 1 j2)ᴴ) * ((K 1 1)ᴴ * K 0 0) * (W_bus 0 0 j1 * (W_bus 0 0 j1)ᴴ) := by
                      rw [(hWU 1 1 j2).2, (hWU 0 0 j1).2, Matrix.one_mul, Matrix.mul_one]
                _ = _ := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
      have hTr_ne : Matrix.trace (M * Mᴴ) ≠ 0 := by
        intro h0; apply hM_ne; rw [Matrix.trace_mul_comm] at h0
        exact eq_zero_of_trace_conjTranspose_mul_eq_zero M h0
      have hEq := (hLinInd _ _ (hCrossEq j1 j2 Mᴴ)).1
      have hCyc : Matrix.trace ((K 1 1)ᴴ * K 0 0 * (W_bus 0 0 j1 * Mᴴ * (W_bus 1 1 j2)ᴴ)) = Matrix.trace (M * Mᴴ) := by
        dsimp only [M]
        calc Matrix.trace ((K 1 1)ᴴ * K 0 0 * (W_bus 0 0 j1 * Mᴴ * (W_bus 1 1 j2)ᴴ))
            = Matrix.trace (((K 1 1)ᴴ * K 0 0 * W_bus 0 0 j1 * Mᴴ) * (W_bus 1 1 j2)ᴴ) := by simp only [Matrix.mul_assoc]
          _ = Matrix.trace ((W_bus 1 1 j2)ᴴ * ((K 1 1)ᴴ * K 0 0 * W_bus 0 0 j1 * Mᴴ)) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace (((W_bus 1 1 j2)ᴴ * ((K 1 1)ᴴ * K 0 0) * W_bus 0 0 j1) * Mᴴ) := by simp only [Matrix.mul_assoc]
      rw [hCyc] at hEq
      exact (mul_eq_zero.mp hEq).resolve_right hTr_ne
    · let M : CMatrix B B := (W_bus 1 0 j2)ᴴ * ((K 0 1)ᴴ * K 1 0) * W_bus 0 1 j1
      have hM_ne : M ≠ 0 := by
        intro h0; apply hK01_10_ne
        calc (K 0 1)ᴴ * K 1 0 = W_bus 1 0 j2 * M * (W_bus 0 1 j1)ᴴ := by
              dsimp only [M]
              calc (K 0 1)ᴴ * K 1 0
                  = (W_bus 1 0 j2 * (W_bus 1 0 j2)ᴴ) * ((K 0 1)ᴴ * K 1 0) * (W_bus 0 1 j1 * (W_bus 0 1 j1)ᴴ) := by
                      rw [(hWU 1 0 j2).2, (hWU 0 1 j1).2, Matrix.one_mul, Matrix.mul_one]
                _ = _ := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
      have hTr_ne : Matrix.trace (M * Mᴴ) ≠ 0 := by
        intro h0; apply hM_ne; rw [Matrix.trace_mul_comm] at h0
        exact eq_zero_of_trace_conjTranspose_mul_eq_zero M h0
      have hEq := (hLinInd _ _ (hCrossEq j1 j2 Mᴴ)).2
      have hCyc : Matrix.trace ((K 0 1)ᴴ * K 1 0 * (W_bus 0 1 j1 * Mᴴ * (W_bus 1 0 j2)ᴴ)) = Matrix.trace (M * Mᴴ) := by
        dsimp only [M]
        calc Matrix.trace ((K 0 1)ᴴ * K 1 0 * (W_bus 0 1 j1 * Mᴴ * (W_bus 1 0 j2)ᴴ))
            = Matrix.trace (((K 0 1)ᴴ * K 1 0 * W_bus 0 1 j1 * Mᴴ) * (W_bus 1 0 j2)ᴴ) := by simp only [Matrix.mul_assoc]
          _ = Matrix.trace ((W_bus 1 0 j2)ᴴ * ((K 0 1)ᴴ * K 1 0 * W_bus 0 1 j1 * Mᴴ)) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace (((W_bus 1 0 j2)ᴴ * ((K 0 1)ᴴ * K 1 0) * W_bus 0 1 j1) * Mᴴ) := by simp only [Matrix.mul_assoc]
      rw [hCyc] at hEq
      exact (mul_eq_zero.mp hEq).resolve_right hTr_ne
  apply no_crossed_diag_in_two_rays ctx u w hwu hu_span
  intro b1 b2
  let U0 := EBᴴ * ctx.LB 0
  let U1 := EBᴴ * ctx.LB 1
  have hU0 : U0ᴴ * U0 = 1 := by
    dsimp only [U0]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (ctx.LB 0)ᴴ * EB * (EBᴴ * ctx.LB 0) = (ctx.LB 0)ᴴ * (EB * EBᴴ) * ctx.LB 0 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hEBU.2, Matrix.mul_one, (ctx.hLB_unit 0).1]
  have hU1 : U1ᴴ * U1 = 1 := by
    dsimp only [U1]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (ctx.LB 1)ᴴ * EB * (EBᴴ * ctx.LB 1) = (ctx.LB 1)ᴴ * (EB * EBᴴ) * ctx.LB 1 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hEBU.2, Matrix.mul_one, (ctx.hLB_unit 1).1]
  have hRecover : ctx.LA 0 * blockA ctx.ω.matrix b1 b2 * (ctx.LA 1)ᴴ =
      ∑ j1 : Qubit, ∑ j2 : Qubit, (star (U0 j1 b1) * U1 j2 b2) • ωB j1 j2 := by
    have hωB_eq : ((1 : CMatrix Qubit Qubit) ⊗ₖ EBᴴ) * ωD * ((1 : CMatrix Qubit Qubit) ⊗ₖ EB) =
        (ctx.LA 0 ⊗ₖ U0) * ctx.ω.matrix * (ctx.LA 1 ⊗ₖ U1)ᴴ := by
      dsimp only [ωD, U0, U1]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      calc (1 ⊗ₖ EBᴴ) * ((ctx.LA 0 ⊗ₖ ctx.LB 0) * ctx.ω.matrix * ((ctx.LA 1)ᴴ ⊗ₖ (ctx.LB 1)ᴴ)) * (1 ⊗ₖ EB)
          = ((1 ⊗ₖ EBᴴ) * (ctx.LA 0 ⊗ₖ ctx.LB 0)) * ctx.ω.matrix * (((ctx.LA 1)ᴴ ⊗ₖ (ctx.LB 1)ᴴ) * (1 ⊗ₖ EB)) := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have hUndo : (ctx.LA 0 ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix * (ctx.LA 1 ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ =
        ((1 : CMatrix Qubit Qubit) ⊗ₖ U0ᴴ) *
          (((1 : CMatrix Qubit Qubit) ⊗ₖ EBᴴ) * ωD * ((1 : CMatrix Qubit Qubit) ⊗ₖ EB)) *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ U1) := by
      rw [hωB_eq, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      calc (ctx.LA 0 ⊗ₖ 1) * ctx.ω.matrix * ((ctx.LA 1)ᴴ ⊗ₖ 1)
          = ((1 ⊗ₖ U0ᴴ) * (ctx.LA 0 ⊗ₖ U0)) * ctx.ω.matrix * (((ctx.LA 1)ᴴ ⊗ₖ U1ᴴ) * (1 ⊗ₖ U1)) := by
              rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hU0, hU1]
        _ = _ := by simp only [Matrix.mul_assoc]
    ext a1 a2
    have hE := congrFun (congrFun hUndo (a1, b1)) (a2, b2)
    have hL : ((ctx.LA 0 ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix *
        (ctx.LA 1 ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) (a1, b1) (a2, b2) =
        (ctx.LA 0 * blockA ctx.ω.matrix b1 b2 * (ctx.LA 1)ᴴ) a1 a2 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, blockA, Fintype.sum_prod_type]
      rw [Finset.sum_comm, Finset.sum_eq_single b2]
      · simp only [ite_true, mul_one]
        refine Finset.sum_congr rfl fun k2 _ => ?_
        congr 1; rw [Finset.sum_comm, Finset.sum_eq_single b1]
        · simp
        · intro d _ hd; apply Finset.sum_eq_zero; intro k1 _; simp [Ne.symm hd]
        · intro h'; exact (h' (Finset.mem_univ b1)).elim
      · intro d _ hd; apply Finset.sum_eq_zero; intro k2 _; simp [Ne.symm hd]
      · intro h'; exact (h' (Finset.mem_univ b2)).elim
    have hR : (((1 : CMatrix Qubit Qubit) ⊗ₖ U0ᴴ) *
          (((1 : CMatrix Qubit Qubit) ⊗ₖ EBᴴ) * ωD * ((1 : CMatrix Qubit Qubit) ⊗ₖ EB)) *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ U1)) (a1, b1) (a2, b2) =
        ∑ j1 : Qubit, ∑ j2 : Qubit, (star (U0 j1 b1) * U1 j2 b2) * ωB j1 j2 a1 a2 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, ωB, blockA, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a2]
      · simp only [ite_true, one_mul]
        symm; rw [Finset.sum_comm]; symm
        refine Finset.sum_congr rfl fun j2 _ => ?_
        rw [Finset.sum_eq_single a1]
        · simp only [ite_true, one_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j1 _ => by ring
        · intro x _ hx; apply Finset.sum_eq_zero; intro j1 _; simp [Ne.symm hx]
        · intro h'; exact (h' (Finset.mem_univ a1)).elim
      · intro x _ hx; apply Finset.sum_eq_zero; intro j2 _; simp [hx]
      · intro h'; exact (h' (Finset.mem_univ a2)).elim
    rw [hL, hR] at hE
    simpa [Matrix.sum_apply, Matrix.smul_apply] using hE
  have hUW := dual_basis_sum_eq_one u w hwu
  have hωB_diag : ∀ j1 j2 : Qubit, ωB j1 j2 =
      β 0 0 j1 j2 • Matrix.vecMulVec (u 0) (star (u 0)) +
      β 1 1 j1 j2 • Matrix.vecMulVec (u 1) (star (u 1)) := fun j1 j2 => by
    have hExp : ωB j1 j2 = ∑ i1 : Qubit, ∑ i2 : Qubit, β i1 i2 j1 j2 • Matrix.vecMulVec (u i1) (star (u i2)) := by
      calc ωB j1 j2 = (Matrix.vecMulVec (u 0) (star (w 0)) + Matrix.vecMulVec (u 1) (star (w 1))) * ωB j1 j2 *
            (Matrix.vecMulVec (u 0) (star (w 0)) + Matrix.vecMulVec (u 1) (star (w 1)))ᴴ := by
              rw [hUW, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by
              ext a1 a2
              simp only [β, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.sum_apply,
                Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec, dotProduct,
                smul_eq_mul, star_add, star_mul', star_star, Fin.sum_univ_two]
              ring
    rw [hExp]; simp [Fin.sum_univ_two, (hβ_off j1 j2).1, (hβ_off j1 j2).2]
  refine ⟨∑ j1 : Qubit, ∑ j2 : Qubit, (star (U0 j1 b1) * U1 j2 b2) * β 0 0 j1 j2,
          ∑ j1 : Qubit, ∑ j2 : Qubit, (star (U0 j1 b1) * U1 j2 b2) * β 1 1 j1 j2, ?_⟩
  rw [hRecover]; ext a1 a2
  simp only [hωB_diag, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  ring

/-- **First-Departure Dichotomy (`first_departure_dichotomy`):**
For ANY non-product `ctx`, ANY `TransportsOrderPrefixes` prefix `pre` in `ctx.G`, and ANY next
site-A letter `g` (`localLiftA g ∈ ctx.G`), EITHER:
1. `localLiftA g * localCircuit pre` STILL satisfies `TransportsOrder` (AND when `pre = []`,
   `g` acts on `orderProj 0` with two non-collinear output rays `f 0 ∦ f 1`!), OR
2. `g` executes a **complete order transfer** on `Q_pre c`:
   `g * (1_A ⊗ₖ Q_pre c) * gᴴ = |h c⟩⟨h c| ⊗ₖ 1_M` for orthonormal `h 0, h 1`!

In particular, `CNOT(A → order)` (Subcase B2: `Q 0 0 ≠ Q 1 0` with `f 0 0 ∦ f 1 0`) is UNCONDITIONALLY
EXCLUDED by `localLiftA g * localCircuit pre * D ∈ ctx.G` + `no_crossed_diag_in_two_rays`! -/
private theorem first_departure_dichotomy {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (hNotProd : ¬ IsProductState ctx.ω.matrix)
    (pre : List (LocalLetter B))
    (hMem : ∀ l ∈ pre, l.toMatrix ∈ ctx.G)
    (hTrans : TransportsOrderPrefixes pre)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hgG : localLiftA g ∈ ctx.G) :
    (TransportsOrder (localLiftA g * localCircuit pre) ∧
      (pre = [] →
        ∃ (R : Qubit → CMatrix (Qubit × B) (Qubit × B))
          (u : Qubit → Qubit → ℂ) (f : Qubit → Qubit → ℂ) (K : Qubit → CMatrix (Qubit × B) B),
          (∀ c, (R c).IsHermitian ∧ R c * R c = R c ∧ Matrix.trace (R c) = (Fintype.card B : ℂ)) ∧
          (∀ c, g * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * gᴴ = (1 : CMatrix Qubit Qubit) ⊗ₖ R c) ∧
          (∀ i, star (f i) ⬝ᵥ f i = 1) ∧
          (∀ α : ℂ, f 0 ≠ α • f 1) ∧
          (∀ i, (K i)ᴴ * K i = 1) ∧
          (∀ i a m s, ∑ a' : Qubit, g (a, m) (a', ((0 : Qubit), s)) * u i a' = f i a * K i m s))) ∨
    (∃ (Q : Qubit → CMatrix (Qubit × B) (Qubit × B)) (h : Qubit → Qubit → ℂ),
      (∀ c, (Q c).IsHermitian ∧ Q c * Q c = Q c ∧ Matrix.trace (Q c) = (Fintype.card B : ℂ)) ∧
      (Q 0 + Q 1 = 1) ∧
      (∀ c, localCircuit pre * ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) c) * (localCircuit pre)ᴴ =
        (1 : CMatrix Path Path) ⊗ₖ Q c) ∧
      (∀ c d, star (h c) ⬝ᵥ h d = if c = d then 1 else 0) ∧
      (∀ c, g * ((1 : CMatrix Qubit Qubit) ⊗ₖ Q c) * gᴴ =
        Matrix.vecMulVec (h c) (star (h c)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)))) := by
  have hgU := localLiftA_unitary_of_mem_G ctx g hgG
  obtain ⟨E, u, w, EB, FA, FB, W_bus, hEU, hu_norm, hwu, hu_span, hEBU, hFAU, hFBU, hWU,
    hFrame, hWithin, hCross⟩ := prefix_unified_structure ctx hNotProd pre hMem hTrans g hgG
  let gt : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := g * ((1 : CMatrix Qubit Qubit) ⊗ₖ E)
  have hgtU : gtᴴ * gt = 1 ∧ gt * gtᴴ = 1 := by
    have h1 : gtᴴ * gt = 1 := by
      dsimp only [gt]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      calc (1 ⊗ₖ Eᴴ) * gᴴ * (g * (1 ⊗ₖ E)) = (1 ⊗ₖ Eᴴ) * (gᴴ * g) * (1 ⊗ₖ E) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hgU.1, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hEU.1, Matrix.one_kronecker_one]
    exact ⟨h1, mul_eq_one_comm.mp h1⟩
  let v : Qubit → Qubit → Qubit → ℂ := fun i c => (FA c).mulVec (u i)
  have hv_norm : ∀ i c : Qubit, star (v i c) ⬝ᵥ v i c = 1 := fun i c => by
    have hEq : star (v i c) ⬝ᵥ v i c = star (u i) ⬝ᵥ ((FA c)ᴴ * FA c).mulVec (u i) := by
      simp only [v, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, star_sum, star_mul']
      trans (∑ a : Qubit, ∑ k1 : Qubit, ∑ k2 : Qubit,
          star (u i k1) * (star (FA c a k1) * FA c a k2) * u i k2)
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k1 _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k2 _ => by ring
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k1 _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun k2 _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    rw [hEq, (hFAU c).1, Matrix.one_mulVec]; exact hu_norm i
  have hFact : ∀ i : Qubit, ∃ (f : Qubit → Qubit → ℂ) (K : Qubit → CMatrix (Qubit × B) B),
      (∀ c, star (f c) ⬝ᵥ f c = 1) ∧ (∀ c, (K c)ᴴ * K c = 1) ∧ (K 0)ᴴ * K 1 = 0 ∧
      K 0 * (K 0)ᴴ + K 1 * (K 1)ᴴ = 1 ∧
      ∀ (c a : Qubit) (m : Qubit × B) (s : B),
        ∑ a' : Qubit, gt (a, m) (a', (c, s)) * v i c a' = f c a * K c m s :=
    fun i => pure_ray_sector_factorization gt hgtU (v i) (hv_norm i) (hWithin i) (hCross i)
  choose f K hf_norm hK_iso hK_orth hK_sum hgt_act using hFact
  let Qm : Qubit → Qubit → CMatrix (Qubit × B) (Qubit × B) := fun i c => K i c * (K i c)ᴴ
  have hQm_props : ∀ i c : Qubit,
      (Qm i c).IsHermitian ∧ Qm i c * Qm i c = Qm i c ∧ Matrix.trace (Qm i c) = (Fintype.card B : ℂ) := by
    intro i c; refine ⟨?_, ?_, ?_⟩
    · dsimp only [Qm]; rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    · dsimp only [Qm]
      calc K i c * (K i c)ᴴ * (K i c * (K i c)ᴴ) = K i c * ((K i c)ᴴ * K i c) * (K i c)ᴴ := by simp only [Matrix.mul_assoc]
        _ = K i c * (K i c)ᴴ := by rw [hK_iso i c, Matrix.mul_one]
    · dsimp only [Qm]; rw [Matrix.trace_mul_comm, hK_iso i c]; simp [Matrix.trace]
  let Qpre : Qubit → CMatrix (Qubit × B) (Qubit × B) := fun c => E * orderProj (B := B) c * Eᴴ
  have hQpre_props : ∀ c, (Qpre c).IsHermitian ∧ Qpre c * Qpre c = Qpre c ∧ Matrix.trace (Qpre c) = (Fintype.card B : ℂ) := by
    intro c; refine ⟨?_, ?_, ?_⟩
    · dsimp only [Qpre]; rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, (orderProj_herm c).eq, Matrix.mul_assoc]
    · dsimp only [Qpre]
      calc E * orderProj c * Eᴴ * (E * orderProj c * Eᴴ)
          = E * (orderProj c * (Eᴴ * E) * orderProj c) * Eᴴ := by simp only [Matrix.mul_assoc]
        _ = E * orderProj c * Eᴴ := by rw [hEU.1, Matrix.mul_one, orderProj_mul, if_pos rfl]
    · dsimp only [Qpre]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hEU.1, Matrix.one_mul, trace_orderProj_self]
  have hQpre_sum : Qpre 0 + Qpre 1 = 1 := by
    dsimp only [Qpre]; rw [← Matrix.add_mul, ← Matrix.mul_add, orderProj_add_sum, Matrix.mul_one, hEU.2]
  have hPre_trans : ∀ c : Qubit,
      localCircuit pre * ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) c) * (localCircuit pre)ᴴ =
        (1 : CMatrix Path Path) ⊗ₖ Qpre c := by
    intro c
    have hPreU : (localCircuit pre)ᴴ * localCircuit pre = 1 ∧ localCircuit pre * (localCircuit pre)ᴴ = 1 := by
      have hSub : ∀ ws : List (LocalLetter B), (∀ l ∈ ws, l.toMatrix ∈ ctx.G) → localCircuit ws ∈ ctx.G := by
        intro ws hws; induction ws with
        | nil => exact ctx.hG_one
        | cons l s ih => exact ctx.hG_mul _ (ih (fun x hx => hws x (List.mem_cons_of_mem l hx))) _ (hws l (List.mem_cons_self ..))
      exact ctx.hG_unit _ (hSub pre hMem)
    let U := ((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * localCircuit pre
    have hUU : U * Uᴴ = 1 := by
      dsimp only [U]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        Matrix.conjTranspose_conjTranspose]
      calc (1 ⊗ₖ Eᴴ) * localCircuit pre * ((localCircuit pre)ᴴ * (1 ⊗ₖ E))
          = (1 ⊗ₖ Eᴴ) * (localCircuit pre * (localCircuit pre)ᴴ) * (1 ⊗ₖ E) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hPreU.2, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hEU.1, Matrix.one_kronecker_one]
    have hCommU : U * ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) c) =
        ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) c) * U := by
      ext ⟨p, ⟨c1, s1⟩⟩ ⟨q, ⟨c2, s2⟩⟩
      have hL : (U * ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) c)) (p, (c1, s1)) (q, (c2, s2)) =
          if c2 = c then U (p, (c1, s1)) (q, (c2, s2)) else 0 := by
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, orderProj, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single (q, (c2, s2))]
        · by_cases h : c2 = c <;> simp [h]
        · rintro ⟨q', ⟨c', s'⟩⟩ _ hne
          by_cases hq : q' = q
          · subst hq; have hm : (c', s') ≠ (c2, s2) := fun hm => hne (by rw [hm]); simp [hm]
          · simp [hq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hR : (((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) c) * U) (p, (c1, s1)) (q, (c2, s2)) =
          if c1 = c then U (p, (c1, s1)) (q, (c2, s2)) else 0 := by
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, orderProj, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single (p, (c1, s1))]
        · by_cases h : c1 = c <;> simp [h]
        · rintro ⟨p', ⟨c', s'⟩⟩ _ hne
          by_cases hp : p' = p
          · subst hp; have hm : (c1, s1) ≠ (c', s') := fun hm => hne (by rw [hm]); simp [hm]
          · simp [Ne.symm hp]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hL, hR]
      change (if c2 = c then (((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * localCircuit pre) (p, (c1, s1)) (q, (c2, s2)) else 0) =
        if c1 = c then (((1 : CMatrix Path Path) ⊗ₖ Eᴴ) * localCircuit pre) (p, (c1, s1)) (q, (c2, s2)) else 0
      rw [hFrame]
      by_cases h12 : c1 = c2
      · subst h12; rfl
      · simp [h12]
    have hUconj : U * ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) c) * Uᴴ =
        (1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) c := by
      rw [hCommU, Matrix.mul_assoc, hUU, Matrix.mul_one]
    have hPreEq : localCircuit pre = ((1 : CMatrix Path Path) ⊗ₖ E) * U := by
      dsimp only [U]; rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hEU.2,
        Matrix.one_kronecker_one, Matrix.one_mul]
    rw [hPreEq, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    calc (1 ⊗ₖ E) * U * (1 ⊗ₖ orderProj c) * (Uᴴ * (1 ⊗ₖ Eᴴ))
        = (1 ⊗ₖ E) * (U * (1 ⊗ₖ orderProj c) * Uᴴ) * (1 ⊗ₖ Eᴴ) := by simp only [Matrix.mul_assoc]
      _ = (1 ⊗ₖ E) * (1 ⊗ₖ orderProj c) * (1 ⊗ₖ Eᴴ) := by rw [hUconj]
      _ = 1 ⊗ₖ Qpre c := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  let w' : Qubit → Qubit → Qubit → ℂ := fun i c => (FA c).mulVec (w i)
  have hvw_id : ∀ c : Qubit,
      Matrix.vecMulVec (v 0 c) (star (w' 0 c)) + Matrix.vecMulVec (v 1 c) (star (w' 1 c)) = 1 := fun c => by
    rw [← conj_vecMulVec_eq (FA c) (FA c) (u 0) (w 0), ← conj_vecMulVec_eq (FA c) (FA c) (u 1) (w 1),
      ← Matrix.add_mul, ← Matrix.mul_add, dual_basis_sum_eq_one u w hwu, Matrix.mul_one, (hFAU c).2]
  by_cases hQeq : Qm 0 0 = Qm 1 0
  · exact Or.inl (first_dep_subcaseA pre g E hEU gt rfl hgtU v w' hvw_id f K hf_norm hK_iso hK_sum hgt_act hPre_trans hQeq)
  · have hK11_00_ne : (K 1 1)ᴴ * K 0 0 ≠ 0 := by
      intro h0; apply hQeq
      apply proj_eq_of_trace_complement_mul_eq_zero (Qm 0 0) (Qm 1 0)
        (hQm_props 0 0).1 (hQm_props 0 0).2.1 (hQm_props 1 0).1 (hQm_props 1 0).2.1
      · have hComp : 1 - Qm 1 0 = Qm 1 1 := (eq_sub_of_add_eq' (hK_sum 1)).symm
        rw [hComp]; dsimp only [Qm]
        have hProd0 : K 1 1 * (K 1 1)ᴴ * (K 0 0 * (K 0 0)ᴴ) = 0 := by
          calc K 1 1 * (K 1 1)ᴴ * (K 0 0 * (K 0 0)ᴴ) = K 1 1 * ((K 1 1)ᴴ * K 0 0) * (K 0 0)ᴴ := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
        rw [hProd0, Matrix.trace_zero]
      · rw [(hQm_props 0 0).2.2, (hQm_props 1 0).2.2]
    have hK01_10_ne : (K 0 1)ᴴ * K 1 0 ≠ 0 := by
      intro h0; apply hQeq; symm
      apply proj_eq_of_trace_complement_mul_eq_zero (Qm 1 0) (Qm 0 0)
        (hQm_props 1 0).1 (hQm_props 1 0).2.1 (hQm_props 0 0).1 (hQm_props 0 0).2.1
      · have hComp : 1 - Qm 0 0 = Qm 0 1 := (eq_sub_of_add_eq' (hK_sum 0)).symm
        rw [hComp]; dsimp only [Qm]
        have hProd0 : K 0 1 * (K 0 1)ᴴ * (K 1 0 * (K 1 0)ᴴ) = 0 := by
          calc K 0 1 * (K 0 1)ᴴ * (K 1 0 * (K 1 0)ᴴ) = K 0 1 * ((K 0 1)ᴴ * K 1 0) * (K 1 0)ᴴ := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
        rw [hProd0, Matrix.trace_zero]
      · rw [(hQm_props 1 0).2.2, (hQm_props 0 0).2.2]
    have hOrthCross : ∀ (i1 i2 : Qubit) (s1 s2 : B),
        (star (f i1 0) ⬝ᵥ f i2 1) * ((K i1 0)ᴴ * K i2 1) s1 s2 = 0 := by
      intro i1 i2 s1 s2
      have hLHS : (star (f i1 0) ⬝ᵥ f i2 1) * ((K i1 0)ᴴ * K i2 1) s1 s2 =
          ∑ a : Qubit, ∑ m : Qubit × B,
            star (∑ a1' : Qubit, gt (a, m) (a1', (0, s1)) * v i1 0 a1') *
            (∑ a2' : Qubit, gt (a, m) (a2', (1, s2)) * v i2 1 a2') := by
        simp_rw [hgt_act, star_mul']
        simp only [dotProduct, Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hLHS]
      have hUn : (∑ a : Qubit, ∑ m : Qubit × B,
            star (∑ a1' : Qubit, gt (a, m) (a1', (0, s1)) * v i1 0 a1') *
            (∑ a2' : Qubit, gt (a, m) (a2', (1, s2)) * v i2 1 a2')) =
          ∑ a1' : Qubit, ∑ a2' : Qubit, star (v i1 0 a1') * (gtᴴ * gt) (a1', (0, s1)) (a2', (1, s2)) * v i2 1 a2' := by
        simp only [star_sum, star_mul', Matrix.mul_apply, Matrix.conjTranspose_apply]
        trans (∑ a : Qubit, ∑ m : Qubit × B, ∑ a1' : Qubit, ∑ a2' : Qubit,
            star (v i1 0 a1') * (star (gt (a, m) (a1', (0, s1))) * gt (a, m) (a2', (1, s2))) * v i2 1 a2')
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a1' _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a2' _ => by ring
        · rw [Finset.sum_comm]
          trans (∑ a1' : Qubit, ∑ a2' : Qubit, ∑ a : Qubit, ∑ m : Qubit × B,
              star (v i1 0 a1') * (star (gt (a, m) (a1', (0, s1))) * gt (a, m) (a2', (1, s2))) * v i2 1 a2')
          · trans (∑ m : Qubit × B, ∑ a1' : Qubit, ∑ a : Qubit, ∑ a2' : Qubit,
                star (v i1 0 a1') * (star (gt (a, m) (a1', (0, s1))) * gt (a, m) (a2', (1, s2))) * v i2 1 a2')
            · refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a1' _ => ?_
              trans (∑ m : Qubit × B, ∑ a2' : Qubit, ∑ a : Qubit,
                  star (v i1 0 a1') * (star (gt (a, m) (a1', (0, s1))) * gt (a, m) (a2', (1, s2))) * v i2 1 a2')
              · refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
              · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a2' _ => Finset.sum_comm
          · refine Finset.sum_congr rfl fun a1' _ => Finset.sum_congr rfl fun a2' _ => ?_
            rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
      rw [hUn, hgtU.1]
      apply Finset.sum_eq_zero; intro a1' _; apply Finset.sum_eq_zero; intro a2' _
      have hne : (a1', ((0 : Qubit), s1)) ≠ (a2', ((1 : Qubit), s2)) := by
        intro he; exact (by decide : (0 : Qubit) ≠ 1) (Prod.mk.inj (Prod.mk.inj he).2).1
      simp [hne]
    have hf00_11 : star (f 0 0) ⬝ᵥ f 1 1 = 0 := by
      have hEx : ∃ s1 s2 : B, ((K 0 0)ᴴ * K 1 1) s1 s2 ≠ 0 := by
        by_contra h; push_neg at h; apply hK11_00_ne
        have hAdj : ((K 0 0)ᴴ * K 1 1)ᴴ = (K 1 1)ᴴ * K 0 0 := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [← hAdj, show (K 0 0)ᴴ * K 1 1 = 0 by ext s1 s2; exact h s1 s2, Matrix.conjTranspose_zero]
      obtain ⟨s1, s2, hne⟩ := hEx
      exact (mul_eq_zero.mp (hOrthCross 0 1 s1 s2)).resolve_right hne
    have hf10_01 : star (f 1 0) ⬝ᵥ f 0 1 = 0 := by
      have hEx : ∃ s1 s2 : B, ((K 1 0)ᴴ * K 0 1) s1 s2 ≠ 0 := by
        by_contra h; push_neg at h; apply hK01_10_ne
        have hAdj : ((K 1 0)ᴴ * K 0 1)ᴴ = (K 0 1)ᴴ * K 1 0 := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [← hAdj, show (K 1 0)ᴴ * K 0 1 = 0 by ext s1 s2; exact h s1 s2, Matrix.conjTranspose_zero]
      obtain ⟨s1, s2, hne⟩ := hEx
      exact (mul_eq_zero.mp (hOrthCross 1 0 s1 s2)).resolve_right hne
    by_cases hCol : ∃ α : ℂ, f 0 0 = α • f 1 0
    · obtain ⟨α, hα⟩ := hCol
      obtain ⟨h, hh_orth, hComp⟩ :=
        first_dep_subcaseB1 g E gt rfl hgtU v w' hvw_id f K hf_norm hgt_act hf00_11 hf10_01 α hα
      exact Or.inr ⟨Qpre, h, hQpre_props, hQpre_sum, hPre_trans, hh_orth, hComp⟩
    · push_neg at hCol
      exact (first_dep_subcaseB2_cnot_killer ctx pre hMem g hgG E hEU u w hwu hu_span EB hEBU FA FB hFBU
        W_bus hWU hFrame gt rfl f K hf_norm hK_orth hgt_act hK11_00_ne hK01_10_ne hCol).elim

/-! #### Step 4.4.4: 8-Line Subspace Contradiction Closing Prefix Induction -/

/-- **Subspace Contradiction (`no_complete_transfer_of_bare_distinct_rays`):**
If a bare site-A gate `g` transports `orderProj c ↦ R c` with two non-collinear output rays
`f 0 ∦ f 1` on `orderProj 0`, then `g` CANNOT execute a complete order transfer
`g * (1_A ⊗ₖ Q c) * gᴴ = |h c⟩⟨h c| ⊗ₖ 1_M` on ANY complementary rank-`b` projections `Q 0, Q 1`! -/
private theorem no_complete_transfer_of_bare_distinct_rays {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hgU : gᴴ * g = 1 ∧ g * gᴴ = 1)
    (R : Qubit → CMatrix (Qubit × B) (Qubit × B))
    (hR : ∀ c, (R c).IsHermitian ∧ R c * R c = R c ∧ Matrix.trace (R c) = (Fintype.card B : ℂ))
    (hg_trans : ∀ c, g * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * gᴴ = (1 : CMatrix Qubit Qubit) ⊗ₖ R c)
    (u f : Qubit → Qubit → ℂ) (K : Qubit → CMatrix (Qubit × B) B)
    (hf_norm : ∀ i, star (f i) ⬝ᵥ f i = 1)
    (hf_not_col : ∀ α : ℂ, f 0 ≠ α • f 1)
    (hK_iso : ∀ i, (K i)ᴴ * K i = 1)
    (hg_act : ∀ i a m s, ∑ a' : Qubit, g (a, m) (a', ((0 : Qubit), s)) * u i a' = f i a * K i m s)
    (Q : Qubit → CMatrix (Qubit × B) (Qubit × B))
    (hQ : ∀ c, (Q c).IsHermitian ∧ Q c * Q c = Q c ∧ Matrix.trace (Q c) = (Fintype.card B : ℂ))
    (hQ_sum : Q 0 + Q 1 = 1)
    (h : Qubit → Qubit → ℂ)
    (hh_orth : ∀ c d, star (h c) ⬝ᵥ h d = if c = d then 1 else 0)
    (hComp : ∀ c, g * ((1 : CMatrix Qubit Qubit) ⊗ₖ Q c) * gᴴ =
      Matrix.vecMulVec (h c) (star (h c)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) :
    False := by
  -- Step 1: Conjugate (1 ⊗ R 0) * (|h 0⟩⟨h 0| ⊗ 1) = |h 0⟩⟨h 0| ⊗ R 0 back by gᴴ · g!
  have hPull : ((1 : CMatrix Qubit Qubit) ⊗ₖ (orderProj (B := B) 0 * Q 0)) =
      gᴴ * (Matrix.vecMulVec (h 0) (star (h 0)) ⊗ₖ R 0) * g := by
    have hProd : ((1 : CMatrix Qubit Qubit) ⊗ₖ R 0) *
        (Matrix.vecMulVec (h 0) (star (h 0)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
        Matrix.vecMulVec (h 0) (star (h 0)) ⊗ₖ R 0 := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [← hProd, ← hg_trans 0, ← hComp 0]
    calc (1 ⊗ₖ (orderProj 0 * Q 0))
        = (1 ⊗ₖ orderProj 0) * (1 ⊗ₖ Q 0) := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      _ = (gᴴ * g) * (1 ⊗ₖ orderProj 0) * (gᴴ * g) * (1 ⊗ₖ Q 0) * (gᴴ * g) := by
            rw [hgU.1, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
      _ = gᴴ * (g * (1 ⊗ₖ orderProj 0) * gᴴ * (g * (1 ⊗ₖ Q 0) * gᴴ)) * g := by simp only [Matrix.mul_assoc]
  have hComm_PQ : orderProj (B := B) 0 * Q 0 = Q 0 * orderProj (B := B) 0 := by
    have hH : (Matrix.vecMulVec (h 0) (star (h 0)) ⊗ₖ R 0)ᴴ = Matrix.vecMulVec (h 0) (star (h 0)) ⊗ₖ R 0 := by
      rw [Matrix.conjTranspose_kronecker, (hR 0).1.eq]; congr 1
      ext x y; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    have hAdj := congrArg Matrix.conjTranspose hPull
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (orderProj_herm 0).eq, (hQ 0).1.eq, hH, ← Matrix.mul_assoc, ← hPull] at hAdj
    ext m1 m2
    simpa [Matrix.kroneckerMap_apply] using (congrFun (congrFun hAdj (0, m1)) (0, m2)).symm
  -- Step 2: 2 * Tr(orderProj 0 * Q 0) = b ≠ 0 ⟹ orderProj 0 * Q 0 ≠ 0!
  have hPQ_ne : orderProj (B := B) 0 * Q 0 ≠ 0 := by
    intro h0
    have hT := congrArg Matrix.trace hPull
    rw [h0, Matrix.kronecker_zero, Matrix.trace_zero] at hT
    have hRHS : Matrix.trace (gᴴ * (Matrix.vecMulVec (h 0) (star (h 0)) ⊗ₖ R 0) * g) = (Fintype.card B : ℂ) := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hgU.2, Matrix.one_mul, trace_kronecker_eq,
        trace_vecMulVec_self, hh_orth 0 0, if_pos rfl, one_mul, (hR 0).2.2]
    rw [hRHS] at hT
    exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hT.symm
  -- Step 3: Pick a nonzero column v of orderProj 0 * Q 0!
  have hExCol : ∃ m0 m1 : Qubit × B, (orderProj (B := B) 0 * Q 0) m0 m1 ≠ 0 := by
    by_contra h'; push_neg at h'; apply hPQ_ne; ext m0 m1; exact h' m0 m1
  obtain ⟨m0, m1, hm0_ne⟩ := hExCol
  let v : (Qubit × B) → ℂ := fun m => (orderProj (B := B) 0 * Q 0) m m1
  have hv_order : ∀ s : B, v (1, s) = 0 := fun s => by
    dsimp only [v]; simp only [Matrix.mul_apply, orderProj, Matrix.diagonal_apply]
    apply Finset.sum_eq_zero; intro x _; simp
  let v0 : B → ℂ := fun s => v (0, s)
  have hv0_ne : v0 ≠ 0 := by
    intro h0; apply hm0_ne
    rcases m0 with ⟨c0, s0⟩
    rcases qubit_eq_0_or_1 c0 with rfl | rfl
    · exact congrFun h0 s0
    · exact hv_order s0
  have hv_Q1 : (Q 1).mulVec v = 0 := by
    have hQ10 : Q 1 * Q 0 = 0 := by
      have h1 : Q 1 = 1 - Q 0 := eq_sub_of_add_eq' hQ_sum
      rw [h1, Matrix.sub_mul, Matrix.one_mul, (hQ 0).2.1, sub_self]
    have hProd0 : Q 1 * (orderProj (B := B) 0 * Q 0) = 0 := by
      rw [hComm_PQ, ← Matrix.mul_assoc, hQ10, Matrix.zero_mul]
    ext m
    have hE := congrFun (congrFun hProd0 m) m1
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, v] using hE
  -- Step 4: For each i = 0, 1, compute g *ᵥ (u i ⊗ v) = f i ⊗ (K i *ᵥ v0), and apply |h 1⟩⟨h 1| ⊗ 1_M = 0!
  have hOrth_h1 : ∀ i : Qubit, star (h 1) ⬝ᵥ f i = 0 := by
    intro i
    let ψ_in : Qubit × (Qubit × B) → ℂ := fun ⟨a', m'⟩ => u i a' * v m'
    have hOut : ∀ a m, (g.mulVec ψ_in) (a, m) = f i a * ((K i).mulVec v0) m := by
      intro a m
      simp only [Matrix.mulVec, dotProduct, ψ_in, Fintype.sum_prod_type]
      trans (∑ s : B, (∑ a' : Qubit, g (a, m) (a', (0, s)) * u i a') * v0 s)
      · rw [Finset.sum_comm]; rw [Fin.sum_univ_two]
        have h10 : ∑ x : Qubit, ∑ y : B, g (a, m) (x, (1, y)) * (u i x * v (1, y)) = 0 := by
          apply Finset.sum_eq_zero; intro x _; apply Finset.sum_eq_zero; intro y _
          rw [hv_order y, mul_zero, mul_zero]
        rw [h10, add_zero, Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a' _ => by dsimp only [v0]; ring
      · simp_rw [hg_act, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
    have hKill : (Matrix.vecMulVec (h 1) (star (h 1)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))).mulVec (g.mulVec ψ_in) = 0 := by
      rw [Matrix.mulVec_mulVec, ← hComp 1]
      have hAssoc : g * ((1 : CMatrix Qubit Qubit) ⊗ₖ Q 1) * gᴴ * g = g * ((1 : CMatrix Qubit Qubit) ⊗ₖ Q 1) := by
        calc g * (1 ⊗ₖ Q 1) * gᴴ * g = g * (1 ⊗ₖ Q 1) * (gᴴ * g) := by simp only [Matrix.mul_assoc]
          _ = g * (1 ⊗ₖ Q 1) := by rw [hgU.1, Matrix.mul_one]
      rw [hAssoc, ← Matrix.mulVec_mulVec]
      have hIn0 : ((1 : CMatrix Qubit Qubit) ⊗ₖ Q 1).mulVec ψ_in = 0 := by
        ext ⟨a, m⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, ψ_in, Pi.zero_apply]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
        · simp only [ite_true, one_mul]
          trans (u i a * ((Q 1).mulVec v) m)
          · simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m' _ => by ring
          · rw [hv_Q1]; simp
        · intro a' _ ha'; apply Finset.sum_eq_zero; intro m' _; simp [Ne.symm ha']
        · intro h'; exact (h' (Finset.mem_univ a)).elim
      rw [hIn0, Matrix.mulVec_zero]
    -- Since K i is an isometry and v0 ≠ 0, (K i).mulVec v0 ≠ 0!
    have hKv_ne : (K i).mulVec v0 ≠ 0 := by
      intro h0; apply hv0_ne
      calc v0 = ((K i)ᴴ * K i).mulVec v0 := by rw [hK_iso i, Matrix.one_mulVec]
        _ = (K i)ᴴ.mulVec ((K i).mulVec v0) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hExM : ∃ m : Qubit × B, ((K i).mulVec v0) m ≠ 0 := by
      by_contra h'; push_neg at h'; apply hKv_ne; ext m; exact h' m
    obtain ⟨m, hm_ne⟩ := hExM
    obtain ⟨a, ha_ne⟩ := exists_nonzero_of_star_dot_self_eq_one (h 1) (hh_orth 1 1)
    have hE := congrFun hKill (a, m)
    have hEval : ((Matrix.vecMulVec (h 1) (star (h 1)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))).mulVec (g.mulVec ψ_in)) (a, m) =
        h 1 a * (star (h 1) ⬝ᵥ f i) * ((K i).mulVec v0) m := by
      let kv : ℂ := ((K i).mulVec v0) m
      change ((Matrix.vecMulVec (h 1) (star (h 1)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))).mulVec (g.mulVec ψ_in)) (a, m) =
        h 1 a * (star (h 1) ⬝ᵥ f i) * kv
      trans (∑ a' : Qubit, h 1 a * star (h 1 a') * (g.mulVec ψ_in) (a', m))
      · rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single m]
        · simp [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply]
        · intro m' _ hm'; simp [Matrix.kroneckerMap_apply, Ne.symm hm']
        · intro h'; exact (h' (Finset.mem_univ m)).elim
      · simp_rw [hOut, show ((K i).mulVec v0) m = kv from rfl, dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a' _ => by ring
    rw [hEval, Pi.zero_apply] at hE
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hE).resolve_right hm_ne)).resolve_left ha_ne
  -- Step 5: Both f 0 and f 1 are orthogonal to h 1 in ℂ^2 ⟹ f 0 = α • f 1!
  have hSpan_h0 : ∀ i : Qubit, f i = (star (h 0) ⬝ᵥ f i) • h 0 := by
    intro i
    let H : CMatrix Qubit Qubit := Matrix.of fun a d => h d a
    have hH1 : Hᴴ * H = 1 := by
      ext d1 d2; simpa [H, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.one_apply] using hh_orth d1 d2
    have hH2 : H * Hᴴ = 1 := mul_eq_one_comm.mp hH1
    ext a
    have h1 : f i a = ∑ b : Qubit, (H * Hᴴ) a b * f i b := by
      rw [hH2, Finset.sum_eq_single a]; simp; intro b _ hb; simp [Ne.symm hb]; intro h'; exact (h' (Finset.mem_univ a)).elim
    rw [h1]
    simp only [H, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_two]
    have h0 := hOrth_h1 i; simp only [dotProduct, Pi.star_apply, Fin.sum_univ_two] at h0 ⊢
    linear_combination h 1 a * h0
  have h1_ne : star (h 0) ⬝ᵥ f 1 ≠ 0 := by
    intro hz
    have hf10 : f 1 = 0 := by rw [hSpan_h0 1, hz, zero_smul]
    have h1 := hf_norm 1; rw [hf10] at h1; simp [dotProduct] at h1
  apply hf_not_col ((star (h 0) ⬝ᵥ f 0) / (star (h 0) ⬝ᵥ f 1))
  calc f 0 = (star (h 0) ⬝ᵥ f 0) • h 0 := hSpan_h0 0
    _ = ((star (h 0) ⬝ᵥ f 0) / (star (h 0) ⬝ᵥ f 1)) • ((star (h 0) ⬝ᵥ f 1) • h 0) := by
          rw [smul_smul, div_mul_cancel₀ _ h1_ne]
    _ = ((star (h 0) ⬝ᵥ f 0) / (star (h 0) ⬝ᵥ f 1)) • f 1 := by rw [← hSpan_h0 1]

/-- **Non-Product Prefix Induction (`nonproduct_word_transports_order_prefixes`):**
For ANY non-product `.qft` `QFTContext B`, EVERY local circuit `word` whose letters lie in `ctx.G`
satisfies `TransportsOrderPrefixes word`! -/
theorem nonproduct_word_transports_order_prefixes {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (hNotProd : ¬ IsProductState ctx.ω.matrix)
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G) :
    TransportsOrderPrefixes word := by
  -- Helper: any bare site-A letter in ctx.G transports order with distinct rays f 0 ∦ f 1!
  have hBareA : ∀ (c' : QFTContext B), ¬ IsProductState c'.ω.matrix →
      ∀ (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))), localLiftA g ∈ c'.G →
      ∃ (R : Qubit → CMatrix (Qubit × B) (Qubit × B))
        (u : Qubit → Qubit → ℂ) (f : Qubit → Qubit → ℂ) (K : Qubit → CMatrix (Qubit × B) B),
        (∀ c, (R c).IsHermitian ∧ R c * R c = R c ∧ Matrix.trace (R c) = (Fintype.card B : ℂ)) ∧
        (∀ c, g * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj (B := B) c) * gᴴ = (1 : CMatrix Qubit Qubit) ⊗ₖ R c) ∧
        (∀ i, star (f i) ⬝ᵥ f i = 1) ∧
        (∀ α : ℂ, f 0 ≠ α • f 1) ∧
        (∀ i, (K i)ᴴ * K i = 1) ∧
        (∀ i a m s, ∑ a' : Qubit, g (a, m) (a', ((0 : Qubit), s)) * u i a' = f i a * K i m s) := by
    intro c' hNP' g hgG
    have hNilTrans : TransportsOrderPrefixes ([] : List (LocalLetter B)) := by
      intro k hk; have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0
      refine ⟨orderProj, orderProj_herm, fun c => by rw [orderProj_mul, if_pos rfl], orderProj_add_sum,
        trace_orderProj_self 0, fun c => by simp [localCircuit]⟩
    rcases first_departure_dichotomy c' hNP' [] (fun _ h => (List.not_mem_nil h).elim) hNilTrans g hgG with
      ⟨_, hBonus⟩ | ⟨Q, h, _, _, hPre, hh_orth, hComp⟩
    · exact hBonus rfl
    · exfalso
      have hQ_eq : ∀ c, Q c = orderProj (B := B) c := fun c => by
        have h1 := hPre c; simp only [localCircuit, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at h1
        ext m1 m2; simpa [Matrix.kroneckerMap_apply] using (congrFun (congrFun h1 ((0, 0), m1)) ((0, 0), m2)).symm
      exact p7006_no_bare_complete_transfer c' hNP' g hgG h hh_orth (fun c => by rw [← hQ_eq c]; exact hComp c)
  -- Helper: advancing one site-A letter preserves TransportsOrder!
  have hStepA : ∀ (c' : QFTContext B), ¬ IsProductState c'.ω.matrix →
      ∀ (pre : List (LocalLetter B)), (∀ l ∈ pre, l.toMatrix ∈ c'.G) → TransportsOrderPrefixes pre →
      ∀ (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))), localLiftA g ∈ c'.G →
      TransportsOrder (localLiftA g * localCircuit pre) := by
    intro c' hNP' pre hPreMem hPreTrans g hgG
    rcases first_departure_dichotomy c' hNP' pre hPreMem hPreTrans g hgG with
      ⟨hT, _⟩ | ⟨Q, h, hQ, hQ_sum, _, hh_orth, hComp⟩
    · exact hT
    · exfalso
      obtain ⟨R, u, f, K, hR, hg_trans, hf_norm, hf_not_col, hK_iso, hg_act⟩ := hBareA c' hNP' g hgG
      exact no_complete_transfer_of_bare_distinct_rays g (localLiftA_unitary_of_mem_G c' g hgG)
        R hR hg_trans u f K hf_norm hf_not_col hK_iso hg_act Q hQ hQ_sum h hh_orth hComp
  -- Helper: TransportsOrder and ¬ IsProductState are preserved by swap!
  have hNotProd_swap : ¬ IsProductState ctx.swap.ω.matrix := by
    rintro ⟨rB, rA, hrB, hrA, htrB, htrA, hEq⟩
    apply hNotProd
    refine ⟨rA, rB, hrA, hrB, htrA, htrB, ?_⟩
    have h := congrArg swapPathMatrix hEq
    change swapPathMatrix (swapPathMatrix ctx.ω.matrix) = _ at h
    rw [swapPathMatrix_involutive, swapPathMatrix_kronecker] at h; exact h
  have hTrans_swap : ∀ W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)),
      TransportsOrder W → TransportsOrder (swapWholeMatrix W) := by
    rintro W ⟨Q, hQH, hQ2, hQsum, hQtr, hW⟩
    refine ⟨Q, hQH, hQ2, hQsum, hQtr, fun c => ?_⟩
    have h1 := congrArg swapWholeMatrix (hW c)
    rw [swapWholeMatrix_mul, swapWholeMatrix_mul, swapWholeMatrix_conjTranspose] at h1
    have hSW_kron : ∀ M : CMatrix (Qubit × B) (Qubit × B),
        swapWholeMatrix ((1 : CMatrix Path Path) ⊗ₖ M) = (1 : CMatrix Path Path) ⊗ₖ M := by
      intro M; ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      simp only [swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply, Equiv.prodCongr_apply,
        Equiv.prodComm_apply, Equiv.refl_apply, Prod.map_apply, Prod.swap_prod_mk,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
    rw [hSW_kron, hSW_kron] at h1; exact h1
  -- Main prefix induction on word!
  induction word using List.reverseRecOn with
  | nil =>
    intro k hk; have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0
    refine ⟨orderProj, orderProj_herm, fun c => by rw [orderProj_mul, if_pos rfl], orderProj_add_sum,
      trace_orderProj_self 0, fun c => by simp [localCircuit]⟩
  | append_singleton pre l ih =>
    have hPreMem : ∀ x ∈ pre, x.toMatrix ∈ ctx.G := fun x hx => hMem x (List.mem_append_left [l] hx)
    have hPreTrans : TransportsOrderPrefixes pre := ih hPreMem
    have hlMem : l.toMatrix ∈ ctx.G := hMem l (List.mem_append_right pre (List.mem_singleton_self l))
    intro k hk
    by_cases hle : k ≤ pre.length
    · rw [List.take_append_of_le_length hle]; exact hPreTrans k hle
    · have hk_eq : k = (pre ++ [l]).length := by simp at hk ⊢; omega
      rw [hk_eq, List.take_length, localCircuit_append, show localCircuit [l] = l.toMatrix by simp [localCircuit]]
      cases l with
      | siteA g => exact hStepA ctx hNotProd pre hPreMem hPreTrans g hlMem
      | siteB h =>
        -- Swap to site A via ctx.swap!
        have hSwapMem : ∀ x ∈ pre.map LocalLetter.swap, x.toMatrix ∈ ctx.swap.G := by
          intro x hx; rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
          change swapWholeMatrix x0.swap.toMatrix ∈ ctx.G
          have hEq : swapWholeMatrix x0.swap.toMatrix = x0.toMatrix := by
            cases x0 with
            | siteA U => exact localLiftB_swap U
            | siteB U => exact localLiftA_swap U
          rw [hEq]; exact hPreMem x0 hx0
        have hSwapTrans : TransportsOrderPrefixes (pre.map LocalLetter.swap) := by
          intro j hj; rw [List.length_map] at hj
          rw [← List.map_take, ← localCircuit_swap]
          exact hTrans_swap _ (hPreTrans j hj)
        have hhSwapMem : localLiftA h ∈ ctx.swap.G := by
          change swapWholeMatrix (localLiftA h) ∈ ctx.G
          rw [localLiftA_swap]; exact hlMem
        have hSwT := hStepA ctx.swap hNotProd_swap (pre.map LocalLetter.swap) hSwapMem hSwapTrans h hhSwapMem
        have hBack := hTrans_swap _ hSwT
        rw [swapWholeMatrix_mul, localLiftA_swap, ← localCircuit_swap, swapWholeMatrix_involutive] at hBack
        exact hBack

/-- **Section 4 Master Theorem (`nonproduct_terminal_separable`):**
For ANY non-product `.qft` `QFTContext B` (operator-Schmidt rank 2, 3, or 4), and ANY local
circuit `word` whose letters belong to `ctx.G`, the terminal AB marginal on ANY PSD mediator
input `ρM` is separable (`IsPSDProductSum`)! -/
theorem nonproduct_terminal_separable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B) (hNotProd : ¬ IsProductState ctx.ω.matrix)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    IsPSDProductSum (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ)) :=
  qft_transported_order_separable ctx word hMem
    (nonproduct_word_transports_order_prefixes ctx hNotProd word hMem) ρM hρM

end QFTNonProductPrefixInduction

/-! ### Section 5: Master Assembly — Complete Unconditional Closure of the `.qft` Branch -/

/-- **Complete Constant-Field Terminal Separability (`qft_context_terminal_separable`):**
For EVERY `.qft` `QFTContext B` (product OR non-product — ALL operator-Schmidt ranks 1, 2, 3, 4!),
and EVERY local circuit `word` whose letters belong to `ctx.G`, the terminal AB marginal on EVERY
PSD mediator input `ρM` is a finite sum of PSD product matrices (`IsPSDProductSum`, hence PPT)! -/
theorem qft_context_terminal_separable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QFTContext B)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    IsPSDProductSum (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ)) := by
  by_cases hProd : IsProductState ctx.ω.matrix
  · obtain ⟨rA, rB, hrA, hrB, hrA_tr, hrB_tr, hEq⟩ := hProd
    exact qft_product_terminal_separable ctx rA rB hrA hrB hrA_tr hrB_tr hEq word hMem ρM hρM
  · exact nonproduct_terminal_separable ctx hProd word hMem ρM hρM

/-- **Headline `.qft` Branch Exclusion (`headline_shadowG_not_qft`):**
NO model `m` satisfying the literal headline comparator bundle `m ∈ B (OriginalDisjointControl.row kappa)`
and `ShadowGPredicate m` can have `m.core.background = .qft`! -/
theorem headline_shadowG_not_qft (kappa : Comparator) (m : Model)
    (hB : m ∈ B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) :
    m.core.background ≠ .qft := by
  intro hBg
  have hData := headline_shadowG_data kappa m hB hG
  obtain ⟨rest, hrest, e, ctx, wordLetters, _, hMem, _, hOutEq⟩ :=
    qft_model_to_context kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  have hSep : IsPSDProductSum (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix := by
    rw [← hOutEq]
    exact qft_context_terminal_separable ctx wordLetters hMem
      (m.point.mediator.reindex e).matrix (m.point.mediator.reindex e).positive
  exact not_gie_of_ppt _ (isPSDProductSum_ppt hSep) hData.gie_pos

/-- **Headline Background Collapse to `.quantum` (`headline_shadowG_background_quantum`):**
EVERY model `m` satisfying `m ∈ B (OriginalDisjointControl.row kappa)` and `ShadowGPredicate m`
MUST have `m.core.background = .quantum`! -/
theorem headline_shadowG_background_quantum (kappa : Comparator) (m : Model)
    (hB : m ∈ B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) :
    m.core.background = .quantum :=
  (headline_shadowG_data kappa m hB hG).background_q_or_qft.resolve_right
    (headline_shadowG_not_qft kappa m hB hG)

end SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
