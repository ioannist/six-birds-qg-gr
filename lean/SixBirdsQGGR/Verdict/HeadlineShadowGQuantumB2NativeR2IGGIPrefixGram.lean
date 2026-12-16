import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIDoubleFaceSpectral

/-! # Literal-Orbit Prefix-Gram Split, Douglas Contractive Factorization, and Unconditional Asymmetric / Both-Low Subfamily Closures for `V2.V.ROWS.Q.2.IGGI_A`

**Wave:** `WAVE-20261201-IGGI-A-LITERAL-ORBIT-PREFIX-GRAM-NEON`
**Leaf:** `V2.V.ROWS.Q.2.IGGI_A` (`w = 8.0`)
**Route:** `ROUTE-B2-R2-IGGI-LITERAL-ORBIT-PREFIX-GRAM`

## Architecture & Scope (Universal over arbitrary finite nonempty `B`, faithful AND singular `ω`)

1. **Section 1 — Exact Symmetric / Antisymmetric Partial-Transpose Gram Split (`G_+(v)`, `G_-(v)`) &
   Finite-Dimensional Douglas Contractive Factorization Law:**
   - Using ONLY `Ω := Classification.partialTranspose ctx.ω.matrix ⪰ 0` (from `ctx.hSep`, valid for
     BOTH faithful and singular `ω`, including `rk(ω) ≠ rk(ω^{Γ_B})`!), decomposes every terminal
     block `matterBlock ctx.T r i` in the real Bob matrix-unit basis `E_{b₁, b₂}` and defines exact
     PSD Gram matrices `ptGramPlus ctx v ⪰ 0` and `ptGramMinus ctx v ⪰ 0` (requiring ZERO square roots
     in exact `ℚ(i)` computation!).
   - Proves the **exact quadratic-form and full matrix identities**:
     - `shiftedMarginPencil ctx H v = (11 / 1000 : ℂ) • 1 + ptGramPlus ctx v - ptGramMinus ctx v`,
     - `shiftedMarginPencilSector ctx H f s v = (11 / 1000 : ℂ) • 1 + G_+(v)|_s - G_-(v)|_s`,
     - `D_v + β_v • H_sec = (11 / 1000 : ℂ) • 1 + G_+(v)|_s - G_-(v)|_s`.
   - Proves the **independent finite-dimensional Douglas Contractive Factorization Law**
     (`posSemidef_sub_iff_exists_contraction`): for arbitrary finite index types and complex matrices
     `A, B`,
     `(Aᴴ * A - Bᴴ * B).PosSemidef ↔ ∃ C, (1 - Cᴴ * C).PosSemidef ∧ B = C * A`.
   - Builds the stacked `Ω^{1/2}`-weighted operators `shiftedSymOp` (`√(11/1000) I ⊕ F_+`) and
     `antiSymOp` (`F_-`) and proves the **exact bidirectional equivalence with Module #133's Exit CS**
     at literal `11 / 1000` (`exitCS_iff_exists_contraction`).

2. **Section 2 — Zero-Deficit Exit-CS Bridge Directly Into Module #133 (`DoubleFaceSpectral.lean:2421`):**
   - `quantum_strict_b2_r2_iggi_cross_not_gie_of_contractive_factorization` and
     `quantum_strict_b2_r2_iggi_cross_not_gie_of_gram_split_posSemidef`:
     discharges `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` directly
     through Exit CS of `quantum_strict_b2_r2_iggi_cross_not_gie_of_doubleFace_primal_or_spectral`
     at literal `11 / 1000` with ZERO deficit and ZERO weakened `DF-Primal` quantifier!

3. **Section 3 — Exact 1-Letter Prefix-Recurrence Kraus Block Transport & Cayley–Hamilton `g D^n`
   (`n = 0..3`) Below-Raw-Rank-4 Slice Stabilization:**
   - Exact left- and right-multiplication block recurrences (`matterBlock_localLiftA_mul`,
     `matterBlock_localLiftB_mul`, `matterBlock_mul_localLiftA`, `matterBlock_mul_localLiftB`,
     plus bus-factored `matterBlock_localLiftA_kron` / `matterBlock_localLiftB_kron`).
   - Exact `M_2(ℂ)` Cayley–Hamilton theorem (`mat2_sq_eq_trace_mul_sub_det`,
     `mat2_pow_mem_span_one_self`) and exact `n = 0..3` stabilization of clock-twisted matter slices
     (`clockTwisted_slice_mem_span_le_three`).

4. **Section 4 — NEW UNCONDITIONAL SUBFAMILY CLOSURES (ZERO Exit Hypotheses, Strictly Generalizing
   Module #127's Two-Sided `7 ≤ hrA ∧ 7 ≤ hrB` Theorem!):**
   - **U1 (`quantum_strict_b2_r2_iggi_cross_not_gie_of_hasSectorRowFactored` &
     `..._of_hasRowFactoredBob_or_Alice`):** Any strict-B2 cross-order model whose terminal rows
     factor with a common Bob or common Alice factor per row on each reached sign sector closes
     unconditionally at `11 / 1000` (faithful AND singular `ω`, arbitrary finite `B`).
   - **U2A (`quantum_strict_b2_r2_iggi_cross_not_gie_of_IG_separated_word`):** Asymmetric ONE-SIDED
     `IG` closure (`hFullA ∧ 7 ≤ hrA`, ZERO rank or slice hypotheses on Site-B!) for separated words
     `word = wordA ++ wordB` (arbitrary non-monomial Site-A letters before Site-B letters).
   - **U2B (`quantum_strict_b2_r2_iggi_cross_not_gie_of_GI_separated_word`):** Exact asymmetric
     ONE-SIDED `GI` mirror (`hFullB ∧ 7 ≤ hrB`, ZERO hypotheses on Site-A!) for `word = wordB ++ wordA`.
   - **U3A / U3B (`..._of_busFactored_siteB_interleaved` & `..._of_busFactored_siteA_interleaved`):**
     BOTH-LOW arbitrary-interleaved closures (ZERO `paired_rank ≥ 7` and ZERO `hFull` on EITHER
     site — covering both-low raw-rank-4 AND below-raw-rank-4, faithful AND singular `ω`!) whenever
     all letters on one site are bus-factored (`U ⊗ₖ V` with arbitrary non-monomial `V`) while the
     opposite site has completely unrestricted local letters!

5. **Section 5 — Same-Layout Master Entrypoint (`quantum_strict_b2_r2_iggi_cross_not_gie_prefixGram_master`):**
   - Extracts once via `quantum_model_to_context_full_alphabet_with_order` (`DoubleFaceSpectral.lean:104`)
     and dispatches U1–U3 unconditionally while exposing the single remaining unpaid child
     `Child-IGGI-Uniform-Prefix-Contraction` honestly with zero FS1 hiding.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIPrefixGram

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR12Close HeadlineShadowGQuantumB2NativeR12Master
open HeadlineShadowGQuantumB2NativeR1MixedFinish
open HeadlineShadowGQuantumB2NativeR2CloseAll
open HeadlineShadowGQuantumB2NativeR2NoCrossMonomial
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR2IGGIOpAnn
open HeadlineShadowGQuantumB2NativeR2IGGICommutantGuard
open HeadlineShadowGQuantumB2NativeR2IGGIFinal
open HeadlineShadowGQuantumB2NativeR2IGGIComparisonCone
open HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil
open HeadlineShadowGQuantumB2NativeR2IGGISupportRed
open HeadlineShadowGQuantumB2NativeR2IGGIInverseOrbit
open HeadlineShadowGQuantumB2NativeR2IGGIDualMargin
open HeadlineShadowGQuantumB2NativeR2IGGIDoubleFaceSpectral

open private matterBlock from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)

/-! ## Section 1: Exact Symmetric / Antisymmetric PT Gram Split (`G_+(v)`, `G_-(v)`) &
    Finite-Dimensional Douglas Contractive Factorization Law -/

section GramSplitAndDouglas

/-- Partial transpose of any separable matrix is PSD (`ctx.hSep` → `Ω = ω^{Γ_B} ⪰ 0`, valid for
both faithful and singular `ω`). -/
theorem partialTranspose_posSemidef_of_separable {M : Matter}
    (hSep : Classification.SeparableMatrix M) :
    (Classification.partialTranspose M).PosSemidef := by
  obtain ⟨n, p, α, β, hp, _, hM⟩ := hSep
  rw [hM]
  have hSum :
      Classification.partialTranspose
          (∑ k : Fin n, p k • ((α k).matrix ⊗ₖ (β k).matrix)) =
        ∑ k : Fin n, p k • ((α k).matrix ⊗ₖ (β k).matrix.transpose) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [Classification.partialTranspose, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, Matrix.transpose_apply]
  rw [hSum]
  have hTerm (k : Fin n) : (p k • ((α k).matrix ⊗ₖ (β k).matrix.transpose)).PosSemidef := by
    have hα : (α k).matrix.PosSemidef := (α k).positive
    have hβt : (β k).matrix.transpose.PosSemidef := (β k).positive.transpose
    exact (hα.kronecker hβt).smul (hp k)
  have hFin (s : Finset (Fin n)) :
      (∑ k ∈ s, p k • ((α k).matrix ⊗ₖ (β k).matrix.transpose)).PosSemidef := by
    induction s using Finset.induction_on with
    | empty => simpa using Matrix.PosSemidef.zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hTerm a).add ih
  exact hFin Finset.univ

private lemma vecMulVec_star_psd {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (Matrix.vecMulVec v (star v)).PosSemidef := by
  have hH : (Matrix.vecMulVec v (star v)).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, star_mul', mul_comm]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun x => ?_⟩
  have hEq : star x ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ x) =
      star (star v ⬝ᵥ x) * (star v ⬝ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum,
      star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hEq]
  have hNN : (0 : ℝ) ≤ (star v ⬝ᵥ x).re * (star v ⬝ᵥ x).re + (star v ⬝ᵥ x).im * (star v ⬝ᵥ x).im :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  exact Complex.nonneg_iff.mpr ⟨by simpa [Complex.star_def, Complex.mul_re] using hNN,
    by simp [Complex.mul_im]; ring⟩

/-- Two Hermitian matrices over `ℂ` with identical quadratic forms on all vectors are equal. -/
theorem hermitian_eq_of_quadForm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₁ M₂ : CMatrix ι ι} (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian)
    (hQ : ∀ z : ι → ℂ, star z ⬝ᵥ (M₁ *ᵥ z) = star z ⬝ᵥ (M₂ *ᵥ z)) :
    M₁ = M₂ := by
  let D : CMatrix ι ι := M₁ - M₂
  have hDh : D.IsHermitian := h₁.sub h₂
  have hDQ : ∀ z : ι → ℂ, star z ⬝ᵥ (D *ᵥ z) = 0 := by
    intro z
    have hsub : star z ⬝ᵥ (D *ᵥ z) = star z ⬝ᵥ (M₁ *ᵥ z) - star z ⬝ᵥ (M₂ *ᵥ z) := by
      simp [D, Matrix.sub_mulVec, dotProduct_sub]
    rw [hsub, hQ z, sub_self]
  have hDiag (i : ι) : D i i = 0 := by
    have h := hDQ (Pi.single i (1 : ℂ))
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
  ext i j
  by_cases hij : i = j
  · subst hij
    have h0 := hDiag i
    simp only [D, Matrix.sub_apply, sub_eq_zero] at h0
    exact h0
  · let ei : ι → ℂ := Pi.single i (1 : ℂ)
    let ej : ι → ℂ := Pi.single j (1 : ℂ)
    have hPolar (c : ℂ) :
        star (ei + c • ej) ⬝ᵥ (D *ᵥ (ei + c • ej)) =
        c * D i j + star c * D j i := by
      have hQuad : ∀ a b : ι,
          star (Pi.single a (1 : ℂ) : ι → ℂ) ⬝ᵥ (D *ᵥ (Pi.single b (1 : ℂ) : ι → ℂ)) = D a b := by
        intro a b
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      calc
        star (ei + c • ej) ⬝ᵥ (D *ᵥ (ei + c • ej))
            = (star ei + star c • star ej) ⬝ᵥ (D *ᵥ ei + c • (D *ᵥ ej)) := by
              rw [star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
        _ = star ei ⬝ᵥ (D *ᵥ ei) + c * (star ei ⬝ᵥ (D *ᵥ ej)) +
            star c * (star ej ⬝ᵥ (D *ᵥ ei)) +
            (star c * c) * (star ej ⬝ᵥ (D *ᵥ ej)) := by
              simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
                smul_eq_mul]
              ring
        _ = D i i + c * D i j + star c * D j i + (star c * c) * D j j := by
              rw [hQuad i i, hQuad i j, hQuad j i, hQuad j j]
        _ = c * D i j + star c * D j i := by
              rw [hDiag i, hDiag j]; ring
    have h1 : D i j + D j i = 0 := by
      have h := hDQ (ei + (1 : ℂ) • ej)
      rw [hPolar 1] at h
      simpa using h
    have hI : Complex.I * D i j - Complex.I * D j i = 0 := by
      have h := hDQ (ei + Complex.I • ej)
      rw [hPolar Complex.I] at h
      have hStarI : star Complex.I = -Complex.I := by simp
      rw [hStarI] at h
      simpa [sub_eq_add_neg] using h
    have hDij : D i j = 0 := by
      have h2 : Complex.I * (D i j + D j i) + (Complex.I * D i j - Complex.I * D j i) = 0 := by
        rw [h1, hI]; ring
      have h3 : (2 * Complex.I) * D i j = 0 := by linear_combination h2
      have hne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
      exact (mul_eq_zero.mp h3).resolve_left hne
    simp only [D, Matrix.sub_apply, sub_eq_zero] at hDij
    exact hDij

private lemma quadForm_conjTranspose_mul_self
    {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (M : CMatrix ι κ) (x : κ → ℂ) :
    star x ⬝ᵥ ((Mᴴ * M) *ᵥ x) = ∑ a : ι, star ((M *ᵥ x) a) * (M *ᵥ x) a := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have hVec : Matrix.vecMul (star x) Mᴴ = star (M *ᵥ x) := by
    ext a
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
      star_mul', mul_comm]
  rw [hVec]
  rfl

private lemma euclideanSpace_norm_sq_eq_star_sum
    {ι : Type*} [Fintype ι] (y : EuclideanSpace ℂ ι) :
    ((‖y‖ ^ 2 : ℝ) : ℂ) = ∑ a : ι, star (y a) * y a := by
  rw [EuclideanSpace.norm_sq_eq]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ((‖y a‖ ^ 2 : ℝ) : ℂ) = (Complex.normSq (y a) : ℂ) := by
    rw [Complex.normSq_eq_norm_sq]
  have h2 : (Complex.normSq (y a) : ℂ) = star (y a) * y a := by
    apply Complex.ext
    · simp [Complex.normSq_apply, Complex.mul_re]
    · simp [Complex.mul_im]; ring
  have h3 : (((‖y a‖ : ℝ) : ℂ) ^ 2) = ((‖y a‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  exact h3.trans (h1.trans h2)

/-- Exact finite-dimensional **Douglas Contractive Factorization Law**:
For ANY finite index types `κ, ι₁, ι₂` and complex matrices `A : CMatrix ι₁ κ`, `B : CMatrix ι₂ κ`,
`(Aᴴ * A - Bᴴ * B).PosSemidef ↔ ∃ C : CMatrix ι₂ ι₁, (1 - Cᴴ * C).PosSemidef ∧ B = C * A`! -/
theorem posSemidef_sub_iff_exists_contraction
    {κ ι₁ ι₂ : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (A : CMatrix ι₁ κ) (B : CMatrix ι₂ κ) :
    (Aᴴ * A - Bᴴ * B).PosSemidef ↔
      ∃ C : CMatrix ι₂ ι₁, (1 - Cᴴ * C).PosSemidef ∧ B = C * A := by
  constructor
  · intro hPSD
    let eκ := WithLp.linearEquiv 2 ℂ (κ → ℂ)
    let e₁ := WithLp.linearEquiv 2 ℂ (ι₁ → ℂ)
    let e₂ := WithLp.linearEquiv 2 ℂ (ι₂ → ℂ)
    let TA : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ ι₁ :=
      e₁.symm.toLinearMap.comp ((Matrix.toLin' A).comp eκ.toLinearMap)
    let TB : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ ι₂ :=
      e₂.symm.toLinearMap.comp ((Matrix.toLin' B).comp eκ.toLinearMap)
    have hNormLe : ∀ x : EuclideanSpace ℂ κ, ‖TB x‖ ≤ ‖TA x‖ := by
      intro x
      have hPos := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPSD).2 (eκ x)
      have hSub :
          star (eκ x) ⬝ᵥ ((Aᴴ * A - Bᴴ * B) *ᵥ (eκ x)) =
            star (eκ x) ⬝ᵥ ((Aᴴ * A) *ᵥ (eκ x)) - star (eκ x) ⬝ᵥ ((Bᴴ * B) *ᵥ (eκ x)) := by
        simp [Matrix.sub_mulVec, dotProduct_sub]
      rw [hSub, quadForm_conjTranspose_mul_self A (eκ x),
        quadForm_conjTranspose_mul_self B (eκ x)] at hPos
      have hA : ∑ a : ι₁, star ((A *ᵥ eκ x) a) * (A *ᵥ eκ x) a = ((‖TA x‖ ^ 2 : ℝ) : ℂ) :=
        (euclideanSpace_norm_sq_eq_star_sum (TA x)).symm
      have hB : ∑ a : ι₂, star ((B *ᵥ eκ x) a) * (B *ᵥ eκ x) a = ((‖TB x‖ ^ 2 : ℝ) : ℂ) :=
        (euclideanSpace_norm_sq_eq_star_sum (TB x)).symm
      rw [hA, hB] at hPos
      have hSq : ‖TB x‖ ^ 2 ≤ ‖TA x‖ ^ 2 := by
        have h' := (Complex.nonneg_iff.mp hPos).1
        simp only [Complex.sub_re, Complex.ofReal_re] at h'
        linarith
      nlinarith [norm_nonneg (TA x), norm_nonneg (TB x)]
    have hKer : ∀ x₁ x₂ : EuclideanSpace ℂ κ, TA x₁ = TA x₂ → TB x₁ = TB x₂ := by
      intro x₁ x₂ hEq
      have h0 : ‖TB (x₁ - x₂)‖ ≤ ‖TA (x₁ - x₂)‖ := hNormLe (x₁ - x₂)
      rw [map_sub, map_sub, hEq, sub_self, norm_zero] at h0
      have hB0 : TB x₁ - TB x₂ = 0 := norm_le_zero_iff.mp h0
      exact sub_eq_zero.mp hB0
    let S : Submodule ℂ (EuclideanSpace ℂ ι₁) := LinearMap.range TA
    haveI : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
    let P : EuclideanSpace ℂ ι₁ →L[ℂ] S := S.orthogonalProjection
    let pre : EuclideanSpace ℂ ι₁ → EuclideanSpace ℂ κ := fun y =>
      Classical.choose (P y).2
    have hPre (y : EuclideanSpace ℂ ι₁) : TA (pre y) = (P y : EuclideanSpace ℂ ι₁) :=
      Classical.choose_spec (P y).2
    let TC : EuclideanSpace ℂ ι₁ →ₗ[ℂ] EuclideanSpace ℂ ι₂ :=
      { toFun := fun y => TB (pre y)
        map_add' := fun y₁ y₂ => by
          rw [← map_add]
          apply hKer
          rw [map_add, hPre (y₁ + y₂), hPre y₁, hPre y₂, map_add, Submodule.coe_add]
        map_smul' := fun c y => by
          rw [RingHom.id_apply, ← map_smul]
          apply hKer
          rw [map_smul, hPre (c • y), hPre y, map_smul, Submodule.coe_smul] }
    let C : CMatrix ι₂ ι₁ :=
      LinearMap.toMatrix' (e₂.toLinearMap.comp (TC.comp e₁.symm.toLinearMap))
    have hCMulVec (y : ι₁ → ℂ) : C *ᵥ y = e₂ (TC (e₁.symm y)) := by
      change Matrix.toLin' C y = _
      rw [Matrix.toLin'_toMatrix']
      rfl
    refine ⟨C, ?_, ?_⟩
    · have hHerm : (1 - Cᴴ * C).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun y => ?_⟩
      have hSub :
          star y ⬝ᵥ ((1 - Cᴴ * C) *ᵥ y) =
            star y ⬝ᵥ y - star y ⬝ᵥ ((Cᴴ * C) *ᵥ y) := by
        simp [Matrix.sub_mulVec, dotProduct_sub]
      rw [hSub, quadForm_conjTranspose_mul_self C y]
      have hY : star y ⬝ᵥ y = ((‖e₁.symm y‖ ^ 2 : ℝ) : ℂ) :=
        (euclideanSpace_norm_sq_eq_star_sum (e₁.symm y)).symm
      have hCY : ∑ b : ι₂, star ((C *ᵥ y) b) * (C *ᵥ y) b = ((‖TC (e₁.symm y)‖ ^ 2 : ℝ) : ℂ) := by
        rw [euclideanSpace_norm_sq_eq_star_sum (TC (e₁.symm y))]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hCMulVec y]; rfl
      rw [hY, hCY]
      have hStep1 : ‖TC (e₁.symm y)‖ ≤ ‖(P (e₁.symm y) : EuclideanSpace ℂ ι₁)‖ := by
        change ‖TB (pre (e₁.symm y))‖ ≤ _
        rw [← hPre (e₁.symm y)]
        exact hNormLe (pre (e₁.symm y))
      have hStep2 : ‖(P (e₁.symm y) : EuclideanSpace ℂ ι₁)‖ ≤ ‖e₁.symm y‖ := by
        -- Pythagoras: `y = P y + (y - P y)` with `P y ∈ S` and `y - P y ∈ Sᗮ`
        let w : EuclideanSpace ℂ ι₁ := e₁.symm y
        have hPyth : ‖(P w : EuclideanSpace ℂ ι₁)‖ ^ 2 + ‖w - (P w : EuclideanSpace ℂ ι₁)‖ ^ 2 = ‖w‖ ^ 2 := by
          have hSum : (P w : EuclideanSpace ℂ ι₁) + (w - (P w : EuclideanSpace ℂ ι₁)) = w := by abel
          have hOrth : inner ℂ (P w : EuclideanSpace ℂ ι₁) (w - (P w : EuclideanSpace ℂ ι₁)) = 0 := by
            have hMem : w - (P w : EuclideanSpace ℂ ι₁) ∈ Sᗮ :=
              Submodule.sub_starProjection_mem_orthogonal w
            exact (Submodule.mem_orthogonal S _).mp hMem (P w : EuclideanSpace ℂ ι₁) (P w).2
          have hNormAdd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
            (P w : EuclideanSpace ℂ ι₁) (w - (P w : EuclideanSpace ℂ ι₁)) hOrth
          rw [hSum] at hNormAdd
          linarith
        nlinarith [norm_nonneg (P w : EuclideanSpace ℂ ι₁), norm_nonneg w,
          sq_nonneg ‖w - (P w : EuclideanSpace ℂ ι₁)‖]
      have hLe : ‖TC (e₁.symm y)‖ ≤ ‖e₁.symm y‖ := le_trans hStep1 hStep2
      have hSqLe : ‖TC (e₁.symm y)‖ ^ 2 ≤ ‖e₁.symm y‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (TC (e₁.symm y)), norm_nonneg (e₁.symm y)]) hLe
      have hDiff : (0 : ℝ) ≤ ‖e₁.symm y‖ ^ 2 - ‖TC (e₁.symm y)‖ ^ 2 := sub_nonneg.mpr hSqLe
      have hCast : ((‖e₁.symm y‖ ^ 2 : ℝ) : ℂ) - ((‖TC (e₁.symm y)‖ ^ 2 : ℝ) : ℂ) =
          (((‖e₁.symm y‖ ^ 2 - ‖TC (e₁.symm y)‖ ^ 2 : ℝ)) : ℂ) := by push_cast; ring
      rw [hCast]
      exact Complex.nonneg_iff.mpr ⟨hDiff, rfl⟩
    · rw [← LinearMap.toMatrix'_toLin' B, ← LinearMap.toMatrix'_toLin' (C * A)]
      congr 1
      refine LinearMap.ext fun x => funext fun j => ?_
      change (B *ᵥ x) j = ((C * A) *ᵥ x) j
      rw [← Matrix.mulVec_mulVec, hCMulVec (A *ᵥ x)]
      have hMem : e₁.symm (A *ᵥ x) ∈ S := ⟨eκ.symm x, rfl⟩
      have hFix : (P (e₁.symm (A *ᵥ x)) : EuclideanSpace ℂ ι₁) = e₁.symm (A *ᵥ x) := by
        have h := Submodule.orthogonalProjection_mem_subspace_eq_self (K := S) ⟨e₁.symm (A *ᵥ x), hMem⟩
        exact congrArg Subtype.val h
      have hTC : TC (e₁.symm (A *ᵥ x)) = TB (eκ.symm x) := by
        change TB (pre (e₁.symm (A *ᵥ x))) = TB (eκ.symm x)
        apply hKer
        rw [hPre, hFix]
        rfl
      rw [hTC]
      rfl
  · rintro ⟨C, hC, rfl⟩
    have hFactor : Aᴴ * A - (C * A)ᴴ * (C * A) = Aᴴ * (1 - Cᴴ * C) * A := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.mul_assoc]
    rw [hFactor]
    exact hC.conjTranspose_mul_mul_same A

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Bob-basis Kraus coefficient operator `U_{r, μ, ν}(v) : Path × Label B` (for `μ = (b₁, b₂)` and
`ν = (c₁, c₂)` in `Qubit × Qubit`). Its `(a, b), i` entry is
`δ_{b, c₂} ∑_{a'} star (T_{r, i} (a', b₁) (a, b₂)) * v (a', c₁)`. -/
def ptBasisU (ctx : QuantumContext B) (v : Path → ℂ) (r : Label B)
    (μ ν : Qubit × Qubit) : CMatrix Path (Label B) :=
  fun ⟨a, b⟩ i =>
    if b = ν.2 then
      ∑ a' : Qubit, star (matterBlock ctx.T r i (a', μ.1) (a, μ.2)) * v (a', ν.1)
    else 0

/-- Symmetric part `U^+_{r, μ, ν}(v) = (U_{r, μ, ν} + U_{r, ν, μ}) / 2`. -/
def ptSymU (ctx : QuantumContext B) (v : Path → ℂ) (r : Label B)
    (μ ν : Qubit × Qubit) : CMatrix Path (Label B) :=
  ((2 : ℂ)⁻¹) • (ptBasisU ctx v r μ ν + ptBasisU ctx v r ν μ)

/-- Antisymmetric part `U^-_{r, μ, ν}(v) = (U_{r, μ, ν} - U_{r, ν, μ}) / 2`. -/
def ptAntiU (ctx : QuantumContext B) (v : Path → ℂ) (r : Label B)
    (μ ν : Qubit × Qubit) : CMatrix Path (Label B) :=
  ((2 : ℂ)⁻¹) • (ptBasisU ctx v r μ ν - ptBasisU ctx v r ν μ)

/-- Conjugate-basis symmetric PT Gram matrix `G_+^{\mathrm{bar}}(v) = ∑_{r, μ, ν} (U^+)ᴴ Ω U^+ ⪰ 0`
(exact in `ℚ(i)`, ZERO square roots!). -/
def ptGramPlusBar (ctx : QuantumContext B) (v : Path → ℂ) : BusMat B :=
  ∑ r : Label B, ∑ μ : Qubit × Qubit, ∑ ν : Qubit × Qubit,
    (ptSymU ctx v r μ ν)ᴴ * Classification.partialTranspose ctx.ω.matrix * ptSymU ctx v r μ ν

/-- Conjugate-basis antisymmetric PT Gram matrix `G_-^{\mathrm{bar}}(v) = ∑_{r, μ, ν} (U^-)ᴴ Ω U^- ⪰ 0`
(exact in `ℚ(i)`, ZERO square roots!). -/
def ptGramMinusBar (ctx : QuantumContext B) (v : Path → ℂ) : BusMat B :=
  ∑ r : Label B, ∑ μ : Qubit × Qubit, ∑ ν : Qubit × Qubit,
    (ptAntiU ctx v r μ ν)ᴴ * Classification.partialTranspose ctx.ω.matrix * ptAntiU ctx v r μ ν

/-- Exact symmetric PT Gram matrix `G_+(v) := (G_+^{\mathrm{bar}}(v))ᵀ ⪰ 0`. -/
def ptGramPlus (ctx : QuantumContext B) (v : Path → ℂ) : BusMat B :=
  (ptGramPlusBar ctx v).transpose

/-- Exact antisymmetric PT Gram matrix `G_-(v) := (G_-^{\mathrm{bar}}(v))ᵀ ⪰ 0`. -/
def ptGramMinus (ctx : QuantumContext B) (v : Path → ℂ) : BusMat B :=
  (ptGramMinusBar ctx v).transpose

private lemma sum_posSemidef {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f : α → CMatrix ι ι) (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- `ptGramPlusBar ctx v` is unconditionally PSD for every separable `ctx.ω` (faithful or singular). -/
theorem ptGramPlusBar_posSemidef (ctx : QuantumContext B) (v : Path → ℂ) :
    (ptGramPlusBar ctx v).PosSemidef := by
  have hΩ : (Classification.partialTranspose ctx.ω.matrix).PosSemidef :=
    partialTranspose_posSemidef_of_separable ctx.hSep
  exact sum_posSemidef Finset.univ _ fun r _ =>
    sum_posSemidef Finset.univ _ fun μ _ =>
      sum_posSemidef Finset.univ _ fun ν _ =>
        hΩ.conjTranspose_mul_mul_same (ptSymU ctx v r μ ν)

/-- `ptGramMinusBar ctx v` is unconditionally PSD for every separable `ctx.ω` (faithful or singular). -/
theorem ptGramMinusBar_posSemidef (ctx : QuantumContext B) (v : Path → ℂ) :
    (ptGramMinusBar ctx v).PosSemidef := by
  have hΩ : (Classification.partialTranspose ctx.ω.matrix).PosSemidef :=
    partialTranspose_posSemidef_of_separable ctx.hSep
  exact sum_posSemidef Finset.univ _ fun r _ =>
    sum_posSemidef Finset.univ _ fun μ _ =>
      sum_posSemidef Finset.univ _ fun ν _ =>
        hΩ.conjTranspose_mul_mul_same (ptAntiU ctx v r μ ν)

/-- `ptGramPlus ctx v` is unconditionally PSD. -/
theorem ptGramPlus_posSemidef (ctx : QuantumContext B) (v : Path → ℂ) :
    (ptGramPlus ctx v).PosSemidef :=
  (ptGramPlusBar_posSemidef ctx v).transpose

/-- `ptGramMinus ctx v` is unconditionally PSD. -/
theorem ptGramMinus_posSemidef (ctx : QuantumContext B) (v : Path → ℂ) :
    (ptGramMinus ctx v).PosSemidef :=
  (ptGramMinusBar_posSemidef ctx v).transpose

/-- Exact polarization identity:
`G_+^{\mathrm{bar}}(v) - G_-^{\mathrm{bar}}(v) = ∑_{r, μ, ν} U_{r, μ, ν}ᴴ * Ω * U_{r, ν, μ}`! -/
theorem ptGramPlusBar_sub_minusBar_eq (ctx : QuantumContext B) (v : Path → ℂ) :
    ptGramPlusBar ctx v - ptGramMinusBar ctx v =
      ∑ r : Label B, ∑ μ : Qubit × Qubit, ∑ ν : Qubit × Qubit,
        (ptBasisU ctx v r μ ν)ᴴ * Classification.partialTranspose ctx.ω.matrix *
          ptBasisU ctx v r ν μ := by
  let Ω := Classification.partialTranspose ctx.ω.matrix
  have hPair (r : Label B) (μ ν : Qubit × Qubit) :
      (ptSymU ctx v r μ ν)ᴴ * Ω * ptSymU ctx v r μ ν -
          (ptAntiU ctx v r μ ν)ᴴ * Ω * ptAntiU ctx v r μ ν =
        ((2 : ℂ)⁻¹) • ((ptBasisU ctx v r μ ν)ᴴ * Ω * ptBasisU ctx v r ν μ +
          (ptBasisU ctx v r ν μ)ᴴ * Ω * ptBasisU ctx v r μ ν) := by
    let X := ptBasisU ctx v r μ ν
    let Y := ptBasisU ctx v r ν μ
    have hHalf : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
    change (((2 : ℂ)⁻¹) • (X + Y))ᴴ * Ω * (((2 : ℂ)⁻¹) • (X + Y)) -
        (((2 : ℂ)⁻¹) • (X - Y))ᴴ * Ω * (((2 : ℂ)⁻¹) • (X - Y)) =
      ((2 : ℂ)⁻¹) • (Xᴴ * Ω * Y + Yᴴ * Ω * X)
    ext i j
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      hHalf, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [ptGramPlusBar, ptGramMinusBar]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp only [Ω] at hPair
  simp_rw [hPair r]
  have hSwap :
      (∑ μ : Qubit × Qubit, ∑ ν : Qubit × Qubit,
        (ptBasisU ctx v r ν μ)ᴴ * Classification.partialTranspose ctx.ω.matrix * ptBasisU ctx v r μ ν) =
      ∑ μ : Qubit × Qubit, ∑ ν : Qubit × Qubit,
        (ptBasisU ctx v r μ ν)ᴴ * Classification.partialTranspose ctx.ω.matrix * ptBasisU ctx v r ν μ :=
    Finset.sum_comm
  calc
    (∑ μ : Qubit × Qubit, ∑ ν : Qubit × Qubit,
        ((2 : ℂ)⁻¹) • ((ptBasisU ctx v r μ ν)ᴴ * Classification.partialTranspose ctx.ω.matrix * ptBasisU ctx v r ν μ +
          (ptBasisU ctx v r ν μ)ᴴ * Classification.partialTranspose ctx.ω.matrix * ptBasisU ctx v r μ ν))
        = ((2 : ℂ)⁻¹) •
            ((∑ μ : Qubit × Qubit, ∑ ν : Qubit × Qubit,
                (ptBasisU ctx v r μ ν)ᴴ * Classification.partialTranspose ctx.ω.matrix * ptBasisU ctx v r ν μ) +
             (∑ μ : Qubit × Qubit, ∑ ν : Qubit × Qubit,
                (ptBasisU ctx v r ν μ)ᴴ * Classification.partialTranspose ctx.ω.matrix * ptBasisU ctx v r μ ν)) := by
          ext i j
          simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul,
            mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    _ = ∑ μ : Qubit × Qubit, ∑ ν : Qubit × Qubit,
          (ptBasisU ctx v r μ ν)ᴴ * Classification.partialTranspose ctx.ω.matrix * ptBasisU ctx v r ν μ := by
          rw [hSwap]
          ext i j
          simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
          ring

/-- Exact quadratic-form identification on a single output row `r`:
`vᴴ * (K_r(z) * ω * K_r(z)ᴴ)^{Γ_B} * v = ∑_{μ, ν} (star z)ᴴ * (U_{r, μ, ν}ᴴ Ω U_{r, ν, μ}) * (star z)`! -/
theorem pt_row_quadForm_eq_basisU_sum (ctx : QuantumContext B) (v : Path → ℂ)
    (z : Label B → ℂ) (r : Label B) :
    star v ⬝ᵥ
        (Classification.partialTranspose
          (sectorMatterOp ctx z r * ctx.ω.matrix * (sectorMatterOp ctx z r)ᴴ) *ᵥ v) =
      ∑ μ : Qubit × Qubit, ∑ ν : Qubit × Qubit,
        z ⬝ᵥ (((ptBasisU ctx v r μ ν)ᴴ * Classification.partialTranspose ctx.ω.matrix *
          ptBasisU ctx v r ν μ) *ᵥ star z) := by
  let K : Matter := sectorMatterOp ctx z r
  let Ω : Matter := Classification.partialTranspose ctx.ω.matrix
  -- First compute `(ptBasisU ctx v r μ ν *ᵥ star z) (a, b)` cleanly!
  have hUvec (μ ν : Qubit × Qubit) (a b : Qubit) :
      (ptBasisU ctx v r μ ν *ᵥ star z) (a, b) =
        if b = ν.2 then
          ∑ a' : Qubit, star (K (a', μ.1) (a, μ.2)) * v (a', ν.1)
        else 0 := by
    simp only [Matrix.mulVec, dotProduct, ptBasisU, Pi.star_apply]
    by_cases hb : b = ν.2
    · rw [if_pos hb]
      simp_rw [if_pos hb, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      simp only [K, sectorMatterOp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum,
        star_mul', Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    · rw [if_neg hb]
      simp [hb]
  -- Simplify each `(μ, ν)` term on the RHS using `star (U *ᵥ star z) = vecMul z Uᴴ`
  have hRHS_term (μ ν : Qubit × Qubit) :
      z ⬝ᵥ (((ptBasisU ctx v r μ ν)ᴴ * Ω * ptBasisU ctx v r ν μ) *ᵥ star z) =
        ∑ a₁ : Qubit, ∑ a₂ : Qubit, ∑ p₁ : Qubit, ∑ p₂ : Qubit,
          K (p₁, μ.1) (a₁, μ.2) * star (v (p₁, ν.1)) *
          Ω (a₁, ν.2) (a₂, μ.2) *
          star (K (p₂, ν.1) (a₂, ν.2)) * v (p₂, μ.1) := by
    have h1 :
        z ⬝ᵥ (((ptBasisU ctx v r μ ν)ᴴ * Ω * ptBasisU ctx v r ν μ) *ᵥ star z) =
          star (ptBasisU ctx v r μ ν *ᵥ star z) ⬝ᵥ (Ω *ᵥ (ptBasisU ctx v r ν μ *ᵥ star z)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      congr 1
      ext p
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
        star_mul', mul_comm]
    rw [h1]
    have hUnpack :
        star (ptBasisU ctx v r μ ν *ᵥ star z) ⬝ᵥ (Ω *ᵥ (ptBasisU ctx v r ν μ *ᵥ star z)) =
          ∑ a₁ : Qubit, ∑ b₁ : Qubit,
            star ((ptBasisU ctx v r μ ν *ᵥ star z) (a₁, b₁)) *
              ∑ a₂ : Qubit, ∑ b₂ : Qubit,
                Ω (a₁, b₁) (a₂, b₂) * (ptBasisU ctx v r ν μ *ᵥ star z) (a₂, b₂) := by
      rw [dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Pi.star_apply]
      congr 1
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [hUnpack]
    -- Collapse `b₁` to `ν.2` and `b₂` to `μ.2` via `hUvec`!
    have hL (a₁ : Qubit) :
        (∑ b₁ : Qubit, star ((ptBasisU ctx v r μ ν *ᵥ star z) (a₁, b₁)) *
          ∑ a₂ : Qubit, ∑ b₂ : Qubit, Ω (a₁, b₁) (a₂, b₂) *
            (ptBasisU ctx v r ν μ *ᵥ star z) (a₂, b₂)) =
        (∑ p₁ : Qubit, K (p₁, μ.1) (a₁, μ.2) * star (v (p₁, ν.1))) *
          ∑ a₂ : Qubit, Ω (a₁, ν.2) (a₂, μ.2) *
            (∑ p₂ : Qubit, star (K (p₂, ν.1) (a₂, ν.2)) * v (p₂, μ.1)) := by
      rw [Finset.sum_eq_single ν.2]
      · rw [hUvec μ ν a₁ ν.2, if_pos rfl]
        have hStarL :
            star (∑ p₁ : Qubit, star (K (p₁, μ.1) (a₁, μ.2)) * v (p₁, ν.1)) =
              ∑ p₁ : Qubit, K (p₁, μ.1) (a₁, μ.2) * star (v (p₁, ν.1)) := by
          simp [star_mul']
        rw [hStarL]
        congr 1
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.sum_eq_single μ.2]
        · rw [hUvec ν μ a₂ μ.2, if_pos rfl]
        · intro b₂ _ hb₂; rw [hUvec ν μ a₂ b₂, if_neg hb₂, mul_zero]
        · simp
      · intro b₁ _ hb₁; rw [hUvec μ ν a₁ b₁, if_neg hb₁, star_zero, zero_mul]
      · simp
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [hL a₁, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ _ => by ring
  dsimp only [Ω] at hRHS_term
  simp_rw [hRHS_term]
  -- Expand LHS directly in `(a₁, b₁), (a₂, b₂), (p₁, q₁), (p₂, q₂)` and match!
  -- LHS = ∑ p₁ q₁ p₂ q₂ a₁ b₁ a₂ b₂, star(v(p₁,q₁)) * K(p₁,q₂)(a₁,b₁) * ω(a₁,b₁)(a₂,b₂) * star(K(p₂,q₁)(a₂,b₂)) * v(p₂,q₂)
  -- Notice `Ω (a₁, b₂) (a₂, b₁) = ω (a₁, b₁) (a₂, b₂)`!
  -- Match μ = (q₂, b₁) and ν = (q₁, b₂)!
  have hLHS :
      star v ⬝ᵥ (Classification.partialTranspose (K * ctx.ω.matrix * Kᴴ) *ᵥ v) =
        ∑ p₁ : Qubit, ∑ q₁ : Qubit, ∑ p₂ : Qubit, ∑ q₂ : Qubit,
        ∑ a₁ : Qubit, ∑ b₁ : Qubit, ∑ a₂ : Qubit, ∑ b₂ : Qubit,
          K (p₁, q₂) (a₁, b₁) * star (v (p₁, q₁)) *
          Ω (a₁, b₂) (a₂, b₁) *
          star (K (p₂, q₁) (a₂, b₂)) * v (p₂, q₂) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Classification.partialTranspose,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Ω]
    -- Expand sums systematically
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    -- Pull `star (v (p₁, q₁))` and `v (p₂, q₂)` inside
    have hInner :
        star (v (p₁, q₁)) *
          ((∑ a₂ : Qubit, ∑ b₂ : Qubit,
              (∑ a₁ : Qubit, ∑ b₁ : Qubit, K (p₁, q₂) (a₁, b₁) * ctx.ω.matrix (a₁, b₁) (a₂, b₂)) *
              star (K (p₂, q₁) (a₂, b₂))) * v (p₂, q₂)) =
        ∑ a₁ : Qubit, ∑ b₁ : Qubit, ∑ a₂ : Qubit, ∑ b₂ : Qubit,
          K (p₁, q₂) (a₁, b₁) * star (v (p₁, q₁)) * ctx.ω.matrix (a₁, b₁) (a₂, b₂) *
            star (K (p₂, q₁) (a₂, b₂)) * v (p₂, q₂) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      trans ∑ a₂ : Qubit, ∑ b₂ : Qubit, ∑ a₁ : Qubit, ∑ b₁ : Qubit,
          K (p₁, q₂) (a₁, b₁) * star (v (p₁, q₁)) * ctx.ω.matrix (a₁, b₁) (a₂, b₂) *
            star (K (p₂, q₁) (a₂, b₂)) * v (p₂, q₂)
      · refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₁ _ => by ring
      · -- Reorder `(a₂, b₂, a₁, b₁) ↔ (a₁, b₁, a₂, b₂)`
        calc
          (∑ a₂ : Qubit, ∑ b₂ : Qubit, ∑ a₁ : Qubit, ∑ b₁ : Qubit,
              K (p₁, q₂) (a₁, b₁) * star (v (p₁, q₁)) * ctx.ω.matrix (a₁, b₁) (a₂, b₂) *
                star (K (p₂, q₁) (a₂, b₂)) * v (p₂, q₂))
              = ∑ a₂ : Qubit, ∑ a₁ : Qubit, ∑ b₂ : Qubit, ∑ b₁ : Qubit,
                  K (p₁, q₂) (a₁, b₁) * star (v (p₁, q₁)) * ctx.ω.matrix (a₁, b₁) (a₂, b₂) *
                    star (K (p₂, q₁) (a₂, b₂)) * v (p₂, q₂) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a₁ : Qubit, ∑ a₂ : Qubit, ∑ b₂ : Qubit, ∑ b₁ : Qubit,
                K (p₁, q₂) (a₁, b₁) * star (v (p₁, q₁)) * ctx.ω.matrix (a₁, b₁) (a₂, b₂) *
                  star (K (p₂, q₁) (a₂, b₂)) * v (p₂, q₂) := Finset.sum_comm
          _ = ∑ a₁ : Qubit, ∑ a₂ : Qubit, ∑ b₁ : Qubit, ∑ b₂ : Qubit,
                K (p₁, q₂) (a₁, b₁) * star (v (p₁, q₁)) * ctx.ω.matrix (a₁, b₁) (a₂, b₂) *
                  star (K (p₂, q₁) (a₂, b₂)) * v (p₂, q₂) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a₁ : Qubit, ∑ b₁ : Qubit, ∑ a₂ : Qubit, ∑ b₂ : Qubit,
                K (p₁, q₂) (a₁, b₁) * star (v (p₁, q₁)) * ctx.ω.matrix (a₁, b₁) (a₂, b₂) *
                  star (K (p₂, q₁) (a₂, b₂)) * v (p₂, q₂) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    exact hInner
  rw [hLHS]
  -- Both sides are identical 8-fold sums over `Qubit`: unpack `μ = (q₂, b₁), ν = (q₁, b₂)`!
  simp only [Fintype.sum_prod_type]
  -- Reorder via `Fintype.sum_equiv` on `((Qubit × Qubit) × (Qubit × Qubit)) × ((Qubit × Qubit) × (Qubit × Qubit))`
  let F : Qubit → Qubit → Qubit → Qubit → Qubit → Qubit → Qubit → Qubit → ℂ :=
    fun p₁ q₁ p₂ q₂ a₁ b₁ a₂ b₂ =>
      K (p₁, q₂) (a₁, b₁) * star (v (p₁, q₁)) * Ω (a₁, b₂) (a₂, b₁) *
        star (K (p₂, q₁) (a₂, b₂)) * v (p₂, q₂)
  change (∑ p₁, ∑ q₁, ∑ p₂, ∑ q₂, ∑ a₁, ∑ b₁, ∑ a₂, ∑ b₂, F p₁ q₁ p₂ q₂ a₁ b₁ a₂ b₂) =
    ∑ q₂, ∑ b₁, ∑ q₁, ∑ b₂, ∑ a₁, ∑ a₂, ∑ p₁, ∑ p₂, F p₁ q₁ p₂ q₂ a₁ b₁ a₂ b₂
  let e8 :
      ((((Qubit × Qubit) × (Qubit × Qubit)) × ((Qubit × Qubit) × (Qubit × Qubit)))) ≃
      ((((Qubit × Qubit) × (Qubit × Qubit)) × ((Qubit × Qubit) × (Qubit × Qubit)))) :=
    { toFun := fun ⟨⟨⟨p₁, q₁⟩, ⟨p₂, q₂⟩⟩, ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩⟩ =>
        ⟨⟨⟨q₂, b₁⟩, ⟨q₁, b₂⟩⟩, ⟨⟨a₁, a₂⟩, ⟨p₁, p₂⟩⟩⟩
      invFun := fun ⟨⟨⟨q₂, b₁⟩, ⟨q₁, b₂⟩⟩, ⟨⟨a₁, a₂⟩, ⟨p₁, p₂⟩⟩⟩ =>
        ⟨⟨⟨p₁, q₁⟩, ⟨p₂, q₂⟩⟩, ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl
      right_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl }
  have hPackL :
      (∑ p₁, ∑ q₁, ∑ p₂, ∑ q₂, ∑ a₁, ∑ b₁, ∑ a₂, ∑ b₂, F p₁ q₁ p₂ q₂ a₁ b₁ a₂ b₂) =
        ∑ t : (((Qubit × Qubit) × (Qubit × Qubit)) × ((Qubit × Qubit) × (Qubit × Qubit))),
          F t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2 t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have hPackR :
      (∑ q₂, ∑ b₁, ∑ q₁, ∑ b₂, ∑ a₁, ∑ a₂, ∑ p₁, ∑ p₂, F p₁ q₁ p₂ q₂ a₁ b₁ a₂ b₂) =
        ∑ t : (((Qubit × Qubit) × (Qubit × Qubit)) × ((Qubit × Qubit) × (Qubit × Qubit))),
          F t.2.2.1 t.1.2.1 t.2.2.2 t.1.1.1 t.2.1.1 t.1.1.2 t.2.1.2 t.1.2.2 := by
    simp only [Fintype.sum_prod_type]
  rw [hPackL, hPackR]
  exact Fintype.sum_equiv e8 _ _ fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl

/-- Exact full-matrix symmetric / antisymmetric PT Gram split:
`shiftedMarginPencil ctx H v = (11 / 1000 : ℂ) • 1 + ptGramPlus ctx v - ptGramMinus ctx v`! -/
theorem shiftedMarginPencil_eq_gram_split (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (v : Path → ℂ) :
    shiftedMarginPencil ctx H v =
      (11 / 1000 : ℂ) • (1 : BusMat B) + ptGramPlus ctx v - ptGramMinus ctx v := by
  have hHermL : (shiftedMarginPencil ctx H v).IsHermitian :=
    shiftedMarginPencil_isHermitian ctx H hH v
  have hHermR :
      ((11 / 1000 : ℂ) • (1 : BusMat B) + ptGramPlus ctx v - ptGramMinus ctx v).IsHermitian := by
    have h1 : ((11 / 1000 : ℂ) • (1 : BusMat B)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      have hs : star (11 / 1000 : ℂ) = 11 / 1000 := by norm_num
      rw [hs]
    exact (h1.add (ptGramPlus_posSemidef ctx v).isHermitian).sub
      (ptGramMinus_posSemidef ctx v).isHermitian
  refine hermitian_eq_of_quadForm_eq hHermL hHermR fun z => ?_
  -- Express `star z ⬝ᵥ (shiftedMarginPencil *ᵥ z)` via rank-one scaling!
  have hScale :
      star z ⬝ᵥ (shiftedMarginPencil ctx H v *ᵥ z) =
        (11 / 1000 : ℂ) * (star z ⬝ᵥ z) +
          star v ⬝ᵥ
            (Classification.partialTranspose
              (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.vecMulVec z (star z)) * ctx.Tᴴ))
              *ᵥ v) := by
    let normSqR : ℝ := ∑ i : Label B, (star (z i) * z i).re
    have hTermNN (i : Label B) : 0 ≤ (star (z i) * z i).re := by
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
        sub_neg_eq_add]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hNormNN : 0 ≤ normSqR := Finset.sum_nonneg fun i _ => hTermNN i
    by_cases hZero : normSqR = 0
    · have hz0 : z = 0 := by
        funext i
        have hTerm0 : (star (z i) * z i).re = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hTermNN j)).mp hZero i (Finset.mem_univ i)
        have hEq : (z i).re * (z i).re + (z i).im * (z i).im = 0 := by
          simpa [Complex.star_def, Complex.mul_re] using hTerm0
        have hre : (z i).re = 0 := by nlinarith
        have him : (z i).im = 0 := by nlinarith
        exact Complex.ext hre him
      rw [hz0]
      have hZeroVec : Matrix.vecMulVec (0 : Label B → ℂ) (star (0 : Label B → ℂ)) = 0 := by
        ext i j; simp [Matrix.vecMulVec_apply]
      rw [hZeroVec, Matrix.kronecker_zero, Matrix.mul_zero, Matrix.zero_mul]
      have hPtr0 : partialTraceRight (0 : Gate B) = 0 := by
        ext p q; simp [partialTraceRight]
      have hPt0 : Classification.partialTranspose (0 : Matter) = 0 := by
        ext ⟨a, b⟩ ⟨c, d⟩; rfl
      rw [hPtr0, hPt0]
      simp
    · have hNormPos : 0 < normSqR := lt_of_le_of_ne hNormNN (Ne.symm hZero)
      let r : ℝ := Real.sqrt normSqR
      have hrPos : 0 < r := Real.sqrt_pos.mpr hNormPos
      have hrSq : r * r = normSqR := Real.mul_self_sqrt hNormNN
      have hrNe : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrPos)
      let u : Label B → ℂ := fun i => z i / (r : ℂ)
      have huUnit : ∑ i : Label B, star (u i) * u i = 1 := by
        have hTerm (i : Label B) : star (u i) * u i = (star (z i) * z i) / ((r : ℂ) * (r : ℂ)) := by
          simp only [u, star_div₀, Complex.star_def, Complex.conj_ofReal]; ring
        simp_rw [hTerm, ← Finset.sum_div]
        have hNum : (∑ i : Label B, star (z i) * z i) = (normSqR : ℂ) := by
          apply Complex.ext
          · simp [normSqR]
          · simp only [Complex.ofReal_im, Complex.im_sum]
            refine Finset.sum_eq_zero fun i _ => by simp [Complex.mul_im]; ring
        rw [hNum, show ((r : ℂ) * (r : ℂ)) = (normSqR : ℂ) by exact_mod_cast hrSq,
          div_self (Complex.ofReal_ne_zero.mpr (ne_of_gt hNormPos))]
      let ρu : Density (Label B) :=
        { matrix := Matrix.vecMulVec u (star u)
          positive := vecMulVec_star_psd u
          trace_one := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply]
            simpa [mul_comm] using huUnit }
      have hTrPencil := ctx_shifted_quadForm_eq_trace_pencil ctx H hH hd hn hk ρu v
      have hLHS_u :
          (shiftedMarginPencil ctx H v * ρu.matrix).trace =
            star u ⬝ᵥ (shiftedMarginPencil ctx H v *ᵥ u) := by
        simp only [ρu, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
          dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have huEq :
          star u ⬝ᵥ (shiftedMarginPencil ctx H v *ᵥ u) =
            (11 / 1000 : ℂ) +
              star v ⬝ᵥ
                (Classification.partialTranspose
                  (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.vecMulVec u (star u)) * ctx.Tᴴ))
                  *ᵥ v) := by
        rw [← hLHS_u, ← hTrPencil]
        rfl
      -- Multiply `huEq` by `(normSqR : ℂ) = (r : ℂ) * (r : ℂ)` to recover `z = (r : ℂ) • u`
      have hz_eq : z = (r : ℂ) • u := by
        funext i; simp [u, mul_div_cancel₀ _ hrNe]
      have hStarR : star (r : ℂ) = (r : ℂ) := by simp
      have hScal1 :
          star z ⬝ᵥ (shiftedMarginPencil ctx H v *ᵥ z) =
            ((r : ℂ) * (r : ℂ)) * (star u ⬝ᵥ (shiftedMarginPencil ctx H v *ᵥ u)) := by
        rw [hz_eq, star_smul, hStarR, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, smul_eq_mul]
        ring
      have hScalZ : star z ⬝ᵥ z = (r : ℂ) * (r : ℂ) := by
        rw [hz_eq, star_smul, hStarR, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have hu1 : star u ⬝ᵥ u = 1 := huUnit
        rw [hu1, mul_one]
      have hScalMat :
          Matrix.vecMulVec z (star z) = ((r : ℂ) * (r : ℂ)) • Matrix.vecMulVec u (star u) := by
        ext i j
        simp only [hz_eq, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, Matrix.smul_apply,
          star_smul, hStarR, smul_eq_mul]
        ring
      have hScalPT :
          star v ⬝ᵥ
            (Classification.partialTranspose
              (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.vecMulVec z (star z)) * ctx.Tᴴ))
              *ᵥ v) =
          ((r : ℂ) * (r : ℂ)) *
            (star v ⬝ᵥ
              (Classification.partialTranspose
                (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.vecMulVec u (star u)) * ctx.Tᴴ))
                *ᵥ v)) := by
        rw [hScalMat, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
        have hPtr :
            partialTraceRight (((r : ℂ) * (r : ℂ)) •
              (ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.vecMulVec u (star u)) * ctx.Tᴴ)) =
            ((r : ℂ) * (r : ℂ)) •
              partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.vecMulVec u (star u)) * ctx.Tᴴ) := by
          ext p q; simp [partialTraceRight, Finset.mul_sum]
        have hPt (c : ℂ) (M : Matter) :
            Classification.partialTranspose (c • M) = c • Classification.partialTranspose M := by
          ext ⟨a, b⟩ ⟨c', d⟩; rfl
        rw [hPtr, hPt, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hScal1, huEq, hScalZ, hScalPT]
      ring
  rw [hScale]
  -- Expand `partialTraceRight` into the Kraus sum `∑ r, K_r(z) * ω * K_r(z)ᴴ`
  have hKraus := partialTraceRight_rankOne_eq_kraus_sum ctx ctx.ω.matrix z
  rw [hKraus]
  have hPTsum (g : Label B → Matter) :
      Classification.partialTranspose (∑ r : Label B, g r) =
        ∑ r : Label B, Classification.partialTranspose (g r) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [Classification.partialTranspose, Matrix.sum_apply]
  rw [hPTsum]
  have hQuadSum :
      star v ⬝ᵥ ((∑ r : Label B,
        Classification.partialTranspose (sectorMatterOp ctx z r * ctx.ω.matrix * (sectorMatterOp ctx z r)ᴴ)) *ᵥ v) =
      ∑ r : Label B,
        star v ⬝ᵥ
          (Classification.partialTranspose
            (sectorMatterOp ctx z r * ctx.ω.matrix * (sectorMatterOp ctx z r)ᴴ) *ᵥ v) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
  rw [hQuadSum]
  simp_rw [pt_row_quadForm_eq_basisU_sum ctx v z]
  -- Collapse triple sum back into `z ⬝ᵥ ((ptGramPlusBar - ptGramMinusBar) *ᵥ star z)`
  have hQuadBar :
      (∑ r : Label B, ∑ μ : Qubit × Qubit, ∑ ν : Qubit × Qubit,
          z ⬝ᵥ (((ptBasisU ctx v r μ ν)ᴴ * Classification.partialTranspose ctx.ω.matrix *
            ptBasisU ctx v r ν μ) *ᵥ star z)) =
        z ⬝ᵥ ((ptGramPlusBar ctx v - ptGramMinusBar ctx v) *ᵥ star z) := by
    rw [ptGramPlusBar_sub_minusBar_eq ctx v]
    simp only [Matrix.sum_mulVec, dotProduct_sum]
  rw [hQuadBar]
  -- Convert `z ⬝ᵥ (M *ᵥ star z) = star z ⬝ᵥ (Mᵀ *ᵥ z)`!
  have hTrans (M : BusMat B) :
      z ⬝ᵥ (M *ᵥ star z) = star z ⬝ᵥ (M.transpose *ᵥ z) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hTrans]
  have hSubT : (ptGramPlusBar ctx v - ptGramMinusBar ctx v).transpose =
      ptGramPlus ctx v - ptGramMinus ctx v := by
    ext i j; simp [ptGramPlus, ptGramMinus]
  rw [hSubT]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- Exact sector-level symmetric / antisymmetric PT Gram split:
`shiftedMarginPencilSector ctx H f s v = (11/1000) • 1 + G_+(v)|_s - G_-(v)|_s`! -/
theorem shiftedMarginPencilSector_eq_gram_split (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (s : ℂ) (v : Path → ℂ) :
    shiftedMarginPencilSector ctx H f s v =
      (11 / 1000 : ℂ) • (1 : CMatrix {i : Label B // f i = s} {i : Label B // f i = s}) +
        (ptGramPlus ctx v).submatrix Subtype.val Subtype.val -
        (ptGramMinus ctx v).submatrix Subtype.val Subtype.val := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  have hFull := congrFun (congrFun (shiftedMarginPencil_eq_gram_split ctx H hH hd hn hk v) i) j
  simp only [shiftedMarginPencilSector, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Subtype.mk.injEq] at hFull ⊢
  exact hFull

/-- Exact identification of `D_v + β_v • H_sec` with `(11/1000) • 1 + G_+(v)|_s - G_-(v)|_s`! -/
theorem diag_add_smul_H_eq_gram_split (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (s : ℂ) (v : Path → ℂ) :
    Matrix.diagonal (fun i : {i : Label B // f i = s} => (shiftedPencilDiag ctx v i.1 : ℂ)) +
        (shiftedPencilBeta ctx H v : ℂ) • H.submatrix Subtype.val Subtype.val =
      (11 / 1000 : ℂ) • (1 : CMatrix {i : Label B // f i = s} {i : Label B // f i = s}) +
        (ptGramPlus ctx v).submatrix Subtype.val Subtype.val -
        (ptGramMinus ctx v).submatrix Subtype.val Subtype.val := by
  rw [← shiftedMarginPencilSector_eq_diag_add_smul_H ctx H hH f s v]
  exact shiftedMarginPencilSector_eq_gram_split ctx H hH hd hn hk f s v

/-- Index type for the stacked `Ω^{1/2}`-weighted antisymmetric Kraus operator `F_-`. -/
abbrev GramRowIdx (B : Type) := (Label B × (Qubit × Qubit) × (Qubit × Qubit)) × Path

/-- `Ω^{1/2}` matrix square root of `Classification.partialTranspose ctx.ω.matrix ⪰ 0` via `CFC.sqrt`. -/
def omegaPTSqrt (ctx : QuantumContext B) : Matter :=
  CFC.sqrt (Classification.partialTranspose ctx.ω.matrix)

theorem omegaPTSqrt_conjTranspose_mul_self (ctx : QuantumContext B) :
    (omegaPTSqrt ctx)ᴴ * omegaPTSqrt ctx = Classification.partialTranspose ctx.ω.matrix := by
  have hΩ : (Classification.partialTranspose ctx.ω.matrix).PosSemidef :=
    partialTranspose_posSemidef_of_separable ctx.hSep
  have hNonneg : (0 : Matter) ≤ Classification.partialTranspose ctx.ω.matrix := by
    simpa [Matrix.le_iff] using hΩ
  have hSqrtNN : (0 : Matter) ≤ omegaPTSqrt ctx := CFC.sqrt_nonneg _
  have hSqrtPSD : (omegaPTSqrt ctx).PosSemidef := by
    simpa [Matrix.le_iff] using hSqrtNN
  rw [hSqrtPSD.isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self (Classification.partialTranspose ctx.ω.matrix) hNonneg

/-- Stacked `Ω^{1/2}`-weighted symmetric Kraus operator `F_+|_s` on sector `{i // f i = s}`. -/
def symKrausOp (ctx : QuantumContext B) (f : Label B → ℂ) (s : ℂ) (v : Path → ℂ) :
    CMatrix (GramRowIdx B) {i : Label B // f i = s} :=
  fun ⟨⟨r, μ, ν⟩, p⟩ i => (omegaPTSqrt ctx * ptSymU ctx v r μ ν) p i.1

/-- Stacked `Ω^{1/2}`-weighted antisymmetric Kraus operator `F_-|_s` on sector `{i // f i = s}`. -/
def antiSymKrausOp (ctx : QuantumContext B) (f : Label B → ℂ) (s : ℂ) (v : Path → ℂ) :
    CMatrix (GramRowIdx B) {i : Label B // f i = s} :=
  fun ⟨⟨r, μ, ν⟩, p⟩ i => (omegaPTSqrt ctx * ptAntiU ctx v r μ ν) p i.1

/-- Stacked shifted symmetric operator `√(11/1000) I_sec ⊕ F_+|_s` on sector `{i // f i = s}`. -/
def shiftedSymKrausOp (ctx : QuantumContext B) (f : Label B → ℂ) (s : ℂ) (v : Path → ℂ) :
    CMatrix ({i : Label B // f i = s} ⊕ GramRowIdx B) {i : Label B // f i = s} :=
  fun row col =>
    match row with
    | Sum.inl k => if k = col then ((Real.sqrt (11 / 1000 : ℝ) : ℝ) : ℂ) else 0
    | Sum.inr idx => symKrausOp ctx f s v idx col

/-- **Contractive Factorization Predicate (`HasContractiveFactorization`):**
Unified `DecidableEq`-canonical statement that `antiSymKrausOp ctx f s v` factors contractively
through `shiftedSymKrausOp ctx f s v` (`∃ C, (1 - Cᴴ * C).PosSemidef ∧ F_- = C * (√(11/1000) I ⊕ F_+)`). -/
def HasContractiveFactorization (ctx : QuantumContext B) (f : Label B → ℂ) (s : ℂ) (v : Path → ℂ) :
    Prop :=
  ∃ C : CMatrix (GramRowIdx B) ({i : Label B // f i = s} ⊕ GramRowIdx B),
    (1 - Cᴴ * C).PosSemidef ∧
    antiSymKrausOp ctx f s v = C * shiftedSymKrausOp ctx f s v

omit [DecidableEq B] [Nonempty B] in
private lemma gramRowIdx_sum_eq {α : Type*} [AddCommMonoid α]
    (g : Label B → Qubit × Qubit → Qubit × Qubit → Path → α) :
    (∑ idx : GramRowIdx B, g idx.1.1 idx.1.2.1 idx.1.2.2 idx.2) =
      ∑ r : Label B, ∑ μ : Qubit × Qubit, ∑ ν : Qubit × Qubit, ∑ p : Path, g r μ ν p := by
  rw [Fintype.sum_prod_type]
  conv_lhs =>
    rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]

theorem antiSymKrausOp_conjTranspose_mul_self (ctx : QuantumContext B)
    (f : Label B → ℂ) (s : ℂ) (v : Path → ℂ) :
    (antiSymKrausOp ctx f s v)ᴴ * antiSymKrausOp ctx f s v =
      ((ptGramMinus ctx v).submatrix Subtype.val Subtype.val).transpose := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  change ((antiSymKrausOp ctx f s v)ᴴ * antiSymKrausOp ctx f s v) ⟨i, hi⟩ ⟨j, hj⟩ =
    ptGramMinusBar ctx v i j
  rw [ptGramMinusBar, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, antiSymKrausOp, Matrix.sum_apply]
  rw [gramRowIdx_sum_eq (fun r μ ν p =>
    star ((omegaPTSqrt ctx * ptAntiU ctx v r μ ν) p i) *
      (omegaPTSqrt ctx * ptAntiU ctx v r μ ν) p j)]
  refine Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun ν _ => ?_
  have hProd :
      ((ptAntiU ctx v r μ ν)ᴴ * Classification.partialTranspose ctx.ω.matrix * ptAntiU ctx v r μ ν) i j =
        ∑ p : Path, star ((omegaPTSqrt ctx * ptAntiU ctx v r μ ν) p i) *
          (omegaPTSqrt ctx * ptAntiU ctx v r μ ν) p j := by
    rw [← omegaPTSqrt_conjTranspose_mul_self ctx]
    have hAssoc :
        (ptAntiU ctx v r μ ν)ᴴ * ((omegaPTSqrt ctx)ᴴ * omegaPTSqrt ctx) * ptAntiU ctx v r μ ν =
          (omegaPTSqrt ctx * ptAntiU ctx v r μ ν)ᴴ * (omegaPTSqrt ctx * ptAntiU ctx v r μ ν) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hAssoc]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
  exact hProd.symm

theorem shiftedSymKrausOp_conjTranspose_mul_self (ctx : QuantumContext B)
    (f : Label B → ℂ) (s : ℂ) (v : Path → ℂ) :
    (shiftedSymKrausOp ctx f s v)ᴴ * shiftedSymKrausOp ctx f s v =
      ((11 / 1000 : ℂ) • (1 : CMatrix {i : Label B // f i = s} {i : Label B // f i = s}) +
        (ptGramPlus ctx v).submatrix Subtype.val Subtype.val).transpose := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type, shiftedSymKrausOp]
  have hLeft :
      (∑ k : {i : Label B // f i = s},
          star (if k = ⟨i, hi⟩ then ((Real.sqrt (11 / 1000 : ℝ) : ℝ) : ℂ) else 0) *
            (if k = ⟨j, hj⟩ then ((Real.sqrt (11 / 1000 : ℝ) : ℝ) : ℂ) else 0)) =
        if (⟨i, hi⟩ : {i : Label B // f i = s}) = ⟨j, hj⟩ then (11 / 1000 : ℂ) else 0 := by
    rw [Finset.sum_eq_single ⟨i, hi⟩]
    · by_cases hij : (⟨i, hi⟩ : {i : Label B // f i = s}) = ⟨j, hj⟩
      · rw [if_pos rfl, if_pos hij, if_pos hij, Complex.star_def, Complex.conj_ofReal]
        have hsq : Real.sqrt (11 / 1000 : ℝ) * Real.sqrt (11 / 1000 : ℝ) = (11 / 1000 : ℝ) :=
          Real.mul_self_sqrt (by norm_num)
        rw [← Complex.ofReal_mul, hsq]
        norm_num
      · rw [if_pos rfl, if_neg hij, if_neg hij, mul_zero]
    · intro k _ hki; rw [if_neg hki, star_zero, zero_mul]
    · simp
  have hRight :
      (∑ idx : GramRowIdx B,
          star (symKrausOp ctx f s v idx ⟨i, hi⟩) * symKrausOp ctx f s v idx ⟨j, hj⟩) =
        ptGramPlusBar ctx v i j := by
    rw [ptGramPlusBar]
    simp only [symKrausOp, Matrix.sum_apply]
    rw [gramRowIdx_sum_eq (fun r μ ν p =>
      star ((omegaPTSqrt ctx * ptSymU ctx v r μ ν) p i) *
        (omegaPTSqrt ctx * ptSymU ctx v r μ ν) p j)]
    refine Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun μ _ =>
        Finset.sum_congr rfl fun ν _ => ?_
    have hProd :
        ((ptSymU ctx v r μ ν)ᴴ * Classification.partialTranspose ctx.ω.matrix * ptSymU ctx v r μ ν) i j =
          ∑ p : Path, star ((omegaPTSqrt ctx * ptSymU ctx v r μ ν) p i) *
            (omegaPTSqrt ctx * ptSymU ctx v r μ ν) p j := by
      rw [← omegaPTSqrt_conjTranspose_mul_self ctx]
      have hAssoc :
          (ptSymU ctx v r μ ν)ᴴ * ((omegaPTSqrt ctx)ᴴ * omegaPTSqrt ctx) * ptSymU ctx v r μ ν =
            (omegaPTSqrt ctx * ptSymU ctx v r μ ν)ᴴ * (omegaPTSqrt ctx * ptSymU ctx v r μ ν) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hAssoc]
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
    exact hProd.symm
  rw [hLeft, hRight]
  by_cases hij : i = j
  · subst hij; simp [ptGramPlus]
  · have hne : (⟨i, hi⟩ : {i : Label B // f i = s}) ≠ ⟨j, hj⟩ := fun h =>
      hij (congrArg Subtype.val h)
    have hne' : (⟨j, hj⟩ : {i : Label B // f i = s}) ≠ ⟨i, hi⟩ := Ne.symm hne
    simp [ptGramPlus, hne, hne']

/-- **Exact Bidirectional Contractive-Factorization Equivalence for `shiftedMarginPencilSector`:**
`(shiftedMarginPencilSector ctx H f s v).PosSemidef ↔ HasContractiveFactorization ctx f s v`! -/
theorem shiftedMarginPencilSector_posSemidef_iff_exists_contraction
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (s : ℂ) (v : Path → ℂ) :
    (shiftedMarginPencilSector ctx H f s v).PosSemidef ↔
      HasContractiveFactorization ctx f s v := by
  rw [HasContractiveFactorization,
    ← posSemidef_sub_iff_exists_contraction (shiftedSymKrausOp ctx f s v) (antiSymKrausOp ctx f s v)]
  rw [shiftedSymKrausOp_conjTranspose_mul_self, antiSymKrausOp_conjTranspose_mul_self]
  rw [← Matrix.transpose_sub, ← shiftedMarginPencilSector_eq_gram_split ctx H hH hd hn hk f s v]
  exact ⟨fun h => h.transpose, fun h => by simpa using h.transpose⟩

/-- **Exact Bidirectional Equivalence With Module #133's Exit CS:**
Module #133's congruence spectral criterion `Exit CS` on `(ctx, H, f, s, v)` holds **if and only if**
`HasContractiveFactorization ctx f s v` holds at literal `11 / 1000`! -/
theorem exitCS_iff_exists_contraction
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (s : ℂ) (v : Path → ℂ) :
    ((∀ i : {i : Label B // f i = s}, 0 ≤ shiftedPencilDiag ctx v i.1) ∧
     (∀ i j : {i : Label B // f i = s},
       shiftedPencilDiag ctx v i.1 = 0 →
       (shiftedPencilBeta ctx H v : ℂ) * H i.1 j.1 = 0) ∧
     (∀ k : {i : Label B // f i = s},
       0 ≤ 1 + shiftedPencilBeta ctx H v *
         (congruenceNormalizedH_isHermitian
           (fun i : {i : Label B // f i = s} => shiftedPencilDiag ctx v i.1)
           (hH.submatrix Subtype.val)).eigenvalues k)) ↔
      HasContractiveFactorization ctx f s v := by
  have hCS := diag_add_smul_posSemidef_iff_congruence_spectral
    (fun i : {i : Label B // f i = s} => shiftedPencilDiag ctx v i.1)
    (shiftedPencilBeta ctx H v)
    (hH.submatrix Subtype.val)
    (fun i => hd i.1)
  rw [← shiftedMarginPencilSector_eq_diag_add_smul_H ctx H hH f s v] at hCS
  exact hCS.symm.trans
    (shiftedMarginPencilSector_posSemidef_iff_exists_contraction ctx H hH hd hn hk f s v)

end GramSplitAndDouglas

/-! ## Section 2: Zero-Deficit Exit-CS Bridge Directly Into Module #133 (`DoubleFaceSpectral.lean:2421`) -/

section ExitCSBridge

/-- **Zero-Deficit Contractive-Factorization Return Into Module #133 Exit CS (`V2.V.ROWS.Q.2.IGGI_A`):**
Discharges `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` directly from
the Douglas contractive factorization `F_-|_s = C * (√(11/1000) I ⊕ F_+|_s)` on each reached sign
sector, with ZERO deficit and ZERO weakened `DF-Primal` quantifier! -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_contractive_factorization
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : BusMat (Fin rest)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hContr : ∀ (f : Qubit × Fin rest → ℂ) (Ktilde : Matter),
      (∀ i, f i = 1 ∨ f i = -1) →
      Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
        (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      (∀ i j : Qubit × Fin rest, f i ≠ f j → H i j = 0) →
      ∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
      ∀ s : ℂ, (s = 1 ∨ s = -1) →
        HasContractiveFactorization ctx f s v) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r2_iggi_cross_not_gie_of_doubleFace_primal_or_spectral
    kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut ?_
  intro f Ktilde hf hKth hKtsq hKtcomm hCmp hDecouple v hv s hs
  exact Or.inr
    ((exitCS_iff_exists_contraction ctx H hH hd hn hk f s v).mpr
      (hContr f Ktilde hf hKth hKtsq hKtcomm hCmp hDecouple v hv s hs))

/-- **Zero-Deficit Gram-Split PSD Return Into Module #133 Exit CS:**
Equivalent formulation directly from `((11/1000) • 1 + G_+(v)|_s - G_-(v)|_s).PosSemidef`. -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_gram_split_posSemidef
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : BusMat (Fin rest)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hGramPSD : ∀ (f : Qubit × Fin rest → ℂ) (Ktilde : Matter),
      (∀ i, f i = 1 ∨ f i = -1) →
      Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
        (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      (∀ i j : Qubit × Fin rest, f i ≠ f j → H i j = 0) →
      ∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
      ∀ s : ℂ, (s = 1 ∨ s = -1) →
        ((11 / 1000 : ℂ) • (1 : CMatrix {i : Label (Fin rest) // f i = s} {i : Label (Fin rest) // f i = s}) +
          (ptGramPlus ctx v).submatrix Subtype.val Subtype.val -
          (ptGramMinus ctx v).submatrix Subtype.val Subtype.val).PosSemidef) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r2_iggi_cross_not_gie_of_contractive_factorization
    kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut ?_
  intro f Ktilde hf hKth hKtsq hKtcomm hCmp hDecouple v hv s hs
  have hSec := hGramPSD f Ktilde hf hKth hKtsq hKtcomm hCmp hDecouple v hv s hs
  rw [← shiftedMarginPencilSector_eq_gram_split ctx H hH hd hn hk f s v] at hSec
  exact (shiftedMarginPencilSector_posSemidef_iff_exists_contraction ctx H hH hd hn hk f s v).mp hSec

end ExitCSBridge

/-! ## Section 3: Exact 1-Letter Prefix-Recurrence Block Transport & Cayley–Hamilton `g D^n`
    (`n = 0..3`) Below-Raw-Rank-4 Slice Stabilization -/

section PrefixRecurrenceAndCayleyHamilton

variable {B : Type} [Fintype B] [DecidableEq B]

/-- The `2 × 2` qubit block `g_{r, p}` of a local site gate `g : SiteGate B` between mediator
labels `r` and `p`. -/
def siteBlock (g : SiteGate B) (r p : Label B) : QMat :=
  fun a b => g (a, r) (b, p)

omit [Fintype B] [DecidableEq B] in
theorem matterBlock_localLiftA (g : SiteGate B) (r p : Label B) :
    matterBlock (localLiftA g) r p = siteBlock g r p ⊗ₖ (1 : QMat) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  change localLiftA g ((a, b), r) ((c, d), p) = _
  rw [HeadlineShadowGQFTExclusion.localLiftA_apply]
  by_cases hbd : b = d <;> simp [siteBlock, Matrix.kroneckerMap_apply, hbd]

omit [Fintype B] [DecidableEq B] in
theorem matterBlock_localLiftB (g : SiteGate B) (r p : Label B) :
    matterBlock (localLiftB g) r p = (1 : QMat) ⊗ₖ siteBlock g r p := by
  ext ⟨a, b⟩ ⟨c, d⟩
  change localLiftB g ((a, b), r) ((c, d), p) = _
  rw [HeadlineShadowGQFTExclusion.localLiftB_apply]
  by_cases hac : a = c <;> simp [siteBlock, Matrix.kroneckerMap_apply, hac]

omit [DecidableEq B] in
/-- Exact 1-letter left-prefix recurrence for a Site-A letter:
`(localLiftA g * W)_{r, i} = ∑_p (g_{r, p} ⊗ 1) * W_{p, i}`. -/
theorem matterBlock_localLiftA_mul (g : SiteGate B) (W : Gate B) (r i : Label B) :
    matterBlock (localLiftA g * W) r i =
      ∑ p : Label B, (siteBlock g r p ⊗ₖ (1 : QMat)) * matterBlock W p i := by
  rw [matterBlock_mul]
  refine Finset.sum_congr rfl fun p _ => by rw [matterBlock_localLiftA]

omit [DecidableEq B] in
/-- Exact 1-letter left-prefix recurrence for a Site-B letter:
`(localLiftB g * W)_{r, i} = ∑_p (1 ⊗ g_{r, p}) * W_{p, i}`. -/
theorem matterBlock_localLiftB_mul (g : SiteGate B) (W : Gate B) (r i : Label B) :
    matterBlock (localLiftB g * W) r i =
      ∑ p : Label B, ((1 : QMat) ⊗ₖ siteBlock g r p) * matterBlock W p i := by
  rw [matterBlock_mul]
  refine Finset.sum_congr rfl fun p _ => by rw [matterBlock_localLiftB]

omit [DecidableEq B] in
/-- Exact 1-letter right-prefix recurrence for a Site-A letter:
`(W * localLiftA g)_{r, i} = ∑_p W_{r, p} * (g_{p, i} ⊗ 1)`. -/
theorem matterBlock_mul_localLiftA (W : Gate B) (g : SiteGate B) (r i : Label B) :
    matterBlock (W * localLiftA g) r i =
      ∑ p : Label B, matterBlock W r p * (siteBlock g p i ⊗ₖ (1 : QMat)) := by
  rw [matterBlock_mul]
  refine Finset.sum_congr rfl fun p _ => by rw [matterBlock_localLiftA]

omit [DecidableEq B] in
/-- Exact 1-letter right-prefix recurrence for a Site-B letter:
`(W * localLiftB g)_{r, i} = ∑_p W_{r, p} * (1 ⊗ g_{p, i})`. -/
theorem matterBlock_mul_localLiftB (W : Gate B) (g : SiteGate B) (r i : Label B) :
    matterBlock (W * localLiftB g) r i =
      ∑ p : Label B, matterBlock W r p * ((1 : QMat) ⊗ₖ siteBlock g p i) := by
  rw [matterBlock_mul]
  refine Finset.sum_congr rfl fun p _ => by rw [matterBlock_localLiftB]

omit [Fintype B] [DecidableEq B] in
theorem siteBlock_kronecker (U : QMat) (V : BusMat B) (r p : Label B) :
    siteBlock (U ⊗ₖ V) r p = V r p • U := by
  ext a b
  simp [siteBlock, Matrix.kroneckerMap_apply, mul_comm]

/-- Exact `2 × 2` Cayley–Hamilton identity over `ℂ`: `M * M = Tr(M) • M - det(M) • 1`. -/
theorem mat2_sq_eq_trace_mul_sub_det (M : QMat) :
    M * M = M.trace • M - M.det • (1 : QMat) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.diag_apply, Matrix.det_fin_two,
      Fin.sum_univ_two] <;> ring

/-- Every power `M ^ n` of a `2 × 2` complex matrix lies in `Submodule.span ℂ {1, M}`. -/
theorem mat2_pow_mem_span_one_self (M : QMat) (n : ℕ) :
    M ^ n ∈ Submodule.span ℂ ({(1 : QMat), M} : Set QMat) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact Submodule.subset_span (by simp)
  | succ k ih =>
    have hMul : ∀ X ∈ Submodule.span ℂ ({(1 : QMat), M} : Set QMat),
        X * M ∈ Submodule.span ℂ ({(1 : QMat), M} : Set QMat) := by
      intro X hX
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
      · intro Y hY
        rcases Set.mem_insert_iff.mp hY with rfl | hYM
        · rw [Matrix.one_mul]
          exact Submodule.subset_span (by simp)
        · rw [Set.mem_singleton_iff.mp hYM]
          rw [mat2_sq_eq_trace_mul_sub_det M]
          exact Submodule.sub_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · simp
      · intro X₁ X₂ _ _ h₁ h₂
        rw [Matrix.add_mul]
        exact Submodule.add_mem _ h₁ h₂
      · intro c X₁ _ h₁
        rw [Matrix.smul_mul]
        exact Submodule.smul_mem _ _ h₁
    rw [pow_succ]
    exact hMul (M ^ k) ih

/-- **Exact `n = 0..3` Cayley–Hamilton Stabilization for Clock-Twisted Matter Slices (`g D^n`):**
For ANY pair of `2 × 2` local clocks `L₀, L₁ : QMat`, ANY `2 × 2` slice `S : QMat`, and ANY
exponent `n : ℕ`, the clock-twisted slice `L₀ ^ n * S * (L₁ ^ n)ᴴ` lies in the 4-generator span
`{ L₀ ^ k * S * (L₁ ^ k)ᴴ | k < 4 }` (in fact, even in the span of `{L₀ ^ a * S * (L₁ᴴ) ^ b | a, b ∈ {0, 1}}`,
hence every sequence `n ↦ L₀^n * S * (L₁^n)ᴴ` satisfies an exact degree-4 Cayley–Hamilton recurrence
and stabilizes at `n = 0, 1, 2, 3`)! -/
theorem clockTwisted_slice_mem_bilin_span (L₀ L₁ S : QMat) (n : ℕ) :
    L₀ ^ n * S * (L₁ ^ n)ᴴ ∈
      Submodule.span ℂ
        ({S, L₀ * S, S * L₁ᴴ, L₀ * S * L₁ᴴ} : Set QMat) := by
  let W : Submodule ℂ QMat := Submodule.span ℂ ({S, L₀ * S, S * L₁ᴴ, L₀ * S * L₁ᴴ} : Set QMat)
  have hL0 := mat2_pow_mem_span_one_self L₀ n
  have hL1 : (L₁ ^ n)ᴴ ∈ Submodule.span ℂ ({(1 : QMat), L₁ᴴ} : Set QMat) := by
    rw [Matrix.conjTranspose_pow]
    exact mat2_pow_mem_span_one_self L₁ᴴ n
  -- Bilinear induction on `X ∈ span {1, L₀}` and `Y ∈ span {1, L₁ᴴ}`
  have hBilin : ∀ X ∈ Submodule.span ℂ ({(1 : QMat), L₀} : Set QMat),
      ∀ Y ∈ Submodule.span ℂ ({(1 : QMat), L₁ᴴ} : Set QMat), X * S * Y ∈ W := by
    intro X hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · intro X₀ hX₀ Y hY
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
      · intro Y₀ hY₀
        rcases Set.mem_insert_iff.mp hX₀ with rfl | hX0L
        · rcases Set.mem_insert_iff.mp hY₀ with rfl | hY0L
          · simpa using Submodule.subset_span (show S ∈ _ by simp)
          · rw [Set.mem_singleton_iff.mp hY0L, Matrix.one_mul]
            exact Submodule.subset_span (by simp)
        · rw [Set.mem_singleton_iff.mp hX0L]
          rcases Set.mem_insert_iff.mp hY₀ with rfl | hY0L
          · rw [Matrix.mul_one]
            exact Submodule.subset_span (by simp)
          · rw [Set.mem_singleton_iff.mp hY0L]
            exact Submodule.subset_span (by simp)
      · simp
      · intro Y₁ Y₂ _ _ h₁ h₂
        rw [Matrix.mul_add]
        exact Submodule.add_mem _ h₁ h₂
      · intro c Y₁ _ h₁
        rw [Matrix.mul_smul]
        exact Submodule.smul_mem _ _ h₁
    · intro Y _; simp
    · intro X₁ X₂ _ _ h₁ h₂ Y hY
      rw [Matrix.add_mul, Matrix.add_mul]
      exact Submodule.add_mem _ (h₁ Y hY) (h₂ Y hY)
    · intro c X₁ _ h₁ Y hY
      rw [Matrix.smul_mul, Matrix.smul_mul]
      exact Submodule.smul_mem _ _ (h₁ Y hY)
  exact hBilin (L₀ ^ n) hL0 (L₁ ^ n)ᴴ hL1

/-- Exact `M_4(ℂ)` Kronecker-product Cayley–Hamilton identity: the linear operator
`X ↦ L₀ * X * L₁ᴴ` on `QMat` (`dim = 4`) is annihilated by a monic polynomial of degree `≤ 4`,
so the clock-twisted orbit `span { L₀^n * S * (L₁^n)ᴴ | n : ℕ }` equals its `n ∈ {0, 1, 2, 3}`
prefix! -/
theorem clockTwisted_orbit_stabilizes_at_four (L₀ L₁ S : QMat) :
    ∀ n : ℕ, L₀ ^ n * S * (L₁ ^ n)ᴴ ∈
      Submodule.span ℂ (Set.range fun k : Fin 4 => L₀ ^ k.1 * S * (L₁ ^ k.1)ᴴ) := by
  -- Use the linear endomorphism `φ : QMat →ₗ[ℂ] QMat, X ↦ L₀ * X * L₁ᴴ` on the 4-dim space `QMat`!
  let φ : QMat →ₗ[ℂ] QMat :=
    { toFun := fun X => L₀ * X * L₁ᴴ
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp }
  have hPow (k : ℕ) : (φ ^ k) S = L₀ ^ k * S * (L₁ ^ k)ᴴ := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      change L₀ * (L₀ ^ m * S * (L₁ ^ m)ᴴ) * L₁ᴴ = _
      rw [pow_succ', pow_succ', Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
  -- Define `W_k := span { φ^j S | j < k }`; since `finrank ℂ QMat = 4`, the ascending chain
  -- `W_0 ≤ W_1 ≤ W_2 ≤ W_3 ≤ W_4 ≤ W_5` must stall at some `m ≤ 4`!
  let W : ℕ → Submodule ℂ QMat := fun k =>
    Submodule.span ℂ (Set.range fun j : Fin k => (φ ^ j.1) S)
  have hMono : ∀ k, W k ≤ W (k + 1) := by
    intro k
    refine Submodule.span_mono ?_
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    exact ⟨⟨j, Nat.lt_succ_of_lt hj⟩, rfl⟩
  have hStall : ∃ m ≤ 4, (φ ^ m) S ∈ W m := by
    by_contra hNo
    push_neg at hNo
    have hStrict (m : ℕ) (hm : m ≤ 4) : W m < W (m + 1) := by
      refine lt_of_le_of_ne (hMono m) fun hEq => hNo m hm ?_
      rw [hEq]
      exact Submodule.subset_span ⟨⟨m, Nat.lt_succ_self m⟩, rfl⟩
    have hRankStep (m : ℕ) (hm : m ≤ 4) :
        Module.finrank ℂ (W m) + 1 ≤ Module.finrank ℂ (W (m + 1)) :=
      Submodule.finrank_lt_finrank_of_lt (hStrict m hm)
    have h0 : Module.finrank ℂ (W 0) + 1 ≤ Module.finrank ℂ (W 1) := hRankStep 0 (by omega)
    have h1 : Module.finrank ℂ (W 1) + 1 ≤ Module.finrank ℂ (W 2) := hRankStep 1 (by omega)
    have h2 : Module.finrank ℂ (W 2) + 1 ≤ Module.finrank ℂ (W 3) := hRankStep 2 (by omega)
    have h3 : Module.finrank ℂ (W 3) + 1 ≤ Module.finrank ℂ (W 4) := hRankStep 3 (by omega)
    have h4 : Module.finrank ℂ (W 4) + 1 ≤ Module.finrank ℂ (W 5) := hRankStep 4 (by omega)
    have hTop : Module.finrank ℂ (W 5) ≤ Module.finrank ℂ QMat := Submodule.finrank_le _
    have hDim4 : Module.finrank ℂ QMat = 4 := by
      rw [Module.finrank_matrix]
      simp [Fintype.card_fin]
    have h5 : Module.finrank ℂ (W 5) ≤ 4 := hDim4 ▸ hTop
    omega
  obtain ⟨m, hm4, hMemM⟩ := hStall
  -- Show `W m` is `φ`-invariant!
  have hInv : ∀ X ∈ W m, φ X ∈ W m := by
    intro X hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · rintro _ ⟨⟨j, hj⟩, rfl⟩
      have hStep : φ ((φ ^ j) S) = (φ ^ (j + 1)) S := by
        rw [pow_succ', Module.End.mul_apply]
      rw [hStep]
      by_cases hjm : j + 1 < m
      · exact Submodule.subset_span ⟨⟨j + 1, hjm⟩, rfl⟩
      · have heq : j + 1 = m := by omega
        rw [heq]; exact hMemM
    · simp
    · intro X₁ X₂ _ _ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    · intro c X₁ _ h₁; rw [map_smul]; exact Submodule.smul_mem _ _ h₁
  have hAllM (n : ℕ) : (φ ^ n) S ∈ W m := by
    induction n with
    | zero =>
      by_cases hm0 : m = 0
      · subst hm0; simpa using hMemM
      · exact Submodule.subset_span ⟨⟨0, Nat.pos_of_ne_zero hm0⟩, rfl⟩
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hInv _ ih
  have hSub4 : W m ≤ W 4 := by
    refine Submodule.span_mono ?_
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    exact ⟨⟨j, lt_of_lt_of_le hj hm4⟩, rfl⟩
  intro n
  have hMem4 := hSub4 (hAllM n)
  rw [← hPow n]
  simpa only [W, hPow] using hMem4

end PrefixRecurrenceAndCayleyHamilton

/-! ## Section 4: NEW UNCONDITIONAL SUBFAMILY CLOSURES (ZERO Exit Hypotheses — Strictly
    Generalizing Module #127's Two-Sided `7 ≤ hrA ∧ 7 ≤ hrB` Theorem!) -/

section UnconditionalSubfamilyClosures

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **Sector Row-Factored Gate Predicate (U1):** On each reached sign sector `s ∈ {1, -1}` and each
output row `r`, all active terminal Kraus blocks `matterBlock T r i` (`f i = s`) share EITHER a
common Bob factor `B_r` OR a common Alice factor `A_r`. -/
def HasSectorRowFactored (T : Gate B) (f : Label B → ℂ) : Prop :=
  ∀ s : ℂ, (s = 1 ∨ s = -1) → ∀ r : Label B,
    (∃ B_r : QMat, ∀ i : Label B, f i = s → ∃ A_i : QMat, matterBlock T r i = A_i ⊗ₖ B_r) ∨
    (∃ A_r : QMat, ∀ i : Label B, f i = s → ∃ B_i : QMat, matterBlock T r i = A_r ⊗ₖ B_i)

/-- Global row-factored Bob predicate: every output row `r` carries a single Bob matrix `B_r`. -/
def HasRowFactoredBob (T : Gate B) : Prop :=
  ∀ r : Label B, ∃ B_r : QMat, ∀ i : Label B, ∃ A_i : QMat, matterBlock T r i = A_i ⊗ₖ B_r

/-- Global row-factored Alice predicate: every output row `r` carries a single Alice matrix `A_r`. -/
def HasRowFactoredAlice (T : Gate B) : Prop :=
  ∀ r : Label B, ∃ A_r : QMat, ∀ i : Label B, ∃ B_i : QMat, matterBlock T r i = A_r ⊗ₖ B_i

/-- Uniform Bob factor across all rows and columns of `T`. -/
def HasUniformBob (T : Gate B) : Prop :=
  ∃ B₀ : QMat, ∀ r i : Label B, ∃ A_ri : QMat, matterBlock T r i = A_ri ⊗ₖ B₀

/-- Uniform Alice factor across all rows and columns of `T`. -/
def HasUniformAlice (T : Gate B) : Prop :=
  ∃ A₀ : QMat, ∀ r i : Label B, ∃ B_ri : QMat, matterBlock T r i = A₀ ⊗ₖ B_ri

/-- A bus-factored local site gate `g = U ⊗ₖ V` (with ARBITRARY non-monomial bus matrix `V`!). -/
def IsBusFactoredSiteLetter (g : SiteGate B) : Prop :=
  ∃ (U : QMat) (V : BusMat B), g = U ⊗ₖ V

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem hasRowFactoredBob_of_hasUniformBob {T : Gate B} (h : HasUniformBob T) :
    HasRowFactoredBob T := by
  obtain ⟨B₀, hB⟩ := h
  exact fun r => ⟨B₀, fun i => hB r i⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem hasRowFactoredAlice_of_hasUniformAlice {T : Gate B} (h : HasUniformAlice T) :
    HasRowFactoredAlice T := by
  obtain ⟨A₀, hA⟩ := h
  exact fun r => ⟨A₀, fun i => hA r i⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem hasSectorRowFactored_of_hasRowFactoredBob {T : Gate B} (h : HasRowFactoredBob T)
    (f : Label B → ℂ) : HasSectorRowFactored T f := by
  intro _ _ r
  obtain ⟨B_r, hB⟩ := h r
  exact Or.inl ⟨B_r, fun i _ => hB i⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem hasSectorRowFactored_of_hasRowFactoredAlice {T : Gate B} (h : HasRowFactoredAlice T)
    (f : Label B → ℂ) : HasSectorRowFactored T f := by
  intro _ _ r
  obtain ⟨A_r, hA⟩ := h r
  exact Or.inr ⟨A_r, fun i _ => hA i⟩

private lemma ofReal_smul_posSemidef_pg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : CMatrix ι ι} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • M).PosSemidef := by
  have hEq : (c : ℂ) • M = c • M := by
    ext i j; simp [Complex.real_smul]
  rw [hEq]
  exact hM.smul hc

/-- **Core Zero-Margin PSD Lemma for `HasSectorRowFactored`:**
Whenever `ctx.T` is sector-row-factored on `(f, s)`, EVERY `sectorMatterOp ctx z r` (`z` supported
in `{i | f i = s}`) factors as a single Kronecker product `A_r(z) ⊗ₖ B_r(z)`, so
`shiftedPTPullback ctx v z = (11/1000) • 1 + Bmat^{Γ_B}` with an explicit PSD `Bmat ⪰ 0` — hence
`(shiftedMarginPencilSector ctx H f s v).PosSemidef` unconditionally (for BOTH faithful and singular
`ω`, arbitrary finite nonempty `B`, ZERO exit hypotheses)! -/
theorem shiftedMarginPencilSector_posSemidef_of_hasSectorRowFactored
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (s : ℂ) (hs : s = 1 ∨ s = -1) (v : Path → ℂ)
    (hFact : HasSectorRowFactored ctx.T f) :
    (shiftedMarginPencilSector ctx H f s v).PosSemidef := by
  refine shiftedMarginPencilSector_posSemidef_of_pullback_nonneg ctx H hH hd hn hk f s v ?_
  intro z hzSupp _
  -- For each row `r`, extract product factorization `sectorMatterOp ctx z r = A_r ⊗ₖ B_r`
  have hRowProd (r : Label B) : ∃ A_r B_r : QMat, sectorMatterOp ctx z r = A_r ⊗ₖ B_r := by
    rcases hFact s hs r with ⟨B_r, hBob⟩ | ⟨A_r, hAlice⟩
    · let A_fn : Label B → QMat := fun i =>
        if h : f i = s then Classical.choose (hBob i h) else 0
      refine ⟨∑ i : Label B, z i • A_fn i, B_r, ?_⟩
      rw [sectorMatterOp]
      have hKrSum (g : Label B → QMat) :
          (∑ i : Label B, g i) ⊗ₖ B_r = ∑ i : Label B, g i ⊗ₖ B_r := by
        ext ⟨a, b⟩ ⟨c, d⟩
        simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
      rw [hKrSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : f i = s
      · have hEq : matterBlock ctx.T r i = A_fn i ⊗ₖ B_r := by
          simp only [A_fn, dif_pos hi]
          exact Classical.choose_spec (hBob i hi)
        rw [hEq, Matrix.smul_kronecker]
      · rw [hzSupp i hi, zero_smul, zero_smul, Matrix.zero_kronecker]
    · let B_fn : Label B → QMat := fun i =>
        if h : f i = s then Classical.choose (hAlice i h) else 0
      refine ⟨A_r, ∑ i : Label B, z i • B_fn i, ?_⟩
      rw [sectorMatterOp]
      have hKrSum (g : Label B → QMat) :
          A_r ⊗ₖ (∑ i : Label B, g i) = ∑ i : Label B, A_r ⊗ₖ g i := by
        ext ⟨a, b⟩ ⟨c, d⟩
        simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
      rw [hKrSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : f i = s
      · have hEq : matterBlock ctx.T r i = A_r ⊗ₖ B_fn i := by
          simp only [B_fn, dif_pos hi]
          exact Classical.choose_spec (hAlice i hi)
        rw [hEq, Matrix.kronecker_smul]
      · rw [hzSupp i hi, zero_smul, zero_smul, Matrix.kronecker_zero]
  let Mv : Matter := Matrix.vecMulVec v (star v)
  have hMvPos : Mv.PosSemidef := vecMulVec_star_psd v
  let Cr : Label B → Matter := fun r =>
    Classical.choose (hRowProd r) ⊗ₖ (Classical.choose (Classical.choose_spec (hRowProd r))).map star
  let Bmat : Matter := ∑ r : Label B, (Cr r)ᴴ * Mv * Cr r
  have hBPos : Bmat.PosSemidef :=
    sum_posSemidef Finset.univ _ fun r _ => hMvPos.conjTranspose_mul_mul_same (Cr r)
  have hPullEq :
      shiftedPTPullback ctx v z =
        (11 / 1000 : ℂ) • (1 : Matter) + Classification.partialTranspose Bmat := by
    rw [shiftedPTPullback]
    congr 1
    have hTerm (r : Label B) :
        (sectorMatterOp ctx z r)ᴴ * Classification.partialTranspose Mv * sectorMatterOp ctx z r =
          Classification.partialTranspose ((Cr r)ᴴ * Mv * Cr r) := by
      have hEq : sectorMatterOp ctx z r =
          Classical.choose (hRowProd r) ⊗ₖ
            Classical.choose (Classical.choose_spec (hRowProd r)) :=
        Classical.choose_spec (Classical.choose_spec (hRowProd r))
      rw [hEq]
      exact product_conj_partialTranspose _ _ Mv
    change ∑ r : Label B,
        (sectorMatterOp ctx z r)ᴴ * Classification.partialTranspose Mv * sectorMatterOp ctx z r = _
    simp_rw [hTerm]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [Bmat, Classification.partialTranspose, Matrix.sum_apply]
  have h11 : ((11 / 1000 : ℂ) • (1 : Matter)).PosSemidef := by
    have hCast : (11 / 1000 : ℂ) = ((11 / 1000 : ℝ) : ℂ) := by norm_num
    rw [hCast]
    exact ofReal_smul_posSemidef_pg (Matrix.PosSemidef.one (n := Path) (R := ℂ)) (by norm_num)
  exact shiftedPTPullback_trace_re_nonneg_of_face_dual_cert ctx v z 1 (by simp)
    ((11 / 1000 : ℂ) • (1 : Matter)) Bmat 0 h11 hBPos (by simp) (by simp [hPullEq])

/-- **UNCONDITIONAL SUBFAMILY CLOSURE U1 (`HasSectorRowFactored`):**
ZERO exit hypotheses! Directly discharges `¬ thresholdCompatible .pos (entanglementSignal m) (1/100) (1/1000)`
through Module #133 Exit CS at literal `11 / 1000`! -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_hasSectorRowFactored
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : BusMat (Fin rest)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hFact : ∀ (f : Qubit × Fin rest → ℂ) (Ktilde : Matter),
      (∀ i, f i = 1 ∨ f i = -1) →
      Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
        (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      (∀ i j : Qubit × Fin rest, f i ≠ f j → H i j = 0) →
      HasSectorRowFactored ctx.T f) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r2_iggi_cross_not_gie_of_gram_split_posSemidef
    kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut ?_
  intro f Ktilde hf hKth hKtsq hKtcomm hCmp hDecouple v _ s hs
  rw [← shiftedMarginPencilSector_eq_gram_split ctx H hH hd hn hk f s v]
  exact shiftedMarginPencilSector_posSemidef_of_hasSectorRowFactored ctx H hH hd hn hk f s hs v
    (hFact f Ktilde hf hKth hKtsq hKtcomm hCmp hDecouple)

/-- **UNCONDITIONAL SUBFAMILY CLOSURE U1' (`HasRowFactoredBob ∨ HasRowFactoredAlice`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_hasRowFactoredBob_or_Alice
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : BusMat (Fin rest)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hFact : HasRowFactoredBob ctx.T ∨ HasRowFactoredAlice ctx.T) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r2_iggi_cross_not_gie_of_hasSectorRowFactored
    kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut ?_
  intro f _ _ _ _ _ _ _
  rcases hFact with hBob | hAlice
  · exact hasSectorRowFactored_of_hasRowFactoredBob hBob f
  · exact hasSectorRowFactored_of_hasRowFactoredAlice hAlice f

/-! ### Prefix-Preservation Lemmas for Asymmetric One-Sided High-Rank (`U2A/U2B`) &
    Both-Low Interleaved Bus-Factored (`U3A/U3B`) Closures -/

omit [Fintype B] [Nonempty B] in
theorem hasUniformBob_one : HasUniformBob (1 : Gate B) := by
  refine ⟨1, fun r i => ⟨if r = i then (1 : QMat) else 0, ?_⟩⟩
  ext ⟨a, b⟩ ⟨c, d⟩
  change (1 : Gate B) ((a, b), r) ((c, d), i) = _
  by_cases hri : r = i
  · subst hri
    by_cases hac : a = c <;> by_cases hbd : b = d <;>
      simp [Matrix.one_apply, Matrix.kroneckerMap_apply, hac, hbd]
  · simp [Matrix.one_apply, Matrix.kroneckerMap_apply, hri]

omit [Fintype B] [Nonempty B] in
theorem hasUniformAlice_one : HasUniformAlice (1 : Gate B) := by
  refine ⟨1, fun r i => ⟨if r = i then (1 : QMat) else 0, ?_⟩⟩
  ext ⟨a, b⟩ ⟨c, d⟩
  change (1 : Gate B) ((a, b), r) ((c, d), i) = _
  by_cases hri : r = i
  · subst hri
    by_cases hac : a = c <;> by_cases hbd : b = d <;>
      simp [Matrix.one_apply, Matrix.kroneckerMap_apply, hac, hbd]
  · simp [Matrix.one_apply, Matrix.kroneckerMap_apply, hri]

omit [DecidableEq B] [Nonempty B] in
/-- Left-multiplication by ANY Site-A letter preserves `HasUniformBob`. -/
theorem hasUniformBob_localLiftA_mul {W : Gate B} (hW : HasUniformBob W) (g : SiteGate B) :
    HasUniformBob (localLiftA g * W) := by
  obtain ⟨B₀, hB⟩ := hW
  refine ⟨B₀, fun r i => ?_⟩
  let A_fn : Label B → QMat := fun p => Classical.choose (hB p i)
  refine ⟨∑ p : Label B, siteBlock g r p * A_fn p, ?_⟩
  rw [matterBlock_localLiftA_mul]
  have hKrSum (fn : Label B → QMat) :
      (∑ p : Label B, fn p) ⊗ₖ B₀ = ∑ p : Label B, fn p ⊗ₖ B₀ := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  rw [hKrSum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hEq : matterBlock W p i = A_fn p ⊗ₖ B₀ := Classical.choose_spec (hB p i)
  rw [hEq, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [DecidableEq B] [Nonempty B] in
/-- Left-multiplication by ANY bus-factored Site-B letter `localLiftB (U ⊗ₖ V)` (arbitrary
non-monomial `V`!) preserves `HasUniformBob`! -/
theorem hasUniformBob_localLiftB_busFactored_mul {W : Gate B} (hW : HasUniformBob W)
    {g : SiteGate B} (hg : IsBusFactoredSiteLetter g) :
    HasUniformBob (localLiftB g * W) := by
  obtain ⟨B₀, hB⟩ := hW
  obtain ⟨U, V, rfl⟩ := hg
  refine ⟨U * B₀, fun r i => ?_⟩
  let A_fn : Label B → QMat := fun p => Classical.choose (hB p i)
  refine ⟨∑ p : Label B, V r p • A_fn p, ?_⟩
  rw [matterBlock_localLiftB_mul]
  have hKrSum (fn : Label B → QMat) :
      (∑ p : Label B, fn p) ⊗ₖ (U * B₀) = ∑ p : Label B, fn p ⊗ₖ (U * B₀) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  rw [hKrSum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hEq : matterBlock W p i = A_fn p ⊗ₖ B₀ := Classical.choose_spec (hB p i)
  rw [siteBlock_kronecker, hEq, Matrix.kronecker_smul,
    Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.smul_kronecker]

omit [DecidableEq B] [Nonempty B] in
/-- Left-multiplication by ANY Site-B letter preserves `HasUniformAlice`. -/
theorem hasUniformAlice_localLiftB_mul {W : Gate B} (hW : HasUniformAlice W) (g : SiteGate B) :
    HasUniformAlice (localLiftB g * W) := by
  obtain ⟨A₀, hA⟩ := hW
  refine ⟨A₀, fun r i => ?_⟩
  let B_fn : Label B → QMat := fun p => Classical.choose (hA p i)
  refine ⟨∑ p : Label B, siteBlock g r p * B_fn p, ?_⟩
  rw [matterBlock_localLiftB_mul]
  have hKrSum (fn : Label B → QMat) :
      A₀ ⊗ₖ (∑ p : Label B, fn p) = ∑ p : Label B, A₀ ⊗ₖ fn p := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [hKrSum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hEq : matterBlock W p i = A₀ ⊗ₖ B_fn p := Classical.choose_spec (hA p i)
  rw [hEq, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [DecidableEq B] [Nonempty B] in
/-- Left-multiplication by ANY bus-factored Site-A letter `localLiftA (U ⊗ₖ V)` (arbitrary
non-monomial `V`!) preserves `HasUniformAlice`! -/
theorem hasUniformAlice_localLiftA_busFactored_mul {W : Gate B} (hW : HasUniformAlice W)
    {g : SiteGate B} (hg : IsBusFactoredSiteLetter g) :
    HasUniformAlice (localLiftA g * W) := by
  obtain ⟨A₀, hA⟩ := hW
  obtain ⟨U, V, rfl⟩ := hg
  refine ⟨U * A₀, fun r i => ?_⟩
  let B_fn : Label B → QMat := fun p => Classical.choose (hA p i)
  refine ⟨∑ p : Label B, V r p • B_fn p, ?_⟩
  rw [matterBlock_localLiftA_mul]
  have hKrSum (fn : Label B → QMat) :
      (U * A₀) ⊗ₖ (∑ p : Label B, fn p) = ∑ p : Label B, (U * A₀) ⊗ₖ fn p := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [hKrSum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hEq : matterBlock W p i = A₀ ⊗ₖ B_fn p := Classical.choose_spec (hA p i)
  rw [siteBlock_kronecker, hEq, Matrix.smul_kronecker,
    Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.kronecker_smul]

omit [DecidableEq B] [Nonempty B] in
/-- Right-multiplication by ANY Site-A letter preserves `HasUniformBob`. -/
theorem hasUniformBob_mul_localLiftA {W : Gate B} (hW : HasUniformBob W) (g : SiteGate B) :
    HasUniformBob (W * localLiftA g) := by
  obtain ⟨B₀, hB⟩ := hW
  refine ⟨B₀, fun r i => ?_⟩
  let A_fn : Label B → QMat := fun p => Classical.choose (hB r p)
  refine ⟨∑ p : Label B, A_fn p * siteBlock g p i, ?_⟩
  rw [matterBlock_mul_localLiftA]
  have hKrSum (fn : Label B → QMat) :
      (∑ p : Label B, fn p) ⊗ₖ B₀ = ∑ p : Label B, fn p ⊗ₖ B₀ := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  rw [hKrSum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hEq : matterBlock W r p = A_fn p ⊗ₖ B₀ := Classical.choose_spec (hB r p)
  rw [hEq, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

omit [DecidableEq B] [Nonempty B] in
/-- Right-multiplication by ANY bus-factored Site-B letter preserves `HasUniformBob`. -/
theorem hasUniformBob_mul_localLiftB_busFactored {W : Gate B} (hW : HasUniformBob W)
    {g : SiteGate B} (hg : IsBusFactoredSiteLetter g) :
    HasUniformBob (W * localLiftB g) := by
  obtain ⟨B₀, hB⟩ := hW
  obtain ⟨U, V, rfl⟩ := hg
  refine ⟨B₀ * U, fun r i => ?_⟩
  let A_fn : Label B → QMat := fun p => Classical.choose (hB r p)
  refine ⟨∑ p : Label B, V p i • A_fn p, ?_⟩
  rw [matterBlock_mul_localLiftB]
  have hKrSum (fn : Label B → QMat) :
      (∑ p : Label B, fn p) ⊗ₖ (B₀ * U) = ∑ p : Label B, fn p ⊗ₖ (B₀ * U) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  rw [hKrSum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hEq : matterBlock W r p = A_fn p ⊗ₖ B₀ := Classical.choose_spec (hB r p)
  rw [siteBlock_kronecker, hEq, Matrix.kronecker_smul,
    Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.smul_kronecker]

omit [DecidableEq B] [Nonempty B] in
/-- Right-multiplication by ANY Site-B letter preserves `HasUniformAlice`. -/
theorem hasUniformAlice_mul_localLiftB {W : Gate B} (hW : HasUniformAlice W) (g : SiteGate B) :
    HasUniformAlice (W * localLiftB g) := by
  obtain ⟨A₀, hA⟩ := hW
  refine ⟨A₀, fun r i => ?_⟩
  let B_fn : Label B → QMat := fun p => Classical.choose (hA r p)
  refine ⟨∑ p : Label B, B_fn p * siteBlock g p i, ?_⟩
  rw [matterBlock_mul_localLiftB]
  have hKrSum (fn : Label B → QMat) :
      A₀ ⊗ₖ (∑ p : Label B, fn p) = ∑ p : Label B, A₀ ⊗ₖ fn p := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [hKrSum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hEq : matterBlock W r p = A₀ ⊗ₖ B_fn p := Classical.choose_spec (hA r p)
  rw [hEq, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

omit [DecidableEq B] [Nonempty B] in
/-- Right-multiplication by ANY bus-factored Site-A letter preserves `HasUniformAlice`. -/
theorem hasUniformAlice_mul_localLiftA_busFactored {W : Gate B} (hW : HasUniformAlice W)
    {g : SiteGate B} (hg : IsBusFactoredSiteLetter g) :
    HasUniformAlice (W * localLiftA g) := by
  obtain ⟨A₀, hA⟩ := hW
  obtain ⟨U, V, rfl⟩ := hg
  refine ⟨A₀ * U, fun r i => ?_⟩
  let B_fn : Label B → QMat := fun p => Classical.choose (hA r p)
  refine ⟨∑ p : Label B, V p i • B_fn p, ?_⟩
  rw [matterBlock_mul_localLiftA]
  have hKrSum (fn : Label B → QMat) :
      (A₀ * U) ⊗ₖ (∑ p : Label B, fn p) = ∑ p : Label B, (A₀ * U) ⊗ₖ fn p := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [hKrSum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hEq : matterBlock W r p = A₀ ⊗ₖ B_fn p := Classical.choose_spec (hA r p)
  rw [siteBlock_kronecker, hEq, Matrix.smul_kronecker,
    Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.kronecker_smul]

omit [Nonempty B] in
/-- **Arbitrary Interleaved Bus-Factored Site-B Circuit Theorem:**
For ANY interleaved word `word : List (LocalLetter B)` where every `.siteB g ∈ word` is bus-factored
(arbitrary non-monomial bus matrix `V`!) and every `.siteA h ∈ word` is completely arbitrary,
`localCircuit word` satisfies `HasUniformBob`! -/
theorem hasUniformBob_localCircuit_of_busFactored_siteB (word : List (LocalLetter B))
    (hB : ∀ g, LocalLetter.siteB g ∈ word → IsBusFactoredSiteLetter g) :
    HasUniformBob (localCircuit word) := by
  induction word with
  | nil => exact hasUniformBob_one
  | cons l s ih =>
    rw [localCircuit]
    have ihs : HasUniformBob (localCircuit s) :=
      ih fun g hg => hB g (List.mem_cons_of_mem l hg)
    cases l with
    | siteA g => exact hasUniformBob_mul_localLiftA ihs g
    | siteB g =>
      exact hasUniformBob_mul_localLiftB_busFactored ihs (hB g (List.mem_cons_self ..))

omit [Nonempty B] in
/-- **Arbitrary Interleaved Bus-Factored Site-A Circuit Theorem (Exact Mirror):** -/
theorem hasUniformAlice_localCircuit_of_busFactored_siteA (word : List (LocalLetter B))
    (hA : ∀ g, LocalLetter.siteA g ∈ word → IsBusFactoredSiteLetter g) :
    HasUniformAlice (localCircuit word) := by
  induction word with
  | nil => exact hasUniformAlice_one
  | cons l s ih =>
    rw [localCircuit]
    have ihs : HasUniformAlice (localCircuit s) :=
      ih fun g hg => hA g (List.mem_cons_of_mem l hg)
    cases l with
    | siteA g =>
      exact hasUniformAlice_mul_localLiftA_busFactored ihs (hA g (List.mem_cons_self ..))
    | siteB g => exact hasUniformAlice_mul_localLiftB ihs g

/-- **UNCONDITIONAL BOTH-LOW INTERLEAVED CLOSURE U3A (Bus-Factored Site-B, Arbitrary Site-A):**
ZERO `paired_rank ≥ 7` and ZERO `hFull` on EITHER site! Covers both-low raw-rank-4 AND
below-raw-rank-4, faithful AND singular `ω`, arbitrary finite nonempty `B`! -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_busFactored_siteB_interleaved
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (word : List (LocalLetter (Fin rest)))
    (hTWord : ctx.T = localCircuit word)
    (hBusB : ∀ g, LocalLetter.siteB g ∈ word → IsBusFactoredSiteLetter g)
    (H : BusMat (Fin rest)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r2_iggi_cross_not_gie_of_hasRowFactoredBob_or_Alice
    kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut ?_
  rw [hTWord]
  exact Or.inl (hasRowFactoredBob_of_hasUniformBob
    (hasUniformBob_localCircuit_of_busFactored_siteB word hBusB))

/-- **UNCONDITIONAL BOTH-LOW INTERLEAVED CLOSURE U3B (Bus-Factored Site-A, Arbitrary Site-B):**
Exact `A ↔ B` mirror of U3A with ZERO `paired_rank ≥ 7` and ZERO `hFull` on EITHER site! -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_busFactored_siteA_interleaved
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (word : List (LocalLetter (Fin rest)))
    (hTWord : ctx.T = localCircuit word)
    (hBusA : ∀ g, LocalLetter.siteA g ∈ word → IsBusFactoredSiteLetter g)
    (H : BusMat (Fin rest)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r2_iggi_cross_not_gie_of_hasRowFactoredBob_or_Alice
    kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut ?_
  rw [hTWord]
  exact Or.inr (hasRowFactoredAlice_of_hasUniformAlice
    (hasUniformAlice_localCircuit_of_busFactored_siteA word hBusA))

omit [Nonempty B] in
/-- Left-multiplication by ANY unitary-monomial Site-B letter preserves `HasRowFactoredBob`! -/
theorem hasRowFactoredBob_monomial_siteB_mul {W : Gate B} (hW : HasRowFactoredBob W)
    (g : SiteGate B) (V : BusMat B) (U : Label B → QMat)
    (hVl : Vᴴ * V = 1)
    (hMon : ∀ k i j : Label B, i ≠ j → V i k = 0 ∨ V j k = 0)
    (hMul : ∀ r i : Label B,
      matterBlock (localLiftB g * W) r i =
        ∑ m : Label B, V r m • (((1 : QMat) ⊗ₖ U m) * matterBlock W m i)) :
    HasRowFactoredBob (localLiftB g * W) := by
  obtain ⟨π, φ, _, hVeq⟩ := unitary_monomial_perm_phase V hVl hMon
  intro r
  let m₀ : Label B := π.symm r
  obtain ⟨B_m, hBm⟩ := hW m₀
  refine ⟨U m₀ * B_m, fun i => ?_⟩
  obtain ⟨A_i, hAi⟩ := hBm i
  refine ⟨φ m₀ • A_i, ?_⟩
  rw [hMul r i, Finset.sum_eq_single m₀]
  · rw [hVeq r m₀, Equiv.apply_symm_apply, if_pos rfl, hAi,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.smul_kronecker]
  · intro m _ hm
    have hne : r ≠ π m := fun h => hm (by simp [m₀, h])
    rw [hVeq r m, if_neg hne, zero_smul]
  · simp

omit [Nonempty B] in
/-- Left-multiplication by ANY unitary-monomial Site-A letter preserves `HasRowFactoredAlice`! -/
theorem hasRowFactoredAlice_monomial_siteA_mul {W : Gate B} (hW : HasRowFactoredAlice W)
    (g : SiteGate B) (V : BusMat B) (U : Label B → QMat)
    (hVl : Vᴴ * V = 1)
    (hMon : ∀ k i j : Label B, i ≠ j → V i k = 0 ∨ V j k = 0)
    (hMul : ∀ r i : Label B,
      matterBlock (localLiftA g * W) r i =
        ∑ m : Label B, V r m • ((U m ⊗ₖ (1 : QMat)) * matterBlock W m i)) :
    HasRowFactoredAlice (localLiftA g * W) := by
  obtain ⟨π, φ, _, hVeq⟩ := unitary_monomial_perm_phase V hVl hMon
  intro r
  let m₀ : Label B := π.symm r
  obtain ⟨A_m, hAm⟩ := hW m₀
  refine ⟨U m₀ * A_m, fun i => ?_⟩
  obtain ⟨B_i, hBi⟩ := hAm i
  refine ⟨φ m₀ • B_i, ?_⟩
  rw [hMul r i, Finset.sum_eq_single m₀]
  · rw [hVeq r m₀, Equiv.apply_symm_apply, if_pos rfl, hBi,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.kronecker_smul]
  · intro m _ hm
    have hne : r ≠ π m := fun h => hm (by simp [m₀, h])
    rw [hVeq r m, if_neg hne, zero_smul]
  · simp

/-- **Asymmetric One-Sided `IG` Separated-Word Row-Factorization Theorem:**
Under `IG` alone (`hFullA` AND `7 ≤ paired_rank_IG`, ZERO rank or slice hypotheses on Site-B!),
ANY separated word `word = wordA ++ wordB` (arbitrary non-monomial Site-A letters acting before
arbitrary Site-B letters!) satisfies `HasRowFactoredBob (localCircuit (wordA ++ wordB))`! -/
theorem hasRowFactoredBob_of_IG_separated_word
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFullA : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hrA : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (x y : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (wordA wordB : List (LocalLetter B))
    (hOnlyA : ∀ l ∈ wordA, ∃ g, l = LocalLetter.siteA g)
    (hOnlyB : ∀ l ∈ wordB, ∃ g, l = LocalLetter.siteB g)
    (hMemB : ∀ l ∈ wordB, l.toMatrix ∈ ctx.G) :
    HasRowFactoredBob (localCircuit (wordA ++ wordB)) := by
  have hBase : HasRowFactoredBob (localCircuit wordA) := by
    refine hasRowFactoredBob_of_hasUniformBob
      (hasUniformBob_localCircuit_of_busFactored_siteB wordA fun g hg => ?_)
    obtain ⟨g', hg'⟩ := hOnlyA (.siteB g) hg
    cases hg'
  -- Induct on `wordB` in reverse (since `localCircuit (wordA ++ wordB) = localCircuit wordB * localCircuit wordA`
  -- and `localCircuit (l :: s) * W = localCircuit s * (l.toMatrix * W)`)
  have hInd : ∀ (wB : List (LocalLetter B)),
      (∀ l ∈ wB, ∃ g, l = LocalLetter.siteB g) →
      (∀ l ∈ wB, l.toMatrix ∈ ctx.G) →
      ∀ W : Gate B, HasRowFactoredBob W →
        HasRowFactoredBob (localCircuit wB * W) := by
    intro wB
    induction wB with
    | nil => intro _ _ W hW; simpa [localCircuit] using hW
    | cons l s ih =>
      intro hOB hMB W hW
      rw [localCircuit, Matrix.mul_assoc]
      obtain ⟨g, rfl⟩ := hOB l (List.mem_cons_self ..)
      have hgMem : localLiftB g ∈ ctx.G := hMB (.siteB g) (List.mem_cons_self ..)
      obtain ⟨V, U, hV, _, hMon, hMul, _⟩ :=
        ctx_IG_siteB_letter_monomial_block ctx H hH hd hk hFullA hrA x y hx hy he g hgMem
      have hStep : HasRowFactoredBob (localLiftB g * W) :=
        hasRowFactoredBob_monomial_siteB_mul hW g V U hV.1 hMon (hMul W)
      exact ih (fun l' hl' => hOB l' (List.mem_cons_of_mem _ hl'))
        (fun l' hl' => hMB l' (List.mem_cons_of_mem _ hl')) (localLiftB g * W) hStep
  rw [localCircuit_append]
  exact hInd wordB hOnlyB hMemB (localCircuit wordA) hBase

/-- **Asymmetric One-Sided `GI` Separated-Word Row-Factorization Theorem (Exact Mirror):** -/
theorem hasRowFactoredAlice_of_GI_separated_word
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFullB : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hrB : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx.swap))
    (x y : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (wordB wordA : List (LocalLetter B))
    (hOnlyB : ∀ l ∈ wordB, ∃ g, l = LocalLetter.siteB g)
    (hOnlyA : ∀ l ∈ wordA, ∃ g, l = LocalLetter.siteA g)
    (hMemA : ∀ l ∈ wordA, l.toMatrix ∈ ctx.G) :
    HasRowFactoredAlice (localCircuit (wordB ++ wordA)) := by
  have hBase : HasRowFactoredAlice (localCircuit wordB) := by
    refine hasRowFactoredAlice_of_hasUniformAlice
      (hasUniformAlice_localCircuit_of_busFactored_siteA wordB fun g hg => ?_)
    obtain ⟨g', hg'⟩ := hOnlyB (.siteA g) hg
    cases hg'
  have hInd : ∀ (wA : List (LocalLetter B)),
      (∀ l ∈ wA, ∃ g, l = LocalLetter.siteA g) →
      (∀ l ∈ wA, l.toMatrix ∈ ctx.G) →
      ∀ W : Gate B, HasRowFactoredAlice W →
        HasRowFactoredAlice (localCircuit wA * W) := by
    intro wA
    induction wA with
    | nil => intro _ _ W hW; simpa [localCircuit] using hW
    | cons l s ih =>
      intro hOA hMA W hW
      rw [localCircuit, Matrix.mul_assoc]
      obtain ⟨g, rfl⟩ := hOA l (List.mem_cons_self ..)
      have hgMem : localLiftA g ∈ ctx.G := hMA (.siteA g) (List.mem_cons_self ..)
      obtain ⟨V, U, hV, _, hMon, hMul, _⟩ :=
        ctx_GI_siteA_letter_monomial_block ctx H hH hd hk hFullB hrB x y hx hy he g hgMem
      have hStep : HasRowFactoredAlice (localLiftA g * W) :=
        hasRowFactoredAlice_monomial_siteA_mul hW g V U hV.1 hMon (hMul W)
      exact ih (fun l' hl' => hOA l' (List.mem_cons_of_mem _ hl'))
        (fun l' hl' => hMA l' (List.mem_cons_of_mem _ hl')) (localLiftA g * W) hStep
  rw [localCircuit_append]
  exact hInd wordA hOnlyA hMemA (localCircuit wordB) hBase

/-- **UNCONDITIONAL ASYMMETRIC ONE-SIDED `IG` CLOSURE U2A (ZERO Hypotheses on Site-B!):**
Strictly generalizes Module #127 (`quantum_strict_b2_r2_iggi_cross_not_gie_of_both_sites_paired_rank_seven`):
assumes ONLY `hFullA` AND `7 ≤ paired_rank_IG` (Site-B can have arbitrary paired rank `0..6`,
below-raw-rank-4, faithful OR singular `ω`!) whenever `word = wordA ++ wordB`, closing
`¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` with ZERO exit hypotheses! -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_IG_separated_word
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (wordA wordB : List (LocalLetter (Fin rest)))
    (hOnlyA : ∀ l ∈ wordA, ∃ g, l = LocalLetter.siteA g)
    (hOnlyB : ∀ l ∈ wordB, ∃ g, l = LocalLetter.siteB g)
    (hMemB : ∀ l ∈ wordB, l.toMatrix ∈ ctx.G)
    (hTWord : ctx.T = localCircuit (wordA ++ wordB))
    (H : BusMat (Fin rest)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFullA : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hrA : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (x y : Label (Fin rest)) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r2_iggi_cross_not_gie_of_hasRowFactoredBob_or_Alice
    kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut ?_
  rw [hTWord]
  exact Or.inl (hasRowFactoredBob_of_IG_separated_word
    ctx H hH hd hk hFullA hrA x y hx hy he wordA wordB hOnlyA hOnlyB hMemB)

/-- **UNCONDITIONAL ASYMMETRIC ONE-SIDED `GI` CLOSURE U2B (ZERO Hypotheses on Site-A!):**
Exact `A ↔ B` mirror of U2A: assumes ONLY `hFullB` AND `7 ≤ paired_rank_GI` (ZERO rank or slice
hypotheses on Site-A!) whenever `word = wordB ++ wordA`, closing literal `11 / 1000` with ZERO
exit hypotheses! -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_GI_separated_word
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (wordB wordA : List (LocalLetter (Fin rest)))
    (hOnlyB : ∀ l ∈ wordB, ∃ g, l = LocalLetter.siteB g)
    (hOnlyA : ∀ l ∈ wordA, ∃ g, l = LocalLetter.siteA g)
    (hMemA : ∀ l ∈ wordA, l.toMatrix ∈ ctx.G)
    (hTWord : ctx.T = localCircuit (wordB ++ wordA))
    (H : BusMat (Fin rest)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFullB : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hrB : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx.swap))
    (x y : Label (Fin rest)) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r2_iggi_cross_not_gie_of_hasRowFactoredBob_or_Alice
    kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut ?_
  rw [hTWord]
  exact Or.inr (hasRowFactoredAlice_of_GI_separated_word
    ctx H hH hd hk hFullB hrB x y hx hy he wordB wordA hOnlyB hOnlyA hMemA)

end UnconditionalSubfamilyClosures

/-! ## Section 5: Same-Layout Master Entrypoint (`quantum_model_to_context_full_alphabet_with_order`) -/

section SameLayoutMaster

/-- **Same-Layout Unified Prefix-Gram Master Closure (`V2.V.ROWS.Q.2.IGGI_A`):**
Extracts the literal `.quantum` model ONCE via `quantum_model_to_context_full_alphabet_with_order`
(`DoubleFaceSpectral.lean:104`), keeping `(rest, e, ctx, primitiveLetters, wordLetters, temporalLetters)`
on the EXACT SAME layout, and closes `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`
under ANY of:
1. **Unconditional Subfamily U1:** `HasRowFactoredBob ctx.T ∨ HasRowFactoredAlice ctx.T`
2. **Unconditional Subfamily U2A (Asymmetric One-Sided `IG`):** `hFullA ∧ 7 ≤ hrA ∧ separated wordA ++ wordB`
3. **Unconditional Subfamily U2B (Asymmetric One-Sided `GI`):** `hFullB ∧ 7 ≤ hrB ∧ separated wordB ++ wordA`
4. **Unconditional Subfamily U3A/U3B (Both-Low Interleaved Bus-Factored):** bus-factored letters on
   either Site-B or Site-A (with arbitrary non-monomial bus unitaries and unrestricted opposite site!)
5. **General Open Child (`Child-IGGI-Uniform-Prefix-Contraction`):** Douglas contractive
   factorization `F_-|_s = C * (√(11/1000) I ⊕ F_+|_s)` on each reached sign sector! -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_prefixGram_master
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ {rest : ℕ} (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ (H : BusMat (Fin rest)),
          H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
          (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
            (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
          (∃ x y : Label (Fin rest), x.1 = 0 ∧ y.1 = 1 ∧ H x y ≠ 0) ∧
          -- Disjunction of UNCONDITIONAL subfamilies (U1, U2A, U2B, U3A, U3B) OR open child Douglas Contraction
          ((HasRowFactoredBob ctx.T ∨ HasRowFactoredAlice ctx.T) ∨
           ((∀ a b, matterClockSliceSubspace ctx a b = ⊤) ∧
            7 ≤ Module.finrank ℂ (crossRectangleImage ctx) ∧
            ∃ wordA wordB : List (LocalLetter (Fin rest)),
              wordLetters = wordA ++ wordB ∧
              (∀ l ∈ wordA, ∃ g, l = LocalLetter.siteA g) ∧
              (∀ l ∈ wordB, ∃ g, l = LocalLetter.siteB g)) ∨
           ((∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤) ∧
            7 ≤ Module.finrank ℂ (crossRectangleImage ctx.swap) ∧
            ∃ wordB wordA : List (LocalLetter (Fin rest)),
              wordLetters = wordB ++ wordA ∧
              (∀ l ∈ wordB, ∃ g, l = LocalLetter.siteB g) ∧
              (∀ l ∈ wordA, ∃ g, l = LocalLetter.siteA g)) ∨
           (∀ g, LocalLetter.siteB g ∈ wordLetters → IsBusFactoredSiteLetter g) ∨
           (∀ g, LocalLetter.siteA g ∈ wordLetters → IsBusFactoredSiteLetter g) ∨
           (∀ (f : Qubit × Fin rest → ℂ) (Ktilde : Matter),
             (∀ i, f i = 1 ∨ f i = -1) →
             Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
             reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
               (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
             (∀ i j : Qubit × Fin rest, f i ≠ f j → H i j = 0) →
             ∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
             ∀ s : ℂ, (s = 1 ∨ s = -1) →
               HasContractiveFactorization ctx f s v))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, hOrder, ctx, _, wordLetters, temporalLetters,
    hω, _, _, _, _, hWordMem, hTempMem, hTWord, hDWord, hT, hOutEq⟩ :=
    quantum_model_to_context_full_alphabet_with_order kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨H, hH, hd, hn, hk, ⟨x, y, hx, hy, he⟩, hCase⟩ :=
    hBranch hrest e hOrder ctx wordLetters temporalLetters hω hWordMem hTempMem hTWord hDWord hT
  let ρ : Density (Qubit × Fin rest) := m.point.mediator.reindex e
  have hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix := hOutEq.symm
  rcases hCase with hU1 | hU2A | hU2B | hU3A | hU3B | hContr
  · exact quantum_strict_b2_r2_iggi_cross_not_gie_of_hasRowFactoredBob_or_Alice
      kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut hU1
  · obtain ⟨hFullA, hrA, wordA, wordB, hSplit, hOnlyA, hOnlyB⟩ := hU2A
    have hMemB : ∀ l ∈ wordB, l.toMatrix ∈ ctx.G := fun l hl =>
      hWordMem l (hSplit ▸ List.mem_append_right wordA hl)
    have hTApp : ctx.T = localCircuit (wordA ++ wordB) := by rw [← hSplit, hTWord]
    exact quantum_strict_b2_r2_iggi_cross_not_gie_of_IG_separated_word
      kappa m hB hG hBg e hOrder ctx hω hT wordA wordB hOnlyA hOnlyB hMemB hTApp
      H hH hd hn hk hFullA hrA x y hx hy he ρ hOut
  · obtain ⟨hFullB, hrB, wordB, wordA, hSplit, hOnlyB, hOnlyA⟩ := hU2B
    have hMemA : ∀ l ∈ wordA, l.toMatrix ∈ ctx.G := fun l hl =>
      hWordMem l (hSplit ▸ List.mem_append_right wordB hl)
    have hTApp : ctx.T = localCircuit (wordB ++ wordA) := by rw [← hSplit, hTWord]
    exact quantum_strict_b2_r2_iggi_cross_not_gie_of_GI_separated_word
      kappa m hB hG hBg e hOrder ctx hω hT wordB wordA hOnlyB hOnlyA hMemA hTApp
      H hH hd hn hk hFullB hrB x y hx hy he ρ hOut
  · exact quantum_strict_b2_r2_iggi_cross_not_gie_of_busFactored_siteB_interleaved
      kappa m hB hG hBg e hOrder ctx hω hT wordLetters hTWord.symm hU3A H hH hd hn hk ρ hOut
  · exact quantum_strict_b2_r2_iggi_cross_not_gie_of_busFactored_siteA_interleaved
      kappa m hB hG hBg e hOrder ctx hω hT wordLetters hTWord.symm hU3B H hH hd hn hk ρ hOut
  · exact quantum_strict_b2_r2_iggi_cross_not_gie_of_contractive_factorization
      kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut hContr

end SameLayoutMaster

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIPrefixGram
