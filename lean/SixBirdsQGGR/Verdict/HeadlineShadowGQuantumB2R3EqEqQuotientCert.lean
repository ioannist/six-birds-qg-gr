import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqMomentSep

/-!
# Unconditional Equatorial-PSD Support-Hit Law, Literal Signed-Orbit Coupled-Kernel Residual
(`A_Y`, `X_Y`), Cubic Determinant Ideal Return, and Branch-Local Consumer for `V2.V.ROWS.Q.3.EQ_EQ`

**Wave:** `WAVE-20261201-EQEQ-LITERAL-SPLIT-CLOCK-QUOTIENT-CERTIFICATE-NEON`
**Leaf:** `V2.V.ROWS.Q.3.EQ_EQ`
**Route:** `ROUTE-B2-R3-EQEQ-LITERAL-SPLIT-CLOCK-QUOTIENT-CERTIFICATE`

## Architecture (Strictly Additive, Arbitrary Finite Nonempty `B`, ZERO `PosDef`, ZERO Canonical-Arm Assumption)

1. **Section 1 — Unconditional Every-Nonzero-Equatorial-PSD-Row-Hits-Support Theorem:**
   - Proves constructively (`exists_complex_sqrt`, `exists_nonzero_product_in_two_span`) that every
     2D complex subspace of `ℂ² ⊗ ℂ²` contains a nonzero product vector `u ⊗ v`.
   - Proves (`rank1_equatorial_is_product`) that every nonzero rank-1 equatorial matrix `|ψ⟩⟨ψ|`
     is automatically a product state (`ψ (0,0) * ψ (1,1) = ψ (0,1) * ψ (1,0)`).
   - Proves (`no_nonzero_product_in_ker_separable_eqEq`) that for ANY `EquatorialMatchingContext ctx`
     (singular OR faithful!), no nonzero product vector `u ⊗ v` lies in `ker (ctx.ω.matrix)`,
     because any such vector splits `ctx.hSep` into a `≤ 2`-dimensional `sliceSubspaceA_r3`,
     contradicting `h.sliceA` (dimension `3`).
   - Proves **`equatorial_psd_hits_support`** and **`equatorial_psd_trace_pos`**: EVERY nonzero
     equatorial PSD matrix `Q` (`IsEquatorial Q ∧ Q.PosSemidef ∧ Q ≠ 0`) satisfies
     `ctx.ω.matrix * Q ≠ 0` and `0 < (ctx.ω.matrix * Q).trace.re`, **unconditionally removing the
     explicit `hHit` hypothesis from `false_of_psd_support_hit`** (`false_of_equatorial_psd_in_orbitPlusPerp`)!

2. **Section 2 — Literal Signed-Orbit Coupled-Kernel Residual (`A_Y`, `X_Y`) & Exact Pairing Law:**
   - For ANY literal generator set `Γ ⊆ ctx.G` (containing actual letters of BOTH `m.core.word`
     and `m.temporalWord`, including non-canonical twisted split clocks `d_A q, d_B qᴴ`!) and
     ANY `Y ∈ signedOrbitSubspace Γ`:
     * `busOffdiagContraction ω Y := offdiag (Tr_{AB}[(ω ⊗ I) Y])` (`A_Y`),
     * `coupledKernelResidual ctx H Y := ‖H‖_F² • A_Y - ⟨H, A_Y⟩_F • H` (`X_Y`).
   - Proves unconditionally (ZERO `PosDef` needed!):
     * `coupledKernelResidual_mem_kernel`: `X_Y ∈ InQuantumShadowKernel ctx.ω.matrix ctx.T` and `X_Y.IsHermitian`,
     * `coupledKernelResidual_pairing_eq`: `‖H‖_F² * (Y * (ω ⊗ₖ X_Y)).trace = (X_Yᴴ * X_Y).trace`,
     * **`false_of_coupledKernelResidual_ne_zero`**: ANY `Y ∈ signedOrbitSubspace Γ` with `X_Y ≠ 0`
       immediately yields `False`!

3. **Section 3 — Exact Cubic Determinant Ideal Return (`det C(R) = ∑ ℓ_j(R) q_j(R)`):**
   - Proves **`false_of_det_cubic_ideal_mem`**: if `det (equatorialCoeff R) = ∑ j, ℓ j R * q j R`
     for all equatorial `R`, where each linear form `ℓ j` vanishes on `signedEquatorialDual Γ Xfam`
     (in particular literal contraction rows `ℓ j R = hermInner (Y_j) (R ⊗ₖ X_j)`), then `False`
     follows via `false_of_det_zero_on_signedDual_singular` (ZERO `PosDef`!).

4. **Section 4 — Branch-Local Quotient-Certificate Consumer & Model-Level Master Return:**
   - **`false_of_eqEq_quotientCert`**: direct branch-local theorem taking
     `(ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)` directly (eliminating
     `EqEqMomentSep.lean:1170`'s over-broad `hBranch` callback!) and discharging `False` via ANY of:
     (i) `∃ Y ∈ signedOrbitSubspace Γ, coupledKernelResidual ctx h.H Y ≠ 0`,
     (ii) `∃ Q, IsEquatorial Q ∧ Q.PosSemidef ∧ Q ≠ 0 ∧ InOrbitPlusPerp ctx Q` (ZERO `hHit`!), or
     (iii) cubic determinant ideal membership `det C(R) = ∑ ℓ_j(R) q_j(R)`.
   - **`quantum_strict_b2_r3_eq_eq_quotientCert_not_gie`**: model-level master consumer retaining
     the literal `ctx.T = reindexedCircuit m e m.core.word` witness alongside `wordLetters` and
     `temporalLetters` on arbitrary finite nonempty `B = Fin rest` at literal `1 / 100, 1 / 1000`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqQuotientCert

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3EqEqMatchCloseAll HeadlineShadowGQuantumB2R3EqEqSignFiber
open HeadlineShadowGQuantumB2R3EqEqConeDichotomy HeadlineShadowGQuantumB2R3EqEqFibreElim
open HeadlineShadowGQuantumB2R3EqEqObsGramian HeadlineShadowGQuantumB2R3EqEqMomentSep

private abbrev Bus (B : Type) := Qubit × B
private abbrev PMat := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))

/-! ## Section 1: Unconditional Every-Nonzero-Equatorial-PSD-Row-Hits-Support Theorem -/

/-- Explicit constructive square root in `ℂ` (via `Real.sqrt` on modulus and real part). -/
private lemma exists_complex_sqrt (w : ℂ) : ∃ r : ℂ, r * r = w := by
  let m : ℝ := Real.sqrt (w.re * w.re + w.im * w.im)
  have hm_nonneg : 0 ≤ m := Real.sqrt_nonneg _
  have hm_sq : m * m = w.re * w.re + w.im * w.im :=
    Real.mul_self_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  have hre_le_m : |w.re| ≤ m := by
    have h1 : |w.re| * |w.re| ≤ m * m := by
      rw [abs_mul_abs_self, hm_sq]
      linarith [mul_self_nonneg w.im]
    nlinarith [abs_nonneg w.re]
  have hp_nn : 0 ≤ (m + w.re) / 2 := by
    have := neg_abs_le w.re
    linarith
  have hq_nn : 0 ≤ (m - w.re) / 2 := by
    have := le_abs_self w.re
    linarith
  let x : ℝ := Real.sqrt ((m + w.re) / 2)
  let y : ℝ := Real.sqrt ((m - w.re) / 2)
  have hx_nn : 0 ≤ x := Real.sqrt_nonneg _
  have hy_nn : 0 ≤ y := Real.sqrt_nonneg _
  have hx_sq : x * x = (m + w.re) / 2 := Real.mul_self_sqrt hp_nn
  have hy_sq : y * y = (m - w.re) / 2 := Real.mul_self_sqrt hq_nn
  have hxy_sq : (2 * x * y) * (2 * x * y) = w.im * w.im := by
    calc
      (2 * x * y) * (2 * x * y) = 4 * (x * x) * (y * y) := by ring
      _ = 4 * ((m + w.re) / 2) * ((m - w.re) / 2) := by rw [hx_sq, hy_sq]
      _ = m * m - w.re * w.re := by ring
      _ = w.im * w.im := by rw [hm_sq]; ring
  have h2xy_nn : 0 ≤ 2 * x * y := by positivity
  by_cases him : 0 ≤ w.im
  · refine ⟨⟨x, y⟩, Complex.ext ?_ ?_⟩
    · simp only [Complex.mul_re]
      linarith
    · simp only [Complex.mul_im]
      nlinarith
  · push_neg at him
    refine ⟨⟨x, -y⟩, Complex.ext ?_ ?_⟩
    · simp only [Complex.mul_re]
      linarith
    · simp only [Complex.mul_im]
      nlinarith

/-- Any nonzero `ψ : Path → ℂ` with `det([[ψ 00, ψ 01], [ψ 10, ψ 11]]) = 0` factors as a
nonzero product vector `u ⊗ v`. -/
private lemma exists_product_of_det_zero (ψ : Path → ℂ) (hNe : ψ ≠ 0)
    (hDet : ψ (0, 0) * ψ (1, 1) = ψ (0, 1) * ψ (1, 0)) :
    ∃ (u v : Qubit → ℂ), u ≠ 0 ∧ v ≠ 0 ∧ ∀ a b : Qubit, u a * v b = ψ (a, b) := by
  by_cases h00 : ψ (0, 0) ≠ 0
  · refine ⟨fun a => ψ (a, 0), fun b => ψ (0, b) / ψ (0, 0), ?_, ?_, ?_⟩
    · intro hu; exact h00 (congrFun hu 0)
    · intro hv
      have h0 : ψ (0, 0) / ψ (0, 0) = 0 := congrFun hv 0
      rw [div_self h00] at h0
      exact one_ne_zero h0
    · intro a b
      fin_cases a <;> fin_cases b
      · exact mul_div_cancel₀ _ h00
      · exact mul_div_cancel₀ _ h00
      · simp [div_self h00]
      · rw [mul_div_assoc', eq_comm, eq_div_iff h00]
        simpa [mul_comm] using hDet
  · push_neg at h00
    by_cases h01 : ψ (0, 1) ≠ 0
    · have h10 : ψ (1, 0) = 0 := by
        rw [h00, zero_mul] at hDet
        rcases mul_eq_zero.mp hDet.symm with h | h
        · exact (h01 h).elim
        · exact h
      refine ⟨fun a => ψ (a, 1), fun b => if b = 1 then 1 else 0, ?_, ?_, ?_⟩
      · intro hu; exact h01 (congrFun hu 0)
      · intro hv
        have h1 : (1 : ℂ) = 0 := by simpa using congrFun hv (1 : Qubit)
        exact one_ne_zero h1
      · intro a b
        fin_cases a <;> fin_cases b <;> simp [h00, h10]
    · push_neg at h01
      refine ⟨fun a => if a = 1 then 1 else 0, fun b => ψ (1, b), ?_, ?_, ?_⟩
      · intro hu
        have h1 : (1 : ℂ) = 0 := by simpa using congrFun hu (1 : Qubit)
        exact one_ne_zero h1
      · intro hv
        apply hNe
        funext ⟨a, b⟩
        fin_cases a <;> fin_cases b
        · exact h00
        · exact h01
        · exact congrFun hv 0
        · exact congrFun hv 1
      · intro a b
        fin_cases a <;> fin_cases b <;> simp [h00, h01]

/-- **Every 2D Complex Subspace of `ℂ² ⊗ ℂ²` Contains a Nonzero Product Vector:**
Given non-proportional nonzero `ψ₁, ψ₂ : Path → ℂ`, some nonzero linear combination
`t • ψ₁ + s • ψ₂` factors as `u ⊗ v` with `u ≠ 0, v ≠ 0`. -/
theorem exists_nonzero_product_in_two_span (ψ₁ ψ₂ : Path → ℂ)
    (h1 : ψ₁ ≠ 0) (hIndep : ∀ c : ℂ, ψ₂ ≠ c • ψ₁) :
    ∃ (t s : ℂ) (u v : Qubit → ℂ),
      u ≠ 0 ∧ v ≠ 0 ∧ ∀ a b : Qubit, u a * v b = t * ψ₁ (a, b) + s * ψ₂ (a, b) := by
  let α : ℂ := ψ₁ (0, 0) * ψ₁ (1, 1) - ψ₁ (0, 1) * ψ₁ (1, 0)
  let β : ℂ := ψ₁ (0, 0) * ψ₂ (1, 1) + ψ₂ (0, 0) * ψ₁ (1, 1) -
    ψ₁ (0, 1) * ψ₂ (1, 0) - ψ₂ (0, 1) * ψ₁ (1, 0)
  let γ : ℂ := ψ₂ (0, 0) * ψ₂ (1, 1) - ψ₂ (0, 1) * ψ₂ (1, 0)
  by_cases hα : α = 0
  · have hDet : ψ₁ (0, 0) * ψ₁ (1, 1) = ψ₁ (0, 1) * ψ₁ (1, 0) := sub_eq_zero.mp hα
    obtain ⟨u, v, hu, hv, huv⟩ := exists_product_of_det_zero ψ₁ h1 hDet
    exact ⟨1, 0, u, v, hu, hv, fun a b => by simpa using huv a b⟩
  · obtain ⟨r, hr⟩ := exists_complex_sqrt (β * β - 4 * α * γ)
    let t : ℂ := (-β + r) / (2 * α)
    let ψ : Path → ℂ := fun p => t * ψ₁ p + ψ₂ p
    have hψNe : ψ ≠ 0 := by
      intro h0
      apply hIndep (-t)
      funext p
      have hp := congrFun h0 p
      simp only [ψ, Pi.zero_apply] at hp
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination hp
    have hQuad0 : α * t * t + β * t + γ = 0 := by
      have h2α : (2 : ℂ) * α ≠ 0 := mul_ne_zero two_ne_zero hα
      have ht : 2 * α * t = -β + r := mul_div_cancel₀ _ h2α
      have h4 : 4 * α * (α * t * t + β * t + γ) = 0 := by
        calc
          4 * α * (α * t * t + β * t + γ)
              = (2 * α * t) * (2 * α * t) + 2 * β * (2 * α * t) + 4 * α * γ := by ring
          _ = (-β + r) * (-β + r) + 2 * β * (-β + r) + 4 * α * γ := by rw [ht]
          _ = r * r - (β * β - 4 * α * γ) := by ring
          _ = 0 := by rw [hr, sub_self]
      rcases mul_eq_zero.mp h4 with h4α | hRes
      · exact (mul_ne_zero (by norm_num) hα h4α).elim
      · exact hRes
    have hDet : ψ (0, 0) * ψ (1, 1) = ψ (0, 1) * ψ (1, 0) := by
      apply sub_eq_zero.mp
      dsimp only [ψ, α, β, γ] at hQuad0 ⊢
      linear_combination hQuad0
    obtain ⟨u, v, hu, hv, huv⟩ := exists_product_of_det_zero ψ hψNe hDet
    exact ⟨t, 1, u, v, hu, hv, fun a b => by simpa [ψ] using huv a b⟩

/-- **Every Nonzero Rank-1 Equatorial Matrix `|ψ⟩⟨ψ|` Is Automatically a Product State:**
Equal diagonals force `|ψ 00|² = |ψ 01|² = |ψ 10|² = |ψ 11|² > 0`, and `Q(00,10) = Q(01,11)`
then forces `ψ 00 * ψ 11 = ψ 01 * ψ 10`! -/
theorem rank1_equatorial_is_product (ψ : Path → ℂ) (hNe : ψ ≠ 0)
    (hEq : IsEquatorial (Matrix.vecMulVec ψ (star ψ))) :
    ∃ (u v : Qubit → ℂ), u ≠ 0 ∧ v ≠ 0 ∧ ∀ a b : Qubit, u a * v b = ψ (a, b) := by
  have hB := hEq.2.1
  have hA := hEq.2.2
  have hd01 : ψ (0, 0) * star (ψ (0, 0)) = ψ (0, 1) * star (ψ (0, 1)) := by
    simpa [Matrix.vecMulVec_apply, Pi.star_apply] using hB 0 0
  have hd10 : ψ (0, 0) * star (ψ (0, 0)) = ψ (1, 0) * star (ψ (1, 0)) := by
    simpa [Matrix.vecMulVec_apply, Pi.star_apply] using hA 0 0
  have hd11 : ψ (1, 0) * star (ψ (1, 0)) = ψ (1, 1) * star (ψ (1, 1)) := by
    simpa [Matrix.vecMulVec_apply, Pi.star_apply] using hB 1 1
  have hModNz : ψ (1, 0) * star (ψ (1, 0)) ≠ 0 := by
    intro h0
    have hAll (p : Path) : ψ p * star (ψ p) = 0 := by
      rcases p with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> dsimp only [Fin.zero_eta, Fin.mk_one]
      · rw [hd10, h0]
      · rw [← hd01, hd10, h0]
      · exact h0
      · rw [← hd11, h0]
    apply hNe
    funext p
    have hp := hAll p
    rcases mul_eq_zero.mp hp with h | h
    · exact h
    · exact star_eq_zero.mp h
  have hOff : ψ (0, 0) * star (ψ (1, 0)) = ψ (0, 1) * star (ψ (1, 1)) := by
    simpa [Matrix.vecMulVec_apply, Pi.star_apply] using hB 0 1
  have hMul :
      (ψ (0, 0) * ψ (1, 1)) * (ψ (1, 0) * star (ψ (1, 0))) =
      (ψ (0, 1) * ψ (1, 0)) * (ψ (1, 0) * star (ψ (1, 0))) := by
    calc
      (ψ (0, 0) * ψ (1, 1)) * (ψ (1, 0) * star (ψ (1, 0)))
          = (ψ (0, 0) * star (ψ (1, 0))) * (ψ (1, 0) * ψ (1, 1)) := by ring
      _ = (ψ (0, 1) * star (ψ (1, 1))) * (ψ (1, 0) * ψ (1, 1)) := by rw [hOff]
      _ = (ψ (0, 1) * ψ (1, 0)) * (ψ (1, 1) * star (ψ (1, 1))) := by ring
      _ = (ψ (0, 1) * ψ (1, 0)) * (ψ (1, 0) * star (ψ (1, 0))) := by rw [← hd11]
  have hDet : ψ (0, 0) * ψ (1, 1) = ψ (0, 1) * ψ (1, 0) :=
    mul_right_cancel₀ hModNz hMul
  exact exists_product_of_det_zero ψ hNe hDet

/-- Orthogonal complement vector `w⊥ = (-star (w 1), star (w 0))` in `ℂ²`. -/
private def perpQubit (w : Qubit → ℂ) : Qubit → ℂ :=
  fun i => if i = 0 then -star (w 1) else star (w 0)

/-- Any `2 × 2` Hermitian matrix `M` annihilating a nonzero vector `w : Qubit → ℂ` (`M *ᵥ w = 0`)
is a complex scalar multiple of `|w⊥⟩⟨w⊥|`. -/
private lemma qmat_eq_smul_perp_of_mulVec_zero (M : QMat) (hH : M.IsHermitian)
    (w : Qubit → ℂ) (hw : w ≠ 0) (hMw : M *ᵥ w = 0) :
    ∃ c : ℂ, M = c • Matrix.vecMulVec (perpQubit w) (star (perpQubit w)) := by
  have h0 : M 0 0 * w 0 + M 0 1 * w 1 = 0 := by
    have := congrFun hMw 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have h1 : M 1 0 * w 0 + M 1 1 * w 1 = 0 := by
    have := congrFun hMw 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have h10 : M 1 0 = star (M 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq 1) 0).symm
  have h00_s : star (M 0 0) = M 0 0 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq 0) 0
  have h11_s : star (M 1 1) = M 1 1 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq 1) 1
  by_cases hw0 : w 0 ≠ 0
  · refine ⟨M 1 1 / (w 0 * star (w 0)), ?_⟩
    have hden : w 0 * star (w 0) ≠ 0 := mul_ne_zero hw0 (star_ne_zero.mpr hw0)
    have h01_eq : M 0 1 * star (w 0) = -M 1 1 * star (w 1) := by
      have hs := congrArg star h1
      simp only [star_add, star_mul', h10, star_star, h11_s, star_zero] at hs
      linear_combination hs
    have h10_eq : M 1 0 * w 0 = -M 1 1 * w 1 := by linear_combination h1
    have h00_eq : M 0 0 * (w 0 * star (w 0)) = M 1 1 * (w 1 * star (w 1)) := by
      calc
        M 0 0 * (w 0 * star (w 0)) = (M 0 0 * w 0) * star (w 0) := by ring
        _ = (-M 0 1 * w 1) * star (w 0) := by
              have : M 0 0 * w 0 = -M 0 1 * w 1 := by linear_combination h0
              rw [this]
        _ = -(M 0 1 * star (w 0)) * w 1 := by ring
        _ = -(-M 1 1 * star (w 1)) * w 1 := by rw [h01_eq]
        _ = M 1 1 * (w 1 * star (w 1)) := by ring
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, perpQubit,
        Fin.zero_eta, ↓reduceIte, smul_eq_mul, star_neg, star_star]
      rw [div_mul_eq_mul_div, eq_div_iff hden]
      linear_combination h00_eq
    · simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, perpQubit,
        Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte, smul_eq_mul, star_star]
      rw [div_mul_eq_mul_div, eq_div_iff hden]
      linear_combination w 0 * h01_eq
    · simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, perpQubit,
        Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte, smul_eq_mul, star_neg, star_star]
      rw [div_mul_eq_mul_div, eq_div_iff hden]
      linear_combination star (w 0) * h10_eq
    · simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, perpQubit,
        Fin.mk_one, one_ne_zero, ↓reduceIte, smul_eq_mul, star_star]
      rw [div_mul_eq_mul_div, eq_div_iff hden]
      ring
  · push_neg at hw0
    have hw1 : w 1 ≠ 0 := by
      intro h1z
      apply hw
      funext i
      fin_cases i
      · exact hw0
      · exact h1z
    rw [hw0, mul_zero, zero_add] at h0 h1
    have h01_0 : M 0 1 = 0 := (mul_eq_zero.mp h0).resolve_right hw1
    have h11_0 : M 1 1 = 0 := (mul_eq_zero.mp h1).resolve_right hw1
    have h10_0 : M 1 0 = 0 := by rw [h10, h01_0, star_zero]
    refine ⟨M 0 0 / (w 1 * star (w 1)), ?_⟩
    have hden : w 1 * star (w 1) ≠ 0 := mul_ne_zero hw1 (star_ne_zero.mpr hw1)
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, perpQubit,
        Fin.zero_eta, ↓reduceIte, smul_eq_mul, star_neg, star_star]
      rw [div_mul_eq_mul_div, eq_div_iff hden]
      ring
    · simp [perpQubit, hw0, h01_0, Matrix.vecMulVec_apply]
    · simp [perpQubit, hw0, h10_0, Matrix.vecMulVec_apply]
    · simp [perpQubit, hw0, h11_0, Matrix.vecMulVec_apply]

/-- For PSD `M : QMat`, `(star w ⬝ᵥ (M *ᵥ w)).re = 0` forces `M *ᵥ w = 0`. -/
private lemma posSemidef_mulVec_eq_zero_of_quad_re_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : CMatrix ι ι) (hM : M.PosSemidef) (w : ι → ℂ)
    (hZero : (star w ⬝ᵥ (M *ᵥ w)).re = 0) : M *ᵥ w = 0 := by
  let W : CMatrix ι ι := Matrix.vecMulVec w (star w)
  have hW : W.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
    · ext i j; simp [W, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm]
    · have hDot : star x ⬝ᵥ (W *ᵥ x) = star (star w ⬝ᵥ x) * (star w ⬝ᵥ x) := by
        simp only [W, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
          star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hDot, RCLike.nonneg_iff]
      set c : ℂ := star w ⬝ᵥ x
      exact ⟨by
          change 0 ≤ (star c * c).re
          have : (star c * c).re = c.re * c.re + c.im * c.im := by simp [Complex.mul_re]
          rw [this]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _),
        by change (star c * c).im = 0; simp [Complex.mul_im]; ring⟩
  have hTrEq : (M * W).trace = star w ⬝ᵥ (M *ᵥ w) := by
    simp only [W, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hQuadIm : (star w ⬝ᵥ (M *ᵥ w)).im = 0 := by
    have hD := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 w
    exact (RCLike.nonneg_iff.mp hD).2
  have hTr0 : (M * W).trace = 0 := by
    rw [hTrEq]
    exact Complex.ext hZero hQuadIm
  have hMW0 : M * W = 0 := posSemidef_mul_eq_zero_of_trace_zero M W hM hW hTr0
  by_cases hw : w = 0
  · rw [hw, Matrix.mulVec_zero]
  · have hwn : ∃ k : ι, w k ≠ 0 := by
      by_contra hall; push_neg at hall; exact hw (funext hall)
    obtain ⟨k, hk⟩ := hwn
    funext i
    have hEnt := congrFun (congrFun hMW0 i) k
    have hMul : (M * W) i k = (M *ᵥ w) i * star (w k) := by
      simp only [W, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
        Pi.star_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hMul, Matrix.zero_apply] at hEnt
    exact (mul_eq_zero.mp hEnt).resolve_right (star_ne_zero.mpr hk)

/-- Exact `sliceA_r3` of a tensor product `A ⊗ₖ B`: `sliceA_r3 (A ⊗ₖ B) O = (B * O).trace • A`. -/
private lemma sliceA_r3_kronecker (A B O : QMat) :
    sliceA_r3 (A ⊗ₖ B) O = (B * O).trace • A := by
  ext a₁ a₂
  simp only [sliceA_r3, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, smul_eq_mul, Fin.sum_univ_two]
  ring

/-- **No Nonzero Product Vector Lies in `ker (ctx.ω.matrix)` for Any `EquatorialMatchingContext ctx`:**
A product vector `u ⊗ v ∈ ker ω` splits every positive separable summand `p_i (α_i ⊗ β_i)` into
`α_i ∝ |u⊥⟩⟨u⊥|` or `β_i ∝ |v⊥⟩⟨v⊥|`, confining `sliceSubspaceA_r3 ω` inside `span_ℂ{|u⊥⟩⟨u⊥|, M₂}`
(dimension `≤ 2`), contradicting `h.sliceA` (which contains the 3 linearly independent matrices
`1, E_{01}, E_{10}`)! -/
theorem no_nonzero_product_in_ker_separable_eqEq {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (u v : Qubit → ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hKer : ctx.ω.matrix *ᵥ (fun p => u p.1 * v p.2) = 0) : False := by
  obtain ⟨n, p, α, β, hp, _hpSum, hSep⟩ := ctx.hSep
  let uv : Path → ℂ := fun q => u q.1 * v q.2
  have hQuad0 : (star uv ⬝ᵥ (ctx.ω.matrix *ᵥ uv)).re = 0 := by
    rw [hKer, dotProduct_zero, Complex.zero_re]
  have hTermQuad (i : Fin n) :
      star uv ⬝ᵥ (((α i).matrix ⊗ₖ (β i).matrix) *ᵥ uv) =
        (star u ⬝ᵥ ((α i).matrix *ᵥ u)) * (star v ⬝ᵥ ((β i).matrix *ᵥ v)) := by
    simp only [uv, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply, Pi.star_apply, star_mul']
    ring
  have hRePosA (i : Fin n) : 0 ≤ (star u ⬝ᵥ ((α i).matrix *ᵥ u)).re ∧
      (star u ⬝ᵥ ((α i).matrix *ᵥ u)).im = 0 :=
    RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (α i).positive).2 u)
  have hRePosB (i : Fin n) : 0 ≤ (star v ⬝ᵥ ((β i).matrix *ᵥ v)).re ∧
      (star v ⬝ᵥ ((β i).matrix *ᵥ v)).im = 0 :=
    RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (β i).positive).2 v)
  have hSumQuad :
      ∑ i : Fin n, p i * ((star u ⬝ᵥ ((α i).matrix *ᵥ u)).re *
        (star v ⬝ᵥ ((β i).matrix *ᵥ v)).re) = 0 := by
    have hExpand :
        star uv ⬝ᵥ (ctx.ω.matrix *ᵥ uv) =
          ∑ i : Fin n, (p i : ℂ) * ((star u ⬝ᵥ ((α i).matrix *ᵥ u)) *
            (star v ⬝ᵥ ((β i).matrix *ᵥ v))) := by
      rw [hSep, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hSm : (p i • ((α i).matrix ⊗ₖ (β i).matrix)) *ᵥ uv =
          (p i : ℂ) • (((α i).matrix ⊗ₖ (β i).matrix) *ᵥ uv) := by
        ext q; simp [Matrix.mulVec, dotProduct, Complex.real_smul, Finset.mul_sum, mul_assoc]
      rw [hSm, dotProduct_smul, smul_eq_mul, hTermQuad i]
    rw [hExpand, Complex.re_sum] at hQuad0
    rw [← hQuad0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_re, (hRePosA i).2, (hRePosB i).2, mul_zero, sub_zero]
  have hEachTerm (i : Fin n) :
      p i = 0 ∨ (star u ⬝ᵥ ((α i).matrix *ᵥ u)).re = 0 ∨
        (star v ⬝ᵥ ((β i).matrix *ᵥ v)).re = 0 := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (hp k) (mul_nonneg (hRePosA k).1 (hRePosB k).1)).mp hSumQuad i (Finset.mem_univ i)
    rcases mul_eq_zero.mp h0 with hp0 | hab0
    · exact Or.inl hp0
    · exact Or.inr (mul_eq_zero.mp hab0)
  -- For each `i`, either `p i = 0`, or `α i = c_i • |u⊥⟩⟨u⊥|`, or `β i = d_i • |v⊥⟩⟨v⊥|`!
  let M₁ : QMat := Matrix.vecMulVec (perpQubit u) (star (perpQubit u))
  let P_vperp : QMat := Matrix.vecMulVec (perpQubit v) (star (perpQubit v))
  have hSplit (i : Fin n) :
      (∃ c : ℂ, (p i : ℂ) • (α i).matrix = c • M₁) ∨
      (∃ d : ℂ, (β i).matrix = d • P_vperp) := by
    rcases hEachTerm i with hp0 | ha0 | hb0
    · left; exact ⟨0, by simp [hp0]⟩
    · left
      have hAu0 := posSemidef_mulVec_eq_zero_of_quad_re_zero (α i).matrix (α i).positive u ha0
      obtain ⟨c, hc⟩ := qmat_eq_smul_perp_of_mulVec_zero (α i).matrix (α i).positive.isHermitian u hu hAu0
      exact ⟨(p i : ℂ) * c, by rw [hc, smul_smul]⟩
    · right
      have hBv0 := posSemidef_mulVec_eq_zero_of_quad_re_zero (β i).matrix (β i).positive v hb0
      exact qmat_eq_smul_perp_of_mulVec_zero (β i).matrix (β i).positive.isHermitian v hv hBv0
  -- Choose a single second generator `M₂` collecting all `I_B` terms!
  let isA (i : Fin n) : Prop := ∃ c : ℂ, (p i : ℂ) • (α i).matrix = c • M₁
  let dCoeff (i : Fin n) : ℂ :=
    if hA : isA i then 0 else Classical.choose ((hSplit i).resolve_left hA)
  let M₂ : QMat := ∑ i : Fin n, if isA i then 0 else ((p i : ℂ) * dCoeff i) • (α i).matrix
  -- Show EVERY `Y ∈ sliceSubspaceA_r3 ctx.ω.matrix` lies in `span_ℂ{M₁, M₂}`!
  have hInSpan2 : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix →
      ∃ c₁ c₂ : ℂ, Y = c₁ • M₁ + c₂ • M₂ := by
    rintro Y ⟨O, rfl⟩
    change ∃ c₁ c₂ : ℂ, sliceA_r3 ctx.ω.matrix O = c₁ • M₁ + c₂ • M₂
    have hSliceSum : sliceA_r3 ctx.ω.matrix O =
        ∑ i : Fin n, ((p i : ℂ) * ((β i).matrix * O).trace) • (α i).matrix := by
      rw [hSep]
      have hLin : ∀ (f : Fin n → PMat),
          sliceA_r3 (∑ i : Fin n, f i) O = ∑ i : Fin n, sliceA_r3 (f i) O := by
        intro f; ext a₁ a₂
        simp only [sliceA_r3, Matrix.sum_apply, Finset.sum_mul]
        calc
          (∑ b₁ : Qubit, ∑ b₂ : Qubit, ∑ i : Fin n, f i (a₁, b₁) (a₂, b₂) * O b₂ b₁)
              = ∑ b₁ : Qubit, ∑ i : Fin n, ∑ b₂ : Qubit, f i (a₁, b₁) (a₂, b₂) * O b₂ b₁ :=
                Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
          _ = ∑ i : Fin n, ∑ b₁ : Qubit, ∑ b₂ : Qubit, f i (a₁, b₁) (a₂, b₂) * O b₂ b₁ :=
                Finset.sum_comm
      rw [hLin]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hSm : sliceA_r3 (p i • ((α i).matrix ⊗ₖ (β i).matrix)) O =
          (p i : ℂ) • sliceA_r3 ((α i).matrix ⊗ₖ (β i).matrix) O := by
        ext a₁ a₂
        simp only [sliceA_r3, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₂ _ => by ring
      rw [hSm, sliceA_r3_kronecker, smul_smul]
    let cA (i : Fin n) : ℂ :=
      if hA : isA i then Classical.choose hA * ((β i).matrix * O).trace else 0
    refine ⟨∑ i : Fin n, cA i, (P_vperp * O).trace, ?_⟩
    rw [hSliceSum, Finset.sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hA : isA i
    · have hcA : (p i : ℂ) • (α i).matrix = Classical.choose hA • M₁ := Classical.choose_spec hA
      simp only [cA, dif_pos hA, if_pos hA, smul_zero, add_zero]
      calc
        ((p i : ℂ) * ((β i).matrix * O).trace) • (α i).matrix
            = ((β i).matrix * O).trace • ((p i : ℂ) • (α i).matrix) := by
              rw [smul_smul, mul_comm]
        _ = ((β i).matrix * O).trace • (Classical.choose hA • M₁) :=
              congrArg (((β i).matrix * O).trace • ·) hcA
        _ = (Classical.choose hA * ((β i).matrix * O).trace) • M₁ := by
              rw [smul_smul, mul_comm]
    · have hdB : (β i).matrix = dCoeff i • P_vperp := by
        simpa only [dCoeff, dif_neg hA] using Classical.choose_spec ((hSplit i).resolve_left hA)
      simp only [cA, dif_neg hA, if_neg hA, zero_smul, zero_add]
      rw [hdB, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, smul_smul]
      congr 1; ring
  -- Now exhibit THREE linearly independent matrices in `sliceSubspaceA_r3 ctx.ω.matrix` via `h.sliceA`:
  -- `Y₁ = 1`, `Y₂ = Matrix.single 0 1 1`, `Y₃ = Matrix.single 1 0 1`!
  obtain ⟨a₁, b₁, hY1⟩ := hInSpan2 (1 : QMat) ((h.sliceA (1 : QMat)).mpr rfl)
  obtain ⟨a₂, b₂, hY2⟩ := hInSpan2 (Matrix.single 0 1 (1 : ℂ))
    ((h.sliceA (Matrix.single 0 1 (1 : ℂ))).mpr (by simp))
  obtain ⟨a₃, b₃, hY3⟩ := hInSpan2 (Matrix.single 1 0 (1 : ℂ))
    ((h.sliceA (Matrix.single 1 0 (1 : ℂ))).mpr (by simp))
  -- Any three vectors `(a₁, b₁), (a₂, b₂), (a₃, b₃) ∈ ℂ²` have a nontrivial linear relation!
  let k₁ : ℂ := a₂ * b₃ - a₃ * b₂
  let k₂ : ℂ := a₃ * b₁ - a₁ * b₃
  let k₃ : ℂ := a₁ * b₂ - a₂ * b₁
  have hDep : k₁ • (1 : QMat) + k₂ • Matrix.single 0 1 (1 : ℂ) +
      k₃ • Matrix.single 1 0 (1 : ℂ) = 0 := by
    rw [hY1, hY2, hY3]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, k₁, k₂, k₃]
    ring
  have hk1 : k₁ = 0 := by
    have hEnt := congrFun (congrFun hDep 0) 0
    simpa [Matrix.single_apply] using hEnt
  have hk2 : k₂ = 0 := by
    have hEnt := congrFun (congrFun hDep 0) 1
    simpa [Matrix.single_apply] using hEnt
  have hk3 : k₃ = 0 := by
    have hEnt := congrFun (congrFun hDep 1) 0
    simpa [Matrix.single_apply] using hEnt
  -- If `k₁ = k₂ = k₃ = 0`, all three `(a_i, b_i)` are proportional, so `1` and `E_{01}` are
  -- proportional (impossible since `1` has `(0,0) = 1` and `(0,1) = 0`, while `E_{01}` has `(0,0) = 0` and `(0,1) = 1`)!
  by_cases ha1 : a₁ ≠ 0
  · have hEq : a₁ • Matrix.single 0 1 (1 : ℂ) = a₂ • (1 : QMat) := by
      rw [hY1, hY2]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hk3' : a₁ * b₂ = a₂ * b₁ := sub_eq_zero.mp hk3
      linear_combination M₂ i j * hk3'
    have hEnt := congrFun (congrFun hEq 0) 1
    simp at hEnt
    exact ha1 hEnt
  · push_neg at ha1
    by_cases hb1 : b₁ ≠ 0
    · have hEq : b₁ • Matrix.single 0 1 (1 : ℂ) = b₂ • (1 : QMat) := by
        rw [hY1, hY2]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have hk3' : a₂ * b₁ = 0 := by
          have := sub_eq_zero.mp hk3
          rw [ha1, zero_mul] at this
          exact this.symm
        linear_combination M₁ i j * hk3' - b₂ * M₁ i j * ha1
      have hEnt := congrFun (congrFun hEq 0) 1
      simp at hEnt
      exact hb1 hEnt
    · push_neg at hb1
      rw [ha1, hb1, zero_smul, zero_smul, add_zero] at hY1
      have hEnt := congrFun (congrFun hY1 0) 0
      simp at hEnt

/-- **UNCONDITIONAL EQUATORIAL PSD SUPPORT-HIT THEOREM (ZERO `PosDef`, ZERO `hHit`!):**
For EVERY `EquatorialMatchingContext ctx` (singular rank-3 OR faithful rank-4!) and EVERY
nonzero equatorial PSD matrix `Q` (`IsEquatorial Q ∧ Q.PosSemidef ∧ Q ≠ 0`):
`ctx.ω.matrix * Q ≠ 0`! -/
theorem equatorial_psd_hits_support {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (Q : PMat) (hEq : IsEquatorial Q) (hQ : Q.PosSemidef) (hNe : Q ≠ 0) :
    ctx.ω.matrix * Q ≠ 0 := by
  intro hZero
  let hH := hQ.isHermitian
  let U : PMat := (hH.eigenvectorUnitary : PMat)
  have hU_l : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
  have hU_r : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop
  let ev : Path → ℝ := hH.eigenvalues
  have hSpec : Q = U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
  -- Every eigenvector column `ψ_k := fun p => U p k` with `ev k ≠ 0` lies in `ker (ctx.ω.matrix)`!
  have hColNe (k : Path) : (fun p => U p k) ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun hU_l k) k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
    have hSum0 : (∑ p : Path, star (U p k) * U p k) = 0 :=
      Finset.sum_eq_zero fun p _ => by simp [congrFun h0 p]
    rw [hSum0] at h1
    exact zero_ne_one h1
  have hColKer (k : Path) (hk : ev k ≠ 0) : ctx.ω.matrix *ᵥ (fun p => U p k) = 0 := by
    have hQU : ctx.ω.matrix * (Q * U) = 0 := by rw [← Matrix.mul_assoc, hZero, Matrix.zero_mul]
    have hQU_eq : Q * U = U * Matrix.diagonal (fun j => (ev j : ℂ)) := by
      rw [hSpec, Matrix.mul_assoc, Matrix.mul_assoc, hU_l, Matrix.mul_one]
    rw [hQU_eq] at hQU
    funext p
    have hEnt := congrFun (congrFun hQU p) k
    have hLHS : (ctx.ω.matrix * (U * Matrix.diagonal (fun j => (ev j : ℂ)))) p k =
        (ctx.ω.matrix *ᵥ (fun q => U q k)) p * (ev k : ℂ) := by
      rw [← Matrix.mul_assoc, Matrix.mul_diagonal]
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hLHS, Matrix.zero_apply] at hEnt
    exact (mul_eq_zero.mp hEnt).resolve_right (Complex.ofReal_ne_zero.mpr hk)
  -- Since `Q ≠ 0`, some eigenvalue `ev k₀ ≠ 0`.
  have hEx0 : ∃ k₀ : Path, ev k₀ ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hNe
    rw [hSpec]
    have hD0 : Matrix.diagonal (fun k => (ev k : ℂ)) = 0 := by
      ext i j; simp [Matrix.diagonal_apply, hall]
    rw [hD0, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨k₀, hk₀⟩ := hEx0
  by_cases hEx1 : ∃ k₁ : Path, k₁ ≠ k₀ ∧ ev k₁ ≠ 0
  · -- Rank ≥ 2 case: two orthonormal eigenvectors `ψ₀, ψ₁ ∈ ker ω` produce a product vector in `ker ω`!
    obtain ⟨k₁, hne10, hk₁⟩ := hEx1
    let ψ₀ : Path → ℂ := fun p => U p k₀
    let ψ₁ : Path → ℂ := fun p => U p k₁
    have hIndep : ∀ c : ℂ, ψ₁ ≠ c • ψ₀ := by
      intro c hc
      have hOrth : star ψ₀ ⬝ᵥ ψ₁ = 0 := by
        have h1 := congrFun (congrFun hU_l k₀) k₁
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne hne10.symm,
          dotProduct, ψ₀, ψ₁] using h1
      have hNorm0 : star ψ₀ ⬝ᵥ ψ₀ = 1 := by
        have h1 := congrFun (congrFun hU_l k₀) k₀
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
          dotProduct, ψ₀] using h1
      have hNorm1 : star ψ₁ ⬝ᵥ ψ₁ = 1 := by
        have h1 := congrFun (congrFun hU_l k₁) k₁
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
          dotProduct, ψ₁] using h1
      rw [hc, dotProduct_smul, smul_eq_mul, hNorm0, mul_one] at hOrth
      rw [hc, hOrth, zero_smul] at hNorm1
      simp at hNorm1
    obtain ⟨t, s, u, v, hu, hv, huv⟩ :=
      exists_nonzero_product_in_two_span ψ₀ ψ₁ (hColNe k₀) hIndep
    have hProdKer : ctx.ω.matrix *ᵥ (fun p => u p.1 * v p.2) = 0 := by
      have hEqFun : (fun p : Path => u p.1 * v p.2) = t • ψ₀ + s • ψ₁ := by
        funext ⟨a, b⟩; exact huv a b
      rw [hEqFun, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hColKer k₀ hk₀, hColKer k₁ hk₁, smul_zero, smul_zero, add_zero]
    exact no_nonzero_product_in_ker_separable_eqEq ctx h u v hu hv hProdKer
  · -- Rank = 1 case: `Q = (ev k₀) • |ψ₀⟩⟨ψ₀|`, so `IsEquatorial (|ψ₀⟩⟨ψ₀|)` forces `ψ₀` to be a product!
    push_neg at hEx1
    let ψ₀ : Path → ℂ := fun p => U p k₀
    have hQ_rank1 : Q = (ev k₀ : ℂ) • Matrix.vecMulVec ψ₀ (star ψ₀) := by
      rw [hSpec]
      ext p q
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, ψ₀]
      rw [Finset.sum_eq_single k₀]
      · simp [Matrix.diagonal_apply]; ring
      · intro k _ hkk0
        simp [Matrix.diagonal_apply, hEx1 k hkk0]
      · simp
    have hEvC : (ev k₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk₀
    have hPsiEq : IsEquatorial (Matrix.vecMulVec ψ₀ (star ψ₀)) := by
      refine ⟨?_, fun a₁ a₂ => ?_, fun b₁ b₂ => ?_⟩
      · ext p q; simp [Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm]
      · have hB := hEq.2.1 a₁ a₂
        rw [hQ_rank1] at hB
        simp only [Matrix.smul_apply, smul_eq_mul] at hB
        exact mul_left_cancel₀ hEvC hB
      · have hA := hEq.2.2 b₁ b₂
        rw [hQ_rank1] at hA
        simp only [Matrix.smul_apply, smul_eq_mul] at hA
        exact mul_left_cancel₀ hEvC hA
    obtain ⟨u, v, hu, hv, huv⟩ := rank1_equatorial_is_product ψ₀ (hColNe k₀) hPsiEq
    have hProdKer : ctx.ω.matrix *ᵥ (fun p => u p.1 * v p.2) = 0 := by
      have hEqFun : (fun p : Path => u p.1 * v p.2) = ψ₀ := by funext ⟨a, b⟩; exact huv a b
      rw [hEqFun]
      exact hColKer k₀ hk₀
    exact no_nonzero_product_in_ker_separable_eqEq ctx h u v hu hv hProdKer

/-- **Unconditional Support-Free Equatorial PSD Exclusion (Removes `hHit` from `false_of_psd_support_hit`!):**
For ANY `EquatorialMatchingContext ctx` (singular OR faithful!), ANY nonzero equatorial PSD matrix
`Q ∈ InOrbitPlusPerp ctx` (`IsEquatorial Q ∧ Q.PosSemidef ∧ Q ≠ 0`) immediately yields `False`! -/
theorem false_of_equatorial_psd_in_orbitPlusPerp {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (Q : PMat) (hEq : IsEquatorial Q) (hQ : Q.PosSemidef) (hNe : Q ≠ 0)
    (hMem : InOrbitPlusPerp ctx Q) : False :=
  false_of_psd_support_hit ctx h Q hQ (equatorial_psd_hits_support ctx h Q hEq hQ hNe) hMem

/-- Positivity corollary: every nonzero equatorial PSD matrix `Q` satisfies `0 < (ctx.ω.matrix * Q).trace.re`. -/
theorem equatorial_psd_trace_pos {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (Q : PMat) (hEq : IsEquatorial Q) (hQ : Q.PosSemidef) (hNe : Q ≠ 0) :
    0 < (ctx.ω.matrix * Q).trace.re := by
  have hHit := equatorial_psd_hits_support ctx h Q hEq hQ hNe
  have hNN : 0 ≤ (ctx.ω.matrix * Q).trace.re := by
    let hSh := hQ.isHermitian
    let U : PMat := (hSh.eigenvectorUnitary : PMat)
    let ev : Path → ℝ := hSh.eigenvalues
    have hSpec : Q = U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ := by
      simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def] using hSh.spectral_theorem
    have hTr : (ctx.ω.matrix * Q).trace = ∑ k : Path, (ev k : ℂ) * ((Uᴴ * ctx.ω.matrix * U) k k) := by
      calc
        (ctx.ω.matrix * Q).trace
            = (ctx.ω.matrix * (U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ)).trace := by rw [hSpec]
        _ = ((Uᴴ * ctx.ω.matrix * U) * Matrix.diagonal (fun k => (ev k : ℂ))).trace := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (ctx.ω.matrix * (U * Matrix.diagonal _)) Uᴴ]
              simp only [Matrix.mul_assoc]
        _ = ∑ k : Path, (Uᴴ * ctx.ω.matrix * U) k k * (ev k : ℂ) := by
              simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
        _ = ∑ k : Path, (ev k : ℂ) * ((Uᴴ * ctx.ω.matrix * U) k k) :=
              Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hTr, Complex.re_sum]
    have hUωU : (Uᴴ * ctx.ω.matrix * U).PosSemidef := ctx.ω.positive.conjTranspose_mul_mul_same U
    refine Finset.sum_nonneg fun k _ => ?_
    have hD : 0 ≤ ((Uᴴ * ctx.ω.matrix * U) k k).re := by
      have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hUωU).2 (Pi.single k 1)
      have h2 : star (Pi.single k (1 : ℂ)) ⬝ᵥ ((Uᴴ * ctx.ω.matrix * U) *ᵥ Pi.single k 1) =
          (Uᴴ * ctx.ω.matrix * U) k k := by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [h2] at h1
      exact (RCLike.nonneg_iff.mp h1).1
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (hQ.eigenvalues_nonneg k) hD
  have hIm0 : (ctx.ω.matrix * Q).trace.im = 0 := by
    have hConj : star (ctx.ω.matrix * Q).trace = (ctx.ω.matrix * Q).trace := by
      calc
        star (ctx.ω.matrix * Q).trace = ((ctx.ω.matrix * Q)ᴴ).trace := (Matrix.trace_conjTranspose _).symm
        _ = (Qᴴ * ctx.ω.matrixᴴ).trace := by rw [Matrix.conjTranspose_mul]
        _ = (Q * ctx.ω.matrix).trace := by rw [hQ.isHermitian.eq, ctx.ω.positive.isHermitian.eq]
        _ = (ctx.ω.matrix * Q).trace := Matrix.trace_mul_comm _ _
    exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hConj)
  refine lt_of_le_of_ne hNN ?_
  intro hEq0
  have hTr0 : (ctx.ω.matrix * Q).trace = 0 := Complex.ext hEq0.symm hIm0
  exact hHit (posSemidef_mul_eq_zero_of_trace_zero ctx.ω.matrix Q ctx.ω.positive hQ hTr0)

/-! ## Section 2: Literal Signed-Orbit Coupled-Kernel Residual (`A_Y`, `X_Y`) -/

/-- Off-diagonal bus contraction `A_Y := offdiag(Tr_{AB}[(ω ⊗ I) Y])`. -/
def busOffdiagContraction {B : Type} [Fintype B] [DecidableEq B]
    (ω : PMat) (Y : Gate B) : CMatrix (Bus B) (Bus B) :=
  Matrix.of fun i j => if i = j then 0 else (ω * matterBlock Y i j).trace

/-- Coupled-kernel residual `X_Y := ‖H‖_F² • A_Y - ⟨H, A_Y⟩_F • H`. -/
def coupledKernelResidual {B : Type} [Fintype B] [DecidableEq B]
    (ω : PMat) (H : CMatrix (Bus B) (Bus B)) (Y : Gate B) : CMatrix (Bus B) (Bus B) :=
  let A := busOffdiagContraction ω Y
  ((Hᴴ * H).trace.re : ℂ) • A - (H * A).trace • H

theorem busOffdiagContraction_isHermitian {B : Type} [Fintype B] [DecidableEq B]
    (ω : PMat) (hω : ω.IsHermitian) (Y : Gate B) (hY : Y.IsHermitian) :
    (busOffdiagContraction ω Y).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, busOffdiagContraction, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    rw [if_neg hji, if_neg hij]
    have hBlk : (matterBlock Y j i)ᴴ = matterBlock Y i j := by
      ext p q
      simpa [matterBlock, Matrix.conjTranspose_apply] using congrFun (congrFun hY.eq (p, i)) (q, j)
    calc
      star (ω * matterBlock Y j i).trace = ((ω * matterBlock Y j i)ᴴ).trace :=
        (Matrix.trace_conjTranspose _).symm
      _ = ((matterBlock Y j i)ᴴ * ωᴴ).trace := by rw [Matrix.conjTranspose_mul]
      _ = (matterBlock Y i j * ω).trace := by rw [hBlk, hω.eq]
      _ = (ω * matterBlock Y i j).trace := Matrix.trace_mul_comm _ _

theorem frobNormSq_eq_sum_normSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : CMatrix ι ι) :
    (Mᴴ * M).trace = ∑ i : ι, ∑ j : ι, (Complex.normSq (M j i) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 : star (M j i) * M j i = (Complex.normSq (M j i) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  exact h1

theorem frobNormSq_re_pos_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : CMatrix ι ι) (hNe : M ≠ 0) :
    0 < (Mᴴ * M).trace.re := by
  rw [frobNormSq_eq_sum_normSq, Complex.re_sum]
  simp only [Complex.re_sum, Complex.ofReal_re]
  have hEx : ∃ i j : ι, M j i ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hNe
    ext j i
    exact hall i j
  obtain ⟨i₀, j₀, hij₀⟩ := hEx
  have hPos : 0 < Complex.normSq (M j₀ i₀) := Complex.normSq_pos.mpr hij₀
  have hInner : Complex.normSq (M j₀ i₀) ≤ ∑ j : ι, Complex.normSq (M j i₀) :=
    Finset.single_le_sum (f := fun j => Complex.normSq (M j i₀))
      (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ j₀)
  have hOuter : ∑ j : ι, Complex.normSq (M j i₀) ≤ ∑ i : ι, ∑ j : ι, Complex.normSq (M j i) :=
    Finset.single_le_sum (f := fun i => ∑ j : ι, Complex.normSq (M j i))
      (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i₀)
  linarith

theorem frobNormSq_im_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : CMatrix ι ι) : (Mᴴ * M).trace.im = 0 := by
  rw [frobNormSq_eq_sum_normSq]
  simp [Complex.im_sum]

theorem coupledKernelResidual_isHermitian {B : Type} [Fintype B] [DecidableEq B]
    (ω : PMat) (hω : ω.IsHermitian) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (Y : Gate B) (hY : Y.IsHermitian) :
    (coupledKernelResidual ω H Y).IsHermitian := by
  let A := busOffdiagContraction ω Y
  have hAh : A.IsHermitian := busOffdiagContraction_isHermitian ω hω Y hY
  have hTrReal : (starRingEnd ℂ) (H * A).trace = (H * A).trace := by
    change star (H * A).trace = (H * A).trace
    calc
      star (H * A).trace = ((H * A)ᴴ).trace := (Matrix.trace_conjTranspose _).symm
      _ = (Aᴴ * Hᴴ).trace := by rw [Matrix.conjTranspose_mul]
      _ = (A * H).trace := by rw [hAh.eq, hH.eq]
      _ = (H * A).trace := Matrix.trace_mul_comm _ _
  rw [coupledKernelResidual, Matrix.IsHermitian, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, show (starRingEnd ℂ) (H * A).trace = (H * A).trace from hTrReal,
    hAh.eq, hH.eq]

theorem coupledKernelResidual_mem_kernel {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx) (Y : Gate B) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (coupledKernelResidual ctx.ω.matrix h.H Y) := by
  rw [h.kernel]
  refine ⟨fun i => ?_, ?_⟩
  · simp [coupledKernelResidual, busOffdiagContraction, h.diagonal_zero i]
  · have hHH : (h.H * h.H).trace = ((h.Hᴴ * h.H).trace.re : ℂ) := by
      have hEq1 : h.H * h.H = h.Hᴴ * h.H := by rw [h.hermitian.eq]
      rw [hEq1]
      exact Complex.ext rfl (frobNormSq_im_zero h.H)
    simp only [coupledKernelResidual, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, hHH]
    ring

/-- **Exact Trace-Pairing Identity for `busOffdiagContraction`:**
For ANY bus matrix `X` with `∀ i, X i i = 0`,
`(ctx.ω.matrix * blockContract Y X).trace = (busOffdiagContraction ctx.ω.matrix Y * X).trace`! -/
theorem trace_mul_blockContract_eq_busOffdiag {B : Type} [Fintype B] [DecidableEq B]
    (ω : PMat) (Y : Gate B) (X : CMatrix (Bus B) (Bus B)) (hDiag0 : ∀ i, X i i = 0) :
    (ω * blockContract Y X).trace = (busOffdiagContraction ω Y * X).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, blockContract,
    busOffdiagContraction, Matrix.of_apply, matterBlock, Finset.mul_sum]
  calc
    (∑ p : Path, ∑ q : Path, ∑ r : Bus B, ∑ s : Bus B, ω p q * (X r s * Y (q, s) (p, r)))
        = ∑ s : Bus B, ∑ r : Bus B, ∑ p : Path, ∑ q : Path, ω p q * (X r s * Y (q, s) (p, r)) := by
          rw [Finset.sum_comm]
          have h1 :
              (∑ q : Path, ∑ p : Path, ∑ r : Bus B, ∑ s : Bus B, ω p q * (X r s * Y (q, s) (p, r))) =
              ∑ s : Bus B, ∑ r : Bus B, ∑ p : Path, ∑ q : Path, ω p q * (X r s * Y (q, s) (p, r)) := by
            calc
              (∑ q : Path, ∑ p : Path, ∑ r : Bus B, ∑ s : Bus B, ω p q * (X r s * Y (q, s) (p, r)))
                  = ∑ q : Path, ∑ r : Bus B, ∑ p : Path, ∑ s : Bus B, ω p q * (X r s * Y (q, s) (p, r)) :=
                    Finset.sum_congr rfl fun q _ => Finset.sum_comm
              _ = ∑ r : Bus B, ∑ q : Path, ∑ p : Path, ∑ s : Bus B, ω p q * (X r s * Y (q, s) (p, r)) :=
                    Finset.sum_comm
              _ = ∑ r : Bus B, ∑ q : Path, ∑ s : Bus B, ∑ p : Path, ω p q * (X r s * Y (q, s) (p, r)) :=
                    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => Finset.sum_comm
              _ = ∑ r : Bus B, ∑ s : Bus B, ∑ q : Path, ∑ p : Path, ω p q * (X r s * Y (q, s) (p, r)) :=
                    Finset.sum_congr rfl fun r _ => Finset.sum_comm
              _ = ∑ s : Bus B, ∑ r : Bus B, ∑ q : Path, ∑ p : Path, ω p q * (X r s * Y (q, s) (p, r)) :=
                    Finset.sum_comm
              _ = ∑ s : Bus B, ∑ r : Bus B, ∑ p : Path, ∑ q : Path, ω p q * (X r s * Y (q, s) (p, r)) :=
                    Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
          exact h1
    _ = ∑ s : Bus B, ∑ r : Bus B,
          (if s = r then (0 : ℂ) else ∑ p : Path, ∑ q : Path, ω p q * Y (q, s) (p, r)) * X r s := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
          by_cases hsr : s = r
          · subst hsr
            simp [hDiag0 s]
          · rw [if_neg hsr, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => by ring

/-- **Exact Coupled-Kernel Residual Frobenius Norm Identity:**
`‖H‖_F² * (ω * blockContract Y X_Y).trace = (X_Yᴴ * X_Y).trace` for every Hermitian `Y`! -/
theorem coupledKernelResidual_pairing_eq {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (Y : Gate B) (hY : Y.IsHermitian) :
    ((h.Hᴴ * h.H).trace.re : ℂ) *
        (ctx.ω.matrix * blockContract Y (coupledKernelResidual ctx.ω.matrix h.H Y)).trace =
      ((coupledKernelResidual ctx.ω.matrix h.H Y)ᴴ * coupledKernelResidual ctx.ω.matrix h.H Y).trace := by
  let A := busOffdiagContraction ctx.ω.matrix Y
  let X := coupledKernelResidual ctx.ω.matrix h.H Y
  have hX_kern : (∀ i, X i i = 0) ∧ (h.H * X).trace = 0 :=
    (h.kernel X).mp (coupledKernelResidual_mem_kernel ctx h Y)
  have hXh : X.IsHermitian :=
    coupledKernelResidual_isHermitian ctx.ω.matrix ctx.ω.positive.isHermitian h.H h.hermitian Y hY
  rw [trace_mul_blockContract_eq_busOffdiag ctx.ω.matrix Y X hX_kern.1]
  have hScaleA : ((h.Hᴴ * h.H).trace.re : ℂ) • A = X + (h.H * A).trace • h.H := by
    change ((h.Hᴴ * h.H).trace.re : ℂ) • A =
      (((h.Hᴴ * h.H).trace.re : ℂ) • A - (h.H * A).trace • h.H) + (h.H * A).trace • h.H
    abel
  calc
    ((h.Hᴴ * h.H).trace.re : ℂ) * (A * X).trace
        = ((((h.Hᴴ * h.H).trace.re : ℂ) • A) * X).trace := by
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    _ = ((X + (h.H * A).trace • h.H) * X).trace := by rw [hScaleA]
    _ = (X * X).trace + (h.H * A).trace * (h.H * X).trace := by
          rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    _ = (Xᴴ * X).trace := by rw [hX_kern.2, mul_zero, add_zero, hXh.eq]

/-- **LITERAL SIGNED-ORBIT COUPLED-KERNEL RESIDUAL EXCLUSION (ZERO `PosDef`, ZERO CANONICAL ARMS!):**
For ANY literal generator set `Γ ⊆ ctx.G` (including non-canonical twisted split clocks `d_A q, d_B qᴴ`!),
if ANY `Y ∈ signedOrbitSubspace Γ` has nonzero coupled-kernel residual
`coupledKernelResidual ctx.ω.matrix h.H Y ≠ 0`, then `False`! -/
theorem false_of_coupledKernelResidual_ne_zero {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (Γ : Finset (Gate B)) (hΓ : ∀ g ∈ Γ, g ∈ ctx.G)
    (Y : Gate B) (hY : Y ∈ signedOrbitSubspace Γ)
    (hNe : coupledKernelResidual ctx.ω.matrix h.H Y ≠ 0) : False := by
  let X := coupledKernelResidual ctx.ω.matrix h.H Y
  have hYh : Y.IsHermitian := signedOrbitSubspace_isHermitian Γ hY
  have hXk : InQuantumShadowKernel ctx.ω.matrix ctx.T X := coupledKernelResidual_mem_kernel ctx h Y
  have hXh : X.IsHermitian :=
    coupledKernelResidual_isHermitian ctx.ω.matrix ctx.ω.positive.isHermitian h.H h.hermitian Y hYh
  have hMem : blockContract Y X ∈ orbitEffectSpan ctx :=
    signedOrbitSubspace_le_orbitSpan ctx Γ hΓ hY hXk hXh
  have hOmDual : ctx.ω.matrix ∈ equatorialDual ctx := omega_mem_equatorialDual ctx h
  have hTr0 : (ctx.ω.matrix * blockContract Y X).trace = 0 := hOmDual.2 _ hMem
  have hPair := coupledKernelResidual_pairing_eq ctx h Y hYh
  rw [hTr0, mul_zero] at hPair
  have hPos : 0 < (Xᴴ * X).trace.re := frobNormSq_re_pos_of_ne_zero X hNe
  rw [← hPair, Complex.zero_re] at hPos
  exact lt_irrefl 0 hPos

/-! ## Section 3: Exact Cubic Determinant Ideal Return (`det C(R) = ∑ ℓ_j(R) q_j(R)`) -/

/-- **Exact Cubic Determinant Ideal Exclusion (ZERO `PosDef`!):**
If `det (equatorialCoeff R) = ∑ j : Fin m, ℓ j R * q j R` holds for all equatorial `R`, where each
linear form `ℓ j` vanishes on `signedEquatorialDual Γ Xfam` (in particular literal contraction rows
`ℓ j R = hermInner (Y_j) (R ⊗ₖ X_j)` for `Y_j ∈ signedOrbitSubspace Γ`), then `False`! -/
theorem false_of_det_cubic_ideal_mem {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    {ι : Type*} (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (Γ : Finset (Gate B)) (hΓ : ∀ g ∈ Γ, g ∈ ctx.G)
    (Xfam : ι → CMatrix (Bus B) (Bus B))
    (hXK : ∀ b, InQuantumShadowKernel ctx.ω.matrix ctx.T (Xfam b))
    (hXh : ∀ b, (Xfam b).IsHermitian)
    (m : ℕ) (ℓ q : Fin m → PMat → ℝ)
    (hVan : ∀ j : Fin m, ∀ R ∈ signedEquatorialDual Γ Xfam, ℓ j R = 0)
    (hIdeal : ∀ R : PMat, IsEquatorial R →
      Matrix.det (equatorialCoeff R) = ∑ j : Fin m, ℓ j R * q j R) : False := by
  refine false_of_det_zero_on_signedDual_singular ctx h Γ hΓ Xfam hXK hXh fun R hR => ?_
  rw [hIdeal R hR.1]
  exact Finset.sum_eq_zero fun j _ => by rw [hVan j R hR, zero_mul]

/-- Explicit contraction-row specialization of `false_of_det_cubic_ideal_mem`:
takes finite literal orbit elements `Y_j ∈ signedOrbitSubspace Γ` and kernel probes `X_j` directly! -/
theorem false_of_det_cubic_ideal_literal_rows {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (Γ : Finset (Gate B)) (hΓ : ∀ g ∈ Γ, g ∈ ctx.G)
    (m : ℕ) (Yfam : Fin m → Gate B) (Xfam : Fin m → CMatrix (Bus B) (Bus B))
    (hY : ∀ j, Yfam j ∈ signedOrbitSubspace Γ)
    (hXK : ∀ j, InQuantumShadowKernel ctx.ω.matrix ctx.T (Xfam j))
    (hXh : ∀ j, (Xfam j).IsHermitian)
    (q : Fin m → PMat → ℝ)
    (hIdeal : ∀ R : PMat, IsEquatorial R →
      Matrix.det (equatorialCoeff R) =
        ∑ j : Fin m, hermInner (Yfam j) (R ⊗ₖ Xfam j) * q j R) : False :=
  false_of_det_cubic_ideal_mem ctx h Γ hΓ Xfam hXK hXh m
    (fun j R => hermInner (Yfam j) (R ⊗ₖ Xfam j)) q
    (fun j _ hR => hR.2 j (Yfam j) (hY j)) hIdeal

/-! ## Section 4: Branch-Local Consumer & Model-Level Master Return (Retaining `ctx.T = reindexedCircuit`) -/

/-- **BRANCH-LOCAL QUOTIENT-CERTIFICATE EXCLUSION FOR `V2.V.ROWS.Q.3.EQ_EQ`:**
Eliminates `EqEqMomentSep.lean:1170`'s over-broad `hBranch` callback by operating DIRECTLY on a
given `(ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)` and literal generator set
`Γ ⊆ ctx.G` (ZERO `PosDef`, ZERO canonical-arm assumption!), closing `False` via ANY of:
1. **Direct Coupled-Kernel Residual:** `∃ Y ∈ signedOrbitSubspace Γ, coupledKernelResidual ctx.ω.matrix h.H Y ≠ 0`,
2. **Unconditional Equatorial PSD Row (ZERO `hHit`!):** `∃ Q, IsEquatorial Q ∧ Q.PosSemidef ∧ Q ≠ 0 ∧ InOrbitPlusPerp ctx Q`,
3. **Exact Cubic Determinant Ideal from Literal Contraction Rows:**
   `∃ m Yfam Xfam q, det C(R) = ∑ j, hermInner (Yfam j) (R ⊗ₖ Xfam j) * q j R`. -/
theorem false_of_eqEq_quotientCert {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (Γ : Finset (Gate B)) (hΓ : ∀ g ∈ Γ, g ∈ ctx.G)
    (hCert :
      (∃ Y ∈ signedOrbitSubspace Γ, coupledKernelResidual ctx.ω.matrix h.H Y ≠ 0) ∨
      (∃ Q : PMat, IsEquatorial Q ∧ Q.PosSemidef ∧ Q ≠ 0 ∧ InOrbitPlusPerp ctx Q) ∨
      (∃ (m : ℕ) (Yfam : Fin m → Gate B) (Xfam : Fin m → CMatrix (Bus B) (Bus B))
         (q : Fin m → PMat → ℝ),
        (∀ j, Yfam j ∈ signedOrbitSubspace Γ) ∧
        (∀ j, InQuantumShadowKernel ctx.ω.matrix ctx.T (Xfam j)) ∧
        (∀ j, (Xfam j).IsHermitian) ∧
        (∀ R : PMat, IsEquatorial R →
          Matrix.det (equatorialCoeff R) =
            ∑ j : Fin m, hermInner (Yfam j) (R ⊗ₖ Xfam j) * q j R))) :
    False := by
  rcases hCert with ⟨Y, hY, hNe⟩ | ⟨Q, hEq, hQ, hNe, hMem⟩ | ⟨m, Yfam, Xfam, q, hY, hXK, hXh, hIdeal⟩
  · exact false_of_coupledKernelResidual_ne_zero ctx h Γ hΓ Y hY hNe
  · exact false_of_equatorial_psd_in_orbitPlusPerp ctx h Q hEq hQ hNe hMem
  · exact false_of_det_cubic_ideal_literal_rows ctx h Γ hΓ m Yfam Xfam hY hXK hXh q hIdeal

/-- **MODEL-LEVEL MASTER CONSUMER FOR `V2.V.ROWS.Q.3.EQ_EQ` (Retains `ctx.T = reindexedCircuit`!):**
Starts from a literal `.quantum` headline model `m`, extracts `(rest, e, ctx, wordLetters, temporalLetters)`
via `quantum_model_to_context_with_temporal_word` **retaining `ctx.T = reindexedCircuit m e m.core.word`**,
sets literal `Γ := ((wordLetters ++ temporalLetters).map LocalLetter.toMatrix).toFinset ⊆ ctx.G`
(ZERO canonical-arm assumption!), and returns `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`
from `false_of_eqEq_quotientCert` on arbitrary finite nonempty `B = Fin rest` (both singular & faithful `ω`)! -/
theorem quantum_strict_b2_r3_eq_eq_quotientCert_not_gie
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hEqCtx : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest))
        (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e →
        ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        EquatorialMatchingContext ctx)
    (hCert : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest))
        (ctx : QuantumContext (Fin rest))
        (h : EquatorialMatchingContext ctx)
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e →
        ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        let Γ : Finset (Gate (Fin rest)) :=
          ((wordLetters ++ temporalLetters).map LocalLetter.toMatrix).toFinset
        (∃ Y ∈ signedOrbitSubspace Γ, coupledKernelResidual ctx.ω.matrix h.H Y ≠ 0) ∨
        (∃ Q : PMat, IsEquatorial Q ∧ Q.PosSemidef ∧ Q ≠ 0 ∧ InOrbitPlusPerp ctx Q) ∨
        (∃ (k : ℕ) (Yfam : Fin k → Gate (Fin rest)) (Xfam : Fin k → CMatrix (Bus (Fin rest)) (Bus (Fin rest)))
           (q : Fin k → PMat → ℝ),
          (∀ j, Yfam j ∈ signedOrbitSubspace Γ) ∧
          (∀ j, InQuantumShadowKernel ctx.ω.matrix ctx.T (Xfam j)) ∧
          (∀ j, (Xfam j).IsHermitian) ∧
          (∀ R : PMat, IsEquatorial R →
            Matrix.det (equatorialCoeff R) =
              ∑ j : Fin k, hermInner (Yfam j) (R ⊗ₖ Xfam j) * q j R))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, wordLetters, temporalLetters, hOrder, hω, hWMemG, hDMemG,
    hT, hD, hReidx, _hOut⟩ := quantum_model_to_context_with_temporal_word kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  let h : EquatorialMatchingContext ctx :=
    hEqCtx rest hrest e ctx wordLetters temporalLetters hOrder hω hWMemG hDMemG hT hD hReidx
  let Γ : Finset (Gate (Fin rest)) :=
    ((wordLetters ++ temporalLetters).map LocalLetter.toMatrix).toFinset
  have hΓG : ∀ g ∈ Γ, g ∈ ctx.G := by
    intro g hg
    rw [List.mem_toFinset, List.mem_map] at hg
    obtain ⟨l, hl, rfl⟩ := hg
    rcases List.mem_append.mp hl with hlW | hlD
    · exact hWMemG l hlW
    · exact hDMemG l hlD
  exact False.elim (false_of_eqEq_quotientCert ctx h Γ hΓG
    (hCert rest hrest e ctx h wordLetters temporalLetters hOrder hω hWMemG hDMemG hT hD hReidx))

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqQuotientCert
