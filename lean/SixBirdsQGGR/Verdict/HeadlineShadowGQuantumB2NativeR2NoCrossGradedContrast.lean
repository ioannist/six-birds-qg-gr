import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossPhaseDet
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGICommutantGuard
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIDoubleFaceSpectral

/-!
# Exact `F`-Graded Comparison Algebra, Unconditional `|B| ≤ 2` & Constant-Sign Exclusions,
Site-Reduced Order-Contrast Capture, and Actual-Density One-Sided Majorant Return for
`V2.V.ROWS.Q.2.IGGI_NOCROSS`

**Wave:** `WAVE-20261202A-IGGI-NOCROSS-GRADED-CONTRAST-NEON`
**Leaf:** `V2.V.ROWS.Q.2.IGGI_NOCROSS` (`w = 8.0`)
**Route:** `ROUTE-IGGI-NOCROSS-GRADED-CONTRAST`

## Architecture (Strictly Additive, Arbitrary Finite Nonempty `B`, Literal `11 / 1000`)

1. **Section 1 — Exact `F`-Graded Comparison Algebra & Unconditional Exclusions (`False`!):**
   - From `hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ 1) = (K * ctx.ω.matrix) ⊗ₖ diag(f)`
     with `K = Kᴴ`, `Commute K ω`, `K^2 ω = ω`, `f i ∈ {1, -1}`, `f (0, b) = -f (1, b)`:
     * Proves the exact 3-line algebraic grading identity
       `J * (ω ⊗ₖ X) * J = ω ⊗ₖ (diag(f) * X * diag(f))` (valid at singular and faithful `ω`,
       no spectral decomposition required!).
     * Proves `[diag(f), D_k(T)] = 0` for every `k : Label B` and **`[diag(f), H] = 0`**
       (`∀ i j, f i ≠ f j → H i j = 0`).
     * Proves the exact `F`-graded terminal order-contrast formula
       `orderResolvedReadout ctx ctx.T X 0 = (1/2) • (Φ_T(ω, X) + Φ_T(K ω, F X))` and its
       exact `(ω_+, P_+) + (ω_-, P_-)` sector decomposition (Codex blueprint #1), plus vanishing
       `orderResolvedReadout ctx ctx.T X 0 = 0` on `Ker_T` whenever `K ω = ±ω`.
     * **Unconditional Exclusion 1 (`ctx_strict_H_false_of_const_order_sign`):** If `f (0, ·)` is
       constant on `B` (`F = ± Z_order`), proves **`False` unconditionally** (arbitrary `ω`, `K`,
       `T`, `B`, zero extra hypotheses!) via `ctx_zero_weighted_comparison_bias_isDiagonalB1` and
       rank-nullity (`orderProj 0, orderProj 1 ∈ span{D_k(T)}`).
     * **Unconditional Exclusion 2 (`ctx_strict_H_false_of_card_le_two_comparison`):** Closes **ALL**
       strict B2 no-cross-order contexts with **`Fintype.card B ≤ 2`** unconditionally (`False`!),
       directly explaining why the relaxed `|B| = 2` EUREKA family could never satisfy the literal
       reached comparison.
     * **Unconditional Exclusion 3 (`ctx_strict_H_false_of_connected_order_sector_comparison`):**
       Closes every arbitrary-`|B|` context whose phase graph `graphReach H` connects all labels
       of order `0` (or of order `1`), forcing `3 ≤ Fintype.card B` and nontrivial sign splitting
       `∃ b₀ b₁, f (0, b₀) = 1 ∧ f (0, b₁) = -1` on every remaining uncovered context.

2. **Section 2 — Site-Reduced Order-Contrast Spans & Arbitrary-Word Commutant-Capture Exclusions:**
   - Defines `siteAContrastSpan ctx` and `siteBContrastSpan ctx` as the `ℂ`-spans of
     `Tr_B(orderResolvedReadout ctx W X 0)` (resp. `Tr_A(orderResolvedReadout ctx W X 0)`) over
     ALL signed words `W ∈ ctx.G` and ALL native kernel probes `X ∈ InQuantumShadowKernel ω T`.
   - Proves unconditionally via `ctx_orderResolvedReadout_laws` + `partialTraceB_kron_conj` that
     every `Z ∈ siteAContrastSpan ctx` is traceless and commutes with `(LA 1 ^ s)ᴴ * LA 0 ^ s`
     and `LA 1 ^ s * ((LA 0)ᴴ ^ s)` for all `s : ℕ` (and symmetrically on Site B via `ctx.swap`).
   - Proves the `1`-dimensional traceless commutant bound `traceless_commutant_finrank_le_one`
     for any non-scalar unitary in `M₂(ℂ)`.
   - Discharges **FOUR general arbitrary-word Site-A exclusions (`False`) + FOUR Site-B mirrors**
     generalizing frozen Subfamily D from `Z_A`-diagonal `T` to arbitrary `W ∈ ctx.G`, `ω`, `B`:
     * **G1-Slice:** Contrast span contains all traceless conditional slices of `ω` → `False`!
     * **G1-Dim2:** `2 ≤ Module.finrank ℂ (siteContrastSpan ctx)` → `False`!
     * **G1-Commutant:** Any nonzero `Z ∈ siteContrastSpan ctx` in `siteCommutant ω` → `False`!
     * **G1-NonCommClockPower:** Any nonzero `Z ∈ siteContrastSpan ctx` when `relativeClockS ctx`
       fails to commute with some positive/negative clock-power relative unitary → `False`!

3. **Section 3 — Actual-Density Shifted Quadratic Form, One-Sided Block-Diagonal Majorant Return,
   and Unified Export `iggi_nocross_graded_contrast_or_native_margin`:**
   - Defines `diagQuadCoeff ctx i v` (`a_i(v)` at literal `11 / 1000`) and `phaseQuadCoeff ctx H v`
     (`c(v) = vᴴ Φ_T(H)^{Γ_B} v / tr(H^2)`), proves exact quadratic-form expansion on actual `ρ`,
     and proves `phaseDetF_nonneg_of_actual_quadForm_nonneg` and
     `phaseDetF_nonneg_of_oneSided_diag_majorant` (Codex blueprint #3: one-sided `v`-dependent
     diagonal majorant `D_v + c(v) H ⪰ 0` with actual-`p`-weighted budget
     `0 ≤ ∑ i, (ρ i i).re * (a_i(v) - d i)`).
   - Exports `iggi_nocross_graded_contrast_or_native_margin` on the same layout via
     `quantum_model_to_context_full_alphabet_with_order` + `ctx_reached_comparison_matter_sign_all_bus`
     returning `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` at literal
     `11 / 1000`, plus `phaseDetF_nonneg_of_graded_contrast_or_native_margin` bridging directly
     into frozen `quantum_strict_b2_r2_iggi_nocross_not_gie_of_phaseDetF`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossGradedContrast

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR12ActiveClose
open HeadlineShadowGQuantumB2NativeR2IGGICommutantGuard
open HeadlineShadowGQuantumB2NativeR2IGGIDoubleFaceSpectral
open HeadlineShadowGQuantumB2NativeR2NoCrossSignedOrder
open HeadlineShadowGQuantumB2NativeR2NoCrossPrepFace
open HeadlineShadowGQuantumB2NativeR2NoCrossPhaseDet

open private matterBlock matterBlock_mul matterBlock_kronecker terminalMatter_positive
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private unitary_nonscalar_diag commute_diag_distinct_forces_diag
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGICommutantGuard
open private inQuantumShadowKernel_swap_iff
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Exact `F`-Graded Comparison Algebra & Unconditional `|B| ≤ 2` / Constant-Sign Exclusions -/

omit [Fintype B] [Nonempty B] in
theorem outputOrderSign_isHermitian :
    (outputOrderSign (M := Label B) Prod.fst).IsHermitian := by
  rw [Matrix.IsHermitian, outputOrderSign, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  by_cases hi : i.2.1 = 0 <;> simp [hi]

omit [Nonempty B] in
theorem outputOrderSign_mul_self :
    outputOrderSign (M := Label B) Prod.fst * outputOrderSign (M := Label B) Prod.fst = 1 := by
  rw [outputOrderSign, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  by_cases hi : i.2.1 = 0 <;> simp [hi]

theorem reachedOrderReflection_isHermitian (ctx : QuantumContext B) :
    (reachedOrderReflection ctx).IsHermitian := by
  rw [Matrix.IsHermitian, reachedOrderReflection, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    outputOrderSign_isHermitian.eq, Matrix.mul_assoc]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem star_sign_eq_self (c : ℂ) (hc : c = 1 ∨ c = -1) : star c = c := by
  rcases hc with rfl | rfl <;> simp

omit [Nonempty B] in
private theorem diagF_mul_self (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1) :
    Matrix.diagonal f * Matrix.diagonal f = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rcases hf i with h | h <;> simp [h]

/-- Right-weighted block identity `ω * J_{j, b} = δ_{j, b} f(b) (K * ω)`,
derived directly from `ctx_reached_comparison_weighted_blocks` by conjugate transpose. -/
theorem ctx_reached_comparison_weighted_blocks_right (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (j b : Label B) :
    ctx.ω.matrix * matterBlock (reachedOrderReflection ctx) j b =
      if j = b then f b • (K * ctx.ω.matrix) else 0 := by
  have hL := ctx_reached_comparison_weighted_blocks ctx K f hCompare b j
  have hAdj := congrArg Matrix.conjTranspose hL
  have hJ_adj : (matterBlock (reachedOrderReflection ctx) b j)ᴴ =
      matterBlock (reachedOrderReflection ctx) j b := by
    ext p q
    simp only [matterBlock, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    have hH := congrFun (congrFun (reachedOrderReflection_isHermitian ctx).eq (p, j)) (q, b)
    simpa [Matrix.conjTranspose_apply] using hH
  have hLHS : ((reachedOrderReflection ctx).submatrix (fun p : Path => (p, b))
      (fun q : Path => (q, j)) * ctx.ω.matrix)ᴴ =
      ctx.ω.matrix * matterBlock (reachedOrderReflection ctx) j b := by
    rw [Matrix.conjTranspose_mul, ctx.ω.positive.isHermitian.eq]
    exact congrArg (ctx.ω.matrix * ·) hJ_adj
  rw [hLHS] at hAdj
  rw [hAdj]
  by_cases hjb : j = b
  · subst hjb
    simp only [ite_true, Matrix.conjTranspose_smul, star_sign_eq_self (f j) (hf j),
      Matrix.conjTranspose_mul, ctx.ω.positive.isHermitian.eq, hK.eq, hComm.eq]
  · have hbj : b ≠ j := fun h => hjb h.symm
    simp [hjb, hbj]

/-- **EXACT ALGEBRAIC `F`-GRADING IDENTITY (`J (ω ⊗ X) J = ω ⊗ (F X F)`):**
Three-line pure matrix proof using `K * K * ω = ω` (valid at singular AND faithful `ω`!). -/
theorem ctx_reached_comparison_conj_probe (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (X : BusMat B) :
    reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ X) * reachedOrderReflection ctx =
      ctx.ω.matrix ⊗ₖ (Matrix.diagonal f * X * Matrix.diagonal f) := by
  let J := reachedOrderReflection ctx
  ext ⟨p, a⟩ ⟨q, b⟩
  change matterBlock (J * (ctx.ω.matrix ⊗ₖ X) * J) a b p q =
    matterBlock (ctx.ω.matrix ⊗ₖ (Matrix.diagonal f * X * Matrix.diagonal f)) a b p q
  suffices hBlk : matterBlock (J * (ctx.ω.matrix ⊗ₖ X) * J) a b =
      matterBlock (ctx.ω.matrix ⊗ₖ (Matrix.diagonal f * X * Matrix.diagonal f)) a b by
    rw [hBlk]
  rw [matterBlock_mul]
  have hLeft (j : Label B) :
      matterBlock (J * (ctx.ω.matrix ⊗ₖ X)) a j =
        (f a * X a j) • (K * ctx.ω.matrix) := by
    rw [matterBlock_mul]
    have hTerm (i : Label B) :
        matterBlock J a i * matterBlock (ctx.ω.matrix ⊗ₖ X) i j =
          if a = i then (f a * X a j) • (K * ctx.ω.matrix) else 0 := by
      rw [matterBlock_kronecker, Matrix.mul_smul]
      have hL := ctx_reached_comparison_weighted_blocks ctx K f hCompare a i
      change matterBlock J a i * ctx.ω.matrix = _ at hL
      rw [hL]
      by_cases hai : a = i
      · subst hai; simp [smul_smul, mul_comm]
      · simp [hai]
    simp_rw [hTerm]
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hia; simp [Ne.symm hia]
    · intro h; exact (h (Finset.mem_univ a)).elim
  simp_rw [hLeft]
  have hStep (j : Label B) :
      ((f a * X a j) • (K * ctx.ω.matrix)) * matterBlock J j b =
        if j = b then (f a * X a b * f b) • ctx.ω.matrix else 0 := by
    rw [Matrix.smul_mul, Matrix.mul_assoc,
      ctx_reached_comparison_weighted_blocks_right ctx K f hf hK hComm hCompare j b]
    by_cases hjb : j = b
    · subst hjb
      simp only [ite_true, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, hSq]
    · simp [hjb]
  simp_rw [hStep]
  rw [Finset.sum_eq_single b]
  · simp only [ite_true, matterBlock_kronecker, Matrix.mul_diagonal, Matrix.diagonal_mul]
  · intro j _ hjb; simp [hjb]
  · intro h; exact (h (Finset.mem_univ b)).elim

/-- **EXACT `F`-INVARIANCE OF EVERY COMPRESSED POPULATION EFFECT (`F D_k(T) F = D_k(T)`):** -/
theorem compressedEffect_diagF_conj (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (k : Label B) :
    Matrix.diagonal f * compressedEffect ctx.ω.matrix ctx.T k * Matrix.diagonal f =
      compressedEffect ctx.ω.matrix ctx.T k := by
  let Z := outputOrderSign (M := Label B) Prod.fst
  let F := Matrix.diagonal f
  let J := reachedOrderReflection ctx
  have hTZ : Z * ctx.T = ctx.T * J := by
    dsimp only [J, reachedOrderReflection]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (ctx.hG_unit ctx.T ctx.hT_mem).2, Matrix.one_mul]
  have hZT : ctx.Tᴴ * Z = J * ctx.Tᴴ := by
    dsimp only [J, reachedOrderReflection]
    rw [Matrix.mul_assoc, (ctx.hG_unit ctx.T ctx.hT_mem).2, Matrix.mul_one]
  have hProjZ : Z * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * Z =
      (1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ) := by
    ext ⟨p₁, l₁⟩ ⟨p₂, l₂⟩
    simp only [Z, outputOrderSign, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply]
    by_cases h1 : k = l₁ ∧ k = l₂
    · rcases h1 with ⟨rfl, rfl⟩
      by_cases hp : p₁ = p₂ <;> by_cases hk : k.1 = 0 <;> simp [hp, hk]
    · simp [h1]
  have hTrEq (X : BusMat B) :
      (compressedEffect ctx.ω.matrix ctx.T k * (F * X * F)).trace =
        (compressedEffect ctx.ω.matrix ctx.T k * X).trace := by
    rw [compressedEffect_trace_duality, compressedEffect_trace_duality,
      ← ctx_reached_comparison_conj_probe ctx K f hf hK hComm hSq hCompare X]
    have hProd : ctx.T * (J * (ctx.ω.matrix ⊗ₖ X) * J) * ctx.Tᴴ =
        Z * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) * Z := by
      calc
        ctx.T * (J * (ctx.ω.matrix ⊗ₖ X) * J) * ctx.Tᴴ
            = (ctx.T * J) * (ctx.ω.matrix ⊗ₖ X) * (J * ctx.Tᴴ) := by simp only [Matrix.mul_assoc]
        _ = (Z * ctx.T) * (ctx.ω.matrix ⊗ₖ X) * (ctx.Tᴴ * Z) := by rw [← hTZ, ← hZT]
        _ = Z * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) * Z := by simp only [Matrix.mul_assoc]
    rw [hProd]
    calc
      (((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) *
          (Z * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) * Z)).trace
          = (Z * (((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) *
              (Z * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ)))).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = ((Z * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * Z) *
            (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = (((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) *
            (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ)).trace := by rw [hProjZ]
  ext i j
  have h := hTrEq (Matrix.single j i (1 : ℂ))
  have hEval (M : BusMat B) : (M * Matrix.single j i (1 : ℂ)).trace = M i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [Ne.symm hlj]
      · intro h0; exact (h0 (Finset.mem_univ j)).elim
    · intro r _ hri
      exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hri]
    · intro h0; exact (h0 (Finset.mem_univ i)).elim
  have hCyc : (compressedEffect ctx.ω.matrix ctx.T k * (F * Matrix.single j i (1 : ℂ) * F)).trace =
      ((F * compressedEffect ctx.ω.matrix ctx.T k * F) * Matrix.single j i (1 : ℂ)).trace := by
    calc
      (compressedEffect ctx.ω.matrix ctx.T k * (F * Matrix.single j i (1 : ℂ) * F)).trace
          = ((compressedEffect ctx.ω.matrix ctx.T k * F * Matrix.single j i (1 : ℂ)) * F).trace := by
            simp only [Matrix.mul_assoc]
      _ = (F * (compressedEffect ctx.ω.matrix ctx.T k * F * Matrix.single j i (1 : ℂ))).trace :=
            Matrix.trace_mul_comm _ F
      _ = ((F * compressedEffect ctx.ω.matrix ctx.T k * F) * Matrix.single j i (1 : ℂ)).trace := by
            simp only [Matrix.mul_assoc]
  rw [hCyc, hEval, hEval] at h
  exact h

/-- **EXACT `[F, H] = 0` (`∀ i j, f i ≠ f j → H i j = 0`):**
Every nonzero edge of the strict B2 phase `H` connects two labels of the SAME comparison sign `f`! -/
theorem strict_H_eq_zero_of_f_ne (ctx : QuantumContext B)
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (i j : Label B) (hnef : f i ≠ f j) : H i j = 0 := by
  have hij : i ≠ j := fun h => hnef (congrArg f h)
  have hProdNeg : f i * f j = -1 := by
    rcases hf i with hi | hi <;> rcases hf j with hj | hj
    · exact (hnef (hi.trans hj.symm)).elim
    · simp [hi, hj]
    · simp [hi, hj]
    · exact (hnef (hi.trans hj.symm)).elim
  have hDkZero (k : Label B) : compressedEffect ctx.ω.matrix ctx.T k i j = 0 := by
    have hEq := congrFun (congrFun
      (compressedEffect_diagF_conj ctx K f hf hK hComm hSq hCompare k) i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hEq
    have h2 : (2 : ℂ) * compressedEffect ctx.ω.matrix ctx.T k i j = 0 := by
      have hMul : f i * compressedEffect ctx.ω.matrix ctx.T k i j * f j =
          -compressedEffect ctx.ω.matrix ctx.T k i j := by
        calc
          f i * compressedEffect ctx.ω.matrix ctx.T k i j * f j
              = (f i * f j) * compressedEffect ctx.ω.matrix ctx.T k i j := by ring
          _ = -compressedEffect ctx.ω.matrix ctx.T k i j := by rw [hProdNeg]; ring
      rw [hMul] at hEq
      linear_combination -hEq
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hEval (M : BusMat B) : (M * Matrix.single j i (1 : ℂ)).trace = M i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [Ne.symm hlj]
      · intro h0; exact (h0 (Finset.mem_univ j)).elim
    · intro r _ hri
      exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hri]
    · intro h0; exact (h0 (Finset.mem_univ i)).elim
  have hMem : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i (1 : ℂ)) := by
    refine ⟨fun k => ?_, fun c => ?_⟩
    · rw [hEval]; exact hDkZero k
    · rw [hEval]; simp [orderProj, hij]
  have hH0 := ((hKern _).mp hMem).2
  rwa [hEval] at hH0

/-- **EXACT `F`-GRADED TERMINAL ORDER-CONTRAST FORMULA:**
`orderResolvedReadout ctx ctx.T X 0 = (1/2) • (Φ_T(ω, X) + Φ_T(K ω, diag(f) * X))`. -/
theorem orderResolvedReadout_T_eq_half_sum (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (X : BusMat B) :
    orderResolvedReadout ctx ctx.T X 0 =
      ((2 : ℂ)⁻¹) • (terminalMatter ctx X +
        terminalMatterOf ctx (K * ctx.ω.matrix) (Matrix.diagonal f * X)) := by
  let Z := outputOrderSign (M := Label B) Prod.fst
  let M := ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ
  have hZM : Z * M = ctx.T * ((K * ctx.ω.matrix) ⊗ₖ (Matrix.diagonal f * X)) * ctx.Tᴴ := by
    have hTZ : Z * ctx.T = ctx.T * reachedOrderReflection ctx := by
      dsimp only [reachedOrderReflection]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (ctx.hG_unit ctx.T ctx.hT_mem).2, Matrix.one_mul]
    have hJX : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ X) =
        (K * ctx.ω.matrix) ⊗ₖ (Matrix.diagonal f * X) := by
      calc
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ X)
            = (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) *
                ((1 : Matter) ⊗ₖ X) := by
              rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
        _ = (K * ctx.ω.matrix) ⊗ₖ (Matrix.diagonal f * X) := by
              rw [hCompare, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    calc
      Z * M = (Z * ctx.T) * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ := by simp only [M, Matrix.mul_assoc]
      _ = ctx.T * (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ X)) * ctx.Tᴴ := by
            rw [hTZ]; simp only [Matrix.mul_assoc]
      _ = ctx.T * ((K * ctx.ω.matrix) ⊗ₖ (Matrix.diagonal f * X)) * ctx.Tᴴ := by rw [hJX]
  ext p q
  simp only [orderResolvedReadout, Matrix.sum_apply, matterBlock, Matrix.submatrix_apply,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, terminalMatter, terminalMatterOf,
    partialTraceRight, ← hZM]
  have hEntry (r : Label B) : (Z * M) (p, r) (q, r) =
      (if r.1 = 0 then (1 : ℂ) else -1) * M (p, r) (q, r) := by
    simp [Z, outputOrderSign, Matrix.diagonal_mul]
  simp_rw [hEntry]
  have hDisj : Disjoint (Finset.univ.filter fun r : Label B => r.1 = 0)
      (Finset.univ.filter fun r : Label B => r.1 = 1) := by
    rw [Finset.disjoint_filter]
    intro r _ h0 h1; exact (by decide : (0 : Qubit) ≠ 1) (h0.symm.trans h1)
  have hUnion : (Finset.univ.filter fun r : Label B => r.1 = 0) ∪
      (Finset.univ.filter fun r : Label B => r.1 = 1) = Finset.univ := by
    ext ⟨qr, br⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    fin_cases qr
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hSplit1 : (∑ r : Label B, M (p, r) (q, r)) =
      (∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = 0), M (p, r) (q, r)) +
      (∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = 1), M (p, r) (q, r)) := by
    conv_lhs => rw [← hUnion, Finset.sum_union hDisj]
  have hSplit2 : (∑ r : Label B, (if r.1 = 0 then (1 : ℂ) else -1) * M (p, r) (q, r)) =
      (∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = 0), M (p, r) (q, r)) -
      (∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = 1), M (p, r) (q, r)) := by
    conv_lhs => rw [← hUnion, Finset.sum_union hDisj]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun r hr => by simp [(Finset.mem_filter.mp hr).2]
    · refine Finset.sum_congr rfl fun r hr => by
        have hr1 : r.1 = 1 := (Finset.mem_filter.mp hr).2
        simp [hr1]
  change (∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = 0), M (p, r) (q, r)) = _
  rw [hSplit1, hSplit2]
  ring

/-- **EXACT `(ω_+, P_+) + (ω_-, P_-)` SECTOR DECOMPOSITION OF `F_0^T(X)` (Codex Blueprint #1):**
For EVERY `X : BusMat B`, with `ω_± = (1/2)((1 ± K) ω)` and `P_± = (1/2)(1 ± diag(f))`,
`orderResolvedReadout ctx ctx.T X 0 = Φ_T(ω_+, P_+ X P_+) + Φ_T(ω_-, P_- X P_-)`. -/
theorem orderResolvedReadout_T_eq_sector_sum (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (X : BusMat B) :
    let F := Matrix.diagonal f
    let Pp : BusMat B := ((2 : ℂ)⁻¹) • ((1 : BusMat B) + F)
    let Pm : BusMat B := ((2 : ℂ)⁻¹) • ((1 : BusMat B) - F)
    let ωp : Matter := ((2 : ℂ)⁻¹) • ((1 + K) * ctx.ω.matrix)
    let ωm : Matter := ((2 : ℂ)⁻¹) • ((1 - K) * ctx.ω.matrix)
    orderResolvedReadout ctx ctx.T X 0 =
      terminalMatterOf ctx ωp (Pp * X * Pp) + terminalMatterOf ctx ωm (Pm * X * Pm) := by
  intro F Pp Pm ωp ωm
  have hPhiFXF : terminalMatter ctx (F * X * F) = terminalMatter ctx X := by
    have hEq := ctx_reached_comparison_conj_probe ctx K f hf hK hComm hSq hCompare X
    let Z := outputOrderSign (M := Label B) Prod.fst
    have hTZ : Z * ctx.T = ctx.T * reachedOrderReflection ctx := by
      dsimp only [reachedOrderReflection]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (ctx.hG_unit ctx.T ctx.hT_mem).2, Matrix.one_mul]
    have hZT : ctx.Tᴴ * Z = reachedOrderReflection ctx * ctx.Tᴴ := by
      dsimp only [reachedOrderReflection]
      rw [Matrix.mul_assoc, (ctx.hG_unit ctx.T ctx.hT_mem).2, Matrix.mul_one]
    have hConj : ctx.T * (ctx.ω.matrix ⊗ₖ (F * X * F)) * ctx.Tᴴ =
        Z * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) * Z := by
      rw [← hEq]
      calc
        ctx.T * (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ X) * reachedOrderReflection ctx) * ctx.Tᴴ
            = (ctx.T * reachedOrderReflection ctx) * (ctx.ω.matrix ⊗ₖ X) *
                (reachedOrderReflection ctx * ctx.Tᴴ) := by simp only [Matrix.mul_assoc]
        _ = (Z * ctx.T) * (ctx.ω.matrix ⊗ₖ X) * (ctx.Tᴴ * Z) := by rw [← hTZ, ← hZT]
        _ = Z * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) * Z := by simp only [Matrix.mul_assoc]
    change partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ (F * X * F)) * ctx.Tᴴ) =
      partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ)
    rw [hConj]
    ext p q
    simp only [partialTraceRight, Z, outputOrderSign, Matrix.diagonal_mul, Matrix.mul_diagonal]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r.1 = 0 <;> simp [hr]
  have hPhiKXF : terminalMatterOf ctx (K * ctx.ω.matrix) (X * F) =
      terminalMatterOf ctx (K * ctx.ω.matrix) (F * X) := by
    let Z := outputOrderSign (M := Label B) Prod.fst
    have hTZ : Z * ctx.T = ctx.T * reachedOrderReflection ctx := by
      dsimp only [reachedOrderReflection]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (ctx.hG_unit ctx.T ctx.hT_mem).2, Matrix.one_mul]
    have hZT : ctx.Tᴴ * Z = reachedOrderReflection ctx * ctx.Tᴴ := by
      dsimp only [reachedOrderReflection]
      rw [Matrix.mul_assoc, (ctx.hG_unit ctx.T ctx.hT_mem).2, Matrix.mul_one]
    have h1 : Z * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) =
        ctx.T * ((K * ctx.ω.matrix) ⊗ₖ (F * X)) * ctx.Tᴴ := by
      have hJX : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ X) =
          (K * ctx.ω.matrix) ⊗ₖ (F * X) := by
        calc
          reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ X)
              = (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) *
                  ((1 : Matter) ⊗ₖ X) := by
                rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
          _ = (K * ctx.ω.matrix) ⊗ₖ (F * X) := by
                rw [hCompare, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      calc
        Z * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ)
            = (Z * ctx.T) * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ := by simp only [Matrix.mul_assoc]
        _ = ctx.T * (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ X)) * ctx.Tᴴ := by
              rw [hTZ]; simp only [Matrix.mul_assoc]
        _ = ctx.T * ((K * ctx.ω.matrix) ⊗ₖ (F * X)) * ctx.Tᴴ := by rw [hJX]
    have h2 : (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) * Z =
        ctx.T * ((K * ctx.ω.matrix) ⊗ₖ (X * F)) * ctx.Tᴴ := by
      have hXJ : (ctx.ω.matrix ⊗ₖ X) * reachedOrderReflection ctx =
          (K * ctx.ω.matrix) ⊗ₖ (X * F) := by
        ext ⟨p, a⟩ ⟨q, b⟩
        change matterBlock ((ctx.ω.matrix ⊗ₖ X) * reachedOrderReflection ctx) a b p q =
          matterBlock ((K * ctx.ω.matrix) ⊗ₖ (X * F)) a b p q
        suffices hBlk : matterBlock ((ctx.ω.matrix ⊗ₖ X) * reachedOrderReflection ctx) a b =
            matterBlock ((K * ctx.ω.matrix) ⊗ₖ (X * F)) a b by rw [hBlk]
        rw [matterBlock_mul]
        have hTerm (j : Label B) :
            matterBlock (ctx.ω.matrix ⊗ₖ X) a j * matterBlock (reachedOrderReflection ctx) j b =
              if j = b then (X a b * f b) • (K * ctx.ω.matrix) else 0 := by
          rw [matterBlock_kronecker, Matrix.smul_mul,
            ctx_reached_comparison_weighted_blocks_right ctx K f hf hK hComm hCompare j b]
          by_cases hjb : j = b
          · subst hjb; simp [smul_smul]
          · simp [hjb]
        simp_rw [hTerm]
        rw [Finset.sum_eq_single b]
        · simp [F, matterBlock_kronecker, Matrix.mul_diagonal]
        · intro j _ hjb; simp [hjb]
        · intro h; exact (h (Finset.mem_univ b)).elim
      calc
        (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) * Z
            = ctx.T * (ctx.ω.matrix ⊗ₖ X) * (ctx.Tᴴ * Z) := by simp only [Matrix.mul_assoc]
        _ = ctx.T * ((ctx.ω.matrix ⊗ₖ X) * reachedOrderReflection ctx) * ctx.Tᴴ := by
              rw [hZT]; simp only [Matrix.mul_assoc]
        _ = ctx.T * ((K * ctx.ω.matrix) ⊗ₖ (X * F)) * ctx.Tᴴ := by rw [hXJ]
    change partialTraceRight (ctx.T * ((K * ctx.ω.matrix) ⊗ₖ (X * F)) * ctx.Tᴴ) =
      partialTraceRight (ctx.T * ((K * ctx.ω.matrix) ⊗ₖ (F * X)) * ctx.Tᴴ)
    rw [← h1, ← h2]
    ext p q
    simp only [partialTraceRight, Z, outputOrderSign, Matrix.diagonal_mul, Matrix.mul_diagonal]
    refine Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hExpandPp : Pp * X * Pp = ((4 : ℂ)⁻¹) • (X + F * X + X * F + F * X * F) := by
    have h1 : Pp * X * Pp = ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • (((1 : BusMat B) + F) * X * ((1 : BusMat B) + F)) := by
      simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h1, show ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ : ℂ) = (4 : ℂ)⁻¹ by norm_num]
    congr 1
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    ext i j; simp only [Matrix.add_apply]; ring
  have hExpandPm : Pm * X * Pm = ((4 : ℂ)⁻¹) • (X - F * X - X * F + F * X * F) := by
    have h1 : Pm * X * Pm = ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • (((1 : BusMat B) - F) * X * ((1 : BusMat B) - F)) := by
      simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h1, show ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ : ℂ) = (4 : ℂ)⁻¹ by norm_num]
    congr 1
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
  have hLinear (σ : Matter) (A C : BusMat B) :
      terminalMatterOf ctx σ (A + C) = terminalMatterOf ctx σ A + terminalMatterOf ctx σ C := by
    have hK : σ ⊗ₖ (A + C) = σ ⊗ₖ A + σ ⊗ₖ C := by
      ext ⟨p₁, l₁⟩ ⟨p₂, l₂⟩; simp [Matrix.kroneckerMap_apply, mul_add]
    rw [terminalMatterOf, hK, Matrix.mul_add, Matrix.add_mul]
    ext p q; simp [terminalMatterOf, partialTraceRight, Finset.sum_add_distrib]
  have hLinearSub (σ : Matter) (A C : BusMat B) :
      terminalMatterOf ctx σ (A - C) = terminalMatterOf ctx σ A - terminalMatterOf ctx σ C := by
    have h1 := hLinear σ A (-C)
    have hNeg : terminalMatterOf ctx σ (-C) = -terminalMatterOf ctx σ C := by
      have hK : σ ⊗ₖ (-C) = -(σ ⊗ₖ C) := by
        ext ⟨p₁, l₁⟩ ⟨p₂, l₂⟩; simp [Matrix.kroneckerMap_apply]
      rw [terminalMatterOf, hK, Matrix.mul_neg, Matrix.neg_mul]
      ext p q; simp [terminalMatterOf, partialTraceRight]
    simpa [sub_eq_add_neg, hNeg] using h1
  have hLinearSmul (σ : Matter) (c : ℂ) (A : BusMat B) :
      terminalMatterOf ctx σ (c • A) = c • terminalMatterOf ctx σ A := by
    have hK : σ ⊗ₖ (c • A) = c • (σ ⊗ₖ A) := by
      ext ⟨p₁, l₁⟩ ⟨p₂, l₂⟩; simp [Matrix.kroneckerMap_apply, mul_left_comm]
    rw [terminalMatterOf, hK, Matrix.mul_smul, Matrix.smul_mul]
    ext p q; simp [terminalMatterOf, partialTraceRight, Finset.mul_sum]
  have hωp : ωp = ((2 : ℂ)⁻¹) • (ctx.ω.matrix + K * ctx.ω.matrix) := by
    simp only [ωp, Matrix.add_mul, Matrix.one_mul]
  have hωm : ωm = ((2 : ℂ)⁻¹) • (ctx.ω.matrix + (-1 : ℂ) • (K * ctx.ω.matrix)) := by
    simp only [ωm, neg_one_smul, ← sub_eq_add_neg, Matrix.sub_mul, Matrix.one_mul]
  rw [orderResolvedReadout_T_eq_half_sum ctx K f hCompare X, hωp, hωm, hExpandPp, hExpandPm]
  simp only [terminalMatterOf_smul, terminalMatterOf_add, hLinearSmul, hLinear, hLinearSub,
    terminalMatterOf_self, hPhiFXF, hPhiKXF]
  ext p q
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Local public helper: terminal signed population contrast from exact comparison. -/
theorem terminal_population_contrast_eq (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (X : BusMat B) :
    (∑ k : Label B, (if k.1 = 0 then (1 : ℂ) else -1) *
      (compressedEffect ctx.ω.matrix ctx.T k * X).trace) =
      (K * ctx.ω.matrix).trace * (Matrix.diagonal f * X).trace := by
  let Z := outputOrderSign (M := Label B) Prod.fst
  have h1 : (∑ k : Label B, (if k.1 = 0 then (1 : ℂ) else -1) *
      (compressedEffect ctx.ω.matrix ctx.T k * X).trace) =
      (Z * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ)).trace := by
    simp_rw [compressedEffect_trace_eq_diag_sum, Finset.mul_sum]
    simp only [Matrix.trace, Matrix.diag_apply, Z, outputOrderSign, Matrix.diagonal_mul]
    change _ = ∑ x : Path × Label B, (if x.2.1 = 0 then (1 : ℂ) else -1) *
      (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) x x
    rw [Fintype.sum_prod_type (f := fun x : Path × Label B =>
      (if x.2.1 = 0 then (1 : ℂ) else -1) * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) x x)]
    exact Finset.sum_comm
  rw [h1]
  calc
    (Z * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ)).trace
        = (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ X)).trace := by
          unfold reachedOrderReflection
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
          simp only [Z, Matrix.mul_assoc]
    _ = ((reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) *
          ((1 : Matter) ⊗ₖ X)).trace := by
          rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    _ = (K * ctx.ω.matrix).trace * (Matrix.diagonal f * X).trace := by
          rw [hCompare, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker]

/-- **UNCONDITIONAL EXCLUSION 1 (`ctx_strict_H_false_of_const_order_sign`):**
Whenever the comparison sign `f` is constant on order `0` (`∃ s ∈ {1, -1}, ∀ b, f (0, b) = s`,
equivalently `Matrix.diagonal f = s • (orderProj 0 - orderProj 1)`), strict B2 is unconditionally
impossible (`False`), across ALL `ω`, ALL `K`, ALL `T`, ALL finite nonempty `B`! -/
theorem ctx_strict_H_false_of_const_order_sign (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (s : ℂ) (hs : s = 1 ∨ s = -1) (hConst : ∀ b : B, f (0, b) = s) :
    False := by
  by_cases hBias : (K * ctx.ω.matrix).trace = 0
  · have hB1 : IsDiagonalB1 ctx :=
      ctx_zero_weighted_comparison_bias_isDiagonalB1 ctx (K * ctx.ω.matrix) f hCompare hBias
    apply hne
    ext i j
    by_cases hij : i = j
    · subst hij; exact hd i
    · have hMem := hB1 j i (Ne.symm hij)
      have hTr := ((hKern _).mp hMem).2
      have hEval : (H * matUnit j i).trace = H i j := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matUnit]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro l _ hlj; simp [hlj]
          · intro h0; exact (h0 (Finset.mem_univ j)).elim
        · intro r _ hri
          exact Finset.sum_eq_zero fun l _ => by simp [hri]
        · intro h0; exact (h0 (Finset.mem_univ i)).elim
      rwa [hEval] at hTr
  · have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hF_eq : Matrix.diagonal f = s • (orderProj (B := B) 0 - orderProj (B := B) 1) := by
      ext ⟨qi, bi⟩ j
      simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.sub_apply, orderProj, smul_eq_mul]
      by_cases hij : (qi, bi) = j
      · subst hij
        fin_cases qi
        · simp [hConst bi]
        · have h1 : f (1, bi) = -s := by
            have h0 := hOpp bi
            rw [hConst bi] at h0
            linear_combination h0
          simp [h1]
      · simp [hij]
    let L : BusMat B →ₗ[ℂ] (Label B → ℂ) :=
      { toFun := fun X k => (compressedEffect ctx.ω.matrix ctx.T k * X).trace
        map_add' := fun X Y => by ext k; simp [Matrix.mul_add]
        map_smul' := fun c X => by ext k; simp }
    let LH : BusMat B →ₗ[ℂ] ((Label B → ℂ) × ℂ) :=
      { toFun := fun X => (diagVec X, phaseCoord H X)
        map_add' := fun X Y => by ext <;> simp [diagVec, phaseCoord, Matrix.mul_add]
        map_smul' := fun c X => by ext <;> simp [diagVec, phaseCoord] }
    have hKerEq : LinearMap.ker L = LinearMap.ker LH := by
      ext X
      simp only [LinearMap.mem_ker, L, LH, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero]
      constructor
      · intro hL
        have hEach : ∀ k, (compressedEffect ctx.ω.matrix ctx.T k * X).trace = 0 :=
          fun k => congrFun hL k
        have hSum1 : ((orderProj (B := B) 0 + orderProj (B := B) 1) * X).trace = 0 := by
          have hP01 : orderProj (B := B) 0 + orderProj (B := B) 1 = 1 := by
            ext ⟨qi, bi⟩ j
            simp only [Matrix.add_apply, orderProj, Matrix.diagonal_apply, Matrix.one_apply]
            by_cases hij : (qi, bi) = j
            · subst hij; fin_cases qi <;> simp
            · simp [hij]
          rw [hP01, ← sum_compressedEffect_eq_one ctx, Matrix.sum_mul, Matrix.trace_sum]
          exact Finset.sum_eq_zero fun k _ => hEach k
        have hDiff : ((orderProj (B := B) 0 - orderProj (B := B) 1) * X).trace = 0 := by
          have hC := terminal_population_contrast_eq ctx K f hCompare X
          have hLHS0 : (∑ k : Label B, (if k.1 = 0 then (1 : ℂ) else -1) *
              (compressedEffect ctx.ω.matrix ctx.T k * X).trace) = 0 :=
            Finset.sum_eq_zero fun k _ => by rw [hEach k, mul_zero]
          rw [hLHS0, hF_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hC
          have hProd0 : ((K * ctx.ω.matrix).trace * s) *
              ((orderProj (B := B) 0 - orderProj (B := B) 1) * X).trace = 0 := by
            linear_combination -hC
          exact (mul_eq_zero.mp hProd0).resolve_left (mul_ne_zero hBias hs_ne)
        rw [Matrix.add_mul, Matrix.trace_add] at hSum1
        rw [Matrix.sub_mul, Matrix.trace_sub] at hDiff
        have hOrd : ∀ c : Qubit, (orderProj (B := B) c * X).trace = 0 := by
          intro c
          fin_cases c
          · have h2 : (2 : ℂ) * (orderProj (B := B) 0 * X).trace = 0 := by
              linear_combination hSum1 + hDiff
            exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
          · have h2 : (2 : ℂ) * (orderProj (B := B) 1 * X).trace = 0 := by
              linear_combination hSum1 - hDiff
            exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
        have hOut := (hKern X).mp ⟨hEach, hOrd⟩
        exact ⟨funext hOut.1, hOut.2⟩
      · intro hLH
        exact funext ((hKern X).mpr ⟨fun i => congrFun hLH.1 i, hLH.2⟩).1
    have hLHSurj : Function.Surjective LH := by
      intro ⟨v, c⟩
      refine ⟨Matrix.diagonal v + (c / trHSq H) • H, ?_⟩
      have htrNe : trHSq H ≠ 0 := trHSq_ne_zero H hH hne
      ext
      · simp [LH, diagVec, hd]
      · simp only [LH, LinearMap.coe_mk, AddHom.coe_mk, phaseCoord, Matrix.mul_add, Matrix.mul_smul,
          Matrix.trace_add, Matrix.trace_smul, trace_mul_diagonal_zero H hd v, zero_add, smul_eq_mul]
        exact div_mul_cancel₀ c htrNe
    have hRN_L := LinearMap.finrank_range_add_finrank_ker L
    have hRN_LH := LinearMap.finrank_range_add_finrank_ker LH
    have hRange_L : Module.finrank ℂ (LinearMap.range L) ≤ Fintype.card (Label B) := by
      simpa [Module.finrank_pi] using Submodule.finrank_le (LinearMap.range L)
    have hRange_LH : Module.finrank ℂ (LinearMap.range LH) = Fintype.card (Label B) + 1 := by
      rw [LinearMap.range_eq_top.mpr hLHSurj, finrank_top, Module.finrank_prod,
        Module.finrank_pi, Module.finrank_self]
    rw [hKerEq] at hRN_L
    omega

/-- Helper: `graphReach H u v` preserves comparison sign `f` under exact reached comparison. -/
theorem graphReach_preserves_f (ctx : QuantumContext B)
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    {u v : Label B} (hReach : graphReach H u v) :
    f u = f v := by
  induction hReach with
  | refl => rfl
  | @tail b c _ hEdge ih =>
    have hEq : f b = f c := by
      by_contra hne
      exact hEdge.2 (strict_H_eq_zero_of_f_ne ctx H hKern K f hf hK hComm hSq hCompare b c hne)
    exact ih.trans hEq

/-- **UNCONDITIONAL EXCLUSION 2 (`ctx_strict_H_false_of_card_le_two_comparison`):**
Closes **ALL** strict B2 no-cross-order quantum contexts with `Fintype.card B ≤ 2` unconditionally
(`False`!), across ALL `ω`, ALL `K`, ALL `T`, ALL clocks! -/
theorem ctx_strict_H_false_of_card_le_two_comparison (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNoCross : ∀ i j : Label B, i.1 ≠ j.1 → H i j = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hCard : Fintype.card B ≤ 2) :
    False := by
  have hEx : ∃ i j : Label B, H i j ≠ 0 := by
    by_contra hAll; push_neg at hAll; exact hne (Matrix.ext hAll)
  obtain ⟨⟨qi, bi⟩, ⟨qj, bj⟩, hHij⟩ := hEx
  have hqEq : qi = qj := by
    by_contra hqne; exact hHij (hNoCross (qi, bi) (qj, bj) hqne)
  subst hqEq
  have hbij : bi ≠ bj := by
    intro hEq; subst hEq; exact hHij (hd (qi, bi))
  have hfEq : f (qi, bi) = f (qi, bj) := by
    by_contra hnef
    exact hHij (strict_H_eq_zero_of_f_ne ctx H hKern K f hf hK hComm hSq hCompare (qi, bi) (qi, bj) hnef)
  have hAllB (b : B) : b = bi ∨ b = bj := by
    by_contra hNot
    push_neg at hNot
    have hSub : ({bi, bj, b} : Finset B) ⊆ Finset.univ := Finset.subset_univ _
    have hCard3 : ({bi, bj, b} : Finset B).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [Ne.symm hNot.2]
      · simp [hbij, Ne.symm hNot.1]
    have hLe := Finset.card_le_card hSub
    rw [hCard3, Finset.card_univ] at hLe
    omega
  have hConst0 : ∀ b : B, f (0, b) = f (0, bi) := by
    intro b
    rcases hAllB b with h | h
    · rw [h]
    · rw [h]
      fin_cases qi
      · exact hfEq.symm
      · rw [hOpp bj, hOpp bi]
        simpa using congrArg Neg.neg hfEq.symm
  exact ctx_strict_H_false_of_const_order_sign ctx H hH hd hne hKern K f hOpp hCompare
    (f (0, bi)) (hf (0, bi)) hConst0

/-- **UNCONDITIONAL EXCLUSION 3 (`ctx_strict_H_false_of_connected_order_sector_comparison`):**
Across arbitrary finite nonempty `B`, if the phase graph `graphReach H` connects all bus labels
in order `0` (or in order `1`), then `f (0, ·)` is forced constant on `B`, proving `False`! -/
theorem ctx_strict_H_false_of_connected_order_sector_comparison (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (q : Qubit) (hConn : ∀ b₁ b₂ : B, graphReach H (q, b₁) (q, b₂)) :
    False := by
  let b₀ : B := Classical.choice inferInstance
  have hConst0 : ∀ b : B, f (0, b) = f (0, b₀) := by
    intro b
    have hfq : f (q, b) = f (q, b₀) :=
      graphReach_preserves_f ctx H hKern K f hf hK hComm hSq hCompare (hConn b b₀)
    fin_cases q
    · exact hfq
    · rw [hOpp b, hOpp b₀]
      simpa using congrArg Neg.neg hfq
  exact ctx_strict_H_false_of_const_order_sign ctx H hH hd hne hKern K f hOpp hCompare
    (f (0, b₀)) (hf (0, b₀)) hConst0

/-- **Bus-Splitting & Lower-Bound Dichotomy:**
Every surviving strict B2 no-cross-order context MUST satisfy `3 ≤ Fintype.card B` AND have
both `+1` and `-1` comparison signs present inside order `0`! -/
theorem card_ge_three_and_both_signs_of_strict_H_nocross (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNoCross : ∀ i j : Label B, i.1 ≠ j.1 → H i j = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    3 ≤ Fintype.card B ∧ (∃ b₀ : B, f (0, b₀) = 1) ∧ (∃ b₁ : B, f (0, b₁) = -1) := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hlt
    exact ctx_strict_H_false_of_card_le_two_comparison ctx H hH hd hne hKern hNoCross
      K f hf hOpp hK hComm hSq hCompare (by omega)
  · by_contra hNoPos
    push_neg at hNoPos
    have hAllNeg : ∀ b : B, f (0, b) = -1 := fun b => (hf (0, b)).resolve_left (hNoPos b)
    exact ctx_strict_H_false_of_const_order_sign ctx H hH hd hne hKern K f hOpp hCompare
      (-1) (Or.inr rfl) hAllNeg
  · by_contra hNoNeg
    push_neg at hNoNeg
    have hAllPos : ∀ b : B, f (0, b) = 1 := fun b => (hf (0, b)).resolve_right (hNoNeg b)
    exact ctx_strict_H_false_of_const_order_sign ctx H hH hd hne hKern K f hOpp hCompare
      1 (Or.inl rfl) hAllPos

/-! ## Section 2: Site-Reduced Order-Contrast Spans & Arbitrary-Word Commutant-Capture Exclusions -/

/-- Site-A conditional slice of a two-qubit matter operator `ω`: `(a₁, a₂) ↦ ω (a₁, b₁) (a₂, b₂)`. -/
def siteASlice (ω : Matter) (b₁ b₂ : Qubit) : QMat :=
  fun a₁ a₂ => ω (a₁, b₁) (a₂, b₂)

/-- Site-B conditional slice of a two-qubit matter operator `ω`: `(b₁, b₂) ↦ ω (a₁, b₁) (a₂, b₂)`. -/
def siteBSlice (ω : Matter) (a₁ a₂ : Qubit) : QMat :=
  fun b₁ b₂ => ω (a₁, b₁) (a₂, b₂)

/-- Traceless part of a `2 × 2` matrix: `M - (Tr(M)/2) I₂`. -/
def tracelessQ (M : QMat) : QMat :=
  M - ((2 : ℂ)⁻¹ * M.trace) • (1 : QMat)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem tracelessQ_trace (M : QMat) : (tracelessQ M).trace = 0 := by
  simp only [tracelessQ, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have hTr1 : (1 : QMat).trace = 2 := by simp [Matrix.trace]
  rw [hTr1]; ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem commute_tracelessQ_iff (R M : QMat) :
    Commute R (tracelessQ M) ↔ Commute R M := by
  change R * (M - ((2 : ℂ)⁻¹ * M.trace) • (1 : QMat)) =
      (M - ((2 : ℂ)⁻¹ * M.trace) • (1 : QMat)) * R ↔ R * M = M * R
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul]
  constructor
  · intro h; exact sub_left_inj.mp h
  · intro h; rw [h]

/-- Exact slice characterization of `siteACommutant ω`:
`R ∈ siteACommutant ω ↔ ∀ b₁ b₂, Commute R (tracelessQ (siteASlice ω b₁ b₂))`. -/
theorem mem_siteACommutant_iff_commute_traceless_slices (ω : Matter) (R : QMat) :
    R ∈ siteACommutant ω ↔ ∀ b₁ b₂ : Qubit, Commute R (tracelessQ (siteASlice ω b₁ b₂)) := by
  simp_rw [commute_tracelessQ_iff]
  change (R ⊗ₖ (1 : QMat)) * ω = ω * (R ⊗ₖ (1 : QMat)) ↔
    ∀ b₁ b₂ : Qubit, R * siteASlice ω b₁ b₂ = siteASlice ω b₁ b₂ * R
  constructor
  · intro h b₁ b₂
    ext a₁ a₂
    have hE := congrFun (congrFun h (a₁, b₁)) (a₂, b₂)
    have hL : ((R ⊗ₖ (1 : QMat)) * ω) (a₁, b₁) (a₂, b₂) = (R * siteASlice ω b₁ b₂) a₁ a₂ := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.mul_apply, siteASlice]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single b₁]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h0; exact (h0 (Finset.mem_univ b₁)).elim
    have hR : (ω * (R ⊗ₖ (1 : QMat))) (a₁, b₁) (a₂, b₂) = (siteASlice ω b₁ b₂ * R) a₁ a₂ := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.mul_apply, siteASlice]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single b₂]
      · simp
      · intro b _ hb; simp [hb]
      · intro h0; exact (h0 (Finset.mem_univ b₂)).elim
    rw [← hL, ← hR, hE]
  · intro h
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    have hL : ((R ⊗ₖ (1 : QMat)) * ω) (a₁, b₁) (a₂, b₂) = (R * siteASlice ω b₁ b₂) a₁ a₂ := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.mul_apply, siteASlice]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single b₁]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h0; exact (h0 (Finset.mem_univ b₁)).elim
    have hR : (ω * (R ⊗ₖ (1 : QMat))) (a₁, b₁) (a₂, b₂) = (siteASlice ω b₁ b₂ * R) a₁ a₂ := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.mul_apply, siteASlice]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single b₂]
      · simp
      · intro b _ hb; simp [hb]
      · intro h0; exact (h0 (Finset.mem_univ b₂)).elim
    rw [hL, hR, h b₁ b₂]

/-- Site-A reduced order-contrast span over ALL signed words `W ∈ ctx.G` and ALL native kernel
probes `X ∈ InQuantumShadowKernel ctx.ω.matrix ctx.T`. -/
def siteAContrastSpan (ctx : QuantumContext B) : Submodule ℂ QMat :=
  Submodule.span ℂ
    { Z : QMat | ∃ (W : Gate B), W ∈ ctx.G ∧
      ∃ (X : BusMat B), InQuantumShadowKernel ctx.ω.matrix ctx.T X ∧
        Z = partialTraceRight (orderResolvedReadout ctx W X 0) }

/-- Site-B reduced order-contrast span over ALL signed words `W ∈ ctx.G` and ALL native kernel
probes `X ∈ InQuantumShadowKernel ctx.ω.matrix ctx.T`. -/
def siteBContrastSpan (ctx : QuantumContext B) : Submodule ℂ QMat :=
  Submodule.span ℂ
    { Z : QMat | ∃ (W : Gate B), W ∈ ctx.G ∧
      ∃ (X : BusMat B), InQuantumShadowKernel ctx.ω.matrix ctx.T X ∧
        Z = partialTraceLeftQ (orderResolvedReadout ctx W X 0) }

private theorem pow_unitary_left (U : QMat) (hU : Uᴴ * U = 1) (s : ℕ) :
    (U ^ s)ᴴ * U ^ s = 1 := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U ^ n)ᴴ,
      ih, Matrix.one_mul, hU]

private theorem pow_unitary_right (U : QMat) (hU : U * Uᴴ = 1) (s : ℕ) :
    U ^ s * (U ^ s)ᴴ = 1 := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U ^ n),
      ih, Matrix.one_mul, hU]

private theorem kron_pow_eq (A B_m : QMat) (s : ℕ) :
    (A ⊗ₖ B_m) ^ s = (A ^ s) ⊗ₖ (B_m ^ s) := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, ← Matrix.mul_kronecker_mul]

/-- **UNIFORM SITE-A REDUCED CONTRAST COMMUTANT LAWS (Arbitrary `W ∈ ctx.G`, Arbitrary `s : ℕ`):**
Every `Z ∈ siteAContrastSpan ctx` is traceless AND commutes with BOTH positive-power
`(LA 1 ^ s)ᴴ * LA 0 ^ s` AND negative-power `LA 1 ^ s * (LA 0 ^ s)ᴴ` for ALL `s : ℕ`! -/
theorem siteAContrastSpan_laws (ctx : QuantumContext B) {Z : QMat}
    (hZ : Z ∈ siteAContrastSpan ctx) :
    Z.trace = 0 ∧
    (∀ s : ℕ, Commute ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s) Z) ∧
    (∀ s : ℕ, Commute (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ) Z) := by
  let S : Submodule ℂ QMat :=
    { carrier := { Z : QMat | Z.trace = 0 ∧
        (∀ s : ℕ, Commute ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s) Z) ∧
        (∀ s : ℕ, Commute (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ) Z) }
      zero_mem' := ⟨by simp, fun _ => by simp [Commute, SemiconjBy], fun _ => by simp [Commute, SemiconjBy]⟩
      add_mem' := fun h1 h2 => ⟨by rw [Matrix.trace_add, h1.1, h2.1, add_zero],
        fun s => (h1.2.1 s).add_right (h2.2.1 s), fun s => (h1.2.2 s).add_right (h2.2.2 s)⟩
      smul_mem' := fun c _ h => ⟨by rw [Matrix.trace_smul, h.1, smul_zero],
        fun s => (h.2.1 s).smul_right c, fun s => (h.2.2 s).smul_right c⟩ }
  suffices hLe : siteAContrastSpan ctx ≤ S from hLe hZ
  apply Submodule.span_le.mpr
  rintro _ ⟨W, hW, X, hX, rfl⟩
  have hLaws := ctx_orderResolvedReadout_laws ctx W hW X hX
  let F0 := orderResolvedReadout ctx W X 0
  refine ⟨?_, fun s => ?_, fun s => ?_⟩
  · have hTr : (partialTraceRight F0).trace = F0.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, partialTraceRight, Fintype.sum_prod_type]
    exact hTr.trans hLaws.2.1
  · have hPow := hLaws.2.2.1 s
    have hPT := congrArg partialTraceRight hPow
    have hC0 : (ctx.LA 0 ⊗ₖ ctx.LB 0) ^ s = (ctx.LA 0 ^ s) ⊗ₖ (ctx.LB 0 ^ s) := kron_pow_eq _ _ s
    have hC1 : (ctx.LA 1 ⊗ₖ ctx.LB 1) ^ s = (ctx.LA 1 ^ s) ⊗ₖ (ctx.LB 1 ^ s) := kron_pow_eq _ _ s
    have hC0h : ((ctx.LA 0 ⊗ₖ ctx.LB 0)ᴴ) ^ s = ((ctx.LA 0 ^ s) ⊗ₖ (ctx.LB 0 ^ s))ᴴ := by
      rw [← Matrix.conjTranspose_pow, hC0]
    have hC1h : ((ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ) ^ s = ((ctx.LA 1 ^ s) ⊗ₖ (ctx.LB 1 ^ s))ᴴ := by
      rw [← Matrix.conjTranspose_pow, hC1]
    rw [hC0, hC1, hC0h, hC1h,
      partialTraceB_kron_conj _ _ (pow_unitary_left _ (ctx.hLB_unit 0).1 s) F0,
      partialTraceB_kron_conj _ _ (pow_unitary_left _ (ctx.hLB_unit 1).1 s) F0] at hPT
    change ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s) * partialTraceRight F0 =
      partialTraceRight F0 * ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s)
    calc
      ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s) * partialTraceRight F0
          = (ctx.LA 1 ^ s)ᴴ * (ctx.LA 0 ^ s * partialTraceRight F0 * ((ctx.LA 0 ^ s)ᴴ * ctx.LA 0 ^ s)) := by
            rw [pow_unitary_left _ (ctx.hLA_unit 0).1 s, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (ctx.LA 1 ^ s)ᴴ * (ctx.LA 0 ^ s * partialTraceRight F0 * (ctx.LA 0 ^ s)ᴴ) * ctx.LA 0 ^ s := by
            simp only [Matrix.mul_assoc]
      _ = (ctx.LA 1 ^ s)ᴴ * (ctx.LA 1 ^ s * partialTraceRight F0 * (ctx.LA 1 ^ s)ᴴ) * ctx.LA 0 ^ s := by
            rw [hPT]
      _ = ((ctx.LA 1 ^ s)ᴴ * ctx.LA 1 ^ s) * partialTraceRight F0 * ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s) := by
            simp only [Matrix.mul_assoc]
      _ = partialTraceRight F0 * ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s) := by
            rw [pow_unitary_left _ (ctx.hLA_unit 1).1 s, Matrix.one_mul]
  · have hNeg := hLaws.2.2.2.2.1 s
    let C0 := ctx.LA 0 ⊗ₖ ctx.LB 0
    let C1 := ctx.LA 1 ⊗ₖ ctx.LB 1
    have hC0l : (C0 ^ s)ᴴ * C0 ^ s = 1 := by
      dsimp only [C0]
      rw [kron_pow_eq, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        pow_unitary_left _ (ctx.hLA_unit 0).1 s, pow_unitary_left _ (ctx.hLB_unit 0).1 s,
        Matrix.one_kronecker_one]
    have hC1l : (C1 ^ s)ᴴ * C1 ^ s = 1 := by
      dsimp only [C1]
      rw [kron_pow_eq, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        pow_unitary_left _ (ctx.hLA_unit 1).1 s, pow_unitary_left _ (ctx.hLB_unit 1).1 s,
        Matrix.one_kronecker_one]
    have hConjNeg : (C0 ^ s)ᴴ * F0 * C0 ^ s = (C1 ^ s)ᴴ * F0 * C1 ^ s := by
      have hEq : (C1 ^ s * (C0 ^ s)ᴴ) * F0 = F0 * (C1 ^ s * (C0 ^ s)ᴴ) := by
        simpa only [Matrix.conjTranspose_pow] using hNeg.eq
      calc
        (C0 ^ s)ᴴ * F0 * C0 ^ s
            = ((C1 ^ s)ᴴ * C1 ^ s) * (C0 ^ s)ᴴ * F0 * C0 ^ s := by rw [hC1l, Matrix.one_mul]
        _ = (C1 ^ s)ᴴ * ((C1 ^ s * (C0 ^ s)ᴴ) * F0) * C0 ^ s := by simp only [Matrix.mul_assoc]
        _ = (C1 ^ s)ᴴ * (F0 * (C1 ^ s * (C0 ^ s)ᴴ)) * C0 ^ s := by rw [hEq]
        _ = (C1 ^ s)ᴴ * F0 * C1 ^ s * ((C0 ^ s)ᴴ * C0 ^ s) := by simp only [Matrix.mul_assoc]
        _ = (C1 ^ s)ᴴ * F0 * C1 ^ s := by rw [hC0l, Matrix.mul_one]
    have hPT := congrArg partialTraceRight hConjNeg
    have hC0h : (C0 ^ s)ᴴ = (ctx.LA 0 ^ s)ᴴ ⊗ₖ (ctx.LB 0 ^ s)ᴴ := by
      dsimp only [C0]; rw [kron_pow_eq, Matrix.conjTranspose_kronecker]
    have hC1h : (C1 ^ s)ᴴ = (ctx.LA 1 ^ s)ᴴ ⊗ₖ (ctx.LB 1 ^ s)ᴴ := by
      dsimp only [C1]; rw [kron_pow_eq, Matrix.conjTranspose_kronecker]
    have hC0' : C0 ^ s = ((ctx.LA 0 ^ s)ᴴ ⊗ₖ (ctx.LB 0 ^ s)ᴴ)ᴴ := by
      rw [← hC0h, Matrix.conjTranspose_conjTranspose]
    have hC1' : C1 ^ s = ((ctx.LA 1 ^ s)ᴴ ⊗ₖ (ctx.LB 1 ^ s)ᴴ)ᴴ := by
      rw [← hC1h, Matrix.conjTranspose_conjTranspose]
    have hLB0h : ((ctx.LB 0 ^ s)ᴴ)ᴴ * (ctx.LB 0 ^ s)ᴴ = 1 := by
      rw [Matrix.conjTranspose_conjTranspose]; exact pow_unitary_right _ (ctx.hLB_unit 0).2 s
    have hLB1h : ((ctx.LB 1 ^ s)ᴴ)ᴴ * (ctx.LB 1 ^ s)ᴴ = 1 := by
      rw [Matrix.conjTranspose_conjTranspose]; exact pow_unitary_right _ (ctx.hLB_unit 1).2 s
    have hPT' : partialTraceRight (((ctx.LA 0 ^ s)ᴴ ⊗ₖ (ctx.LB 0 ^ s)ᴴ) * F0 *
        ((ctx.LA 0 ^ s)ᴴ ⊗ₖ (ctx.LB 0 ^ s)ᴴ)ᴴ) =
        partialTraceRight (((ctx.LA 1 ^ s)ᴴ ⊗ₖ (ctx.LB 1 ^ s)ᴴ) * F0 *
        ((ctx.LA 1 ^ s)ᴴ ⊗ₖ (ctx.LB 1 ^ s)ᴴ)ᴴ) := by
      simpa only [← hC0h, ← hC1h, ← hC0', ← hC1', Matrix.conjTranspose_conjTranspose] using hPT
    rw [partialTraceB_kron_conj _ _ hLB0h F0, partialTraceB_kron_conj _ _ hLB1h F0] at hPT'
    simp only [Matrix.conjTranspose_conjTranspose] at hPT'
    change (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ) * partialTraceRight F0 =
      partialTraceRight F0 * (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ)
    calc
      (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ) * partialTraceRight F0
          = ctx.LA 1 ^ s * ((ctx.LA 0 ^ s)ᴴ * partialTraceRight F0 * (ctx.LA 0 ^ s * (ctx.LA 0 ^ s)ᴴ)) := by
            rw [pow_unitary_right _ (ctx.hLA_unit 0).2 s, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ctx.LA 1 ^ s * ((ctx.LA 0 ^ s)ᴴ * partialTraceRight F0 * ctx.LA 0 ^ s) * (ctx.LA 0 ^ s)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = ctx.LA 1 ^ s * ((ctx.LA 1 ^ s)ᴴ * partialTraceRight F0 * ctx.LA 1 ^ s) * (ctx.LA 0 ^ s)ᴴ := by
            rw [hPT']
      _ = (ctx.LA 1 ^ s * (ctx.LA 1 ^ s)ᴴ) * partialTraceRight F0 * (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = partialTraceRight F0 * (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ) := by
            rw [pow_unitary_right _ (ctx.hLA_unit 1).2 s, Matrix.one_mul]

/-- **1-DIMENSIONAL TRACELESS COMMUTANT LAW FOR ANY NON-SCALAR UNITARY `N ∈ U(2)`:** -/
theorem traceless_commutant_finrank_le_one (N : QMat)
    (hNl : Nᴴ * N = 1) (hNr : N * Nᴴ = 1) (hNS : ∀ c : ℂ, N ≠ c • (1 : QMat)) :
    Module.finrank ℂ
      ({ carrier := { Z : QMat | Z.trace = 0 ∧ Commute N Z }
         zero_mem' := ⟨by simp, by simp [Commute, SemiconjBy]⟩
         add_mem' := fun h1 h2 => ⟨by rw [Matrix.trace_add, h1.1, h2.1, add_zero],
           h1.2.add_right h2.2⟩
         smul_mem' := fun c _ h => ⟨by rw [Matrix.trace_smul, h.1, smul_zero],
           h.2.smul_right c⟩ } : Submodule ℂ QMat) ≤ 1 := by
  obtain ⟨U, d, hUl, hUr, hDiagN, hdne⟩ := unitary_nonscalar_diag N hNl hNr hNS
  let Z0 : QMat := U * Matrix.diagonal (fun i : Qubit => if i = 0 then (1 : ℂ) else -1) * Uᴴ
  let S : Submodule ℂ QMat :=
    { carrier := { Z : QMat | Z.trace = 0 ∧ Commute N Z }
      zero_mem' := ⟨by simp, by simp [Commute, SemiconjBy]⟩
      add_mem' := fun h1 h2 => ⟨by rw [Matrix.trace_add, h1.1, h2.1, add_zero],
        h1.2.add_right h2.2⟩
      smul_mem' := fun c _ h => ⟨by rw [Matrix.trace_smul, h.1, smul_zero],
        h.2.smul_right c⟩ }
  have hLe : S ≤ Submodule.span ℂ {Z0} := by
    intro Z hZ
    have hCommU : (Uᴴ * Z * U) * Matrix.diagonal d = Matrix.diagonal d * (Uᴴ * Z * U) := by
      rw [← hDiagN]
      calc (Uᴴ * Z * U) * (Uᴴ * N * U)
          = Uᴴ * Z * (U * Uᴴ) * N * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (Z * N) * U := by rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Uᴴ * (N * Z) * U := by rw [hZ.2.eq]
        _ = Uᴴ * N * (U * Uᴴ) * Z * U := by rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Uᴴ * N * U) * (Uᴴ * Z * U) := by simp only [Matrix.mul_assoc]
    have hDiagZ : Uᴴ * Z * U = Matrix.diagonal (fun i => (Uᴴ * Z * U) i i) :=
      commute_diag_distinct_forces_diag d hdne (Uᴴ * Z * U) hCommU
    have hTrU : (Uᴴ * Z * U).trace = 0 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUr, Matrix.one_mul, hZ.1]
    have hSum0 : (Uᴴ * Z * U) 0 0 + (Uᴴ * Z * U) 1 1 = 0 := by
      simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hTrU
    have h11 : (Uᴴ * Z * U) 1 1 = -((Uᴴ * Z * U) 0 0) := eq_neg_of_add_eq_zero_right hSum0
    let c0 : ℂ := (Uᴴ * Z * U) 0 0
    have hZeq : Z = c0 • Z0 := by
      have hMat : Matrix.diagonal (fun i => (Uᴴ * Z * U) i i) =
          c0 • Matrix.diagonal (fun i : Qubit => if i = 0 then (1 : ℂ) else -1) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [c0, h11]
      calc
        Z = (U * Uᴴ) * Z * (U * Uᴴ) := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᴴ * Z * U) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (c0 • Matrix.diagonal (fun i : Qubit => if i = 0 then (1 : ℂ) else -1)) * Uᴴ := by
            rw [hDiagZ, hMat]
        _ = c0 • Z0 := by
            simp only [Z0, Matrix.mul_smul, Matrix.smul_mul]
    rw [hZeq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton Z0))
  have hSpan1 : Module.finrank ℂ (Submodule.span ℂ ({Z0} : Set QMat)) ≤ 1 := by
    have h := finrank_span_le_card (R := ℂ) ({Z0} : Set QMat)
    simpa using h
  exact (Submodule.finrank_mono hLe).trans hSpan1

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem nonscalar_of_trace_zero_ne_zero (Z : QMat) (hTr : Z.trace = 0) (hne : Z ≠ 0) :
    ∀ c : ℂ, Z ≠ c • (1 : QMat) := by
  intro c hc
  have hT := congrArg Matrix.trace hc
  rw [hTr, Matrix.trace_smul, smul_eq_mul] at hT
  have hTr1 : (1 : QMat).trace = 2 := by simp [Matrix.trace]
  rw [hTr1] at hT
  have hc0 : c = 0 := (mul_eq_zero.mp hT.symm).resolve_right (by norm_num)
  rw [hc0, zero_smul] at hc
  exact hne hc

private theorem relativeClockA_unitary_nonscalar (ctx : QuantumContext B) :
    (relativeClockA ctx)ᴴ * relativeClockA ctx = 1 ∧
    relativeClockA ctx * (relativeClockA ctx)ᴴ = 1 ∧
    ∀ c : ℂ, relativeClockA ctx ≠ c • (1 : QMat) := by
  refine ⟨?_, ?_, ?_⟩
  · calc (relativeClockA ctx)ᴴ * relativeClockA ctx
        = (ctx.LA 0)ᴴ * (ctx.LA 1 * (ctx.LA 1)ᴴ) * ctx.LA 0 := by
          simp only [relativeClockA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = 1 := by rw [(ctx.hLA_unit 1).2, Matrix.mul_one, (ctx.hLA_unit 0).1]
  · calc relativeClockA ctx * (relativeClockA ctx)ᴴ
        = (ctx.LA 1)ᴴ * (ctx.LA 0 * (ctx.LA 0)ᴴ) * ctx.LA 1 := by
          simp only [relativeClockA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = 1 := by rw [(ctx.hLA_unit 0).2, Matrix.mul_one, (ctx.hLA_unit 1).1]
  · intro c hc
    apply ctx.hTO_not_prop.1 c
    calc ctx.LA 0 = (ctx.LA 1 * (ctx.LA 1)ᴴ) * ctx.LA 0 := by rw [(ctx.hLA_unit 1).2, Matrix.one_mul]
      _ = ctx.LA 1 * relativeClockA ctx := by simp only [relativeClockA, Matrix.mul_assoc]
      _ = c • ctx.LA 1 := by rw [hc, Matrix.mul_smul, Matrix.mul_one]

/-- **G1-SLICE (SITE A): Contrast Span Captures All Traceless Conditional Slices of `ω` → `False`!**
Direct Lean mechanization of Codex Blueprint #2 for arbitrary `W ∈ ctx.G`, arbitrary `ω`, arbitrary `B`. -/
theorem ctx_strict_false_of_siteA_contrast_captures_slices (ctx : QuantumContext B)
    (hCapture : ∀ b₁ b₂ : Qubit, tracelessQ (siteASlice ctx.ω.matrix b₁ b₂) ∈ siteAContrastSpan ctx) :
    False := by
  have hCommω : relativeClockA ctx ∈ siteACommutant ctx.ω.matrix := by
    rw [mem_siteACommutant_iff_commute_traceless_slices]
    intro b₁ b₂
    have h1 := (siteAContrastSpan_laws ctx (hCapture b₁ b₂)).2.1 1
    simpa only [pow_one, relativeClockA] using h1
  exact ctx_false_of_relativeClock_commutant_A ctx (relativeClockA ctx)
    (relativeClockA_unitary_nonscalar ctx).2.2 rfl hCommω

/-- **G1-DIM2 (SITE A): Two Linearly Independent Site-A Contrasts (`finrank ≥ 2`) → `False`!** -/
theorem ctx_strict_false_of_siteA_contrast_finrank_ge_two (ctx : QuantumContext B)
    (hDim : 2 ≤ Module.finrank ℂ (siteAContrastSpan ctx)) :
    False := by
  obtain ⟨hNl, hNr, hNS⟩ := relativeClockA_unitary_nonscalar ctx
  let S : Submodule ℂ QMat :=
    { carrier := { Z : QMat | Z.trace = 0 ∧ Commute (relativeClockA ctx) Z }
      zero_mem' := ⟨by simp, by simp [Commute, SemiconjBy]⟩
      add_mem' := fun h1 h2 => ⟨by rw [Matrix.trace_add, h1.1, h2.1, add_zero],
        h1.2.add_right h2.2⟩
      smul_mem' := fun c _ h => ⟨by rw [Matrix.trace_smul, h.1, smul_zero],
        h.2.smul_right c⟩ }
  have hLe : siteAContrastSpan ctx ≤ S := by
    intro Z hZ
    have hL := siteAContrastSpan_laws ctx hZ
    exact ⟨hL.1, by simpa only [pow_one, relativeClockA] using hL.2.1 1⟩
  have hBound : Module.finrank ℂ (siteAContrastSpan ctx) ≤ 1 :=
    (Submodule.finrank_mono hLe).trans (traceless_commutant_finrank_le_one _ hNl hNr hNS)
  omega

/-- **G1-COMMUTANT (SITE A): Any Nonzero Site-A Contrast in `siteACommutant ω` → `False`!**
Generalizes frozen Subfamily D from `Z_A`-diagonal `T` to ARBITRARY `W ∈ ctx.G` and ARBITRARY `ω`! -/
theorem ctx_strict_false_of_siteA_contrast_nonzero_commutant (ctx : QuantumContext B)
    (Z : QMat) (hZ : Z ∈ siteAContrastSpan ctx) (hne : Z ≠ 0)
    (hCommω : Z ∈ siteACommutant ctx.ω.matrix) :
    False := by
  have hL := siteAContrastSpan_laws ctx hZ
  have hCommR : Z * relativeClockA ctx = relativeClockA ctx * Z := by
    have h1 := hL.2.1 1
    simpa only [pow_one, relativeClockA] using h1.eq.symm
  exact ctx_false_of_relativeClock_commutant_A ctx Z
    (nonscalar_of_trace_zero_ne_zero Z hL.1 hne) hCommR hCommω

/-- **G1-NONCOMM-CLOCK-POWER (SITE A): Any Nonzero Site-A Contrast Under Non-Commuting Clock Powers → `False`!**
Whenever `relativeClockA ctx` fails to commute with some positive/negative power `(LA 1 ^ s)ᴴ * LA 0 ^ s`
or `LA 1 ^ s * (LA 0 ^ s)ᴴ` (e.g. non-involution non-commuting clocks!), ANY nonzero `Z ∈ siteAContrastSpan ctx`
immediately gives `False`! -/
theorem ctx_strict_false_of_siteA_contrast_noncomm_clockPower (ctx : QuantumContext B)
    (Z : QMat) (hZ : Z ∈ siteAContrastSpan ctx) (hne : Z ≠ 0)
    (s : ℕ)
    (hNC : ¬ Commute (relativeClockA ctx) ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s) ∨
           ¬ Commute (relativeClockA ctx) (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ)) :
    False := by
  obtain ⟨hNl, hNr, hNS⟩ := relativeClockA_unitary_nonscalar ctx
  obtain ⟨U, d, hUl, hUr, hDiagN, hdne⟩ := unitary_nonscalar_diag (relativeClockA ctx) hNl hNr hNS
  have hL := siteAContrastSpan_laws ctx hZ
  have hCommN : Commute (relativeClockA ctx) Z := by
    simpa only [pow_one, relativeClockA] using hL.2.1 1
  have hCommZU : (Uᴴ * Z * U) * Matrix.diagonal d = Matrix.diagonal d * (Uᴴ * Z * U) := by
    rw [← hDiagN]
    calc (Uᴴ * Z * U) * (Uᴴ * relativeClockA ctx * U)
        = Uᴴ * Z * (U * Uᴴ) * relativeClockA ctx * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (Z * relativeClockA ctx) * U := by rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (relativeClockA ctx * Z) * U := by rw [hCommN.eq]
      _ = Uᴴ * relativeClockA ctx * (U * Uᴴ) * Z * U := by rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ * relativeClockA ctx * U) * (Uᴴ * Z * U) := by simp only [Matrix.mul_assoc]
  have hDiagZ : Uᴴ * Z * U = Matrix.diagonal (fun i => (Uᴴ * Z * U) i i) :=
    commute_diag_distinct_forces_diag d hdne (Uᴴ * Z * U) hCommZU
  have hTrU : (Uᴴ * Z * U).trace = 0 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUr, Matrix.one_mul, hL.1]
  have hSum0 : (Uᴴ * Z * U) 0 0 + (Uᴴ * Z * U) 1 1 = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hTrU
  have h11 : (Uᴴ * Z * U) 1 1 = -((Uᴴ * Z * U) 0 0) := eq_neg_of_add_eq_zero_right hSum0
  have h00ne : (Uᴴ * Z * U) 0 0 ≠ 0 := by
    intro h0
    apply hne
    have hZ0 : Uᴴ * Z * U = 0 := by
      rw [hDiagZ]; ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h11]
    calc Z = (U * Uᴴ) * Z * (U * Uᴴ) := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * Z * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hZ0, Matrix.mul_zero, Matrix.zero_mul]
  have hZD_ne : (Uᴴ * Z * U) 0 0 ≠ (Uᴴ * Z * U) 1 1 := by
    rw [h11]; intro hEq
    have h2 : (2 : ℂ) * (Uᴴ * Z * U) 0 0 = 0 := by linear_combination hEq
    exact h00ne ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  have hTransfer (M : QMat) (hCM : Commute M Z) : Commute (relativeClockA ctx) M := by
    have hCMU : (Uᴴ * M * U) * Matrix.diagonal (fun i => (Uᴴ * Z * U) i i) =
        Matrix.diagonal (fun i => (Uᴴ * Z * U) i i) * (Uᴴ * M * U) := by
      rw [← hDiagZ]
      calc (Uᴴ * M * U) * (Uᴴ * Z * U)
          = Uᴴ * M * (U * Uᴴ) * Z * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (M * Z) * U := by rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Uᴴ * (Z * M) * U := by rw [hCM.eq]
        _ = Uᴴ * Z * (U * Uᴴ) * M * U := by rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Uᴴ * Z * U) * (Uᴴ * M * U) := by simp only [Matrix.mul_assoc]
    let dm : Qubit → ℂ := fun i => (Uᴴ * M * U) i i
    have hDiagM : Uᴴ * M * U = Matrix.diagonal dm :=
      commute_diag_distinct_forces_diag _ hZD_ne (Uᴴ * M * U) hCMU
    change relativeClockA ctx * M = M * relativeClockA ctx
    have hDiagComm : Matrix.diagonal d * Matrix.diagonal dm =
        Matrix.diagonal dm * Matrix.diagonal d := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; exact mul_comm _ _
    have hRecA : relativeClockA ctx = U * Matrix.diagonal d * Uᴴ := by
      calc relativeClockA ctx = (U * Uᴴ) * relativeClockA ctx * (U * Uᴴ) := by
              rw [hUr, Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᴴ * relativeClockA ctx * U) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal d * Uᴴ := by rw [hDiagN]
    have hRecM : M = U * Matrix.diagonal dm * Uᴴ := by
      calc M = (U * Uᴴ) * M * (U * Uᴴ) := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᴴ * M * U) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal dm * Uᴴ := by rw [hDiagM]
    rw [hRecA, hRecM]
    calc
      (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal dm * Uᴴ)
          = U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal dm * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal dm) * Uᴴ := by
            rw [hUl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dm * Matrix.diagonal d) * Uᴴ := by rw [hDiagComm]
      _ = U * Matrix.diagonal dm * (Uᴴ * U) * Matrix.diagonal d * Uᴴ := by
            rw [hUl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U * Matrix.diagonal dm * Uᴴ) * (U * Matrix.diagonal d * Uᴴ) := by simp only [Matrix.mul_assoc]
  rcases hNC with h1 | h2
  · exact h1 (hTransfer _ (hL.2.1 s))
  · exact h2 (hTransfer _ (hL.2.2 s))

/-- Exact bridge relating `siteBContrastSpan ctx` to `siteAContrastSpan ctx.swap`. -/
theorem siteBContrastSpan_eq_swap (ctx : QuantumContext B) :
    siteBContrastSpan ctx = siteAContrastSpan ctx.swap := by
  have hSwapInv (W : Gate B) : swapWholeMatrix (swapWholeMatrix W) = W := by
    ext ⟨⟨a, b⟩, l⟩ ⟨⟨c, d⟩, m⟩; rfl
  have hSwapRead (W : Gate B) (X : BusMat B) :
      partialTraceLeftQ (orderResolvedReadout ctx W X 0) =
        partialTraceRight (orderResolvedReadout ctx.swap (swapWholeMatrix W) X 0) := by
    ext b₁ b₂
    simp only [partialTraceLeftQ, partialTraceRight, orderResolvedReadout, Matrix.sum_apply,
      matterBlock, Matrix.submatrix_apply]
    refine Finset.sum_congr rfl fun (a : Qubit) _ => Finset.sum_congr rfl fun (r : Label B) _ => ?_
    have hEq : swapWholeMatrix (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) =
        swapWholeMatrix W * (swapPathMatrix ctx.ω.matrix ⊗ₖ X) * (swapWholeMatrix W)ᴴ := by
      have hMul (A C : Gate B) :
          swapWholeMatrix (A * C) = swapWholeMatrix A * swapWholeMatrix C := by
        simpa only [swapWholeMatrix] using
          (Matrix.submatrix_mul_equiv A C (swapWholeEquiv (Label B))
            (swapWholeEquiv (Label B)) (swapWholeEquiv (Label B))).symm
      have hAdj : swapWholeMatrix Wᴴ = (swapWholeMatrix W)ᴴ := by
        ext x y; simp [swapWholeMatrix, Matrix.conjTranspose_apply]
      have hKron : swapWholeMatrix (ctx.ω.matrix ⊗ₖ X) = swapPathMatrix ctx.ω.matrix ⊗ₖ X := by
        ext ⟨⟨x1, x2⟩, l1⟩ ⟨⟨y1, y2⟩, l2⟩
        simp [swapWholeMatrix, swapWholeEquiv, swapPathMatrix, Matrix.kroneckerMap_apply]
      rw [hMul, hMul, hAdj, hKron]
    have hEntry := congrFun (congrFun hEq ((b₁, a), r)) ((b₂, a), r)
    simpa [swapWholeMatrix, swapWholeEquiv] using hEntry
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨W, hW, X, hX, rfl⟩
    rw [hSwapRead W X]
    have hMemSwap : swapWholeMatrix W ∈ ctx.swap.G := by
      change swapWholeMatrix (swapWholeMatrix W) ∈ ctx.G
      rwa [hSwapInv W]
    exact Submodule.subset_span ⟨swapWholeMatrix W, hMemSwap, X,
      (inQuantumShadowKernel_swap_iff ctx X).mpr hX, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨W', hW', X, hX, rfl⟩
    have hW : swapWholeMatrix W' ∈ ctx.G := hW'
    have hRead := hSwapRead (swapWholeMatrix W') X
    rw [hSwapInv W'] at hRead
    rw [← hRead]
    exact Submodule.subset_span ⟨swapWholeMatrix W', hW, X,
      (inQuantumShadowKernel_swap_iff ctx X).mp hX, rfl⟩

/-- **G1-SLICE (SITE B):** Site-B mirror via `ctx.swap`. -/
theorem ctx_strict_false_of_siteB_contrast_captures_slices (ctx : QuantumContext B)
    (hCapture : ∀ a₁ a₂ : Qubit, tracelessQ (siteBSlice ctx.ω.matrix a₁ a₂) ∈ siteBContrastSpan ctx) :
    False := by
  apply ctx_strict_false_of_siteA_contrast_captures_slices ctx.swap
  intro a₁ a₂
  rw [← siteBContrastSpan_eq_swap ctx]
  exact hCapture a₁ a₂

/-- **G1-DIM2 (SITE B):** Site-B mirror via `ctx.swap`. -/
theorem ctx_strict_false_of_siteB_contrast_finrank_ge_two (ctx : QuantumContext B)
    (hDim : 2 ≤ Module.finrank ℂ (siteBContrastSpan ctx)) :
    False := by
  rw [siteBContrastSpan_eq_swap ctx] at hDim
  exact ctx_strict_false_of_siteA_contrast_finrank_ge_two ctx.swap hDim

/-- **G1-COMMUTANT (SITE B):** Site-B mirror via `ctx.swap`. -/
theorem ctx_strict_false_of_siteB_contrast_nonzero_commutant (ctx : QuantumContext B)
    (Z : QMat) (hZ : Z ∈ siteBContrastSpan ctx) (hne : Z ≠ 0)
    (hCommω : Z ∈ siteBCommutant ctx.ω.matrix) :
    False := by
  rw [siteBContrastSpan_eq_swap ctx] at hZ
  apply ctx_strict_false_of_siteA_contrast_nonzero_commutant ctx.swap Z hZ hne
  change (Z ⊗ₖ (1 : QMat)) * swapPathMatrix ctx.ω.matrix =
    swapPathMatrix ctx.ω.matrix * (Z ⊗ₖ (1 : QMat))
  have hMul (A C : Matter) : swapPathMatrix (A * C) = swapPathMatrix A * swapPathMatrix C := by
    simpa only [swapPathMatrix] using
      (Matrix.submatrix_mul_equiv A C (Equiv.prodComm Qubit Qubit)
        (Equiv.prodComm Qubit Qubit) (Equiv.prodComm Qubit Qubit)).symm
  have h := congrArg swapPathMatrix hCommω
  simpa only [hMul, swapPathMatrix_kronecker] using h

/-- **G1-NONCOMM-CLOCK-POWER (SITE B):** Site-B mirror via `ctx.swap`. -/
theorem ctx_strict_false_of_siteB_contrast_noncomm_clockPower (ctx : QuantumContext B)
    (Z : QMat) (hZ : Z ∈ siteBContrastSpan ctx) (hne : Z ≠ 0)
    (s : ℕ)
    (hNC : ¬ Commute (relativeClockB ctx) ((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s) ∨
           ¬ Commute (relativeClockB ctx) (ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ)) :
    False := by
  rw [siteBContrastSpan_eq_swap ctx] at hZ
  exact ctx_strict_false_of_siteA_contrast_noncomm_clockPower ctx.swap Z hZ hne s hNC

/-! ## Section 3: Actual-Density Shifted Quadratic Form, One-Sided Majorant Return & Unified Export -/

/-- Shifted diagonal quadratic coefficient `a_i(v) = Re(vᴴ (Φ_T(E_{ii})^{Γ_B} + (11/1000) I₄) v)`. -/
def diagQuadCoeff (ctx : QuantumContext B) (i : Label B) (v : Path → ℂ) : ℝ :=
  (star v ⬝ᵥ ((Classification.partialTranspose (terminalMatter ctx (Matrix.single i i (1 : ℂ))) +
    ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)) *ᵥ v)).re

/-- Normalized phase quadratic coefficient `c(v) = Re(vᴴ Φ_T(H)^{Γ_B} v / tr(H²))`. -/
def phaseQuadCoeff (ctx : QuantumContext B) (H : BusMat B) (v : Path → ℂ) : ℝ :=
  ((star v ⬝ᵥ (Classification.partialTranspose (terminalMatter ctx H) *ᵥ v)) / trHSq H).re

private theorem hermitian_quad_im_zero {ι : Type*} [Fintype ι]
    (M : CMatrix ι ι) (hM : M.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ (M *ᵥ v)).im = 0 := by
  have hConj : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ v) := by
    change (starRingEnd ℂ) (∑ i : ι, (starRingEnd ℂ) (v i) * (∑ j : ι, M i j * v j)) =
      ∑ i : ι, (starRingEnd ℂ) (v i) * (∑ j : ι, M i j * v j)
    rw [map_sum]
    simp_rw [map_mul, map_sum, map_mul,
      show ∀ z : ℂ, (starRingEnd ℂ) ((starRingEnd ℂ) z) = z from fun z => star_star z,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hMji : (starRingEnd ℂ) (M j i) = M i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.eq i) j
    rw [hMji]; ring
  have hIm := congrArg Complex.im hConj
  simp only [Complex.star_def, Complex.conj_im] at hIm
  linarith

private theorem terminalMatter_isHermitian_of_isHermitian (ctx : QuantumContext B)
    (X : BusMat B) (hX : X.IsHermitian) :
    (terminalMatter ctx X).IsHermitian := by
  rw [Matrix.IsHermitian]
  have hK : (ctx.ω.matrix ⊗ₖ X)ᴴ = ctx.ω.matrix ⊗ₖ X := by
    rw [Matrix.conjTranspose_kronecker, ctx.ω.positive.isHermitian.eq, hX.eq]
  have hM : (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ)ᴴ = ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hK, Matrix.mul_assoc]
  ext p q
  simp only [Matrix.conjTranspose_apply, terminalMatter, partialTraceRight, Complex.star_def, map_sum]
  refine Finset.sum_congr rfl fun (r : Label B) _ => ?_
  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM (p, r)) (q, r)

/-- **EXACT ACTUAL-DENSITY SHIFTED QUADRATIC FORM IDENTITY:**
`Re(vᴴ (Φ_T(ρ)^{Γ_B} + (11/1000) I₄) v) = ∑_i (ρ_{ii}).re * a_i(v) + (H * ρ).trace.re * c(v)`. -/
theorem actual_density_quadForm_eq (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (ρ : Density (Label B)) (v : Path → ℂ) :
    (star v ⬝ᵥ (phaseDetMatrix ctx H (diagVec ρ.matrix) (phaseCoord H ρ.matrix) (11 / 1000) *ᵥ v)).re =
      (∑ i : Label B, (ρ.matrix i i).re * diagQuadCoeff ctx i v) +
        (phaseCoord H ρ.matrix).re * phaseQuadCoeff ctx H v := by
  have hSumOne : ∑ i : Label B, ((ρ.matrix i i).re : ℂ) = 1 := by
    have hTr := ρ.trace_one
    rw [Matrix.trace] at hTr
    have hEq : ∑ i : Label B, ((ρ.matrix i i).re : ℂ) = ∑ i : Label B, ρ.matrix i i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      apply Complex.ext
      · simp
      · simpa using (posSemidef_diag_nonneg ρ.matrix ρ.positive i).2.symm
    simpa [Matrix.diag_apply] using hEq.trans hTr
  have hDiagRe (i : Label B) : diagVec ρ.matrix i = ((ρ.matrix i i).re : ℂ) := by
    apply Complex.ext
    · simp [diagVec]
    · simpa [diagVec] using (posSemidef_diag_nonneg ρ.matrix ρ.positive i).2
  have hMat :
      phaseDetMatrix ctx H (diagVec ρ.matrix) (phaseCoord H ρ.matrix) (11 / 1000) =
        (∑ i : Label B, ((ρ.matrix i i).re : ℂ) •
          (Classification.partialTranspose (terminalMatter ctx (Matrix.single i i (1 : ℂ))) +
            ((11 / 1000 : ℝ) : ℂ) • (1 : Matter))) +
        (phaseCoord H ρ.matrix / trHSq H) •
          Classification.partialTranspose (terminalMatter ctx H) := by
    simp only [phaseDetMatrix, terminalMatter_diagonal_eq_sum, partialTranspose_sum_matter]
    simp_rw [partialTranspose_smul_matter, hDiagRe, smul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_smul, hSumOne, one_smul]
    abel
  have hQuadAdd (A C : Matter) :
      star v ⬝ᵥ ((A + C) *ᵥ v) = star v ⬝ᵥ (A *ᵥ v) + star v ⬝ᵥ (C *ᵥ v) := by
    rw [Matrix.add_mulVec, dotProduct_add]
  have hQuadSmul (c : ℂ) (A : Matter) :
      star v ⬝ᵥ ((c • A) *ᵥ v) = c * (star v ⬝ᵥ (A *ᵥ v)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hQuadSum (s : Finset (Label B)) (f : Label B → Matter) :
      star v ⬝ᵥ ((∑ i ∈ s, f i) *ᵥ v) = ∑ i ∈ s, star v ⬝ᵥ (f i *ᵥ v) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hQuadAdd, ih]
  rw [hMat, hQuadAdd, hQuadSum Finset.univ, hQuadSmul, Complex.add_re, Complex.re_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [hQuadSmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  · have hEqC : (phaseCoord H ρ.matrix / trHSq H) *
        (star v ⬝ᵥ (Classification.partialTranspose (terminalMatter ctx H) *ᵥ v)) =
        ((phaseCoord H ρ.matrix).re : ℂ) *
        ((star v ⬝ᵥ (Classification.partialTranspose (terminalMatter ctx H) *ᵥ v)) / trHSq H) := by
      conv_lhs => rw [phaseCoord_eq_ofReal_re H ρ.matrix hH ρ.positive.isHermitian]
      ring
    rw [hEqC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl

/-- **ACTUAL-DENSITY QUADRATIC FORM → SCALAR DETERMINANT RETURN (`0 ≤ phaseDetF`):**
If `0 ≤ ∑_i (ρ_{ii}).re * a_i(v) + (H * ρ).trace.re * c(v)` for every unit vector `v : Path → ℂ`,
then `0 ≤ (phaseDetF ctx H (diagVec ρ.matrix) (phaseCoord H ρ.matrix) (11 / 1000)).re`! -/
theorem phaseDetF_nonneg_of_actual_quadForm_nonneg (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Label B))
    (hQuadUnit : ∀ v : Path → ℂ, star v ⬝ᵥ v = 1 →
      0 ≤ (∑ i : Label B, (ρ.matrix i i).re * diagQuadCoeff ctx i v) +
        (phaseCoord H ρ.matrix).re * phaseQuadCoeff ctx H v) :
    0 ≤ (phaseDetF ctx H (diagVec ρ.matrix) (phaseCoord H ρ.matrix) (11 / 1000)).re := by
  rw [← terminalMatter_shifted_pt_posSemidef_iff_phaseDetF_nonneg ctx H hH hd hne hKern ρ,
    ← phaseDetMatrix_eq_shifted_partialTranspose ctx H hH hd hne hKern ρ.matrix (11 / 1000)]
  have hHerm : (phaseDetMatrix ctx H (diagVec ρ.matrix) (phaseCoord H ρ.matrix) (11 / 1000)).IsHermitian := by
    rw [phaseDetMatrix_eq_shifted_partialTranspose ctx H hH hd hne hKern ρ.matrix (11 / 1000)]
    have h1 := partialTranspose_isHermitian_matter _ (terminalMatter_positive ctx ρ.positive).isHermitian
    have h2 : (((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      simp
    exact h1.add h2
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun v => ?_⟩
  rw [Complex.le_def]
  refine ⟨?_, (hermitian_quad_im_zero _ hHerm v).symm⟩
  by_cases hv : v = 0
  · subst hv; simp only [star_zero, Matrix.mulVec_zero, dotProduct_zero, Complex.zero_re, le_refl]
  · have hNormSqPos : 0 < ∑ p : Path, Complex.normSq (v p) := by
      have hEx : ∃ p : Path, v p ≠ 0 := by
        by_contra hAll; push_neg at hAll; exact hv (funext hAll)
      obtain ⟨p₀, hp₀⟩ := hEx
      exact Finset.sum_pos' (fun p _ => Complex.normSq_nonneg (v p))
        ⟨p₀, Finset.mem_univ p₀, Complex.normSq_pos.mpr hp₀⟩
    let r : ℝ := Real.sqrt (∑ p : Path, Complex.normSq (v p))
    have hrPos : 0 < r := Real.sqrt_pos.mpr hNormSqPos
    let u : Path → ℂ := ((r⁻¹ : ℝ) : ℂ) • v
    have huUnit : star u ⬝ᵥ u = 1 := by
      have hTerm (p : Path) :
          (star u p) * (u p) =
            ((r⁻¹ * r⁻¹ : ℝ) : ℂ) * (Complex.normSq (v p) : ℂ) := by
        simp only [u, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
          Complex.star_def, Complex.conj_ofReal]
        have hN : (starRingEnd ℂ) (v p) * v p = (Complex.normSq (v p) : ℂ) := by
          rw [mul_comm, Complex.mul_conj]
        push_cast; linear_combination ((r⁻¹ : ℂ) * (r⁻¹ : ℂ)) * hN
      simp only [dotProduct]
      simp_rw [hTerm, ← Finset.mul_sum]
      have hSq : r * r = ∑ p : Path, Complex.normSq (v p) := Real.mul_self_sqrt hNormSqPos.le
      have hProd : (r⁻¹ * r⁻¹) * (∑ p : Path, Complex.normSq (v p)) = 1 := by
        rw [← hSq]; field_simp [hrPos.ne']
      exact_mod_cast hProd
    have hU_nn : 0 ≤ (star u ⬝ᵥ
        (phaseDetMatrix ctx H (diagVec ρ.matrix) (phaseCoord H ρ.matrix) (11 / 1000) *ᵥ u)).re := by
      rw [actual_density_quadForm_eq ctx H hH ρ u]
      exact hQuadUnit u huUnit
    have hScale : (star v ⬝ᵥ
        (phaseDetMatrix ctx H (diagVec ρ.matrix) (phaseCoord H ρ.matrix) (11 / 1000) *ᵥ v)).re =
        (r * r) * (star u ⬝ᵥ
          (phaseDetMatrix ctx H (diagVec ρ.matrix) (phaseCoord H ρ.matrix) (11 / 1000) *ᵥ u)).re := by
      have hv_eq : v = ((r : ℝ) : ℂ) • u := by
        ext p; simp only [u, Pi.smul_apply, smul_eq_mul]
        have hrr : ((r : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by
          exact_mod_cast mul_inv_cancel₀ hrPos.ne'
        rw [← mul_assoc, hrr, one_mul]
      conv_lhs => rw [hv_eq]
      have hEval : star (((r : ℝ) : ℂ) • u) ⬝ᵥ
          (phaseDetMatrix ctx H (diagVec ρ.matrix) (phaseCoord H ρ.matrix) (11 / 1000) *ᵥ
            (((r : ℝ) : ℂ) • u)) =
          ((r * r : ℝ) : ℂ) * (star u ⬝ᵥ
            (phaseDetMatrix ctx H (diagVec ρ.matrix) (phaseCoord H ρ.matrix) (11 / 1000) *ᵥ u)) := by
        rw [Matrix.mulVec_smul, dotProduct_smul, Pi.star_def]
        have hStar : star (((r : ℝ) : ℂ) • u) = ((r : ℝ) : ℂ) • star u := by
          ext p; simp [Pi.star_apply]
        rw [← Pi.star_def, hStar, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        push_cast; ring
      rw [hEval, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hScale]
    exact mul_nonneg (mul_nonneg hrPos.le hrPos.le) hU_nn

/-- **ONE-SIDED `v`-DEPENDENT DIAGONAL MAJORANT BUDGET → SCALAR DETERMINANT RETURN (Codex Blueprint #3):**
For every unit `v : Path → ℂ`, a one-sided real diagonal majorant `d : Label B → ℝ` satisfying
`(diag(d) + c(v) • H).PosSemidef` AND actual-`p`-weighted budget `0 ≤ ∑_i p_i (a_i(v) - d i)`
directly yields `0 ≤ phaseDetF(p, t, 11/1000)`! -/
theorem phaseDetF_nonneg_of_oneSided_diag_majorant (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Label B))
    (hMaj : ∀ v : Path → ℂ, star v ⬝ᵥ v = 1 →
      ∃ d : Label B → ℝ,
        (Matrix.diagonal (fun i => (d i : ℂ)) +
          ((phaseQuadCoeff ctx H v : ℝ) : ℂ) • H).PosSemidef ∧
        0 ≤ ∑ i : Label B, (ρ.matrix i i).re * (diagQuadCoeff ctx i v - d i)) :
    0 ≤ (phaseDetF ctx H (diagVec ρ.matrix) (phaseCoord H ρ.matrix) (11 / 1000)).re := by
  refine phaseDetF_nonneg_of_actual_quadForm_nonneg ctx H hH hd hne hKern ρ fun v hv => ?_
  obtain ⟨d, hPSD, hBudget⟩ := hMaj v hv
  have hTrNN := trace_mul_posSemidef_re_nonneg _ ρ.matrix hPSD ρ.positive
  have hTrD : (Matrix.diagonal (fun i => (d i : ℂ)) * ρ.matrix).trace.re =
      ∑ i : Label B, (ρ.matrix i i).re * d i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [ite_true, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, mul_comm]
    · intro j _ hji; simp [Ne.symm hji]
    · intro h0; exact (h0 (Finset.mem_univ i)).elim
  have hTrH : ((((phaseQuadCoeff ctx H v : ℝ) : ℂ) • H) * ρ.matrix).trace.re =
      (phaseCoord H ρ.matrix).re * phaseQuadCoeff ctx H v := by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
    rfl
  rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re, hTrD, hTrH] at hTrNN
  have hAdd :
      (∑ i : Label B, (ρ.matrix i i).re * (diagQuadCoeff ctx i v - d i)) +
      ((∑ i : Label B, (ρ.matrix i i).re * d i) + (phaseCoord H ρ.matrix).re * phaseQuadCoeff ctx H v) =
      (∑ i : Label B, (ρ.matrix i i).re * diagQuadCoeff ctx i v) +
        (phaseCoord H ρ.matrix).re * phaseQuadCoeff ctx H v := by
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- **BRIDGE INTO FROZEN CONSUMER (`NoCrossPhaseDet.lean:1596`):**
Discharges `0 ≤ (phaseDetF ctx H (diagVec ρ) (phaseCoord H ρ) (11 / 1000)).re` directly from
ANY of the comparison-graded exclusions (`|B| ≤ 2`, constant-`f`, connected order sector),
ANY of the 8 Site-A/Site-B arbitrary-word contrast-capture exclusions, OR the actual-density
shifted quadratic form / one-sided majorant inequality! -/
theorem phaseDetF_nonneg_of_graded_contrast_or_native_margin (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNoCross : ∀ i j : Label B, i.1 ≠ j.1 → H i j = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ρ : Density (Label B))
    (hExit :
      (3 ≤ Fintype.card B ∧ (∃ b₀ : B, f (0, b₀) = 1) ∧ (∃ b₁ : B, f (0, b₁) = -1)) →
      (∀ b₁ b₂ : Qubit, tracelessQ (siteASlice ctx.ω.matrix b₁ b₂) ∈ siteAContrastSpan ctx) ∨
      (∀ a₁ a₂ : Qubit, tracelessQ (siteBSlice ctx.ω.matrix a₁ a₂) ∈ siteBContrastSpan ctx) ∨
      2 ≤ Module.finrank ℂ (siteAContrastSpan ctx) ∨
      2 ≤ Module.finrank ℂ (siteBContrastSpan ctx) ∨
      (∃ Z ∈ siteAContrastSpan ctx, Z ≠ 0 ∧ Z ∈ siteACommutant ctx.ω.matrix) ∨
      (∃ Z ∈ siteBContrastSpan ctx, Z ≠ 0 ∧ Z ∈ siteBCommutant ctx.ω.matrix) ∨
      (∃ Z ∈ siteAContrastSpan ctx, Z ≠ 0 ∧
        ∃ s : ℕ, ¬ Commute (relativeClockA ctx) ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s) ∨
                 ¬ Commute (relativeClockA ctx) (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ)) ∨
      (∃ Z ∈ siteBContrastSpan ctx, Z ≠ 0 ∧
        ∃ s : ℕ, ¬ Commute (relativeClockB ctx) ((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s) ∨
                 ¬ Commute (relativeClockB ctx) (ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ)) ∨
      (∀ v : Path → ℂ, star v ⬝ᵥ v = 1 →
        0 ≤ (∑ i : Label B, (ρ.matrix i i).re * diagQuadCoeff ctx i v) +
          (phaseCoord H ρ.matrix).re * phaseQuadCoeff ctx H v)) :
    0 ≤ (phaseDetF ctx H (diagVec ρ.matrix) (phaseCoord H ρ.matrix) (11 / 1000)).re := by
  have hSplit := card_ge_three_and_both_signs_of_strict_H_nocross ctx H hH hd hne hKern hNoCross
    K f hf hOpp hK hComm hSq hCompare
  rcases hExit hSplit with hSlA | hSlB | hDimA | hDimB | ⟨Z, hZ, hneZ, hCA⟩ |
      ⟨Z, hZ, hneZ, hCB⟩ | ⟨Z, hZ, hneZ, s, hNCA⟩ | ⟨Z, hZ, hneZ, s, hNCB⟩ | hQuad
  · exact (ctx_strict_false_of_siteA_contrast_captures_slices ctx hSlA).elim
  · exact (ctx_strict_false_of_siteB_contrast_captures_slices ctx hSlB).elim
  · exact (ctx_strict_false_of_siteA_contrast_finrank_ge_two ctx hDimA).elim
  · exact (ctx_strict_false_of_siteB_contrast_finrank_ge_two ctx hDimB).elim
  · exact (ctx_strict_false_of_siteA_contrast_nonzero_commutant ctx Z hZ hneZ hCA).elim
  · exact (ctx_strict_false_of_siteB_contrast_nonzero_commutant ctx Z hZ hneZ hCB).elim
  · exact (ctx_strict_false_of_siteA_contrast_noncomm_clockPower ctx Z hZ hneZ s hNCA).elim
  · exact (ctx_strict_false_of_siteB_contrast_noncomm_clockPower ctx Z hZ hneZ s hNCB).elim
  · exact phaseDetF_nonneg_of_actual_quadForm_nonneg ctx H hH hd hne hKern ρ hQuad

/-- **PROPOSED HEADLINE EXPORT (`iggi_nocross_graded_contrast_or_native_margin`):**
Extracts the SAME layout `(rest, hrest, e, hOrder, ctx, primitiveLetters, wordLetters, temporalLetters)`
and the EXACT weighted reached comparison `(K, f, hf, hOpp, hK, hComm, hSq, hCompare)` on that
same layout, unconditionally closes ALL `|B| ≤ 2` and constant-order-sign / connected-sector
contexts (`False`), and discharges `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`
directly via `ctx_not_gie_of_phaseDetF_nonneg` (feeding directly into frozen `NoCrossPhaseDet`)
from EITHER any Site-A/Site-B graded-contrast capture exit OR the actual-density shifted quadratic
form `∑_i p_i a_i(v) + t c(v) ≥ 0` on the remaining `|B| ≥ 3` non-constant-`f` branch! -/
theorem iggi_nocross_graded_contrast_or_native_margin
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (primitiveLetters : Fin m.core.primitiveCount → LocalLetter (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        ctx.ω = m.point.matter →
        (∀ c : Fin m.core.primitiveCount,
          (primitiveLetters c).toMatrix ∈ ctx.G ∧ (primitiveLetters c).toMatrixᴴ ∈ ctx.G) →
        wordLetters = m.core.word.map primitiveLetters →
        temporalLetters = m.temporalWord.map primitiveLetters →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        ∀ (K : Matter) (f : Qubit × Fin rest → ℂ),
          (∀ i, f i = 1 ∨ f i = -1) →
          (∀ b, f (0, b) = -f (1, b)) →
          K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
          reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
            (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
          ∃ (H : BusMat (Fin rest)),
            H.IsHermitian ∧
            (∀ i, H i i = 0) ∧ H ≠ 0 ∧
            (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
              (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
            (∀ i j, i.1 ≠ j.1 → H i j = 0) ∧
            ((3 ≤ rest ∧ (∃ b₀ : Fin rest, f (0, b₀) = 1) ∧ (∃ b₁ : Fin rest, f (0, b₁) = -1)) →
              (∀ b₁ b₂ : Qubit, tracelessQ (siteASlice ctx.ω.matrix b₁ b₂) ∈ siteAContrastSpan ctx) ∨
              (∀ a₁ a₂ : Qubit, tracelessQ (siteBSlice ctx.ω.matrix a₁ a₂) ∈ siteBContrastSpan ctx) ∨
              2 ≤ Module.finrank ℂ (siteAContrastSpan ctx) ∨
              2 ≤ Module.finrank ℂ (siteBContrastSpan ctx) ∨
              (∃ Z ∈ siteAContrastSpan ctx, Z ≠ 0 ∧ Z ∈ siteACommutant ctx.ω.matrix) ∨
              (∃ Z ∈ siteBContrastSpan ctx, Z ≠ 0 ∧ Z ∈ siteBCommutant ctx.ω.matrix) ∨
              (∃ Z ∈ siteAContrastSpan ctx, Z ≠ 0 ∧
                ∃ s : ℕ, ¬ Commute (relativeClockA ctx) ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s) ∨
                         ¬ Commute (relativeClockA ctx) (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ)) ∨
              (∃ Z ∈ siteBContrastSpan ctx, Z ≠ 0 ∧
                ∃ s : ℕ, ¬ Commute (relativeClockB ctx) ((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s) ∨
                         ¬ Commute (relativeClockB ctx) (ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ)) ∨
              (∀ v : Path → ℂ, star v ⬝ᵥ v = 1 →
                0 ≤ (∑ i : Label (Fin rest),
                    ((m.point.mediator.reindex e).matrix i i).re * diagQuadCoeff ctx i v) +
                  (phaseCoord H (m.point.mediator.reindex e).matrix).re *
                    phaseQuadCoeff ctx H v))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, hOrder, ctx, primitiveLetters, wordLetters, temporalLetters,
    hω, _hSing, hPrim, hWmap, hTmap, _hWMem, _hTMem, hCirc, hTempCirc, hT, hOut⟩ :=
    quantum_model_to_context_full_alphabet_with_order kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨K, f, hf, hOpp, hK, hComm, hSq, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  obtain ⟨H, hH, hd, hne, hKern, hNoCross, hExit⟩ :=
    hBranch rest hrest e hOrder ctx primitiveLetters wordLetters temporalLetters
      hω hPrim hWmap hTmap hCirc hTempCirc hT K f hf hOpp hK hComm hSq hCompare
  have hF := phaseDetF_nonneg_of_graded_contrast_or_native_margin ctx H hH hd hne hKern hNoCross
    K f hf hOpp hK hComm hSq hCompare (m.point.mediator.reindex e)
    (fun hSplit => hExit ⟨by simpa [Fintype.card_fin] using hSplit.1, hSplit.2⟩)
  exact ctx_not_gie_of_phaseDetF_nonneg m ctx H hH hd hne hKern
    (m.point.mediator.reindex e) hOut.symm hF

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossGradedContrast
