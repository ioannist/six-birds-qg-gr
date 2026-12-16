import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossGradedContrast

/-!
# Full `4 × 4` Contrast Commutant, Non-Resonant Correlated Collapse, Cross-Order Clock
Annihilation, and Vanishing-Contrast Two-Sign Phase Elimination for `V2.V.ROWS.Q.2.IGGI_NOCROSS`

**Wave:** `WAVE-20261202B-IGGI-NOCROSS-VANISHING-CONTRAST-CLOSE-NEON`
**Leaf:** `V2.V.ROWS.Q.2.IGGI_NOCROSS` (`w = 8.0`)
**Route:** `ROUTE-IGGI-NOCROSS-GRADED-CONTRAST` (Round 2, strictly additive child of Module #183)

## Mathematical Architecture (Arbitrary Finite Nonempty `B`, Literal `11 / 1000`, Strictly Additive)

Directly addresses Codex's Round-1 review diagnosis on the genuinely open `|B| ≥ 3`,
non-constant-`f`, disconnected-order-sector IG/GI branch — specifically controlling what
survives Module #183's one-site `≤ 1D` contrast commutant bounds, INCLUDING when BOTH
reduced site contrasts vanish (`siteAContrastSpan = ⊥ ∧ siteBContrastSpan = ⊥`) and under
`≤ 1D` involution or resonant clocks:

1. **Section 1 — Full `4 × 4` Order-Contrast Span & Marginal–Correlation Orthogonal Splitting:**
   - Defines `fullContrastSpan ctx`, `corrPart F := F - (1/2)(Tr_B F ⊗ 1) - (1/2)(1 ⊗ Tr_A F)`,
     `corrContrastSpan ctx`, `signedClockPowPos ctx s`, `signedClockPowNeg ctx s`, and the exact
     polynomial non-resonance invariant
     `ClocksNonResonant ctx := det(R_B) * Tr(R_A)^2 ≠ det(R_A) * Tr(R_B)^2`.
   - Proves exact 3-way orthogonality `fullContrastSpan ctx = ⊥ ↔ siteAContrastSpan ctx = ⊥ ∧
     siteBContrastSpan ctx = ⊥ ∧ corrContrastSpan ctx = ⊥`, full `4 × 4` and purely-correlated
     commutant laws across ALL `W ∈ ctx.G`, `X ∈ Ker_T`, `s : ℕ`, and unconditional `False` from
     any `4 × 4` signed-clock-power non-commutation (even for resonant clocks).

2. **Section 2 — Polynomial Non-Resonance Spectral Theorem & Correlated Collapse to `⊥`:**
   - Proves that `ClocksNonResonant ctx` forces all 4 eigenvalues of `R_A ⊗ₖ R_B` to be pairwise
     distinct, confining `corrContrastSpan ctx ≤ ℂ • (Z_A ⊗ₖ Z_B)` (`finrank ≤ 1`) and
     `fullContrastSpan ctx` (`finrank ≤ 3`).
   - Proves the axis-free collapse theorem `corrContrastSpan_eq_bot_of_nonResonant_noncomm_power`:
     under `ClocksNonResonant ctx`, ANY signed clock power on either site that fails to commute
     with its relative clock AND either has nonzero trace or pairs with a commuting clock power
     on the opposite site forces `corrContrastSpan ctx = ⊥` unconditionally (covering both
     Order-4/Order-4 C1 and Order-4/Involution C2_IGGI!).
   - Combined with Module #183's one-site vanishing theorems, yields `fullContrastSpan ctx = ⊥`
     (i.e. `∀ W ∈ ctx.G, ∀ X ∈ Ker_T, F_0^W(X) = 0`), closing EVERY purely-correlated
     vanishing-marginal (`mA = 0, mB = 0, F_0 ≠ 0`) context where Module #183 was blind.

3. **Section 3 — Cross-Order `W * D^s` Orbit Annihilation (Closing Resonant Clocks!):**
   - For EVERY `W ∈ ctx.G`, EVERY cross-order pair `(i, j)` (`i.1 ≠ j.1`), and EVERY `s : ℕ`,
     proves exact population and full-matter annihilation of `C_0^s ω (C_1^s)ᴴ` and
     `(C_0^s)ᴴ ω C_1^s` under `W`, yielding unconditional `False` from any violation (closing
     resonant-clock contexts like C4 even when `4 × 4` contrasts commute with `R_A ⊗ₖ R_B`).

4. **Section 4 — Exact Comparison `ω_±` Block Annihilation & Vanishing-Contrast → `Φ_T(H) = 0`:**
   - Proves exact block orthogonality `∑_{r.1=0} T_{r,i}ᴴ T_{r,j} ω = δ_{i,j} (1/2)(ω + f i K ω)`
     and `ω_±` PSD/orthogonality/mismatch-vanishing laws (`T_{r,i} ω_± = 0` on mismatched signs).
   - Splits `H = HPos f H + HNeg f H` along `f = ±1` using `[F, H] = 0`, and proves
     `terminalMatter_H_eq_zero_of_vanishing_T_contrast_twoSign`: whenever `∀ X ∈ Ker_T, F_0^T(X) = 0`,
     `K * ω = ± ω`, and `HPos f H ≠ 0 ∧ HNeg f H ≠ 0`, the explicit kernel probe
     `X_0 = Tr(HNeg^2) • HPos - Tr(HPos^2) • HNeg ∈ Ker_T` forces `terminalMatter ctx H = 0`
     UNCONDITIONALLY! Also proves `terminalMatterOf ctx (K * ω)` annihilates every off-diagonal
     `Matrix.single i j 1` with `H j i = 0` for arbitrary (non-scalar) `K`.

5. **Section 5 — Master Bridge & Same-Layout Consumer Export (`11 / 1000`):**
   - Exports `phaseDetF_nonneg_of_vanishing_contrast_close` (bridging directly into frozen
     Module #147 `quantum_strict_b2_r2_iggi_nocross_not_gie_of_phaseDetF`) and
     `iggi_nocross_vanishing_contrast_close` returning
     `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossVanishingContrastClose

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
open HeadlineShadowGQuantumB2NativeR2NoCrossGradedContrast

open private matterBlock matterBlock_mul matterBlock_kronecker terminalMatter_positive
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private unitary_nonscalar_diag commute_diag_distinct_forces_diag
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGICommutantGuard

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Full `4 × 4` Contrast Span, Marginal–Correlation Splitting & Commutant Laws -/

/-- Partial trace over Site A (`Qubit`), matching `partialTraceLeftQ` on `Matter = CMatrix (Qubit × Qubit) (Qubit × Qubit)`. -/
def partialTraceA (M : Matter) : QMat :=
  fun b₁ b₂ => ∑ a : Qubit, M (a, b₁) (a, b₂)

/-- Partial trace over Site B (`Qubit`), alias of `partialTraceRight` on `Matter`. -/
def partialTraceB (M : Matter) : QMat :=
  partialTraceRight M

/-- Purely correlated component of a `4 × 4` matter matrix: subtracts both reduced marginals. -/
def corrPart (F : Matter) : Matter :=
  F - ((2 : ℂ)⁻¹) • (partialTraceB F ⊗ₖ (1 : QMat)) -
    ((2 : ℂ)⁻¹) • ((1 : QMat) ⊗ₖ partialTraceA F)

/-- Positive signed clock power `(LA 1 ^ s)ᴴ LA 0 ^ s ⊗ (LB 1 ^ s)ᴴ LB 0 ^ s` on `Matter`. -/
def signedClockPowPos (ctx : QuantumContext B) (s : ℕ) : Matter :=
  ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s) ⊗ₖ ((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s)

/-- Negative signed clock power `(LA 1 ^ s) (LA 0 ^ s)ᴴ ⊗ (LB 1 ^ s) (LB 0 ^ s)ᴴ` on `Matter`. -/
def signedClockPowNeg (ctx : QuantumContext B) (s : ℕ) : Matter :=
  (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ) ⊗ₖ (ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ)

/-- Joint relative clock `R_A ⊗ₖ R_B = ((LA 1)ᴴ * LA 0) ⊗ₖ ((LB 1)ᴴ * LB 0)`. -/
def relativeClockAB (ctx : QuantumContext B) : Matter :=
  relativeClockA ctx ⊗ₖ relativeClockB ctx

/-- Exact polynomial non-resonance invariant for `R_A` and `R_B`:
`det(R_B) * (Tr R_A)^2 ≠ det(R_A) * (Tr R_B)^2`, equivalent to `λ_A ≠ λ_B ∧ λ_A * λ_B ≠ 1`
(all 4 eigenvalues of `R_A ⊗ₖ R_B` pairwise distinct). -/
def ClocksNonResonant (ctx : QuantumContext B) : Prop :=
  (relativeClockB ctx).det * (relativeClockA ctx).trace ^ 2 ≠
    (relativeClockA ctx).det * (relativeClockB ctx).trace ^ 2

/-- Full `4 × 4` order-contrast span over ALL signed words `W ∈ ctx.G` and ALL native kernel
probes `X ∈ InQuantumShadowKernel ctx.ω.matrix ctx.T`. -/
def fullContrastSpan (ctx : QuantumContext B) : Submodule ℂ Matter :=
  Submodule.span ℂ
    { F : Matter | ∃ (W : Gate B), W ∈ ctx.G ∧
      ∃ (X : BusMat B), InQuantumShadowKernel ctx.ω.matrix ctx.T X ∧
        F = orderResolvedReadout ctx W X 0 }

private theorem partialTraceB_add (M N : Matter) :
    partialTraceB (M + N) = partialTraceB M + partialTraceB N := by
  ext a₁ a₂; simp [partialTraceB, partialTraceRight, Finset.sum_add_distrib]

private theorem partialTraceB_smul (c : ℂ) (M : Matter) :
    partialTraceB (c • M) = c • partialTraceB M := by
  ext a₁ a₂; simp [partialTraceB, partialTraceRight]; ring

private theorem partialTraceA_add (M N : Matter) :
    partialTraceA (M + N) = partialTraceA M + partialTraceA N := by
  ext b₁ b₂; simp [partialTraceA, Finset.sum_add_distrib]

private theorem partialTraceA_smul (c : ℂ) (M : Matter) :
    partialTraceA (c • M) = c • partialTraceA M := by
  ext b₁ b₂; simp [partialTraceA]; ring

private theorem partialTraceB_sub (M N : Matter) :
    partialTraceB (M - N) = partialTraceB M - partialTraceB N := by
  rw [sub_eq_add_neg, show -N = (-1 : ℂ) • N by simp, partialTraceB_add, partialTraceB_smul]
  simp [sub_eq_add_neg]

private theorem partialTraceA_sub (M N : Matter) :
    partialTraceA (M - N) = partialTraceA M - partialTraceA N := by
  rw [sub_eq_add_neg, show -N = (-1 : ℂ) • N by simp, partialTraceA_add, partialTraceA_smul]
  simp [sub_eq_add_neg]

private theorem partialTraceB_kron (A B_m : QMat) :
    partialTraceB (A ⊗ₖ B_m) = B_m.trace • A := by
  ext a₁ a₂
  simp only [partialTraceB, partialTraceRight, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => mul_comm _ _

private theorem partialTraceA_kron (A B_m : QMat) :
    partialTraceA (A ⊗ₖ B_m) = A.trace • B_m := by
  ext b₁ b₂
  simp only [partialTraceA, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, Finset.sum_mul]

private theorem trace_one_qmat : (1 : QMat).trace = 2 := by
  simp [Matrix.trace]

private theorem trace_partialTraceB (M : Matter) : (partialTraceB M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceB, partialTraceRight, Fintype.sum_prod_type]

private theorem trace_partialTraceA (M : Matter) : (partialTraceA M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceA, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem corrPart_add (M N : Matter) : corrPart (M + N) = corrPart M + corrPart N := by
  unfold corrPart
  rw [partialTraceB_add, partialTraceA_add, Matrix.add_kronecker, Matrix.kronecker_add,
    smul_add, smul_add]
  abel

theorem corrPart_smul (c : ℂ) (M : Matter) : corrPart (c • M) = c • corrPart M := by
  unfold corrPart
  rw [partialTraceB_smul, partialTraceA_smul, Matrix.smul_kronecker, Matrix.kronecker_smul,
    smul_comm ((2 : ℂ)⁻¹) c, smul_comm ((2 : ℂ)⁻¹) c, smul_sub, smul_sub]

/-- Linear projection `corrPartLinear : Matter →ₗ[ℂ] Matter` onto the purely correlated subspace. -/
def corrPartLinear : Matter →ₗ[ℂ] Matter where
  toFun := corrPart
  map_add' := corrPart_add
  map_smul' := corrPart_smul

/-- Purely correlated order-contrast span `corrPart '' fullContrastSpan ctx`. -/
def corrContrastSpan (ctx : QuantumContext B) : Submodule ℂ Matter :=
  (fullContrastSpan ctx).map corrPartLinear

/-- For any traceless `F : Matter`, `partialTraceB (corrPart F) = 0`. -/
theorem corrPart_partialTraceB_eq_zero {F : Matter} (hTr : F.trace = 0) :
    partialTraceB (corrPart F) = 0 := by
  unfold corrPart
  rw [partialTraceB_sub, partialTraceB_sub, partialTraceB_smul, partialTraceB_smul,
    partialTraceB_kron, partialTraceB_kron, trace_one_qmat, trace_partialTraceA, hTr]
  have hHalf : (2 : ℂ)⁻¹ • ((2 : ℂ) • partialTraceB F) = partialTraceB F := by
    rw [smul_smul]; norm_num
  rw [hHalf, zero_smul, smul_zero, sub_self, sub_zero]

/-- For any traceless `F : Matter`, `partialTraceA (corrPart F) = 0`. -/
theorem corrPart_partialTraceA_eq_zero {F : Matter} (hTr : F.trace = 0) :
    partialTraceA (corrPart F) = 0 := by
  unfold corrPart
  rw [partialTraceA_sub, partialTraceA_sub, partialTraceA_smul, partialTraceA_smul,
    partialTraceA_kron, partialTraceA_kron, trace_partialTraceB, hTr, trace_one_qmat]
  have hHalf : (2 : ℂ)⁻¹ • ((2 : ℂ) • partialTraceA F) = partialTraceA F := by
    rw [smul_smul]; norm_num
  rw [hHalf, zero_smul, smul_zero, sub_zero, sub_self]

/-- For any traceless `F : Matter`, `(corrPart F).trace = 0`. -/
theorem corrPart_trace_eq_zero {F : Matter} (hTr : F.trace = 0) :
    (corrPart F).trace = 0 := by
  rw [← trace_partialTraceB, corrPart_partialTraceB_eq_zero hTr, Matrix.trace_zero]

/-- Exact 3-way marginal–correlation reconstruction identity. -/
theorem fullContrast_eq_marginals_add_corr (F : Matter) :
    F = ((2 : ℂ)⁻¹) • (partialTraceB F ⊗ₖ (1 : QMat)) +
      ((2 : ℂ)⁻¹) • ((1 : QMat) ⊗ₖ partialTraceA F) + corrPart F := by
  unfold corrPart
  abel

/-- A traceless `4 × 4` matrix vanishes iff both reduced marginals AND its correlated part vanish. -/
theorem fullContrast_eq_zero_iff_marginals_and_corr {F : Matter} (hTr : F.trace = 0) :
    F = 0 ↔ partialTraceB F = 0 ∧ partialTraceA F = 0 ∧ corrPart F = 0 := by
  constructor
  · rintro rfl
    have hB0 : partialTraceB (0 : Matter) = 0 := by ext a₁ a₂; simp [partialTraceB, partialTraceRight]
    have hA0 : partialTraceA (0 : Matter) = 0 := by ext b₁ b₂; simp [partialTraceA]
    refine ⟨hB0, hA0, ?_⟩
    simp [corrPart, hB0, hA0]
  · rintro ⟨hB, hA, hC⟩
    rw [fullContrast_eq_marginals_add_corr F, hB, hA, hC]
    simp

private theorem partialTraceB_kron_conj_unitary (U V : QMat) (hV : Vᴴ * V = 1) (F : Matter) :
    partialTraceB ((U ⊗ₖ V) * F * (U ⊗ₖ V)ᴴ) = U * partialTraceB F * Uᴴ := by
  ext a₁ a₂
  simp only [partialTraceB, partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, star_mul]
  have hInner : ∀ x₁ y₁ x₂ y₂ : Qubit,
      ∑ b : Qubit, (U a₁ x₁ * V b y₁) * F (x₁, y₁) (x₂, y₂) *
          (star (V b y₂) * star (U a₂ x₂)) =
        U a₁ x₁ * F (x₁, y₁) (x₂, y₂) * star (U a₂ x₂) * (Vᴴ * V) y₂ y₁ := by
    intro x₁ y₁ x₂ y₂
    have hV_entry : (Vᴴ * V) y₂ y₁ = ∑ b : Qubit, star (V b y₂) * V b y₁ := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hV_entry, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  calc
    ∑ b : Qubit, ∑ x₂ : Qubit, ∑ y₂ : Qubit,
        (∑ x₁ : Qubit, ∑ y₁ : Qubit, U a₁ x₁ * V b y₁ * F (x₁, y₁) (x₂, y₂)) *
          (star (V b y₂) * star (U a₂ x₂))
        = ∑ x₂ : Qubit, ∑ y₂ : Qubit, ∑ x₁ : Qubit, ∑ y₁ : Qubit,
            ∑ b : Qubit, (U a₁ x₁ * V b y₁) * F (x₁, y₁) (x₂, y₂) *
              (star (V b y₂) * star (U a₂ x₂)) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y₂ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ x₂ : Qubit, ∑ y₂ : Qubit, ∑ x₁ : Qubit, ∑ y₁ : Qubit,
          U a₁ x₁ * F (x₁, y₁) (x₂, y₂) * star (U a₂ x₂) * (1 : QMat) y₂ y₁ := by
        simp_rw [hInner, hV]
    _ = ∑ x₂ : Qubit, ∑ x₁ : Qubit, ∑ y₂ : Qubit,
          U a₁ x₁ * F (x₁, y₂) (x₂, y₂) * star (U a₂ x₂) := by
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        rw [Finset.sum_eq_single y₂]
        · simp
        · intro y₁ _ hy; simp [Ne.symm hy]
        · intro h0; exact (h0 (Finset.mem_univ y₂)).elim
    _ = ∑ x₂ : Qubit, (∑ x₁ : Qubit, U a₁ x₁ * ∑ y₂ : Qubit, F (x₁, y₂) (x₂, y₂)) *
          star (U a₂ x₂) := by
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]

private theorem partialTraceA_kron_conj_unitary (U V : QMat) (hU : Uᴴ * U = 1) (F : Matter) :
    partialTraceA ((U ⊗ₖ V) * F * (U ⊗ₖ V)ᴴ) = V * partialTraceA F * Vᴴ := by
  ext b₁ b₂
  simp only [partialTraceA, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, star_mul]
  have hInner : ∀ x₁ y₁ x₂ y₂ : Qubit,
      ∑ a : Qubit, (U a x₁ * V b₁ y₁) * F (x₁, y₁) (x₂, y₂) *
          (star (V b₂ y₂) * star (U a x₂)) =
        V b₁ y₁ * F (x₁, y₁) (x₂, y₂) * star (V b₂ y₂) * (Uᴴ * U) x₂ x₁ := by
    intro x₁ y₁ x₂ y₂
    have hU_entry : (Uᴴ * U) x₂ x₁ = ∑ a : Qubit, star (U a x₂) * U a x₁ := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hU_entry, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  calc
    ∑ a : Qubit, ∑ x₂ : Qubit, ∑ y₂ : Qubit,
        (∑ x₁ : Qubit, ∑ y₁ : Qubit, U a x₁ * V b₁ y₁ * F (x₁, y₁) (x₂, y₂)) *
          (star (V b₂ y₂) * star (U a x₂))
        = ∑ x₂ : Qubit, ∑ y₂ : Qubit, ∑ x₁ : Qubit, ∑ y₁ : Qubit,
            ∑ a : Qubit, (U a x₁ * V b₁ y₁) * F (x₁, y₁) (x₂, y₂) *
              (star (V b₂ y₂) * star (U a x₂)) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y₂ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ x₂ : Qubit, ∑ y₂ : Qubit, ∑ x₁ : Qubit, ∑ y₁ : Qubit,
          V b₁ y₁ * F (x₁, y₁) (x₂, y₂) * star (V b₂ y₂) * (1 : QMat) x₂ x₁ := by
        simp_rw [hInner, hU]
    _ = ∑ y₂ : Qubit, ∑ x₂ : Qubit, ∑ y₁ : Qubit,
          V b₁ y₁ * F (x₂, y₁) (x₂, y₂) * star (V b₂ y₂) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [Finset.sum_eq_single x₂]
        · simp
        · intro x₁ _ hx; simp [Matrix.one_apply_ne (Ne.symm hx)]
        · intro h0; exact (h0 (Finset.mem_univ x₂)).elim
    _ = ∑ y₂ : Qubit, (∑ y₁ : Qubit, V b₁ y₁ * ∑ x₂ : Qubit, F (x₂, y₁) (x₂, y₂)) *
          star (V b₂ y₂) := by
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]

/-- Unitary tensor-product conjugation commutes with `corrPart`. -/
theorem corrPart_kron_conj_unitary (U V : QMat)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1) (F : Matter) :
    corrPart ((U ⊗ₖ V) * F * (U ⊗ₖ V)ᴴ) = (U ⊗ₖ V) * corrPart F * (U ⊗ₖ V)ᴴ := by
  unfold corrPart
  rw [partialTraceB_kron_conj_unitary U V hVl F, partialTraceA_kron_conj_unitary U V hUl F]
  have h1 : (U * partialTraceB F * Uᴴ) ⊗ₖ (1 : QMat) =
      (U ⊗ₖ V) * (partialTraceB F ⊗ₖ (1 : QMat)) * (U ⊗ₖ V)ᴴ := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, hVr]
  have h2 : (1 : QMat) ⊗ₖ (V * partialTraceA F * Vᴴ) =
      (U ⊗ₖ V) * ((1 : QMat) ⊗ₖ partialTraceA F) * (U ⊗ₖ V)ᴴ := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, hUr]
  rw [h1, h2]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Commutation with a unitary tensor product `U ⊗ₖ V` passes directly to `corrPart F`. -/
theorem commute_corrPart_of_commute_kron_unitary (U V : QMat)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1)
    {F : Matter} (hComm : Commute (U ⊗ₖ V) F) :
    Commute (U ⊗ₖ V) (corrPart F) := by
  have hUV_r : (U ⊗ₖ V) * (U ⊗ₖ V)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUr, hVr,
      Matrix.one_kronecker_one]
  have hConj : (U ⊗ₖ V) * F * (U ⊗ₖ V)ᴴ = F := by
    rw [hComm.eq, Matrix.mul_assoc, hUV_r, Matrix.mul_one]
  have hC := corrPart_kron_conj_unitary U V hUl hUr hVl hVr F
  rw [hConj] at hC
  have hUV_l : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUl, hVl,
      Matrix.one_kronecker_one]
  change (U ⊗ₖ V) * corrPart F = corrPart F * (U ⊗ₖ V)
  calc
    (U ⊗ₖ V) * corrPart F
        = (U ⊗ₖ V) * corrPart F * ((U ⊗ₖ V)ᴴ * (U ⊗ₖ V)) := by rw [hUV_l, Matrix.mul_one]
    _ = ((U ⊗ₖ V) * corrPart F * (U ⊗ₖ V)ᴴ) * (U ⊗ₖ V) := by simp only [Matrix.mul_assoc]
    _ = corrPart F * (U ⊗ₖ V) := by rw [← hC]

private theorem pow_unitary_left_q (U : QMat) (hU : Uᴴ * U = 1) (s : ℕ) :
    (U ^ s)ᴴ * U ^ s = 1 := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U ^ n)ᴴ,
      ih, Matrix.one_mul, hU]

private theorem pow_unitary_right_q (U : QMat) (hU : U * Uᴴ = 1) (s : ℕ) :
    U ^ s * (U ^ s)ᴴ = 1 := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U ^ n),
      ih, Matrix.one_mul, hU]

private theorem kron_pow_eq_q (A B_m : QMat) (s : ℕ) :
    (A ⊗ₖ B_m) ^ s = (A ^ s) ⊗ₖ (B_m ^ s) := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, ← Matrix.mul_kronecker_mul]

private theorem signedClockPowPos_unitary (ctx : QuantumContext B) (s : ℕ) :
    (((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s)ᴴ * ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s) = 1 ∧
     ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s) * ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s)ᴴ = 1) ∧
    (((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s)ᴴ * ((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s) = 1 ∧
     ((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s) * ((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s)ᴴ = 1) := by
  have hA0l := pow_unitary_left_q (ctx.LA 0) (ctx.hLA_unit 0).1 s
  have hA0r := pow_unitary_right_q (ctx.LA 0) (ctx.hLA_unit 0).2 s
  have hA1l := pow_unitary_left_q (ctx.LA 1) (ctx.hLA_unit 1).1 s
  have hA1r := pow_unitary_right_q (ctx.LA 1) (ctx.hLA_unit 1).2 s
  have hB0l := pow_unitary_left_q (ctx.LB 0) (ctx.hLB_unit 0).1 s
  have hB0r := pow_unitary_right_q (ctx.LB 0) (ctx.hLB_unit 0).2 s
  have hB1l := pow_unitary_left_q (ctx.LB 1) (ctx.hLB_unit 1).1 s
  have hB1r := pow_unitary_right_q (ctx.LB 1) (ctx.hLB_unit 1).2 s
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · calc ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s)ᴴ * ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s)
        = (ctx.LA 0 ^ s)ᴴ * (ctx.LA 1 ^ s * (ctx.LA 1 ^ s)ᴴ) * ctx.LA 0 ^ s := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hA1r, Matrix.mul_one, hA0l]
  · calc ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s) * ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s)ᴴ
        = (ctx.LA 1 ^ s)ᴴ * (ctx.LA 0 ^ s * (ctx.LA 0 ^ s)ᴴ) * ctx.LA 1 ^ s := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hA0r, Matrix.mul_one, hA1l]
  · calc ((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s)ᴴ * ((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s)
        = (ctx.LB 0 ^ s)ᴴ * (ctx.LB 1 ^ s * (ctx.LB 1 ^ s)ᴴ) * ctx.LB 0 ^ s := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hB1r, Matrix.mul_one, hB0l]
  · calc ((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s) * ((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s)ᴴ
        = (ctx.LB 1 ^ s)ᴴ * (ctx.LB 0 ^ s * (ctx.LB 0 ^ s)ᴴ) * ctx.LB 1 ^ s := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hB0r, Matrix.mul_one, hB1l]

private theorem signedClockPowNeg_unitary (ctx : QuantumContext B) (s : ℕ) :
    ((ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ)ᴴ * (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ) = 1 ∧
     (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ) * (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ)ᴴ = 1) ∧
    ((ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ)ᴴ * (ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ) = 1 ∧
     (ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ) * (ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ)ᴴ = 1) := by
  have hA0l := pow_unitary_left_q (ctx.LA 0) (ctx.hLA_unit 0).1 s
  have hA0r := pow_unitary_right_q (ctx.LA 0) (ctx.hLA_unit 0).2 s
  have hA1l := pow_unitary_left_q (ctx.LA 1) (ctx.hLA_unit 1).1 s
  have hA1r := pow_unitary_right_q (ctx.LA 1) (ctx.hLA_unit 1).2 s
  have hB0l := pow_unitary_left_q (ctx.LB 0) (ctx.hLB_unit 0).1 s
  have hB0r := pow_unitary_right_q (ctx.LB 0) (ctx.hLB_unit 0).2 s
  have hB1l := pow_unitary_left_q (ctx.LB 1) (ctx.hLB_unit 1).1 s
  have hB1r := pow_unitary_right_q (ctx.LB 1) (ctx.hLB_unit 1).2 s
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · calc (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ)ᴴ * (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ)
        = ctx.LA 0 ^ s * ((ctx.LA 1 ^ s)ᴴ * ctx.LA 1 ^ s) * (ctx.LA 0 ^ s)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hA1l, Matrix.mul_one, hA0r]
  · calc (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ) * (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ)ᴴ
        = ctx.LA 1 ^ s * ((ctx.LA 0 ^ s)ᴴ * ctx.LA 0 ^ s) * (ctx.LA 1 ^ s)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hA0l, Matrix.mul_one, hA1r]
  · calc (ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ)ᴴ * (ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ)
        = ctx.LB 0 ^ s * ((ctx.LB 1 ^ s)ᴴ * ctx.LB 1 ^ s) * (ctx.LB 0 ^ s)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hB1l, Matrix.mul_one, hB0r]
  · calc (ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ) * (ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ)ᴴ
        = ctx.LB 1 ^ s * ((ctx.LB 0 ^ s)ᴴ * ctx.LB 0 ^ s) * (ctx.LB 1 ^ s)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hB0l, Matrix.mul_one, hB1r]

/-- **UNIFORM FULL `4 × 4` CONTRAST COMMUTANT LAWS (Arbitrary `W ∈ ctx.G`, Arbitrary `s : ℕ`):**
Every `F ∈ fullContrastSpan ctx` is traceless and commutes with BOTH `signedClockPowPos ctx s`
AND `signedClockPowNeg ctx s` for ALL `s : ℕ`. -/
theorem fullContrastSpan_laws (ctx : QuantumContext B) {F : Matter}
    (hF : F ∈ fullContrastSpan ctx) :
    F.trace = 0 ∧
    (∀ s : ℕ, Commute (signedClockPowPos ctx s) F) ∧
    (∀ s : ℕ, Commute (signedClockPowNeg ctx s) F) := by
  let S : Submodule ℂ Matter :=
    { carrier := { F : Matter | F.trace = 0 ∧
        (∀ s : ℕ, Commute (signedClockPowPos ctx s) F) ∧
        (∀ s : ℕ, Commute (signedClockPowNeg ctx s) F) }
      zero_mem' := ⟨by simp, fun _ => by simp [Commute, SemiconjBy], fun _ => by simp [Commute, SemiconjBy]⟩
      add_mem' := fun h1 h2 => ⟨by rw [Matrix.trace_add, h1.1, h2.1, add_zero],
        fun s => (h1.2.1 s).add_right (h2.2.1 s), fun s => (h1.2.2 s).add_right (h2.2.2 s)⟩
      smul_mem' := fun c _ h => ⟨by rw [Matrix.trace_smul, h.1, smul_zero],
        fun s => (h.2.1 s).smul_right c, fun s => (h.2.2 s).smul_right c⟩ }
  suffices hLe : fullContrastSpan ctx ≤ S from hLe hF
  apply Submodule.span_le.mpr
  rintro _ ⟨W, hW, X, hX, rfl⟩
  have hLaws := ctx_orderResolvedReadout_laws ctx W hW X hX
  let F0 := orderResolvedReadout ctx W X 0
  refine ⟨hLaws.2.1, fun s => ?_, fun s => ?_⟩
  · have hConj := hLaws.2.2.1 s
    let C0 := ctx.LA 0 ⊗ₖ ctx.LB 0
    let C1 := ctx.LA 1 ⊗ₖ ctx.LB 1
    have hC0l : (C0 ^ s)ᴴ * C0 ^ s = 1 := by
      dsimp only [C0]
      rw [kron_pow_eq_q, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        pow_unitary_left_q _ (ctx.hLA_unit 0).1 s, pow_unitary_left_q _ (ctx.hLB_unit 0).1 s,
        Matrix.one_kronecker_one]
    have hC1l : (C1 ^ s)ᴴ * C1 ^ s = 1 := by
      dsimp only [C1]
      rw [kron_pow_eq_q, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        pow_unitary_left_q _ (ctx.hLA_unit 1).1 s, pow_unitary_left_q _ (ctx.hLB_unit 1).1 s,
        Matrix.one_kronecker_one]
    have hEq : ((C1 ^ s)ᴴ * C0 ^ s) = signedClockPowPos ctx s := by
      dsimp only [C0, C1]
      rw [kron_pow_eq_q, kron_pow_eq_q, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
      rfl
    rw [← hEq]
    change ((C1 ^ s)ᴴ * C0 ^ s) * F0 = F0 * ((C1 ^ s)ᴴ * C0 ^ s)
    have hConj' : C0 ^ s * F0 * (C0 ^ s)ᴴ = C1 ^ s * F0 * (C1 ^ s)ᴴ := by
      simpa only [Matrix.conjTranspose_pow] using hConj
    calc
      ((C1 ^ s)ᴴ * C0 ^ s) * F0
          = (C1 ^ s)ᴴ * (C0 ^ s * F0 * ((C0 ^ s)ᴴ * C0 ^ s)) := by
            rw [hC0l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (C1 ^ s)ᴴ * (C0 ^ s * F0 * (C0 ^ s)ᴴ) * C0 ^ s := by simp only [Matrix.mul_assoc]
      _ = (C1 ^ s)ᴴ * (C1 ^ s * F0 * (C1 ^ s)ᴴ) * C0 ^ s := by rw [hConj']
      _ = ((C1 ^ s)ᴴ * C1 ^ s) * F0 * ((C1 ^ s)ᴴ * C0 ^ s) := by simp only [Matrix.mul_assoc]
      _ = F0 * ((C1 ^ s)ᴴ * C0 ^ s) := by rw [hC1l, Matrix.one_mul]
  · have hNeg := hLaws.2.2.2.2.1 s
    have hEq : ((ctx.LA 1 ⊗ₖ ctx.LB 1) ^ s * ((ctx.LA 0 ⊗ₖ ctx.LB 0)ᴴ) ^ s) =
        signedClockPowNeg ctx s := by
      rw [← Matrix.conjTranspose_pow, kron_pow_eq_q, kron_pow_eq_q,
        Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
      rfl
    simpa only [hEq] using hNeg

/-- **UNIFORM PURELY-CORRELATED CONTRAST COMMUTANT LAWS:**
Every `C ∈ corrContrastSpan ctx` is traceless, has BOTH reduced marginals `= 0`, and commutes
with `signedClockPowPos ctx s` AND `signedClockPowNeg ctx s` for ALL `s : ℕ`. -/
theorem corrContrastSpan_laws (ctx : QuantumContext B) {C : Matter}
    (hC : C ∈ corrContrastSpan ctx) :
    C.trace = 0 ∧ partialTraceB C = 0 ∧ partialTraceA C = 0 ∧
    (∀ s : ℕ, Commute (signedClockPowPos ctx s) C) ∧
    (∀ s : ℕ, Commute (signedClockPowNeg ctx s) C) := by
  obtain ⟨F, hF, rfl⟩ := Submodule.mem_map.mp hC
  have hFL := fullContrastSpan_laws ctx hF
  refine ⟨corrPart_trace_eq_zero hFL.1, corrPart_partialTraceB_eq_zero hFL.1,
    corrPart_partialTraceA_eq_zero hFL.1, fun s => ?_, fun s => ?_⟩
  · have hU := signedClockPowPos_unitary ctx s
    exact commute_corrPart_of_commute_kron_unitary _ _ hU.1.1 hU.1.2 hU.2.1 hU.2.2 (hFL.2.1 s)
  · have hU := signedClockPowNeg_unitary ctx s
    exact commute_corrPart_of_commute_kron_unitary _ _ hU.1.1 hU.1.2 hU.2.1 hU.2.2 (hFL.2.2 s)

/-- Exact 3-way equivalence: `fullContrastSpan ctx = ⊥` iff BOTH reduced one-site contrast spans
AND the purely correlated contrast span vanish! -/
theorem fullContrastSpan_eq_bot_iff (ctx : QuantumContext B) :
    fullContrastSpan ctx = ⊥ ↔
      siteAContrastSpan ctx = ⊥ ∧ siteBContrastSpan ctx = ⊥ ∧ corrContrastSpan ctx = ⊥ := by
  let ptB_lin : Matter →ₗ[ℂ] QMat :=
    { toFun := partialTraceB, map_add' := partialTraceB_add, map_smul' := partialTraceB_smul }
  let ptA_lin : Matter →ₗ[ℂ] QMat :=
    { toFun := partialTraceA, map_add' := partialTraceA_add, map_smul' := partialTraceA_smul }
  constructor
  · intro hBot
    have hAll : ∀ W ∈ ctx.G, ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
        orderResolvedReadout ctx W X 0 = 0 := by
      intro W hW X hX
      have hMem : orderResolvedReadout ctx W X 0 ∈ fullContrastSpan ctx :=
        Submodule.subset_span ⟨W, hW, X, hX, rfl⟩
      rw [hBot] at hMem
      exact (Submodule.mem_bot ℂ).mp hMem
    refine ⟨?_, ?_, ?_⟩
    · rw [Submodule.eq_bot_iff]
      intro Z hZ
      have hLe : siteAContrastSpan ctx ≤ ⊥ := by
        apply Submodule.span_le.mpr
        rintro _ ⟨W, hW, X, hX, rfl⟩
        rw [hAll W hW X hX]
        change partialTraceRight (0 : Matter) = 0
        ext a₁ a₂; simp [partialTraceRight]
      exact hLe hZ
    · rw [Submodule.eq_bot_iff]
      intro Z hZ
      have hLe : siteBContrastSpan ctx ≤ ⊥ := by
        apply Submodule.span_le.mpr
        rintro _ ⟨W, hW, X, hX, rfl⟩
        rw [hAll W hW X hX]
        change partialTraceA (0 : Matter) = 0
        ext b₁ b₂; simp [partialTraceA]
      exact hLe hZ
    · rw [corrContrastSpan, hBot, Submodule.map_bot]
  · rintro ⟨hA, hB, hC⟩
    rw [Submodule.eq_bot_iff]
    intro F hF
    have hFL := fullContrastSpan_laws ctx hF
    have hCorr0 : corrPart F = 0 := by
      have hMem : corrPart F ∈ corrContrastSpan ctx := Submodule.mem_map_of_mem hF
      rw [hC] at hMem
      exact (Submodule.mem_bot ℂ).mp hMem
    have hB0 : partialTraceB F = 0 := by
      have hLe : fullContrastSpan ctx ≤ Submodule.comap ptB_lin (siteAContrastSpan ctx) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨W, hW, X, hX, rfl⟩
        exact Submodule.subset_span ⟨W, hW, X, hX, rfl⟩
      have hMem : partialTraceB F ∈ siteAContrastSpan ctx := hLe hF
      rw [hA] at hMem
      exact (Submodule.mem_bot ℂ).mp hMem
    have hA0 : partialTraceA F = 0 := by
      have hLe : fullContrastSpan ctx ≤ Submodule.comap ptA_lin (siteBContrastSpan ctx) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨W, hW, X, hX, rfl⟩
        exact Submodule.subset_span ⟨W, hW, X, hX, rfl⟩
      have hMem : partialTraceA F ∈ siteBContrastSpan ctx := hLe hF
      rw [hB] at hMem
      exact (Submodule.mem_bot ℂ).mp hMem
    exact (fullContrast_eq_zero_iff_marginals_and_corr hFL.1).mpr ⟨hB0, hA0, hCorr0⟩

/-- **UNCONDITIONAL `4 × 4` CONTRAST NON-COMMUTATION → `False` (EVEN FOR RESONANT CLOCKS!):** -/
theorem ctx_strict_false_of_fullContrast_noncomm_signedPow (ctx : QuantumContext B)
    (F : Matter) (hF : F ∈ fullContrastSpan ctx) (s : ℕ)
    (hNC : ¬ Commute (signedClockPowPos ctx s) F ∨ ¬ Commute (signedClockPowNeg ctx s) F) :
    False := by
  have hLaws := fullContrastSpan_laws ctx hF
  rcases hNC with hP | hN
  · exact hP (hLaws.2.1 s)
  · exact hN (hLaws.2.2 s)

/-! ## Section 2: Polynomial Non-Resonance Spectral Theorem, `≤ 1D` Correlated Bound & Collapse to `⊥` -/

private theorem relativeClockA_unitary_nonscalar_v (ctx : QuantumContext B) :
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

private theorem relativeClockB_unitary_nonscalar_v (ctx : QuantumContext B) :
    (relativeClockB ctx)ᴴ * relativeClockB ctx = 1 ∧
    relativeClockB ctx * (relativeClockB ctx)ᴴ = 1 ∧
    ∀ c : ℂ, relativeClockB ctx ≠ c • (1 : QMat) := by
  refine ⟨?_, ?_, ?_⟩
  · calc (relativeClockB ctx)ᴴ * relativeClockB ctx
        = (ctx.LB 0)ᴴ * (ctx.LB 1 * (ctx.LB 1)ᴴ) * ctx.LB 0 := by
          simp only [relativeClockB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = 1 := by rw [(ctx.hLB_unit 1).2, Matrix.mul_one, (ctx.hLB_unit 0).1]
  · calc relativeClockB ctx * (relativeClockB ctx)ᴴ
        = (ctx.LB 1)ᴴ * (ctx.LB 0 * (ctx.LB 0)ᴴ) * ctx.LB 1 := by
          simp only [relativeClockB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = 1 := by rw [(ctx.hLB_unit 0).2, Matrix.mul_one, (ctx.hLB_unit 1).1]
  · intro c hc
    apply ctx.hTO_not_prop.2 c
    calc ctx.LB 0 = (ctx.LB 1 * (ctx.LB 1)ᴴ) * ctx.LB 0 := by rw [(ctx.hLB_unit 1).2, Matrix.one_mul]
      _ = ctx.LB 1 * relativeClockB ctx := by simp only [relativeClockB, Matrix.mul_assoc]
      _ = c • ctx.LB 1 := by rw [hc, Matrix.mul_smul, Matrix.mul_one]

private theorem diag_unitary_nonzero {R U : QMat} {d : Qubit → ℂ}
    (hRl : Rᴴ * R = 1) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hDiag : Uᴴ * R * U = Matrix.diagonal d) (i : Qubit) : d i ≠ 0 := by
  intro h0
  have hProd : (Uᴴ * R * U)ᴴ * (Uᴴ * R * U) = 1 := by
    calc (Uᴴ * R * U)ᴴ * (Uᴴ * R * U)
        = Uᴴ * Rᴴ * (U * Uᴴ) * R * U := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Uᴴ * (Rᴴ * R) * U := by rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRl, Matrix.mul_one, hUl]
  rw [hDiag] at hProd
  have he := congrFun (congrFun hProd i) i
  simp [Matrix.diagonal_conjTranspose, h0] at he

private theorem trace_eq_diag_sum {R U : QMat} {d : Qubit → ℂ}
    (hUr : U * Uᴴ = 1) (hDiag : Uᴴ * R * U = Matrix.diagonal d) :
    R.trace = d 0 + d 1 := by
  have h1 : (Uᴴ * R * U).trace = R.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUr, Matrix.one_mul]
  rw [← h1, hDiag]
  simp [Matrix.trace, Fin.sum_univ_two]

private theorem det_eq_diag_mul {R U : QMat} {d : Qubit → ℂ}
    (hUr : U * Uᴴ = 1) (hDiag : Uᴴ * R * U = Matrix.diagonal d) :
    R.det = d 0 * d 1 := by
  have hDet : (Uᴴ * R * U).det = R.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Uᴴ.det * R.det), ← mul_assoc,
      ← Matrix.det_mul, hUr, Matrix.det_one, one_mul]
  rw [← hDet, hDiag, Matrix.det_diagonal]
  simp [Fin.prod_univ_two]

/-- **POLYNOMIAL NON-RESONANCE ⇒ ALL 4 EIGENVALUES OF `R_A ⊗ₖ R_B` PAIRWISE DISTINCT:** -/
theorem nonResonant_eigenvalues_distinct {R_A R_B U_A U_B : QMat} {dA dB : Qubit → ℂ}
    (hAl : R_Aᴴ * R_A = 1) (hBl : R_Bᴴ * R_B = 1)
    (hUAl : U_Aᴴ * U_A = 1) (hUAr : U_A * U_Aᴴ = 1)
    (hUBl : U_Bᴴ * U_B = 1) (hUBr : U_B * U_Bᴴ = 1)
    (hDiagA : U_Aᴴ * R_A * U_A = Matrix.diagonal dA) (hAne : dA 0 ≠ dA 1)
    (hDiagB : U_Bᴴ * R_B * U_B = Matrix.diagonal dB) (hBne : dB 0 ≠ dB 1)
    (hNR : R_B.det * R_A.trace ^ 2 ≠ R_A.det * R_B.trace ^ 2) :
    Function.Injective (fun p : Path => dA p.1 * dB p.2) := by
  have hA0 : dA 0 ≠ 0 := diag_unitary_nonzero hAl hUAl hUAr hDiagA 0
  have hA1 : dA 1 ≠ 0 := diag_unitary_nonzero hAl hUAl hUAr hDiagA 1
  have hB0 : dB 0 ≠ 0 := diag_unitary_nonzero hBl hUBl hUBr hDiagB 0
  have hB1 : dB 1 ≠ 0 := diag_unitary_nonzero hBl hUBl hUBr hDiagB 1
  have hTrA := trace_eq_diag_sum hUAr hDiagA
  have hTrB := trace_eq_diag_sum hUBr hDiagB
  have hDetA := det_eq_diag_mul hUAr hDiagA
  have hDetB := det_eq_diag_mul hUBr hDiagB
  have hCross1 : dA 0 * dB 0 ≠ dA 1 * dB 1 := by
    intro hEq
    apply hNR
    rw [hDetB, hTrA, hDetA, hTrB]
    have hFac : (dB 0 * dB 1) * (dA 0 + dA 1) ^ 2 - (dA 0 * dA 1) * (dB 0 + dB 1) ^ 2 =
        (dA 0 * dB 0 - dA 1 * dB 1) * (dA 0 * dB 1 - dA 1 * dB 0) := by ring
    have h0 : (dB 0 * dB 1) * (dA 0 + dA 1) ^ 2 - (dA 0 * dA 1) * (dB 0 + dB 1) ^ 2 = 0 := by
      rw [hFac, hEq, sub_self, zero_mul]
    exact sub_eq_zero.mp h0
  have hCross2 : dA 0 * dB 1 ≠ dA 1 * dB 0 := by
    intro hEq
    apply hNR
    rw [hDetB, hTrA, hDetA, hTrB]
    have hFac : (dB 0 * dB 1) * (dA 0 + dA 1) ^ 2 - (dA 0 * dA 1) * (dB 0 + dB 1) ^ 2 =
        (dA 0 * dB 0 - dA 1 * dB 1) * (dA 0 * dB 1 - dA 1 * dB 0) := by ring
    have h0 : (dB 0 * dB 1) * (dA 0 + dA 1) ^ 2 - (dA 0 * dA 1) * (dB 0 + dB 1) ^ 2 = 0 := by
      rw [hFac, hEq, sub_self, mul_zero]
    exact sub_eq_zero.mp h0
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq
  dsimp only at hEq
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂
  · rfl
  · exact (hBne (mul_left_cancel₀ hA0 hEq)).elim
  · exact (hAne (mul_right_cancel₀ hB0 hEq)).elim
  · exact (hCross1 hEq).elim
  · exact (hBne (mul_left_cancel₀ hA0 hEq.symm)).elim
  · rfl
  · exact (hCross2 hEq).elim
  · exact (hAne (mul_right_cancel₀ hB1 hEq)).elim
  · exact (hAne (mul_right_cancel₀ hB0 hEq.symm)).elim
  · exact (hCross2 hEq.symm).elim
  · rfl
  · exact (hBne (mul_left_cancel₀ hA1 hEq)).elim
  · exact (hCross1 hEq.symm).elim
  · exact (hAne (mul_right_cancel₀ hB1 hEq.symm)).elim
  · exact (hBne (mul_left_cancel₀ hA1 hEq.symm)).elim
  · rfl

private theorem commute_diag_injective_forces_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (hd : Function.Injective d) (M : CMatrix ι ι)
    (hComm : M * Matrix.diagonal d = Matrix.diagonal d * M) :
    M = Matrix.diagonal (fun i => M i i) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.diagonal_apply_ne _ hij]
    have he := congrFun (congrFun hComm i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    have hSub : M i j * (d j - d i) = 0 := by linear_combination he
    exact (mul_eq_zero.mp hSub).resolve_right (sub_ne_zero.mpr (fun h => hij (hd h).symm))

private def pauliZ : QMat := Matrix.diagonal (fun i : Qubit => if i = 0 then (1 : ℂ) else -1)

private theorem diag_path_zero_marginals_eq_smul_ZAZB (D : Path → ℂ)
    (hA0 : D (0, 0) + D (1, 0) = 0) (hA1 : D (0, 1) + D (1, 1) = 0)
    (hB0 : D (0, 0) + D (0, 1) = 0) :
    Matrix.diagonal D = (D (0, 0)) • (pauliZ ⊗ₖ pauliZ) := by
  have h01 : D (0, 1) = -D (0, 0) := eq_neg_of_add_eq_zero_right hB0
  have h10 : D (1, 0) = -D (0, 0) := eq_neg_of_add_eq_zero_right hA0
  have h11 : D (1, 1) = D (0, 0) := by linear_combination hA1 - hB0
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [pauliZ, h01, h10, h11]

/-- **NON-RESONANT PURELY-CORRELATED AXIS CONFINEMENT:**
Under `ClocksNonResonant ctx`, every `C ∈ corrContrastSpan ctx` is a scalar multiple of the
single tensor axis `Z_A ⊗ₖ Z_B` in the relative-clock eigenbasis! -/
theorem nonResonant_corr_confined_to_axis (ctx : QuantumContext B)
    (hNR : ClocksNonResonant ctx) :
    ∃ (U_A U_B : QMat) (dA dB : Qubit → ℂ),
      U_Aᴴ * U_A = 1 ∧ U_A * U_Aᴴ = 1 ∧ U_Aᴴ * relativeClockA ctx * U_A = Matrix.diagonal dA ∧ dA 0 ≠ dA 1 ∧
      U_Bᴴ * U_B = 1 ∧ U_B * U_Bᴴ = 1 ∧ U_Bᴴ * relativeClockB ctx * U_B = Matrix.diagonal dB ∧ dB 0 ≠ dB 1 ∧
      (∀ C ∈ corrContrastSpan ctx,
        ∃ c : ℂ, C = c • ((U_A * pauliZ * U_Aᴴ) ⊗ₖ (U_B * pauliZ * U_Bᴴ))) ∧
      (∀ F ∈ fullContrastSpan ctx,
        ∃ cA cB cAB : ℂ,
          F = cA • ((U_A * pauliZ * U_Aᴴ) ⊗ₖ (1 : QMat)) +
              cB • ((1 : QMat) ⊗ₖ (U_B * pauliZ * U_Bᴴ)) +
              cAB • ((U_A * pauliZ * U_Aᴴ) ⊗ₖ (U_B * pauliZ * U_Bᴴ))) := by
  have hRA := relativeClockA_unitary_nonscalar_v ctx
  have hRB := relativeClockB_unitary_nonscalar_v ctx
  obtain ⟨U_A, dA, hUAl, hUAr, hDiagA, hAne⟩ := unitary_nonscalar_diag _ hRA.1 hRA.2.1 hRA.2.2
  obtain ⟨U_B, dB, hUBl, hUBr, hDiagB, hBne⟩ := unitary_nonscalar_diag _ hRB.1 hRB.2.1 hRB.2.2
  have hInj := nonResonant_eigenvalues_distinct hRA.1 hRB.1 hUAl hUAr hUBl hUBr
    hDiagA hAne hDiagB hBne hNR
  let U : Matter := U_A ⊗ₖ U_B
  have hUl : Uᴴ * U = 1 := by
    dsimp only [U]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUAl, hUBl,
      Matrix.one_kronecker_one]
  have hUr : U * Uᴴ = 1 := by
    dsimp only [U]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUAr, hUBr,
      Matrix.one_kronecker_one]
  have hDiagAB : Uᴴ * relativeClockAB ctx * U = Matrix.diagonal (fun p : Path => dA p.1 * dB p.2) := by
    dsimp only [U, relativeClockAB]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hDiagA, hDiagB]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂
    · subst ha; subst hb; simp
    · simp [Matrix.kroneckerMap_apply, ha, hb]
    · simp [Matrix.kroneckerMap_apply, ha, hb]
    · simp [Matrix.kroneckerMap_apply, ha, hb]
  have hCommDiag : ∀ M : Matter, Commute (relativeClockAB ctx) M →
      Uᴴ * M * U = Matrix.diagonal (fun p : Path => (Uᴴ * M * U) p p) := by
    intro M hComm
    apply commute_diag_injective_forces_diag (fun p : Path => dA p.1 * dB p.2) hInj
    rw [← hDiagAB]
    calc (Uᴴ * M * U) * (Uᴴ * relativeClockAB ctx * U)
        = Uᴴ * M * (U * Uᴴ) * relativeClockAB ctx * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (M * relativeClockAB ctx) * U := by rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (relativeClockAB ctx * M) * U := by rw [hComm.eq]
      _ = Uᴴ * relativeClockAB ctx * (U * Uᴴ) * M * U := by rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ * relativeClockAB ctx * U) * (Uᴴ * M * U) := by simp only [Matrix.mul_assoc]
  have hAxis : U * (pauliZ ⊗ₖ pauliZ) * Uᴴ = (U_A * pauliZ * U_Aᴴ) ⊗ₖ (U_B * pauliZ * U_Bᴴ) := by
    dsimp only [U]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  refine ⟨U_A, U_B, dA, dB, hUAl, hUAr, hDiagA, hAne, hUBl, hUBr, hDiagB, hBne, ?_, ?_⟩
  · intro C hC
    have hCL := corrContrastSpan_laws ctx hC
    have hComm1 : Commute (relativeClockAB ctx) C := by
      simpa [relativeClockAB, relativeClockA, relativeClockB, signedClockPowPos] using hCL.2.2.2.1 1
    have hDiagC := hCommDiag C hComm1
    let D : Path → ℂ := fun p => (Uᴴ * C * U) p p
    have hPTB_C : partialTraceB (Uᴴ * C * U) = 0 := by
      have hV : (U_Bᴴ)ᴴ * U_Bᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hUBr
      have hEq : Uᴴ * C * U = (U_Aᴴ ⊗ₖ U_Bᴴ) * C * (U_Aᴴ ⊗ₖ U_Bᴴ)ᴴ := by
        dsimp only [U]
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
      rw [hEq, partialTraceB_kron_conj_unitary U_Aᴴ U_Bᴴ hV C, hCL.2.1]
      simp
    have hPTA_C : partialTraceA (Uᴴ * C * U) = 0 := by
      have hU' : (U_Aᴴ)ᴴ * U_Aᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hUAr
      have hEq : Uᴴ * C * U = (U_Aᴴ ⊗ₖ U_Bᴴ) * C * (U_Aᴴ ⊗ₖ U_Bᴴ)ᴴ := by
        dsimp only [U]
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
      rw [hEq, partialTraceA_kron_conj_unitary U_Aᴴ U_Bᴴ hU' C, hCL.2.2.1]
      simp
    have hB0 : D (0, 0) + D (0, 1) = 0 := by
      have he := congrFun (congrFun hPTB_C 0) 0
      simpa [D, partialTraceB, partialTraceRight, Fin.sum_univ_two] using he
    have hA0 : D (0, 0) + D (1, 0) = 0 := by
      have he := congrFun (congrFun hPTA_C 0) 0
      simpa [D, partialTraceA, Fin.sum_univ_two] using he
    have hA1 : D (0, 1) + D (1, 1) = 0 := by
      have he := congrFun (congrFun hPTA_C 1) 1
      simpa [D, partialTraceA, Fin.sum_univ_two] using he
    have hDmat := diag_path_zero_marginals_eq_smul_ZAZB D hA0 hA1 hB0
    refine ⟨D (0, 0), ?_⟩
    calc C = (U * Uᴴ) * C * (U * Uᴴ) := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * C * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * ((D (0, 0)) • (pauliZ ⊗ₖ pauliZ)) * Uᴴ := by rw [hDiagC, hDmat]
      _ = (D (0, 0)) • ((U_A * pauliZ * U_Aᴴ) ⊗ₖ (U_B * pauliZ * U_Bᴴ)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, hAxis]
  · intro F hF
    have hFL := fullContrastSpan_laws ctx hF
    have hComm1 : Commute (relativeClockAB ctx) F := by
      simpa [relativeClockAB, relativeClockA, relativeClockB, signedClockPowPos] using hFL.2.1 1
    have hDiagF := hCommDiag F hComm1
    let D : Path → ℂ := fun p => (Uᴴ * F * U) p p
    have hTrU : (Uᴴ * F * U).trace = 0 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUr, Matrix.one_mul, hFL.1]
    have hSum0 : D (0, 0) + D (0, 1) + D (1, 0) + D (1, 1) = 0 := by
      have hT : ∑ p : Path, D p = 0 := by
        simpa [D, Matrix.trace, Matrix.diag_apply] using hTrU
      simpa [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using hT
    let cA : ℂ := ((4 : ℂ)⁻¹) * (D (0, 0) + D (0, 1) - D (1, 0) - D (1, 1))
    let cB : ℂ := ((4 : ℂ)⁻¹) * (D (0, 0) - D (0, 1) + D (1, 0) - D (1, 1))
    let cAB : ℂ := ((4 : ℂ)⁻¹) * (D (0, 0) - D (0, 1) - D (1, 0) + D (1, 1))
    have hDecomp : Matrix.diagonal D =
        cA • (pauliZ ⊗ₖ (1 : QMat)) + cB • ((1 : QMat) ⊗ₖ pauliZ) + cAB • (pauliZ ⊗ₖ pauliZ) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
        simp [pauliZ, cA, cB, cAB]
      · linear_combination (1 / 4 : ℂ) * hSum0
      · linear_combination (1 / 4 : ℂ) * hSum0
      · linear_combination (1 / 4 : ℂ) * hSum0
      · linear_combination (1 / 4 : ℂ) * hSum0
    have hAxisA : U * (pauliZ ⊗ₖ (1 : QMat)) * Uᴴ = (U_A * pauliZ * U_Aᴴ) ⊗ₖ (1 : QMat) := by
      dsimp only [U]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, hUBr]
    have hAxisB : U * ((1 : QMat) ⊗ₖ pauliZ) * Uᴴ = (1 : QMat) ⊗ₖ (U_B * pauliZ * U_Bᴴ) := by
      dsimp only [U]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, hUAr]
    refine ⟨cA, cB, cAB, ?_⟩
    calc F = (U * Uᴴ) * F * (U * Uᴴ) := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * F * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (cA • (pauliZ ⊗ₖ (1 : QMat)) + cB • ((1 : QMat) ⊗ₖ pauliZ) +
            cAB • (pauliZ ⊗ₖ pauliZ)) * Uᴴ := by rw [hDiagF, hDecomp]
      _ = cA • ((U_A * pauliZ * U_Aᴴ) ⊗ₖ (1 : QMat)) +
          cB • ((1 : QMat) ⊗ₖ (U_B * pauliZ * U_Bᴴ)) +
          cAB • ((U_A * pauliZ * U_Aᴴ) ⊗ₖ (U_B * pauliZ * U_Bᴴ)) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            hAxisA, hAxisB, hAxis]

/-- **UNIFORM `≤ 1D` PURELY-CORRELATED CONTRAST DIMENSION BOUND (NON-RESONANT CLOCKS):** -/
theorem corrContrastSpan_finrank_le_one_of_nonResonant (ctx : QuantumContext B)
    (hNR : ClocksNonResonant ctx) :
    Module.finrank ℂ (corrContrastSpan ctx) ≤ 1 := by
  obtain ⟨U_A, U_B, _, _, _, _, _, _, _, _, _, _, hCorr, _⟩ :=
    nonResonant_corr_confined_to_axis ctx hNR
  let ZAB : Matter := (U_A * pauliZ * U_Aᴴ) ⊗ₖ (U_B * pauliZ * U_Bᴴ)
  have hLe : corrContrastSpan ctx ≤ Submodule.span ℂ ({ZAB} : Set Matter) := by
    intro C hC
    obtain ⟨c, rfl⟩ := hCorr C hC
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton ZAB))
  have h1 : Module.finrank ℂ (Submodule.span ℂ ({ZAB} : Set Matter)) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℂ) ({ZAB} : Set Matter)
  exact (Submodule.finrank_mono hLe).trans h1

/-- **UNIFORM `≤ 3D` FULL `4 × 4` CONTRAST DIMENSION BOUND (NON-RESONANT CLOCKS):** -/
theorem fullContrastSpan_finrank_le_three_of_nonResonant (ctx : QuantumContext B)
    (hNR : ClocksNonResonant ctx) :
    Module.finrank ℂ (fullContrastSpan ctx) ≤ 3 := by
  obtain ⟨U_A, U_B, _, _, _, _, _, _, _, _, _, _, _, hFull⟩ :=
    nonResonant_corr_confined_to_axis ctx hNR
  let ZA : Matter := (U_A * pauliZ * U_Aᴴ) ⊗ₖ (1 : QMat)
  let ZB : Matter := (1 : QMat) ⊗ₖ (U_B * pauliZ * U_Bᴴ)
  let ZAB : Matter := (U_A * pauliZ * U_Aᴴ) ⊗ₖ (U_B * pauliZ * U_Bᴴ)
  let Gset : Set Matter := {ZA, ZB, ZAB}
  have hLe : fullContrastSpan ctx ≤ Submodule.span ℂ Gset := by
    intro F hF
    obtain ⟨cA, cB, cAB, rfl⟩ := hFull F hF
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ cA (Submodule.subset_span (Set.mem_insert ZA _))
    · exact Submodule.smul_mem _ cB (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert ZB _)))
    · exact Submodule.smul_mem _ cAB (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton ZAB))))
  have hCard : Module.finrank ℂ (Submodule.span ℂ Gset) ≤ 3 := by
    have h := finrank_span_le_card (R := ℂ) Gset
    have hle : Gset.toFinset.card ≤ 3 := by
      have hSub : Gset.toFinset ⊆ ({ZA, ZB, ZAB} : Finset Matter) := by
        intro x hx; simp [Gset] at hx ⊢; exact hx
      exact (Finset.card_le_card hSub).trans (by
        calc ({ZA, ZB, ZAB} : Finset Matter).card
            ≤ ({ZB, ZAB} : Finset Matter).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({ZAB} : Finset Matter).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 3 := by simp)
    exact h.trans hle
  exact (Submodule.finrank_mono hLe).trans hCard

private theorem commute_kron_axis_forces_sign {R_A R_B U_A U_B M_A M_B : QMat} {dA dB : Qubit → ℂ}
    (hUAl : U_Aᴴ * U_A = 1) (hUAr : U_A * U_Aᴴ = 1)
    (hUBl : U_Bᴴ * U_B = 1) (hUBr : U_B * U_Bᴴ = 1)
    (hDiagA : U_Aᴴ * R_A * U_A = Matrix.diagonal dA) (_hAne : dA 0 ≠ dA 1)
    (hDiagB : U_Bᴴ * R_B * U_B = Matrix.diagonal dB) (_hBne : dB 0 ≠ dB 1)
    (hMAl : M_Aᴴ * M_A = 1) (hMAr : M_A * M_Aᴴ = 1)
    (hMBl : M_Bᴴ * M_B = 1) (hMBr : M_B * M_Bᴴ = 1)
    (hComm : Commute (M_A ⊗ₖ M_B) ((U_A * pauliZ * U_Aᴴ) ⊗ₖ (U_B * pauliZ * U_Bᴴ))) :
    (Commute R_A M_A ∧ Commute R_B M_B) ∨ (M_A.trace = 0 ∧ M_B.trace = 0) := by
  let ZA := U_A * pauliZ * U_Aᴴ
  let ZB := U_B * pauliZ * U_Bᴴ
  let A' := U_Aᴴ * (M_A * ZA * M_Aᴴ) * U_A
  let B' := U_Bᴴ * (M_B * ZB * M_Bᴴ) * U_B
  have hConj : (M_A * ZA * M_Aᴴ) ⊗ₖ (M_B * ZB * M_Bᴴ) = ZA ⊗ₖ ZB := by
    have hEq : (M_A * ZA) ⊗ₖ (M_B * ZB) = (ZA * M_A) ⊗ₖ (ZB * M_B) := by
      have h1 : (M_A ⊗ₖ M_B) * (ZA ⊗ₖ ZB) = (ZA ⊗ₖ ZB) * (M_A ⊗ₖ M_B) := hComm.eq
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul] at h1
      exact h1
    calc (M_A * ZA * M_Aᴴ) ⊗ₖ (M_B * ZB * M_Bᴴ)
        = ((M_A * ZA) ⊗ₖ (M_B * ZB)) * (M_Aᴴ ⊗ₖ M_Bᴴ) := by rw [← Matrix.mul_kronecker_mul]
      _ = ((ZA * M_A) ⊗ₖ (ZB * M_B)) * (M_Aᴴ ⊗ₖ M_Bᴴ) := by rw [hEq]
      _ = (ZA * (M_A * M_Aᴴ)) ⊗ₖ (ZB * (M_B * M_Bᴴ)) := by
          rw [← Matrix.mul_kronecker_mul]; simp only [Matrix.mul_assoc]
      _ = ZA ⊗ₖ ZB := by rw [hMAr, hMBr, Matrix.mul_one, Matrix.mul_one]
  have hUConj : A' ⊗ₖ B' = pauliZ ⊗ₖ pauliZ := by
    have hZA : U_Aᴴ * ZA * U_A = pauliZ := by
      dsimp only [ZA]
      calc U_Aᴴ * (U_A * pauliZ * U_Aᴴ) * U_A
          = (U_Aᴴ * U_A) * pauliZ * (U_Aᴴ * U_A) := by simp only [Matrix.mul_assoc]
        _ = pauliZ := by rw [hUAl, Matrix.one_mul, Matrix.mul_one]
    have hZB : U_Bᴴ * ZB * U_B = pauliZ := by
      dsimp only [ZB]
      calc U_Bᴴ * (U_B * pauliZ * U_Bᴴ) * U_B
          = (U_Bᴴ * U_B) * pauliZ * (U_Bᴴ * U_B) := by simp only [Matrix.mul_assoc]
        _ = pauliZ := by rw [hUBl, Matrix.one_mul, Matrix.mul_one]
    calc A' ⊗ₖ B'
        = (U_Aᴴ ⊗ₖ U_Bᴴ) * ((M_A * ZA * M_Aᴴ) ⊗ₖ (M_B * ZB * M_Bᴴ)) * (U_A ⊗ₖ U_B) := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      _ = (U_Aᴴ ⊗ₖ U_Bᴴ) * (ZA ⊗ₖ ZB) * (U_A ⊗ₖ U_B) := by rw [hConj]
      _ = (U_Aᴴ * ZA * U_A) ⊗ₖ (U_Bᴴ * ZB * U_B) := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      _ = pauliZ ⊗ₖ pauliZ := by rw [hZA, hZB]
  have h00 : A' 0 0 * B' 0 0 = 1 := by
    have he := congrFun (congrFun hUConj (0, 0)) (0, 0)
    simpa [Matrix.kroneckerMap_apply, pauliZ] using he
  have hA00_ne : A' 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one h00
  have hB00_ne : B' 0 0 ≠ 0 := right_ne_zero_of_mul_eq_one h00
  have hA01 : A' 0 1 = 0 := by
    have he := congrFun (congrFun hUConj (0, 0)) (1, 0)
    simp only [Matrix.kroneckerMap_apply, pauliZ, Matrix.diagonal_apply, ite_true, ite_false,
      zero_ne_one, zero_mul] at he
    exact (mul_eq_zero.mp he).resolve_right hB00_ne
  have hA10 : A' 1 0 = 0 := by
    have he := congrFun (congrFun hUConj (1, 0)) (0, 0)
    simp only [Matrix.kroneckerMap_apply, pauliZ, Matrix.diagonal_apply, ite_true, ite_false,
      one_ne_zero, zero_mul] at he
    exact (mul_eq_zero.mp he).resolve_right hB00_ne
  have hB01 : B' 0 1 = 0 := by
    have he := congrFun (congrFun hUConj (0, 0)) (0, 1)
    simp only [Matrix.kroneckerMap_apply, pauliZ, Matrix.diagonal_apply, ite_true, ite_false,
      zero_ne_one, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hA00_ne
  have hB10 : B' 1 0 = 0 := by
    have he := congrFun (congrFun hUConj (0, 1)) (0, 0)
    simp only [Matrix.kroneckerMap_apply, pauliZ, Matrix.diagonal_apply, ite_true, ite_false,
      one_ne_zero, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hA00_ne
  have hTrA' : A'.trace = 0 := by
    dsimp only [A', ZA]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUAr, Matrix.one_mul,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, hMAl, Matrix.one_mul,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUAl, Matrix.one_mul]
    simp [pauliZ, Matrix.trace, Fin.sum_univ_two]
  have hA11 : A' 1 1 = -A' 0 0 := eq_neg_of_add_eq_zero_right (by
    simpa [Matrix.trace, Fin.sum_univ_two] using hTrA')
  have hSqA' : A' * A' = 1 := by
    have hZAsq : ZA * ZA = 1 := by
      dsimp only [ZA]
      calc (U_A * pauliZ * U_Aᴴ) * (U_A * pauliZ * U_Aᴴ)
          = U_A * pauliZ * (U_Aᴴ * U_A) * pauliZ * U_Aᴴ := by simp only [Matrix.mul_assoc]
        _ = U_A * (pauliZ * pauliZ) * U_Aᴴ := by rw [hUAl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U_A * U_Aᴴ := by
            have hp : pauliZ * pauliZ = 1 := by
              ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]
            rw [hp, Matrix.mul_one]
        _ = 1 := hUAr
    dsimp only [A']
    calc (U_Aᴴ * (M_A * ZA * M_Aᴴ) * U_A) * (U_Aᴴ * (M_A * ZA * M_Aᴴ) * U_A)
        = U_Aᴴ * M_A * ZA * (M_Aᴴ * (U_A * U_Aᴴ) * M_A) * ZA * M_Aᴴ * U_A := by
          simp only [Matrix.mul_assoc]
      _ = U_Aᴴ * M_A * (ZA * ZA) * M_Aᴴ * U_A := by
          rw [hUAr, Matrix.mul_one, hMAl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U_Aᴴ * (M_A * M_Aᴴ) * U_A := by rw [hZAsq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hMAr, Matrix.mul_one, hUAl]
  have hA00sq : A' 0 0 * A' 0 0 = 1 := by
    have he := congrFun (congrFun hSqA' 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hA01, hA10] using he
  have hA00_pm : A' 0 0 = 1 ∨ A' 0 0 = -1 := by
    have hFac : (A' 0 0 - 1) * (A' 0 0 + 1) = 0 := by linear_combination hA00sq
    rcases mul_eq_zero.mp hFac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have hTrB' : B'.trace = 0 := by
    dsimp only [B', ZB]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUBr, Matrix.one_mul,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, hMBl, Matrix.one_mul,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUBl, Matrix.one_mul]
    simp [pauliZ, Matrix.trace, Fin.sum_univ_two]
  have hB11 : B' 1 1 = -B' 0 0 := eq_neg_of_add_eq_zero_right (by
    simpa [Matrix.trace, Fin.sum_univ_two] using hTrB')
  -- Helper: A' = pauliZ => Commute R_A M_A; A' = -pauliZ => M_A.trace = 0
  let MA' := U_Aᴴ * M_A * U_A
  let MB' := U_Bᴴ * M_B * U_B
  have hMA'_conj : A' * MA' = MA' * pauliZ := by
    dsimp only [A', MA', ZA]
    calc (U_Aᴴ * (M_A * (U_A * pauliZ * U_Aᴴ) * M_Aᴴ) * U_A) * (U_Aᴴ * M_A * U_A)
        = U_Aᴴ * M_A * U_A * pauliZ * U_Aᴴ * (M_Aᴴ * (U_A * U_Aᴴ) * M_A) * U_A := by
          simp only [Matrix.mul_assoc]
      _ = U_Aᴴ * M_A * U_A * pauliZ * (U_Aᴴ * U_A) := by
          rw [hUAr, Matrix.mul_one, hMAl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U_Aᴴ * M_A * U_A) * pauliZ := by rw [hUAl, Matrix.mul_one]
  have hMB'_conj : B' * MB' = MB' * pauliZ := by
    dsimp only [B', MB', ZB]
    calc (U_Bᴴ * (M_B * (U_B * pauliZ * U_Bᴴ) * M_Bᴴ) * U_B) * (U_Bᴴ * M_B * U_B)
        = U_Bᴴ * M_B * U_B * pauliZ * U_Bᴴ * (M_Bᴴ * (U_B * U_Bᴴ) * M_B) * U_B := by
          simp only [Matrix.mul_assoc]
      _ = U_Bᴴ * M_B * U_B * pauliZ * (U_Bᴴ * U_B) := by
          rw [hUBr, Matrix.mul_one, hMBl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U_Bᴴ * M_B * U_B) * pauliZ := by rw [hUBl, Matrix.mul_one]
  rcases hA00_pm with hA1 | hAm1
  · left
    have hB1 : B' 0 0 = 1 := by rw [hA1, one_mul] at h00; exact h00
    have hAeq : A' = pauliZ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, hA1, hA01, hA10, hA11]
    have hBeq : B' = pauliZ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, hB1, hB01, hB10, hB11]
    rw [hAeq] at hMA'_conj
    rw [hBeq] at hMB'_conj
    have hMA_diag : MA' = Matrix.diagonal (fun i => MA' i i) :=
      commute_diag_distinct_forces_diag (fun i : Qubit => if i = 0 then (1 : ℂ) else -1)
        (by norm_num) MA' hMA'_conj.symm
    have hMB_diag : MB' = Matrix.diagonal (fun i => MB' i i) :=
      commute_diag_distinct_forces_diag (fun i : Qubit => if i = 0 then (1 : ℂ) else -1)
        (by norm_num) MB' hMB'_conj.symm
    have hCA : Commute R_A M_A := by
      have hCom' : Matrix.diagonal dA * MA' = MA' * Matrix.diagonal dA := by
        rw [hMA_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; funext i; exact mul_comm _ _
      rw [← hDiagA] at hCom'
      change R_A * M_A = M_A * R_A
      calc R_A * M_A
          = U_A * ((U_Aᴴ * R_A * U_A) * (U_Aᴴ * M_A * U_A)) * U_Aᴴ := by
            calc R_A * M_A = (U_A * U_Aᴴ) * R_A * (U_A * U_Aᴴ) * M_A * (U_A * U_Aᴴ) := by
                  rw [hUAr, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
              _ = _ := by simp only [Matrix.mul_assoc]
        _ = U_A * ((U_Aᴴ * M_A * U_A) * (U_Aᴴ * R_A * U_A)) * U_Aᴴ := by rw [hCom']
        _ = M_A * R_A := by
            calc U_A * ((U_Aᴴ * M_A * U_A) * (U_Aᴴ * R_A * U_A)) * U_Aᴴ
                = (U_A * U_Aᴴ) * M_A * (U_A * U_Aᴴ) * R_A * (U_A * U_Aᴴ) := by
                  simp only [Matrix.mul_assoc]
              _ = M_A * R_A := by rw [hUAr, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    have hCB : Commute R_B M_B := by
      have hCom' : Matrix.diagonal dB * MB' = MB' * Matrix.diagonal dB := by
        rw [hMB_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; funext i; exact mul_comm _ _
      rw [← hDiagB] at hCom'
      change R_B * M_B = M_B * R_B
      calc R_B * M_B
          = U_B * ((U_Bᴴ * R_B * U_B) * (U_Bᴴ * M_B * U_B)) * U_Bᴴ := by
            calc R_B * M_B = (U_B * U_Bᴴ) * R_B * (U_B * U_Bᴴ) * M_B * (U_B * U_Bᴴ) := by
                  rw [hUBr, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
              _ = _ := by simp only [Matrix.mul_assoc]
        _ = U_B * ((U_Bᴴ * M_B * U_B) * (U_Bᴴ * R_B * U_B)) * U_Bᴴ := by rw [hCom']
        _ = M_B * R_B := by
            calc U_B * ((U_Bᴴ * M_B * U_B) * (U_Bᴴ * R_B * U_B)) * U_Bᴴ
                = (U_B * U_Bᴴ) * M_B * (U_B * U_Bᴴ) * R_B * (U_B * U_Bᴴ) := by
                  simp only [Matrix.mul_assoc]
              _ = M_B * R_B := by rw [hUBr, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    exact ⟨hCA, hCB⟩
  · right
    have hBm1 : B' 0 0 = -1 := by rw [hAm1] at h00; linear_combination -h00
    have hAeq : A' = -pauliZ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, hAm1, hA01, hA10, hA11]
    have hBeq : B' = -pauliZ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, hBm1, hB01, hB10, hB11]
    rw [hAeq, Matrix.neg_mul] at hMA'_conj
    rw [hBeq, Matrix.neg_mul] at hMB'_conj
    have hMA00 : MA' 0 0 = 0 := by
      have he := congrFun (congrFun hMA'_conj 0) 0
      simp only [Matrix.neg_apply, pauliZ, Matrix.diagonal_mul, Matrix.mul_diagonal, ite_true,
        one_mul, mul_one] at he
      linear_combination -(1 / 2 : ℂ) * he
    have hMA11 : MA' 1 1 = 0 := by
      have he := congrFun (congrFun hMA'_conj 1) 1
      simp only [Matrix.neg_apply, pauliZ, Matrix.diagonal_mul, Matrix.mul_diagonal, one_ne_zero,
        ite_false, neg_mul, one_mul, mul_neg, mul_one, neg_neg] at he
      linear_combination (1 / 2 : ℂ) * he
    have hMB00 : MB' 0 0 = 0 := by
      have he := congrFun (congrFun hMB'_conj 0) 0
      simp only [Matrix.neg_apply, pauliZ, Matrix.diagonal_mul, Matrix.mul_diagonal, ite_true,
        one_mul, mul_one] at he
      linear_combination -(1 / 2 : ℂ) * he
    have hMB11 : MB' 1 1 = 0 := by
      have he := congrFun (congrFun hMB'_conj 1) 1
      simp only [Matrix.neg_apply, pauliZ, Matrix.diagonal_mul, Matrix.mul_diagonal, one_ne_zero,
        ite_false, neg_mul, one_mul, mul_neg, mul_one, neg_neg] at he
      linear_combination (1 / 2 : ℂ) * he
    have hTrMA : M_A.trace = 0 := by
      have h1 : MA'.trace = M_A.trace := by
        dsimp only [MA']; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUAr, Matrix.one_mul]
      rw [← h1]; simp [Matrix.trace, Fin.sum_univ_two, hMA00, hMA11]
    have hTrMB : M_B.trace = 0 := by
      have h1 : MB'.trace = M_B.trace := by
        dsimp only [MB']; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUBr, Matrix.one_mul]
      rw [← h1]; simp [Matrix.trace, Fin.sum_univ_two, hMB00, hMB11]
    exact ⟨hTrMA, hTrMB⟩

/-- **AXIS-FREE NON-RESONANT CORRELATED CONTRAST COLLAPSE TO `⊥` (Covers C1 & C2_IGGI!):**
Whenever `ClocksNonResonant ctx` and there exists `s : ℕ` where one site's signed clock power
fails to commute with its relative clock AND either has nonzero trace or pairs with a commuting
signed power on the other site (automatic for Order-4/Order-4 C1 AND Order-4/Involution C2_IGGI!),
the ENTIRE purely correlated contrast span collapses: `corrContrastSpan ctx = ⊥`! -/
theorem corrContrastSpan_eq_bot_of_nonResonant_noncomm_power (ctx : QuantumContext B)
    (hNR : ClocksNonResonant ctx)
    (hNC : ∃ s : ℕ,
      (¬ Commute (relativeClockA ctx) ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s) ∧
        (((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s).trace ≠ 0 ∨
          (((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s).trace ≠ 0))) ∨
      (¬ Commute (relativeClockA ctx) (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ) ∧
        ((ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ).trace ≠ 0 ∨
          ((ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ).trace ≠ 0))) ∨
      (¬ Commute (relativeClockB ctx) ((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s) ∧
        (((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s).trace ≠ 0 ∨
          (((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s).trace ≠ 0))) ∨
      (¬ Commute (relativeClockB ctx) (ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ) ∧
        ((ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ).trace ≠ 0 ∨
          ((ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ).trace ≠ 0)))) :
    corrContrastSpan ctx = ⊥ := by
  obtain ⟨U_A, U_B, dA, dB, hUAl, hUAr, hDiagA, hAne, hUBl, hUBr, hDiagB, hBne, hCorr, _⟩ :=
    nonResonant_corr_confined_to_axis ctx hNR
  rw [Submodule.eq_bot_iff]
  intro C hC
  obtain ⟨c, rfl⟩ := hCorr C hC
  by_cases hc : c = 0
  · simp [hc]
  · exfalso
    have hCL := corrContrastSpan_laws ctx hC
    have hAxisCommPos (s : ℕ) :
        Commute (signedClockPowPos ctx s) ((U_A * pauliZ * U_Aᴴ) ⊗ₖ (U_B * pauliZ * U_Bᴴ)) := by
      have h1 := (hCL.2.2.2.1 s).eq
      change signedClockPowPos ctx s * (c • _) = (c • _) * signedClockPowPos ctx s at h1
      rw [Matrix.mul_smul, Matrix.smul_mul] at h1
      exact smul_right_injective Matter hc h1
    have hAxisCommNeg (s : ℕ) :
        Commute (signedClockPowNeg ctx s) ((U_A * pauliZ * U_Aᴴ) ⊗ₖ (U_B * pauliZ * U_Bᴴ)) := by
      have h1 := (hCL.2.2.2.2 s).eq
      change signedClockPowNeg ctx s * (c • _) = (c • _) * signedClockPowNeg ctx s at h1
      rw [Matrix.mul_smul, Matrix.smul_mul] at h1
      exact smul_right_injective Matter hc h1
    obtain ⟨s, hs⟩ := hNC
    rcases hs with ⟨hNCA, hTr⟩ | ⟨hNCA, hTr⟩ | ⟨hNCB, hTr⟩ | ⟨hNCB, hTr⟩
    · have hU := signedClockPowPos_unitary ctx s
      rcases commute_kron_axis_forces_sign hUAl hUAr hUBl hUBr hDiagA hAne hDiagB hBne
          hU.1.1 hU.1.2 hU.2.1 hU.2.2 (hAxisCommPos s) with ⟨hCA, _⟩ | ⟨hTA, hTB⟩
      · exact hNCA hCA
      · rcases hTr with h | h <;> [exact h hTA; exact h hTB]
    · have hU := signedClockPowNeg_unitary ctx s
      rcases commute_kron_axis_forces_sign hUAl hUAr hUBl hUBr hDiagA hAne hDiagB hBne
          hU.1.1 hU.1.2 hU.2.1 hU.2.2 (hAxisCommNeg s) with ⟨hCA, _⟩ | ⟨hTA, hTB⟩
      · exact hNCA hCA
      · rcases hTr with h | h <;> [exact h hTA; exact h hTB]
    · have hU := signedClockPowPos_unitary ctx s
      rcases commute_kron_axis_forces_sign hUAl hUAr hUBl hUBr hDiagA hAne hDiagB hBne
          hU.1.1 hU.1.2 hU.2.1 hU.2.2 (hAxisCommPos s) with ⟨_, hCB⟩ | ⟨hTA, hTB⟩
      · exact hNCB hCB
      · rcases hTr with h | h <;> [exact h hTB; exact h hTA]
    · have hU := signedClockPowNeg_unitary ctx s
      rcases commute_kron_axis_forces_sign hUAl hUAr hUBl hUBr hDiagA hAne hDiagB hBne
          hU.1.1 hU.1.2 hU.2.1 hU.2.2 (hAxisCommNeg s) with ⟨_, hCB⟩ | ⟨hTA, hTB⟩
      · exact hNCB hCB
      · rcases hTr with h | h <;> [exact h hTB; exact h hTA]

/-- **ONE-SITE VANISHING HELPER (SITE A):** Any noncommuting signed clock power on A forces
`siteAContrastSpan ctx = ⊥`. -/
theorem siteAContrastSpan_eq_bot_of_noncomm_power (ctx : QuantumContext B)
    (s : ℕ)
    (hNC : ¬ Commute (relativeClockA ctx) ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s) ∨
           ¬ Commute (relativeClockA ctx) (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ)) :
    siteAContrastSpan ctx = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro Z hZ
  by_contra hne
  exact ctx_strict_false_of_siteA_contrast_noncomm_clockPower ctx Z hZ hne s hNC

/-- **ONE-SITE VANISHING HELPER (SITE B):** Any noncommuting signed clock power on B forces
`siteBContrastSpan ctx = ⊥`. -/
theorem siteBContrastSpan_eq_bot_of_noncomm_power (ctx : QuantumContext B)
    (s : ℕ)
    (hNC : ¬ Commute (relativeClockB ctx) ((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s) ∨
           ¬ Commute (relativeClockB ctx) (ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ)) :
    siteBContrastSpan ctx = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro Z hZ
  by_contra hne
  exact ctx_strict_false_of_siteB_contrast_noncomm_clockPower ctx Z hZ hne s hNC

/-- **COMPLETE `4 × 4` VANISHING-CONTRAST COLLAPSE (`fullContrastSpan ctx = ⊥`):**
Whenever `ClocksNonResonant ctx`, BOTH sites have a noncommuting signed clock power, AND one
noncommuting signed power has nonzero trace (automatic on Order-4/Order-4 C1!), EVERY `4 × 4`
order-resolved contrast vanishes identically: `∀ W ∈ ctx.G, ∀ X ∈ Ker_T, F_0^W(X) = 0`! -/
theorem fullContrastSpan_eq_bot_of_nonResonant_noncomm_both (ctx : QuantumContext B)
    (hNR : ClocksNonResonant ctx)
    (hA : ∃ s : ℕ, ¬ Commute (relativeClockA ctx) ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s) ∨
                   ¬ Commute (relativeClockA ctx) (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ))
    (hB : ∃ s : ℕ, ¬ Commute (relativeClockB ctx) ((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s) ∨
                   ¬ Commute (relativeClockB ctx) (ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ))
    (hTr : ∃ s : ℕ,
      (¬ Commute (relativeClockA ctx) ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s) ∧
        (((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s).trace ≠ 0 ∨
          (((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s).trace ≠ 0))) ∨
      (¬ Commute (relativeClockA ctx) (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ) ∧
        ((ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ).trace ≠ 0 ∨
          ((ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ).trace ≠ 0))) ∨
      (¬ Commute (relativeClockB ctx) ((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s) ∧
        (((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s).trace ≠ 0 ∨
          (((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s).trace ≠ 0))) ∨
      (¬ Commute (relativeClockB ctx) (ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ) ∧
        ((ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ).trace ≠ 0 ∨
          ((ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ).trace ≠ 0)))) :
    fullContrastSpan ctx = ⊥ := by
  rw [fullContrastSpan_eq_bot_iff]
  obtain ⟨sA, hsA⟩ := hA
  obtain ⟨sB, hsB⟩ := hB
  exact ⟨siteAContrastSpan_eq_bot_of_noncomm_power ctx sA hsA,
    siteBContrastSpan_eq_bot_of_noncomm_power ctx sB hsB,
    corrContrastSpan_eq_bot_of_nonResonant_noncomm_power ctx hNR hTr⟩

/-- **UNCONDITIONAL `False` EXIT — NON-RESONANT `2 ≤ finrank (corrContrastSpan ctx)`:** -/
theorem ctx_strict_false_of_nonResonant_corr_finrank_ge_two (ctx : QuantumContext B)
    (hNR : ClocksNonResonant ctx)
    (hDim : 2 ≤ Module.finrank ℂ (corrContrastSpan ctx)) : False :=
  Nat.not_succ_le_self 1 (hDim.trans (corrContrastSpan_finrank_le_one_of_nonResonant ctx hNR))

/-- **UNCONDITIONAL `False` EXIT — NON-RESONANT `4 ≤ finrank (fullContrastSpan ctx)`:** -/
theorem ctx_strict_false_of_nonResonant_full_finrank_ge_four (ctx : QuantumContext B)
    (hNR : ClocksNonResonant ctx)
    (hDim : 4 ≤ Module.finrank ℂ (fullContrastSpan ctx)) : False :=
  Nat.not_succ_le_self 3 (hDim.trans (fullContrastSpan_finrank_le_three_of_nonResonant ctx hNR))

/-- **UNCONDITIONAL `False` EXIT — NONZERO PURELY-CORRELATED CONTRAST UNDER NON-RESONANT COLLAPSE (Kills `V1 + om_zz` under C2_IGGI AND C1!):** -/
theorem ctx_strict_false_of_nonResonant_corr_nonzero (ctx : QuantumContext B)
    (hNR : ClocksNonResonant ctx)
    (hNC : ∃ s : ℕ,
      (¬ Commute (relativeClockA ctx) ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s) ∧
        (((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s).trace ≠ 0 ∨
          (((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s).trace ≠ 0))) ∨
      (¬ Commute (relativeClockA ctx) (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ) ∧
        ((ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ).trace ≠ 0 ∨
          ((ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ).trace ≠ 0))) ∨
      (¬ Commute (relativeClockB ctx) ((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s) ∧
        (((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s).trace ≠ 0 ∨
          (((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s).trace ≠ 0))) ∨
      (¬ Commute (relativeClockB ctx) (ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ) ∧
        ((ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ).trace ≠ 0 ∨
          ((ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ).trace ≠ 0))))
    (C : Matter) (hC : C ∈ corrContrastSpan ctx) (hne : C ≠ 0) : False := by
  have hBot := corrContrastSpan_eq_bot_of_nonResonant_noncomm_power ctx hNR hNC
  rw [hBot] at hC
  exact hne ((Submodule.mem_bot ℂ).mp hC)

/-- **UNCONDITIONAL `False` EXIT — ANY NONZERO `4 × 4` CONTRAST UNDER `fullContrastSpan ctx = ⊥`:** -/
theorem ctx_strict_false_of_vanishing_fullContrast_witness (ctx : QuantumContext B)
    (hBot : fullContrastSpan ctx = ⊥)
    (W : Gate B) (hW : W ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (hne : orderResolvedReadout ctx W X 0 ≠ 0) : False := by
  have hMem : orderResolvedReadout ctx W X 0 ∈ fullContrastSpan ctx :=
    Submodule.subset_span ⟨W, hW, X, hX, rfl⟩
  rw [hBot] at hMem
  exact hne ((Submodule.mem_bot ℂ).mp hMem)

/-! ## Section 3: Cross-Order `W * D^s` Orbit Annihilation (Closing Resonant Clocks like C4!) -/

/-- For any strict no-cross-order `H` and any cross-order pair `(i, j)` (`i.1 ≠ j.1`),
the matrix unit `Matrix.single i j 1` ALWAYS belongs to `InQuantumShadowKernel ctx.ω.matrix ctx.T`. -/
theorem ctx_crossOrder_single_in_kernel (ctx : QuantumContext B)
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNoCross : ∀ i j : Label B, i.1 ≠ j.1 → H i j = 0)
    (i j : Label B) (hij : i.1 ≠ j.1) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single i j (1 : ℂ)) := by
  rw [hKern]
  have hne : i ≠ j := fun h => hij (congrArg Prod.fst h)
  refine ⟨fun k => ?_, ?_⟩
  · by_cases hki : i = k
    · subst hki; simp [Ne.symm hne]
    · simp [hki]
  · simp [Matrix.trace_mul_single, hNoCross j i hij.symm]

private theorem qubit_eq_zero_or_one (q : Qubit) : q = 0 ∨ q = 1 := by
  fin_cases q <;> simp

private theorem sharedTemporalOp_pow_eq (ctx : QuantumContext B) (k : ℕ) :
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    let C : Qubit → Matter := fun q => ctx.LA q ⊗ₖ ctx.LB q
    D ^ k = ((C 0 ^ k) ⊗ₖ orderProj 0) + ((C 1 ^ k) ⊗ₖ orderProj 1) := by
  intro D C
  induction k with
  | zero =>
    simp only [pow_zero]
    ext ⟨p, r⟩ ⟨q, c⟩
    by_cases hrc : r = c
    · subst hrc
      rcases qubit_eq_zero_or_one r.1 with hr | hr <;> simp [orderProj, Matrix.one_apply, hr]
    · simp [orderProj, Matrix.one_apply, hrc]
  | succ n ih =>
    have hD1 : D = (C 0 ⊗ₖ orderProj 0) + (C 1 ⊗ₖ orderProj 1) := by
      ext ⟨⟨a₁, b₁⟩, r⟩ ⟨⟨a₂, b₂⟩, c⟩
      by_cases hrc : r = c
      · subst hrc
        rcases qubit_eq_zero_or_one r.1 with hr | hr <;>
          simp [D, C, sharedTemporalOp, orderProj, hr]
      · simp [D, C, sharedTemporalOp, orderProj, hrc]
    rw [pow_succ, ih, hD1, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    have hP00 : orderProj (B := B) 0 * orderProj 0 = orderProj 0 := by
      ext r c; by_cases hrc : r = c <;> simp [orderProj, hrc]
    have hP11 : orderProj (B := B) 1 * orderProj 1 = orderProj 1 := by
      ext r c; by_cases hrc : r = c <;> simp [orderProj, hrc]
    have hP01 : orderProj (B := B) 0 * orderProj 1 = 0 := by
      ext r c
      by_cases hrc : r = c
      · subst hrc; rcases qubit_eq_zero_or_one r.1 with hr | hr <;> simp [orderProj, hr]
      · simp [orderProj, hrc]
    have hP10 : orderProj (B := B) 1 * orderProj 0 = 0 := by
      ext r c
      by_cases hrc : r = c
      · subst hrc; rcases qubit_eq_zero_or_one r.1 with hr | hr <;> simp [orderProj, hr]
      · simp [orderProj, hrc]
    simp only [← Matrix.mul_kronecker_mul, hP00, hP11, hP01, hP10, Matrix.kronecker_zero,
      add_zero, zero_add, pow_succ]

omit [Nonempty B] in
private theorem orderProj_mul_single (q : Qubit) (i j : Label B) :
    orderProj (B := B) q * Matrix.single i j (1 : ℂ) =
      if i.1 = q then Matrix.single i j (1 : ℂ) else 0 := by
  ext r c
  by_cases hri : i = r
  · subst hri
    by_cases hcj : j = c
    · subst hcj
      by_cases hq : i.1 = q <;> simp [orderProj, hq]
    · by_cases hq : i.1 = q <;> simp [orderProj, hcj, hq]
  · by_cases hq : i.1 = q <;> simp [orderProj, hri, hq]

omit [Nonempty B] in
private theorem single_mul_orderProj (q : Qubit) (i j : Label B) :
    Matrix.single i j (1 : ℂ) * orderProj (B := B) q =
      if j.1 = q then Matrix.single i j (1 : ℂ) else 0 := by
  ext r c
  by_cases hcj : j = c
  · subst hcj
    by_cases hri : i = r
    · subst hri
      by_cases hq : j.1 = q <;> simp [orderProj, hq]
    · by_cases hq : j.1 = q <;> simp [orderProj, hri, hq]
  · by_cases hq : j.1 = q <;> simp [orderProj, hcj, hq]

private theorem sharedTemporalOp_pow_apply_single (ctx : QuantumContext B)
    (s : ℕ) (i j : Label B) :
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    let C : Qubit → Matter := fun q => ctx.LA q ⊗ₖ ctx.LB q
    (D ^ s) * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) * (D ^ s)ᴴ =
      ((C i.1 ^ s) * ctx.ω.matrix * (C j.1 ^ s)ᴴ) ⊗ₖ Matrix.single i j (1 : ℂ) := by
  intro D C
  have hDs := sharedTemporalOp_pow_eq ctx s
  have hOPh (q : Qubit) : (orderProj (B := B) q)ᴴ = orderProj q := by
    ext r c
    by_cases hrc : r = c
    · subst hrc; by_cases hr : r.1 = q <;> simp [orderProj, hr]
    · simp [orderProj, Matrix.conjTranspose_apply, hrc, Ne.symm hrc]
  have hDsh : (D ^ s)ᴴ =
      (((C 0 ^ s)ᴴ) ⊗ₖ orderProj 0) + (((C 1 ^ s)ᴴ) ⊗ₖ orderProj 1) := by
    rw [hDs, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, hOPh 0, hOPh 1]
  have hLeft : (D ^ s) * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) =
      ((C i.1 ^ s) * ctx.ω.matrix) ⊗ₖ Matrix.single i j (1 : ℂ) := by
    rw [hDs, Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      orderProj_mul_single 0 i j, orderProj_mul_single 1 i j]
    rcases qubit_eq_zero_or_one i.1 with hi | hi <;> simp [hi, C]
  rw [hLeft, hDsh, Matrix.mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    single_mul_orderProj 0 i j, single_mul_orderProj 1 i j]
  rcases qubit_eq_zero_or_one j.1 with hj | hj <;> simp [hj, C]

private theorem sharedTemporalOp_adj_pow_apply_single (ctx : QuantumContext B)
    (s : ℕ) (i j : Label B) :
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    let C : Qubit → Matter := fun q => ctx.LA q ⊗ₖ ctx.LB q
    (Dᴴ ^ s) * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) * (Dᴴ ^ s)ᴴ =
      (((C i.1 ^ s)ᴴ) * ctx.ω.matrix * (C j.1 ^ s)) ⊗ₖ Matrix.single i j (1 : ℂ) := by
  intro D C
  have hDs := sharedTemporalOp_pow_eq ctx s
  have hOPh (q : Qubit) : (orderProj (B := B) q)ᴴ = orderProj q := by
    ext r c
    by_cases hrc : r = c
    · subst hrc; by_cases hr : r.1 = q <;> simp [orderProj, hr]
    · simp [orderProj, Matrix.conjTranspose_apply, hrc, Ne.symm hrc]
  have hDhs : Dᴴ ^ s = (((C 0 ^ s)ᴴ) ⊗ₖ orderProj 0) + (((C 1 ^ s)ᴴ) ⊗ₖ orderProj 1) := by
    rw [← Matrix.conjTranspose_pow, hDs, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, hOPh 0, hOPh 1]
  have hDhsh : (Dᴴ ^ s)ᴴ = D ^ s := by
    rw [← Matrix.conjTranspose_pow, Matrix.conjTranspose_conjTranspose]
  have hLeft : (Dᴴ ^ s) * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) =
      (((C i.1 ^ s)ᴴ) * ctx.ω.matrix) ⊗ₖ Matrix.single i j (1 : ℂ) := by
    rw [hDhs, Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      orderProj_mul_single 0 i j, orderProj_mul_single 1 i j]
    rcases qubit_eq_zero_or_one i.1 with hi | hi <;> simp [hi, C]
  rw [hLeft, hDhsh, hDs, Matrix.mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    single_mul_orderProj 0 i j, single_mul_orderProj 1 i j]
  rcases qubit_eq_zero_or_one j.1 with hj | hj <;> simp [hj, C]

private theorem pow_mem_G (ctx : QuantumContext B) {W : Gate B} (hW : W ∈ ctx.G) (s : ℕ) :
    W ^ s ∈ ctx.G := by
  induction s with
  | zero => simpa using ctx.hG_one
  | succ n ih => rw [pow_succ]; exact ctx.hG_mul _ ih _ hW

omit [Nonempty B] in
private theorem matterBlock_conj_single (W : Gate B) (M : Matter) (r i j : Label B) :
    matterBlock (W * (M ⊗ₖ Matrix.single i j (1 : ℂ)) * Wᴴ) r r =
      matterBlock W r i * M * (matterBlock W r j)ᴴ := by
  rw [matterBlock_mul]
  rw [Finset.sum_eq_single j]
  · rw [matterBlock_mul, Finset.sum_eq_single i]
    · rw [matterBlock_kronecker]
      have hS : Matrix.single i j (1 : ℂ) i j = 1 := by simp
      have hWh : matterBlock Wᴴ j r = (matterBlock W r j)ᴴ := by
        ext p q; simp [matterBlock, Matrix.conjTranspose_apply]
      rw [hS, one_smul, hWh]
    · intro k _ hki
      have hS0 : Matrix.single i j (1 : ℂ) k j = 0 := by simp [Ne.symm hki]
      rw [matterBlock_kronecker, hS0, zero_smul, Matrix.mul_zero]
    · intro h0; exact (h0 (Finset.mem_univ i)).elim
  · intro l _ hlj
    rw [matterBlock_mul]
    have h0 : ∑ k : Label B, matterBlock W r k * matterBlock (M ⊗ₖ Matrix.single i j (1 : ℂ)) k l = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hS0 : Matrix.single i j (1 : ℂ) k l = 0 := by simp [Ne.symm hlj]
      rw [matterBlock_kronecker, hS0, zero_smul, Matrix.mul_zero]
    rw [h0, Matrix.zero_mul]
  · intro h0; exact (h0 (Finset.mem_univ j)).elim

/-- **UNIFORM CROSS-ORDER `W * D^s` POPULATION & MATTER ANNIHILATION LAW (Closes Resonant Clocks!):**
For ANY strict no-cross-order `H`, ANY `W ∈ ctx.G`, ANY cross-order pair `(i, j)` (`i.1 ≠ j.1`),
ANY output label `r : Label B`, and ANY `s : ℕ`, BOTH the positive-power and negative-power
clock-twisted cross-order population AND full matter readouts vanish identically! -/
theorem ctx_crossOrder_clock_annihilation (ctx : QuantumContext B)
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNoCross : ∀ i j : Label B, i.1 ≠ j.1 → H i j = 0)
    (W : Gate B) (hW : W ∈ ctx.G)
    (i j : Label B) (hij : i.1 ≠ j.1) (s : ℕ) :
    let C : Qubit → Matter := fun q => ctx.LA q ⊗ₖ ctx.LB q
    let Mp := (C i.1 ^ s) * ctx.ω.matrix * (C j.1 ^ s)ᴴ
    let Mm := ((C i.1 ^ s)ᴴ) * ctx.ω.matrix * (C j.1 ^ s)
    (∀ r : Label B, (matterBlock W r i * Mp * (matterBlock W r j)ᴴ).trace = 0) ∧
    (∑ r : Label B, matterBlock W r i * Mp * (matterBlock W r j)ᴴ = 0) ∧
    (∀ r : Label B, (matterBlock W r i * Mm * (matterBlock W r j)ᴴ).trace = 0) ∧
    (∑ r : Label B, matterBlock W r i * Mm * (matterBlock W r j)ᴴ = 0) := by
  intro C Mp Mm
  have hX := ctx_crossOrder_single_in_kernel ctx H hKern hNoCross i j hij
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  have hDs : D ^ s ∈ ctx.G := pow_mem_G ctx ctx.hD_mem s
  have hDhs : Dᴴ ^ s ∈ ctx.G := pow_mem_G ctx (ctx.hG_adj D ctx.hD_mem) s
  have hWp : W * D ^ s ∈ ctx.G := ctx.hG_mul _ hW _ hDs
  have hWm : W * Dᴴ ^ s ∈ ctx.G := ctx.hG_mul _ hW _ hDhs
  have hAnnP := ctx.hAnn (W * D ^ s) hWp _ hX
  have hAnnM := ctx.hAnn (W * Dᴴ ^ s) hWm _ hX
  have hConjP : (W * D ^ s) * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) * (W * D ^ s)ᴴ =
      W * (Mp ⊗ₖ Matrix.single i j (1 : ℂ)) * Wᴴ := by
    rw [Matrix.conjTranspose_mul]
    calc (W * D ^ s) * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) * ((D ^ s)ᴴ * Wᴴ)
        = W * ((D ^ s) * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) * (D ^ s)ᴴ) * Wᴴ := by
          simp only [Matrix.mul_assoc]
      _ = W * (Mp ⊗ₖ Matrix.single i j (1 : ℂ)) * Wᴴ := by
          rw [sharedTemporalOp_pow_apply_single ctx s i j]
  have hConjM : (W * Dᴴ ^ s) * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) * (W * Dᴴ ^ s)ᴴ =
      W * (Mm ⊗ₖ Matrix.single i j (1 : ℂ)) * Wᴴ := by
    rw [Matrix.conjTranspose_mul]
    calc (W * Dᴴ ^ s) * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) * ((Dᴴ ^ s)ᴴ * Wᴴ)
        = W * ((Dᴴ ^ s) * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) * (Dᴴ ^ s)ᴴ) * Wᴴ := by
          simp only [Matrix.mul_assoc]
      _ = W * (Mm ⊗ₖ Matrix.single i j (1 : ℂ)) * Wᴴ := by
          rw [sharedTemporalOp_adj_pow_apply_single ctx s i j]
  refine ⟨fun r => ?_, ?_, fun r => ?_, ?_⟩
  · have hPop : (matterBlock ((W * D ^ s) * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) * (W * D ^ s)ᴴ) r r).trace = 0 := by
      rw [trace_matterBlock_eq_compressedEffect_trace]
      exact hAnnP.2 r
    rw [hConjP, matterBlock_conj_single] at hPop
    exact hPop
  · have hMat := hAnnP.1
    rw [hConjP] at hMat
    ext p q
    have he := congrFun (congrFun hMat p) q
    simp only [partialTraceRight, Matrix.sum_apply, Matrix.zero_apply] at he ⊢
    have hEq : ∑ r : Label B, (matterBlock W r i * Mp * (matterBlock W r j)ᴴ) p q =
        ∑ r : Label B, (W * (Mp ⊗ₖ Matrix.single i j (1 : ℂ)) * Wᴴ) (p, r) (q, r) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← matterBlock_conj_single]; rfl
    exact hEq.trans he
  · have hPop : (matterBlock ((W * Dᴴ ^ s) * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) * (W * Dᴴ ^ s)ᴴ) r r).trace = 0 := by
      rw [trace_matterBlock_eq_compressedEffect_trace]
      exact hAnnM.2 r
    rw [hConjM, matterBlock_conj_single] at hPop
    exact hPop
  · have hMat := hAnnM.1
    rw [hConjM] at hMat
    ext p q
    have he := congrFun (congrFun hMat p) q
    simp only [partialTraceRight, Matrix.sum_apply, Matrix.zero_apply] at he ⊢
    have hEq : ∑ r : Label B, (matterBlock W r i * Mm * (matterBlock W r j)ᴴ) p q =
        ∑ r : Label B, (W * (Mm ⊗ₖ Matrix.single i j (1 : ℂ)) * Wᴴ) (p, r) (q, r) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← matterBlock_conj_single]; rfl
    exact hEq.trans he

/-- **UNCONDITIONAL `False` EXIT — CROSS-ORDER `W * D^s` VIOLATION (Kills Resonant C4!):** -/
theorem ctx_strict_false_of_crossOrder_clock_violation (ctx : QuantumContext B)
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNoCross : ∀ i j : Label B, i.1 ≠ j.1 → H i j = 0)
    (W : Gate B) (hW : W ∈ ctx.G)
    (i j : Label B) (hij : i.1 ≠ j.1) (s : ℕ)
    (hViol :
      let C : Qubit → Matter := fun q => ctx.LA q ⊗ₖ ctx.LB q
      let Mp := (C i.1 ^ s) * ctx.ω.matrix * (C j.1 ^ s)ᴴ
      let Mm := ((C i.1 ^ s)ᴴ) * ctx.ω.matrix * (C j.1 ^ s)
      (∃ r : Label B, (matterBlock W r i * Mp * (matterBlock W r j)ᴴ).trace ≠ 0) ∨
      (∑ r : Label B, matterBlock W r i * Mp * (matterBlock W r j)ᴴ ≠ 0) ∨
      (∃ r : Label B, (matterBlock W r i * Mm * (matterBlock W r j)ᴴ).trace ≠ 0) ∨
      (∑ r : Label B, matterBlock W r i * Mm * (matterBlock W r j)ᴴ ≠ 0)) : False := by
  have hAnn := ctx_crossOrder_clock_annihilation ctx H hKern hNoCross W hW i j hij s
  rcases hViol with ⟨r, hr⟩ | hMp | ⟨r, hr⟩ | hMm
  · exact hr (hAnn.1 r)
  · exact hMp hAnn.2.1
  · exact hr (hAnn.2.2.1 r)
  · exact hMm hAnn.2.2.2

/-! ## Section 4: Exact Comparison `ω_±` Block Annihilation & Vanishing-Contrast → `Φ_T(H) = 0` -/

/-- Exact comparison block-orthogonality on output order `0` and output order `1`:
`∑_{r.1=0} T_{r,i}ᴴ T_{r,j} ω = δ_{i,j} * (1/2) (ω + f i • K ω)` and
`∑_{r.1=1} T_{r,i}ᴴ T_{r,j} ω = δ_{i,j} * (1/2) (ω - f i • K ω)`. -/
theorem ctx_reached_comparison_block_order_sums (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (i j : Label B) :
    (∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = 0),
        (matterBlock ctx.T r i)ᴴ * matterBlock ctx.T r j) * ctx.ω.matrix =
      (if i = j then ((2 : ℂ)⁻¹) • (ctx.ω.matrix + f i • (K * ctx.ω.matrix)) else 0) ∧
    (∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = 1),
        (matterBlock ctx.T r i)ᴴ * matterBlock ctx.T r j) * ctx.ω.matrix =
      (if i = j then ((2 : ℂ)⁻¹) • (ctx.ω.matrix - f i • (K * ctx.ω.matrix)) else 0) := by
  have hUnit := (ctx.hG_unit ctx.T ctx.hT_mem).1
  have hSumAll : ∑ r : Label B, (matterBlock ctx.T r i)ᴴ * matterBlock ctx.T r j =
      if i = j then (1 : Matter) else 0 := by
    have hBlk := congrArg (fun M : Gate B => matterBlock M i j) hUnit
    dsimp only at hBlk
    rw [matterBlock_mul] at hBlk
    have hL : (∑ r : Label B, (matterBlock ctx.T r i)ᴴ * matterBlock ctx.T r j) =
        ∑ r : Label B, matterBlock ctx.Tᴴ i r * matterBlock ctx.T r j := by
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
    rw [hL, hBlk]
    ext p q
    by_cases hij : i = j
    · subst hij; simp [matterBlock, Matrix.one_apply]
    · simp [matterBlock, hij]
  have hDiff : (∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = 0),
        (matterBlock ctx.T r i)ᴴ * matterBlock ctx.T r j) -
      (∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = 1),
        (matterBlock ctx.T r i)ᴴ * matterBlock ctx.T r j) =
      matterBlock (reachedOrderReflection ctx) i j := by
    have hSplit : ∀ g : Label B → Matter,
        ∑ r : Label B, g r =
          (∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = 0), g r) +
          (∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = 1), g r) := by
      intro g
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Label B => r.1 = 0)]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases qubit_eq_zero_or_one r.1 with hr | hr <;> simp [hr]
    have hJ : matterBlock (reachedOrderReflection ctx) i j =
        ∑ r : Label B, (if r.1 = 0 then (1 : ℂ) else -1) •
          ((matterBlock ctx.T r i)ᴴ * matterBlock ctx.T r j) := by
      dsimp only [reachedOrderReflection]
      rw [matterBlock_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [matterBlock_mul, Finset.sum_eq_single r]
      · have hWh : matterBlock ctx.Tᴴ i r = (matterBlock ctx.T r i)ᴴ := by
          ext p q; simp [matterBlock, Matrix.conjTranspose_apply]
        have hZ : matterBlock (outputOrderSign (M := Label B) Prod.fst) r r =
            (if r.1 = 0 then (1 : ℂ) else -1) • (1 : Matter) := by
          ext p q
          by_cases hpq : p = q <;> by_cases hr : r.1 = 0 <;>
            simp [matterBlock, outputOrderSign, hpq, hr]
        rw [hWh, hZ, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      · intro k _ hkr
        have hZ0 : matterBlock (outputOrderSign (M := Label B) Prod.fst) k r = 0 := by
          ext p q; simp [matterBlock, outputOrderSign, hkr]
        rw [hZ0, Matrix.mul_zero]
      · intro h0; exact (h0 (Finset.mem_univ r)).elim
    rw [hJ, hSplit]
    have h0 : ∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = 0),
        (if r.1 = 0 then (1 : ℂ) else -1) • ((matterBlock ctx.T r i)ᴴ * matterBlock ctx.T r j) =
        ∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = 0),
          (matterBlock ctx.T r i)ᴴ * matterBlock ctx.T r j := by
      refine Finset.sum_congr rfl fun r hr => ?_
      simp [(Finset.mem_filter.mp hr).2]
    have h1 : ∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = 1),
        (if r.1 = 0 then (1 : ℂ) else -1) • ((matterBlock ctx.T r i)ᴴ * matterBlock ctx.T r j) =
        -(∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = 1),
          (matterBlock ctx.T r i)ᴴ * matterBlock ctx.T r j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr1 : r.1 = 1 := (Finset.mem_filter.mp hr).2
      simp [hr1]
    rw [h0, h1, sub_eq_add_neg]
  have hJom : matterBlock (reachedOrderReflection ctx) i j * ctx.ω.matrix =
      if i = j then f i • (K * ctx.ω.matrix) else 0 := by
    have hBlk := congrArg (fun M : Gate B => matterBlock M i j) hCompare
    dsimp only at hBlk
    rw [matterBlock_mul, matterBlock_kronecker] at hBlk
    have hL : (∑ k : Label B, matterBlock (reachedOrderReflection ctx) i k *
        matterBlock (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) k j) =
        matterBlock (reachedOrderReflection ctx) i j * ctx.ω.matrix := by
      rw [Finset.sum_eq_single j]
      · rw [matterBlock_kronecker]; simp
      · intro k _ hkj; rw [matterBlock_kronecker, Matrix.one_apply_ne hkj]; simp
      · intro h0; exact (h0 (Finset.mem_univ j)).elim
    rw [hL] at hBlk
    rw [hBlk]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  let S0 := ∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = 0),
    (matterBlock ctx.T r i)ᴴ * matterBlock ctx.T r j
  let S1 := ∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = 1),
    (matterBlock ctx.T r i)ᴴ * matterBlock ctx.T r j
  have hAdd : S0 + S1 = if i = j then (1 : Matter) else 0 := by
    rw [← hSumAll]
    dsimp only [S0, S1]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Label B => r.1 = 0)]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases qubit_eq_zero_or_one r.1 with hr | hr <;> simp [hr]
  have hSub : (S0 - S1) * ctx.ω.matrix = if i = j then f i • (K * ctx.ω.matrix) else 0 := by
    rw [hDiff, hJom]
  have hAddOm : (S0 + S1) * ctx.ω.matrix = if i = j then ctx.ω.matrix else 0 := by
    rw [hAdd]; split_ifs <;> simp
  have h2S0 : (2 : ℂ) • (S0 * ctx.ω.matrix) = (S0 + S1) * ctx.ω.matrix + (S0 - S1) * ctx.ω.matrix := by
    rw [Matrix.add_mul, Matrix.sub_mul]
    ext p q; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sub_apply]; ring
  have h2S1 : (2 : ℂ) • (S1 * ctx.ω.matrix) = (S0 + S1) * ctx.ω.matrix - (S0 - S1) * ctx.ω.matrix := by
    rw [Matrix.add_mul, Matrix.sub_mul]
    ext p q; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sub_apply]; ring
  have hCancel (A C : Matter) (h : (2 : ℂ) • A = C) : A = ((2 : ℂ)⁻¹) • C := by
    rw [← h, smul_smul]; norm_num
  constructor
  · change S0 * ctx.ω.matrix = _
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      apply hCancel
      rw [h2S0, hAddOm, hSub]
      simp
    · simp only [hij, ite_false]
      have h0 : S0 * ctx.ω.matrix = ((2 : ℂ)⁻¹) • (0 : Matter) :=
        hCancel _ _ (by rw [h2S0, hAddOm, hSub]; simp [hij])
      simpa using h0
  · change S1 * ctx.ω.matrix = _
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      apply hCancel
      rw [h2S1, hAddOm, hSub]
      simp
    · simp only [hij, ite_false]
      have h0 : S1 * ctx.ω.matrix = ((2 : ℂ)⁻¹) • (0 : Matter) :=
        hCancel _ _ (by rw [h2S1, hAddOm, hSub]; simp [hij])
      simpa using h0

/-- Weighted comparison `ω_+ = (1/2) (ω + K ω)` and `ω_- = (1/2) (ω - K ω)`. -/
def omegaPlus (ctx : QuantumContext B) (K : Matter) : Matter :=
  ((2 : ℂ)⁻¹) • (ctx.ω.matrix + K * ctx.ω.matrix)

def omegaMinus (ctx : QuantumContext B) (K : Matter) : Matter :=
  ((2 : ℂ)⁻¹) • (ctx.ω.matrix - K * ctx.ω.matrix)

theorem omegaPlus_mul_omegaMinus_eq_zero (ctx : QuantumContext B) (K : Matter)
    (hComm : Commute K ctx.ω.matrix) (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix) :
    omegaPlus ctx K * omegaMinus ctx K = 0 := by
  unfold omegaPlus omegaMinus
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  suffices h0 : (ctx.ω.matrix + K * ctx.ω.matrix) * (ctx.ω.matrix - K * ctx.ω.matrix) = 0 by
    rw [h0, smul_zero]
  have hMid : ctx.ω.matrix * (K * ctx.ω.matrix) = (K * ctx.ω.matrix) * ctx.ω.matrix := by
    rw [← Matrix.mul_assoc, hComm.eq.symm, Matrix.mul_assoc]
  have hSq2 : (K * ctx.ω.matrix) * (K * ctx.ω.matrix) = ctx.ω.matrix * ctx.ω.matrix := by
    calc (K * ctx.ω.matrix) * (K * ctx.ω.matrix)
        = K * (ctx.ω.matrix * K) * ctx.ω.matrix := by simp only [Matrix.mul_assoc]
      _ = K * (K * ctx.ω.matrix) * ctx.ω.matrix := by rw [← hComm.eq]
      _ = (K * K * ctx.ω.matrix) * ctx.ω.matrix := by simp only [Matrix.mul_assoc]
      _ = ctx.ω.matrix * ctx.ω.matrix := by rw [hSq]
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hMid, hSq2]
  abel

private theorem omegaPlus_isHermitian (ctx : QuantumContext B) (K : Matter)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix) :
    (omegaPlus ctx K).IsHermitian := by
  unfold omegaPlus
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul, ctx.ω.positive.isHermitian.eq, hK.eq, ← hComm.eq]
  simp

private theorem omegaMinus_isHermitian (ctx : QuantumContext B) (K : Matter)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix) :
    (omegaMinus ctx K).IsHermitian := by
  unfold omegaMinus
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, ctx.ω.positive.isHermitian.eq, hK.eq, ← hComm.eq]
  simp

private theorem star_mul_self_re_eq_normSq (z : ℂ) : (star z * z).re = Complex.normSq z := by
  have h := Complex.mul_conj z
  rw [mul_comm] at h
  have hre := congrArg Complex.re h
  simpa [Complex.star_def] using hre

private theorem star_mul_self_im_eq_zero (z : ℂ) : (star z * z).im = 0 := by
  have h := Complex.mul_conj z
  rw [mul_comm] at h
  have him := congrArg Complex.im h
  simpa [Complex.star_def] using him

private theorem trace_conjTranspose_mul_self_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : CMatrix ι ι) : (Mᴴ * M).trace = 0 ↔ M = 0 := by
  constructor
  · intro hTr
    have hRe : (Mᴴ * M).trace.re = 0 := by rw [hTr]; rfl
    have hSum : ∑ i : ι, ∑ j : ι, Complex.normSq (M j i) = 0 := by
      have hEq : (Mᴴ * M).trace.re = ∑ i : ι, ∑ j : ι, Complex.normSq (M j i) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          star_mul_self_re_eq_normSq (M j i)
      rwa [← hEq]
    have hZero : ∀ i j : ι, Complex.normSq (M j i) = 0 := by
      intro i j
      have h1 : ∑ k : ι, Complex.normSq (M k i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
          Finset.sum_nonneg (fun b _ => Complex.normSq_nonneg _))).mp hSum i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
        Complex.normSq_nonneg _)).mp h1 j (Finset.mem_univ j)
    ext j i
    exact Complex.normSq_eq_zero.mp (hZero i j)
  · rintro rfl; simp

private theorem matBlock_mul_eq_zero_of_sum_sq_zero (ctx : QuantumContext B)
    (q : Qubit) (i r : Label B) (hrq : r.1 = q) (ωs : Matter) (hωH : ωs.IsHermitian)
    (hSqZero : (∑ k ∈ Finset.univ.filter (fun k : Label B => k.1 = q),
      (matterBlock ctx.T k i)ᴴ * matterBlock ctx.T k i) * (ωs * ωs) = 0) :
    matterBlock ctx.T r i * ωs = 0 := by
  have hTr0 : (∑ k ∈ Finset.univ.filter (fun k : Label B => k.1 = q),
      ((matterBlock ctx.T k i * ωs)ᴴ * (matterBlock ctx.T k i * ωs))).trace = 0 := by
    have hFac : (∑ k ∈ Finset.univ.filter (fun k : Label B => k.1 = q),
        ((matterBlock ctx.T k i * ωs)ᴴ * (matterBlock ctx.T k i * ωs))).trace =
        ((∑ k ∈ Finset.univ.filter (fun k : Label B => k.1 = q),
          (matterBlock ctx.T k i)ᴴ * matterBlock ctx.T k i) * (ωs * ωs)).trace := by
      rw [Matrix.trace_sum, Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.conjTranspose_mul, hωH.eq, Matrix.mul_assoc ωs, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hFac, hSqZero, Matrix.trace_zero]
  have hReSum : ∑ k ∈ Finset.univ.filter (fun k : Label B => k.1 = q),
      (((matterBlock ctx.T k i * ωs)ᴴ * (matterBlock ctx.T k i * ωs)).trace).re = 0 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, hTr0]; rfl
  have hNN : ∀ k ∈ Finset.univ.filter (fun k : Label B => k.1 = q),
      0 ≤ (((matterBlock ctx.T k i * ωs)ᴴ * (matterBlock ctx.T k i * ωs)).trace).re := by
    intro k _
    have hEq : (((matterBlock ctx.T k i * ωs)ᴴ * (matterBlock ctx.T k i * ωs)).trace).re =
        ∑ a : Path, ∑ b : Path, Complex.normSq ((matterBlock ctx.T k i * ωs) b a) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        star_mul_self_re_eq_normSq ((matterBlock ctx.T k i * ωs) b a)
    rw [hEq]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hrMem : r ∈ Finset.univ.filter (fun k : Label B => k.1 = q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrq⟩
  have hrRe0 := (Finset.sum_eq_zero_iff_of_nonneg hNN).mp hReSum r hrMem
  have hrIm0 : (((matterBlock ctx.T r i * ωs)ᴴ * (matterBlock ctx.T r i * ωs)).trace).im = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.im_sum]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      star_mul_self_im_eq_zero ((matterBlock ctx.T r i * ωs) b a)
  exact (trace_conjTranspose_mul_self_eq_zero_iff _).mp (Complex.ext hrRe0 hrIm0)

/-- **EXACT `ω_+` / `ω_-` BLOCK ANNIHILATION ON MISMATCHED `(r.1, f i)`:**
For EVERY `r, i : Label B`:
- If `(r.1 = 1 ∧ f i = 1)` or `(r.1 = 0 ∧ f i = -1)`, then `matterBlock ctx.T r i * omegaPlus ctx K = 0`!
- If `(r.1 = 0 ∧ f i = 1)` or `(r.1 = 1 ∧ f i = -1)`, then `matterBlock ctx.T r i * omegaMinus ctx K = 0`! -/
theorem matterBlock_mul_omegaPlusMinus_eq_zero_of_mismatch (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (r i : Label B) :
    ((r.1 = 1 ∧ f i = 1) ∨ (r.1 = 0 ∧ f i = -1) →
      matterBlock ctx.T r i * omegaPlus ctx K = 0) ∧
    ((r.1 = 0 ∧ f i = 1) ∨ (r.1 = 1 ∧ f i = -1) →
      matterBlock ctx.T r i * omegaMinus ctx K = 0) := by
  have hBlks := ctx_reached_comparison_block_order_sums ctx K f hCompare i i
  have hOrth := omegaPlus_mul_omegaMinus_eq_zero ctx K hComm hSq
  have hOrth' : omegaMinus ctx K * omegaPlus ctx K = 0 := by
    have hH := congrArg Matrix.conjTranspose hOrth
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero,
      (omegaPlus_isHermitian ctx K hK hComm).eq, (omegaMinus_isHermitian ctx K hK hComm).eq] at hH
    exact hH
  have hOmDecomp : ctx.ω.matrix = omegaPlus ctx K + omegaMinus ctx K := by
    unfold omegaPlus omegaMinus
    rw [← smul_add]
    have h2 : (ctx.ω.matrix + K * ctx.ω.matrix) + (ctx.ω.matrix - K * ctx.ω.matrix) =
        (2 : ℂ) • ctx.ω.matrix := by
      ext p q; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [h2, smul_smul]; norm_num
  have hOmP_eq : ctx.ω.matrix * omegaPlus ctx K = omegaPlus ctx K * omegaPlus ctx K := by
    conv_lhs => rw [hOmDecomp]
    rw [Matrix.add_mul, hOrth', add_zero]
  have hOmM_eq : ctx.ω.matrix * omegaMinus ctx K = omegaMinus ctx K * omegaMinus ctx K := by
    conv_lhs => rw [hOmDecomp]
    rw [Matrix.add_mul, hOrth, zero_add]
  have hOmP_H := omegaPlus_isHermitian ctx K hK hComm
  have hOmM_H := omegaMinus_isHermitian ctx K hK hComm
  constructor
  · rintro (⟨hr1, hfi⟩ | ⟨hr0, hfi⟩)
    · apply matBlock_mul_eq_zero_of_sum_sq_zero ctx 1 i r hr1 (omegaPlus ctx K) hOmP_H
      have hS1 := hBlks.2
      simp only [ite_true, hfi, one_smul] at hS1
      rw [← hOmP_eq, ← Matrix.mul_assoc, hS1]; exact hOrth'
    · apply matBlock_mul_eq_zero_of_sum_sq_zero ctx 0 i r hr0 (omegaPlus ctx K) hOmP_H
      have hS0 := hBlks.1
      simp only [ite_true, hfi, neg_smul, one_smul, ← sub_eq_add_neg] at hS0
      rw [← hOmP_eq, ← Matrix.mul_assoc, hS0]; exact hOrth'
  · rintro (⟨hr0, hfi⟩ | ⟨hr1, hfi⟩)
    · apply matBlock_mul_eq_zero_of_sum_sq_zero ctx 0 i r hr0 (omegaMinus ctx K) hOmM_H
      have hS0 := hBlks.1
      simp only [ite_true, hfi, one_smul] at hS0
      rw [← hOmM_eq, ← Matrix.mul_assoc, hS0]; exact hOrth
    · apply matBlock_mul_eq_zero_of_sum_sq_zero ctx 1 i r hr1 (omegaMinus ctx K) hOmM_H
      have hS1 := hBlks.2
      simp only [ite_true, hfi, neg_smul, one_smul, sub_neg_eq_add] at hS1
      rw [← hOmM_eq, ← Matrix.mul_assoc, hS1]; exact hOrth

/-- Positive-`f` and negative-`f` sign-projected blocks of `H`. -/
def HPos (f : Label B → ℂ) (H : BusMat B) : BusMat B :=
  fun i j => if f i = 1 ∧ f j = 1 then H i j else 0

def HNeg (f : Label B → ℂ) (H : BusMat B) : BusMat B :=
  fun i j => if f i = -1 ∧ f j = -1 then H i j else 0

private theorem HPos_add_HNeg (ctx : QuantumContext B)
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    H = HPos f H + HNeg f H := by
  ext i j
  simp only [Matrix.add_apply, HPos, HNeg]
  rcases hf i with hi | hi <;> rcases hf j with hj | hj
  · simp [hi, hj]; norm_num
  · have hZero := strict_H_eq_zero_of_f_ne ctx H hKern K f hf hK hComm hSq hCompare
      i j (by rw [hi, hj]; norm_num)
    simp [hi, hj, hZero]
  · have hZero := strict_H_eq_zero_of_f_ne ctx H hKern K f hf hK hComm hSq hCompare
      i j (by rw [hi, hj]; norm_num)
    simp [hi, hj, hZero]
  · simp [hi, hj]; norm_num

omit [Nonempty B] in
private theorem diagF_mul_HPos (f : Label B → ℂ) (H : BusMat B) :
    Matrix.diagonal f * HPos f H = HPos f H := by
  ext i j
  simp only [Matrix.diagonal_mul, HPos]
  by_cases h : f i = 1 ∧ f j = 1
  · simp [h]
  · simp [h]

omit [Nonempty B] in
private theorem diagF_mul_HNeg (f : Label B → ℂ) (H : BusMat B) :
    Matrix.diagonal f * HNeg f H = -(HNeg f H) := by
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.neg_apply, HNeg]
  by_cases h : f i = -1 ∧ f j = -1
  · simp [h]
  · simp [h]

omit [DecidableEq B] [Nonempty B] in
private theorem HPos_mul_HNeg_eq_zero (f : Label B → ℂ) (H : BusMat B) :
    HPos f H * HNeg f H = 0 := by
  ext i j
  simp only [Matrix.mul_apply, HPos, HNeg, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : f k = 1
  · simp [hk]; norm_num
  · simp [hk]

omit [DecidableEq B] [Nonempty B] in
private theorem HNeg_mul_HPos_eq_zero (f : Label B → ℂ) (H : BusMat B) :
    HNeg f H * HPos f H = 0 := by
  ext i j
  simp only [Matrix.mul_apply, HPos, HNeg, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : f k = 1
  · simp [hk]; norm_num
  · simp [hk]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem HPos_isHermitian {f : Label B → ℂ} {H : BusMat B} (hH : H.IsHermitian) :
    (HPos f H).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, HPos]
  have hHij : star (H j i) = H i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i) j
  by_cases h : f i = 1 ∧ f j = 1
  · simp [h, hHij]
  · have h' : ¬ (f j = 1 ∧ f i = 1) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
    simp [h, h']

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem HNeg_isHermitian {f : Label B → ℂ} {H : BusMat B} (hH : H.IsHermitian) :
    (HNeg f H).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, HNeg]
  have hHij : star (H j i) = H i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i) j
  by_cases h : f i = -1 ∧ f j = -1
  · simp [h, hHij]
  · have h' : ¬ (f j = -1 ∧ f i = -1) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
    simp [h, h']

omit [Nonempty B] in
private theorem trace_hermitian_sq_ne_zero {M : BusMat B} (hM : M.IsHermitian) (hne : M ≠ 0) :
    (M * M).trace ≠ 0 := by
  intro h0
  have h1 : (Mᴴ * M).trace = 0 := by rw [hM.eq]; exact h0
  exact hne ((trace_conjTranspose_mul_self_eq_zero_iff M).mp h1)

/-- **VANISHING `F_0^T` → `K ω`-WEIGHTED KERNEL ANNIHILATION (ARBITRARY `K`):**
Whenever `∀ X ∈ Ker_T, orderResolvedReadout ctx ctx.T X 0 = 0` (automatic from
`fullContrastSpan ctx = ⊥`), `terminalMatterOf ctx (K * ctx.ω.matrix) (Matrix.diagonal f * X) = 0`
for EVERY `X ∈ Ker_T`, and in particular `terminalMatterOf ctx (K * ctx.ω.matrix) (Matrix.single i j 1) = 0`
for EVERY `i ≠ j` with `H j i = 0`. -/
theorem terminalMatterOf_K_vanishes_on_kernel_of_vanishing_T_contrast (ctx : QuantumContext B)
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hVanishT : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
      orderResolvedReadout ctx ctx.T X 0 = 0) :
    (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
      terminalMatterOf ctx (K * ctx.ω.matrix) (Matrix.diagonal f * X) = 0) ∧
    (∀ i j : Label B, i ≠ j → H j i = 0 →
      terminalMatterOf ctx (K * ctx.ω.matrix) (Matrix.single i j (1 : ℂ)) = 0) := by
  have hMain : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
      terminalMatterOf ctx (K * ctx.ω.matrix) (Matrix.diagonal f * X) = 0 := by
    intro X hX
    have hHalf := orderResolvedReadout_T_eq_half_sum ctx K f hCompare X
    have hT0 : terminalMatter ctx X = 0 := (ctx.hAnn ctx.T ctx.hT_mem X hX).1
    have hF0 := hVanishT X hX
    rw [hF0, hT0, zero_add] at hHalf
    have h2 : (2 : ℂ) • (0 : Matter) =
        (2 : ℂ) • (((2 : ℂ)⁻¹) • terminalMatterOf ctx (K * ctx.ω.matrix) (Matrix.diagonal f * X)) :=
      congrArg (fun M : Matter => (2 : ℂ) • M) hHalf
    rw [smul_zero, smul_smul] at h2
    norm_num at h2
    exact h2.symm
  refine ⟨hMain, fun i j hij hHji => ?_⟩
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single i j (1 : ℂ)) := by
    rw [hKern]
    refine ⟨fun k => ?_, by simp [Matrix.trace_mul_single, hHji]⟩
    by_cases hki : i = k
    · subst hki; simp [Ne.symm hij]
    · simp [hki]
  have hEq := hMain _ hX
  have hFMul : Matrix.diagonal f * Matrix.single i j (1 : ℂ) = f i • Matrix.single i j (1 : ℂ) := by
    ext r c
    by_cases hri : i = r
    · subst hri
      by_cases hcj : j = c
      · subst hcj; simp
      · simp [hcj]
    · simp [hri]
  rw [hFMul] at hEq
  have hSmul : terminalMatterOf ctx (K * ctx.ω.matrix) (f i • Matrix.single i j (1 : ℂ)) =
      f i • terminalMatterOf ctx (K * ctx.ω.matrix) (Matrix.single i j (1 : ℂ)) := by
    ext p q
    simp only [terminalMatterOf, partialTraceRight, Matrix.kronecker_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [hSmul] at hEq
  have hfi_ne : f i ≠ 0 := by rcases hf i with h | h <;> rw [h] <;> norm_num
  exact (smul_eq_zero.mp hEq).resolve_left hfi_ne

/-- **VANISHING `F_0^T` + SCALAR `K` + TWO-SIGN-ACTIVE `H` ⇒ `Φ_T(H) = 0` UNCONDITIONALLY!**
On ANY strict no-cross-order context where `∀ X ∈ Ker_T, F_0^T(X) = 0` (automatic whenever
`fullContrastSpan ctx = ⊥`), `K * ω = ± ω`, and BOTH `f`-sign sectors of `H` are nonzero
(`HPos f H ≠ 0 ∧ HNeg f H ≠ 0`), the explicit kernel probe
`X_0 = Tr(HNeg^2) • HPos - Tr(HPos^2) • HNeg ∈ Ker_T` forces `terminalMatter ctx H = 0`! -/
theorem terminalMatter_H_eq_zero_of_vanishing_T_contrast_twoSign (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hVanishT : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
      orderResolvedReadout ctx ctx.T X 0 = 0)
    (hScalarK : K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix)
    (hPosNe : HPos f H ≠ 0) (hNegNe : HNeg f H ≠ 0) :
    terminalMatter ctx H = 0 := by
  let Hp := HPos f H
  let Hm := HNeg f H
  have hHsplit : H = Hp + Hm := HPos_add_HNeg ctx H hKern K f hf hK hComm hSq hCompare
  have hHpH : Hp.IsHermitian := HPos_isHermitian hH
  have hHmH : Hm.IsHermitian := HNeg_isHermitian hH
  have hTp : (Hp * Hp).trace ≠ 0 := trace_hermitian_sq_ne_zero hHpH hPosNe
  have hTm : (Hm * Hm).trace ≠ 0 := trace_hermitian_sq_ne_zero hHmH hNegNe
  let α : ℂ := (Hm * Hm).trace
  let β : ℂ := (Hp * Hp).trace
  let X0 : BusMat B := α • Hp - β • Hm
  have hX0_kern : InQuantumShadowKernel ctx.ω.matrix ctx.T X0 := by
    rw [hKern]
    refine ⟨fun i => ?_, ?_⟩
    · simp only [X0, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Hp, Hm, HPos, HNeg, hd i,
        ite_self, mul_zero, sub_self]
    · rw [hHsplit]
      have hMul : (Hp + Hm) * (α • Hp - β • Hm) = α • (Hp * Hp) - β • (Hm * Hm) := by
        rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.mul_smul, Matrix.mul_smul, HPos_mul_HNeg_eq_zero, HNeg_mul_HPos_eq_zero]
        simp [sub_eq_add_neg]
      rw [hMul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [α, β]; ring
  have hKVan := (terminalMatterOf_K_vanishes_on_kernel_of_vanishing_T_contrast ctx H hKern K f hf
    hCompare hVanishT).1 X0 hX0_kern
  have hFX0 : Matrix.diagonal f * X0 = α • Hp + β • Hm := by
    dsimp only [X0]
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, diagF_mul_HPos, diagF_mul_HNeg,
      smul_neg, sub_neg_eq_add]
  have hPhiFX0 : terminalMatter ctx (Matrix.diagonal f * X0) = 0 := by
    rcases hScalarK with hK1 | hKm1
    · rw [hK1] at hKVan; exact hKVan
    · rw [hKm1] at hKVan
      have hNeg : terminalMatterOf ctx (-ctx.ω.matrix) (Matrix.diagonal f * X0) =
          -(terminalMatter ctx (Matrix.diagonal f * X0)) := by
        have hKronNeg : (-ctx.ω.matrix) ⊗ₖ (Matrix.diagonal f * X0) =
            -(ctx.ω.matrix ⊗ₖ (Matrix.diagonal f * X0)) := by
          ext ⟨p, r⟩ ⟨q, c⟩; simp [Matrix.kroneckerMap_apply]
        ext p q
        simp [terminalMatterOf, terminalMatter, partialTraceRight, hKronNeg, Finset.sum_neg_distrib]
      rw [hNeg] at hKVan
      exact neg_eq_zero.mp hKVan
  have hTrH_ne : (H * H).trace ≠ 0 := trace_hermitian_sq_ne_zero hH hne
  let c : ℂ := (2 * α * β) / (H * H).trace
  have hc_ne : c ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hTm) hTp) hTrH_ne
  let Y : BusMat B := (Matrix.diagonal f * X0) - c • H
  have hY_kern : InQuantumShadowKernel ctx.ω.matrix ctx.T Y := by
    rw [hKern]
    refine ⟨fun i => ?_, ?_⟩
    · dsimp only [Y]; rw [hFX0]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Hp, Hm, HPos, HNeg, hd i, ite_self, mul_zero, add_zero, sub_self]
    · rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      have hHFX0 : (H * (Matrix.diagonal f * X0)).trace = 2 * α * β := by
        rw [hFX0, hHsplit]
        have hMul : (Hp + Hm) * (α • Hp + β • Hm) = α • (Hp * Hp) + β • (Hm * Hm) := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
            Matrix.mul_smul, Matrix.mul_smul, HPos_mul_HNeg_eq_zero, HNeg_mul_HPos_eq_zero]
          simp
        rw [hMul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
        dsimp only [α, β]; ring
      rw [hHFX0]
      dsimp only [c]
      rw [div_mul_cancel₀ _ hTrH_ne, sub_self]
  have hPhiY : terminalMatter ctx Y = 0 := (ctx.hAnn ctx.T ctx.hT_mem Y hY_kern).1
  have hLin : terminalMatter ctx Y =
      terminalMatter ctx (Matrix.diagonal f * X0) - c • terminalMatter ctx H := by
    have hKronSub : ctx.ω.matrix ⊗ₖ Y =
        (ctx.ω.matrix ⊗ₖ (Matrix.diagonal f * X0)) - c • (ctx.ω.matrix ⊗ₖ H) := by
      ext ⟨p, r⟩ ⟨q, s⟩
      simp only [Y, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    ext p q
    simp only [terminalMatter, partialTraceRight, hKronSub, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hLin, hPhiFX0, zero_sub, neg_eq_zero] at hPhiY
  exact (smul_eq_zero.mp hPhiY).resolve_left hc_ne

/-- **VANISHING `F_0^T` + SCALAR `K` + TWO-SIGN-ACTIVE `H` + DIAGONAL `11/1000` PPT ⇒ `0 ≤ phaseDetF`:**
Eliminates the `t * c(v)` phase term identically (`Φ_T(H) = 0`), closing `0 ≤ phaseDetF` for
EVERY density `ρ` whenever every diagonal input `Φ_T(E_{ii})` satisfies `0 ≤ F(e_i, 0)`! -/
theorem phaseDetF_nonneg_of_vanishing_T_contrast_twoSign_diag_ppt (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hVanishT : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
      orderResolvedReadout ctx ctx.T X 0 = 0)
    (hScalarK : K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix)
    (hPosNe : HPos f H ≠ 0) (hNegNe : HNeg f H ≠ 0)
    (ρ : Density (Label B))
    (hDiagNN : ∀ i : Label B, ∀ v : Path → ℂ, star v ⬝ᵥ v = 1 → 0 ≤ diagQuadCoeff ctx i v) :
    0 ≤ (phaseDetF ctx H (diagVec ρ.matrix) (phaseCoord H ρ.matrix) (11 / 1000)).re := by
  have hPhiH0 := terminalMatter_H_eq_zero_of_vanishing_T_contrast_twoSign ctx H hH hd hne hKern
    K f hf hK hComm hSq hCompare hVanishT hScalarK hPosNe hNegNe
  refine phaseDetF_nonneg_of_actual_quadForm_nonneg ctx H hH hd hne hKern ρ fun v hv => ?_
  have hC0 : phaseQuadCoeff ctx H v = 0 := by
    unfold phaseQuadCoeff
    have hPT0 : Classification.partialTranspose (terminalMatter ctx H) = 0 := by
      rw [hPhiH0]; ext ⟨a, b⟩ ⟨c, d⟩; rfl
    rw [hPT0]
    simp
  rw [hC0, mul_zero, add_zero]
  refine Finset.sum_nonneg fun i _ =>
    mul_nonneg (posSemidef_diag_nonneg ρ.matrix ρ.positive i).1 (hDiagNN i v hv)

/-! ## Section 5: Master Bridge & Same-Layout Consumer Export (`11 / 1000`) -/

/-- **ROUND-2 MASTER BRIDGE INTO FROZEN CONSUMER (`NoCrossPhaseDet.lean:1596`):**
Strictly shrinks Module #183's remaining `|B| ≥ 3`, non-constant-`f`, disconnected-order-sector
callback by adding ALL genuinely new Round-2 uniform `4 × 4` contrast, non-resonant correlated
collapse, cross-order `W * D^s` resonant annihilation, and two-sign vanishing-contrast `Φ_T(H) = 0`
closures directly into `0 ≤ (phaseDetF ctx H (diagVec ρ) (phaseCoord H ρ) (11 / 1000)).re`! -/
theorem phaseDetF_nonneg_of_vanishing_contrast_close (ctx : QuantumContext B)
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
      -- New Round-2 Full 4x4 / Purely-Correlated Contrast Exits (works even when mA=0, mB=0!):
      (∃ F ∈ fullContrastSpan ctx, ∃ s : ℕ,
        ¬ Commute (signedClockPowPos ctx s) F ∨ ¬ Commute (signedClockPowNeg ctx s) F) ∨
      (ClocksNonResonant ctx ∧ 2 ≤ Module.finrank ℂ (corrContrastSpan ctx)) ∨
      (ClocksNonResonant ctx ∧ 4 ≤ Module.finrank ℂ (fullContrastSpan ctx)) ∨
      (ClocksNonResonant ctx ∧
        (∃ s : ℕ,
          (¬ Commute (relativeClockA ctx) ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s) ∧
            (((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s).trace ≠ 0 ∨
              (((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s).trace ≠ 0))) ∨
          (¬ Commute (relativeClockA ctx) (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ) ∧
            ((ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ).trace ≠ 0 ∨
              ((ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ).trace ≠ 0))) ∨
          (¬ Commute (relativeClockB ctx) ((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s) ∧
            (((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s).trace ≠ 0 ∨
              (((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s).trace ≠ 0))) ∨
          (¬ Commute (relativeClockB ctx) (ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ) ∧
            ((ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ).trace ≠ 0 ∨
              ((ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ).trace ≠ 0)))) ∧
        ∃ C ∈ corrContrastSpan ctx, C ≠ 0) ∨
      -- New Round-2 Cross-Order W * D^s Exit (closes resonant clocks C4!):
      (∃ W ∈ ctx.G, ∃ i j : Label B, i.1 ≠ j.1 ∧ ∃ s : ℕ,
        let C : Qubit → Matter := fun q => ctx.LA q ⊗ₖ ctx.LB q
        let Mp := (C i.1 ^ s) * ctx.ω.matrix * (C j.1 ^ s)ᴴ
        let Mm := ((C i.1 ^ s)ᴴ) * ctx.ω.matrix * (C j.1 ^ s)
        (∃ r : Label B, (matterBlock W r i * Mp * (matterBlock W r j)ᴴ).trace ≠ 0) ∨
        (∑ r : Label B, matterBlock W r i * Mp * (matterBlock W r j)ᴴ ≠ 0) ∨
        (∃ r : Label B, (matterBlock W r i * Mm * (matterBlock W r j)ᴴ).trace ≠ 0) ∨
        (∑ r : Label B, matterBlock W r i * Mm * (matterBlock W r j)ᴴ ≠ 0)) ∨
      -- New Round-2 Vanishing-Contrast Two-Sign-Active H -> Phi_T(H)=0 Closure:
      ((∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
          orderResolvedReadout ctx ctx.T X 0 = 0) ∧
        (K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) ∧
        HPos f H ≠ 0 ∧ HNeg f H ≠ 0 ∧
        (∀ i : Label B, ∀ v : Path → ℂ, star v ⬝ᵥ v = 1 → 0 ≤ diagQuadCoeff ctx i v)) ∨
      -- Inherited Module #183 One-Site Contrast Exits & Actual-Density Margin:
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
  rcases hExit hSplit with
    ⟨F, hF, s, hNC⟩ | ⟨hNR, hDimC⟩ | ⟨hNR, hDimF⟩ | ⟨hNR, hNC, C, hC, hneC⟩ |
    ⟨W, hW, i, j, hij, s, hViol⟩ | ⟨hVan, hScK, hHp, hHm, hDiag⟩ | hMod183
  · exact (ctx_strict_false_of_fullContrast_noncomm_signedPow ctx F hF s hNC).elim
  · exact (ctx_strict_false_of_nonResonant_corr_finrank_ge_two ctx hNR hDimC).elim
  · exact (ctx_strict_false_of_nonResonant_full_finrank_ge_four ctx hNR hDimF).elim
  · exact (ctx_strict_false_of_nonResonant_corr_nonzero ctx hNR hNC C hC hneC).elim
  · exact (ctx_strict_false_of_crossOrder_clock_violation ctx H hKern hNoCross W hW i j hij s hViol).elim
  · exact phaseDetF_nonneg_of_vanishing_T_contrast_twoSign_diag_ppt ctx H hH hd hne hKern
      K f hf hK hComm hSq hCompare hVan hScK hHp hHm ρ hDiag
  · exact phaseDetF_nonneg_of_graded_contrast_or_native_margin ctx H hH hd hne hKern hNoCross
      K f hf hOpp hK hComm hSq hCompare ρ (fun _ => hMod183)

/-- **ROUND-2 HEADLINE SAME-LAYOUT CONSUMER EXPORT (`iggi_nocross_vanishing_contrast_close`):**
Extracts the SAME layout `(rest, hrest, e, hOrder, ctx, primitiveLetters, wordLetters, temporalLetters)`
and exact reached comparison `(K, f)` on that layout, returning
`¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` at literal `11 / 1000`
via frozen Module #147 (`ctx_not_gie_of_phaseDetF_nonneg`)! -/
theorem iggi_nocross_vanishing_contrast_close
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
              (∃ F ∈ fullContrastSpan ctx, ∃ s : ℕ,
                ¬ Commute (signedClockPowPos ctx s) F ∨ ¬ Commute (signedClockPowNeg ctx s) F) ∨
              (ClocksNonResonant ctx ∧ 2 ≤ Module.finrank ℂ (corrContrastSpan ctx)) ∨
              (ClocksNonResonant ctx ∧ 4 ≤ Module.finrank ℂ (fullContrastSpan ctx)) ∨
              (ClocksNonResonant ctx ∧
                (∃ s : ℕ,
                  (¬ Commute (relativeClockA ctx) ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s) ∧
                    (((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s).trace ≠ 0 ∨
                      (((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s).trace ≠ 0))) ∨
                  (¬ Commute (relativeClockA ctx) (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ) ∧
                    ((ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ).trace ≠ 0 ∨
                      ((ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ).trace ≠ 0))) ∨
                  (¬ Commute (relativeClockB ctx) ((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s) ∧
                    (((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s).trace ≠ 0 ∨
                      (((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s).trace ≠ 0))) ∨
                  (¬ Commute (relativeClockB ctx) (ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ) ∧
                    ((ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ).trace ≠ 0 ∨
                      ((ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ).trace ≠ 0)))) ∧
                ∃ C ∈ corrContrastSpan ctx, C ≠ 0) ∨
              (∃ W ∈ ctx.G, ∃ i j : Label (Fin rest), i.1 ≠ j.1 ∧ ∃ s : ℕ,
                let C : Qubit → Matter := fun q => ctx.LA q ⊗ₖ ctx.LB q
                let Mp := (C i.1 ^ s) * ctx.ω.matrix * (C j.1 ^ s)ᴴ
                let Mm := ((C i.1 ^ s)ᴴ) * ctx.ω.matrix * (C j.1 ^ s)
                (∃ r : Label (Fin rest), (matterBlock W r i * Mp * (matterBlock W r j)ᴴ).trace ≠ 0) ∨
                (∑ r : Label (Fin rest), matterBlock W r i * Mp * (matterBlock W r j)ᴴ ≠ 0) ∨
                (∃ r : Label (Fin rest), (matterBlock W r i * Mm * (matterBlock W r j)ᴴ).trace ≠ 0) ∨
                (∑ r : Label (Fin rest), matterBlock W r i * Mm * (matterBlock W r j)ᴴ ≠ 0)) ∨
              ((∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
                  orderResolvedReadout ctx ctx.T X 0 = 0) ∧
                (K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) ∧
                HPos f H ≠ 0 ∧ HNeg f H ≠ 0 ∧
                (∀ i : Label (Fin rest), ∀ v : Path → ℂ, star v ⬝ᵥ v = 1 →
                  0 ≤ diagQuadCoeff ctx i v)) ∨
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
  have hF := phaseDetF_nonneg_of_vanishing_contrast_close ctx H hH hd hne hKern hNoCross
    K f hf hOpp hK hComm hSq hCompare (m.point.mediator.reindex e)
    (fun hSplit => hExit ⟨by simpa [Fintype.card_fin] using hSplit.1, hSplit.2⟩)
  exact ctx_not_gie_of_phaseDetF_nonneg m ctx H hH hd hne hKern
    (m.point.mediator.reindex e) hOut.symm hF

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossVanishingContrastClose
