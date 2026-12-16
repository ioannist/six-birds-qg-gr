import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIArbitraryWordClose

/-! # Unified Full-Slice Submodules (`S7`), Right-Clock Conjugation (`S7-Clock`), Cross-Site Factor-Column Pullback (`S7-Cross`), and Single-Edge `S_A = 0` Column Factorization (`S8`) for `V2.V.ROWS.Q.2.IGGI_A`

**Wave:** `WAVE-20261202B-IGGI-A-UNIFORM-EXIT-NEON` (Round 4)
**Leaf:** `V2.V.ROWS.Q.2.IGGI_A` (`w = 8.0`)
**Route:** `ROUTE-IGGI-A-SIGNED-CLOCK-CAPTURE`

## Architecture & Scope (ZERO Custom `hBranch` Wrapper Callbacks, ZERO Standalone `D_A` / `D_B`)

Directly addresses both Round-3 open obligations identified by independent Codex review:
1. **Section 1 — Canonical Maximal Full-Slice Submodules (`fullSliceASpan ctx`, `fullSliceBSpan ctx`, `S7`):**
   - Defines `fullSliceASpan ctx := { M : QMat | ∀ E : QMat, M ⊗ₖ E ∈ operatorKernelSpan ctx }` and
     `fullSliceBSpan ctx := { M : QMat | ∀ E : QMat, E ⊗ₖ M ∈ operatorKernelSpan ctx }`.
   - Proves strict containment `siteASubgroupSpan ctx ≤ fullSliceASpan ctx`,
     `siteBSubgroupSpan ctx ≤ fullSliceBSpan ctx`, and exact `A ↔ B` swap symmetry
     `fullSliceBSpan ctx = fullSliceASpan ctx.swap`.
   - Proves ALL 6 unconditional contradiction laws on `fullSliceASpan` & `fullSliceBSpan`:
     - **`S7-Rank-A/B`:** `finrank (fullSliceASpan ctx) + operatorSchmidtRank ctx ≤ 4` (exact rank-nullity),
     - **`S7-Full-A/B`:** `operatorSchmidtRank ctx = 4 ∧ fullSliceASpan ctx ≠ ⊥ → False`,
     - **`S7-Slice-A/B`:** `eigenUnit U 1 0 ∈ fullSliceASpan ctx → False` (arbitrary-rank `ω`),
     - **`S7-PosDef-A/B`:** `∃ M ∈ fullSliceASpan ctx, M.PosDef → False` (including `1 ∈ fullSliceASpan → False`),
     - **`S7-Burnside-A/B`:** non-commuting commutators in `fullSliceASpan ctx → False`.

2. **Section 2 — Right-Clocked Extension (`S7-Clock`: `W * D^n ∈ ctx.G`) & Commuting-Clock Vandermonde Isolation:**
   - Proves the general right-clock identity `operatorEffect_mul_sharedTemporalOp_pow` for ANY `W : Gate B`
     and any sector-pure `X` on `(c_i, c_j)`, yielding:
     - `rightClock_orderKraus_mem_fullSliceASpan` & `rightClock_orderKraus_mem_fullSliceBSpan`:
       `((ctx.LA c_j)^n)ᴴ * (K^(0) + K^(1)) * (ctx.LA c_i)^n ∈ fullSliceASpan ctx` (using ONLY
       `W = (localLiftA g)ᴴ * D^n ∈ ctx.G` — ZERO standalone `D_A`/`D_B`!),
     - Closes ALL 3 Round-4 low-`r_op` misaligned resonant controls (`ResLowRk2_RotMisaligned_XX/ZZ/Tilt`,
       outside ALL 9 prior exits `U1..S6`) by jumping `rk(fullSliceBSpan)` from `2/4` to `4/4` (`1 ∈ fullSliceBSpan`)!
   - Proves `ctx_false_of_commuting_clock_crossOrder_diag_A` / `_B` (`S7-Clock-Comm-Diag`):
     from literal `ctx.hLA_sim` + `ctx.hTO_not_same_ray_A`, commuting clocks force `γ = α₁ / α₀ ∉ {1, -1}`
     (`3` distinct Vandermonde eigenvalues `{1, γ, γ⁻¹}`), isolating `eigenUnit U_A 0 0` and
     `eigenUnit U_A 1 1` from `n = 0, 1, 2` → `1 ∈ fullSliceASpan ctx` → **`False` for EVERY `ω`**!

3. **Section 3 — Cross-Site Factor-Column Pullback (`S7-Cross`: `L_A(g_A) * L_B(g_B) * D^n ∈ ctx.G`):**
   - Defines `HasFactoredColumn (g : SiteGate B) (i : Label B) (u : Label B → ℂ) (U : QMat)`
     (covering every monomial, block-factored, and bus-factored column).
   - Proves `crossSite_factorColumnPullback_mem_fullSliceASpan` & `_B` (and monomial specializations):
     whenever `g_B ∈ G_B` has factored columns at `i, j` (`Matrix.single i j 1 ∈ ker_T`),
     `((ctx.LA j.1)^n)ᴴ * (∑ p, (∑ s, u_j s • g_A(p, s))ᴴ * Z * (∑ r, u_i r • g_A(p, r))) * (ctx.LA i.1)^n ∈ fullSliceASpan ctx`!
   - Closes ALL 5 genuine `S_A = S_B = 0` strict-B2 cross-order charts (`SA0_SB0_MonZ_A03_SwapZ_*` across
     `r_op = 4, 2` and aligned/rotated clocks, ALL outside `U1..S6`!) unconditionally!

4. **Section 4 — Structural Theorem for `siteASubgroupSpan = ⊥` (`S8` Single-Edge Column Factorization):**
   - Proves `siteASubgroupSpan_eq_bot_implies_colVec_orthog`: `siteASubgroupSpan ctx = ⊥` forces strict
     orthogonality of column subspaces `colSpace g i ⊥ colSpace g j` for every non-edge `H i j = 0`.
   - Proves `singleEdge_siteASubgroupSpan_eq_bot_implies_nonEdge_colFactored` (and Site-B mirror):
     for any single-edge `H` on `{x, y}` with `siteASubgroupSpan ctx = ⊥`, EVERY `g ∈ G_A` is
     unitarily column-factored (`HasFactoredColumn g k u U` with `Uᴴ * U = 1 ∧ U * Uᴴ = 1`)
     at EVERY non-edge label `k ∉ {x, y}` — directly feeding `S7-Cross`!

5. **Section 5 — Direct Standalone Unconditional Chart-Level Consumer Returns (`11/1000`, ZERO `hBranch`):**
   - Exports 12 standalone unconditional theorems discharging
     `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` with ZERO `hBranch` callbacks.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIUniformExit

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR12Close HeadlineShadowGQuantumB2NativeR12Master
open HeadlineShadowGQuantumB2NativeR1MixedFinish
open HeadlineShadowGQuantumB2NativeR1OnePureComplete
open HeadlineShadowGQuantumB2NativeR1OnePureLetterRigid
open HeadlineShadowGQuantumB2NativeR1OnePureCloseAll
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
open HeadlineShadowGQuantumB2NativeR2IGGIPrefixGram hiding siteBlock
open HeadlineShadowGQuantumB2NativeR2IGGISignedClockCapture
open HeadlineShadowGQuantumB2NativeR2IGGISignedClockUniform
open HeadlineShadowGQuantumB2NativeR2IGGIArbitraryWordClose

open private matterBlock from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private inQuantumShadowKernel_swap_iff from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close

private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)

private theorem qctx_swap_swap {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) : ctx.swap.swap = ctx := by
  cases ctx with
  | mk ω hSep LA LB hLA_u hLB_u hLA_s hLB_s hTOp hTOa hTOb G hGu hG1 hGm hGa hD T hTm hAnn =>
    simp only [QuantumContext.swap]
    congr 1

private theorem swapWholeMatrix_localLiftA {B : Type} [Fintype B] [DecidableEq B]
    (g : SiteGate B) : swapWholeMatrix (localLiftA g) = localLiftB g := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp [swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply,
    HeadlineShadowGQFTExclusion.localLiftA_apply, HeadlineShadowGQFTExclusion.localLiftB_apply]

private theorem swapWholeMatrix_localLiftB {B : Type} [Fintype B] [DecidableEq B]
    (g : SiteGate B) : swapWholeMatrix (localLiftB g) = localLiftA g := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp [swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply,
    HeadlineShadowGQFTExclusion.localLiftA_apply, HeadlineShadowGQFTExclusion.localLiftB_apply]

private theorem localLiftA_mem_G_swap_iff {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (g : SiteGate B) :
    localLiftA g ∈ ctx.swap.G ↔ localLiftB g ∈ ctx.G := by
  change swapWholeMatrix (localLiftA g) ∈ ctx.G ↔ localLiftB g ∈ ctx.G
  rw [swapWholeMatrix_localLiftA]

private theorem localLiftB_mem_G_swap_iff {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (g : SiteGate B) :
    localLiftB g ∈ ctx.swap.G ↔ localLiftA g ∈ ctx.G := by
  change swapWholeMatrix (localLiftB g) ∈ ctx.G ↔ localLiftA g ∈ ctx.G
  rw [swapWholeMatrix_localLiftB]

/-! ## Section 1: Unified Maximal Full-Slice Submodules (`fullSliceASpan` / `fullSliceBSpan`, `S7`) -/

section FullSliceSubmodules

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **Canonical Maximal Site-A Full-Slice Submodule (`fullSliceASpan ctx ⊆ M₂(ℂ)`):**
All `M : QMat` whose ENTIRE tensor slice `M ⊗ₖ E` (`∀ E : QMat`) lies in `operatorKernelSpan ctx`.
Strictly contains `siteASubgroupSpan ctx`, all right-clocked orbits (`S7-Clock`), and all
cross-site factor-column pullbacks (`S7-Cross`). -/
def fullSliceASpan (ctx : QuantumContext B) : Submodule ℂ QMat where
  carrier := { M : QMat | ∀ E : QMat, M ⊗ₖ E ∈ operatorKernelSpan ctx }
  zero_mem' E := by
    have hZ : (0 : QMat) ⊗ₖ E = 0 := by ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply]
    rw [hZ]
    exact (operatorKernelSpan ctx).zero_mem
  add_mem' {M₁ M₂} h1 h2 E := by
    have hA : (M₁ + M₂) ⊗ₖ E = M₁ ⊗ₖ E + M₂ ⊗ₖ E := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply, add_mul]
    rw [hA]
    exact (operatorKernelSpan ctx).add_mem (h1 E) (h2 E)
  smul_mem' c {M} hM E := by
    rw [Matrix.smul_kronecker]
    exact (operatorKernelSpan ctx).smul_mem c (hM E)

/-- **Canonical Maximal Site-B Full-Slice Submodule (`fullSliceBSpan ctx ⊆ M₂(ℂ)`):**
All `M : QMat` whose ENTIRE tensor slice `E ⊗ₖ M` (`∀ E : QMat`) lies in `operatorKernelSpan ctx`. -/
def fullSliceBSpan (ctx : QuantumContext B) : Submodule ℂ QMat where
  carrier := { M : QMat | ∀ E : QMat, E ⊗ₖ M ∈ operatorKernelSpan ctx }
  zero_mem' E := by
    have hZ : E ⊗ₖ (0 : QMat) = 0 := by ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply]
    rw [hZ]
    exact (operatorKernelSpan ctx).zero_mem
  add_mem' {M₁ M₂} h1 h2 E := by
    have hA : E ⊗ₖ (M₁ + M₂) = E ⊗ₖ M₁ + E ⊗ₖ M₂ := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply, mul_add]
    rw [hA]
    exact (operatorKernelSpan ctx).add_mem (h1 E) (h2 E)
  smul_mem' c {M} hM E := by
    rw [Matrix.kronecker_smul]
    exact (operatorKernelSpan ctx).smul_mem c (hM E)

/-- Exact `A ↔ B` mirror identity `fullSliceBSpan ctx = fullSliceASpan ctx.swap`. -/
theorem fullSliceBSpan_eq_fullSliceASpan_swap (ctx : QuantumContext B) :
    fullSliceBSpan ctx = fullSliceASpan ctx.swap := by
  ext M
  constructor
  · intro hM E
    have hSw := swapPathMatrix_mem_operatorKernelSpan_swap ctx (hM E)
    have hMat : swapPathMatrix (E ⊗ₖ M) = M ⊗ₖ E := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp [swapPathMatrix, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, mul_comm]
    rwa [hMat] at hSw
  · intro hM E
    have hSw := swapPathMatrix_mem_operatorKernelSpan_swap ctx.swap (hM E)
    have hMat : swapPathMatrix (M ⊗ₖ E) = E ⊗ₖ M := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp [swapPathMatrix, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, mul_comm]
    rw [hMat] at hSw
    have hEq := qctx_swap_swap ctx
    rwa [hEq] at hSw

/-- `siteASubgroupSpan ctx ≤ fullSliceASpan ctx` (strict generalization of `S4`). -/
theorem siteASubgroupSpan_le_fullSliceASpan (ctx : QuantumContext B) :
    siteASubgroupSpan ctx ≤ fullSliceASpan ctx :=
  fun _ hM E => siteASubgroupSpan_kronecker_mem_operatorKernelSpan ctx hM E

/-- `siteBSubgroupSpan ctx ≤ fullSliceBSpan ctx` (strict generalization of `S4`). -/
theorem siteBSubgroupSpan_le_fullSliceBSpan (ctx : QuantumContext B) :
    siteBSubgroupSpan ctx ≤ fullSliceBSpan ctx :=
  fun _ hM E => siteBSubgroupSpan_kronecker_mem_operatorKernelSpan ctx hM E

/-- Every element of `fullSliceASpan ctx` lies in `ker (marginalMapA ctx)`. -/
theorem fullSliceASpan_le_ker_marginalMapA (ctx : QuantumContext B) :
    fullSliceASpan ctx ≤ LinearMap.ker (marginalMapA ctx) := by
  intro M hM
  rw [LinearMap.mem_ker]
  ext E
  exact ctx_operatorKernelSpan_trace_zero ctx (hM E)

/-- **EXACT OPERATOR-SCHMIDT RANK-NULLITY BOUND (`S7-Rank-A`):**
`finrank (fullSliceASpan ctx) + operatorSchmidtRank ctx ≤ 4` unconditionally! -/
theorem fullSliceASpan_finrank_add_opSchmidtRank_le_four (ctx : QuantumContext B) :
    Module.finrank ℂ (fullSliceASpan ctx) + operatorSchmidtRank ctx ≤ 4 := by
  have hLe : Module.finrank ℂ (fullSliceASpan ctx) ≤
      Module.finrank ℂ (LinearMap.ker (marginalMapA ctx)) :=
    Submodule.finrank_mono (fullSliceASpan_le_ker_marginalMapA ctx)
  have hRN := LinearMap.finrank_range_add_finrank_ker (marginalMapA ctx)
  have hDimQ : Module.finrank ℂ QMat = 4 := by
    simp [QMat, CMatrix, Module.finrank_matrix]
  rw [hDimQ] at hRN
  change Module.finrank ℂ (fullSliceASpan ctx) + Module.finrank ℂ (LinearMap.range (marginalMapA ctx)) ≤ 4
  omega

/-- **EXACT OPERATOR-SCHMIDT RANK-NULLITY BOUND (`S7-Rank-B`):**
`finrank (fullSliceBSpan ctx) + operatorSchmidtRank ctx.swap ≤ 4` unconditionally! -/
theorem fullSliceBSpan_finrank_add_opSchmidtRank_le_four (ctx : QuantumContext B) :
    Module.finrank ℂ (fullSliceBSpan ctx) + operatorSchmidtRank ctx.swap ≤ 4 := by
  rw [fullSliceBSpan_eq_fullSliceASpan_swap]
  exact fullSliceASpan_finrank_add_opSchmidtRank_le_four ctx.swap

/-- **UNCONDITIONAL `S7-Rank-A` EXCLUSION:** -/
theorem ctx_false_of_fullSliceASpan_rank_gt (ctx : QuantumContext B)
    (hGt : 4 < Module.finrank ℂ (fullSliceASpan ctx) + operatorSchmidtRank ctx) :
    False := by
  have hLe := fullSliceASpan_finrank_add_opSchmidtRank_le_four ctx
  omega

/-- **UNCONDITIONAL `S7-Rank-B` EXCLUSION:** -/
theorem ctx_false_of_fullSliceBSpan_rank_gt (ctx : QuantumContext B)
    (hGt : 4 < Module.finrank ℂ (fullSliceBSpan ctx) + operatorSchmidtRank ctx.swap) :
    False := by
  have hLe := fullSliceBSpan_finrank_add_opSchmidtRank_le_four ctx
  omega

/-- **UNCONDITIONAL `S7-Full-A` EXCLUSION (`operatorSchmidtRank ctx = 4` + ANY nonzero `M ∈ fullSliceASpan ctx`):** -/
theorem ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceA (ctx : QuantumContext B)
    (hFull : operatorSchmidtRank ctx = 4)
    {M : QMat} (hMem : M ∈ fullSliceASpan ctx) (hNe : M ≠ 0) :
    False := by
  have hPos : 0 < Module.finrank ℂ (fullSliceASpan ctx) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨M, hMem⟩, by simpa using hNe⟩
  exact ctx_false_of_fullSliceASpan_rank_gt ctx (by omega)

/-- **UNCONDITIONAL `S7-Full-B` EXCLUSION (`operatorSchmidtRank ctx.swap = 4` + ANY nonzero `M ∈ fullSliceBSpan ctx`):** -/
theorem ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceB (ctx : QuantumContext B)
    (hFull : operatorSchmidtRank ctx.swap = 4)
    {M : QMat} (hMem : M ∈ fullSliceBSpan ctx) (hNe : M ≠ 0) :
    False := by
  rw [fullSliceBSpan_eq_fullSliceASpan_swap] at hMem
  exact ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceA ctx.swap hFull hMem hNe

/-- **UNCONDITIONAL `S7-Slice-A` EXCLUSION (Arbitrary-Rank `ω`!):** -/
theorem ctx_false_of_eigenUnit_in_fullSliceASpan (ctx : QuantumContext B)
    (U : QMat) (lam : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hDiag : Uᴴ * relativeClockA ctx * U = Matrix.diagonal lam) (hlam : lam 0 ≠ lam 1)
    (hMem : eigenUnit U 1 0 ∈ fullSliceASpan ctx) :
    False :=
  ctx_false_of_eigenSlice_in_operatorKernelSpan_A ctx U lam hUl hUr hDiag hlam hMem

/-- **UNCONDITIONAL `S7-Slice-B` EXCLUSION (Arbitrary-Rank `ω`!):** -/
theorem ctx_false_of_eigenUnit_in_fullSliceBSpan (ctx : QuantumContext B)
    (U : QMat) (lam : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hDiag : Uᴴ * relativeClockB ctx * U = Matrix.diagonal lam) (hlam : lam 0 ≠ lam 1)
    (hMem : eigenUnit U 1 0 ∈ fullSliceBSpan ctx) :
    False :=
  ctx_false_of_eigenSlice_in_operatorKernelSpan_B ctx U lam hUl hUr hDiag hlam hMem

/-- **UNCONDITIONAL `S7-PosDef-A` EXCLUSION (Arbitrary-Rank `ω`, including `1 ∈ fullSliceASpan ctx`!):** -/
theorem ctx_false_of_posDef_in_fullSliceASpan (ctx : QuantumContext B)
    {M : QMat} (hMem : M ∈ fullSliceASpan ctx) (hPD : M.PosDef) :
    False :=
  ctx_false_of_posDef_in_operatorKernelSpan ctx (M ⊗ₖ (1 : QMat))
    (hPD.kronecker Matrix.PosDef.one) (hMem (1 : QMat))

/-- **UNCONDITIONAL `S7-PosDef-B` EXCLUSION (Arbitrary-Rank `ω`, including `1 ∈ fullSliceBSpan ctx`!):** -/
theorem ctx_false_of_posDef_in_fullSliceBSpan (ctx : QuantumContext B)
    {M : QMat} (hMem : M ∈ fullSliceBSpan ctx) (hPD : M.PosDef) :
    False :=
  ctx_false_of_posDef_in_operatorKernelSpan ctx ((1 : QMat) ⊗ₖ M)
    (Matrix.PosDef.one.kronecker hPD) (hMem (1 : QMat))

/-- **UNCONDITIONAL `S7-Top-A/B` EXCLUSION (`fullSliceASpan = ⊤` or `fullSliceBSpan = ⊤` → `False`):** -/
theorem ctx_false_of_one_in_fullSliceASpan (ctx : QuantumContext B)
    (h1 : (1 : QMat) ∈ fullSliceASpan ctx) : False :=
  ctx_false_of_posDef_in_fullSliceASpan ctx h1 Matrix.PosDef.one

theorem ctx_false_of_one_in_fullSliceBSpan (ctx : QuantumContext B)
    (h1 : (1 : QMat) ∈ fullSliceBSpan ctx) : False :=
  ctx_false_of_posDef_in_fullSliceBSpan ctx h1 Matrix.PosDef.one

/-- **UNCONDITIONAL `S7-Burnside-A` EXCLUSION:** -/
theorem ctx_false_of_noncommuting_commutators_in_fullSliceASpan (ctx : QuantumContext B)
    (A₁ A₂ : QMat) (hNonComm : A₁ * A₂ ≠ A₂ * A₁)
    (hM1 : ∀ X : QMat, A₁ * X - X * A₁ ∈ fullSliceASpan ctx)
    (hM2 : ∀ X : QMat, A₂ * X - X * A₂ ∈ fullSliceASpan ctx) :
    False := by
  have liftComm (K : QMat) (hK : ∀ Z : QMat, K * Z - Z * K ∈ fullSliceASpan ctx) :
      ∀ M : Matter, (K ⊗ₖ (1 : QMat)) * M - M * (K ⊗ₖ (1 : QMat)) ∈ operatorKernelSpan ctx := by
    intro M
    have hDecomp : M = ∑ a1 : Qubit, ∑ b1 : Qubit, ∑ a2 : Qubit, ∑ b2 : Qubit,
        M (a1, b1) (a2, b2) • (Matrix.single a1 a2 (1 : ℂ) ⊗ₖ Matrix.single b1 b2 (1 : ℂ)) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a1]
      · rw [Finset.sum_eq_single b1]
        · rw [Finset.sum_eq_single a2]
          · rw [Finset.sum_eq_single b2]
            · simp
            · intro b _ hb; simp [hb]
            · simp
          · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
          · simp
        · intro b _ hb
          exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => by simp [hb]
        · simp
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
          Finset.sum_eq_zero fun d _ => by simp [ha]
      · simp
    rw [hDecomp]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun a1 _ => Submodule.sum_mem _ fun b1 _ =>
      Submodule.sum_mem _ fun a2 _ => Submodule.sum_mem _ fun b2 _ => ?_
    rw [← smul_sub]
    refine (operatorKernelSpan ctx).smul_mem _ ?_
    have hKTerm : (K ⊗ₖ (1 : QMat)) * (Matrix.single a1 a2 (1 : ℂ) ⊗ₖ Matrix.single b1 b2 (1 : ℂ)) -
        (Matrix.single a1 a2 (1 : ℂ) ⊗ₖ Matrix.single b1 b2 (1 : ℂ)) * (K ⊗ₖ (1 : QMat)) =
        (K * Matrix.single a1 a2 (1 : ℂ) - Matrix.single a1 a2 (1 : ℂ) * K) ⊗ₖ
          Matrix.single b1 b2 (1 : ℂ) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      ext ⟨x1, y1⟩ ⟨x2, y2⟩
      simp [Matrix.kroneckerMap_apply, sub_mul]
    rw [hKTerm]
    exact hK (Matrix.single a1 a2 (1 : ℂ)) (Matrix.single b1 b2 (1 : ℂ))
  exact ctx_false_of_noncommuting_commutators_in_operatorKernelSpan_A ctx A₁ A₂ hNonComm
    (liftComm A₁ hM1) (liftComm A₂ hM2)

/-- **UNCONDITIONAL `S7-Burnside-B` EXCLUSION:** -/
theorem ctx_false_of_noncommuting_commutators_in_fullSliceBSpan (ctx : QuantumContext B)
    (B₁ B₂ : QMat) (hNonComm : B₁ * B₂ ≠ B₂ * B₁)
    (hM1 : ∀ X : QMat, B₁ * X - X * B₁ ∈ fullSliceBSpan ctx)
    (hM2 : ∀ X : QMat, B₂ * X - X * B₂ ∈ fullSliceBSpan ctx) :
    False := by
  rw [fullSliceBSpan_eq_fullSliceASpan_swap] at hM1 hM2
  exact ctx_false_of_noncommuting_commutators_in_fullSliceASpan ctx.swap B₁ B₂ hNonComm hM1 hM2

end FullSliceSubmodules

/-! ## Section 2: Right-Clocked Extension (`S7-Clock`: `W * D^n ∈ ctx.G`) & Commuting-Clock Vandermonde -/

section RightClockedExtension

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- A bus matrix `X : BusMat B` is **sector-pure on `(c_i, c_j)`** if every nonzero entry `X i j ≠ 0`
has `i.1 = c_i` and `j.1 = c_j`. In particular every non-edge single matrix unit `Matrix.single i j 1`
is automatically sector-pure on `(i.1, j.1)`. -/
def IsSectorPure (X : BusMat B) (c_i c_j : Qubit) : Prop :=
  ∀ i j : Label B, X i j ≠ 0 → i.1 = c_i ∧ j.1 = c_j

/-- Every non-edge matrix unit `Matrix.single i j (1 : ℂ)` (`i ≠ j`, `H j i = 0`) lies in
`InQuantumShadowKernel ctx.ω.matrix ctx.T` and is sector-pure on `(i.1, j.1)`. -/
theorem single_nonEdge_mem_kernel_and_sectorPure (ctx : QuantumContext B)
    (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ k, X k k = 0) ∧ (H * X).trace = 0)
    {i j : Label B} (hij : i ≠ j) (hHji : H j i = 0) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single i j (1 : ℂ)) ∧
      IsSectorPure (Matrix.single i j (1 : ℂ)) i.1 j.1 := by
  refine ⟨(hk _).mpr ⟨?_, ?_⟩, ?_⟩
  · intro k
    by_cases hki : k = i
    · subst hki; simp [Ne.symm hij]
    · simp [Ne.symm hki]
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp [hHji]
      · intro k _ hki; simp [Ne.symm hki]
      · simp
    · intro k _ hkj
      exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hkj]
    · simp
  · intro a b hab
    by_contra hNot
    have hZ : Matrix.single i j (1 : ℂ) a b = 0 := by
      simp only [Matrix.single_apply]
      split_ifs with hEq
      · exfalso; exact hNot ⟨by rw [hEq.1], by rw [hEq.2]⟩
      · rfl
    exact hab hZ

omit [Nonempty B] in
/-- Power of `sharedTemporalOp LA LB` is strictly block-diagonal with `(LA c)^n ⊗ₖ (LB c)^n` on sector `c`. -/
theorem sharedTemporalOp_pow_apply (LA LB : Qubit → QMat) :
    ∀ (n : ℕ) (p1 p2 : Path) (m1 m2 : Label B),
      ((sharedTemporalOp LA LB) ^ n) (p1, m1) (p2, m2) =
        if m1 = m2 then (((LA m1.1) ^ n) ⊗ₖ ((LB m1.1) ^ n)) p1 p2 else 0
  | 0, p1, p2, m1, m2 => by
      simp only [pow_zero, Matrix.one_apply, Prod.mk.injEq, Matrix.kroneckerMap_apply]
      by_cases hm : m1 = m2
      · subst hm
        rcases p1 with ⟨a1, b1⟩; rcases p2 with ⟨a2, b2⟩
        by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
      · simp [hm]
  | n + 1, p1, p2, m1, m2 => by
      rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
      have ih := sharedTemporalOp_pow_apply LA LB n
      have hD_apply (q1 q2 : Path) (r1 r2 : Label B) :
          sharedTemporalOp LA LB (q1, r1) (q2, r2) =
            if r1 = r2 then (LA r1.1 ⊗ₖ LB r1.1) q1 q2 else 0 := by
        simp [sharedTemporalOp, Matrix.add_apply, Matrix.kroneckerMap_apply,
          orderProj, Matrix.diagonal_apply]
        by_cases hr : r1 = r2
        · subst hr
          have h01 : r1.1 = 0 ∨ r1.1 = 1 := by generalize r1.1 = c; fin_cases c <;> simp
          rcases h01 with h0 | h1
          · simp [h0]
          · simp [h1]
        · simp [hr]
      by_cases hm : m1 = m2
      · subst hm
        rw [Finset.sum_comm, Finset.sum_eq_single m1]
        · simp only [↓reduceIte]
          have hStep :
              ∑ q : Path, ((((LA m1.1) ^ n) ⊗ₖ ((LB m1.1) ^ n)) p1 q) * ((LA m1.1 ⊗ₖ LB m1.1) q p2) =
                (((LA m1.1) ^ (n + 1)) ⊗ₖ ((LB m1.1) ^ (n + 1))) p1 p2 := by
            change ((((LA m1.1) ^ n) ⊗ₖ ((LB m1.1) ^ n)) * (LA m1.1 ⊗ₖ LB m1.1)) p1 p2 = _
            rw [← Matrix.mul_kronecker_mul, ← pow_succ, ← pow_succ]
          rw [← hStep]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [ih p1 q m1 m1, hD_apply q p2 m1 m1]
          simp
        · intro r _ hrm
          exact Finset.sum_eq_zero fun q _ => by
            rw [ih p1 q m1 r, if_neg (Ne.symm hrm), zero_mul]
        · simp
      · simp only [if_neg hm]
        refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => ?_
        rw [ih p1 q m1 r, hD_apply q p2 r m2]
        by_cases h1 : m1 = r
        · subst h1; simp [hm]
        · simp [h1]

omit [Nonempty B] in
/-- Exact matter-block formula for `W * D^n`:
`matterBlock (W * D^n) p i = matterBlock W p i * ((LA i.1)^n ⊗ₖ (LB i.1)^n)`. -/
theorem matterBlock_mul_sharedTemporalOp_pow (LA LB : Qubit → QMat)
    (W : Gate B) (n : ℕ) (p i : Label B) :
    matterBlock (W * (sharedTemporalOp LA LB) ^ n) p i =
      matterBlock W p i * (((LA i.1) ^ n) ⊗ₖ ((LB i.1) ^ n)) := by
  ext x y
  simp only [matterBlock, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_comm,
    Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [sharedTemporalOp_pow_apply]
    simp
  · intro r _ hri
    exact Finset.sum_eq_zero fun q _ => by
      rw [sharedTemporalOp_pow_apply, if_neg hri, mul_zero]
  · simp

/-- Power of a unitary `U` satisfies `(U^n)ᴴ * U^n = 1` and `U^n * (U^n)ᴴ = 1`. -/
private theorem unitary_pow_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : CMatrix ι ι) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) :
    ∀ n : ℕ, (U ^ n)ᴴ * U ^ n = 1 ∧ U ^ n * (U ^ n)ᴴ = 1
  | 0 => by simp
  | n + 1 => by
      obtain ⟨hl, hr⟩ := unitary_pow_unitary U hUl hUr n
      refine ⟨?_, ?_⟩
      · calc (U ^ (n + 1))ᴴ * U ^ (n + 1)
            = Uᴴ * ((U ^ n)ᴴ * U ^ n) * U := by
                rw [pow_succ, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hl, Matrix.mul_one, hUl]
      · calc U ^ (n + 1) * (U ^ (n + 1))ᴴ
            = U ^ n * (U * Uᴴ) * (U ^ n)ᴴ := by
                rw [pow_succ, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hUr, Matrix.mul_one, hr]

/-- Membership `(sharedTemporalOp ctx.LA ctx.LB)^n ∈ ctx.G` directly from `ctx.hD_mem`, `ctx.hG_one`, `ctx.hG_mul`. -/
theorem sharedTemporalOp_pow_mem_G (ctx : QuantumContext B) :
    ∀ n : ℕ, (sharedTemporalOp ctx.LA ctx.LB) ^ n ∈ ctx.G
  | 0 => by simpa using ctx.hG_one
  | n + 1 => by
      rw [pow_succ]
      exact ctx.hG_mul _ (sharedTemporalOp_pow_mem_G ctx n) _ ctx.hD_mem

omit [Nonempty B] in
/-- Exact block formula for `operatorEffect W X (M ⊗ₖ 1)`. -/
private theorem operatorEffect_matter_eq_sum_ue (W : Gate B) (X : BusMat B) (M : Matter) :
    operatorEffect W X (M ⊗ₖ (1 : BusMat B)) =
      ∑ i : Label B, ∑ j : Label B, X i j •
        ∑ p : Label B, (matterBlock W p j)ᴴ * M * matterBlock W p i := by
  simp only [operatorEffect]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ext x y
  change (Wᴴ * (M ⊗ₖ (1 : BusMat B)) * W) (x, j) (y, i) =
    (∑ p : Label B, (matterBlock W p j)ᴴ * M * matterBlock W p i) x y
  simp only [Matrix.sum_apply, Matrix.mul_apply]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
  trans ∑ p : Label B, ∑ q : Path, ∑ r : Path,
      star (W (r, p) (x, j)) * M r q * W (q, p) (y, i)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_comm]
    rw [Finset.sum_mul, Finset.sum_eq_single p]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    · intro p' _ hp'
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun r _ => by
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp']
    · simp
  · refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Matrix.conjTranspose_apply, matterBlock]

omit [Nonempty B] in
/-- **GENERAL RIGHT-CLOCK IDENTITY (`operatorEffect_mul_sharedTemporalOp_pow`):**
For ANY `W : Gate B`, ANY sector-pure `X` on `(c_i, c_j)`, ANY `n : ℕ`, and ANY `M : Matter`:
`operatorEffect (W * D^n) X (M ⊗ 1) =
  ((LA c_j)^n ⊗ (LB c_j)^n)ᴴ * operatorEffect W X (M ⊗ 1) * ((LA c_i)^n ⊗ (LB c_i)^n)`. -/
theorem operatorEffect_mul_sharedTemporalOp_pow (LA LB : Qubit → QMat)
    (W : Gate B) (X : BusMat B) (c_i c_j : Qubit) (hPure : IsSectorPure X c_i c_j)
    (n : ℕ) (M : Matter) :
    operatorEffect (W * (sharedTemporalOp LA LB) ^ n) X (M ⊗ₖ (1 : BusMat B)) =
      (((LA c_j) ^ n) ⊗ₖ ((LB c_j) ^ n))ᴴ * operatorEffect W X (M ⊗ₖ (1 : BusMat B)) *
        (((LA c_i) ^ n) ⊗ₖ ((LB c_i) ^ n)) := by
  rw [operatorEffect_matter_eq_sum_ue, operatorEffect_matter_eq_sum_ue]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hXij : X i j = 0
  · simp [hXij]
  · obtain ⟨hci, hcj⟩ := hPure i j hXij
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [matterBlock_mul_sharedTemporalOp_pow, matterBlock_mul_sharedTemporalOp_pow,
      hci, hcj, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- **UNCONDITIONAL RIGHT-CLOCKED SITE-A SUBGROUP LAW (`S7-Clock-A`):**
For ANY `localLiftA g ∈ ctx.G`, ANY sector-pure `X ∈ ker_T` on `(c_i, c_j)`, ANY `n : ℕ`, and ANY `Z : QMat`:
`((ctx.LA c_j)^n)ᴴ * (orderKrausMap g X 0 Z + orderKrausMap g X 1 Z) * (ctx.LA c_i)^n ∈ fullSliceASpan ctx`!
Uses ONLY `W = (localLiftA g)ᴴ * D^n ∈ ctx.G` (ZERO standalone `D_A`/`D_B`). -/
theorem rightClock_orderKraus_mem_fullSliceASpan (ctx : QuantumContext B)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (c_i c_j : Qubit) (hPure : IsSectorPure X c_i c_j) (n : ℕ) (Z : QMat) :
    ((ctx.LA c_j) ^ n)ᴴ * (orderKrausMap g X 0 Z + orderKrausMap g X 1 Z) * (ctx.LA c_i) ^ n ∈
      fullSliceASpan ctx := by
  intro E
  let E' : QMat := (ctx.LB c_j) ^ n * E * ((ctx.LB c_i) ^ n)ᴴ
  let W : Gate B := (localLiftA g)ᴴ * (sharedTemporalOp ctx.LA ctx.LB) ^ n
  have hW : W ∈ ctx.G :=
    ctx.hG_mul _ (ctx.hG_adj _ hg) _ (sharedTemporalOp_pow_mem_G ctx n)
  have hMem : operatorEffect W X ((Z ⊗ₖ E') ⊗ₖ (1 : BusMat B)) ∈ operatorKernelSpan ctx := by
    have hObs : (Z ⊗ₖ E') ⊗ₖ (1 : BusMat B) =
        ((Z ⊗ₖ E') ⊗ₖ (1 : BusMat B)) + ((1 : Matter) ⊗ₖ Matrix.diagonal (fun _ => 0)) := by simp
    rw [hObs]
    exact Submodule.subset_span ⟨(⟨W, hW⟩, ⟨X, hX⟩, Z ⊗ₖ E', fun _ => 0), rfl⟩
  have hEval :
      operatorEffect W X ((Z ⊗ₖ E') ⊗ₖ (1 : BusMat B)) =
        (((ctx.LA c_j) ^ n)ᴴ * (orderKrausMap g X 0 Z + orderKrausMap g X 1 Z) * (ctx.LA c_i) ^ n) ⊗ₖ E := by
    rw [show W = (localLiftA g)ᴴ * (sharedTemporalOp ctx.LA ctx.LB) ^ n from rfl,
      operatorEffect_mul_sharedTemporalOp_pow ctx.LA ctx.LB _ X c_i c_j hPure n (Z ⊗ₖ E'),
      operatorEffect_liftA_adj_kron g X Z E',
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    congr 1
    have hBj := (unitary_pow_unitary (ctx.LB c_j) (ctx.hLB_unit c_j).1 (ctx.hLB_unit c_j).2 n).1
    have hBi := (unitary_pow_unitary (ctx.LB c_i) (ctx.hLB_unit c_i).1 (ctx.hLB_unit c_i).2 n).2
    calc ((ctx.LB c_j) ^ n)ᴴ * ((ctx.LB c_j) ^ n * E * ((ctx.LB c_i) ^ n)ᴴ) * (ctx.LB c_i) ^ n
        = (((ctx.LB c_j) ^ n)ᴴ * (ctx.LB c_j) ^ n) * E * (((ctx.LB c_i) ^ n)ᴴ * (ctx.LB c_i) ^ n) := by
            simp only [Matrix.mul_assoc]
      _ = E := by
            have hBiL := (unitary_pow_unitary (ctx.LB c_i) (ctx.hLB_unit c_i).1 (ctx.hLB_unit c_i).2 n).1
            rw [hBj, hBiL, Matrix.one_mul, Matrix.mul_one]
  rwa [hEval] at hMem

/-- **UNCONDITIONAL RIGHT-CLOCKED SITE-B SUBGROUP LAW (`S7-Clock-B`, Exact Site-B Mirror):** -/
theorem rightClock_orderKraus_mem_fullSliceBSpan (ctx : QuantumContext B)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (c_i c_j : Qubit) (hPure : IsSectorPure X c_i c_j) (n : ℕ) (Z : QMat) :
    ((ctx.LB c_j) ^ n)ᴴ * (orderKrausMap g X 0 Z + orderKrausMap g X 1 Z) * (ctx.LB c_i) ^ n ∈
      fullSliceBSpan ctx := by
  rw [fullSliceBSpan_eq_fullSliceASpan_swap]
  exact rightClock_orderKraus_mem_fullSliceASpan ctx.swap g
    ((localLiftA_mem_G_swap_iff ctx g).mpr hg) X
    ((inQuantumShadowKernel_swap_iff ctx X).mpr hX) c_i c_j hPure n Z

/-- **COMMUTING-CLOCK EIGENVALUE NON-OPPOSITION LEMMA:**
When `ctx.LA 0` and `ctx.LA 1` are simultaneously diagonalized by unitary `U` as
`Uᴴ * ctx.LA 0 * U = diag(α₀, α₁)` and `Uᴴ * ctx.LA 1 * U = diag(β₀, β₁)`:
literal `ctx.hLA_sim` + `ctx.hTO_not_same_ray_A` force `β₀ = α₁`, `β₁ = α₀`, `α₀ ≠ 0`, `α₁ ≠ 0`,
and **`γ := α₁ / α₀` satisfies `γ ≠ 1 ∧ γ ≠ -1`** (so `{1, γ, γ⁻¹}` are 3 pairwise distinct scalars!). -/
theorem commuting_clock_ratio_ne_one_and_neg_one_A (ctx : QuantumContext B)
    (U : QMat) (α β : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LA 0 * U = Matrix.diagonal α)
    (hD1 : Uᴴ * ctx.LA 1 * U = Matrix.diagonal β) :
    α 0 ≠ 0 ∧ α 1 ≠ 0 ∧ β 0 = α 1 ∧ β 1 = α 0 ∧
      α 1 / α 0 ≠ 1 ∧ α 1 / α 0 ≠ -1 := by
  have hUnit0 : (Matrix.diagonal α)ᴴ * Matrix.diagonal α = 1 := by
    calc (Matrix.diagonal α)ᴴ * Matrix.diagonal α
        = (Uᴴ * ctx.LA 0 * U)ᴴ * (Uᴴ * ctx.LA 0 * U) := by rw [hD0]
      _ = Uᴴ * ((ctx.LA 0)ᴴ * (U * Uᴴ) * ctx.LA 0) * U := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hUr, Matrix.mul_one, (ctx.hLA_unit 0).1, Matrix.mul_one, hUl]
  have hα0_norm : star (α 0) * α 0 = 1 := by
    simpa [Matrix.mul_apply, Matrix.diagonal_apply] using congrFun (congrFun hUnit0 0) 0
  have hα1_norm : star (α 1) * α 1 = 1 := by
    simpa [Matrix.mul_apply, Matrix.diagonal_apply] using congrFun (congrFun hUnit0 1) 1
  have hα0_ne : α 0 ≠ 0 := fun h => by rw [h, mul_zero] at hα0_norm; exact zero_ne_one hα0_norm
  have hα1_ne : α 1 ≠ 0 := fun h => by rw [h, mul_zero] at hα1_norm; exact zero_ne_one hα1_norm
  -- From `ctx.hLA_sim`: `LA 1 = UA * LA 0 * UAᴴ`, so `tr(LA 1) = tr(LA 0)` and `det(LA 1) = det(LA 0)`!
  obtain ⟨UA, hUAl, hUAr, hSim⟩ := ctx.hLA_sim
  have hTr : (ctx.LA 1).trace = (ctx.LA 0).trace := by
    rw [hSim, Matrix.trace_mul_cycle, hUAl, Matrix.one_mul]
  have hTrDiag : β 0 + β 1 = α 0 + α 1 := by
    have hT0 : (ctx.LA 0).trace = α 0 + α 1 := by
      have h1 : (Uᴴ * ctx.LA 0 * U).trace = (ctx.LA 0).trace := by
        rw [Matrix.trace_mul_cycle, hUr, Matrix.one_mul]
      rw [← h1, hD0, Matrix.trace_diagonal, Fin.sum_univ_two]
    have hT1 : (ctx.LA 1).trace = β 0 + β 1 := by
      have h1 : (Uᴴ * ctx.LA 1 * U).trace = (ctx.LA 1).trace := by
        rw [Matrix.trace_mul_cycle, hUr, Matrix.one_mul]
      rw [← h1, hD1, Matrix.trace_diagonal, Fin.sum_univ_two]
    rw [← hT1, ← hT0, hTr]
  have hDet : (ctx.LA 1).det = (ctx.LA 0).det := by
    rw [hSim, Matrix.det_mul, Matrix.det_mul, mul_comm (UA.det), mul_assoc, ← Matrix.det_mul,
      hUAr, Matrix.det_one, mul_one]
  have hDetDiag : β 0 * β 1 = α 0 * α 1 := by
    have hDt0 : (ctx.LA 0).det = α 0 * α 1 := by
      have h1 : (Uᴴ * ctx.LA 0 * U).det = (ctx.LA 0).det := by
        rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Uᴴ.det), mul_assoc, ← Matrix.det_mul,
          hUl, Matrix.det_one, mul_one]
      rw [← h1, hD0, Matrix.det_diagonal, Fin.prod_univ_two]
    have hDt1 : (ctx.LA 1).det = β 0 * β 1 := by
      have h1 : (Uᴴ * ctx.LA 1 * U).det = (ctx.LA 1).det := by
        rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Uᴴ.det), mul_assoc, ← Matrix.det_mul,
          hUl, Matrix.det_one, mul_one]
      rw [← h1, hD1, Matrix.det_diagonal, Fin.prod_univ_two]
    rw [← hDt1, ← hDt0, hDet]
  -- Hence `(β 0 - α 0) * (β 0 - α 1) = 0`, so either `(β 0 = α 0 ∧ β 1 = α 1)` or `(β 0 = α 1 ∧ β 1 = α 0)`.
  have hQuad : (β 0 - α 0) * (β 0 - α 1) = 0 := by
    calc (β 0 - α 0) * (β 0 - α 1)
        = β 0 * (β 0 - (α 0 + α 1)) + α 0 * α 1 := by ring
      _ = β 0 * (β 0 - (β 0 + β 1)) + β 0 * β 1 := by rw [← hTrDiag, ← hDetDiag]
      _ = 0 := by ring
  have hNotSameRay : ∀ c : ℂ, c * c = 1 → ctx.LA 1 ≠ c • ctx.LA 0 := fun c hc2 hc => by
    apply ctx.hTO_not_prop.1 c
    calc ctx.LA 0 = (c * c) • ctx.LA 0 := by rw [hc2, one_smul]
      _ = c • (c • ctx.LA 0) := by rw [mul_smul]
      _ = c • ctx.LA 1 := by rw [← hc]
  have hβ01 : β 0 = α 1 ∧ β 1 = α 0 := by
    rcases mul_eq_zero.mp hQuad with h0 | h1
    · exfalso
      have hb0 : β 0 = α 0 := sub_eq_zero.mp h0
      have hb1 : β 1 = α 1 := by linear_combination hTrDiag - hb0
      have hEq : ctx.LA 1 = (1 : ℂ) • ctx.LA 0 := by
        have hD : Uᴴ * ctx.LA 1 * U = Uᴴ * ctx.LA 0 * U := by
          rw [hD1, hD0]; ext i j; fin_cases i <;> fin_cases j <;> simp [hb0, hb1]
        calc ctx.LA 1 = U * (Uᴴ * ctx.LA 1 * U) * Uᴴ := by
                simp only [Matrix.mul_assoc]; rw [hUr, Matrix.mul_one, ← Matrix.mul_assoc, hUr, Matrix.one_mul]
          _ = U * (Uᴴ * ctx.LA 0 * U) * Uᴴ := by rw [hD]
          _ = (1 : ℂ) • ctx.LA 0 := by
                simp only [one_smul, Matrix.mul_assoc]
                rw [hUr, Matrix.mul_one, ← Matrix.mul_assoc, hUr, Matrix.one_mul]
      exact hNotSameRay 1 (by norm_num) hEq
    · have hb0 : β 0 = α 1 := sub_eq_zero.mp h1
      exact ⟨hb0, by linear_combination hTrDiag - hb0⟩
  -- Now `α 1 / α 0 ≠ 1` (else `LA 1 = LA 0`) and `α 1 / α 0 ≠ -1` (else `LA 1 = (-1) • LA 0`)!
  have hNe1 : α 1 / α 0 ≠ 1 := by
    intro hDiv
    have hα : α 1 = α 0 := by
      have := (div_eq_iff hα0_ne).mp hDiv; simpa using this
    have hEq : ctx.LA 1 = (1 : ℂ) • ctx.LA 0 := by
      have hD : Uᴴ * ctx.LA 1 * U = Uᴴ * ctx.LA 0 * U := by
        rw [hD1, hD0]; ext i j; fin_cases i <;> fin_cases j <;> simp [hβ01.1, hβ01.2, hα]
      calc ctx.LA 1 = U * (Uᴴ * ctx.LA 1 * U) * Uᴴ := by
              simp only [Matrix.mul_assoc]; rw [hUr, Matrix.mul_one, ← Matrix.mul_assoc, hUr, Matrix.one_mul]
        _ = U * (Uᴴ * ctx.LA 0 * U) * Uᴴ := by rw [hD]
        _ = (1 : ℂ) • ctx.LA 0 := by
              simp only [one_smul, Matrix.mul_assoc]
              rw [hUr, Matrix.mul_one, ← Matrix.mul_assoc, hUr, Matrix.one_mul]
    exact hNotSameRay 1 (by norm_num) hEq
  have hNeNeg1 : α 1 / α 0 ≠ -1 := by
    intro hDiv
    have hα : α 1 = -α 0 := by
      have := (div_eq_iff hα0_ne).mp hDiv; simpa using this
    have hEq : ctx.LA 1 = (-1 : ℂ) • ctx.LA 0 := by
      have hD : Uᴴ * ctx.LA 1 * U = (-1 : ℂ) • (Uᴴ * ctx.LA 0 * U) := by
        rw [hD1, hD0]; ext i j; fin_cases i <;> fin_cases j <;> simp [hβ01.1, hβ01.2, hα]
      calc ctx.LA 1 = U * (Uᴴ * ctx.LA 1 * U) * Uᴴ := by
              simp only [Matrix.mul_assoc]; rw [hUr, Matrix.mul_one, ← Matrix.mul_assoc, hUr, Matrix.one_mul]
        _ = U * ((-1 : ℂ) • (Uᴴ * ctx.LA 0 * U)) * Uᴴ := by rw [hD]
        _ = (-1 : ℂ) • (U * (Uᴴ * ctx.LA 0 * U) * Uᴴ) := by simp
        _ = (-1 : ℂ) • ctx.LA 0 := by
              congr 1
              simp only [Matrix.mul_assoc]
              rw [hUr, Matrix.mul_one, ← Matrix.mul_assoc, hUr, Matrix.one_mul]
    exact hNotSameRay (-1) (by norm_num) hEq
  exact ⟨hα0_ne, hα1_ne, hβ01.1, hβ01.2, hNe1, hNeNeg1⟩

/-- **UNCONDITIONAL COMMUTING-CLOCK VANDERMONDE ISOLATION (`S7-Clock-Comm-Diag-A`):**
Suppose `ctx.LA 0, ctx.LA 1` are simultaneously diagonalized by unitary `U`, and some `M : QMat`
satisfies `∀ n : ℕ, ((ctx.LA 0)^n)ᴴ * M * (ctx.LA 1)^n ∈ fullSliceASpan ctx` (supplied automatically
by `rightClock_orderKraus_mem_fullSliceASpan` or `crossSite_factorColumnPullback_mem_fullSliceASpan`
on ANY cross-order non-edge `(c_i = 1, c_j = 0)`!).
If BOTH diagonal entries `(Uᴴ * M * U) 0 0 ≠ 0` and `(Uᴴ * M * U) 1 1 ≠ 0`, then
`1 = eigenUnit U 0 0 + eigenUnit U 1 1 ∈ fullSliceASpan ctx` → **`False` FOR EVERY `ω` (`r_op = 1..4`)**! -/
theorem ctx_false_of_commuting_clock_crossOrder_diag_A (ctx : QuantumContext B)
    (U : QMat) (α β : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LA 0 * U = Matrix.diagonal α)
    (hD1 : Uᴴ * ctx.LA 1 * U = Matrix.diagonal β)
    (M : QMat)
    (hOrb : ∀ n : ℕ, ((ctx.LA 0) ^ n)ᴴ * M * (ctx.LA 1) ^ n ∈ fullSliceASpan ctx)
    (h00 : (Uᴴ * M * U) 0 0 ≠ 0) (h11 : (Uᴴ * M * U) 1 1 ≠ 0) :
    False := by
  obtain ⟨hα0, hα1, hβ0, hβ1, hγ1, hγneg1⟩ :=
    commuting_clock_ratio_ne_one_and_neg_one_A ctx U α β hUl hUr hD0 hD1
  have hUnit0 : (Matrix.diagonal α)ᴴ * Matrix.diagonal α = 1 := by
    calc (Matrix.diagonal α)ᴴ * Matrix.diagonal α
        = (Uᴴ * ctx.LA 0 * U)ᴴ * (Uᴴ * ctx.LA 0 * U) := by rw [hD0]
      _ = Uᴴ * ((ctx.LA 0)ᴴ * (U * Uᴴ) * ctx.LA 0) * U := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hUr, Matrix.mul_one, (ctx.hLA_unit 0).1, Matrix.mul_one, hUl]
  have hStar0 : star (α 0) = (α 0)⁻¹ := by
    have h := congrFun (congrFun hUnit0 0) 0
    simp [Matrix.mul_apply, Matrix.diagonal_apply] at h
    exact eq_inv_of_mul_eq_one_left h
  have hStar1 : star (α 1) = (α 1)⁻¹ := by
    have h := congrFun (congrFun hUnit0 1) 1
    simp [Matrix.mul_apply, Matrix.diagonal_apply] at h
    exact eq_inv_of_mul_eq_one_left h
  let γ : ℂ := α 1 / α 0
  have hγ_ne0 : γ ≠ 0 := div_ne_zero hα1 hα0
  have hγ_inv_ne_γ : γ⁻¹ ≠ γ := by
    intro hEq
    have hSq : γ ^ 2 = 1 := by
      calc γ ^ 2 = γ * γ := sq γ
        _ = γ * γ⁻¹ := by rw [hEq]
        _ = 1 := mul_inv_cancel₀ hγ_ne0
    have hFac : (γ - 1) * (γ + 1) = 0 := by linear_combination hSq
    rcases mul_eq_zero.mp hFac with h1 | h2
    · exact hγ1 (sub_eq_zero.mp h1)
    · exact hγneg1 (eq_neg_of_add_eq_zero_left h2)
  have hγ_inv_ne_1 : γ⁻¹ ≠ 1 := fun h => hγ1 (by simpa using congrArg Inv.inv h)
  -- Express `Uᴴ * (((ctx.LA 0)^n)ᴴ * M * (ctx.LA 1)^n) * U` explicitly for n = 0, 1, 2!
  let C : QMat := Uᴴ * M * U
  have hP0All : ∀ n : ℕ, Uᴴ * (ctx.LA 0) ^ n * U = Matrix.diagonal (fun a => (α a) ^ n) := by
    intro n
    induction n with
    | zero => simp [hUl]
    | succ k ih =>
        calc Uᴴ * (ctx.LA 0) ^ (k + 1) * U
            = (Uᴴ * (ctx.LA 0) ^ k * U) * (Uᴴ * ctx.LA 0 * U) := by
                rw [pow_succ]; simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc U, hUr, Matrix.one_mul]
          _ = Matrix.diagonal (fun a => (α a) ^ k) * Matrix.diagonal α := by rw [ih, hD0]
          _ = Matrix.diagonal (fun a => (α a) ^ (k + 1)) := by
                rw [Matrix.diagonal_mul_diagonal]; rfl
  have hP1All : ∀ n : ℕ, Uᴴ * (ctx.LA 1) ^ n * U = Matrix.diagonal (fun b => (β b) ^ n) := by
    intro n
    induction n with
    | zero => simp [hUl]
    | succ k ih =>
        calc Uᴴ * (ctx.LA 1) ^ (k + 1) * U
            = (Uᴴ * (ctx.LA 1) ^ k * U) * (Uᴴ * ctx.LA 1 * U) := by
                rw [pow_succ]; simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc U, hUr, Matrix.one_mul]
          _ = Matrix.diagonal (fun b => (β b) ^ k) * Matrix.diagonal β := by rw [ih, hD1]
          _ = Matrix.diagonal (fun b => (β b) ^ (k + 1)) := by
                rw [Matrix.diagonal_mul_diagonal]; rfl
  have hConjPow (n : ℕ) :
      Uᴴ * (((ctx.LA 0) ^ n)ᴴ * M * (ctx.LA 1) ^ n) * U =
        Matrix.diagonal (fun a => (star (α a)) ^ n) * C * Matrix.diagonal (fun b => (β b) ^ n) := by
    have hP0H : Uᴴ * ((ctx.LA 0) ^ n)ᴴ * U = Matrix.diagonal (fun a => (star (α a)) ^ n) := by
      have h1 := congrArg Matrix.conjTranspose (hP0All n)
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h1
      rw [Matrix.mul_assoc, h1]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.conjTranspose_apply]
      · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
    calc Uᴴ * (((ctx.LA 0) ^ n)ᴴ * M * (ctx.LA 1) ^ n) * U
        = Uᴴ * ((ctx.LA 0) ^ n)ᴴ * (1 * M * 1) * (ctx.LA 1) ^ n * U := by
            simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = Uᴴ * ((ctx.LA 0) ^ n)ᴴ * ((U * Uᴴ) * M * (U * Uᴴ)) * (ctx.LA 1) ^ n * U := by
            rw [hUr]
      _ = (Uᴴ * ((ctx.LA 0) ^ n)ᴴ * U) * (Uᴴ * M * U) * (Uᴴ * (ctx.LA 1) ^ n * U) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun a => (star (α a)) ^ n) * C * Matrix.diagonal (fun b => (β b) ^ n) := by
            rw [hP0H, hP1All n]
  let M0 : QMat := ((ctx.LA 0) ^ 0)ᴴ * M * (ctx.LA 1) ^ 0
  let M1 : QMat := ((ctx.LA 0) ^ 1)ᴴ * M * (ctx.LA 1) ^ 1
  let M2 : QMat := ((ctx.LA 0) ^ 2)ᴴ * M * (ctx.LA 1) ^ 2
  -- Vandermonde polynomials:
  --   p0(t) = (t - 1) * (t - γ⁻¹) = t² - (1 + γ⁻¹) t + γ⁻¹  vanishes at 1 and γ⁻¹, equals (γ - 1)(γ - γ⁻¹) ≠ 0 at γ!
  --   p1(t) = (t - 1) * (t - γ)   = t² - (1 + γ) t + γ      vanishes at 1 and γ, equals (γ⁻¹ - 1)(γ⁻¹ - γ) ≠ 0 at γ⁻¹!
  let c0 : ℂ := ((γ - 1) * (γ - γ⁻¹))⁻¹ * (C 0 0)⁻¹
  let c1 : ℂ := ((γ⁻¹ - 1) * (γ⁻¹ - γ))⁻¹ * (C 1 1)⁻¹
  let S0 : QMat := c0 • (M2 - (1 + γ⁻¹) • M1 + γ⁻¹ • M0)
  let S1 : QMat := c1 • (M2 - (1 + γ) • M1 + γ • M0)
  have hS0_mem : S0 ∈ fullSliceASpan ctx :=
    (fullSliceASpan ctx).smul_mem c0
      ((fullSliceASpan ctx).add_mem
        ((fullSliceASpan ctx).sub_mem (hOrb 2) ((fullSliceASpan ctx).smul_mem _ (hOrb 1)))
        ((fullSliceASpan ctx).smul_mem _ (hOrb 0)))
  have hS1_mem : S1 ∈ fullSliceASpan ctx :=
    (fullSliceASpan ctx).smul_mem c1
      ((fullSliceASpan ctx).add_mem
        ((fullSliceASpan ctx).sub_mem (hOrb 2) ((fullSliceASpan ctx).smul_mem _ (hOrb 1)))
        ((fullSliceASpan ctx).smul_mem _ (hOrb 0)))
  have hSum_eq_one : S0 + S1 = 1 := by
    have hConj : Uᴴ * (S0 + S1) * U = 1 := by
      have hE (n : ℕ) (a b : Qubit) :
          (Uᴴ * (((ctx.LA 0) ^ n)ᴴ * M * (ctx.LA 1) ^ n) * U) a b =
            (star (α a) * β b) ^ n * C a b := by
        rw [hConjPow n]
        simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_pow]
        ring
      have h00_mul : star (α 0) * β 0 = γ := by rw [hStar0, hβ0]; simp [γ, div_eq_inv_mul]
      have h11_mul : star (α 1) * β 1 = γ⁻¹ := by rw [hStar1, hβ1]; simp [γ, div_eq_inv_mul]
      have h01_mul : star (α 0) * β 1 = 1 := by rw [hStar0, hβ1]; exact inv_mul_cancel₀ hα0
      have h10_mul : star (α 1) * β 0 = 1 := by rw [hStar1, hβ0]; exact inv_mul_cancel₀ hα1
      have hDen0 : (γ - 1) * (γ - γ⁻¹) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr hγ1) (sub_ne_zero.mpr (Ne.symm hγ_inv_ne_γ))
      have hDen1 : (γ⁻¹ - 1) * (γ⁻¹ - γ) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr hγ_inv_ne_1) (sub_ne_zero.mpr hγ_inv_ne_γ)
      ext a b
      have hLHS :
          (Uᴴ * (S0 + S1) * U) a b =
            c0 * ((Uᴴ * M2 * U) a b - (1 + γ⁻¹) * (Uᴴ * M1 * U) a b + γ⁻¹ * (Uᴴ * M0 * U) a b) +
            c1 * ((Uᴴ * M2 * U) a b - (1 + γ) * (Uᴴ * M1 * U) a b + γ * (Uᴴ * M0 * U) a b) := by
        simp only [S0, S1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul]
      rw [hLHS, hE 0 a b, hE 1 a b, hE 2 a b]
      rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl <;>
      rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl
      · rw [h00_mul]
        simp only [Matrix.one_apply_eq, pow_zero, pow_one, one_mul, c0, c1]
        have hT2 : γ ^ 2 * C 0 0 - (1 + γ) * (γ * C 0 0) + γ * C 0 0 = 0 := by ring
        rw [hT2, mul_zero, add_zero]
        have hT1 : γ ^ 2 * C 0 0 - (1 + γ⁻¹) * (γ * C 0 0) + γ⁻¹ * C 0 0 =
            ((γ - 1) * (γ - γ⁻¹)) * C 0 0 := by ring
        rw [hT1]
        calc (((γ - 1) * (γ - γ⁻¹))⁻¹ * (C 0 0)⁻¹) * (((γ - 1) * (γ - γ⁻¹)) * C 0 0)
            = (((γ - 1) * (γ - γ⁻¹))⁻¹ * ((γ - 1) * (γ - γ⁻¹))) * ((C 0 0)⁻¹ * C 0 0) := by ring
          _ = 1 := by rw [inv_mul_cancel₀ hDen0, inv_mul_cancel₀ h00, one_mul]
      · rw [h01_mul]
        simp only [Matrix.one_apply_ne (by decide : (0 : Qubit) ≠ 1), pow_zero, pow_one, one_mul]
        ring
      · rw [h10_mul]
        simp only [Matrix.one_apply_ne (by decide : (1 : Qubit) ≠ 0), pow_zero, pow_one, one_mul]
        ring
      · rw [h11_mul]
        simp only [Matrix.one_apply_eq, pow_zero, pow_one, one_mul, c0, c1]
        have hT1 : (γ⁻¹) ^ 2 * C 1 1 - (1 + γ⁻¹) * (γ⁻¹ * C 1 1) + γ⁻¹ * C 1 1 = 0 := by ring
        rw [hT1, mul_zero, zero_add]
        have hT2 : (γ⁻¹) ^ 2 * C 1 1 - (1 + γ) * (γ⁻¹ * C 1 1) + γ * C 1 1 =
            ((γ⁻¹ - 1) * (γ⁻¹ - γ)) * C 1 1 := by ring
        rw [hT2]
        calc (((γ⁻¹ - 1) * (γ⁻¹ - γ))⁻¹ * (C 1 1)⁻¹) * (((γ⁻¹ - 1) * (γ⁻¹ - γ)) * C 1 1)
            = (((γ⁻¹ - 1) * (γ⁻¹ - γ))⁻¹ * ((γ⁻¹ - 1) * (γ⁻¹ - γ))) * ((C 1 1)⁻¹ * C 1 1) := by ring
          _ = 1 := by rw [inv_mul_cancel₀ hDen1, inv_mul_cancel₀ h11, one_mul]
    calc S0 + S1 = U * (Uᴴ * (S0 + S1) * U) * Uᴴ := by
            simp only [Matrix.mul_assoc]
            rw [hUr, Matrix.mul_one, ← Matrix.mul_assoc U, hUr, Matrix.one_mul]
      _ = U * 1 * Uᴴ := by rw [hConj]
      _ = 1 := by rw [Matrix.mul_one, hUr]
  have hOne : (1 : QMat) ∈ fullSliceASpan ctx := by
    rw [← hSum_eq_one]
    exact (fullSliceASpan ctx).add_mem hS0_mem hS1_mem
  exact ctx_false_of_one_in_fullSliceASpan ctx hOne

/-- **UNCONDITIONAL COMMUTING-CLOCK VANDERMONDE ISOLATION (`S7-Clock-Comm-Diag-B`, Exact Site-B Mirror):** -/
theorem ctx_false_of_commuting_clock_crossOrder_diag_B (ctx : QuantumContext B)
    (U : QMat) (α β : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LB 0 * U = Matrix.diagonal α)
    (hD1 : Uᴴ * ctx.LB 1 * U = Matrix.diagonal β)
    (M : QMat)
    (hOrb : ∀ n : ℕ, ((ctx.LB 0) ^ n)ᴴ * M * (ctx.LB 1) ^ n ∈ fullSliceBSpan ctx)
    (h00 : (Uᴴ * M * U) 0 0 ≠ 0) (h11 : (Uᴴ * M * U) 1 1 ≠ 0) :
    False := by
  have hOrbSw : ∀ n : ℕ, ((ctx.swap.LA 0) ^ n)ᴴ * M * (ctx.swap.LA 1) ^ n ∈ fullSliceASpan ctx.swap := by
    intro n
    rw [← fullSliceBSpan_eq_fullSliceASpan_swap]
    exact hOrb n
  exact ctx_false_of_commuting_clock_crossOrder_diag_A ctx.swap U α β hUl hUr hD0 hD1 M hOrbSw h00 h11

end RightClockedExtension

/-! ## Section 3: Cross-Site Factor-Column Pullback (`S7-Cross`: `L_A(g_A) * L_B(g_B) * D^n ∈ ctx.G`) -/

section CrossSitePullback

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- A site gate `g : SiteGate B` has a **factored column** at bus label `i : Label B`
with bus profile `u : Label B → ℂ` and qubit matrix `U : QMat` when
`∀ r : Label B, siteBlock g r i = u r • U`.
Covers every monomial gate (`u r = if r = p_i then 1 else 0`), every block-factored gate,
and every bus-factored gate! -/
def HasFactoredColumn (g : SiteGate B) (i : Label B) (u : Label B → ℂ) (U : QMat) : Prop :=
  ∀ r : Label B, siteBlock g r i = u r • U

omit [DecidableEq B] [Nonempty B] in
/-- Exact matter-block formula for `localLiftA g_A * localLiftB g_B`:
`matterBlock (localLiftA g_A * localLiftB g_B) p i = ∑ r, siteBlock g_A p r ⊗ₖ siteBlock g_B r i`. -/
theorem matterBlock_localLiftA_mul_localLiftB (g_A g_B : SiteGate B) (p i : Label B) :
    matterBlock (localLiftA g_A * localLiftB g_B) p i =
      ∑ r : Label B, siteBlock g_A p r ⊗ₖ siteBlock g_B r i := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [matterBlock, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, siteBlock]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  rw [Finset.sum_eq_single a2]
  · rw [Finset.sum_eq_single b1]
    · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, HeadlineShadowGQFTExclusion.localLiftB_apply]
    · intro b _ hbb
      simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Ne.symm hbb]
    · simp
  · intro a _ haa
    exact Finset.sum_eq_zero fun b _ => by
      simp [HeadlineShadowGQFTExclusion.localLiftB_apply, haa]
  · simp

omit [DecidableEq B] [Nonempty B] in
/-- When `g_B` has a factored column `(u_i, U_i)` at `i`, `matterBlock (L_A(g_A) * L_B(g_B)) p i`
factors as a SINGLE Kronecker product `(∑ r, u_i r • siteBlock g_A p r) ⊗ₖ U_i`! -/
theorem matterBlock_localLiftA_mul_localLiftB_of_factoredColumn
    (g_A g_B : SiteGate B) (i : Label B) (u : Label B → ℂ) (U : QMat)
    (hCol : HasFactoredColumn g_B i u U) (p : Label B) :
    matterBlock (localLiftA g_A * localLiftB g_B) p i =
      (∑ r : Label B, u r • siteBlock g_A p r) ⊗ₖ U := by
  rw [matterBlock_localLiftA_mul_localLiftB]
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hCol r]
  simp [Matrix.smul_apply, smul_eq_mul]
  ring

/-- **UNCONDITIONAL CROSS-SITE FACTOR-COLUMN PULLBACK + RIGHT-CLOCK LAW (`S7-Cross-A`):**
For ANY `localLiftA g_A ∈ ctx.G`, `localLiftB g_B ∈ ctx.G`, ANY non-edge `Matrix.single i j 1 ∈ ker_T`,
ANY factored columns `(u_i, U_i)` and `(u_j, U_j)` of `g_B` at `i, j` with unitary `U_i, U_j`,
ANY `n : ℕ`, and ANY `Z : QMat`:
`((ctx.LA j.1)^n)ᴴ * (∑ p, (∑ s, u_j s • siteBlock g_A p s)ᴴ * Z * (∑ r, u_i r • siteBlock g_A p r)) * (ctx.LA i.1)^n ∈ fullSliceASpan ctx`!
Closes BOTH `r_op = 4, S_A = S_B = 0` (`SA0_SB0_MonZ_A03_SwapZ_*`) AND `r_op = 2, S_A = S_B = 0`
(`SA0_SB0_BothRot_r2`, ALL outside `U1..S6`!) unconditionally with ZERO standalone `D_A`/`D_B`! -/
theorem crossSite_factorColumnPullback_mem_fullSliceASpan (ctx : QuantumContext B)
    (g_A g_B : SiteGate B) (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    (i j : Label B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single i j (1 : ℂ)))
    (u_i u_j : Label B → ℂ) (U_i U_j : QMat)
    (hUi : U_iᴴ * U_i = 1) (hUj : U_jᴴ * U_j = 1)
    (hCol_i : HasFactoredColumn g_B i u_i U_i) (hCol_j : HasFactoredColumn g_B j u_j U_j)
    (n : ℕ) (Z : QMat) :
    ((ctx.LA j.1) ^ n)ᴴ *
      (∑ p : Label B,
        (∑ s : Label B, u_j s • siteBlock g_A p s)ᴴ * Z *
          (∑ r : Label B, u_i r • siteBlock g_A p r)) *
      (ctx.LA i.1) ^ n ∈ fullSliceASpan ctx := by
  intro E
  let E' : QMat := U_j * (ctx.LB j.1) ^ n * E * ((ctx.LB i.1) ^ n)ᴴ * U_iᴴ
  let W₀ : Gate B := localLiftA g_A * localLiftB g_B
  let W : Gate B := W₀ * (sharedTemporalOp ctx.LA ctx.LB) ^ n
  have hW : W ∈ ctx.G :=
    ctx.hG_mul _ (ctx.hG_mul _ hgA _ hgB) _ (sharedTemporalOp_pow_mem_G ctx n)
  have hPure : IsSectorPure (Matrix.single i j (1 : ℂ)) i.1 j.1 := by
    intro a b hab
    by_contra hNot
    apply hab
    simp only [Matrix.single_apply]
    split_ifs with hEq
    · exfalso; exact hNot ⟨by rw [hEq.1], by rw [hEq.2]⟩
    · rfl
  have hMem : operatorEffect W (Matrix.single i j (1 : ℂ)) ((Z ⊗ₖ E') ⊗ₖ (1 : BusMat B)) ∈
      operatorKernelSpan ctx := by
    have hObs : (Z ⊗ₖ E') ⊗ₖ (1 : BusMat B) =
        ((Z ⊗ₖ E') ⊗ₖ (1 : BusMat B)) + ((1 : Matter) ⊗ₖ Matrix.diagonal (fun _ => 0)) := by simp
    rw [hObs]
    exact Submodule.subset_span
      ⟨(⟨W, hW⟩, ⟨Matrix.single i j (1 : ℂ), hX⟩, Z ⊗ₖ E', fun _ => 0), rfl⟩
  have hBase :
      operatorEffect W₀ (Matrix.single i j (1 : ℂ)) ((Z ⊗ₖ E') ⊗ₖ (1 : BusMat B)) =
        (∑ p : Label B,
          (∑ s : Label B, u_j s • siteBlock g_A p s)ᴴ * Z *
            (∑ r : Label B, u_i r • siteBlock g_A p r)) ⊗ₖ (U_jᴴ * E' * U_i) := by
    rw [operatorEffect_matter_eq_sum_ue]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp only [Matrix.single_apply, and_self, ↓reduceIte, one_smul]
        have hP (p : Label B) :
            (matterBlock W₀ p j)ᴴ * (Z ⊗ₖ E') * matterBlock W₀ p i =
              ((∑ s : Label B, u_j s • siteBlock g_A p s)ᴴ * Z *
                (∑ r : Label B, u_i r • siteBlock g_A p r)) ⊗ₖ (U_jᴴ * E' * U_i) := by
          rw [matterBlock_localLiftA_mul_localLiftB_of_factoredColumn g_A g_B j u_j U_j hCol_j p,
            matterBlock_localLiftA_mul_localLiftB_of_factoredColumn g_A g_B i u_i U_i hCol_i p,
            Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        simp_rw [hP]
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
      · intro k _ hkj; simp [Ne.symm hkj]
      · simp
    · intro k _ hki
      exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hki]
    · simp
  have hEval :
      operatorEffect W (Matrix.single i j (1 : ℂ)) ((Z ⊗ₖ E') ⊗ₖ (1 : BusMat B)) =
        (((ctx.LA j.1) ^ n)ᴴ *
          (∑ p : Label B,
            (∑ s : Label B, u_j s • siteBlock g_A p s)ᴴ * Z *
              (∑ r : Label B, u_i r • siteBlock g_A p r)) *
          (ctx.LA i.1) ^ n) ⊗ₖ E := by
    rw [show W = W₀ * (sharedTemporalOp ctx.LA ctx.LB) ^ n from rfl,
      operatorEffect_mul_sharedTemporalOp_pow ctx.LA ctx.LB W₀ _ i.1 j.1 hPure n (Z ⊗ₖ E'),
      hBase, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    congr 1
    have hBj := (unitary_pow_unitary (ctx.LB j.1) (ctx.hLB_unit j.1).1 (ctx.hLB_unit j.1).2 n).1
    have hBi := (unitary_pow_unitary (ctx.LB i.1) (ctx.hLB_unit i.1).1 (ctx.hLB_unit i.1).2 n).1
    calc ((ctx.LB j.1) ^ n)ᴴ * (U_jᴴ * (U_j * (ctx.LB j.1) ^ n * E * ((ctx.LB i.1) ^ n)ᴴ * U_iᴴ) * U_i) * (ctx.LB i.1) ^ n
        = ((ctx.LB j.1) ^ n)ᴴ * (U_jᴴ * U_j) * (ctx.LB j.1) ^ n * E *
            ((ctx.LB i.1) ^ n)ᴴ * (U_iᴴ * U_i) * (ctx.LB i.1) ^ n := by
            simp only [Matrix.mul_assoc]
      _ = (((ctx.LB j.1) ^ n)ᴴ * (ctx.LB j.1) ^ n) * E * (((ctx.LB i.1) ^ n)ᴴ * (ctx.LB i.1) ^ n) := by
            rw [hUj, hUi, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = E := by rw [hBj, hBi, Matrix.one_mul, Matrix.mul_one]
  rwa [hEval] at hMem

/-- **UNCONDITIONAL CROSS-SITE FACTOR-COLUMN PULLBACK + RIGHT-CLOCK LAW (`S7-Cross-B`, Exact Site-B Mirror):** -/
theorem crossSite_factorColumnPullback_mem_fullSliceBSpan (ctx : QuantumContext B)
    (g_A g_B : SiteGate B) (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    (i j : Label B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single i j (1 : ℂ)))
    (u_i u_j : Label B → ℂ) (U_i U_j : QMat)
    (hUi : U_iᴴ * U_i = 1) (hUj : U_jᴴ * U_j = 1)
    (hCol_i : HasFactoredColumn g_A i u_i U_i) (hCol_j : HasFactoredColumn g_A j u_j U_j)
    (n : ℕ) (Z : QMat) :
    ((ctx.LB j.1) ^ n)ᴴ *
      (∑ p : Label B,
        (∑ s : Label B, u_j s • siteBlock g_B p s)ᴴ * Z *
          (∑ r : Label B, u_i r • siteBlock g_B p r)) *
      (ctx.LB i.1) ^ n ∈ fullSliceBSpan ctx := by
  rw [fullSliceBSpan_eq_fullSliceASpan_swap]
  exact crossSite_factorColumnPullback_mem_fullSliceASpan ctx.swap g_B g_A
    ((localLiftA_mem_G_swap_iff ctx g_B).mpr hgB)
    ((localLiftB_mem_G_swap_iff ctx g_A).mpr hgA)
    i j ((inQuantumShadowKernel_swap_iff ctx _).mpr hX)
    u_i u_j U_i U_j hUi hUj hCol_i hCol_j n Z

/-- **MONOMIAL SPECIALIZATION (`S7-Cross-Monomial-A`):**
When `g_B ∈ G_B` maps column `i` to a single label `p_i` (`U_i`) and column `j` to `p_j` (`U_j`)
with `Matrix.single i j 1 ∈ ker_T`, the hidden marked-edge Kraus operator
`∑ p, (siteBlock g_A p p_j)ᴴ * Z * siteBlock g_A p p_i` (and its entire right-clock orbit `D^n`!)
lands directly in `fullSliceASpan ctx`! -/
theorem crossSite_monomialPullback_mem_fullSliceASpan (ctx : QuantumContext B)
    (g_A g_B : SiteGate B) (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    (i j p_i p_j : Label B)
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single i j (1 : ℂ)))
    (U_i U_j : QMat) (hUi : U_iᴴ * U_i = 1) (hUj : U_jᴴ * U_j = 1)
    (hMon_i : ∀ r : Label B, siteBlock g_B r i = if r = p_i then U_i else 0)
    (hMon_j : ∀ r : Label B, siteBlock g_B r j = if r = p_j then U_j else 0)
    (n : ℕ) (Z : QMat) :
    ((ctx.LA j.1) ^ n)ᴴ *
      (∑ p : Label B, (siteBlock g_A p p_j)ᴴ * Z * siteBlock g_A p p_i) *
      (ctx.LA i.1) ^ n ∈ fullSliceASpan ctx := by
  let u_i : Label B → ℂ := fun r => if r = p_i then 1 else 0
  let u_j : Label B → ℂ := fun r => if r = p_j then 1 else 0
  have hCol_i : HasFactoredColumn g_B i u_i U_i := by
    intro r; rw [hMon_i r]; by_cases hr : r = p_i <;> simp [u_i, hr]
  have hCol_j : HasFactoredColumn g_B j u_j U_j := by
    intro r; rw [hMon_j r]; by_cases hr : r = p_j <;> simp [u_j, hr]
  have hMem := crossSite_factorColumnPullback_mem_fullSliceASpan ctx g_A g_B hgA hgB i j hX
    u_i u_j U_i U_j hUi hUj hCol_i hCol_j n Z
  have hSimp :
      (∑ p : Label B,
        (∑ s : Label B, u_j s • siteBlock g_A p s)ᴴ * Z *
          (∑ r : Label B, u_i r • siteBlock g_A p r)) =
      ∑ p : Label B, (siteBlock g_A p p_j)ᴴ * Z * siteBlock g_A p p_i := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have hs : (∑ s : Label B, u_j s • siteBlock g_A p s) = siteBlock g_A p p_j := by
      rw [Finset.sum_eq_single p_j]
      · simp [u_j]
      · intro s _ hs; simp [u_j, hs]
      · simp
    have hr : (∑ r : Label B, u_i r • siteBlock g_A p r) = siteBlock g_A p p_i := by
      rw [Finset.sum_eq_single p_i]
      · simp [u_i]
      · intro r _ hr; simp [u_i, hr]
      · simp
    rw [hs, hr]
  rwa [hSimp] at hMem

/-- **MONOMIAL SPECIALIZATION (`S7-Cross-Monomial-B`, Exact Site-B Mirror):** -/
theorem crossSite_monomialPullback_mem_fullSliceBSpan (ctx : QuantumContext B)
    (g_A g_B : SiteGate B) (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    (i j p_i p_j : Label B)
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single i j (1 : ℂ)))
    (U_i U_j : QMat) (hUi : U_iᴴ * U_i = 1) (hUj : U_jᴴ * U_j = 1)
    (hMon_i : ∀ r : Label B, siteBlock g_A r i = if r = p_i then U_i else 0)
    (hMon_j : ∀ r : Label B, siteBlock g_A r j = if r = p_j then U_j else 0)
    (n : ℕ) (Z : QMat) :
    ((ctx.LB j.1) ^ n)ᴴ *
      (∑ p : Label B, (siteBlock g_B p p_j)ᴴ * Z * siteBlock g_B p p_i) *
      (ctx.LB i.1) ^ n ∈ fullSliceBSpan ctx := by
  rw [fullSliceBSpan_eq_fullSliceASpan_swap]
  exact crossSite_monomialPullback_mem_fullSliceASpan ctx.swap g_B g_A
    ((localLiftA_mem_G_swap_iff ctx g_B).mpr hgB)
    ((localLiftB_mem_G_swap_iff ctx g_A).mpr hgA)
    i j p_i p_j ((inQuantumShadowKernel_swap_iff ctx _).mpr hX)
    U_i U_j hUi hUj hMon_i hMon_j n Z

end CrossSitePullback

/-! ## Section 4: Structural Theorem for `siteASubgroupSpan = ⊥` (`S8` Single-Edge Column Factorization) -/

section SingleEdgeColumnFactorization

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- For any `g : SiteGate B`, `localLiftA gᴴ = (localLiftA g)ᴴ`. -/
private theorem localLiftA_conjTranspose (g : SiteGate B) :
    localLiftA gᴴ = (localLiftA g)ᴴ := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftA_apply]
  by_cases hb : b1 = b2
  · subst hb; simp
  · simp [hb, Ne.symm hb]

/-- If `localLiftA g ∈ ctx.G`, then `g` itself is unitary (`gᴴ * g = 1 ∧ g * gᴴ = 1`). -/
theorem siteGate_unitary_of_localLiftA_mem_G (ctx : QuantumContext B)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G) :
    gᴴ * g = 1 ∧ g * gᴴ = 1 := by
  have hLift := ctx.hG_unit (localLiftA g) hg
  have hMul : localLiftA (gᴴ * g) = (localLiftA g)ᴴ * localLiftA g := by
    rw [← localLiftA_conjTranspose]
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
    by_cases hb : b1 = b2
    · subst hb
      simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, ↓reduceIte, one_mul,
        Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B)]
      rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      symm
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single b1]
      · refine Finset.sum_congr rfl fun m _ => by
          simp [HeadlineShadowGQFTExclusion.localLiftA_apply]
      · intro b _ hbb
        exact Finset.sum_eq_zero fun m _ => by
          simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Ne.symm hbb]
      · simp
    · simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, if_neg hb, zero_mul]
      symm
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun m _ => ?_
      rcases q with ⟨q1, q2⟩
      by_cases h1b : b1 = q2
      · subst h1b; simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hb]
      · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, h1b]
  have h1 : gᴴ * g = 1 := by
    ext ⟨a1, m1⟩ ⟨a2, m2⟩
    have hEntry := congrFun (congrFun (hMul.trans hLift.1) ((a1, 0), m1)) ((a2, 0), m2)
    simpa [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.one_apply] using hEntry
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

/-- Column-vector subspace `colSpace g i ⊆ (Label B → ℂ)` spanned by the 4 bus profiles
`p ↦ siteBlock g p i c a` (`c, a : Qubit`). -/
def colSpace (g : SiteGate B) (i : Label B) : Submodule ℂ (Label B → ℂ) :=
  Submodule.span ℂ (Set.range fun ca : Qubit × Qubit => fun p : Label B => siteBlock g p i ca.1 ca.2)

/-- **COLUMN-VECTOR ORTHOGONALITY (`siteASubgroupSpan_eq_bot_implies_colVec_orthog`):**
When `siteASubgroupSpan ctx = ⊥`, for EVERY `localLiftA g ∈ ctx.G` and EVERY non-edge
`Matrix.single j i 1 ∈ ker_T`, the column subspaces `colSpace g i` and `colSpace g j`
are strictly orthogonal under the standard Hermitian inner product `∑ p, star (u p) * v p = 0`! -/
theorem siteASubgroupSpan_eq_bot_implies_colVec_orthog (ctx : QuantumContext B)
    (hBot : siteASubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {i j : Label B} (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i (1 : ℂ)))
    {u v : Label B → ℂ} (hu : u ∈ colSpace g i) (hv : v ∈ colSpace g j) :
    ∑ p : Label B, star (u p) * v p = 0 := by
  have hgH : localLiftA gᴴ ∈ ctx.G := by
    rw [localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  have hGen (c a d b : Qubit) :
      ∑ p : Label B, star (siteBlock g p i c a) * siteBlock g p j d b = 0 := by
    let Z : QMat := Matrix.single c d (1 : ℂ)
    have hMem := orderKraus_total_mem_siteASubgroupSpan ctx gᴴ hgH (Matrix.single j i (1 : ℂ)) hX Z
    rw [hBot, Submodule.mem_bot] at hMem
    have hEntry := congrFun (congrFun hMem a) b
    have hEval :
        (orderKrausMap gᴴ (Matrix.single j i (1 : ℂ)) 0 Z +
         orderKrausMap gᴴ (Matrix.single j i (1 : ℂ)) 1 Z) a b =
        ∑ p : Label B, star (siteBlock g p i c a) * siteBlock g p j d b := by
      have hTot :
          orderKrausMap gᴴ (Matrix.single j i (1 : ℂ)) 0 Z +
          orderKrausMap gᴴ (Matrix.single j i (1 : ℂ)) 1 Z =
          ∑ p : Label B, siteBlock gᴴ i p * Z * (siteBlock gᴴ j p)ᴴ := by
        have hSingle (c : Qubit) :
            orderKrausMap gᴴ (Matrix.single j i (1 : ℂ)) c Z =
            ∑ p : Label B, if p.1 = c then siteBlock gᴴ i p * Z * (siteBlock gᴴ j p)ᴴ else 0 := by
          simp only [orderKrausMap, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hki; simp [Ne.symm hki]
            · simp
          · intro k _ hkj
            exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hkj]
          · simp
        rw [hSingle 0, hSingle 1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        have h01 : p.1 = 0 ∨ p.1 = 1 := by generalize p.1 = q; fin_cases q <;> simp
        rcases h01 with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hTot, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hBlk (r q : Label B) : siteBlock gᴴ r q = (siteBlock g q r)ᴴ := by
        ext x y; simp [siteBlock, Matrix.conjTranspose_apply]
      rw [hBlk i p, hBlk j p, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Z]
      rw [Finset.sum_eq_single d]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro r _ hrc; simp [Ne.symm hrc]
        · simp
      · intro s _ hsd
        rw [Finset.sum_eq_zero, zero_mul]
        intro r _
        simp [Ne.symm hsd]
      · simp
    rwa [hEval] at hEntry
  -- Bilinear extension from generators of `colSpace g i` and `colSpace g j`:
  have hFixV (c a : Qubit) : ∑ p : Label B, star (siteBlock g p i c a) * v p = 0 := by
    let L : (Label B → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun w => ∑ p : Label B, star (siteBlock g p i c a) * w p
        map_add' := fun w₁ w₂ => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r w => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring }
    have hLe : colSpace g j ≤ LinearMap.ker L := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨d, b⟩, rfl⟩
      exact hGen c a d b
    exact hLe hv
  let Lstar : (Label B → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun w => ∑ p : Label B, star (v p) * w p
      map_add' := fun w₁ w₂ => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring }
  have hLeU : colSpace g i ≤ LinearMap.ker Lstar := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨c, a⟩, rfl⟩
    change ∑ p : Label B, star (v p) * siteBlock g p i c a = 0
    have hConj := congrArg star (hFixV c a)
    simpa [star_sum, star_mul', mul_comm] using hConj
  have hRes : ∑ p : Label B, star (v p) * u p = 0 := hLeU hu
  have hConj := congrArg star hRes
  simpa [star_sum, star_mul', mul_comm] using hConj

omit [Nonempty B] in
/-- Every column subspace `colSpace g i` of a unitary `g` has `1 ≤ finrank (colSpace g i)`. -/
private theorem one_le_finrank_colSpace {g : SiteGate B} (hgU : gᴴ * g = 1) (i : Label B) :
    1 ≤ Module.finrank ℂ (colSpace g i) := by
  have hNe : colSpace g i ≠ ⊥ := by
    intro hBot
    have hMem : (fun p : Label B => siteBlock g p i 0 0) ∈ colSpace g i :=
      Submodule.subset_span ⟨(0, 0), rfl⟩
    have hMem1 : (fun p : Label B => siteBlock g p i 1 0) ∈ colSpace g i :=
      Submodule.subset_span ⟨(1, 0), rfl⟩
    rw [hBot, Submodule.mem_bot] at hMem hMem1
    have h00 := congrFun (congrFun hgU (0, i)) (0, i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h00
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), Fin.sum_univ_two] at h00
    have hZ0 : ∀ p : Label B, g (0, p) (0, i) = 0 := fun p => congrFun hMem p
    have hZ1 : ∀ p : Label B, g (1, p) (0, i) = 0 := fun p => congrFun hMem1 p
    simp [hZ0, hZ1] at h00
  have hPos : 0 < Module.finrank ℂ (colSpace g i) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    by_contra hAll
    push_neg at hAll
    apply hNe
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact congrArg Subtype.val (hAll ⟨x, hx⟩)
  omega

omit [Nonempty B] in
/-- For any two distinct labels `x ≠ y` and unitary `g`, `2 ≤ finrank (colSpace g x ⊔ colSpace g y)`. -/
private theorem two_le_finrank_colSpace_sup {g : SiteGate B} (hgU : gᴴ * g = 1)
    {x y : Label B} (hxy : x ≠ y) :
    2 ≤ Module.finrank ℂ (colSpace g x ⊔ colSpace g y : Submodule ℂ (Label B → ℂ)) := by
  let W : Submodule ℂ (Label B → ℂ) := colSpace g x ⊔ colSpace g y
  -- Embed `Qubit × W` into `Qubit × Label B → ℂ` via `Φ` and observe the 4 orthonormal columns
  -- `g (·) (a, x)` and `g (·) (a, y)` (`a : Qubit`) all land in `range Φ`!
  let Tsub : Submodule ℂ (Qubit × Label B → ℂ) :=
    { carrier := { f | ∀ c : Qubit, (fun p => f (c, p)) ∈ W }
      zero_mem' := fun _ => W.zero_mem
      add_mem' := fun hf1 hf2 c => W.add_mem (hf1 c) (hf2 c)
      smul_mem' := fun r _ hf c => W.smul_mem r (hf c) }
  have hDimT : Module.finrank ℂ Tsub = 2 * Module.finrank ℂ W := by
    let e : Tsub ≃ₗ[ℂ] (Qubit → W) :=
      { toFun := fun f c => ⟨fun p => f.1 (c, p), f.2 c⟩
        invFun := fun h => ⟨fun cp => (h cp.1).1 cp.2, fun c => (h c).2⟩
        left_inv := fun f => by ext ⟨c, p⟩; rfl
        right_inv := fun h => by ext c p; rfl
        map_add' := fun _ _ => by ext c p; rfl
        map_smul' := fun _ _ => by ext c p; rfl }
    rw [e.finrank_eq, Module.finrank_pi_fintype, Fin.sum_univ_two, two_mul]
  -- Define the 4 orthonormal column vectors `v : Qubit × Qubit → Tsub`
  let lbl : Qubit → Label B := fun s => if s = 0 then x else y
  have hLblInj : Function.Injective lbl := by
    intro s1 s2 hs
    fin_cases s1 <;> fin_cases s2 <;> simp_all [lbl, Ne.symm hxy]
  let v : Qubit × Qubit → Tsub := fun as =>
    ⟨fun cp => g cp (as.1, lbl as.2), fun c => by
      have hEq : (fun p => g (c, p) (as.1, lbl as.2)) = (fun p => siteBlock g p (lbl as.2) c as.1) := rfl
      rw [hEq]
      rcases (show as.2 = 0 ∨ as.2 = 1 by generalize as.2 = s; fin_cases s <;> simp) with h0 | h1
      · rw [h0]; simp only [lbl, ↓reduceIte]
        exact Submodule.mem_sup_left (Submodule.subset_span ⟨(c, as.1), rfl⟩)
      · rw [h1]; simp only [lbl, show (1 : Qubit) ≠ 0 by decide, ↓reduceIte]
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨(c, as.1), rfl⟩)⟩
  have hLI : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hSum as
    have h0 : (∑ bt : Qubit × Qubit, coeff bt • (v bt).1) = 0 := by
      have hVal := congrArg (Submodule.subtype Tsub) hSum
      simpa [map_sum, map_smul] using hVal
    have hDot : ∑ cp : Qubit × Label B, star (g cp (as.1, lbl as.2)) *
        (∑ bt : Qubit × Qubit, coeff bt • (v bt).1) cp = 0 := by
      rw [h0]; simp
    have hEval :
        (∑ cp : Qubit × Label B, star (g cp (as.1, lbl as.2)) *
          (∑ bt : Qubit × Qubit, coeff bt • (v bt).1) cp) = coeff as := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single as]
      · have hUnit := congrFun (congrFun hgU (as.1, lbl as.2)) (as.1, lbl as.2)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hUnit
        calc ∑ cp : Qubit × Label B, star (g cp (as.1, lbl as.2)) * (coeff as * g cp (as.1, lbl as.2))
            = coeff as * ∑ cp : Qubit × Label B, star (g cp (as.1, lbl as.2)) * g cp (as.1, lbl as.2) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ = coeff as := by rw [hUnit, mul_one]
      · intro bt _ hNe
        have hPairNe : (as.1, lbl as.2) ≠ (bt.1, lbl bt.2) := by
          intro hEq
          apply hNe
          rcases as with ⟨a1, s1⟩; rcases bt with ⟨a2, s2⟩
          simp only [Prod.mk.injEq] at hEq
          exact Prod.ext hEq.1.symm (hLblInj hEq.2).symm
        have hUnit := congrFun (congrFun hgU (as.1, lbl as.2)) (bt.1, lbl bt.2)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne hPairNe] at hUnit
        calc ∑ cp : Qubit × Label B, star (g cp (as.1, lbl as.2)) * (coeff bt * g cp (bt.1, lbl bt.2))
            = coeff bt * ∑ cp : Qubit × Label B, star (g cp (as.1, lbl as.2)) * g cp (bt.1, lbl bt.2) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [hUnit, mul_zero]
      · simp
    exact hEval.symm.trans hDot
  have hCard := hLI.fintype_card_le_finrank
  rw [hDimT] at hCard
  have h4 : Fintype.card (Qubit × Qubit) = 4 := by decide
  rw [h4] at hCard
  change 2 ≤ Module.finrank ℂ W
  omega

omit [DecidableEq B] [Nonempty B] in
/-- Standard Hermitian inner product orthogonality implies `finrank` of an orthogonal family sums
to at most `Fintype.card (Label B)`. -/
private theorem sum_finrank_le_card_of_pairwise_orthog
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Submodule ℂ (Label B → ℂ))
    (hOrth : ∀ a b : ι, a ≠ b → ∀ u ∈ V a, ∀ v ∈ V b, ∑ p : Label B, star (u p) * v p = 0) :
    ∑ a : ι, Module.finrank ℂ (V a) ≤ Fintype.card (Label B) := by
  let Φ : (∀ a : ι, V a) →ₗ[ℂ] (Label B → ℂ) :=
    { toFun := fun f => ∑ a : ι, (f a).1
      map_add' := fun f₁ f₂ => by
        ext p; simp [Finset.sum_add_distrib]
      map_smul' := fun r f => by
        ext p; simp [Finset.mul_sum] }
  have hInj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    rw [LinearMap.mem_ker] at hf
    funext a
    apply Subtype.ext
    have hDot : ∑ p : Label B, star ((f a).1 p) * (∑ b : ι, (f b).1) p = 0 := by
      change ∑ p : Label B, star ((f a).1 p) * (Φ f) p = 0
      rw [hf]; simp
    have hEval :
        (∑ p : Label B, star ((f a).1 p) * (∑ b : ι, (f b).1) p) =
          ∑ p : Label B, star ((f a).1 p) * (f a).1 p := by
      simp only [Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_eq_single a]
      · intro b _ hba
        exact hOrth a b (Ne.symm hba) (f a).1 (f a).2 (f b).1 (f b).2
      · simp
    have hZero : ∑ p : Label B, star ((f a).1 p) * (f a).1 p = 0 := hEval.symm.trans hDot
    ext p
    have hRe : (∑ q : Label B, star ((f a).1 q) * (f a).1 q).re = 0 := by rw [hZero]; rfl
    have hReSum : (∑ q : Label B, star ((f a).1 q) * (f a).1 q).re =
        ∑ q : Label B, Complex.normSq ((f a).1 q) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    rw [hReSum] at hRe
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun q _ => Complex.normSq_nonneg _)).mp hRe p (Finset.mem_univ p))
  have hLe := LinearMap.finrank_le_finrank_of_injective hInj
  rw [Module.finrank_pi_fintype] at hLe
  simpa [Module.finrank_pi] using hLe

omit [Nonempty B] in
/-- If `Module.finrank ℂ (colSpace g k) = 1` and `gᴴ * g = 1`, then column `k` of `g` is
unitarily factored (`∃ u U, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ HasFactoredColumn g k u U`)! -/
private theorem hasFactoredColumn_of_finrank_colSpace_eq_one
    {g : SiteGate B} (hgU : gᴴ * g = 1) (k : Label B)
    (hRk : Module.finrank ℂ (colSpace g k) = 1) :
    ∃ (u : Label B → ℂ) (U : QMat),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ HasFactoredColumn g k u U := by
  have hPos : 0 < Module.finrank ℂ (colSpace g k) := by omega
  obtain ⟨⟨v, hvMem⟩, hvNe⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPos
  have hv0 : v ≠ 0 := by simpa using hvNe
  have hNormSqPos : 0 < ∑ p : Label B, Complex.normSq (v p) := by
    have hNonneg : 0 ≤ ∑ p : Label B, Complex.normSq (v p) :=
      Finset.sum_nonneg fun p _ => Complex.normSq_nonneg _
    refine lt_of_le_of_ne hNonneg ?_
    intro hEq
    apply hv0
    ext p
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun q _ => Complex.normSq_nonneg _)).mp hEq.symm p (Finset.mem_univ p))
  let nrm : ℝ := Real.sqrt (∑ p : Label B, Complex.normSq (v p))
  have hnrmPos : 0 < nrm := Real.sqrt_pos.mpr hNormSqPos
  have hnrmNe : (nrm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnrmPos.ne'
  let u : Label B → ℂ := fun p => ((nrm : ℂ)⁻¹) * v p
  have huMem : u ∈ colSpace g k := (colSpace g k).smul_mem ((nrm : ℂ)⁻¹) hvMem
  have huUnit : ∑ p : Label B, star (u p) * u p = 1 := by
    have hStar : star ((nrm : ℂ)⁻¹) = (nrm : ℂ)⁻¹ := by simp
    have hSum : ∑ p : Label B, star (u p) * u p =
        ((nrm : ℂ)⁻¹ * (nrm : ℂ)⁻¹) * ∑ p : Label B, star (v p) * v p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [u, star_mul', hStar]; ring
    rw [hSum]
    have hNormEq : ∑ p : Label B, star (v p) * v p = ((nrm : ℂ) * (nrm : ℂ)) := by
      have hSq : (nrm * nrm : ℝ) = ∑ p : Label B, Complex.normSq (v p) :=
        Real.mul_self_sqrt hNormSqPos.le
      calc ∑ p : Label B, star (v p) * v p
          = ∑ p : Label B, ((Complex.normSq (v p) : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Complex.star_def, mul_comm, Complex.mul_conj]
        _ = ((∑ p : Label B, Complex.normSq (v p) : ℝ) : ℂ) := by rw [Complex.ofReal_sum]
        _ = (((nrm * nrm : ℝ) : ℂ)) := by rw [hSq]
        _ = (nrm : ℂ) * (nrm : ℂ) := by rw [Complex.ofReal_mul]
    rw [hNormEq]
    field_simp [hnrmNe]
  have huNe : u ≠ 0 := fun h0 => by
    simp [h0] at huUnit
  -- Every `w ∈ colSpace g k` is a scalar multiple of `u` (since `finrank = 1`)!
  have hSpanU : Submodule.span ℂ ({u} : Set (Label B → ℂ)) = colSpace g k := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huMem)
    · rw [finrank_span_singleton huNe, hRk]
  let U : QMat := Matrix.of fun c a => ∑ p : Label B, star (u p) * siteBlock g p k c a
  have hCol : HasFactoredColumn g k u U := by
    intro r
    ext c a
    have hMemCA : (fun p : Label B => siteBlock g p k c a) ∈ Submodule.span ℂ ({u} : Set (Label B → ℂ)) := by
      rw [hSpanU]
      exact Submodule.subset_span ⟨(c, a), rfl⟩
    rw [Submodule.mem_span_singleton] at hMemCA
    obtain ⟨α, hα⟩ := hMemCA
    have hαEq : U c a = α := by
      change ∑ p : Label B, star (u p) * siteBlock g p k c a = α
      have hFun : ∀ p, siteBlock g p k c a = α * u p := fun p => by
        simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hα p).symm
      simp_rw [hFun]
      calc ∑ p : Label B, star (u p) * (α * u p)
          = α * ∑ p : Label B, star (u p) * u p := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = α := by rw [huUnit, mul_one]
    have hVal := congrFun hα r
    simp only [Matrix.smul_apply, smul_eq_mul, hαEq]
    simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using hVal.symm
  have hU_l : Uᴴ * U = 1 := by
    ext a b
    have hEntry := congrFun (congrFun hgU (a, k)) (b, k)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
      and_true] at hEntry
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), Finset.sum_comm] at hEntry
    have hLHS :
        (∑ p : Label B, ∑ c : Qubit, star (g (c, p) (a, k)) * g (c, p) (b, k)) = (Uᴴ * U) a b := by
      have hStep (p : Label B) (c : Qubit) :
          star (g (c, p) (a, k)) * g (c, p) (b, k) =
            (star (u p) * u p) * (star (U c a) * U c b) := by
        have h1 : g (c, p) (a, k) = u p * U c a := by
          simpa [siteBlock, Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun (hCol p) c) a
        have h2 : g (c, p) (b, k) = u p * U c b := by
          simpa [siteBlock, Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun (hCol p) c) b
        rw [h1, h2, star_mul']; ring
      simp_rw [hStep]
      rw [Finset.sum_comm]
      have hPull :
          (∑ c : Qubit, ∑ p : Label B, (star (u p) * u p) * (star (U c a) * U c b)) =
            (∑ p : Label B, star (u p) * u p) * ∑ c : Qubit, star (U c a) * U c b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul]
      rw [hPull, huUnit, one_mul]
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [← hLHS, hEntry]
    simp [Matrix.one_apply]
  exact ⟨u, U, hU_l, mul_eq_one_comm.mp hU_l, hCol⟩

/-- **UNCONDITIONAL SINGLE-EDGE `S_A = ⊥` COLUMN-FACTORIZATION THEOREM (`S8-ColFact-A`):**
Whenever `H` is single-edge on `{x, y}` (`x ≠ y`, `∀ i j, H i j ≠ 0 → (i = x ∧ j = y) ∨ (i = y ∧ j = x)`)
and `siteASubgroupSpan ctx = ⊥`, EVERY `g` with `localLiftA g ∈ ctx.G` has **unitarily factored
columns at EVERY non-edge label `k ∉ {x, y}`**!
Directly supplies `HasFactoredColumn` for `S7-Cross` (`crossSite_factorColumnPullback_mem_fullSliceBSpan`)! -/
theorem singleEdge_siteASubgroupSpan_eq_bot_implies_nonEdge_colFactored
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hxy : x ≠ y)
    (hSingle : ∀ i j : Label B, H i j ≠ 0 → (i = x ∧ j = y) ∨ (i = y ∧ j = x))
    (hBot : siteASubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G) :
    ∀ k : Label B, k ≠ x → k ≠ y →
      ∃ (u : Label B → ℂ) (U : QMat),
        Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ HasFactoredColumn g k u U := by
  have hgU : gᴴ * g = 1 := (siteGate_unitary_of_localLiftA_mem_G ctx hg).1
  -- Index the pairwise-orthogonal family by `Option {k : Label B // k ≠ x ∧ k ≠ y}`:
  -- `none` ↦ `colSpace g x ⊔ colSpace g y`, `some k` ↦ `colSpace g k.1`!
  let Rest := {k : Label B // k ≠ x ∧ k ≠ y}
  let V : Option Rest → Submodule ℂ (Label B → ℂ) := fun o =>
    match o with
    | none => colSpace g x ⊔ colSpace g y
    | some k => colSpace g k.1
  have hNonEdgeOrth (a b : Label B) (hab : a ≠ b) (hHa : a ≠ x ∧ a ≠ y ∨ b ≠ x ∧ b ≠ y) :
      ∀ u ∈ colSpace g a, ∀ v ∈ colSpace g b, ∑ p : Label B, star (u p) * v p = 0 := by
    have hHba : H a b = 0 := by
      by_contra hNe
      rcases hSingle a b hNe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    have hX := (single_nonEdge_mem_kernel_and_sectorPure ctx H hk (Ne.symm hab) hHba).1
    exact fun u hu v hv => siteASubgroupSpan_eq_bot_implies_colVec_orthog ctx hBot hg hX hu hv
  have hOrth : ∀ a b : Option Rest, a ≠ b →
      ∀ u ∈ V a, ∀ v ∈ V b, ∑ p : Label B, star (u p) * v p = 0 := by
    intro a b hab u hu v hv
    cases a with
    | none =>
      cases b with
      | none => exact absurd rfl hab
      | some k =>
        rw [Submodule.mem_sup] at hu
        obtain ⟨ux, hux, uy, huy, rfl⟩ := hu
        have h1 := hNonEdgeOrth x k.1 (Ne.symm k.2.1) (Or.inr k.2) ux hux v hv
        have h2 := hNonEdgeOrth y k.1 (Ne.symm k.2.2) (Or.inr k.2) uy huy v hv
        simp only [Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib, h1, h2, add_zero]
    | some k =>
      cases b with
      | none =>
        rw [Submodule.mem_sup] at hv
        obtain ⟨vx, hvx, vy, hvy, rfl⟩ := hv
        have h1 := hNonEdgeOrth k.1 x k.2.1 (Or.inl k.2) u hu vx hvx
        have h2 := hNonEdgeOrth k.1 y k.2.2 (Or.inl k.2) u hu vy hvy
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h1, h2, add_zero]
      | some l =>
        have hkl : k.1 ≠ l.1 := fun h => hab (congrArg some (Subtype.ext h))
        exact hNonEdgeOrth k.1 l.1 hkl (Or.inl k.2) u hu v hv
  have hSumLe := sum_finrank_le_card_of_pairwise_orthog V hOrth
  rw [Fintype.sum_option] at hSumLe
  have hTwo : 2 ≤ Module.finrank ℂ (V none) := two_le_finrank_colSpace_sup hgU hxy
  have hOne : ∀ r : Rest, 1 ≤ Module.finrank ℂ (V (some r)) := fun r =>
    one_le_finrank_colSpace hgU r.1
  have hCardRest : 2 + Fintype.card Rest = Fintype.card (Label B) := by
    have hPart : Fintype.card {k : Label B // k = x ∨ k = y} + Fintype.card Rest =
        Fintype.card (Label B) := by
      have h1 := Fintype.card_subtype_compl (fun k : Label B => k = x ∨ k = y)
      have hLe := Fintype.card_subtype_le (fun k : Label B => k = x ∨ k = y)
      have hEq : Fintype.card {k : Label B // ¬(k = x ∨ k = y)} = Fintype.card Rest :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun k => not_or)
      omega
    have hPairCard : Fintype.card {k : Label B // k = x ∨ k = y} = 2 := by
      have hFinset : (Finset.univ.filter (fun k : Label B => k = x ∨ k = y)) = {x, y} := by
        ext k; simp
      rw [Fintype.card_subtype, hFinset, Finset.card_pair hxy]
    omega
  intro k hkx hky
  let rk : Rest := ⟨k, hkx, hky⟩
  have hRkEq : Module.finrank ℂ (colSpace g k) = 1 := by
    have hSplit :
        Module.finrank ℂ (V (some rk)) +
          ∑ r ∈ Finset.univ.erase rk, Module.finrank ℂ (V (some r)) =
        ∑ r : Rest, Module.finrank ℂ (V (some r)) :=
      Finset.add_sum_erase Finset.univ (fun r : Rest => Module.finrank ℂ (V (some r)))
        (Finset.mem_univ rk)
    have hRestLower : (Finset.univ.erase rk).card ≤
        ∑ r ∈ Finset.univ.erase rk, Module.finrank ℂ (V (some r)) := by
      calc (Finset.univ.erase rk).card
          = ∑ _r ∈ Finset.univ.erase rk, 1 := by simp
        _ ≤ ∑ r ∈ Finset.univ.erase rk, Module.finrank ℂ (V (some r)) :=
              Finset.sum_le_sum fun r _ => hOne r
    have hEraseCard : (Finset.univ.erase rk).card + 1 = Fintype.card Rest := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ rk), Finset.card_univ]
      exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨rk⟩)
    have hGe1 : 1 ≤ Module.finrank ℂ (V (some rk)) := hOne rk
    change Module.finrank ℂ (V (some rk)) = 1
    omega
  exact hasFactoredColumn_of_finrank_colSpace_eq_one hgU k hRkEq

/-- **UNCONDITIONAL SINGLE-EDGE `S_B = ⊥` COLUMN-FACTORIZATION THEOREM (`S8-ColFact-B`, Exact Site-B Mirror):** -/
theorem singleEdge_siteBSubgroupSpan_eq_bot_implies_nonEdge_colFactored
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hxy : x ≠ y)
    (hSingle : ∀ i j : Label B, H i j ≠ 0 → (i = x ∧ j = y) ∨ (i = y ∧ j = x))
    (hBot : siteBSubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G) :
    ∀ k : Label B, k ≠ x → k ≠ y →
      ∃ (u : Label B → ℂ) (U : QMat),
        Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ HasFactoredColumn g k u U := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact singleEdge_siteASubgroupSpan_eq_bot_implies_nonEdge_colFactored ctx.swap H hkSw x y hxy hSingle
    hBot ((localLiftA_mem_G_swap_iff ctx g).mpr hg)

end SingleEdgeColumnFactorization

/-! ## Section 5: Standalone Unconditional Chart-Level Consumer Returns (`11/1000`, ZERO `hBranch`!) -/

section StandaloneConsumerReturns

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S7-Rank-A` → `11/1000`, ZERO `hBranch`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_fullSliceASpan_rank
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (hGt : 4 < Module.finrank ℂ (fullSliceASpan ctx) + operatorSchmidtRank ctx) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_fullSliceASpan_rank_gt ctx hGt).elim

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S7-Rank-B` → `11/1000`, ZERO `hBranch`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_fullSliceBSpan_rank
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (hGt : 4 < Module.finrank ℂ (fullSliceBSpan ctx) + operatorSchmidtRank ctx.swap) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_fullSliceBSpan_rank_gt ctx hGt).elim

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S7-Full-A` → `11/1000`, ZERO `hBranch`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_fullOpSchmidtRank_nonzero_fullSliceA
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (hFull : operatorSchmidtRank ctx = 4)
    {M : QMat} (hMem : M ∈ fullSliceASpan ctx) (hNe : M ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceA ctx hFull hMem hNe).elim

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S7-Full-B` → `11/1000`, ZERO `hBranch`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_fullOpSchmidtRank_nonzero_fullSliceB
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (hFull : operatorSchmidtRank ctx.swap = 4)
    {M : QMat} (hMem : M ∈ fullSliceBSpan ctx) (hNe : M ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceB ctx hFull hMem hNe).elim

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S7-Slice-A` → `11/1000`, Arbitrary-Rank `ω`, ZERO `hBranch`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_eigenUnit_in_fullSliceASpan
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (U : QMat) (lam : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hDiag : Uᴴ * relativeClockA ctx * U = Matrix.diagonal lam) (hlam : lam 0 ≠ lam 1)
    (hMem : eigenUnit U 1 0 ∈ fullSliceASpan ctx) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_eigenUnit_in_fullSliceASpan ctx U lam hUl hUr hDiag hlam hMem).elim

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S7-Slice-B` → `11/1000`, Arbitrary-Rank `ω`, ZERO `hBranch`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_eigenUnit_in_fullSliceBSpan
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (U : QMat) (lam : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hDiag : Uᴴ * relativeClockB ctx * U = Matrix.diagonal lam) (hlam : lam 0 ≠ lam 1)
    (hMem : eigenUnit U 1 0 ∈ fullSliceBSpan ctx) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_eigenUnit_in_fullSliceBSpan ctx U lam hUl hUr hDiag hlam hMem).elim

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S7-PosDef-A` → `11/1000`, Arbitrary-Rank `ω`, ZERO `hBranch`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_posDef_in_fullSliceASpan
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    {M : QMat} (hMem : M ∈ fullSliceASpan ctx) (hPD : M.PosDef) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_posDef_in_fullSliceASpan ctx hMem hPD).elim

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S7-PosDef-B` → `11/1000`, Arbitrary-Rank `ω`, ZERO `hBranch`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_posDef_in_fullSliceBSpan
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    {M : QMat} (hMem : M ∈ fullSliceBSpan ctx) (hPD : M.PosDef) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_posDef_in_fullSliceBSpan ctx hMem hPD).elim

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S7-Cross-r4-A` → `11/1000`, Closes `r_op = 4, S_A = S_B = 0`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_crossSite_pullback_nonzero_r4_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (hFull : operatorSchmidtRank ctx = 4)
    (g_A g_B : SiteGate (Fin rest)) (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    (i j : Label (Fin rest)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single i j (1 : ℂ)))
    (u_i u_j : Label (Fin rest) → ℂ) (U_i U_j : QMat)
    (hUi : U_iᴴ * U_i = 1) (hUj : U_jᴴ * U_j = 1)
    (hCol_i : HasFactoredColumn g_B i u_i U_i) (hCol_j : HasFactoredColumn g_B j u_j U_j)
    (Z : QMat)
    (hNe : (∑ p : Label (Fin rest),
        (∑ s : Label (Fin rest), u_j s • siteBlock g_A p s)ᴴ * Z *
          (∑ r : Label (Fin rest), u_i r • siteBlock g_A p r)) ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hMem := crossSite_factorColumnPullback_mem_fullSliceASpan ctx g_A g_B hgA hgB i j hX
    u_i u_j U_i U_j hUi hUj hCol_i hCol_j 0 Z
  simp only [pow_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hMem
  exact (ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceA ctx hFull hMem hNe).elim

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S7-Cross-r4-B` → `11/1000`, Closes `r_op = 4, S_A = S_B = 0`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_crossSite_pullback_nonzero_r4_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (hFull : operatorSchmidtRank ctx.swap = 4)
    (g_A g_B : SiteGate (Fin rest)) (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    (i j : Label (Fin rest)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single i j (1 : ℂ)))
    (u_i u_j : Label (Fin rest) → ℂ) (U_i U_j : QMat)
    (hUi : U_iᴴ * U_i = 1) (hUj : U_jᴴ * U_j = 1)
    (hCol_i : HasFactoredColumn g_A i u_i U_i) (hCol_j : HasFactoredColumn g_A j u_j U_j)
    (Z : QMat)
    (hNe : (∑ p : Label (Fin rest),
        (∑ s : Label (Fin rest), u_j s • siteBlock g_B p s)ᴴ * Z *
          (∑ r : Label (Fin rest), u_i r • siteBlock g_B p r)) ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hMem := crossSite_factorColumnPullback_mem_fullSliceBSpan ctx g_A g_B hgA hgB i j hX
    u_i u_j U_i U_j hUi hUj hCol_i hCol_j 0 Z
  simp only [pow_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hMem
  exact (ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceB ctx hFull hMem hNe).elim

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S7-Clock-Comm-Diag-A` → `11/1000`, Arbitrary-Rank `ω`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_commuting_clock_crossOrder_diag_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (U : QMat) (α β : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LA 0 * U = Matrix.diagonal α)
    (hD1 : Uᴴ * ctx.LA 1 * U = Matrix.diagonal β)
    (M : QMat)
    (hOrb : ∀ n : ℕ, ((ctx.LA 0) ^ n)ᴴ * M * (ctx.LA 1) ^ n ∈ fullSliceASpan ctx)
    (h00 : (Uᴴ * M * U) 0 0 ≠ 0) (h11 : (Uᴴ * M * U) 1 1 ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_commuting_clock_crossOrder_diag_A ctx U α β hUl hUr hD0 hD1 M hOrb h00 h11).elim

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S7-Clock-Comm-Diag-B` → `11/1000`, Arbitrary-Rank `ω`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_commuting_clock_crossOrder_diag_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (U : QMat) (α β : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LB 0 * U = Matrix.diagonal α)
    (hD1 : Uᴴ * ctx.LB 1 * U = Matrix.diagonal β)
    (M : QMat)
    (hOrb : ∀ n : ℕ, ((ctx.LB 0) ^ n)ᴴ * M * (ctx.LB 1) ^ n ∈ fullSliceBSpan ctx)
    (h00 : (Uᴴ * M * U) 0 0 ≠ 0) (h11 : (Uᴴ * M * U) 1 1 ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_commuting_clock_crossOrder_diag_B ctx U α β hUl hUr hD0 hD1 M hOrb h00 h11).elim

end StandaloneConsumerReturns

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIUniformExit
