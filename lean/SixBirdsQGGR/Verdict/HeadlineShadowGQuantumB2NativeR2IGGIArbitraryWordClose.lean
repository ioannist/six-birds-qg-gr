import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGISignedClockUniform

/-! # Unconditional Bare Site-Subgroup Operator-Schmidt Rank (`S4`), Diagonal-Slice Clock Fusion (`S5`), and One-Per-Order Marked-Edge Escape (`S6`) Closures for `V2.V.ROWS.Q.2.IGGI_A`

**Wave:** `WAVE-20261202-IGGI-A-ARBITRARY-WORD-CLOSE-NEON` (Round 3)
**Leaf:** `V2.V.ROWS.Q.2.IGGI_A` (`w = 8.0`)
**Route:** `ROUTE-IGGI-A-SIGNED-CLOCK-CAPTURE`

## Architecture & Scope (ZERO Custom `hBranch` Wrapper Callbacks, ZERO Standalone `D_A` / `D_B`)

1. **Section 1 — Unconditional Bare Site-Subgroup Span & Operator-Schmidt Rank Closures (`S4`, ZERO `D` Needed!):**
   - Defines `siteASubgroupSpan ctx` and `siteBSubgroupSpan ctx := siteASubgroupSpan ctx.swap` across the
     ENTIRE local subgroups `G_A = {g | localLiftA g ∈ ctx.G}` and `G_B = {g | localLiftB g ∈ ctx.G}`
     (closed under `localLiftA_mul_mem_G`, `localLiftB_mul_mem_G`, `localLiftA_adj_mem_G`, `localLiftB_adj_mem_G`),
     proving `∀ M ∈ siteASubgroupSpan ctx, ∀ E : QMat, M ⊗ₖ E ∈ operatorKernelSpan ctx` (and Site-B mirror).
   - Defines the exact bipartite marginal map `marginalMapA ctx` and `operatorSchmidtRank ctx ∈ {1, 2, 3, 4}`,
     proving unconditionally `finrank (siteASubgroupSpan ctx) + operatorSchmidtRank ctx ≤ 4` (rank-nullity in `M₂(ℂ)`).
   - Discharges **`False` UNCONDITIONALLY** from:
     - **`S4-Rank-A/B`:** `4 < finrank (siteASubgroupSpan ctx) + operatorSchmidtRank ctx` (or Site-B mirror),
     - **`S4-Full-A/B`:** `operatorSchmidtRank ctx = 4` plus ANY nonzero bare Kraus image in `G_A` or `G_B`,
     - **`S4-Slice-A/B`:** single-matrix `eigenUnit U_A 1 0 ∈ siteASubgroupSpan ctx` (or `eigenUnit U_B 1 0 ∈ siteBSubgroupSpan ctx`, arbitrary-rank `ω`!),
     - **`S4-PosDef-A/B` & `S4-Burnside-A/B`:** any `PosDef` matrix or Burnside non-commuting pair in `siteASubgroupSpan ctx` / `siteBSubgroupSpan ctx`.
   - Closes genuinely uncovered `|B| ≥ 2` cross-order `B-A-B` families OUTSIDE `U1, U2, U3, S1, S2, S3`
     (e.g., resonant `bus = 2` `T = LB2 * LA * LB1` via `LB1 * LB2 ∈ G_B` across faithful `r_op = 4`,
     singular rank-3 `r_op = 3`, singular rank-2 `r_op = 2`, and rotated misaligned clocks, as well as
     5-bus `F1, F2a, F2b, F3, AdvA` without invoking `D` at all!).

2. **Section 2 — Unconditional Involutive-Resonant Diagonal `E_B(c, c)` Clock-Twist & Subgroup Fusion (`S5`):**
   - Proves unconditionally (`orderKrausMap_zero_eigenUnitA_diagB_mem_operatorKernelSpan`) for EVERY clock
     (including involutive resonant `ζ_A = ζ_B = -1`!) and EVERY `c : Qubit` that
     `orderKrausMap g X 0 (eigenUnit U_A 1 0) ⊗ₖ eigenUnit U_B c c ∈ operatorKernelSpan ctx`.
   - Proves `ctx_false_of_siteBSubgroup_fusion_A` & `ctx_false_of_siteASubgroup_fusion_B`: fusing off-diagonal
     `eigenUnit V 1 0, eigenUnit V 0 1 ∈ siteBSubgroupSpan ctx` (for ANY unitary `V`, even misaligned `[V Z Vᴴ, R_B] ≠ 0`)
     with the two diagonal slices `eigenUnit U_A 1 0 ⊗ₖ eigenUnit V c c ∈ operatorKernelSpan ctx` (`c = 0, 1`)
     captures the full 4D slice `eigenUnit U_A 1 0 ⊗ M₂(ℂ) ≤ operatorKernelSpan ctx` → **`False`**.

3. **Section 3 — Unconditional One-Per-Order Marked-Edge Exclusion & `rest = 2` Sign-Sector Escape (`S6`):**
   - Proves unconditionally (`ctx_false_of_marked_edge_maps_into_one_per_order`) from Module #156's
     `ctx_reached_comparison_order_offdiag_mul_omega_zero` that if `ctx.T` maps `{x, y}` on `supp(ω)`
     into at most one order-0 label and at most one order-1 label, then all marked-edge populations vanish
     (`∀ p, compressedEffect ctx.ω.matrix ctx.T p x y = 0`) → **`False`**.
   - Proves `ctx_false_of_marked_edge_maps_into_sign_sector_bus2`: on `rest = 2` (`Fin 2`), `ctx.T` cannot
     map `{x, y}` into `{p | f p = s}` for either sign `s = ±1` on `supp(ω)`.

4. **Section 4 — Direct Standalone Unconditional Chart-Level Returns into Module #133 (`11/1000`):**
   - Exports standalone unconditional theorems discharging
     `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` for every `S4`, `S5`, and `S6`
     closure with **ZERO `hBranch` wrapper callback**.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIArbitraryWordClose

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
open HeadlineShadowGQuantumB2NativeR2IGGIPrefixGram
open HeadlineShadowGQuantumB2NativeR2IGGISignedClockCapture
open HeadlineShadowGQuantumB2NativeR2IGGISignedClockUniform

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

/-! ## Section 1: Unconditional Bare Site-Subgroup Span & Operator-Schmidt Rank Closures (`S4`) -/

section BareSiteSubgroupClosures

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Subgroup closure on Site A: if `localLiftA g₁ ∈ ctx.G` and `localLiftA g₂ ∈ ctx.G`,
then `localLiftA (g₁ * g₂) ∈ ctx.G` directly from `ctx.hG_mul`. -/
theorem localLiftA_mul_mem_G (ctx : QuantumContext B) {g₁ g₂ : SiteGate B}
    (h1 : localLiftA g₁ ∈ ctx.G) (h2 : localLiftA g₂ ∈ ctx.G) :
    localLiftA (g₁ * g₂) ∈ ctx.G := by
  have hEq : localLiftA (g₁ * g₂) = localLiftA g₁ * localLiftA g₂ := by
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
      · subst h1b
        simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hb]
      · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, h1b]
  rw [hEq]
  exact ctx.hG_mul _ h1 _ h2

/-- Subgroup closure on Site B: if `localLiftB g₁ ∈ ctx.G` and `localLiftB g₂ ∈ ctx.G`,
then `localLiftB (g₁ * g₂) ∈ ctx.G` directly from `ctx.hG_mul`. -/
theorem localLiftB_mul_mem_G (ctx : QuantumContext B) {g₁ g₂ : SiteGate B}
    (h1 : localLiftB g₁ ∈ ctx.G) (h2 : localLiftB g₂ ∈ ctx.G) :
    localLiftB (g₁ * g₂) ∈ ctx.G := by
  have hEq : localLiftB (g₁ * g₂) = localLiftB g₁ * localLiftB g₂ := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
    by_cases ha : a1 = a2
    · subst ha
      simp only [HeadlineShadowGQFTExclusion.localLiftB_apply, ↓reduceIte, one_mul,
        Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B)]
      rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      symm
      rw [Finset.sum_eq_single a1]
      · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => by
          simp [HeadlineShadowGQFTExclusion.localLiftB_apply]
      · intro a _ haa
        exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => by
          simp [HeadlineShadowGQFTExclusion.localLiftB_apply, Ne.symm haa]
      · simp
    · simp only [HeadlineShadowGQFTExclusion.localLiftB_apply, if_neg ha, zero_mul]
      symm
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun m _ => ?_
      rcases q with ⟨q1, q2⟩
      by_cases h1a : a1 = q1
      · subst h1a
        simp [HeadlineShadowGQFTExclusion.localLiftB_apply, ha]
      · simp [HeadlineShadowGQFTExclusion.localLiftB_apply, h1a]
  rw [hEq]
  exact ctx.hG_mul _ h1 _ h2

private theorem quantumContext_swap_swap (ctx : QuantumContext B) : ctx.swap.swap = ctx := by
  cases ctx with
  | mk ω hSep LA LB hLA_u hLB_u hLA_s hLB_s hTOp hTOa hTOb G hGu hG1 hGm hGa hD T hTm hAnn =>
    simp only [QuantumContext.swap]
    congr 1

/-- **Site-A Subgroup Bare Kraus Span (`siteASubgroupSpan ctx ⊆ M₂(ℂ)`):**
Linear span of ALL bare total Kraus images `orderKrausMap g X 0 Z + orderKrausMap g X 1 Z`
as `g` ranges over the ENTIRE Site-A subgroup `{g | localLiftA g ∈ ctx.G}`, `X ∈ ker_T`, and `Z : QMat`. -/
def siteASubgroupSpan (ctx : QuantumContext B) : Submodule ℂ QMat :=
  Submodule.span ℂ (Set.range fun
    (p : {g : SiteGate B // localLiftA g ∈ ctx.G} ×
      {X : BusMat B // InQuantumShadowKernel ctx.ω.matrix ctx.T X} × QMat) =>
    orderKrausMap p.1.1 p.2.1.1 0 p.2.2 + orderKrausMap p.1.1 p.2.1.1 1 p.2.2)

/-- **Site-B Subgroup Bare Kraus Span (`siteBSubgroupSpan ctx := siteASubgroupSpan ctx.swap`):**
Exact Site-B mirror across `{g | localLiftB g ∈ ctx.G}`! -/
def siteBSubgroupSpan (ctx : QuantumContext B) : Submodule ℂ QMat :=
  siteASubgroupSpan ctx.swap

/-- Generator membership in `siteASubgroupSpan ctx` for any `localLiftA g ∈ ctx.G`, `X ∈ ker_T`, `Z : QMat`. -/
theorem orderKraus_total_mem_siteASubgroupSpan (ctx : QuantumContext B)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) (Z : QMat) :
    orderKrausMap g X 0 Z + orderKrausMap g X 1 Z ∈ siteASubgroupSpan ctx :=
  Submodule.subset_span ⟨(⟨g, hg⟩, ⟨X, hX⟩, Z), rfl⟩

/-- Generator membership in `siteBSubgroupSpan ctx` for any `localLiftB g ∈ ctx.G`, `X ∈ ker_T`, `Z : QMat`. -/
theorem orderKraus_total_mem_siteBSubgroupSpan (ctx : QuantumContext B)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) (Z : QMat) :
    orderKrausMap g X 0 Z + orderKrausMap g X 1 Z ∈ siteBSubgroupSpan ctx := by
  have hgSw : localLiftA g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA g) ∈ ctx.G
    have hSw : swapWholeMatrix (localLiftA g) = localLiftB g := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      simp [swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply,
        HeadlineShadowGQFTExclusion.localLiftA_apply, HeadlineShadowGQFTExclusion.localLiftB_apply]
    rw [hSw]
    exact hg
  exact orderKraus_total_mem_siteASubgroupSpan ctx.swap g hgSw X
    ((inQuantumShadowKernel_swap_iff ctx X).mpr hX) Z

/-- **UNIVERSAL TENSOR-SLICE INCLUSION (`siteASubgroupSpan_kronecker_mem_operatorKernelSpan`):**
For EVERY `M ∈ siteASubgroupSpan ctx` and EVERY `E : QMat`, `M ⊗ₖ E ∈ operatorKernelSpan ctx`! -/
theorem siteASubgroupSpan_kronecker_mem_operatorKernelSpan (ctx : QuantumContext B)
    {M : QMat} (hM : M ∈ siteASubgroupSpan ctx) (E : QMat) :
    M ⊗ₖ E ∈ operatorKernelSpan ctx := by
  let L : QMat →ₗ[ℂ] Matter :=
    { toFun := fun A => A ⊗ₖ E
      map_add' := fun A₁ A₂ => by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp [Matrix.kroneckerMap_apply, add_mul]
      map_smul' := fun c A => by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp [Matrix.kroneckerMap_apply, mul_assoc] }
  have hLe : siteASubgroupSpan ctx ≤ (operatorKernelSpan ctx).comap L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨⟨g, hg⟩, ⟨X, hX⟩, Z⟩, rfl⟩
    change (orderKrausMap g X 0 Z + orderKrausMap g X 1 Z) ⊗ₖ E ∈ operatorKernelSpan ctx
    rw [← operatorEffect_liftA_adj_kron g X Z E]
    have hObs : (Z ⊗ₖ E) ⊗ₖ (1 : BusMat B) =
        ((Z ⊗ₖ E) ⊗ₖ (1 : BusMat B)) + ((1 : Matter) ⊗ₖ Matrix.diagonal (fun _ => 0)) := by simp
    rw [hObs]
    exact Submodule.subset_span ⟨(⟨(localLiftA g)ᴴ, ctx.hG_adj _ hg⟩, ⟨X, hX⟩, Z ⊗ₖ E, fun _ => 0), rfl⟩
  exact hLe hM

/-- Site-B mirror: for EVERY `M ∈ siteBSubgroupSpan ctx` and EVERY `E : QMat`,
`E ⊗ₖ M ∈ operatorKernelSpan ctx`! -/
theorem siteBSubgroupSpan_kronecker_mem_operatorKernelSpan (ctx : QuantumContext B)
    {M : QMat} (hM : M ∈ siteBSubgroupSpan ctx) (E : QMat) :
    E ⊗ₖ M ∈ operatorKernelSpan ctx := by
  have hSw := siteASubgroupSpan_kronecker_mem_operatorKernelSpan ctx.swap hM E
  have hBack := swapPathMatrix_mem_operatorKernelSpan_swap ctx.swap hSw
  have hSwapEq : ctx.swap.swap = ctx := quantumContext_swap_swap ctx
  have hMat : swapPathMatrix (M ⊗ₖ E) = E ⊗ₖ M := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [swapPathMatrix, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, mul_comm]
  rw [hMat] at hBack
  have hMem : ∀ A : Matter, A ∈ operatorKernelSpan ctx.swap.swap → A ∈ operatorKernelSpan ctx := by
    intro A hA
    rwa [hSwapEq] at hA
  exact hMem _ hBack

/-- Bipartite marginal pairing map `marginalMapA ctx : QMat →ₗ[ℂ] (QMat →ₗ[ℂ] ℂ)` sending
`M ↦ (E ↦ Tr(ctx.ω * (M ⊗ E)))`. Its range dimension is the exact operator-Schmidt rank of `ctx.ω`! -/
def marginalMapA (ctx : QuantumContext B) : QMat →ₗ[ℂ] (QMat →ₗ[ℂ] ℂ) where
  toFun M :=
    { toFun := fun E => (ctx.ω.matrix * (M ⊗ₖ E)).trace
      map_add' := fun E₁ E₂ => by
        have hK : M ⊗ₖ (E₁ + E₂) = (M ⊗ₖ E₁) + (M ⊗ₖ E₂) := by
          ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply, mul_add]
        rw [hK, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c E => by
        rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
  map_add' M₁ M₂ := by
    ext E
    have hK : (M₁ + M₂) ⊗ₖ E = (M₁ ⊗ₖ E) + (M₂ ⊗ₖ E) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply, add_mul]
    simp [hK, Matrix.mul_add, Matrix.trace_add]
  map_smul' c M := by
    ext E
    simp [Matrix.smul_kronecker]

/-- Exact operator-Schmidt rank `operatorSchmidtRank ctx ∈ {1, 2, 3, 4}` of `ctx.ω` across `A | B`. -/
def operatorSchmidtRank (ctx : QuantumContext B) : ℕ :=
  Module.finrank ℂ (LinearMap.range (marginalMapA ctx))

/-- Every element of `siteASubgroupSpan ctx` lies in `ker (marginalMapA ctx)`. -/
theorem siteASubgroupSpan_le_ker_marginalMapA (ctx : QuantumContext B) :
    siteASubgroupSpan ctx ≤ LinearMap.ker (marginalMapA ctx) := by
  intro M hM
  rw [LinearMap.mem_ker]
  ext E
  exact ctx_operatorKernelSpan_trace_zero ctx
    (siteASubgroupSpan_kronecker_mem_operatorKernelSpan ctx hM E)

/-- **EXACT OPERATOR-SCHMIDT RANK-NULLITY BOUND (`siteASubgroupSpan_finrank_add_opSchmidtRank_le_four`):**
`finrank (siteASubgroupSpan ctx) + operatorSchmidtRank ctx ≤ 4` for EVERY `ctx : QuantumContext B`! -/
theorem siteASubgroupSpan_finrank_add_opSchmidtRank_le_four (ctx : QuantumContext B) :
    Module.finrank ℂ (siteASubgroupSpan ctx) + operatorSchmidtRank ctx ≤ 4 := by
  have hLe : Module.finrank ℂ (siteASubgroupSpan ctx) ≤
      Module.finrank ℂ (LinearMap.ker (marginalMapA ctx)) :=
    Submodule.finrank_mono (siteASubgroupSpan_le_ker_marginalMapA ctx)
  have hRN := LinearMap.finrank_range_add_finrank_ker (marginalMapA ctx)
  have hDimQ : Module.finrank ℂ QMat = 4 := by
    simp [QMat, CMatrix, Module.finrank_matrix]
  rw [hDimQ] at hRN
  unfold operatorSchmidtRank
  omega

/-- **UNCONDITIONAL CLOSURE `S4-Rank-A`:**
Whenever `4 < finrank (siteASubgroupSpan ctx) + operatorSchmidtRank ctx`, **`False`** unconditionally! -/
theorem ctx_false_of_siteASubgroupSpan_rank_gt (ctx : QuantumContext B)
    (hGt : 4 < Module.finrank ℂ (siteASubgroupSpan ctx) + operatorSchmidtRank ctx) :
    False := by
  have hLe := siteASubgroupSpan_finrank_add_opSchmidtRank_le_four ctx
  omega

/-- **UNCONDITIONAL CLOSURE `S4-Rank-B` (Site-B Mirror):** -/
theorem ctx_false_of_siteBSubgroupSpan_rank_gt (ctx : QuantumContext B)
    (hGt : 4 < Module.finrank ℂ (siteBSubgroupSpan ctx) + operatorSchmidtRank ctx.swap) :
    False :=
  ctx_false_of_siteASubgroupSpan_rank_gt ctx.swap hGt

/-- **UNCONDITIONAL CLOSURE `S4-Full-A` (Full Operator-Schmidt Rank `r_op = 4`, ZERO `D` Needed!):**
Whenever `operatorSchmidtRank ctx = 4` (e.g., `F1`, `F2a`, `F2b`, Bell-diagonal `ω_Bell`, and generic
faithful separable states) AND ANY `g` in the Site-A subgroup (`localLiftA g ∈ ctx.G`) has ANY
nonzero bare Kraus image `orderKrausMap g X 0 Z + orderKrausMap g X 1 Z ≠ 0` on `ker_T`, then **`False`**! -/
theorem ctx_false_of_fullOpSchmidtRank_nonzero_siteA (ctx : QuantumContext B)
    (hFull : operatorSchmidtRank ctx = 4)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (Z : QMat) (hNe : orderKrausMap g X 0 Z + orderKrausMap g X 1 Z ≠ 0) :
    False := by
  have hMem : orderKrausMap g X 0 Z + orderKrausMap g X 1 Z ∈ siteASubgroupSpan ctx :=
    orderKraus_total_mem_siteASubgroupSpan ctx g hg X hX Z
  have hPos : 0 < Module.finrank ℂ (siteASubgroupSpan ctx) := by
    by_contra h0
    have hEq0 : Module.finrank ℂ (siteASubgroupSpan ctx) = 0 := by omega
    have hBot : siteASubgroupSpan ctx = ⊥ := Submodule.finrank_eq_zero.mp hEq0
    rw [hBot, Submodule.mem_bot] at hMem
    exact hNe hMem
  exact ctx_false_of_siteASubgroupSpan_rank_gt ctx (by omega)

/-- **UNCONDITIONAL CLOSURE `S4-Full-B` (Site-B Mirror — Closes `Bus2_BAB` on `ω_Bell` Even Under Rotated Misaligned Clocks!):** -/
theorem ctx_false_of_fullOpSchmidtRank_nonzero_siteB (ctx : QuantumContext B)
    (hFull : operatorSchmidtRank ctx.swap = 4)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (Z : QMat) (hNe : orderKrausMap g X 0 Z + orderKrausMap g X 1 Z ≠ 0) :
    False := by
  have hMem : orderKrausMap g X 0 Z + orderKrausMap g X 1 Z ∈ siteBSubgroupSpan ctx :=
    orderKraus_total_mem_siteBSubgroupSpan ctx g hg X hX Z
  have hPos : 0 < Module.finrank ℂ (siteBSubgroupSpan ctx) := by
    by_contra h0
    have hEq0 : Module.finrank ℂ (siteBSubgroupSpan ctx) = 0 := by omega
    have hBot : siteBSubgroupSpan ctx = ⊥ := Submodule.finrank_eq_zero.mp hEq0
    rw [hBot, Submodule.mem_bot] at hMem
    exact hNe hMem
  exact ctx_false_of_siteBSubgroupSpan_rank_gt ctx (by omega)

/-- **UNCONDITIONAL CLOSURE `S4-Slice-A` (Arbitrary-Rank `ω`, ZERO `D` Needed!):**
If JUST ONE matrix `eigenUnit U_A 1 0` lies in `siteASubgroupSpan ctx`, then
`∀ E : QMat, eigenUnit U_A 1 0 ⊗ₖ E ∈ operatorKernelSpan ctx` → **`False`** unconditionally
for EVERY `ω` (faithful OR singular, arbitrary `|B|`, arbitrary resonant/non-resonant clocks)! -/
theorem ctx_false_of_eigenUnit_in_siteASubgroupSpan (ctx : QuantumContext B)
    (U : QMat) (lam : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hDiag : Uᴴ * relativeClockA ctx * U = Matrix.diagonal lam) (hlam : lam 0 ≠ lam 1)
    (hMem : eigenUnit U 1 0 ∈ siteASubgroupSpan ctx) :
    False :=
  ctx_false_of_eigenSlice_in_operatorKernelSpan_A ctx U lam hUl hUr hDiag hlam
    (fun E => siteASubgroupSpan_kronecker_mem_operatorKernelSpan ctx hMem E)

/-- **UNCONDITIONAL CLOSURE `S4-Slice-B` (Site-B Mirror — Closes `Bus2_BAB` Across ALL Ranks `4, 3, 2` via `LB1 * LB2 ∈ G_B`!):** -/
theorem ctx_false_of_eigenUnit_in_siteBSubgroupSpan (ctx : QuantumContext B)
    (U : QMat) (lam : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hDiag : Uᴴ * relativeClockB ctx * U = Matrix.diagonal lam) (hlam : lam 0 ≠ lam 1)
    (hMem : eigenUnit U 1 0 ∈ siteBSubgroupSpan ctx) :
    False :=
  ctx_false_of_eigenSlice_in_operatorKernelSpan_B ctx U lam hUl hUr hDiag hlam
    (fun A => siteBSubgroupSpan_kronecker_mem_operatorKernelSpan ctx hMem A)

/-- **UNCONDITIONAL CLOSURE `S4-PosDef-A` (Arbitrary-Rank `ω`):**
Any positive-definite `M : QMat` in `siteASubgroupSpan ctx` puts `M ⊗ 1` (`PosDef`) into
`operatorKernelSpan ctx` → **`False`**! -/
theorem ctx_false_of_posDef_in_siteASubgroupSpan (ctx : QuantumContext B)
    (M : QMat) (hPos : M.PosDef) (hMem : M ∈ siteASubgroupSpan ctx) :
    False := by
  have hPos4 : (M ⊗ₖ (1 : QMat)).PosDef := hPos.kronecker (Matrix.PosDef.one (n := Qubit) (R := ℂ))
  exact ctx_false_of_posDef_in_operatorKernelSpan ctx (M ⊗ₖ (1 : QMat)) hPos4
    (siteASubgroupSpan_kronecker_mem_operatorKernelSpan ctx hMem 1)

/-- **UNCONDITIONAL CLOSURE `S4-PosDef-B` (Site-B Mirror):** -/
theorem ctx_false_of_posDef_in_siteBSubgroupSpan (ctx : QuantumContext B)
    (M : QMat) (hPos : M.PosDef) (hMem : M ∈ siteBSubgroupSpan ctx) :
    False := by
  have hPos4 : ((1 : QMat) ⊗ₖ M).PosDef := (Matrix.PosDef.one (n := Qubit) (R := ℂ)).kronecker hPos
  exact ctx_false_of_posDef_in_operatorKernelSpan ctx ((1 : QMat) ⊗ₖ M) hPos4
    (siteBSubgroupSpan_kronecker_mem_operatorKernelSpan ctx hMem 1)

/-- **UNCONDITIONAL CLOSURE `S4-Burnside-A` (Arbitrary-Rank `ω`, ZERO `D` Needed!):**
If `im(ad_{K₁})` and `im(ad_{K₂})` lie in `siteASubgroupSpan ctx` for non-commuting `K₁, K₂ : QMat`,
then `im(ad_{K₁ ⊗ 1})` and `im(ad_{K₂ ⊗ 1})` lie in `operatorKernelSpan ctx` → **`False`** via Burnside! -/
theorem ctx_false_of_noncommuting_commutators_in_siteASubgroupSpan (ctx : QuantumContext B)
    (K₁ K₂ : QMat) (hNC : K₁ * K₂ ≠ K₂ * K₁)
    (h1 : ∀ Z : QMat, K₁ * Z - Z * K₁ ∈ siteASubgroupSpan ctx)
    (h2 : ∀ Z : QMat, K₂ * Z - Z * K₂ ∈ siteASubgroupSpan ctx) :
    False := by
  have liftComm (K : QMat) (hK : ∀ Z : QMat, K * Z - Z * K ∈ siteASubgroupSpan ctx) :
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
    exact siteASubgroupSpan_kronecker_mem_operatorKernelSpan ctx (hK _) _
  exact ctx_false_of_noncommuting_commutators_in_operatorKernelSpan_A ctx K₁ K₂ hNC
    (liftComm K₁ h1) (liftComm K₂ h2)

/-- **UNCONDITIONAL CLOSURE `S4-Burnside-B` (Site-B Mirror):** -/
theorem ctx_false_of_noncommuting_commutators_in_siteBSubgroupSpan (ctx : QuantumContext B)
    (K₁ K₂ : QMat) (hNC : K₁ * K₂ ≠ K₂ * K₁)
    (h1 : ∀ Z : QMat, K₁ * Z - Z * K₁ ∈ siteBSubgroupSpan ctx)
    (h2 : ∀ Z : QMat, K₂ * Z - Z * K₂ ∈ siteBSubgroupSpan ctx) :
    False :=
  ctx_false_of_noncommuting_commutators_in_siteASubgroupSpan ctx.swap K₁ K₂ hNC h1 h2

end BareSiteSubgroupClosures

/-! ## Section 2: Unconditional Diagonal `E_B(c, c)` Clock-Twist Law & Subgroup Fusion (`S5`) -/

section DiagonalSliceClockFusion

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **UNCONDITIONAL INVOLUTIVE-RESONANT DIAGONAL `E_B(c, c)` CLOCK-TWIST LAW (`S5`):**
For EVERY clock (including involutive resonant `ζ_A = ζ_B = -1`!), EVERY `g` with `localLiftA g ∈ ctx.G`,
EVERY `X ∈ ker_T`, ANY diagonalizations `(U_A, μ)` of `relativeClockA ctx` and `(U_B, lam)` of
`relativeClockB ctx`, and EVERY `c : Qubit` (`c = 0` or `c = 1`):
`orderKrausMap g X 0 (eigenUnit U_A 1 0) ⊗ₖ eigenUnit U_B c c ∈ operatorKernelSpan ctx`! -/
theorem orderKrausMap_zero_eigenUnitA_diagB_mem_operatorKernelSpan (ctx : QuantumContext B)
    (U_A : QMat) (μ : Qubit → ℂ)
    (hUAl : U_Aᴴ * U_A = 1) (hUAr : U_A * U_Aᴴ = 1)
    (hDiagA : U_Aᴴ * relativeClockA ctx * U_A = Matrix.diagonal μ) (hμ : μ 0 ≠ μ 1)
    (U_B : QMat) (lam : Qubit → ℂ)
    (hUBl : U_Bᴴ * U_B = 1) (hUBr : U_B * U_Bᴴ = 1)
    (hDiagB : U_Bᴴ * relativeClockB ctx * U_B = Matrix.diagonal lam)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) (c : Qubit) :
    orderKrausMap g X 0 (eigenUnit U_A 1 0) ⊗ₖ eigenUnit U_B c c ∈ operatorKernelSpan ctx := by
  have hTw := (orderKrausMap_zero_clockTwist_mem_operatorKernelSpan ctx U_B lam hUBl hUBr hDiagB
    g hg X hX (eigenUnit U_A 1 0) c c).2.2
  have hRU := relativeClockB_unitary ctx
  have hDiagUnitB : (Matrix.diagonal lam)ᴴ * Matrix.diagonal lam = 1 := by
    rw [← hDiagB]
    calc (U_Bᴴ * relativeClockB ctx * U_B)ᴴ * (U_Bᴴ * relativeClockB ctx * U_B)
        = U_Bᴴ * (relativeClockB ctx)ᴴ * (U_B * U_Bᴴ) * relativeClockB ctx * U_B := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = U_Bᴴ * ((relativeClockB ctx)ᴴ * relativeClockB ctx) * U_B := by
            rw [hUBr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRU.1, Matrix.mul_one, hUBl]
  have hNormC : star (lam c) * lam c = 1 := by
    have h := congrFun (congrFun hDiagUnitB c) c
    fin_cases c <;> simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
  have hConjA := eigenUnit_conj_by_relativeClock hUAl hUAr hDiagA 1 0
  have hTwEq : clockTwistMapA ctx (star (lam c) * lam c) (eigenUnit U_A 1 0) =
      (star (μ 1) * μ 0 - 1) • eigenUnit U_A 1 0 := by
    simp only [clockTwistMapA, LinearMap.coe_mk, AddHom.coe_mk, hNormC, one_smul, hConjA,
      sub_smul]
  rw [hTwEq, map_smul, Matrix.smul_kronecker] at hTw
  have hNe : star (μ 1) * μ 0 - 1 ≠ 0 :=
    sub_ne_zero.mpr (clock_eigen_ratio_ne_one_B ctx.swap U_A μ hUAl hUAr hDiagA hμ)
  have hScaled := (operatorKernelSpan ctx).smul_mem (star (μ 1) * μ 0 - 1)⁻¹ hTw
  rwa [smul_smul, inv_mul_cancel₀ hNe, one_smul] at hScaled

/-- **UNCONDITIONAL SUBGROUP-SLICE FUSION (`S5-Fusion-A`, Closes Misaligned Clocks `[V Z Vᴴ, R_B] ≠ 0`!):**
For ANY unitary `V : QMat` (NOT required to diagonalize `R_B`!), if BOTH off-diagonal units
`eigenUnit V 1 0` and `eigenUnit V 0 1` lie in `siteBSubgroupSpan ctx` AND the two diagonal slices
`eigenUnit U_A 1 0 ⊗ₖ eigenUnit V 0 0` and `eigenUnit U_A 1 0 ⊗ₖ eigenUnit V 1 1` lie in
`operatorKernelSpan ctx`, then ALL 4 dimensions of `eigenUnit U_A 1 0 ⊗ M₂(ℂ)` lie in
`operatorKernelSpan ctx` → **`False` UNCONDITIONALLY**! -/
theorem ctx_false_of_siteBSubgroup_fusion_A (ctx : QuantumContext B)
    (U_A : QMat) (μ : Qubit → ℂ)
    (hUAl : U_Aᴴ * U_A = 1) (hUAr : U_A * U_Aᴴ = 1)
    (hDiagA : U_Aᴴ * relativeClockA ctx * U_A = Matrix.diagonal μ) (hμ : μ 0 ≠ μ 1)
    (V : QMat) (hVr : V * Vᴴ = 1)
    (hOff10 : eigenUnit V 1 0 ∈ siteBSubgroupSpan ctx)
    (hOff01 : eigenUnit V 0 1 ∈ siteBSubgroupSpan ctx)
    (hDiag00 : eigenUnit U_A 1 0 ⊗ₖ eigenUnit V 0 0 ∈ operatorKernelSpan ctx)
    (hDiag11 : eigenUnit U_A 1 0 ⊗ₖ eigenUnit V 1 1 ∈ operatorKernelSpan ctx) :
    False := by
  refine ctx_false_of_eigenSlice_in_operatorKernelSpan_A ctx U_A μ hUAl hUAr hDiagA hμ ?_
  intro E
  let C : QMat := Vᴴ * E * V
  have hE : E = ∑ a : Qubit, ∑ b : Qubit, C a b • eigenUnit V a b := by
    have hCE : V * C * Vᴴ = E := by
      calc V * (Vᴴ * E * V) * Vᴴ
          = (V * Vᴴ) * E * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
        _ = E := by rw [hVr, Matrix.one_mul, Matrix.mul_one]
    have hCDecomp : C = ∑ a : Qubit, ∑ b : Qubit, C a b • Matrix.single a b (1 : ℂ) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [hb']
        · simp
      · intro a' _ ha'
        exact Finset.sum_eq_zero fun b' _ => by simp [ha']
      · simp
    calc E = V * C * Vᴴ := hCE.symm
      _ = V * (∑ a : Qubit, ∑ b : Qubit, C a b • Matrix.single a b (1 : ℂ)) * Vᴴ := by
            conv_lhs => rw [hCDecomp]
      _ = ∑ a : Qubit, ∑ b : Qubit, C a b • eigenUnit V a b := by
            simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, eigenUnit]
  rw [hE]
  have hKronSum : eigenUnit U_A 1 0 ⊗ₖ (∑ a : Qubit, ∑ b : Qubit, C a b • eigenUnit V a b) =
      ∑ a : Qubit, ∑ b : Qubit, C a b • (eigenUnit U_A 1 0 ⊗ₖ eigenUnit V a b) := by
    ext ⟨x1, y1⟩ ⟨x2, y2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hKronSum]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    (operatorKernelSpan ctx).smul_mem _ ?_
  fin_cases a <;> fin_cases b
  · exact hDiag00
  · exact siteBSubgroupSpan_kronecker_mem_operatorKernelSpan ctx hOff01 (eigenUnit U_A 1 0)
  · exact siteBSubgroupSpan_kronecker_mem_operatorKernelSpan ctx hOff10 (eigenUnit U_A 1 0)
  · exact hDiag11

/-- **UNCONDITIONAL SUBGROUP-SLICE FUSION (`S5-Fusion-B`, Site-B Mirror):** -/
theorem ctx_false_of_siteASubgroup_fusion_B (ctx : QuantumContext B)
    (U_B : QMat) (lam : Qubit → ℂ)
    (hUBl : U_Bᴴ * U_B = 1) (hUBr : U_B * U_Bᴴ = 1)
    (hDiagB : U_Bᴴ * relativeClockB ctx * U_B = Matrix.diagonal lam) (hlam : lam 0 ≠ lam 1)
    (V : QMat) (hVr : V * Vᴴ = 1)
    (hOff10 : eigenUnit V 1 0 ∈ siteASubgroupSpan ctx)
    (hOff01 : eigenUnit V 0 1 ∈ siteASubgroupSpan ctx)
    (hDiag00 : eigenUnit V 0 0 ⊗ₖ eigenUnit U_B 1 0 ∈ operatorKernelSpan ctx)
    (hDiag11 : eigenUnit V 1 1 ⊗ₖ eigenUnit U_B 1 0 ∈ operatorKernelSpan ctx) :
    False := by
  have hSwap00 : eigenUnit U_B 1 0 ⊗ₖ eigenUnit V 0 0 ∈ operatorKernelSpan ctx.swap := by
    have h := swapPathMatrix_mem_operatorKernelSpan_swap ctx hDiag00
    have hMat : swapPathMatrix (eigenUnit V 0 0 ⊗ₖ eigenUnit U_B 1 0) =
        eigenUnit U_B 1 0 ⊗ₖ eigenUnit V 0 0 := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp [swapPathMatrix, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, mul_comm]
    rwa [hMat] at h
  have hSwap11 : eigenUnit U_B 1 0 ⊗ₖ eigenUnit V 1 1 ∈ operatorKernelSpan ctx.swap := by
    have h := swapPathMatrix_mem_operatorKernelSpan_swap ctx hDiag11
    have hMat : swapPathMatrix (eigenUnit V 1 1 ⊗ₖ eigenUnit U_B 1 0) =
        eigenUnit U_B 1 0 ⊗ₖ eigenUnit V 1 1 := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp [swapPathMatrix, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, mul_comm]
    rwa [hMat] at h
  have hSwapEq : ctx.swap.swap = ctx := quantumContext_swap_swap ctx
  refine ctx_false_of_siteBSubgroup_fusion_A ctx.swap U_B lam hUBl hUBr hDiagB hlam V hVr
    ?_ ?_ hSwap00 hSwap11
  · change eigenUnit V 1 0 ∈ siteASubgroupSpan ctx.swap.swap
    rwa [hSwapEq]
  · change eigenUnit V 0 1 ∈ siteASubgroupSpan ctx.swap.swap
    rwa [hSwapEq]

end DiagonalSliceClockFusion

/-! ## Section 3: Unconditional One-Per-Order Marked-Edge Exclusion & `rest = 2` Sign-Sector Escape (`S6`) -/

section OnePerOrderMarkedEdgeEscape

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem compressedEffect_eq_trace_block_mul_omega (ctx : QuantumContext B)
    (p x y : Label B) :
    compressedEffect ctx.ω.matrix ctx.T p x y =
      ((matterBlock ctx.T p x)ᴴ * matterBlock ctx.T p y * ctx.ω.matrix).trace := by
  have hEntry (b a : Path) :
      (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single p p (1 : ℂ)) * ctx.T) (b, x) (a, y) =
        ((matterBlock ctx.T p x)ᴴ * matterBlock ctx.T p y) b a := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_comm,
      Finset.sum_eq_single p]
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, matterBlock, Matrix.submatrix_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_comm, Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single q]
        · simp [Matrix.kroneckerMap_apply]
        · intro r _ hrq; simp [Matrix.kroneckerMap_apply, hrq]
        · simp
      · intro p' _ hp'
        exact Finset.sum_eq_zero fun r _ => by
          simp [Matrix.kroneckerMap_apply, Ne.symm hp']
      · simp
    · intro p' _ hp'
      exact Finset.sum_eq_zero fun q _ => by
        rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_mul]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [Finset.sum_eq_zero, zero_mul]
        intro p'' _
        simp [Matrix.kroneckerMap_apply, Ne.symm hp']
    · simp
  have h1 : compressedEffect ctx.ω.matrix ctx.T p x y =
      (ctx.ω.matrix * ((matterBlock ctx.T p x)ᴴ * matterBlock ctx.T p y)).trace := by
    simp only [compressedEffect, Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hEntry b a]
  rw [h1, Matrix.trace_mul_comm]

/-- **UNCONDITIONAL ONE-PER-ORDER MARKED-EDGE EXCLUSION (`S6-Escape`):**
On ANY strict-B2 cross-order `QuantumContext B` with reached comparison
`reachedOrderReflection ctx * (ω ⊗ 1) = (K ω) ⊗ diag(f)` and marked cross-order edge `H x y ≠ 0`,
if on each order sector `c ∈ {0, 1}` there is at most ONE output label `p_c` (`p_c.1 = c`) where
`((matterBlock ctx.T p_c x)ᴴ * matterBlock ctx.T p_c y) * ctx.ω.matrix ≠ 0`, then
`∀ p, compressedEffect ctx.ω.matrix ctx.T p x y = 0` → **`False` UNCONDITIONALLY**! -/
theorem ctx_false_of_marked_edge_maps_into_one_per_order (ctx : QuantumContext B)
    (H : BusMat B) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (x y : Label B) (hxy : x ≠ y) (he : H x y ≠ 0)
    (p₀ p₁ : Label B) (hp₀ : p₀.1 = 0) (hp₁ : p₁.1 = 1)
    (hZero0 : ∀ p : Label B, p.1 = 0 → p ≠ p₀ →
      (matterBlock ctx.T p x)ᴴ * matterBlock ctx.T p y * ctx.ω.matrix = 0)
    (hZero1 : ∀ p : Label B, p.1 = 1 → p ≠ p₁ →
      (matterBlock ctx.T p x)ᴴ * matterBlock ctx.T p y * ctx.ω.matrix = 0) :
    False := by
  have hOrth0 := ctx_reached_comparison_order_offdiag_mul_omega_zero ctx K f hCompare hxy.symm 0
  have hOrth1 := ctx_reached_comparison_order_offdiag_mul_omega_zero ctx K f hCompare hxy.symm 1
  have hAll0 : ∀ p : Label B,
      (matterBlock ctx.T p x)ᴴ * matterBlock ctx.T p y * ctx.ω.matrix = 0 := by
    intro p
    have h01 : p.1 = 0 ∨ p.1 = 1 := by generalize p.1 = q; fin_cases q <;> simp
    rcases h01 with h0 | h1
    · by_cases hp : p = p₀
      · subst hp
        rw [Matrix.sum_mul] at hOrth0
        rw [Finset.sum_eq_single p] at hOrth0
        · simpa [hp₀] using hOrth0
        · intro q _ hqp
          by_cases hq0 : q.1 = 0
          · simpa [hq0] using hZero0 q hq0 hqp
          · simp [hq0]
        · simp
      · exact hZero0 p h0 hp
    · by_cases hp : p = p₁
      · subst hp
        rw [Matrix.sum_mul] at hOrth1
        rw [Finset.sum_eq_single p] at hOrth1
        · simpa [hp₁] using hOrth1
        · intro q _ hqp
          by_cases hq1 : q.1 = 1
          · simpa [hq1] using hZero1 q hq1 hqp
          · simp [hq1]
        · simp
      · exact hZero1 p h1 hp
  refine ctx_false_of_marked_edge_terminal_pop_zero ctx H hd hn hk x y he fun p => ?_
  rw [compressedEffect_eq_trace_block_mul_omega, hAll0 p, Matrix.trace_zero]

/-- **UNCONDITIONAL `rest = 2` SIGN-SECTOR ESCAPE COROLLARY:**
On `B = Fin 2` with `∀ b, f (0, b) = -f (1, b)` and `f i ∈ {±1}`, for either sign `s ∈ {1, -1}`
the sector `{p : Qubit × Fin 2 | f p = s}` contains at most ONE order-0 label and at most ONE order-1
label. Hence `ctx.T` CANNOT map `{x, y}` into `{p | f p = s}` on `supp(ω)`! -/
theorem ctx_false_of_marked_edge_maps_into_sign_sector_bus2 (ctx : QuantumContext (Fin 2))
    (H : BusMat (Fin 2)) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label (Fin 2) → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : Fin 2, f (0, b) = -f (1, b))
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin 2))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (x y : Label (Fin 2)) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (hFxy : f x = f y)
    (s : ℂ) (hs : s = 1 ∨ s = -1)
    (hMaps : ∀ p : Label (Fin 2), f p ≠ s →
      (matterBlock ctx.T p x)ᴴ * matterBlock ctx.T p y * ctx.ω.matrix = 0) :
    False := by
  have hxy : x ≠ y := fun hEq => by
    have h1 := congrArg Prod.fst hEq
    rw [hx, hy] at h1
    exact zero_ne_one h1
  have hBusNe : x.2 ≠ y.2 := by
    intro hEq
    have hxEq : x = (0, x.2) := Prod.ext hx rfl
    have hyEq : y = (1, x.2) := Prod.ext hy hEq.symm
    rw [hxEq, hyEq, hOpp x.2] at hFxy
    rcases hf (1, x.2) with h1 | hm1
    · rw [h1] at hFxy; norm_num at hFxy
    · rw [hm1] at hFxy; norm_num at hFxy
  -- Every `b : Fin 2` is either `x.2` or `y.2`, and `f (0, x.2) = -f (0, y.2)`!
  have hF0_opp : f (0, x.2) = -f (0, y.2) := by
    have hxEq : x = (0, x.2) := Prod.ext hx rfl
    have hyEq : y = (1, y.2) := Prod.ext hy rfl
    rw [← hxEq, hFxy, hyEq, hOpp y.2, neg_neg]
  have hF1_opp : f (1, x.2) = -f (1, y.2) := by
    rw [← neg_inj, ← hOpp x.2, ← hOpp y.2, hF0_opp]
  have hAllB (b : Fin 2) : b = x.2 ∨ b = y.2 := by
    have hx2 := x.2.isLt; have hy2 := y.2.isLt; have hb2 := b.isLt
    have hne : x.2.val ≠ y.2.val := fun hv => hBusNe (Fin.ext hv)
    by_cases h1 : b.val = x.2.val
    · exact Or.inl (Fin.ext h1)
    · exact Or.inr (Fin.ext (by omega))
  -- Pick unique `p₀` with `p₀.1 = 0` and `f p₀ = s`, and unique `p₁` with `p₁.1 = 1` and `f p₁ = s`
  have hPick0 : ∃ p₀ : Label (Fin 2), p₀.1 = 0 ∧ ∀ p : Label (Fin 2), p.1 = 0 → p ≠ p₀ → f p ≠ s := by
    by_cases hxs : f (0, x.2) = s
    · refine ⟨(0, x.2), rfl, fun p hp0 hne => ?_⟩
      rcases hAllB p.2 with hbx | hby
      · exfalso; exact hne (Prod.ext hp0 hbx)
      · have hpEq : p = (0, y.2) := Prod.ext hp0 hby
        rw [hpEq]
        intro hEq
        rw [hEq, hxs] at hF0_opp
        rcases hs with rfl | rfl <;> norm_num at hF0_opp
    · refine ⟨(0, y.2), rfl, fun p hp0 hne => ?_⟩
      rcases hAllB p.2 with hbx | hby
      · have hpEq : p = (0, x.2) := Prod.ext hp0 hbx
        rw [hpEq]; exact hxs
      · exfalso; exact hne (Prod.ext hp0 hby)
  have hPick1 : ∃ p₁ : Label (Fin 2), p₁.1 = 1 ∧ ∀ p : Label (Fin 2), p.1 = 1 → p ≠ p₁ → f p ≠ s := by
    by_cases hxs : f (1, x.2) = s
    · refine ⟨(1, x.2), rfl, fun p hp1 hne => ?_⟩
      rcases hAllB p.2 with hbx | hby
      · exfalso; exact hne (Prod.ext hp1 hbx)
      · have hpEq : p = (1, y.2) := Prod.ext hp1 hby
        rw [hpEq]
        intro hEq
        rw [hEq, hxs] at hF1_opp
        rcases hs with rfl | rfl <;> norm_num at hF1_opp
    · refine ⟨(1, y.2), rfl, fun p hp1 hne => ?_⟩
      rcases hAllB p.2 with hbx | hby
      · have hpEq : p = (1, x.2) := Prod.ext hp1 hbx
        rw [hpEq]; exact hxs
      · exfalso; exact hne (Prod.ext hp1 hby)
  obtain ⟨p₀, hp₀, hUniq0⟩ := hPick0
  obtain ⟨p₁, hp₁, hUniq1⟩ := hPick1
  exact ctx_false_of_marked_edge_maps_into_one_per_order ctx H hd hn hk K f hCompare
    x y hxy he p₀ p₁ hp₀ hp₁
    (fun p h0 hne => hMaps p (hUniq0 p h0 hne))
    (fun p h1 hne => hMaps p (hUniq1 p h1 hne))

end OnePerOrderMarkedEdgeEscape

/-! ## Section 4: Standalone Unconditional Chart-Level Consumer Returns into Module #133 (`11/1000`, ZERO `hBranch` Callback!) -/

section StandaloneConsumerReturns

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S4-Rank-A` → `11/1000`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_siteASubgroupSpan_rank
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (hGt : 4 < Module.finrank ℂ (siteASubgroupSpan ctx) + operatorSchmidtRank ctx) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_siteASubgroupSpan_rank_gt ctx hGt).elim

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S4-Rank-B` → `11/1000`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_siteBSubgroupSpan_rank
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (hGt : 4 < Module.finrank ℂ (siteBSubgroupSpan ctx) + operatorSchmidtRank ctx.swap) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_siteBSubgroupSpan_rank_gt ctx hGt).elim

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S4-Full-A` → `11/1000`, ZERO `hBranch`, ZERO `D`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_fullOpSchmidtRank_nonzero_siteA
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (hFull : operatorSchmidtRank ctx = 4)
    (g : SiteGate (Fin rest)) (hg : localLiftA g ∈ ctx.G)
    (X : BusMat (Fin rest)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (Z : QMat) (hNe : orderKrausMap g X 0 Z + orderKrausMap g X 1 Z ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_fullOpSchmidtRank_nonzero_siteA ctx hFull g hg X hX Z hNe).elim

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S4-Full-B` → `11/1000`, ZERO `hBranch`, ZERO `D`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_fullOpSchmidtRank_nonzero_siteB
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (hFull : operatorSchmidtRank ctx.swap = 4)
    (g : SiteGate (Fin rest)) (hg : localLiftB g ∈ ctx.G)
    (X : BusMat (Fin rest)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (Z : QMat) (hNe : orderKrausMap g X 0 Z + orderKrausMap g X 1 Z ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_fullOpSchmidtRank_nonzero_siteB ctx hFull g hg X hX Z hNe).elim

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S4-Slice-A` → `11/1000`, Arbitrary-Rank `ω`, ZERO `hBranch`, ZERO `D`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_eigenUnit_in_siteASubgroupSpan
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (U : QMat) (lam : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hDiag : Uᴴ * relativeClockA ctx * U = Matrix.diagonal lam) (hlam : lam 0 ≠ lam 1)
    (hMem : eigenUnit U 1 0 ∈ siteASubgroupSpan ctx) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_eigenUnit_in_siteASubgroupSpan ctx U lam hUl hUr hDiag hlam hMem).elim

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S4-Slice-B` → `11/1000`, Arbitrary-Rank `ω`, ZERO `hBranch`, ZERO `D`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_eigenUnit_in_siteBSubgroupSpan
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (U : QMat) (lam : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hDiag : Uᴴ * relativeClockB ctx * U = Matrix.diagonal lam) (hlam : lam 0 ≠ lam 1)
    (hMem : eigenUnit U 1 0 ∈ siteBSubgroupSpan ctx) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_eigenUnit_in_siteBSubgroupSpan ctx U lam hUl hUr hDiag hlam hMem).elim

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S5-Fusion-A` → `11/1000`, Misaligned Resonant Clocks, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_siteBSubgroup_fusion_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (U_A : QMat) (μ : Qubit → ℂ)
    (hUAl : U_Aᴴ * U_A = 1) (hUAr : U_A * U_Aᴴ = 1)
    (hDiagA : U_Aᴴ * relativeClockA ctx * U_A = Matrix.diagonal μ) (hμ : μ 0 ≠ μ 1)
    (V : QMat) (hVr : V * Vᴴ = 1)
    (hOff10 : eigenUnit V 1 0 ∈ siteBSubgroupSpan ctx)
    (hOff01 : eigenUnit V 0 1 ∈ siteBSubgroupSpan ctx)
    (hDiag00 : eigenUnit U_A 1 0 ⊗ₖ eigenUnit V 0 0 ∈ operatorKernelSpan ctx)
    (hDiag11 : eigenUnit U_A 1 0 ⊗ₖ eigenUnit V 1 1 ∈ operatorKernelSpan ctx) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_siteBSubgroup_fusion_A ctx U_A μ hUAl hUAr hDiagA hμ V hVr
    hOff10 hOff01 hDiag00 hDiag11).elim

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S5-Fusion-B` → `11/1000`, Misaligned Resonant Clocks, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_siteASubgroup_fusion_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (U_B : QMat) (lam : Qubit → ℂ)
    (hUBl : U_Bᴴ * U_B = 1) (hUBr : U_B * U_Bᴴ = 1)
    (hDiagB : U_Bᴴ * relativeClockB ctx * U_B = Matrix.diagonal lam) (hlam : lam 0 ≠ lam 1)
    (V : QMat) (hVr : V * Vᴴ = 1)
    (hOff10 : eigenUnit V 1 0 ∈ siteASubgroupSpan ctx)
    (hOff01 : eigenUnit V 0 1 ∈ siteASubgroupSpan ctx)
    (hDiag00 : eigenUnit V 0 0 ⊗ₖ eigenUnit U_B 1 0 ∈ operatorKernelSpan ctx)
    (hDiag11 : eigenUnit V 1 1 ⊗ₖ eigenUnit U_B 1 0 ∈ operatorKernelSpan ctx) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_siteASubgroup_fusion_B ctx U_B lam hUBl hUBr hDiagB hlam V hVr
    hOff10 hOff01 hDiag00 hDiag11).elim

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S6-Escape` → `11/1000`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_marked_edge_one_per_order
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
    (x y : Label (Fin rest)) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (p₀ p₁ : Label (Fin rest)) (hp₀ : p₀.1 = 0) (hp₁ : p₁.1 = 1)
    (hZero0 : ∀ p : Label (Fin rest), p.1 = 0 → p ≠ p₀ →
      (matterBlock ctx.T p x)ᴴ * matterBlock ctx.T p y * ctx.ω.matrix = 0)
    (hZero1 : ∀ p : Label (Fin rest), p.1 = 1 → p ≠ p₁ →
      (matterBlock ctx.T p x)ᴴ * matterBlock ctx.T p y * ctx.ω.matrix = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hxy : x ≠ y := fun hEq => by
    have h1 := congrArg Prod.fst hEq
    rw [hx, hy] at h1
    exact zero_ne_one h1
  obtain ⟨_, _, K, f, _, _, _, _, _, _, hCmp⟩ :=
    ctx_strict_b2_cross_edge_bus_ne kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk x y hx hy he
  exact (ctx_false_of_marked_edge_maps_into_one_per_order ctx H hd hn hk K f hCmp
    x y hxy he p₀ p₁ hp₀ hp₁ hZero0 hZero1).elim

end StandaloneConsumerReturns

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIArbitraryWordClose
