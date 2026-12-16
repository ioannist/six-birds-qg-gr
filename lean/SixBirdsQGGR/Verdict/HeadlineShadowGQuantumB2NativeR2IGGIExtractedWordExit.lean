import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGISingleAndMultiEdgeClose

/-! # Middle-Clock Cross-Site Pullback (`S7-Cross-MidClock`), Non-Commuting Clock Exclusions (`S7-NonComm-OffDiag` / `S7-NonComm-Rank1Proj`), Multi-Edge Independent-Set Obstruction (`S8-MultiEdge-IndependentSet`), and ZERO-`hNe` Word-Level `r_op = 4` Monomial-Escape Closures (`S8-MonomialEscape-r4`) for `V2.V.ROWS.Q.2.IGGI_A`

**Wave:** `WAVE-20261202D-IGGI-A-EXTRACTED-WORD-EXIT-NEON` (Round 6)
**Leaf:** `V2.V.ROWS.Q.2.IGGI_A` (`w = 8.0`)
**Route:** `ROUTE-IGGI-A-SIGNED-CLOCK-CAPTURE`

## Architecture & Scope (ZERO `hBranch`, ZERO Per-Witness `hNe`, ZERO Standalone `D_A` / `D_B`)

Thin child module of frozen Module #167 (`HeadlineShadowGQuantumB2NativeR2IGGISingleAndMultiEdgeClose.lean`) delivering:
1. **Section 1 — Middle-Clock Cross-Site Pullback (`S7-Cross-MidClock-A/B`) & Non-Commuting Clock Exclusions (`S7-NonComm-OffDiag`, `S7-NonComm-Rank1Proj`):**
   - `crossSite_midClock_factorColumnPullback_mem_fullSliceASpan` & `_B` (plus monomial specializations):
     using ONLY `W = localLiftA g_A * D^m * localLiftB g_B * D^n ∈ ctx.G` (ZERO standalone `D_A`/`D_B`),
     extracts `((LA j.1)^n)ᴴ * ((LA b)^m)ᴴ * M * (LA a)^m * (LA i.1)^n ∈ fullSliceASpan ctx` even on
     same-order non-edges `(i, j)` (`i.1 = j.1`) whenever `g_B` maps `i` into order `a` and `j` into order `b`!
   - `noncommuting_clock_offDiag_nonzero_A`: proves `LA 0 * LA 1 ≠ LA 1 * LA 0` forces BOTH off-diagonal
     entries of `V = Uᴴ * LA 1 * U` (in the `LA 0`-eigenbasis `U`) to be nonzero (`V 0 1 ≠ 0 ∧ V 1 0 ≠ 0`).
   - `ctx_false_of_noncommuting_clock_offDiag_pair_A` & `_B` (`S7-NonComm-OffDiag`): closes EVERY
     non-commuting clock pair (including involutive `Z` vs `H_rot Z H_rot`, `γ = -1`) from the 2D off-diagonal
     subspace `{E_{01}, E_{10}}` + its `(LA 1)ᴴ * · * (LA 0)` image by isolating `1 = E_{00} + E_{11} ∈ fullSliceASpan`
     → **`False` for EVERY `ω` (`r_op = 1, 2, 3, 4`)**!
   - `ctx_false_of_noncommuting_clock_proj_conj_A` & `_B` (`S7-NonComm-Rank1Proj`): for ANY non-commuting
     clock pair and ANY rank-1 eigen-projection `P = eigenUnit U c c` with `(LA 1)ᴴ * P * LA 1 ∈ fullSliceASpan`,
     proves `P + (LA 1)ᴴ * P * LA 1` is strictly **`PosDef`** → **`False` for EVERY `ω` (`r_op = 1, 2, 3, 4`)**!

2. **Section 2 — Unitary Column-Factorization Orthogonality & Multi-Edge Independent-Set Obstruction (`S8-MultiEdge-IndependentSet`):**
   - `colSpace_finrank_eq_one_implies_pairKraus_eq_zero` & `two_le_finrank_colSpace_of_pairKraus_ne_zero`:
     proves that for ANY unitary `g` (`gᴴ * g = 1`) and `x ≠ y`, `finrank (colSpace g x) = 1 → pairKraus g x y = 0`.
   - `multiEdge_siteASubgroupSpan_eq_bot_independentSet_bound` & `_B`:
     for ARBITRARY multi-edge codimension-1 `H` with `siteASubgroupSpan ctx = ⊥`, if ANY `g ∈ G_A` is
     non-zero-collapsed (`pairKraus g x₀ y₀ Z ≠ 0` on one edge), then EVERY independent set `I ⊆ C` of
     non-isolated vertices inside an `H`-disconnected subset `C` satisfies **`2 * I.card ≤ C.card`**!
   - `multiEdge_siteASubgroupSpan_eq_bot_forced_zeroCollapse_of_independentSet` & `_B`:
     contrapositively, whenever **`C.card < 2 * I.card`** (e.g., EVERY 2-edge star/path `|C| = 3, |I| = 2`,
     EVERY star `K_{1, m}` with `m ≥ 2`, EVERY tree with `≥ 3` vertices), **NO non-zero-collapsed gate can exist**:
     EVERY `g ∈ G_A` (and `g_B ∈ G_B`) automatically zero-collapses to **globally unitarily column-factored at EVERY `k : Label B`**!

3. **Section 3 — ZERO-`hNe` Word-Level `r_op = 4` Monomial-Escape Closures (`S8-MonomialEscape-r4`):**
   - `r4_false_of_entangling_and_zeroCollapse_monomial_escape_A` & `_B`:
     for ARBITRARY single-edge OR multi-edge `H` with `operatorSchmidtRank ctx = 4`, if `g_A ∈ G_A` has
     `pairKraus g_A x₀ y₀ Z ≠ 0` on one edge `H x₀ y₀ ≠ 0`, `g_B ∈ G_B` has `pairKraus g_B x₀ y₀ = 0`, and
     `g_B` maps ANY `H`-isolated vertex `k` monomially to `x₀`, then **`False` UNCONDITIONALLY** — with
     **ZERO `hNe`, ZERO `HasFactoredColumn`, ZERO `u_i, U_i`, ZERO `hBranch`**!
   - `singleEdge_r4_false_of_entangling_and_monomial_escape_A` & `_B` and
     `multiEdge_r4_false_of_independentSet_entangling_and_monomial_escape_A` & `_B` (deriving `pairKraus g_B x₀ y₀ = 0`
     automatically from `C.card < 2 * I.card`!).

4. **Section 4 — Standalone Unconditional Chart-Level Consumer Returns (`11/1000`, ZERO `hBranch`, ZERO `hNe`!).**
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIExtractedWordExit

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
open HeadlineShadowGQuantumB2NativeR2IGGIUniformExit
open HeadlineShadowGQuantumB2NativeR2IGGISingleAndMultiEdgeClose

open private matterBlock from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private inQuantumShadowKernel_swap_iff from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private qctx_swap_swap swapWholeMatrix_localLiftA swapWholeMatrix_localLiftB
  localLiftA_mem_G_swap_iff localLiftB_mem_G_swap_iff
  operatorEffect_matter_eq_sum_ue one_le_finrank_colSpace
  sum_finrank_le_card_of_pairwise_orthog hasFactoredColumn_of_finrank_colSpace_eq_one
  unitary_pow_unitary from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIUniformExit
open private operatorEffect_single_eval from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGISingleAndMultiEdgeClose

private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)

/-! ## Section 1: Middle-Clock Cross-Site Pullback (`S7-Cross-MidClock`) & Non-Commuting Clock Exclusions (`S7-NonComm-OffDiag` / `S7-NonComm-Rank1Proj`) -/

section MidClockAndNonCommutingClocks

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
/-- Exact block formula for `(sharedTemporalOp LA LB) ^ m`: diagonal in bus labels with
`(LA r.1) ^ m ⊗ₖ (LB r.1) ^ m` on diagonal block `(r, r)`. -/
theorem matterBlock_sharedTemporalOp_pow (LA LB : Qubit → QMat) (m : ℕ) (r s : Label B) :
    matterBlock ((sharedTemporalOp LA LB) ^ m) r s =
      if r = s then ((LA r.1) ^ m) ⊗ₖ ((LB r.1) ^ m) else 0 := by
  induction m generalizing r s with
  | zero =>
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      by_cases hrs : r = s
      · subst hrs
        by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
          simp [matterBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, ha, hb]
      · simp [matterBlock, Matrix.submatrix_apply, hrs]
  | succ k ih =>
      have hMulBlock :
          matterBlock ((sharedTemporalOp LA LB) ^ (k + 1)) r s =
            ∑ t : Label B,
              matterBlock ((sharedTemporalOp LA LB) ^ k) r t *
                matterBlock (sharedTemporalOp LA LB) t s := by
        rw [pow_succ]
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp only [matterBlock, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.sum_apply]
        rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_comm]
      have hBase (t u : Label B) :
          matterBlock (sharedTemporalOp LA LB) t u =
            if t = u then LA t.1 ⊗ₖ LB t.1 else 0 := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp only [matterBlock, sharedTemporalOp, Matrix.submatrix_apply, Matrix.sum_apply,
          Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply]
        by_cases htu : t = u
        · subst htu
          rw [Finset.sum_eq_single t.1]
          · simp
          · intro c _ hc; simp [Ne.symm hc]
          · simp
        · simp only [if_neg htu, Matrix.zero_apply]
          exact Finset.sum_eq_zero fun c _ => by simp
      rw [hMulBlock]
      rw [Finset.sum_eq_single r]
      · rw [ih r r, if_pos rfl, hBase r s]
        by_cases hrs : r = s
        · subst hrs
          rw [if_pos rfl, if_pos rfl, ← Matrix.mul_kronecker_mul, pow_succ, pow_succ]
        · simp [hrs]
      · intro t _ htr
        rw [ih r t, if_neg (Ne.symm htr), Matrix.zero_mul]
      · simp

omit [Nonempty B] in
/-- Exact matter-block formula for `localLiftA g_A * (sharedTemporalOp LA LB)^m * localLiftB g_B`
when `g_B` has a factored column `(u, U)` at `i` supported in a single order sector `a : Qubit`
(`∀ r, u r ≠ 0 → r.1 = a`). -/
theorem matterBlock_midClock_of_orderSupported_factoredColumn
    (LA LB : Qubit → QMat) (g_A g_B : SiteGate B) (m : ℕ)
    (i : Label B) (a : Qubit) (u : Label B → ℂ) (U : QMat)
    (hCol : HasFactoredColumn g_B i u U) (hSupp : ∀ r : Label B, u r ≠ 0 → r.1 = a)
    (p : Label B) :
    matterBlock (localLiftA g_A * (sharedTemporalOp LA LB) ^ m * localLiftB g_B) p i =
      ((∑ r : Label B, u r • siteBlock g_A p r) * (LA a) ^ m) ⊗ₖ ((LB a) ^ m * U) := by
  have hMul2 (W₁ W₂ : Gate B) (r c : Label B) :
      matterBlock (W₁ * W₂) r c = ∑ t : Label B, matterBlock W₁ r t * matterBlock W₂ t c := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [matterBlock, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.sum_apply]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_comm]
  have hBlockA (r t : Label B) : matterBlock (localLiftA g_A) r t = siteBlock g_A r t ⊗ₖ (1 : QMat) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [matterBlock, Matrix.submatrix_apply, HeadlineShadowGQFTExclusion.localLiftA_apply,
      Matrix.kroneckerMap_apply, siteBlock, Matrix.one_apply]
    by_cases hb : b1 = b2 <;> simp [hb]
  have hBlockB (t c : Label B) : matterBlock (localLiftB g_B) t c = (1 : QMat) ⊗ₖ siteBlock g_B t c := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [matterBlock, Matrix.submatrix_apply, HeadlineShadowGQFTExclusion.localLiftB_apply,
      Matrix.kroneckerMap_apply, siteBlock, Matrix.one_apply]
  rw [hMul2 (localLiftA g_A * (sharedTemporalOp LA LB) ^ m) (localLiftB g_B) p i]
  have hStep (r : Label B) :
      matterBlock (localLiftA g_A * (sharedTemporalOp LA LB) ^ m) p r *
        matterBlock (localLiftB g_B) r i =
      (u r • (siteBlock g_A p r * (LA a) ^ m)) ⊗ₖ ((LB a) ^ m * U) := by
    rw [hMul2 (localLiftA g_A) ((sharedTemporalOp LA LB) ^ m) p r]
    rw [Finset.sum_eq_single r]
    · rw [matterBlock_sharedTemporalOp_pow, if_pos rfl, hBlockA, hBlockB, hCol r,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.kronecker_smul,
        Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.smul_kronecker]
      by_cases hur : u r = 0
      · simp [hur]
      · rw [hSupp r hur]
    · intro t _ htr
      rw [matterBlock_sharedTemporalOp_pow, if_neg htr, Matrix.mul_zero]
    · simp
  simp_rw [hStep]
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

/-- **UNCONDITIONAL MIDDLE+RIGHT CLOCKED CROSS-SITE PULLBACK LAW (`S7-Cross-MidClock-A`):**
Using ONLY `W = localLiftA g_A * D^m * localLiftB g_B * D^n ∈ ctx.G` (ZERO standalone `D_A`/`D_B`!):
whenever `g_B` has unitarily factored columns `(u_i, U_i)` supported in order `a` and `(u_j, U_j)`
supported in order `b` at non-edge `Matrix.single i j 1 ∈ ker_T`, for ALL `m, n : ℕ` and ALL `Z : QMat`:
`((LA j.1)^n)ᴴ * ((LA b)^m)ᴴ * (∑ p, (∑ s, u_j s • g_A(p, s))ᴴ * Z * (∑ r, u_i r • g_A(p, r))) * (LA a)^m * (LA i.1)^n ∈ fullSliceASpan ctx`!
Extracts cross-order clocks `(LA b)^m, (LA a)^m` EVEN ON SAME-ORDER NON-EDGES `(i, j)`! -/
theorem crossSite_midClock_factorColumnPullback_mem_fullSliceASpan (ctx : QuantumContext B)
    (g_A g_B : SiteGate B) (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    (i j : Label B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single i j (1 : ℂ)))
    (a b : Qubit) (u_i u_j : Label B → ℂ) (U_i U_j : QMat)
    (hUi : U_iᴴ * U_i = 1) (hUj : U_jᴴ * U_j = 1)
    (hCol_i : HasFactoredColumn g_B i u_i U_i) (hCol_j : HasFactoredColumn g_B j u_j U_j)
    (hSupp_i : ∀ r : Label B, u_i r ≠ 0 → r.1 = a)
    (hSupp_j : ∀ s : Label B, u_j s ≠ 0 → s.1 = b)
    (m n : ℕ) (Z : QMat) :
    ((ctx.LA j.1) ^ n)ᴴ * ((ctx.LA b) ^ m)ᴴ *
      (∑ p : Label B,
        (∑ s : Label B, u_j s • siteBlock g_A p s)ᴴ * Z *
          (∑ r : Label B, u_i r • siteBlock g_A p r)) *
      (ctx.LA a) ^ m * (ctx.LA i.1) ^ n ∈ fullSliceASpan ctx := by
  intro E
  let E' : QMat :=
    (ctx.LB b) ^ m * U_j * (ctx.LB j.1) ^ n * E *
      ((ctx.LB i.1) ^ n)ᴴ * U_iᴴ * ((ctx.LB a) ^ m)ᴴ
  let W₀ : Gate B := localLiftA g_A * (sharedTemporalOp ctx.LA ctx.LB) ^ m * localLiftB g_B
  let W : Gate B := W₀ * (sharedTemporalOp ctx.LA ctx.LB) ^ n
  have hW₀ : W₀ ∈ ctx.G :=
    ctx.hG_mul _ (ctx.hG_mul _ hgA _ (HeadlineShadowGQuantumB2NativeR2IGGIUniformExit.sharedTemporalOp_pow_mem_G ctx m)) _ hgB
  have hW : W ∈ ctx.G :=
    ctx.hG_mul _ hW₀ _ (HeadlineShadowGQuantumB2NativeR2IGGIUniformExit.sharedTemporalOp_pow_mem_G ctx n)
  have hPure : IsSectorPure (Matrix.single i j (1 : ℂ)) i.1 j.1 := by
    intro r s hrs
    by_contra hNot
    apply hrs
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
        (((ctx.LA b) ^ m)ᴴ *
          (∑ p : Label B,
            (∑ s : Label B, u_j s • siteBlock g_A p s)ᴴ * Z *
              (∑ r : Label B, u_i r • siteBlock g_A p r)) *
          (ctx.LA a) ^ m) ⊗ₖ
        ((((ctx.LB b) ^ m * U_j)ᴴ * E' * ((ctx.LB a) ^ m * U_i))) := by
    rw [operatorEffect_single_eval]
    have hP (p : Label B) :
        (matterBlock W₀ p j)ᴴ * (Z ⊗ₖ E') * matterBlock W₀ p i =
          (((ctx.LA b) ^ m)ᴴ *
            ((∑ s : Label B, u_j s • siteBlock g_A p s)ᴴ * Z *
              (∑ r : Label B, u_i r • siteBlock g_A p r)) *
            (ctx.LA a) ^ m) ⊗ₖ
          (((ctx.LB b) ^ m * U_j)ᴴ * E' * ((ctx.LB a) ^ m * U_i)) := by
      rw [matterBlock_midClock_of_orderSupported_factoredColumn ctx.LA ctx.LB g_A g_B m j b u_j U_j
          hCol_j hSupp_j p,
        matterBlock_midClock_of_orderSupported_factoredColumn ctx.LA ctx.LB g_A g_B m i a u_i U_i
          hCol_i hSupp_i p,
        Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      congr 1
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp_rw [hP]
    have hPull :
        (∑ p : Label B,
          ((ctx.LA b) ^ m)ᴴ *
            ((∑ s : Label B, u_j s • siteBlock g_A p s)ᴴ * Z *
              (∑ r : Label B, u_i r • siteBlock g_A p r)) *
            (ctx.LA a) ^ m) =
        ((ctx.LA b) ^ m)ᴴ *
          (∑ p : Label B,
            (∑ s : Label B, u_j s • siteBlock g_A p s)ᴴ * Z *
              (∑ r : Label B, u_i r • siteBlock g_A p r)) *
          (ctx.LA a) ^ m := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
    rw [← hPull]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  have hEval :
      operatorEffect W (Matrix.single i j (1 : ℂ)) ((Z ⊗ₖ E') ⊗ₖ (1 : BusMat B)) =
        (((ctx.LA j.1) ^ n)ᴴ * ((ctx.LA b) ^ m)ᴴ *
          (∑ p : Label B,
            (∑ s : Label B, u_j s • siteBlock g_A p s)ᴴ * Z *
              (∑ r : Label B, u_i r • siteBlock g_A p r)) *
          (ctx.LA a) ^ m * (ctx.LA i.1) ^ n) ⊗ₖ E := by
    rw [show W = W₀ * (sharedTemporalOp ctx.LA ctx.LB) ^ n from rfl,
      operatorEffect_mul_sharedTemporalOp_pow ctx.LA ctx.LB W₀ _ i.1 j.1 hPure n (Z ⊗ₖ E'),
      hBase, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    congr 1
    · simp only [Matrix.mul_assoc]
    · have hBb := (unitary_pow_unitary (ctx.LB b) (ctx.hLB_unit b).1 (ctx.hLB_unit b).2 m).1
      have hBa := (unitary_pow_unitary (ctx.LB a) (ctx.hLB_unit a).1 (ctx.hLB_unit a).2 m).1
      have hBj := (unitary_pow_unitary (ctx.LB j.1) (ctx.hLB_unit j.1).1 (ctx.hLB_unit j.1).2 n).1
      have hBi := (unitary_pow_unitary (ctx.LB i.1) (ctx.hLB_unit i.1).1 (ctx.hLB_unit i.1).2 n).1
      calc ((ctx.LB j.1) ^ n)ᴴ *
              (((ctx.LB b) ^ m * U_j)ᴴ * E' * ((ctx.LB a) ^ m * U_i)) * (ctx.LB i.1) ^ n
          = ((ctx.LB j.1) ^ n)ᴴ * U_jᴴ * (((ctx.LB b) ^ m)ᴴ * (ctx.LB b) ^ m) * U_j *
              (ctx.LB j.1) ^ n * E * ((ctx.LB i.1) ^ n)ᴴ * U_iᴴ *
              (((ctx.LB a) ^ m)ᴴ * (ctx.LB a) ^ m) * U_i * (ctx.LB i.1) ^ n := by
              simp only [E', Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = ((ctx.LB j.1) ^ n)ᴴ * (U_jᴴ * U_j) * (ctx.LB j.1) ^ n * E *
              ((ctx.LB i.1) ^ n)ᴴ * (U_iᴴ * U_i) * (ctx.LB i.1) ^ n := by
              rw [hBb, hBa, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (((ctx.LB j.1) ^ n)ᴴ * (ctx.LB j.1) ^ n) * E * (((ctx.LB i.1) ^ n)ᴴ * (ctx.LB i.1) ^ n) := by
              rw [hUj, hUi, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = E := by rw [hBj, hBi, Matrix.one_mul, Matrix.mul_one]
  rwa [hEval] at hMem

/-- **UNCONDITIONAL MIDDLE+RIGHT CLOCKED CROSS-SITE PULLBACK LAW (`S7-Cross-MidClock-B`, Exact Site-B Mirror):** -/
theorem crossSite_midClock_factorColumnPullback_mem_fullSliceBSpan (ctx : QuantumContext B)
    (g_A g_B : SiteGate B) (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    (i j : Label B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single i j (1 : ℂ)))
    (a b : Qubit) (u_i u_j : Label B → ℂ) (U_i U_j : QMat)
    (hUi : U_iᴴ * U_i = 1) (hUj : U_jᴴ * U_j = 1)
    (hCol_i : HasFactoredColumn g_A i u_i U_i) (hCol_j : HasFactoredColumn g_A j u_j U_j)
    (hSupp_i : ∀ r : Label B, u_i r ≠ 0 → r.1 = a)
    (hSupp_j : ∀ s : Label B, u_j s ≠ 0 → s.1 = b)
    (m n : ℕ) (Z : QMat) :
    ((ctx.LB j.1) ^ n)ᴴ * ((ctx.LB b) ^ m)ᴴ *
      (∑ p : Label B,
        (∑ s : Label B, u_j s • siteBlock g_B p s)ᴴ * Z *
          (∑ r : Label B, u_i r • siteBlock g_B p r)) *
      (ctx.LB a) ^ m * (ctx.LB i.1) ^ n ∈ fullSliceBSpan ctx := by
  rw [fullSliceBSpan_eq_fullSliceASpan_swap]
  exact crossSite_midClock_factorColumnPullback_mem_fullSliceASpan ctx.swap g_B g_A
    ((localLiftA_mem_G_swap_iff ctx g_B).mpr hgB)
    ((localLiftB_mem_G_swap_iff ctx g_A).mpr hgA)
    i j ((inQuantumShadowKernel_swap_iff ctx _).mpr hX)
    a b u_i u_j U_i U_j hUi hUj hCol_i hCol_j hSupp_i hSupp_j m n Z

/-- **MONOMIAL MIDDLE+RIGHT CLOCKED CROSS-SITE PULLBACK (`S7-Cross-MidClock-Monomial-A`):**
Automatically sets `a = p_i.1` and `b = p_j.1` — directly injecting
`((LA j.1)^n)ᴴ * ((LA p_j.1)^m)ᴴ * pairKraus g_A p_j p_i Z * (LA p_i.1)^m * (LA i.1)^n ∈ fullSliceASpan ctx`! -/
theorem crossSite_midClock_monomialPullback_mem_fullSliceASpan (ctx : QuantumContext B)
    (g_A g_B : SiteGate B) (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    (i j p_i p_j : Label B)
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single i j (1 : ℂ)))
    (U_i U_j : QMat) (hUi : U_iᴴ * U_i = 1) (hUj : U_jᴴ * U_j = 1)
    (hMon_i : ∀ r : Label B, siteBlock g_B r i = if r = p_i then U_i else 0)
    (hMon_j : ∀ r : Label B, siteBlock g_B r j = if r = p_j then U_j else 0)
    (m n : ℕ) (Z : QMat) :
    ((ctx.LA j.1) ^ n)ᴴ * ((ctx.LA p_j.1) ^ m)ᴴ *
      pairKraus g_A p_j p_i Z * (ctx.LA p_i.1) ^ m * (ctx.LA i.1) ^ n ∈ fullSliceASpan ctx := by
  let u_i : Label B → ℂ := fun r => if r = p_i then 1 else 0
  let u_j : Label B → ℂ := fun r => if r = p_j then 1 else 0
  have hCol_i : HasFactoredColumn g_B i u_i U_i := by
    intro r; rw [hMon_i r]; by_cases hr : r = p_i <;> simp [u_i, hr]
  have hCol_j : HasFactoredColumn g_B j u_j U_j := by
    intro r; rw [hMon_j r]; by_cases hr : r = p_j <;> simp [u_j, hr]
  have hSupp_i : ∀ r : Label B, u_i r ≠ 0 → r.1 = p_i.1 := by
    intro r hr; by_cases h : r = p_i
    · rw [h]
    · simp [u_i, h] at hr
  have hSupp_j : ∀ s : Label B, u_j s ≠ 0 → s.1 = p_j.1 := by
    intro s hs; by_cases h : s = p_j
    · rw [h]
    · simp [u_j, h] at hs
  have hMem := crossSite_midClock_factorColumnPullback_mem_fullSliceASpan ctx g_A g_B hgA hgB i j hX
    p_i.1 p_j.1 u_i u_j U_i U_j hUi hUj hCol_i hCol_j hSupp_i hSupp_j m n Z
  have hSimp :
      (∑ p : Label B,
        (∑ s : Label B, u_j s • siteBlock g_A p s)ᴴ * Z *
          (∑ r : Label B, u_i r • siteBlock g_A p r)) =
      pairKraus g_A p_j p_i Z := by
    unfold pairKraus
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

/-- **NON-COMMUTING CLOCK OFF-DIAGONAL NON-VANISHING LEMMA (`noncommuting_clock_offDiag_nonzero_A`):**
If `ctx.LA 0 * ctx.LA 1 ≠ ctx.LA 1 * ctx.LA 0` and unitary `U` diagonalizes `ctx.LA 0` as
`Uᴴ * ctx.LA 0 * U = Matrix.diagonal α`, then `V := Uᴴ * ctx.LA 1 * U` satisfies
`V 0 1 ≠ 0 ∧ V 1 0 ≠ 0 ∧ α 0 ≠ 0 ∧ α 1 ≠ 0`! -/
theorem noncommuting_clock_offDiag_nonzero_A (ctx : QuantumContext B)
    (U : QMat) (α : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LA 0 * U = Matrix.diagonal α)
    (hNC : ctx.LA 0 * ctx.LA 1 ≠ ctx.LA 1 * ctx.LA 0) :
    (Uᴴ * ctx.LA 1 * U) 0 1 ≠ 0 ∧ (Uᴴ * ctx.LA 1 * U) 1 0 ≠ 0 ∧ α 0 ≠ 0 ∧ α 1 ≠ 0 := by
  let V : QMat := Uᴴ * ctx.LA 1 * U
  have hVl : Vᴴ * V = 1 := by
    calc Vᴴ * V = Uᴴ * ((ctx.LA 1)ᴴ * (U * Uᴴ) * ctx.LA 1) * U := by
            simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hUr, Matrix.mul_one, (ctx.hLA_unit 1).1, Matrix.mul_one, hUl]
  have hVr : V * Vᴴ = 1 := mul_eq_one_comm.mp hVl
  have hDiag0Unit : (Matrix.diagonal α)ᴴ * Matrix.diagonal α = 1 := by
    calc (Matrix.diagonal α)ᴴ * Matrix.diagonal α
        = (Uᴴ * ctx.LA 0 * U)ᴴ * (Uᴴ * ctx.LA 0 * U) := by rw [hD0]
      _ = Uᴴ * ((ctx.LA 0)ᴴ * (U * Uᴴ) * ctx.LA 0) * U := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hUr, Matrix.mul_one, (ctx.hLA_unit 0).1, Matrix.mul_one, hUl]
  have hα0 : α 0 ≠ 0 := fun h0 => by
    have hE := congrFun (congrFun hDiag0Unit 0) 0
    simp [Matrix.mul_apply, Matrix.diagonal_apply, h0] at hE
  have hα1 : α 1 ≠ 0 := fun h1 => by
    have hE := congrFun (congrFun hDiag0Unit 1) 1
    simp [Matrix.mul_apply, Matrix.diagonal_apply, h1] at hE
  have hNotBothZero : ¬(V 0 1 = 0 ∧ V 1 0 = 0) := by
    rintro ⟨h01, h10⟩
    apply hNC
    have hCommV : Matrix.diagonal α * V = V * Matrix.diagonal α := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Matrix.diagonal_apply, h01, h10, mul_comm]
    have hLA0 : ctx.LA 0 = U * Matrix.diagonal α * Uᴴ := by
      calc ctx.LA 0 = U * (Uᴴ * ctx.LA 0 * U) * Uᴴ := by
              simp only [Matrix.mul_assoc]; rw [hUr, Matrix.mul_one, ← Matrix.mul_assoc, hUr, Matrix.one_mul]
        _ = U * Matrix.diagonal α * Uᴴ := by rw [hD0]
    have hLA1 : ctx.LA 1 = U * V * Uᴴ := by
      simp only [V, Matrix.mul_assoc]
      rw [hUr, Matrix.mul_one, ← Matrix.mul_assoc, hUr, Matrix.one_mul]
    rw [hLA0, hLA1]
    calc (U * Matrix.diagonal α * Uᴴ) * (U * V * Uᴴ)
        = U * Matrix.diagonal α * (Uᴴ * U) * V * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal α * V) * Uᴴ := by rw [hUl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * (V * Matrix.diagonal α) * Uᴴ := by rw [hCommV]
      _ = U * V * (Uᴴ * U) * Matrix.diagonal α * Uᴴ := by rw [hUl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U * V * Uᴴ) * (U * Matrix.diagonal α * Uᴴ) := by simp only [Matrix.mul_assoc]
  have hNormEq : star (V 0 1) * V 0 1 = star (V 1 0) * V 1 0 := by
    have hL0 := congrFun (congrFun hVl 0) 0
    have hR0 := congrFun (congrFun hVr 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Fin.sum_univ_two] at hL0 hR0
    linear_combination hR0 - hL0
  have hV01 : V 0 1 ≠ 0 := by
    intro h01
    have h10sq : star (V 1 0) * V 1 0 = 0 := by rw [← hNormEq, h01, mul_zero]
    have h10 : V 1 0 = 0 := by
      have hRe : (star (V 1 0) * V 1 0).re = 0 := by rw [h10sq]; rfl
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re] at hRe
      exact Complex.normSq_eq_zero.mp hRe
    exact hNotBothZero ⟨h01, h10⟩
  have hV10 : V 1 0 ≠ 0 := by
    intro h10
    have h01sq : star (V 0 1) * V 0 1 = 0 := by rw [hNormEq, h10, mul_zero]
    have h01 : V 0 1 = 0 := by
      have hRe : (star (V 0 1) * V 0 1).re = 0 := by rw [h01sq]; rfl
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re] at hRe
      exact Complex.normSq_eq_zero.mp hRe
    exact hNotBothZero ⟨h01, h10⟩
  exact ⟨hV01, hV10, hα0, hα1⟩

/-- **UNCONDITIONAL NON-COMMUTING CLOCK OFF-DIAGONAL CLOSURE (`S7-NonComm-OffDiag-A`):**
For ANY non-commuting clocks (`ctx.LA 0 * ctx.LA 1 ≠ ctx.LA 1 * ctx.LA 0`, including involutive
`Z` vs `H_rot Z H_rot` with `γ = -1`!), if `eigenUnit U 0 1, eigenUnit U 1 0 ∈ fullSliceASpan ctx`
AND their middle-clocked cross-order images `(LA 1)ᴴ * eigenUnit U 0 1 * LA 0` and
`(LA 1)ᴴ * eigenUnit U 1 0 * LA 0` lie in `fullSliceASpan ctx`, then `1 ∈ fullSliceASpan ctx` →
**`False` FOR EVERY `ω` (`r_op = 1, 2, 3, 4`)**! -/
theorem ctx_false_of_noncommuting_clock_offDiag_pair_A (ctx : QuantumContext B)
    (U : QMat) (α : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LA 0 * U = Matrix.diagonal α)
    (hNC : ctx.LA 0 * ctx.LA 1 ≠ ctx.LA 1 * ctx.LA 0)
    (h01 : eigenUnit U 0 1 ∈ fullSliceASpan ctx)
    (h10 : eigenUnit U 1 0 ∈ fullSliceASpan ctx)
    (h01' : (ctx.LA 1)ᴴ * eigenUnit U 0 1 * ctx.LA 0 ∈ fullSliceASpan ctx)
    (h10' : (ctx.LA 1)ᴴ * eigenUnit U 1 0 * ctx.LA 0 ∈ fullSliceASpan ctx) :
    False := by
  obtain ⟨hV01, hV10, hα0, hα1⟩ := noncommuting_clock_offDiag_nonzero_A ctx U α hUl hUr hD0 hNC
  let V : QMat := Uᴴ * ctx.LA 1 * U
  have hConj1 (a b : Qubit) :
      Uᴴ * ((ctx.LA 1)ᴴ * eigenUnit U a b * ctx.LA 0) * U =
        Vᴴ * Matrix.single a b (1 : ℂ) * Matrix.diagonal α := by
    have hVH : Uᴴ * (ctx.LA 1)ᴴ * U = Vᴴ := by
      simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    calc Uᴴ * ((ctx.LA 1)ᴴ * eigenUnit U a b * ctx.LA 0) * U
        = (Uᴴ * (ctx.LA 1)ᴴ * U) * Matrix.single a b (1 : ℂ) * (Uᴴ * ctx.LA 0 * U) := by
            simp only [eigenUnit, Matrix.mul_assoc]
      _ = Vᴴ * Matrix.single a b (1 : ℂ) * Matrix.diagonal α := by rw [hVH, hD0]
  -- Isolate `eigenUnit U 1 1` from `(LA 1)ᴴ * eigenUnit U 0 1 * LA 0 - (star (V 0 0) * α 1) • eigenUnit U 0 1`:
  have h11_mem : eigenUnit U 1 1 ∈ fullSliceASpan ctx := by
    let T11 : QMat :=
      (star (V 0 1) * α 1)⁻¹ •
        ((ctx.LA 1)ᴴ * eigenUnit U 0 1 * ctx.LA 0 - (star (V 0 0) * α 1) • eigenUnit U 0 1)
    have hT11_mem : T11 ∈ fullSliceASpan ctx :=
      (fullSliceASpan ctx).smul_mem _
        ((fullSliceASpan ctx).sub_mem h01' ((fullSliceASpan ctx).smul_mem _ h01))
    have hT11_eq : T11 = eigenUnit U 1 1 := by
      have hConj : Uᴴ * T11 * U = Matrix.single (1 : Qubit) 1 (1 : ℂ) := by
        have hU01 : Uᴴ * eigenUnit U 0 1 * U = Matrix.single (0 : Qubit) 1 (1 : ℂ) := by
          simp only [eigenUnit, Matrix.mul_assoc]; rw [hUl, Matrix.mul_one, ← Matrix.mul_assoc Uᴴ, hUl, Matrix.one_mul]
        calc Uᴴ * T11 * U
            = (star (V 0 1) * α 1)⁻¹ •
                (Uᴴ * ((ctx.LA 1)ᴴ * eigenUnit U 0 1 * ctx.LA 0) * U -
                  (star (V 0 0) * α 1) • (Uᴴ * eigenUnit U 0 1 * U)) := by
                simp only [T11, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
          _ = (star (V 0 1) * α 1)⁻¹ •
                (Vᴴ * Matrix.single (0 : Qubit) 1 (1 : ℂ) * Matrix.diagonal α -
                  (star (V 0 0) * α 1) • Matrix.single (0 : Qubit) 1 (1 : ℂ)) := by
                rw [hConj1 0 1, hU01]
          _ = Matrix.single (1 : Qubit) 1 (1 : ℂ) := by
                ext r c
                fin_cases r <;> fin_cases c <;>
                  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
                    Fin.sum_univ_two]
                field_simp [hα1]
                exact div_self ((map_ne_zero (starRingEnd ℂ)).mpr hV01)
      calc T11 = U * (Uᴴ * T11 * U) * Uᴴ := by
              simp only [Matrix.mul_assoc]; rw [hUr, Matrix.mul_one, ← Matrix.mul_assoc U, hUr, Matrix.one_mul]
        _ = eigenUnit U 1 1 := by rw [hConj]; rfl
    rwa [hT11_eq] at hT11_mem
  -- Isolate `eigenUnit U 0 0` from `(LA 1)ᴴ * eigenUnit U 1 0 * LA 0 - (star (V 1 1) * α 0) • eigenUnit U 1 0`:
  have h00_mem : eigenUnit U 0 0 ∈ fullSliceASpan ctx := by
    let T00 : QMat :=
      (star (V 1 0) * α 0)⁻¹ •
        ((ctx.LA 1)ᴴ * eigenUnit U 1 0 * ctx.LA 0 - (star (V 1 1) * α 0) • eigenUnit U 1 0)
    have hT00_mem : T00 ∈ fullSliceASpan ctx :=
      (fullSliceASpan ctx).smul_mem _
        ((fullSliceASpan ctx).sub_mem h10' ((fullSliceASpan ctx).smul_mem _ h10))
    have hT00_eq : T00 = eigenUnit U 0 0 := by
      have hConj : Uᴴ * T00 * U = Matrix.single (0 : Qubit) 0 (1 : ℂ) := by
        have hU10 : Uᴴ * eigenUnit U 1 0 * U = Matrix.single (1 : Qubit) 0 (1 : ℂ) := by
          simp only [eigenUnit, Matrix.mul_assoc]; rw [hUl, Matrix.mul_one, ← Matrix.mul_assoc Uᴴ, hUl, Matrix.one_mul]
        calc Uᴴ * T00 * U
            = (star (V 1 0) * α 0)⁻¹ •
                (Uᴴ * ((ctx.LA 1)ᴴ * eigenUnit U 1 0 * ctx.LA 0) * U -
                  (star (V 1 1) * α 0) • (Uᴴ * eigenUnit U 1 0 * U)) := by
                simp only [T00, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
          _ = (star (V 1 0) * α 0)⁻¹ •
                (Vᴴ * Matrix.single (1 : Qubit) 0 (1 : ℂ) * Matrix.diagonal α -
                  (star (V 1 1) * α 0) • Matrix.single (1 : Qubit) 0 (1 : ℂ)) := by
                rw [hConj1 1 0, hU10]
          _ = Matrix.single (0 : Qubit) 0 (1 : ℂ) := by
                ext r c
                fin_cases r <;> fin_cases c <;>
                  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
                    Fin.sum_univ_two]
                field_simp [hα0]
                exact div_self ((map_ne_zero (starRingEnd ℂ)).mpr hV10)
      calc T00 = U * (Uᴴ * T00 * U) * Uᴴ := by
              simp only [Matrix.mul_assoc]; rw [hUr, Matrix.mul_one, ← Matrix.mul_assoc U, hUr, Matrix.one_mul]
        _ = eigenUnit U 0 0 := by rw [hConj]; rfl
    rwa [hT00_eq] at hT00_mem
  have hOneEq : eigenUnit U 0 0 + eigenUnit U 1 1 = 1 := by
    have hSum : (Matrix.single (0 : Qubit) 0 (1 : ℂ) + Matrix.single (1 : Qubit) 1 (1 : ℂ) : QMat) = 1 := by
      ext r c; fin_cases r <;> fin_cases c <;> simp
    calc eigenUnit U 0 0 + eigenUnit U 1 1
        = U * (Matrix.single (0 : Qubit) 0 (1 : ℂ) + Matrix.single (1 : Qubit) 1 (1 : ℂ)) * Uᴴ := by
            simp only [eigenUnit, Matrix.mul_add, Matrix.add_mul]
      _ = 1 := by rw [hSum, Matrix.mul_one, hUr]
  have hOne : (1 : QMat) ∈ fullSliceASpan ctx := by
    rw [← hOneEq]
    exact (fullSliceASpan ctx).add_mem h00_mem h11_mem
  exact ctx_false_of_one_in_fullSliceASpan ctx hOne

/-- **UNCONDITIONAL NON-COMMUTING CLOCK OFF-DIAGONAL CLOSURE (`S7-NonComm-OffDiag-B`, Exact Site-B Mirror):** -/
theorem ctx_false_of_noncommuting_clock_offDiag_pair_B (ctx : QuantumContext B)
    (U : QMat) (α : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LB 0 * U = Matrix.diagonal α)
    (hNC : ctx.LB 0 * ctx.LB 1 ≠ ctx.LB 1 * ctx.LB 0)
    (h01 : eigenUnit U 0 1 ∈ fullSliceBSpan ctx)
    (h10 : eigenUnit U 1 0 ∈ fullSliceBSpan ctx)
    (h01' : (ctx.LB 1)ᴴ * eigenUnit U 0 1 * ctx.LB 0 ∈ fullSliceBSpan ctx)
    (h10' : (ctx.LB 1)ᴴ * eigenUnit U 1 0 * ctx.LB 0 ∈ fullSliceBSpan ctx) :
    False := by
  rw [fullSliceBSpan_eq_fullSliceASpan_swap] at h01 h10 h01' h10'
  exact ctx_false_of_noncommuting_clock_offDiag_pair_A ctx.swap U α hUl hUr hD0 hNC h01 h10 h01' h10'

/-- **UNCONDITIONAL NON-COMMUTING CLOCK RANK-1 PROJECTION `PosDef` CLOSURE (`S7-NonComm-Rank1Proj-A`):**
For ANY non-commuting clocks (`ctx.LA 0 * ctx.LA 1 ≠ ctx.LA 1 * ctx.LA 0`) and ANY rank-1
eigen-projection `P = eigenUnit U c c` (`c = 0` or `c = 1`), if `P ∈ fullSliceASpan ctx` AND
`(ctx.LA 1)ᴴ * P * ctx.LA 1 ∈ fullSliceASpan ctx`, then `P + (ctx.LA 1)ᴴ * P * ctx.LA 1` is
**STRICTLY POSITIVE DEFINITE (`PosDef`)** → **`False` FOR EVERY `ω` (`r_op = 1, 2, 3, 4`)**! -/
theorem ctx_false_of_noncommuting_clock_proj_conj_A (ctx : QuantumContext B)
    (U : QMat) (α : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LA 0 * U = Matrix.diagonal α)
    (hNC : ctx.LA 0 * ctx.LA 1 ≠ ctx.LA 1 * ctx.LA 0)
    (c : Qubit)
    (hP : eigenUnit U c c ∈ fullSliceASpan ctx)
    (hP1 : (ctx.LA 1)ᴴ * eigenUnit U c c * ctx.LA 1 ∈ fullSliceASpan ctx) :
    False := by
  obtain ⟨hV01, hV10, _, _⟩ := noncommuting_clock_offDiag_nonzero_A ctx U α hUl hUr hD0 hNC
  let V : QMat := Uᴴ * ctx.LA 1 * U
  let S : QMat := eigenUnit U c c + (ctx.LA 1)ᴴ * eigenUnit U c c * ctx.LA 1
  have hS_mem : S ∈ fullSliceASpan ctx := (fullSliceASpan ctx).add_mem hP hP1
  have hEccH : (Matrix.single c c (1 : ℂ))ᴴ = Matrix.single c c (1 : ℂ) := by
    ext a b; fin_cases c <;> fin_cases a <;> fin_cases b <;> simp [Matrix.conjTranspose_apply]
  have hPH : (eigenUnit U c c).IsHermitian := by
    change (U * Matrix.single c c (1 : ℂ) * Uᴴ)ᴴ = U * Matrix.single c c (1 : ℂ) * Uᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hEccH, Matrix.mul_assoc]
  have hSH : S.IsHermitian := by
    change Sᴴ = S
    simp only [S, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hPH]
  have hS_posDef : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hSH, fun x hx => ?_⟩
    let w : Qubit → ℂ := Uᴴ *ᵥ x
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hx
      calc x = (1 : QMat) *ᵥ x := by simp
        _ = (U * Uᴴ) *ᵥ x := by rw [hUr]
        _ = U *ᵥ w := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hw0, Matrix.mulVec_zero]
    have hQuad :
        star x ⬝ᵥ S *ᵥ x =
          ((Complex.normSq (w c) + Complex.normSq ((V *ᵥ w) c) : ℝ) : ℂ) := by
      have hUS : Uᴴ * S * U =
          Matrix.single c c (1 : ℂ) + Vᴴ * Matrix.single c c (1 : ℂ) * V := by
        have hUcc : Uᴴ * eigenUnit U c c * U = Matrix.single c c (1 : ℂ) := by
          simp only [eigenUnit, Matrix.mul_assoc]; rw [hUl, Matrix.mul_one, ← Matrix.mul_assoc Uᴴ, hUl, Matrix.one_mul]
        have hVH : Uᴴ * (ctx.LA 1)ᴴ * U = Vᴴ := by
          simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        calc Uᴴ * S * U
            = Uᴴ * eigenUnit U c c * U +
                (Uᴴ * (ctx.LA 1)ᴴ * U) * Matrix.single c c (1 : ℂ) * (Uᴴ * ctx.LA 1 * U) := by
                simp only [S, eigenUnit, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = Matrix.single c c (1 : ℂ) + Vᴴ * Matrix.single c c (1 : ℂ) * V := by rw [hUcc, hVH]
      have hXeq : x = U *ᵥ w := by
        calc x = (U * Uᴴ) *ᵥ x := by rw [hUr, Matrix.one_mulVec]
          _ = U *ᵥ w := by rw [Matrix.mulVec_mulVec]
      have hStep1 : star x ⬝ᵥ S *ᵥ x = star w ⬝ᵥ (Uᴴ * S * U) *ᵥ w := by
        conv_lhs => rw [hXeq]
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hStep1, hUS, Matrix.add_mulVec, dotProduct_add]
      have hSingleQuad (z : Qubit → ℂ) :
          star z ⬝ᵥ (Matrix.single c c (1 : ℂ)) *ᵥ z = (Complex.normSq (z c) : ℂ) := by
        have hMv : (Matrix.single c c (1 : ℂ)) *ᵥ z = fun a => if a = c then z c else 0 := by
          ext a
          simp only [Matrix.mulVec, dotProduct, Matrix.single_apply]
          rw [Finset.sum_eq_single c]
          · by_cases ha : a = c
            · subst ha; simp
            · simp [ha, Ne.symm ha]
          · intro b _ hb; simp [Ne.symm hb]
          · simp
        rw [hMv, dotProduct, Finset.sum_eq_single c]
        · simp only [Pi.star_apply, ↓reduceIte, Complex.star_def, mul_comm, Complex.mul_conj]
        · intro a _ ha; simp [ha]
        · simp
      have hT2 : star w ⬝ᵥ (Vᴴ * Matrix.single c c (1 : ℂ) * V) *ᵥ w =
          (Complex.normSq ((V *ᵥ w) c) : ℂ) := by
        have hMv : (Vᴴ * Matrix.single c c (1 : ℂ) * V) *ᵥ w =
            Vᴴ *ᵥ ((Matrix.single c c (1 : ℂ)) *ᵥ (V *ᵥ w)) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        rw [hMv, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
        exact hSingleQuad (V *ᵥ w)
      rw [hSingleQuad w, hT2, Complex.ofReal_add]
    rw [hQuad]
    have hRealPos : 0 < Complex.normSq (w c) + Complex.normSq ((V *ᵥ w) c) := by
      have hNonneg : 0 ≤ Complex.normSq (w c) + Complex.normSq ((V *ᵥ w) c) :=
        add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
      refine lt_of_le_of_ne hNonneg ?_
      intro hEq
      have h1 : Complex.normSq (w c) = 0 := by
        have ha := Complex.normSq_nonneg (w c)
        have hb := Complex.normSq_nonneg ((V *ᵥ w) c)
        linarith
      have h2 : Complex.normSq ((V *ᵥ w) c) = 0 := by
        have ha := Complex.normSq_nonneg (w c)
        have hb := Complex.normSq_nonneg ((V *ᵥ w) c)
        linarith
      have hwc : w c = 0 := Complex.normSq_eq_zero.mp h1
      have hVwc : (V *ᵥ w) c = 0 := Complex.normSq_eq_zero.mp h2
      apply hw_ne
      rcases (show c = 0 ∨ c = 1 by fin_cases c <;> simp) with rfl | rfl
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hwc, mul_zero, zero_add] at hVwc
        have hw1 : w 1 = 0 := (mul_eq_zero.mp hVwc).resolve_left hV01
        ext a; fin_cases a <;> assumption
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hwc, mul_zero, add_zero] at hVwc
        have hw0 : w 0 = 0 := (mul_eq_zero.mp hVwc).resolve_left hV10
        ext a; fin_cases a <;> assumption
    rw [Complex.lt_def]
    exact ⟨by simpa using hRealPos, by simp⟩
  exact ctx_false_of_posDef_in_fullSliceASpan ctx hS_mem hS_posDef

/-- **UNCONDITIONAL NON-COMMUTING CLOCK RANK-1 PROJECTION `PosDef` CLOSURE (`S7-NonComm-Rank1Proj-B`, Exact Site-B Mirror):** -/
theorem ctx_false_of_noncommuting_clock_proj_conj_B (ctx : QuantumContext B)
    (U : QMat) (α : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LB 0 * U = Matrix.diagonal α)
    (hNC : ctx.LB 0 * ctx.LB 1 ≠ ctx.LB 1 * ctx.LB 0)
    (c : Qubit)
    (hP : eigenUnit U c c ∈ fullSliceBSpan ctx)
    (hP1 : (ctx.LB 1)ᴴ * eigenUnit U c c * ctx.LB 1 ∈ fullSliceBSpan ctx) :
    False := by
  rw [fullSliceBSpan_eq_fullSliceASpan_swap] at hP hP1
  exact ctx_false_of_noncommuting_clock_proj_conj_A ctx.swap U α hUl hUr hD0 hNC c hP hP1

end MidClockAndNonCommutingClocks

/-! ## Section 2: Unitary Column-Factorization Orthogonality & Multi-Edge Independent-Set Obstruction (`S8-MultiEdge-IndependentSet`) -/

section MultiEdgeIndependentSet

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
/-- **UNITARY COLUMN-FACTORIZATION ORTHOGONALITY (`colSpace_finrank_eq_one_implies_pairKraus_eq_zero`):**
For ANY unitary `g : SiteGate B` (`gᴴ * g = 1`) and ANY `x ≠ y`, if `finrank (colSpace g x) = 1`,
then `∀ Z : QMat, pairKraus g x y Z = 0`! -/
theorem colSpace_finrank_eq_one_implies_pairKraus_eq_zero
    {g : SiteGate B} (hgU : gᴴ * g = 1) {x y : Label B} (hxy : x ≠ y)
    (hRk : Module.finrank ℂ (colSpace g x) = 1) (Z : QMat) :
    pairKraus g x y Z = 0 := by
  obtain ⟨u, U, _, hUr, hCol⟩ := hasFactoredColumn_of_finrank_colSpace_eq_one hgU x hRk
  have hOrthBlk : ∑ p : Label B, (siteBlock g p x)ᴴ * siteBlock g p y = 0 := by
    ext a b
    have hE := congrFun (congrFun hgU (a, x)) (b, y)
    have hPairNe : (a, x) ≠ (b, y) := fun h => hxy (congrArg Prod.snd h)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne hPairNe] at hE
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), Finset.sum_comm] at hE
    simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, siteBlock] using hE
  have hSumZero : ∑ p : Label B, star (u p) • siteBlock g p y = 0 := by
    have hEq : Uᴴ * (∑ p : Label B, star (u p) • siteBlock g p y) = 0 := by
      rw [Matrix.mul_sum]
      calc ∑ p : Label B, Uᴴ * (star (u p) • siteBlock g p y)
          = ∑ p : Label B, (u p • U)ᴴ * siteBlock g p y := by
              refine Finset.sum_congr rfl fun p _ => by
                simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul]
        _ = ∑ p : Label B, (siteBlock g p x)ᴴ * siteBlock g p y := by
              refine Finset.sum_congr rfl fun p _ => by rw [hCol p]
        _ = 0 := hOrthBlk
    calc ∑ p : Label B, star (u p) • siteBlock g p y
        = (U * Uᴴ) * (∑ p : Label B, star (u p) • siteBlock g p y) := by rw [hUr, Matrix.one_mul]
      _ = U * (Uᴴ * (∑ p : Label B, star (u p) • siteBlock g p y)) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hEq, Matrix.mul_zero]
  unfold pairKraus
  calc ∑ p : Label B, (siteBlock g p x)ᴴ * Z * siteBlock g p y
      = ∑ p : Label B, (u p • U)ᴴ * Z * siteBlock g p y := by
          refine Finset.sum_congr rfl fun p _ => by rw [hCol p]
    _ = Uᴴ * Z * (∑ p : Label B, star (u p) • siteBlock g p y) := by
          rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by
            simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul]
    _ = 0 := by rw [hSumZero, Matrix.mul_zero]

omit [Nonempty B] in
/-- Contrapositive: `pairKraus g x y Z ≠ 0` on unitary `g` forces `2 ≤ finrank (colSpace g x)`
AND `2 ≤ finrank (colSpace g y)`! -/
theorem two_le_finrank_colSpace_of_pairKraus_ne_zero
    {g : SiteGate B} (hgU : gᴴ * g = 1) {x y : Label B} (hxy : x ≠ y)
    {Z : QMat} (hNe : pairKraus g x y Z ≠ 0) :
    2 ≤ Module.finrank ℂ (colSpace g x) ∧ 2 ≤ Module.finrank ℂ (colSpace g y) := by
  have hx1 : 1 ≤ Module.finrank ℂ (colSpace g x) := one_le_finrank_colSpace hgU x
  have hy1 : 1 ≤ Module.finrank ℂ (colSpace g y) := one_le_finrank_colSpace hgU y
  have hxNe1 : Module.finrank ℂ (colSpace g x) ≠ 1 := fun h1 =>
    hNe (colSpace_finrank_eq_one_implies_pairKraus_eq_zero hgU hxy h1 Z)
  have hAdjNe : pairKraus g y x Zᴴ ≠ 0 := by
    intro h0
    apply hNe
    have hAdj : (pairKraus g y x Zᴴ)ᴴ = pairKraus g x y Z := by
      simp only [pairKraus, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← hAdj, h0, Matrix.conjTranspose_zero]
  have hyNe1 : Module.finrank ℂ (colSpace g y) ≠ 1 := fun h1 =>
    hAdjNe (colSpace_finrank_eq_one_implies_pairKraus_eq_zero hgU hxy.symm h1 Zᴴ)
  exact ⟨by omega, by omega⟩

omit [DecidableEq B] [Nonempty B] in
/-- Orthogonal family of subspaces inside a target submodule `W`: `∑ finrank (V a) ≤ finrank W`. -/
private theorem sum_finrank_le_finrank_of_pairwise_orthog_sub
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℂ (Label B → ℂ))
    (V : ι → Submodule ℂ (Label B → ℂ))
    (hSub : ∀ a : ι, V a ≤ W)
    (hOrth : ∀ a b : ι, a ≠ b → ∀ u ∈ V a, ∀ v ∈ V b, ∑ p : Label B, star (u p) * v p = 0) :
    ∑ a : ι, Module.finrank ℂ (V a) ≤ Module.finrank ℂ W := by
  let Φ : (∀ a : ι, V a) →ₗ[ℂ] W :=
    { toFun := fun f => ⟨∑ a : ι, (f a).1, W.sum_mem fun a _ => hSub a (f a).2⟩
      map_add' := fun f₁ f₂ => by apply Subtype.ext; ext p; simp [Finset.sum_add_distrib]
      map_smul' := fun r f => by apply Subtype.ext; ext p; simp [Finset.mul_sum] }
  have hInj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    rw [LinearMap.mem_ker] at hf
    have hVal : (∑ a : ι, (f a).1) = 0 := congrArg Subtype.val hf
    funext a
    apply Subtype.ext
    have hDot : ∑ p : Label B, star ((f a).1 p) * (∑ b : ι, (f b).1) p = 0 := by
      rw [hVal]; simp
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
  exact hLe

/-- **MULTI-EDGE INDEPENDENT-SET OBSTRUCTION (`S8-MultiEdge-IndependentSet-A`):**
For ARBITRARY multi-edge codimension-1 `H` with `siteASubgroupSpan ctx = ⊥`, if `localLiftA g ∈ ctx.G`
is non-zero-collapsed on ONE edge (`∃ x₀ y₀ Z, x₀ ≠ y₀ ∧ H x₀ y₀ ≠ 0 ∧ pairKraus g x₀ y₀ Z ≠ 0`),
then EVERY independent set `I ⊆ C` of non-isolated vertices inside an `H`-disconnected subset `C`
satisfies **`2 * I.card ≤ C.card`**! -/
theorem multiEdge_siteASubgroupSpan_eq_bot_independentSet_bound
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteASubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x₀ y₀ : Label B} (hxy : x₀ ≠ y₀)
    {Z : QMat} (hNz : pairKraus g x₀ y₀ Z ≠ 0)
    (C I : Finset (Label B)) (hIC : I ⊆ C)
    (hDisc : ∀ i ∈ C, ∀ j ∉ C, H i j = 0)
    (hIndep : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → H u v = 0)
    (hNonIso : ∀ u ∈ I, ∃ w : Label B, u ≠ w ∧ H u w ≠ 0) :
    2 * I.card ≤ C.card := by
  have hgU : gᴴ * g = 1 := (siteGate_unitary_of_localLiftA_mem_G ctx hg).1
  let W : Submodule ℂ (Label B → ℂ) := ⨆ v ∈ C, colSpace g v
  have hSat : Module.finrank ℂ W = C.card :=
    multiEdge_siteASubgroupSpan_eq_bot_component_finrank_eq ctx H hk hBot hg C hDisc
  have hSub : ∀ u : {u : Label B // u ∈ I}, colSpace g u.1 ≤ W :=
    fun u => le_iSup₂ (f := fun v (_ : v ∈ C) => colSpace g v) u.1 (hIC u.2)
  have hOrth : ∀ u v : {u : Label B // u ∈ I}, u ≠ v →
      ∀ a ∈ colSpace g u.1, ∀ b ∈ colSpace g v.1, ∑ p : Label B, star (a p) * b p = 0 := by
    intro u v huv a ha b hb
    have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
    have hX := (single_nonEdge_mem_kernel_and_sectorPure ctx H hk (Ne.symm huv') (hIndep u.1 u.2 v.1 v.2 huv')).1
    exact siteASubgroupSpan_eq_bot_implies_colVec_orthog ctx hBot hg hX ha hb
  have hSumLe : ∑ u : {u : Label B // u ∈ I}, Module.finrank ℂ (colSpace g u.1) ≤ Module.finrank ℂ W :=
    sum_finrank_le_finrank_of_pairwise_orthog_sub W
      (fun u : {u : Label B // u ∈ I} => colSpace g u.1) hSub hOrth
  rw [hSat] at hSumLe
  have hEachGe2 : ∀ u : {u : Label B // u ∈ I}, 2 ≤ Module.finrank ℂ (colSpace g u.1) := by
    intro u
    obtain ⟨w, huw, hHuw⟩ := hNonIso u.1 u.2
    have hProp := siteASubgroupSpan_eq_bot_implies_edge_proportional ctx H hk hBot hg huw hxy Z
    have hPairNe : pairKraus g u.1 w Z ≠ 0 := by
      intro h0
      rw [h0, smul_zero] at hProp
      exact hNz ((smul_eq_zero.mp hProp.symm).resolve_left hHuw)
    exact (two_le_finrank_colSpace_of_pairKraus_ne_zero hgU huw hPairNe).1
  have hLow : 2 * I.card ≤ ∑ u : {u : Label B // u ∈ I}, Module.finrank ℂ (colSpace g u.1) := by
    calc 2 * I.card = ∑ _u : {u : Label B // u ∈ I}, 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
      _ ≤ ∑ u : {u : Label B // u ∈ I}, Module.finrank ℂ (colSpace g u.1) :=
            Finset.sum_le_sum fun u _ => hEachGe2 u
  omega

/-- **FORCED GLOBAL ZERO-COLLAPSE ON MULTI-EDGE `H` WITH `C.card < 2 * I.card` (`S8-MultiEdge-ForcedZeroCollapse-A`):**
Whenever ANY `H`-disconnected subset `C` contains an independent set `I ⊆ C` of non-isolated vertices
with `C.card < 2 * I.card` (e.g., ANY 2-edge star/path `|C| = 3, |I| = 2`, ANY star `K_{1, m}` with `m ≥ 2`,
ANY tree with `≥ 3` vertices) and `siteASubgroupSpan ctx = ⊥`, EVERY `localLiftA g ∈ ctx.G` MUST zero-collapse
(`∀ x₀ y₀, x₀ ≠ y₀ → H x₀ y₀ ≠ 0 → ∀ Z, pairKraus g x₀ y₀ Z = 0`) and is **globally unitarily column-factored
at EVERY label `k : Label B`**! -/
theorem multiEdge_siteASubgroupSpan_eq_bot_forced_zeroCollapse_of_independentSet
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteASubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    (C I : Finset (Label B)) (hIC : I ⊆ C) (hGt : C.card < 2 * I.card)
    (hDisc : ∀ i ∈ C, ∀ j ∉ C, H i j = 0)
    (hIndep : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → H u v = 0)
    (hNonIso : ∀ u ∈ I, ∃ w : Label B, u ≠ w ∧ H u w ≠ 0) :
    (∀ x₀ y₀ : Label B, x₀ ≠ y₀ → H x₀ y₀ ≠ 0 → ∀ Z : QMat, pairKraus g x₀ y₀ Z = 0) ∧
    (∀ x₀ y₀ : Label B, x₀ ≠ y₀ → H x₀ y₀ ≠ 0 →
      ∀ k : Label B, ∃ (u : Label B → ℂ) (U : QMat),
        Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ HasFactoredColumn g k u U) := by
  have hZero : ∀ x₀ y₀ : Label B, x₀ ≠ y₀ → H x₀ y₀ ≠ 0 → ∀ Z : QMat, pairKraus g x₀ y₀ Z = 0 := by
    intro x₀ y₀ hxy _hHne Z
    by_contra hNz
    have hLe := multiEdge_siteASubgroupSpan_eq_bot_independentSet_bound ctx H hk hBot hg
      hxy hNz C I hIC hDisc hIndep hNonIso
    omega
  exact ⟨hZero, fun x₀ y₀ hxy hHne =>
    multiEdge_siteASubgroupSpan_eq_bot_global_colFactored_of_one_edge_zero ctx H hk hBot hg
      hxy hHne (hZero x₀ y₀ hxy hHne)⟩

/-- **FORCED GLOBAL ZERO-COLLAPSE ON MULTI-EDGE `H` WITH `C.card < 2 * I.card` (`S8-MultiEdge-ForcedZeroCollapse-B`, Exact Site-B Mirror):** -/
theorem multiEdge_siteBSubgroupSpan_eq_bot_forced_zeroCollapse_of_independentSet
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteBSubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    (C I : Finset (Label B)) (hIC : I ⊆ C) (hGt : C.card < 2 * I.card)
    (hDisc : ∀ i ∈ C, ∀ j ∉ C, H i j = 0)
    (hIndep : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → H u v = 0)
    (hNonIso : ∀ u ∈ I, ∃ w : Label B, u ≠ w ∧ H u w ≠ 0) :
    (∀ x₀ y₀ : Label B, x₀ ≠ y₀ → H x₀ y₀ ≠ 0 → ∀ Z : QMat, pairKraus g x₀ y₀ Z = 0) ∧
    (∀ x₀ y₀ : Label B, x₀ ≠ y₀ → H x₀ y₀ ≠ 0 →
      ∀ k : Label B, ∃ (u : Label B → ℂ) (U : QMat),
        Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ HasFactoredColumn g k u U) := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact multiEdge_siteASubgroupSpan_eq_bot_forced_zeroCollapse_of_independentSet ctx.swap H hkSw
    hBot ((localLiftA_mem_G_swap_iff ctx g).mpr hg) C I hIC hGt hDisc hIndep hNonIso

end MultiEdgeIndependentSet

/-! ## Section 3: ZERO-`hNe` Word-Level `r_op = 4` Monomial-Escape Closures (`S8-MonomialEscape-r4`) -/

section ZeroHNeMonomialEscape

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **ZERO-`hNe`, ZERO-`HasFactoredColumn` WORD-LEVEL `r_op = 4` MONOMIAL-ESCAPE CLOSURE (`S8-MonomialEscape-r4-A`):**
For **ARBITRARY** single-edge OR multi-edge codimension-1 `H` with `operatorSchmidtRank ctx = 4`:
if `g_A ∈ G_A` is entangling on ONE edge `H x₀ y₀ ≠ 0` (`pairKraus g_A x₀ y₀ Z ≠ 0`),
`g_B ∈ G_B` zero-collapses on that edge (`∀ W, pairKraus g_B x₀ y₀ W = 0`), AND
`g_B` maps ANY ONE `H`-isolated vertex `k` (`∀ r ≠ k, H r k = 0`) monomially to `x₀`
(`siteBlock g_B x₀ k ≠ 0 ∧ ∀ r ≠ x₀, siteBlock g_B r k = 0`), then **`False` UNCONDITIONALLY**!
(Directly closes `SA0_SB0_Res_r4` & `SA0_SB0_Rot_r4` with ZERO `hNe`, ZERO `HasFactoredColumn`, ZERO `hBranch`!) -/
theorem r4_false_of_entangling_and_zeroCollapse_monomial_escape_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (g_A g_B : SiteGate B) (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x₀ y₀ : Label B} (hxy : x₀ ≠ y₀) (hHne : H x₀ y₀ ≠ 0)
    {Z : QMat} (hEntA : pairKraus g_A x₀ y₀ Z ≠ 0)
    (hZeroB : ∀ W : QMat, pairKraus g_B x₀ y₀ W = 0)
    (k : Label B) (hIso : ∀ r : Label B, r ≠ k → H r k = 0)
    (hEscNe : siteBlock g_B x₀ k ≠ 0) (hEscZero : ∀ r : Label B, r ≠ x₀ → siteBlock g_B r k = 0) :
    False := by
  by_cases hBotB : siteBSubgroupSpan ctx = ⊥
  · have hgAU : g_Aᴴ * g_A = 1 := (siteGate_unitary_of_localLiftA_mem_G ctx hgA).1
    have hgBU : g_Bᴴ * g_B = 1 :=
      (siteGate_unitary_of_localLiftA_mem_G ctx.swap ((localLiftA_mem_G_swap_iff ctx g_B).mpr hgB)).1
    have hGlobalB :=
      multiEdge_siteBSubgroupSpan_eq_bot_global_colFactored_of_one_edge_zero ctx H hk
        hBotB hgB hxy hHne hZeroB
    -- Choose global unitary column factorizations `(u r, U r)` for every `r : Label B`:
    choose u U hUl hUr hCol using hGlobalB
    -- Assemble the `N × N` bus unitary `V_B p r := u r p` and prove `V_Bᴴ * V_B = 1`:
    let V_B : BusMat B := Matrix.of fun p r => u r p
    have hVBU : V_Bᴴ * V_B = 1 := by
      ext r s
      have hBlk : ∑ p : Label B, (siteBlock g_B p r)ᴴ * siteBlock g_B p s =
          if r = s then (1 : QMat) else 0 := by
        ext a b
        have hE := congrFun (congrFun hgBU (a, r)) (b, s)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hE
        rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), Finset.sum_comm] at hE
        by_cases hrs : r = s
        · subst hrs
          simp only [Matrix.one_apply, Prod.mk.injEq, and_true] at hE
          simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, siteBlock,
            Matrix.one_apply] using hE
        · have hPairNe : (a, r) ≠ (b, s) := fun h => hrs (congrArg Prod.snd h)
          simp only [Matrix.one_apply_ne hPairNe] at hE
          simpa [hrs, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, siteBlock] using hE
      have hFact : (∑ p : Label B, (siteBlock g_B p r)ᴴ * siteBlock g_B p s) =
          ((V_Bᴴ * V_B) r s) • ((U r)ᴴ * U s) := by
        have hStep (p : Label B) :
            (siteBlock g_B p r)ᴴ * siteBlock g_B p s =
              (star (u r p) * u s p) • ((U r)ᴴ * U s) := by
          rw [hCol r p, hCol s p, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        simp_rw [hStep]
        rw [← Finset.sum_smul]
        congr 1
      rw [hFact] at hBlk
      by_cases hrs : r = s
      · subst hrs
        rw [if_pos rfl, hUl r] at hBlk
        have h00 := congrFun (congrFun hBlk 0) 0
        simpa [Matrix.one_apply] using h00
      · rw [if_neg hrs] at hBlk
        have hNeU : (U r)ᴴ * U s ≠ 0 := by
          intro h0
          have hProd : ((U r)ᴴ * U s)ᴴ * ((U r)ᴴ * U s) = 1 := by
            calc ((U r)ᴴ * U s)ᴴ * ((U r)ᴴ * U s)
                = (U s)ᴴ * (U r * (U r)ᴴ) * U s := by
                    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
              _ = 1 := by rw [hUr r, Matrix.mul_one, hUl s]
          rw [h0, Matrix.mul_zero] at hProd
          exact zero_ne_one (congrFun (congrFun hProd 0) 0)
        simpa [hrs] using (smul_eq_zero.mp hBlk).resolve_right hNeU
    -- Form unitary `h_A := g_A * (1 ⊗ₖ V_B)` with `siteBlock h_A p r = ∑ t, u r t • siteBlock g_A p t`!
    let h_A : SiteGate B := g_A * ((1 : QMat) ⊗ₖ V_B)
    have hhAU : h_Aᴴ * h_A = 1 := by
      have hKronU : ((1 : QMat) ⊗ₖ V_B)ᴴ * ((1 : QMat) ⊗ₖ V_B) = 1 := by
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
          Matrix.one_mul, hVBU]
        ext ⟨a1, p1⟩ ⟨a2, p2⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
        by_cases ha : a1 = a2 <;> by_cases hp : p1 = p2 <;> simp [ha, hp]
      calc h_Aᴴ * h_A = ((1 : QMat) ⊗ₖ V_B)ᴴ * (g_Aᴴ * g_A) * ((1 : QMat) ⊗ₖ V_B) := by
              simp only [h_A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hgAU, Matrix.mul_one, hKronU]
    have hSiteBlock (p r : Label B) :
        siteBlock h_A p r = ∑ t : Label B, u r t • siteBlock g_A p t := by
      ext a b
      simp only [siteBlock, h_A, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, V_B]
      rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single b]
      · simp [Matrix.kroneckerMap_apply, mul_comm]
      · intro c _ hcb
        simp [Matrix.kroneckerMap_apply, hcb]
      · simp
    -- For every `r ≠ k`, `(k, r)` is a non-edge, so `S7-Cross` + `r_op = 4` forces `pairKraus h_A r k = 0`!
    have hPairZero (r : Label B) (hrk : r ≠ k) (W : QMat) : pairKraus h_A r k W = 0 := by
      have hX := (single_nonEdge_mem_kernel_and_sectorPure ctx H hk (Ne.symm hrk) (hIso r hrk)).1
      have hMem := crossSite_factorColumnPullback_mem_fullSliceASpan ctx g_A g_B hgA hgB k r hX
        (u k) (u r) (U k) (U r) (hUl k) (hUl r) (hCol k) (hCol r) 0 W
      simp only [pow_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hMem
      have hEq :
          (∑ p : Label B,
            (∑ s : Label B, u r s • siteBlock g_A p s)ᴴ * W *
              (∑ t : Label B, u k t • siteBlock g_A p t)) = pairKraus h_A r k W := by
        unfold pairKraus
        refine Finset.sum_congr rfl fun p _ => by rw [hSiteBlock p r, hSiteBlock p k]
      rw [hEq] at hMem
      by_contra hNe
      exact ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceA ctx hFull hMem hNe
    -- Dimension saturation forces `finrank (colSpace h_A k) = 1`!
    have hRk_hA_k : Module.finrank ℂ (colSpace h_A k) = 1 := by
      let Sk : Finset (Label B) := Finset.univ.erase k
      let V2 : Bool → Submodule ℂ (Label B → ℂ) := fun b =>
        if b then colSpace h_A k else (⨆ r ∈ Sk, colSpace h_A r)
      have hOrthK : ∀ a ∈ colSpace h_A k,
          ∀ b ∈ (⨆ r ∈ Sk, colSpace h_A r : Submodule ℂ (Label B → ℂ)),
          ∑ p : Label B, star (a p) * b p = 0 := by
        intro a ha b hb
        let L : (Label B → ℂ) →ₗ[ℂ] ℂ :=
          { toFun := fun z => ∑ p : Label B, star (a p) * z p
            map_add' := fun z₁ z₂ => by simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun c z => by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => by ring }
        have hLe : (⨆ r ∈ Sk, colSpace h_A r) ≤ LinearMap.ker L :=
          iSup₂_le fun r hr => fun z hz => by
            have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
            have h := colVec_orthog_of_pairKraus_eq_zero (hPairZero r hrk) hz ha
            simpa [L, star_sum, star_mul', mul_comm] using congrArg star h
        exact hLe hb
      have hOrth : ∀ a b : Bool, a ≠ b →
          ∀ x ∈ V2 a, ∀ y ∈ V2 b, ∑ p : Label B, star (x p) * y p = 0 := by
        intro a b hab x hx y hy
        cases a <;> cases b
        · exact absurd rfl hab
        · have h := hOrthK y hy x hx
          simpa [star_sum, star_mul', mul_comm] using congrArg star h
        · exact hOrthK x hx y hy
        · exact absurd rfl hab
      have hSumLe : ∑ b : Bool, Module.finrank ℂ (V2 b) ≤ Fintype.card (Label B) :=
        sum_finrank_le_card_of_pairwise_orthog V2 hOrth
      rw [Fintype.sum_bool] at hSumLe
      have hSumLe' : Module.finrank ℂ (colSpace h_A k) +
          Module.finrank ℂ (⨆ i ∈ Sk, colSpace h_A i : Submodule ℂ (Label B → ℂ)) ≤
          Fintype.card (Label B) := by
        simpa only [V2, ↓reduceIte, Bool.false_eq_true] using hSumLe
      have hLowK := one_le_finrank_colSpace hhAU k
      have hLowSk : Sk.card ≤
          Module.finrank ℂ (⨆ i ∈ Sk, colSpace h_A i : Submodule ℂ (Label B → ℂ)) :=
        card_le_finrank_colSpace_biSup hhAU Sk
      have hCardSk : Sk.card + 1 = Fintype.card (Label B) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ]
        exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨k⟩)
      omega
    -- Monomial escape `u k r = 0` for `r ≠ x₀` and `u k x₀ ≠ 0` forces `colSpace h_A k = colSpace g_A x₀`!
    have hU_k_ne : U k ≠ 0 := by
      intro h0
      have h1 := hUl k
      rw [h0, Matrix.mul_zero] at h1
      exact zero_ne_one (congrFun (congrFun h1 0) 0)
    have huk_zero : ∀ r : Label B, r ≠ x₀ → u k r = 0 := by
      intro r hr
      have h := hCol k r
      rw [hEscZero r hr] at h
      exact (smul_eq_zero.mp h.symm).resolve_right hU_k_ne
    have huk_ne : u k x₀ ≠ 0 := by
      intro h0
      apply hEscNe
      rw [hCol k x₀, h0, zero_smul]
    have hColEq : colSpace h_A k = colSpace g_A x₀ := by
      have hSiteK (p : Label B) : siteBlock h_A p k = u k x₀ • siteBlock g_A p x₀ := by
        rw [hSiteBlock p k, Finset.sum_eq_single x₀]
        · intro r _ hr; rw [huk_zero r hr, zero_smul]
        · simp
      refine le_antisymm ?_ ?_
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨⟨c, a⟩, rfl⟩
        change (fun p : Label B => siteBlock h_A p k c a) ∈ colSpace g_A x₀
        have hEq : (fun p : Label B => siteBlock h_A p k c a) =
            u k x₀ • (fun p : Label B => siteBlock g_A p x₀ c a) := by
          ext p; simp [hSiteK p]
        rw [hEq]
        exact (colSpace g_A x₀).smul_mem _ (Submodule.subset_span ⟨(c, a), rfl⟩)
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨⟨c, a⟩, rfl⟩
        change (fun p : Label B => siteBlock g_A p x₀ c a) ∈ colSpace h_A k
        have hEq : (fun p : Label B => siteBlock g_A p x₀ c a) =
            (u k x₀)⁻¹ • (fun p : Label B => siteBlock h_A p k c a) := by
          ext p; simp [hSiteK p, inv_mul_cancel_left₀ huk_ne]
        rw [hEq]
        exact (colSpace h_A k).smul_mem _ (Submodule.subset_span ⟨(c, a), rfl⟩)
    rw [hColEq] at hRk_hA_k
    exact hEntA (colSpace_finrank_eq_one_implies_pairKraus_eq_zero hgAU hxy hRk_hA_k Z)
  · have hPos : 0 < Module.finrank ℂ (siteBSubgroupSpan ctx) := by
      by_contra h0
      exact hBotB (Submodule.finrank_eq_zero.mp (by omega))
    obtain ⟨⟨N, hNmem⟩, hNne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPos
    exact ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceB_canon ctx hFull
      (siteBSubgroupSpan_le_fullSliceBSpan ctx hNmem) (by simpa using hNne)

/-- **ZERO-`hNe` WORD-LEVEL `r_op = 4` MONOMIAL-ESCAPE CLOSURE (`S8-MonomialEscape-r4-B`, Exact Site-B Mirror):** -/
theorem r4_false_of_entangling_and_zeroCollapse_monomial_escape_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (g_A g_B : SiteGate B) (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x₀ y₀ : Label B} (hxy : x₀ ≠ y₀) (hHne : H x₀ y₀ ≠ 0)
    {Z : QMat} (hEntB : pairKraus g_B x₀ y₀ Z ≠ 0)
    (hZeroA : ∀ W : QMat, pairKraus g_A x₀ y₀ W = 0)
    (k : Label B) (hIso : ∀ r : Label B, r ≠ k → H r k = 0)
    (hEscNe : siteBlock g_A x₀ k ≠ 0) (hEscZero : ∀ r : Label B, r ≠ x₀ → siteBlock g_A r k = 0) :
    False := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact r4_false_of_entangling_and_zeroCollapse_monomial_escape_A ctx.swap H hkSw
    (by rw [operatorSchmidtRank_swap_eq, hFull]) g_B g_A
    ((localLiftA_mem_G_swap_iff ctx g_B).mpr hgB)
    ((localLiftB_mem_G_swap_iff ctx g_A).mpr hgA)
    hxy hHne hEntB hZeroA k hIso hEscNe hEscZero

/-- **SINGLE-EDGE `r_op = 4` ZERO-`hNe` MONOMIAL-ESCAPE COROLLARY (`S8-SingleEdge-MonomialEscape-r4-A`):**
Automatically discharges `hIso` from `k ≠ x₀ ∧ k ≠ y₀`! -/
theorem singleEdge_r4_false_of_entangling_and_monomial_escape_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x₀ y₀ : Label B) (hxy : x₀ ≠ y₀) (hHne : H x₀ y₀ ≠ 0)
    (hSingle : ∀ a b : Label B, H a b ≠ 0 → (a = x₀ ∧ b = y₀) ∨ (a = y₀ ∧ b = x₀))
    (hFull : operatorSchmidtRank ctx = 4)
    (g_A g_B : SiteGate B) (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {Z : QMat} (hEntA : pairKraus g_A x₀ y₀ Z ≠ 0)
    (hZeroB : ∀ W : QMat, pairKraus g_B x₀ y₀ W = 0)
    (k : Label B) (hkx : k ≠ x₀) (hky : k ≠ y₀)
    (hEscNe : siteBlock g_B x₀ k ≠ 0) (hEscZero : ∀ r : Label B, r ≠ x₀ → siteBlock g_B r k = 0) :
    False :=
  r4_false_of_entangling_and_zeroCollapse_monomial_escape_A ctx H hk hFull g_A g_B hgA hgB
    hxy hHne hEntA hZeroB k
    (fun r _ => by
      by_contra hH
      rcases hSingle r k hH with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> tauto)
    hEscNe hEscZero

/-- **SINGLE-EDGE `r_op = 4` ZERO-`hNe` MONOMIAL-ESCAPE COROLLARY (`S8-SingleEdge-MonomialEscape-r4-B`):** -/
theorem singleEdge_r4_false_of_entangling_and_monomial_escape_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x₀ y₀ : Label B) (hxy : x₀ ≠ y₀) (hHne : H x₀ y₀ ≠ 0)
    (hSingle : ∀ a b : Label B, H a b ≠ 0 → (a = x₀ ∧ b = y₀) ∨ (a = y₀ ∧ b = x₀))
    (hFull : operatorSchmidtRank ctx = 4)
    (g_A g_B : SiteGate B) (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {Z : QMat} (hEntB : pairKraus g_B x₀ y₀ Z ≠ 0)
    (hZeroA : ∀ W : QMat, pairKraus g_A x₀ y₀ W = 0)
    (k : Label B) (hkx : k ≠ x₀) (hky : k ≠ y₀)
    (hEscNe : siteBlock g_A x₀ k ≠ 0) (hEscZero : ∀ r : Label B, r ≠ x₀ → siteBlock g_A r k = 0) :
    False :=
  r4_false_of_entangling_and_zeroCollapse_monomial_escape_B ctx H hk hFull g_A g_B hgA hgB
    hxy hHne hEntB hZeroA k
    (fun r _ => by
      by_contra hH
      rcases hSingle r k hH with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> tauto)
    hEscNe hEscZero

/-- **MULTI-EDGE `r_op = 4` INDEPENDENT-SET + MONOMIAL-ESCAPE CLOSURE (`S8-MultiEdge-Indep-MonomialEscape-r4-A`):**
ZERO `hZeroB`, ZERO `hNe`, ZERO `HasFactoredColumn`, ZERO `hBranch`!
On ANY multi-edge `H` having a component `C` with an independent set `I ⊆ C` of non-isolated vertices
satisfying `C.card < 2 * I.card` (e.g., ANY 2-edge star/path `|C|=3, |I|=2`, ANY star `K_{1,m}` `m≥2`):
if `operatorSchmidtRank ctx = 4` and ANY `g_A ∈ G_A` is entangling on ONE edge `H x₀ y₀ ≠ 0`,
then **`False` UNCONDITIONALLY** (even WITHOUT any `g_B` escape — because `S8-MultiEdge-IndependentSet`
ALREADY forces `g_A` itself to zero-collapse when `siteASubgroupSpan = ⊥`, so `siteASubgroupSpan ≠ ⊥`
fires `S7-Full-A` immediately!!)! -/
theorem multiEdge_r4_false_of_independentSet_and_entangling_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (g_A : SiteGate B) (hgA : localLiftA g_A ∈ ctx.G)
    {x₀ y₀ : Label B} (hxy : x₀ ≠ y₀)
    {Z : QMat} (hEntA : pairKraus g_A x₀ y₀ Z ≠ 0)
    (C I : Finset (Label B)) (hIC : I ⊆ C) (hGt : C.card < 2 * I.card)
    (hDisc : ∀ i ∈ C, ∀ j ∉ C, H i j = 0)
    (hIndep : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → H u v = 0)
    (hNonIso : ∀ u ∈ I, ∃ w : Label B, u ≠ w ∧ H u w ≠ 0) :
    False := by
  by_cases hBotA : siteASubgroupSpan ctx = ⊥
  · have hLe := multiEdge_siteASubgroupSpan_eq_bot_independentSet_bound ctx H hk hBotA hgA
      hxy hEntA C I hIC hDisc hIndep hNonIso
    omega
  · have hPos : 0 < Module.finrank ℂ (siteASubgroupSpan ctx) := by
      by_contra h0
      exact hBotA (Submodule.finrank_eq_zero.mp (by omega))
    obtain ⟨⟨N, hNmem⟩, hNne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPos
    exact ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceA ctx hFull
      (siteASubgroupSpan_le_fullSliceASpan ctx hNmem) (by simpa using hNne)

/-- **MULTI-EDGE `r_op = 4` INDEPENDENT-SET + ENTANGLING CLOSURE (`S8-MultiEdge-Indep-Entangling-r4-B`, Exact Site-B Mirror):** -/
theorem multiEdge_r4_false_of_independentSet_and_entangling_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (g_B : SiteGate B) (hgB : localLiftB g_B ∈ ctx.G)
    {x₀ y₀ : Label B} (hxy : x₀ ≠ y₀)
    {Z : QMat} (hEntB : pairKraus g_B x₀ y₀ Z ≠ 0)
    (C I : Finset (Label B)) (hIC : I ⊆ C) (hGt : C.card < 2 * I.card)
    (hDisc : ∀ i ∈ C, ∀ j ∉ C, H i j = 0)
    (hIndep : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → H u v = 0)
    (hNonIso : ∀ u ∈ I, ∃ w : Label B, u ≠ w ∧ H u w ≠ 0) :
    False := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact multiEdge_r4_false_of_independentSet_and_entangling_A ctx.swap H hkSw
    (by rw [operatorSchmidtRank_swap_eq, hFull]) g_B
    ((localLiftA_mem_G_swap_iff ctx g_B).mpr hgB)
    hxy hEntB C I hIC hGt hDisc hIndep hNonIso

end ZeroHNeMonomialEscape

/-! ## Section 4: Standalone Unconditional Chart-Level Consumer Returns (`11/1000`, ZERO `hBranch`, ZERO `hNe`!) -/

section StandaloneConsumerReturns

/-- **STANDALONE CONSUMER RETURN (`S7-NonComm-OffDiag-A` → `11/1000`, Arbitrary `r_op`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_noncommuting_clock_offDiag_pair_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (U : QMat) (α : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LA 0 * U = Matrix.diagonal α)
    (hNC : ctx.LA 0 * ctx.LA 1 ≠ ctx.LA 1 * ctx.LA 0)
    (h01 : eigenUnit U 0 1 ∈ fullSliceASpan ctx)
    (h10 : eigenUnit U 1 0 ∈ fullSliceASpan ctx)
    (h01' : (ctx.LA 1)ᴴ * eigenUnit U 0 1 * ctx.LA 0 ∈ fullSliceASpan ctx)
    (h10' : (ctx.LA 1)ᴴ * eigenUnit U 1 0 * ctx.LA 0 ∈ fullSliceASpan ctx) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_noncommuting_clock_offDiag_pair_A ctx U α hUl hUr hD0 hNC h01 h10 h01' h10').elim

/-- **STANDALONE CONSUMER RETURN (`S7-NonComm-OffDiag-B` → `11/1000`, Arbitrary `r_op`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_noncommuting_clock_offDiag_pair_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (U : QMat) (α : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LB 0 * U = Matrix.diagonal α)
    (hNC : ctx.LB 0 * ctx.LB 1 ≠ ctx.LB 1 * ctx.LB 0)
    (h01 : eigenUnit U 0 1 ∈ fullSliceBSpan ctx)
    (h10 : eigenUnit U 1 0 ∈ fullSliceBSpan ctx)
    (h01' : (ctx.LB 1)ᴴ * eigenUnit U 0 1 * ctx.LB 0 ∈ fullSliceBSpan ctx)
    (h10' : (ctx.LB 1)ᴴ * eigenUnit U 1 0 * ctx.LB 0 ∈ fullSliceBSpan ctx) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_noncommuting_clock_offDiag_pair_B ctx U α hUl hUr hD0 hNC h01 h10 h01' h10').elim

/-- **STANDALONE CONSUMER RETURN (`S7-NonComm-Rank1Proj-A` → `11/1000`, Arbitrary `r_op`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_noncommuting_clock_proj_conj_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (U : QMat) (α : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LA 0 * U = Matrix.diagonal α)
    (hNC : ctx.LA 0 * ctx.LA 1 ≠ ctx.LA 1 * ctx.LA 0)
    (c : Qubit)
    (hP : eigenUnit U c c ∈ fullSliceASpan ctx)
    (hP1 : (ctx.LA 1)ᴴ * eigenUnit U c c * ctx.LA 1 ∈ fullSliceASpan ctx) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_noncommuting_clock_proj_conj_A ctx U α hUl hUr hD0 hNC c hP hP1).elim

/-- **STANDALONE CONSUMER RETURN (`S7-NonComm-Rank1Proj-B` → `11/1000`, Arbitrary `r_op`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_noncommuting_clock_proj_conj_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (U : QMat) (α : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LB 0 * U = Matrix.diagonal α)
    (hNC : ctx.LB 0 * ctx.LB 1 ≠ ctx.LB 1 * ctx.LB 0)
    (c : Qubit)
    (hP : eigenUnit U c c ∈ fullSliceBSpan ctx)
    (hP1 : (ctx.LB 1)ᴴ * eigenUnit U c c * ctx.LB 1 ∈ fullSliceBSpan ctx) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_noncommuting_clock_proj_conj_B ctx U α hUl hUr hD0 hNC c hP hP1).elim

/-- **STANDALONE CONSUMER RETURN (`S8-SingleEdge-MonomialEscape-r4-A` → `11/1000`, ZERO `hNe`, ZERO `HasFactoredColumn`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_singleEdge_r4_monomial_escape_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x₀ y₀ : Label (Fin rest)) (hxy : x₀ ≠ y₀) (hHne : H x₀ y₀ ≠ 0)
    (hSingle : ∀ a b : Label (Fin rest), H a b ≠ 0 → (a = x₀ ∧ b = y₀) ∨ (a = y₀ ∧ b = x₀))
    (hFull : operatorSchmidtRank ctx = 4)
    (g_A g_B : SiteGate (Fin rest)) (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {Z : QMat} (hEntA : pairKraus g_A x₀ y₀ Z ≠ 0)
    (hZeroB : ∀ W : QMat, pairKraus g_B x₀ y₀ W = 0)
    (k : Label (Fin rest)) (hkx : k ≠ x₀) (hky : k ≠ y₀)
    (hEscNe : siteBlock g_B x₀ k ≠ 0) (hEscZero : ∀ r : Label (Fin rest), r ≠ x₀ → siteBlock g_B r k = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (singleEdge_r4_false_of_entangling_and_monomial_escape_A ctx H hk x₀ y₀ hxy hHne hSingle hFull
    g_A g_B hgA hgB hEntA hZeroB k hkx hky hEscNe hEscZero).elim

/-- **STANDALONE CONSUMER RETURN (`S8-SingleEdge-MonomialEscape-r4-B` → `11/1000`, ZERO `hNe`, ZERO `HasFactoredColumn`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_singleEdge_r4_monomial_escape_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x₀ y₀ : Label (Fin rest)) (hxy : x₀ ≠ y₀) (hHne : H x₀ y₀ ≠ 0)
    (hSingle : ∀ a b : Label (Fin rest), H a b ≠ 0 → (a = x₀ ∧ b = y₀) ∨ (a = y₀ ∧ b = x₀))
    (hFull : operatorSchmidtRank ctx = 4)
    (g_A g_B : SiteGate (Fin rest)) (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {Z : QMat} (hEntB : pairKraus g_B x₀ y₀ Z ≠ 0)
    (hZeroA : ∀ W : QMat, pairKraus g_A x₀ y₀ W = 0)
    (k : Label (Fin rest)) (hkx : k ≠ x₀) (hky : k ≠ y₀)
    (hEscNe : siteBlock g_A x₀ k ≠ 0) (hEscZero : ∀ r : Label (Fin rest), r ≠ x₀ → siteBlock g_A r k = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (singleEdge_r4_false_of_entangling_and_monomial_escape_B ctx H hk x₀ y₀ hxy hHne hSingle hFull
    g_A g_B hgA hgB hEntB hZeroA k hkx hky hEscNe hEscZero).elim

/-- **STANDALONE CONSUMER RETURN (`S8-MultiEdge-Indep-Entangling-r4-A` → `11/1000`, ZERO `hZeroB`, ZERO `hNe`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_multiEdge_r4_independentSet_entangling_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (g_A : SiteGate (Fin rest)) (hgA : localLiftA g_A ∈ ctx.G)
    {x₀ y₀ : Label (Fin rest)} (hxy : x₀ ≠ y₀)
    {Z : QMat} (hEntA : pairKraus g_A x₀ y₀ Z ≠ 0)
    (C I : Finset (Label (Fin rest))) (hIC : I ⊆ C) (hGt : C.card < 2 * I.card)
    (hDisc : ∀ i ∈ C, ∀ j ∉ C, H i j = 0)
    (hIndep : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → H u v = 0)
    (hNonIso : ∀ u ∈ I, ∃ w : Label (Fin rest), u ≠ w ∧ H u w ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (multiEdge_r4_false_of_independentSet_and_entangling_A ctx H hk hFull g_A hgA
    hxy hEntA C I hIC hGt hDisc hIndep hNonIso).elim

/-- **STANDALONE CONSUMER RETURN (`S8-MultiEdge-Indep-Entangling-r4-B` → `11/1000`, ZERO `hZeroA`, ZERO `hNe`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_multiEdge_r4_independentSet_entangling_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (g_B : SiteGate (Fin rest)) (hgB : localLiftB g_B ∈ ctx.G)
    {x₀ y₀ : Label (Fin rest)} (hxy : x₀ ≠ y₀)
    {Z : QMat} (hEntB : pairKraus g_B x₀ y₀ Z ≠ 0)
    (C I : Finset (Label (Fin rest))) (hIC : I ⊆ C) (hGt : C.card < 2 * I.card)
    (hDisc : ∀ i ∈ C, ∀ j ∉ C, H i j = 0)
    (hIndep : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → H u v = 0)
    (hNonIso : ∀ u ∈ I, ∃ w : Label (Fin rest), u ≠ w ∧ H u w ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (multiEdge_r4_false_of_independentSet_and_entangling_B ctx H hk hFull g_B hgB
    hxy hEntB C I hIC hGt hDisc hIndep hNonIso).elim

end StandaloneConsumerReturns

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIExtractedWordExit
