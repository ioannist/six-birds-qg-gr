import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIExtractedWordExit

/-! # Population-Readout Clique (`S9`), Arbitrary-Word Single-Edge `r_op = 4` Closures, Tight Multi-Edge `2 * α(C) = |C|` (`P_4`, `P_{2k}`), and Non-Commuting `r_op = 3` Any-Slice Exclusions for `V2.V.ROWS.Q.2.IGGI_A`

**Wave:** `WAVE-20261202E-IGGI-A-ARBITRARY-WORD-CLOSE-NEON` (Round 7)
**Leaf:** `V2.V.ROWS.Q.2.IGGI_A` (`w = 8.0`)
**Route:** `ROUTE-IGGI-A-SIGNED-CLOCK-CAPTURE`

## Architecture & Scope (ZERO `hBranch`, ZERO Per-Witness `hNe`, ZERO `HasFactoredColumn`, ZERO Standalone `D_A` / `D_B`)

1. **Section 1 — Population-Readout Clique (`S9-PopClique`) & Subgroup Monomial-Escape Obstructions (`S9-SubgroupMonomialEscape`, Arbitrary `r_op ∈ {1, 2, 3, 4}`, Arbitrary Single- or Multi-Edge `H`!):**
   - `compressedEffect_trace_single_eq`: Exact identity `Tr(compressedEffect ω W p * E_{i,j}) = Tr(ω * ((matterBlock W p j)ᴴ * matterBlock W p i))`.
   - `factoredRow_nonEdge_support_disjoint_A` & `_B`: Using `ctx.hAnn.2` + `ctx.ω.trace_one`, ANY unitarily factored row `p` of `localLiftA g ∈ ctx.G` (resp. `localLiftB`) has support equal to a **CLIQUE** of `G_H` (`∀ i ≠ j, H j i = 0 → siteBlock g p i = 0 ∨ siteBlock g p j = 0`).
   - `isolatedRow_and_isolatedCol_clique_of_siteASubgroupSpan_eq_bot` & `_B`: Under `siteASubgroupSpan ctx = ⊥`, EVERY `H`-isolated row `p` and EVERY `H`-isolated column `k` of `g ∈ G_A` has clique support.
   - `singleEdge_doubleZeroCollapse_monomial_or_preserves_A` & `_B`: On single-edge `H = {x, y}` under `siteASubgroupSpan = ⊥`, every `g ∈ G_A` such that both `g` and `gᴴ` zero-collapse on `{x, y}` EITHER preserves `{x, y}` OR is **100% globally monomial** (`∀ k, ∃ p, siteBlock g p k ≠ 0 ∧ ∀ r ≠ p, siteBlock g r k = 0`).
   - `subgroup_monomial_escape_false_of_entangling_A` & `_B`: Under `siteASubgroupSpan ctx = ⊥`, NO `g₂ ∈ G_A` can map an `H`-isolated vertex `k` monomially to `x₀` if ANY `g₁ ∈ G_A` satisfies `pairKraus g₁ x₀ y₀ Z ≠ 0` (`g₁ * g₂ ∈ G_A` immediately gives `finrank(colSpace (g₁ * g₂) k) ≥ 2 ≠ 1`) — arbitrary `r_op ∈ {1, 2, 3, 4}`, zero `D`, zero partner gate!

2. **Section 2 — Unconditional Arbitrary-Word Single-Edge `r_op = 4` Closures & Arbitrary-`r_op` Word-to-Slice Trigger:**
   - `localCircuit_monomial_false_of_H_ne_zero`: If every letter in `word` is globally monomial, then `ctx.T = localCircuit word` is bus-monomial, forcing every `compressedEffect ω ctx.T p` to be bus-diagonal, contradicting `H x y ≠ 0`.
   - `singleEdge_doubleZero_sameSite_conj_false_A` & `_B`: Same-site conjugation `g₂ᴴ * g₁ * g₂ ∈ G_A` kills any `{x, y}`-mixing double-zero-collapsed `g₁` paired with an escaping globally monomial `g₂` via `S9-PopClique` (arbitrary `r_op ∈ {1, 2, 3, 4}`).
   - `singleEdge_doubleZero_oppSite_slice_or_false_A` & `_B`: Opposite-site conjugation `W = L_B(g₂ᴴ) * L_A(g₁) * L_B(g₂) ∈ ctx.G` either puts a nonzero commutator `[B_{k₁}ᴴ B_{k₀}, M_B]` into `fullSliceBSpan ctx` (non-scalar case) OR contradicts `ctx.hAnn.2` at `p = k₀` via `ctx.ω.trace_one` (scalar case)!
   - `singleEdge_word_to_nonzero_fullSlice_of_doubleZeroCollapse` (**Arbitrary-`r_op` Word-to-Slice Trigger**): From ANY `word : List (LocalLetter B)` with double-zero-collapsed letters, `ctx.T = localCircuit word`, `hCompare`, and single-edge cross-order `H`, derives `fullSliceASpan ctx ≠ ⊥ ∨ fullSliceBSpan ctx ≠ ⊥`!
   - `singleEdge_r4_false_of_word_doubleZeroCollapse` & `singleEdge_r4_false_of_word_no_mixed_isolated_col`: **100% unconditional arbitrary-word `False` at `r_op = 4`** directly from `(ctx, H, hd, hn, hk, K, f, hCompare, x, y, hx, hy, he, hSingle, hFull, word, hT, hMem)` with ZERO `hBranch`, ZERO `hNe`, ZERO partner-gate assumptions, ZERO `HasFactoredColumn`!

3. **Section 3 — Multi-Edge Tight `2 * α(C) = |C|` Independent-Set Swap Obstruction (`S8-MultiEdge-TightSwap`, Closing `P_4`, `P_6`, `P_{2k}`!):**
   - `multiEdge_siteASubgroupSpan_eq_bot_tightIndependentSetSwap_false` & `_B`: Directly extends Module #171's strict `2 * I.card > C.card` bound to tight `C.card = 2 * k` components with a 3-independent-set swap witness (`I₁.erase u = I₂.erase v`, `I₂.erase w = I₃.erase z`, `v ≠ w ∈ I₂`, `H u z ≠ 0`), forcing `colSpace g u = colSpace g v ⊥ colSpace g w = colSpace g z ⇒ pairKraus g u z = 0`, contradicting edge proportionality!
   - `multiEdge_r4_false_of_tightIndependentSetSwap_and_entangling_A` & `_B` and concrete 4-vertex path specializations `multiEdge_r4_false_of_P4_and_entangling_A` & `_B` (explicitly answering Codex's Round-6 `P_4` catch!).

4. **Section 4 — Universal Non-Commuting Clock `r_op = 3` Any-Nonzero-Slice Exclusion (`S7-NonComm-R3-AnySlice`):**
   - `ctx_false_of_r3_noncommuting_clock_any_slice_A` & `_B`: At `operatorSchmidtRank ctx = 3` (`finrank (fullSliceASpan ctx) ≤ 1`), under `ctx.LA 0 * ctx.LA 1 ≠ ctx.LA 1 * ctx.LA 0`, ANY nonzero `M₀` with `M₀`, `(ctx.LA 0)ᴴ * M₀ * ctx.LA 0`, and `(ctx.LA 1)ᴴ * M₀ * ctx.LA 0` in `fullSliceASpan ctx` forces `False` unconditionally (zero basis assumption on `M₀`, works even for anticommuting Pauli clocks `Z, X`)!

5. **Section 5 — Standalone Chart-Level Consumer Returns (`11/1000`, ZERO `hBranch`, ZERO `hNe`)**
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIWordClosure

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
open HeadlineShadowGQuantumB2NativeR2IGGIExtractedWordExit

open private matterBlock from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private inQuantumShadowKernel_swap_iff from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private qctx_swap_swap swapWholeMatrix_localLiftA swapWholeMatrix_localLiftB
  localLiftA_mem_G_swap_iff localLiftB_mem_G_swap_iff
  one_le_finrank_colSpace sum_finrank_le_card_of_pairwise_orthog from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIUniformExit
open private operatorEffect_single_eval from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGISingleAndMultiEdgeClose
open private sum_finrank_le_finrank_of_pairwise_orthog_sub from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIExtractedWordExit

private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)

/-! ## Section 1: Population-Readout Clique (`S9-PopClique`) & Subgroup Monomial-Escape (`S9-SubgroupMonomialEscape`) -/

section PopulationReadoutClique

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
/-- Exact block formula for `Tr(compressedEffect ω W p * Matrix.single i j 1)`:
equals `Tr(ω * ((matterBlock W p j)ᴴ * matterBlock W p i))`. -/
theorem compressedEffect_trace_single_eq (ω : Matter) (W : Gate B) (p i j : Label B) :
    Matrix.trace (compressedEffect ω W p * Matrix.single i j (1 : ℂ)) =
      Matrix.trace (ω * ((matterBlock W p j)ᴴ * matterBlock W p i)) := by
  have hL : Matrix.trace (compressedEffect ω W p * Matrix.single i j (1 : ℂ)) =
      compressedEffect ω W p j i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · simp
    · intro k _ hkj
      exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hkj]
    · simp
  rw [hL]
  simp only [compressedEffect, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  simp only [Matrix.conjTranspose_apply, matterBlock, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single p]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single p]
      · simp
      · intro m _ hmp; simp [Ne.symm hmp]
      · simp
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun m _ => by simp [hr']
    · simp
  · intro m _ hmp
    refine Finset.sum_eq_zero fun r _ => ?_
    have hZ : ∑ x : Whole (Label B), star (W x (b, j)) *
        ((if x.1 = (r, m).1 then (1 : ℂ) else 0) * if p = x.2 ∧ p = (r, m).2 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [Ne.symm hmp]
    rw [hZ, zero_mul]
  · simp

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Unitary `SiteGate` helper: `(gᴴ)` swaps rows and columns in `siteBlock`. -/
private theorem siteBlock_conjTranspose (g : SiteGate B) (p k : Label B) :
    siteBlock gᴴ k p = (siteBlock g p k)ᴴ := by
  ext a b
  simp [siteBlock, Matrix.conjTranspose_apply]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Helper: `matterBlock (localLiftA g) p k = siteBlock g p k ⊗ₖ (1 : QMat)`. -/
private theorem matterBlock_localLiftA_eq (g : SiteGate B) (p k : Label B) :
    matterBlock (localLiftA g) p k = siteBlock g p k ⊗ₖ (1 : QMat) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [matterBlock, Matrix.submatrix_apply, HeadlineShadowGQFTExclusion.localLiftA_apply,
    Matrix.kroneckerMap_apply, siteBlock, Matrix.one_apply]
  by_cases hb : b1 = b2 <;> simp [hb]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Helper: `matterBlock (localLiftB g) p k = (1 : QMat) ⊗ₖ siteBlock g p k`. -/
private theorem matterBlock_localLiftB_eq (g : SiteGate B) (p k : Label B) :
    matterBlock (localLiftB g) p k = (1 : QMat) ⊗ₖ siteBlock g p k := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [matterBlock, Matrix.submatrix_apply, HeadlineShadowGQFTExclusion.localLiftB_apply,
    Matrix.kroneckerMap_apply, siteBlock, Matrix.one_apply]

omit [DecidableEq B] [Nonempty B] in
/-- Helper: `matterBlock (W₁ * W₂) r c = ∑ t, matterBlock W₁ r t * matterBlock W₂ t c`. -/
private theorem matterBlock_mul_eq (W₁ W₂ : Gate B) (r c : Label B) :
    matterBlock (W₁ * W₂) r c = ∑ t : Label B, matterBlock W₁ r t * matterBlock W₂ t c := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [matterBlock, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.sum_apply]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_comm]

omit [DecidableEq B] [Nonempty B] in
/-- Helper: `siteBlock (g₁ * g₂) r c = ∑ t, siteBlock g₁ r t * siteBlock g₂ t c`. -/
private theorem siteBlock_mul_eq (g₁ g₂ : SiteGate B) (r c : Label B) :
    siteBlock (g₁ * g₂) r c = ∑ t : Label B, siteBlock g₁ r t * siteBlock g₂ t c := by
  ext a b
  simp only [siteBlock, Matrix.mul_apply, Matrix.sum_apply]
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), Finset.sum_comm]

/-- Helper: Site-B unitarity of `g` from `localLiftB g ∈ ctx.G`. -/
private theorem siteGate_unitary_of_localLiftB_mem_G (ctx : QuantumContext B)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G) :
    gᴴ * g = 1 ∧ g * gᴴ = 1 :=
  siteGate_unitary_of_localLiftA_mem_G ctx.swap ((localLiftA_mem_G_swap_iff ctx g).mpr hg)

/-- **POPULATION-READOUT CLIQUE OBSTRUCTION (`S9-PopClique-A`, ARBITRARY `r_op ∈ {1, 2, 3, 4}`!):**
If row `p` of `localLiftA g ∈ ctx.G` is unitarily factored (`HasFactoredColumn gᴴ p w V`, `Vᴴ * V = 1`),
then `ctx.hAnn.2` + `ctx.ω.trace_one` force its support `{k | siteBlock g p k ≠ 0}` to be a **CLIQUE**
of `G_H`: for every `i ≠ j` with `H j i = 0`, `siteBlock g p i = 0 ∨ siteBlock g p j = 0`! -/
theorem factoredRow_nonEdge_support_disjoint_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    (p : Label B) (w : Label B → ℂ) (V : QMat) (hVl : Vᴴ * V = 1)
    (hRow : HasFactoredColumn gᴴ p w V)
    {i j : Label B} (hij : i ≠ j) (hHji : H j i = 0) :
    siteBlock g p i = 0 ∨ siteBlock g p j = 0 := by
  have hX := (single_nonEdge_mem_kernel_and_sectorPure ctx H hk hij hHji).1
  have hPop := (ctx.hAnn (localLiftA g) hg _ hX).2 p
  rw [compressedEffect_trace_single_eq, matterBlock_localLiftA_eq, matterBlock_localLiftA_eq] at hPop
  have hBlock : ∀ k : Label B, siteBlock g p k = star (w k) • Vᴴ := by
    intro k
    have h := congrArg Matrix.conjTranspose (hRow k)
    rw [siteBlock_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul] at h
    exact h
  have hProd : ((siteBlock g p j) ⊗ₖ (1 : QMat))ᴴ * ((siteBlock g p i) ⊗ₖ (1 : QMat)) =
      (w j * star (w i)) • (1 : Matter) := by
    rw [hBlock i, hBlock j]
    have hV1 : (Vᴴ)ᴴ * Vᴴ = (V * Vᴴ) := by rw [Matrix.conjTranspose_conjTranspose]
    -- Wait: we have `hVl : Vᴴ * V = 1`; for square `2×2` matrices over `ℂ`, `V * Vᴴ = 1`!
    have hVr : V * Vᴴ = 1 := mul_eq_one_comm.mp hVl
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    by_cases hb : b1 = b2
    · subst hb
      rw [Finset.sum_comm, Finset.sum_eq_single b1]
      · simp only [↓reduceIte, mul_one, star_mul', star_star, Prod.mk.injEq, and_true]
        have hEntry := congrFun (congrFun hVr a1) a2
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hEntry
        have hSum : ∑ x : Qubit, w j * V a1 x * (star (w i) * star (V a2 x)) =
            (w j * star (w i)) * ∑ x : Qubit, V a1 x * star (V a2 x) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
        rw [hSum, hEntry]
      · intro b _ hbb
        exact Finset.sum_eq_zero fun x _ => by simp [hbb]
      · simp
    · simp only [Prod.mk.injEq, hb, and_false, ↓reduceIte, mul_zero]
      exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
        by_cases h1 : b1 = y
        · subst h1; simp [hb]
        · simp [Ne.symm h1]
  rw [hProd, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, ctx.ω.trace_one,
    smul_eq_mul, mul_one] at hPop
  rcases mul_eq_zero.mp hPop with hwj | hwi
  · right; rw [hBlock j, hwj, star_zero, zero_smul]
  · left; rw [hBlock i, hwi, zero_smul]

/-- **POPULATION-READOUT CLIQUE OBSTRUCTION (`S9-PopClique-B`, Exact Site-B Mirror):** -/
theorem factoredRow_nonEdge_support_disjoint_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    (p : Label B) (w : Label B → ℂ) (V : QMat) (hVl : Vᴴ * V = 1)
    (hRow : HasFactoredColumn gᴴ p w V)
    {i j : Label B} (hij : i ≠ j) (hHji : H j i = 0) :
    siteBlock g p i = 0 ∨ siteBlock g p j = 0 := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact factoredRow_nonEdge_support_disjoint_A ctx.swap H hkSw
    ((localLiftA_mem_G_swap_iff ctx g).mpr hg) p w V hVl hRow hij hHji

/-- **ISOLATED ROW & ISOLATED COLUMN CLIQUE PROPERTY (`S9-IsoClique-A`, Arbitrary `r_op`):**
Whenever `siteASubgroupSpan ctx = ⊥`, for EVERY `localLiftA g ∈ ctx.G`:
(1) every `H`-isolated ROW `p` (`∀ r ≠ p, H r p = 0`) has clique support, AND
(2) every `H`-isolated COLUMN `k` (`∀ r ≠ k, H r k = 0`) has clique support! -/
theorem isolatedRow_and_isolatedCol_clique_of_siteASubgroupSpan_eq_bot
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteASubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G) :
    (∀ p : Label B, (∀ r : Label B, r ≠ p → H p r = 0) →
      ∀ i j : Label B, i ≠ j → H j i = 0 → siteBlock g p i = 0 ∨ siteBlock g p j = 0) ∧
    (∀ k : Label B, (∀ r : Label B, r ≠ k → H k r = 0) →
      ∀ p q : Label B, p ≠ q → H q p = 0 → siteBlock g p k = 0 ∨ siteBlock g q k = 0) := by
  have hgH : localLiftA gᴴ ∈ ctx.G := localLiftA_adj_mem_G ctx g hg
  refine ⟨?_, ?_⟩
  · intro p hp i j hij hHji
    obtain ⟨w, V, hVl, _, hCol⟩ :=
      multiEdge_siteASubgroupSpan_eq_bot_isolated_colFactored ctx H hk hBot hgH p hp
    exact factoredRow_nonEdge_support_disjoint_A ctx H hk hg p w V hVl hCol hij hHji
  · intro k hkIso p q hpq hHqp
    obtain ⟨u, U, hUl, _, hCol⟩ :=
      multiEdge_siteASubgroupSpan_eq_bot_isolated_colFactored ctx H hk hBot hg k hkIso
    have hRow : HasFactoredColumn (gᴴ)ᴴ k u U := by
      simpa [Matrix.conjTranspose_conjTranspose] using hCol
    have hDisj := factoredRow_nonEdge_support_disjoint_A ctx H hk hgH k u U hUl hRow hpq hHqp
    rcases hDisj with hp0 | hq0
    · left
      rw [siteBlock_conjTranspose] at hp0
      have h := congrArg Matrix.conjTranspose hp0
      simpa [Matrix.conjTranspose_conjTranspose] using h
    · right
      rw [siteBlock_conjTranspose] at hq0
      have h := congrArg Matrix.conjTranspose hq0
      simpa [Matrix.conjTranspose_conjTranspose] using h

/-- **ISOLATED ROW & ISOLATED COLUMN CLIQUE PROPERTY (`S9-IsoClique-B`, Exact Site-B Mirror):** -/
theorem isolatedRow_and_isolatedCol_clique_of_siteBSubgroupSpan_eq_bot
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteBSubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G) :
    (∀ p : Label B, (∀ r : Label B, r ≠ p → H p r = 0) →
      ∀ i j : Label B, i ≠ j → H j i = 0 → siteBlock g p i = 0 ∨ siteBlock g p j = 0) ∧
    (∀ k : Label B, (∀ r : Label B, r ≠ k → H k r = 0) →
      ∀ p q : Label B, p ≠ q → H q p = 0 → siteBlock g p k = 0 ∨ siteBlock g q k = 0) := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact isolatedRow_and_isolatedCol_clique_of_siteASubgroupSpan_eq_bot ctx.swap H hkSw
    hBot ((localLiftA_mem_G_swap_iff ctx g).mpr hg)

/-- A unitary `SiteGate B` is **globally bus-monomial** when every column `k` has a unique nonzero block `p`. -/
def IsGloballyMonomialSiteGate (g : SiteGate B) : Prop :=
  ∀ k : Label B, ∃ p : Label B, siteBlock g p k ≠ 0 ∧ ∀ r : Label B, r ≠ p → siteBlock g r k = 0

omit [Nonempty B] in
/-- Helper: every column of a unitary `SiteGate B` has at least one nonzero block. -/
private theorem exists_siteBlock_ne_zero_of_unitary {g : SiteGate B} (hgU : gᴴ * g = 1)
    (k : Label B) : ∃ p : Label B, siteBlock g p k ≠ 0 := by
  by_contra hAll
  push_neg at hAll
  have h1 := congrFun (congrFun hgU (0, k)) (0, k)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at h1
  have hZero : ∑ x : Qubit × Label B, star (g x (0, k)) * g x (0, k) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have hE := congrFun (congrFun (hAll x.2) x.1) 0
    simp only [siteBlock, Matrix.zero_apply] at hE
    rw [hE, mul_zero]
  rw [hZero] at h1
  exact zero_ne_one h1

omit [Nonempty B] in
/-- Helper: if column `k` of unitary `g` has unique nonzero block at `p`, then `siteBlock g p k` is unitary
AND every other column `k' ≠ k` has `siteBlock g p k' = 0`! -/
private theorem monomial_col_unitary_and_row_zero {g : SiteGate B} (hgU : gᴴ * g = 1)
    (hgUr : g * gᴴ = 1) {k p : Label B} (hZero : ∀ r : Label B, r ≠ p → siteBlock g r k = 0) :
    (siteBlock g p k)ᴴ * siteBlock g p k = 1 ∧
    siteBlock g p k * (siteBlock g p k)ᴴ = 1 ∧
    ∀ k' : Label B, k' ≠ k → siteBlock g p k' = 0 := by
  have hL : (siteBlock g p k)ᴴ * siteBlock g p k = 1 := by
    ext a b
    have h1 := congrFun (congrFun hgU (a, k)) (b, k)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
      and_true] at h1
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), Finset.sum_comm] at h1
    rw [Finset.sum_eq_single p] at h1
    · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, siteBlock, Matrix.one_apply] using h1
    · intro r _ hrp
      refine Finset.sum_eq_zero fun x _ => ?_
      have hE := congrFun (congrFun (hZero r hrp) x) b
      simp only [siteBlock, Matrix.zero_apply] at hE
      rw [hE, mul_zero]
    · simp
  have hR : siteBlock g p k * (siteBlock g p k)ᴴ = 1 := mul_eq_one_comm.mp hL
  refine ⟨hL, hR, ?_⟩
  intro k' hk'
  -- From `g * gᴴ = 1` at `((a, p), (a, p))`: `∑_j (siteBlock g p j * (siteBlock g p j)ᴴ) = 1`,
  -- and the `j = k` term ALREADY equals `1`! So `∑_{j ≠ k} ‖(siteBlock g p j) a b‖² = 0`!
  ext a b
  have h1 := congrFun (congrFun hgUr (a, p)) (a, p)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at h1
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), Finset.sum_comm] at h1
  have hSplit :
      (∑ j : Label B, ∑ x : Qubit, g (a, p) (x, j) * star (g (a, p) (x, j))) =
        (∑ x : Qubit, g (a, p) (x, k) * star (g (a, p) (x, k))) +
        ∑ j ∈ Finset.univ.erase k, ∑ x : Qubit, g (a, p) (x, j) * star (g (a, p) (x, j)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hK1 : ∑ x : Qubit, g (a, p) (x, k) * star (g (a, p) (x, k)) = 1 := by
    have hE := congrFun (congrFun hR a) a
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, siteBlock, Matrix.one_apply] using hE
  rw [hSplit, hK1] at h1
  have hRestZero : ∑ j ∈ Finset.univ.erase k, ∑ x : Qubit,
      g (a, p) (x, j) * star (g (a, p) (x, j)) = 0 := by
    have h := sub_eq_zero.mpr h1
    simpa using h
  have hReal : ∑ j ∈ Finset.univ.erase k, ∑ x : Qubit,
      Complex.normSq (g (a, p) (x, j)) = 0 := by
    have hRe := congrArg Complex.re hRestZero
    simp only [Complex.zero_re, Complex.re_sum] at hRe
    rw [← hRe]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hTermZero : ∑ x : Qubit, Complex.normSq (g (a, p) (x, k')) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _).mp hReal k'
      (Finset.mem_erase.mpr ⟨hk', Finset.mem_univ k'⟩)
  have hBZero : Complex.normSq (g (a, p) (b, k')) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ => Complex.normSq_nonneg _).mp hTermZero b
      (Finset.mem_univ b)
  simpa [siteBlock] using Complex.normSq_eq_zero.mp hBZero

/-- **SINGLE-EDGE DOUBLE-ZERO-COLLAPSE MONOMIAL-OR-PRESERVE DICHOTOMY (`S9-DoubleZero-Dichotomy-A`, Arbitrary `r_op`!):**
On single-edge `H` (`{x, y}`) with `siteASubgroupSpan ctx = ⊥`, if BOTH `g` and `gᴴ` zero-collapse on `{x, y}`,
then EITHER `LetterPreservesSet ({x, y} : Set (Label B)) (.siteA g)` OR `IsGloballyMonomialSiteGate g`! -/
theorem singleEdge_doubleZeroCollapse_monomial_or_preserves_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hxy : x ≠ y) (he : H x y ≠ 0)
    (hSingle : ∀ a b : Label B, H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hBot : siteASubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    (hZero : ∀ Z : QMat, pairKraus g x y Z = 0)
    (hZeroH : ∀ Z : QMat, pairKraus gᴴ x y Z = 0) :
    LetterPreservesSet ({x, y} : Set (Label B)) (.siteA g) ∨ IsGloballyMonomialSiteGate g := by
  have hgU := siteGate_unitary_of_localLiftA_mem_G ctx hg
  have hgH : localLiftA gᴴ ∈ ctx.G := localLiftA_adj_mem_G ctx g hg
  -- Every column `k` of `g` AND every row `p` of `g` is globally unitarily factored!
  have hColFact := multiEdge_siteASubgroupSpan_eq_bot_global_colFactored_of_one_edge_zero
    ctx H hk hBot hg hxy he hZero
  have hRowFact := multiEdge_siteASubgroupSpan_eq_bot_global_colFactored_of_one_edge_zero
    ctx H hk hBot hgH hxy he hZeroH
  -- By `S9-PopClique`, every row `p` and every column `k` has support a clique of single-edge `H`!
  have hColClique : ∀ k p q : Label B, p ≠ q → siteBlock g p k ≠ 0 → siteBlock g q k ≠ 0 →
      (p = x ∧ q = y) ∨ (p = y ∧ q = x) := by
    intro k p q hpq hp hq
    obtain ⟨u, U, hUl, _, hCol⟩ := hColFact k
    have hRowH : HasFactoredColumn (gᴴ)ᴴ k u U := by
      simpa [Matrix.conjTranspose_conjTranspose] using hCol
    by_contra hNot
    have hHqp : H q p = 0 := by
      by_contra hNe
      rcases hSingle q p hNe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hNot (Or.inr ⟨rfl, rfl⟩)
      · exact hNot (Or.inl ⟨rfl, rfl⟩)
    rcases factoredRow_nonEdge_support_disjoint_A ctx H hk hgH k u U hUl hRowH hpq hHqp with h0 | h0
    · rw [siteBlock_conjTranspose] at h0
      exact hp (by have := congrArg Matrix.conjTranspose h0; simpa using this)
    · rw [siteBlock_conjTranspose] at h0
      exact hq (by have := congrArg Matrix.conjTranspose h0; simpa using this)
  have hRowClique : ∀ p i j : Label B, i ≠ j → siteBlock g p i ≠ 0 → siteBlock g p j ≠ 0 →
      (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by
    intro p i j hij hi hj
    obtain ⟨w, V, hVl, _, hRow⟩ := hRowFact p
    by_contra hNot
    have hHji : H j i = 0 := by
      by_contra hNe
      rcases hSingle j i hNe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hNot (Or.inr ⟨rfl, rfl⟩)
      · exact hNot (Or.inl ⟨rfl, rfl⟩)
    rcases factoredRow_nonEdge_support_disjoint_A ctx H hk hg p w V hVl hRow hij hHji with h0 | h0
    · exact hi h0
    · exact hj h0
  by_cases hMon : IsGloballyMonomialSiteGate g
  · exact Or.inr hMon
  · left
    -- Since `g` is NOT globally monomial, some column `k₀` has two distinct nonzero rows `p₁ ≠ p₂`,
    -- which by `hColClique` MUST be `{p₁, p₂} = {x, y}`!
    unfold IsGloballyMonomialSiteGate at hMon
    push_neg at hMon
    obtain ⟨k₀, hk₀⟩ := hMon
    obtain ⟨p₁, hp₁⟩ := exists_siteBlock_ne_zero_of_unitary hgU.1 k₀
    obtain ⟨p₂, hp₂ne, hp₂⟩ := hk₀ p₁ hp₁
    have hp12 := hColClique k₀ p₁ p₂ (Ne.symm hp₂ne) hp₁ hp₂
    have hxk0 : siteBlock g x k₀ ≠ 0 := by rcases hp12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hyk0 : siteBlock g y k₀ ≠ 0 := by rcases hp12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    -- Now `k₀` MUST lie in `{x, y}`? Wait: check row `x`!
    -- If row `x` had only `k₀` nonzero, then `siteBlock g x k₀` would be unitary, forcing `siteBlock g y k₀ = 0`!
    have hk0_row_not_single : ∃ k₁ : Label B, k₁ ≠ k₀ ∧ siteBlock g x k₁ ≠ 0 := by
      by_contra hAll
      push_neg at hAll
      -- Column `x` of `gᴴ` has unique nonzero entry at `k₀`, so `(siteBlock g x k₀)ᴴ` is unitary!
      have hZeroH : ∀ r : Label B, r ≠ k₀ → siteBlock gᴴ r x = 0 := by
        intro r hr
        rw [siteBlock_conjTranspose, hAll r hr, Matrix.conjTranspose_zero]
      have hU := (monomial_col_unitary_and_row_zero
        (by simpa [Matrix.conjTranspose_conjTranspose] using hgU.2)
        (by simpa [Matrix.conjTranspose_conjTranspose] using hgU.1) hZeroH).2.2
      have hY0 := hU y (Ne.symm hxy)
      rw [siteBlock_conjTranspose] at hY0
      exact hyk0 (by have := congrArg Matrix.conjTranspose hY0; simpa using this)
    obtain ⟨k₁, hk1ne, hxk1⟩ := hk0_row_not_single
    have hk01 := hRowClique x k₀ k₁ (Ne.symm hk1ne) hxk0 hxk1
    -- So `{k₀, k₁} = {x, y}`, meaning `siteBlock g x x ≠ 0` and `siteBlock g x y ≠ 0`!
    have hxx : siteBlock g x x ≠ 0 := by rcases hk01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hxy_nz : siteBlock g x y ≠ 0 := by rcases hk01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    -- Therefore EVERY `p ∉ {x, y}` has `siteBlock g p x = 0` (else `{x, p} ⊆ supp(col x)` contradicts `hColClique`)
    -- AND `siteBlock g p y = 0` (else `{x, p} ⊆ supp(col y)` contradicts `hColClique`)!
    intro k hkS p hpS
    have hpx : p ≠ x := fun h => hpS (by simp [h])
    have hpy : p ≠ y := fun h => hpS (by simp [h])
    rcases Set.mem_insert_iff.mp hkS with hkx | hky
    · rw [hkx]
      by_contra hNe
      rcases hColClique x x p (Ne.symm hpx) hxx hNe with ⟨_, hpEq⟩ | ⟨hEq, _⟩
      · exact hpy hpEq
      · exact hxy hEq
    · have hkEq : k = y := Set.mem_singleton_iff.mp hky
      rw [hkEq]
      by_contra hNe
      rcases hColClique y x p (Ne.symm hpx) hxy_nz hNe with ⟨_, hpEq⟩ | ⟨hEq, _⟩
      · exact hpy hpEq
      · exact hxy hEq

/-- **SINGLE-EDGE DOUBLE-ZERO-COLLAPSE MONOMIAL-OR-PRESERVE DICHOTOMY (`S9-DoubleZero-Dichotomy-B`, Exact Site-B Mirror):** -/
theorem singleEdge_doubleZeroCollapse_monomial_or_preserves_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hxy : x ≠ y) (he : H x y ≠ 0)
    (hSingle : ∀ a b : Label B, H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hBot : siteBSubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    (hZero : ∀ Z : QMat, pairKraus g x y Z = 0)
    (hZeroH : ∀ Z : QMat, pairKraus gᴴ x y Z = 0) :
    LetterPreservesSet ({x, y} : Set (Label B)) (.siteB g) ∨ IsGloballyMonomialSiteGate g := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  have h := singleEdge_doubleZeroCollapse_monomial_or_preserves_A ctx.swap H hkSw
    x y hxy he hSingle hBot ((localLiftA_mem_G_swap_iff ctx g).mpr hg) hZero hZeroH
  exact h

/-- **SUBGROUP MONOMIAL-ESCAPE CONTRADICTION (`S9-SubgroupMonomialEscape-A`, ARBITRARY `r_op ∈ {1, 2, 3, 4}`!):**
Whenever `siteASubgroupSpan ctx = ⊥`, NO `g₂ ∈ G_A` can map an `H`-isolated vertex `k` monomially to `x₀`
if ANY `g₁ ∈ G_A` is entangling on `(x₀, y₀)` (`pairKraus g₁ x₀ y₀ Z ≠ 0`, `x₀ ≠ y₀`)!
(Proof: `g₁ * g₂ ∈ G_A` has `colSpace (g₁ * g₂) k = colSpace g₁ x₀`, forcing `finrank = 1`, contradicting `finrank ≥ 2`!) -/
theorem subgroup_monomial_escape_false_of_entangling_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteASubgroupSpan ctx = ⊥)
    {g₁ g₂ : SiteGate B} (hg₁ : localLiftA g₁ ∈ ctx.G) (hg₂ : localLiftA g₂ ∈ ctx.G)
    {x₀ y₀ : Label B} (hxy : x₀ ≠ y₀) {Z : QMat} (hEnt : pairKraus g₁ x₀ y₀ Z ≠ 0)
    (k : Label B) (hIso : ∀ r : Label B, r ≠ k → H k r = 0)
    (hEscZero : ∀ r : Label B, r ≠ x₀ → siteBlock g₂ r k = 0) :
    False := by
  have hg1U := siteGate_unitary_of_localLiftA_mem_G ctx hg₁
  have hg2U := siteGate_unitary_of_localLiftA_mem_G ctx hg₂
  have hProdMem : localLiftA (g₁ * g₂) ∈ ctx.G := localLiftA_mul_mem_G ctx hg₁ hg₂
  -- `g₂` maps `k` monomially to `x₀` with unitary `V := siteBlock g₂ x₀ k`!
  have hV := monomial_col_unitary_and_row_zero hg2U.1 hg2U.2 hEscZero
  let V : QMat := siteBlock g₂ x₀ k
  have hBlockProd : ∀ p : Label B, siteBlock (g₁ * g₂) p k = siteBlock g₁ p x₀ * V := by
    intro p
    rw [siteBlock_mul_eq]
    exact Finset.sum_eq_single x₀
      (fun r _ hrx => by rw [hEscZero r hrx, Matrix.mul_zero])
      (fun h => absurd (Finset.mem_univ x₀) h)
  -- Hence `colSpace (g₁ * g₂) k = colSpace g₁ x₀`!
  have hColEq : colSpace (g₁ * g₂) k = colSpace g₁ x₀ := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨a, b⟩, rfl⟩
      dsimp only
      have hFun : (fun p : Label B => siteBlock (g₁ * g₂) p k a b) =
          ∑ c : Qubit, V c b • (fun p : Label B => siteBlock g₁ p x₀ a c) := by
        ext p
        simp only [hBlockProd p, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun c _ => by ring
      rw [hFun]
      exact Submodule.sum_mem _ fun c _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, c), rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨a, b⟩, rfl⟩
      dsimp only
      have hFun : (fun p : Label B => siteBlock g₁ p x₀ a b) =
          ∑ c : Qubit, Vᴴ c b • (fun p : Label B => siteBlock (g₁ * g₂) p k a c) := by
        ext p
        simp only [hBlockProd p, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hEq : siteBlock g₁ p x₀ = (siteBlock g₁ p x₀ * V) * Vᴴ := by
          rw [Matrix.mul_assoc, hV.2.1, Matrix.mul_one]
        conv_lhs => rw [hEq]
        simp only [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun c _ => by ring
      rw [hFun]
      exact Submodule.sum_mem _ fun c _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, c), rfl⟩)
  -- Since `k` is `H`-isolated and `g₁ * g₂ ∈ G_A`, `colSpace (g₁ * g₂) k` has `finrank ≤ 1`!
  obtain ⟨u, U, _, _, hFac⟩ :=
    multiEdge_siteASubgroupSpan_eq_bot_isolated_colFactored ctx H hk hBot hProdMem k hIso
  have hLe1 : Module.finrank ℂ (colSpace (g₁ * g₂) k) ≤ 1 := by
    have hSub : colSpace (g₁ * g₂) k ≤ Submodule.span ℂ ({u} : Set (Label B → ℂ)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨a, b⟩, rfl⟩
      dsimp only
      have hFun : (fun p : Label B => siteBlock (g₁ * g₂) p k a b) = (U a b) • u := by
        ext p
        have hE := congrFun (congrFun (hFac p) a) b
        simpa [Matrix.smul_apply, smul_eq_mul, mul_comm] using hE
      rw [hFun]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
    calc Module.finrank ℂ (colSpace (g₁ * g₂) k)
        ≤ Module.finrank ℂ (Submodule.span ℂ ({u} : Set (Label B → ℂ))) :=
          Submodule.finrank_mono hSub
      _ ≤ 1 := by
          by_cases hu : u = 0
          · subst hu; rw [Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]; omega
          · rw [finrank_span_singleton hu]
  have hGe2 := (two_le_finrank_colSpace_of_pairKraus_ne_zero hg1U.1 hxy hEnt).1
  rw [hColEq] at hLe1
  omega

/-- **SUBGROUP MONOMIAL-ESCAPE CONTRADICTION (`S9-SubgroupMonomialEscape-B`, Exact Site-B Mirror):** -/
theorem subgroup_monomial_escape_false_of_entangling_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteBSubgroupSpan ctx = ⊥)
    {g₁ g₂ : SiteGate B} (hg₁ : localLiftB g₁ ∈ ctx.G) (hg₂ : localLiftB g₂ ∈ ctx.G)
    {x₀ y₀ : Label B} (hxy : x₀ ≠ y₀) {Z : QMat} (hEnt : pairKraus g₁ x₀ y₀ Z ≠ 0)
    (k : Label B) (hIso : ∀ r : Label B, r ≠ k → H k r = 0)
    (hEscZero : ∀ r : Label B, r ≠ x₀ → siteBlock g₂ r k = 0) :
    False := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact subgroup_monomial_escape_false_of_entangling_A ctx.swap H hkSw
    hBot ((localLiftA_mem_G_swap_iff ctx g₁).mpr hg₁)
    ((localLiftA_mem_G_swap_iff ctx g₂).mpr hg₂) hxy hEnt k hIso hEscZero

end PopulationReadoutClique

/-! ## Section 2: Unconditional Arbitrary-Word Single-Edge `r_op = 4` Closures & Arbitrary-`r_op` Word-to-Slice Trigger -/

section ArbitraryWordSingleEdge

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- A `LocalLetter B` is globally monomial if its underlying `SiteGate B` is globally monomial. -/
def LetterIsGloballyMonomial : LocalLetter B → Prop
  | .siteA g => IsGloballyMonomialSiteGate g
  | .siteB g => IsGloballyMonomialSiteGate g

/-- A `LocalLetter B` is double-zero-collapsed on `(x, y)` if both `g` and `gᴴ` satisfy `pairKraus = 0`. -/
def LetterDoubleZeroCollapsed (x y : Label B) : LocalLetter B → Prop
  | .siteA g => (∀ Z : QMat, pairKraus g x y Z = 0) ∧ (∀ Z : QMat, pairKraus gᴴ x y Z = 0)
  | .siteB g => (∀ Z : QMat, pairKraus g x y Z = 0) ∧ (∀ Z : QMat, pairKraus gᴴ x y Z = 0)

omit [Nonempty B] in
/-- Inductive preservation of bus-monomiality across any `localCircuit word`. -/
theorem localCircuit_monomial_of_all_monomial (word : List (LocalLetter B))
    (hAll : ∀ l ∈ word, LetterIsGloballyMonomial l) :
    ∀ k : Label B, ∃ p : Label B, ∀ r : Label B, r ≠ p → matterBlock (localCircuit word) r k = 0 := by
  induction word with
  | nil =>
      intro k
      refine ⟨k, fun r hrk => ?_⟩
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp [localCircuit, matterBlock, Matrix.submatrix_apply, hrk]
  | cons l s ih =>
      intro k
      have hl : LetterIsGloballyMonomial l := hAll l (by simp)
      have hs : ∀ l' ∈ s, LetterIsGloballyMonomial l' := fun l' hl' => hAll l' (by simp [hl'])
      have hIH := ih hs
      have hLmon : ∃ q : Label B, ∀ r : Label B, r ≠ q → matterBlock l.toMatrix r k = 0 := by
        cases l with
        | siteA g =>
            obtain ⟨q, _, hq⟩ := hl k
            refine ⟨q, fun r hrq => ?_⟩
            rw [LocalLetter.toMatrix, matterBlock_localLiftA_eq, hq r hrq]
            ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply]
        | siteB g =>
            obtain ⟨q, _, hq⟩ := hl k
            refine ⟨q, fun r hrq => ?_⟩
            rw [LocalLetter.toMatrix, matterBlock_localLiftB_eq, hq r hrq]
            ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply]
      obtain ⟨q, hq⟩ := hLmon
      obtain ⟨p, hp⟩ := hIH q
      refine ⟨p, fun r hrp => ?_⟩
      rw [localCircuit, matterBlock_mul_eq]
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases htq : t = q
      · subst htq; rw [hp r hrp, Matrix.zero_mul]
      · rw [hq t htq, Matrix.mul_zero]

/-- If every letter in `word` is globally bus-monomial and `ctx.T = localCircuit word`,
then every `compressedEffect ctx.ω.matrix ctx.T p` is diagonal, contradicting `H x y ≠ 0` (`x ≠ y`)! -/
theorem localCircuit_monomial_false_of_H_ne_zero
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {x y : Label B} (hxy : x ≠ y) (he : H x y ≠ 0)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hAll : ∀ l ∈ word, LetterIsGloballyMonomial l) :
    False := by
  have hMon := localCircuit_monomial_of_all_monomial word hAll
  have hTunit := ctx.hG_unit ctx.T ctx.hT_mem
  -- Every column `k` of `ctx.T` maps into a unique label `π k`, and `π` is injective (by unitarity of `ctx.T`)!
  choose π hπ using fun k => hMon k
  have hπ_inj : Function.Injective π := by
    intro k₁ k₂ hEq
    by_contra hne
    -- Column `k₁` and column `k₂` of `ctx.T` are BOTH supported solely at `p := π k₁ = π k₂`!
    -- Wait: from `Tᴴ * T = 1`, `(matterBlock T p k₁)ᴴ * (matterBlock T p k₁) = 1`, so `matterBlock T p k₁` is unitary!
    -- Then from `T * Tᴴ = 1` at `((a, p), (a, p))`, `∑_j (matterBlock T p j * (matterBlock T p j)ᴴ) = 1`,
    -- while `k₁` ALREADY contributes `1` AND `k₂` ALSO contributes `1`, giving `Tr(1) ≥ 2 * 4 > 4`, contradiction!
    let p := π k₁
    have hZ1 : ∀ r : Label B, r ≠ p → matterBlock ctx.T r k₁ = 0 := by
      intro r hr; rw [hT]; exact hπ k₁ r hr
    have hZ2 : ∀ r : Label B, r ≠ p → matterBlock ctx.T r k₂ = 0 := by
      intro r hr; rw [hT]; exact hπ k₂ r (by rwa [← hEq])
    have hUnitBlock : ∀ k : Label B, (∀ r : Label B, r ≠ p → matterBlock ctx.T r k = 0) →
        matterBlock ctx.T p k * (matterBlock ctx.T p k)ᴴ = 1 := by
      intro k hZ
      have hL : (matterBlock ctx.T p k)ᴴ * matterBlock ctx.T p k = 1 := by
        ext a b
        have h1 := congrFun (congrFun hTunit.1 (a, k)) (b, k)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
          and_true] at h1
        rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_comm] at h1
        rw [Finset.sum_eq_single p] at h1
        · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, matterBlock,
            Matrix.submatrix_apply, Matrix.one_apply] using h1
        · intro r _ hrp
          refine Finset.sum_eq_zero fun q _ => ?_
          have hE := congrFun (congrFun (hZ r hrp) q) b
          simp only [matterBlock, Matrix.submatrix_apply, Matrix.zero_apply] at hE
          rw [hE, mul_zero]
        · simp
      exact mul_eq_one_comm.mp hL
    have hU1 := hUnitBlock k₁ hZ1
    have hU2 := hUnitBlock k₂ hZ2
    -- Look at `(T * Tᴴ) ((0,0), p) ((0,0), p) = 1`:
    have h1 := congrFun (congrFun hTunit.2 ((0, 0), p)) ((0, 0), p)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at h1
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_comm] at h1
    have hRe := congrArg Complex.re h1
    simp only [Complex.one_re, Complex.re_sum] at hRe
    have hTermNonneg : ∀ j : Label B,
        0 ≤ (∑ q : Path, ctx.T ((0, 0), p) (q, j) * star (ctx.T ((0, 0), p) (q, j))).re := by
      intro j
      rw [Complex.re_sum]
      refine Finset.sum_nonneg fun q _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    have hTerm1 : (∑ q : Path, ctx.T ((0, 0), p) (q, k₁) * star (ctx.T ((0, 0), p) (q, k₁))).re = 1 := by
      have hE := congrArg Complex.re (congrFun (congrFun hU1 (0, 0)) (0, 0))
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, matterBlock,
        Matrix.submatrix_apply, Matrix.one_apply] using hE
    have hTerm2 : (∑ q : Path, ctx.T ((0, 0), p) (q, k₂) * star (ctx.T ((0, 0), p) (q, k₂))).re = 1 := by
      have hE := congrArg Complex.re (congrFun (congrFun hU2 (0, 0)) (0, 0))
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, matterBlock,
        Matrix.submatrix_apply, Matrix.one_apply] using hE
    have hGe2 : (2 : ℝ) ≤ ∑ j : Label B,
        (∑ q : Path, ctx.T ((0, 0), p) (q, j) * star (ctx.T ((0, 0), p) (q, j))).re := by
      have hSub : ({k₁, k₂} : Finset (Label B)) ⊆ Finset.univ := Finset.subset_univ _
      have hLe := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun j _ _ => hTermNonneg j)
      rw [Finset.sum_pair hne, hTerm1, hTerm2] at hLe
      linarith
    simp only [Complex.re_sum] at hGe2
    linarith
  -- Therefore `Matrix.single y x 1 ∈ InQuantumShadowKernel ctx.ω.matrix ctx.T`!
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single y x (1 : ℂ)) := by
    refine ⟨?_, ?_⟩
    · intro p
      rw [compressedEffect_trace_single_eq]
      by_cases hpx : p = π x
      · have hpy : p ≠ π y := by rw [hpx]; exact fun h => hxy (hπ_inj h)
        have h0 : matterBlock ctx.T p y = 0 := by rw [hT]; exact hπ y p hpy
        simp [h0]
      · have h0 : matterBlock ctx.T p x = 0 := by rw [hT]; exact hπ x p hpx
        simp [h0]
    · intro c
      simp only [Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [Matrix.mul_apply, orderProj, Matrix.diagonal_apply, Matrix.single_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hjl : j = l <;> by_cases hly : l = y <;> by_cases hjx : j = x
      · subst hjl hly hjx; exact absurd rfl hxy
      · simp [Ne.symm hjx]
      · simp [Ne.symm hly]
      · simp [Ne.symm hly]
      · simp [hjl]
      · simp [hjl]
      · simp [hjl]
      · simp [hjl]
  have hTr0 := ((hk (Matrix.single y x (1 : ℂ))).mp hKer).2
  have hTrEq : (H * Matrix.single y x (1 : ℂ)).trace = H x y := by
    simp only [Matrix.trace, Matrix.diag_apply]
    simp only [Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro l _ hly; simp [Ne.symm hly]
      · simp
    · intro l _ hlx
      exact Finset.sum_eq_zero fun m _ => by simp [Ne.symm hlx]
    · simp
  rw [hTrEq] at hTr0
  exact he hTr0

omit [Nonempty B] in
/-- Helper: if a globally monomial unitary `g₂` does NOT preserve `{x, y}`, then it maps some
isolated `k₀ ∉ {x, y}` monomially to `x` or `y`! -/
private theorem monomial_not_preserves_exists_escape {g : SiteGate B}
    (hgU : gᴴ * g = 1) (hgUr : g * gᴴ = 1)
    (hMon : IsGloballyMonomialSiteGate g)
    {x y : Label B} (hNotPres : ¬ LetterPreservesSet ({x, y} : Set (Label B)) (.siteA g)) :
    ∃ k₀ : Label B, k₀ ≠ x ∧ k₀ ≠ y ∧
      ((siteBlock g x k₀ ≠ 0 ∧ ∀ r : Label B, r ≠ x → siteBlock g r k₀ = 0) ∨
       (siteBlock g y k₀ ≠ 0 ∧ ∀ r : Label B, r ≠ y → siteBlock g r k₀ = 0)) := by
  choose π hπ using hMon
  have hπ_inj : Function.Injective π := by
    intro k₁ k₂ hEq
    by_contra hne
    have hZ := (monomial_col_unitary_and_row_zero hgU hgUr (hπ k₁).2).2.2 k₂ (Ne.symm hne)
    rw [hEq] at hZ
    exact (hπ k₂).1 hZ
  have hπ_bij : Function.Bijective π := Finite.injective_iff_bijective.mp hπ_inj
  -- Since `¬ LetterPreservesSet {x, y} (.siteA g)`, either `π x ∉ {x, y}` or `π y ∉ {x, y}`!
  have hSomeOut : π x ∉ ({x, y} : Set (Label B)) ∨ π y ∉ ({x, y} : Set (Label B)) := by
    by_contra hIn
    push_neg at hIn
    apply hNotPres
    intro k hkS p hpS
    rcases Set.mem_insert_iff.mp hkS with hkx | hky
    · rw [hkx]
      have hpne : p ≠ π x := fun h => hpS (h ▸ hIn.1)
      exact (hπ x).2 p hpne
    · have hkEq : k = y := Set.mem_singleton_iff.mp hky
      rw [hkEq]
      have hpne : p ≠ π y := fun h => hpS (h ▸ hIn.2)
      exact (hπ y).2 p hpne
  -- Since `π` is a bijection on a finite set, if `π` maps `{x, y}` outside `{x, y}`, then `π⁻¹` maps `{x, y}` outside `{x, y}`!
  obtain ⟨k_x, hkx⟩ := hπ_bij.2 x
  obtain ⟨k_y, hky⟩ := hπ_bij.2 y
  by_cases hkx_in : k_x ∈ ({x, y} : Set (Label B))
  · by_cases hky_in : k_y ∈ ({x, y} : Set (Label B))
    · -- Both `k_x, k_y ∈ {x, y}` and `k_x ≠ k_y` (since `π k_x = x ≠ y` if `x ≠ y`... wait: if `x = y` then `hSomeOut` fails? Handle `k_x = k_y`!)
      by_cases hkxy : k_x = k_y
      · have hxyEq : x = y := by rw [← hkx, hkxy, hky]
        subst hxyEq
        rcases Set.mem_insert_iff.mp hkx_in with rfl | h1
        · rcases hSomeOut with h | h <;> exact absurd (by simp [hkx]) h
        · have hEq : k_x = x := Set.mem_singleton_iff.mp h1
          subst hEq
          rcases hSomeOut with h | h <;> exact absurd (by simp [hkx]) h
      · -- `{k_x, k_y} = {x, y}`, so `{π x, π y} = {π k_x, π k_y} = {x, y}`, contradicting `hSomeOut`!
        have hBoth : (k_x = x ∧ k_y = y) ∨ (k_x = y ∧ k_y = x) := by
          rcases Set.mem_insert_iff.mp hkx_in with h1 | h1 <;>
          rcases Set.mem_insert_iff.mp hky_in with h2 | h2
          · exact absurd (h1.trans h2.symm) hkxy
          · exact Or.inl ⟨h1, Set.mem_singleton_iff.mp h2⟩
          · exact Or.inr ⟨Set.mem_singleton_iff.mp h1, h2⟩
          · exact absurd ((Set.mem_singleton_iff.mp h1).trans (Set.mem_singleton_iff.mp h2).symm) hkxy
        rcases hBoth with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hSomeOut with h | h
          · exact absurd (by simp [hkx]) h
          · exact absurd (by simp [hky]) h
        · rcases hSomeOut with h | h
          · exact absurd (by simp [hky]) h
          · exact absurd (by simp [hkx]) h
    · refine ⟨k_y, fun h => hky_in (by simp [h]), fun h => hky_in (by simp [h]), Or.inr ?_⟩
      simpa [hky] using hπ k_y
  · refine ⟨k_x, fun h => hkx_in (by simp [h]), fun h => hkx_in (by simp [h]), Or.inl ?_⟩
    simpa [hkx] using hπ k_x

/-- Helper: If a double-zero-collapsed `g₁ ∈ G_A` preserves `{x, y}` and is NOT globally monomial
on single-edge `H = {x, y}` under `siteASubgroupSpan = ⊥`, then `g₁` acts on `{x, y}` as a pure tensor
`V_x ⊗ [[vxx, vxy], [vyx, vyy]]` with ALL FOUR bus entries nonzero and `star vxy * vxx + star vyy * vyx = 0`! -/
private theorem doubleZero_nonMonomial_preserves_pureTensor
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hxy : x ≠ y) (he : H x y ≠ 0)
    (hSingle : ∀ a b : Label B, H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hBot : siteASubgroupSpan ctx = ⊥)
    {g₁ : SiteGate B} (hg₁ : localLiftA g₁ ∈ ctx.G)
    (hZero : ∀ Z : QMat, pairKraus g₁ x y Z = 0)
    (hZeroH : ∀ Z : QMat, pairKraus g₁ᴴ x y Z = 0)
    (hPres : LetterPreservesSet ({x, y} : Set (Label B)) (.siteA g₁))
    (hNotMon : ¬ IsGloballyMonomialSiteGate g₁) :
    ∃ (V : QMat) (vxx vxy vyx vyy : ℂ),
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      vxx ≠ 0 ∧ vxy ≠ 0 ∧ vyx ≠ 0 ∧ vyy ≠ 0 ∧
      star vxy * vxx + star vyy * vyx = 0 ∧
      siteBlock g₁ x x = vxx • V ∧ siteBlock g₁ x y = vxy • V ∧
      siteBlock g₁ y x = vyx • V ∧ siteBlock g₁ y y = vyy • V := by
  have hgU := siteGate_unitary_of_localLiftA_mem_G ctx hg₁
  have hgH : localLiftA g₁ᴴ ∈ ctx.G := localLiftA_adj_mem_G ctx g₁ hg₁
  have hColFact := multiEdge_siteASubgroupSpan_eq_bot_global_colFactored_of_one_edge_zero
    ctx H hk hBot hg₁ hxy he hZero
  have hRowFact := multiEdge_siteASubgroupSpan_eq_bot_global_colFactored_of_one_edge_zero
    ctx H hk hBot hgH hxy he hZeroH
  have hColClique : ∀ k p q : Label B, p ≠ q → siteBlock g₁ p k ≠ 0 → siteBlock g₁ q k ≠ 0 →
      (p = x ∧ q = y) ∨ (p = y ∧ q = x) := by
    intro k p q hpq hp hq
    obtain ⟨u, U, hUl, _, hCol⟩ := hColFact k
    have hRowH : HasFactoredColumn (g₁ᴴ)ᴴ k u U := by
      simpa [Matrix.conjTranspose_conjTranspose] using hCol
    by_contra hNot
    have hHqp : H q p = 0 := by
      by_contra hNe
      rcases hSingle q p hNe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hNot (Or.inr ⟨rfl, rfl⟩)
      · exact hNot (Or.inl ⟨rfl, rfl⟩)
    rcases factoredRow_nonEdge_support_disjoint_A ctx H hk hgH k u U hUl hRowH hpq hHqp with h0 | h0
    · rw [siteBlock_conjTranspose] at h0
      exact hp (by have := congrArg Matrix.conjTranspose h0; simpa using this)
    · rw [siteBlock_conjTranspose] at h0
      exact hq (by have := congrArg Matrix.conjTranspose h0; simpa using this)
  -- Since `g₁` is NOT globally monomial, some column `k₀` has support `{x, y}`; since `g₁` preserves `{x, y}`,
  -- wait: `k₀ ∈ {x, y}` because `g₁` preserves `{x, y}` AND is unitary, so rows `x, y` vanish outside `{x, y}`!
  have hRowPres : ∀ p ∈ ({x, y} : Set (Label B)), ∀ k, k ∉ ({x, y} : Set (Label B)) →
      siteBlock g₁ p k = 0 := by
    -- Unitary preservation of `{x, y}`: `∑_{k ∈ {x,y}} ‖col k‖² = 2` inside `{x, y}` forces `g₁ p k = 0` for `k ∉ {x, y}`!
    -- Even simpler: `g₁` preserves `{x, y}` means `g₁` maps `ℂ² ⊗ span{e_x, e_y}` isometrically INTO itself (4D -> 4D),
    -- hence ONTO itself! So `g₁ᴴ` also preserves `{x, y}`!
    have hIso : ∀ k ∈ ({x, y} : Set (Label B)), ∀ p, p ∉ ({x, y} : Set (Label B)) →
        siteBlock g₁ p k = 0 := hPres
    -- Compute `∑_{p ∈ {x,y}} ∑_{a} (g₁ * g₁ᴴ) ((a, p), (a, p)) = 4` vs `∑_{k ∈ {x,y}} ∑_{a} (g₁ᴴ * g₁) ((a, k), (a, k)) = 4`!
    have hSumK : ∑ k ∈ ({x, y} : Finset (Label B)), ∑ a : Qubit,
        ∑ p ∈ ({x, y} : Finset (Label B)), ∑ b : Qubit,
          Complex.normSq (g₁ (b, p) (a, k)) = 4 := by
      have hEach : ∀ k ∈ ({x, y} : Finset (Label B)), ∀ a : Qubit,
          ∑ p ∈ ({x, y} : Finset (Label B)), ∑ b : Qubit, Complex.normSq (g₁ (b, p) (a, k)) = 1 := by
        intro k hkF a
        have h1 := congrArg Complex.re (congrFun (congrFun hgU.1 (a, k)) (a, k))
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
          Complex.one_re, Complex.re_sum] at h1
        rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), Finset.sum_comm] at h1
        rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Label B)))] at h1
        · rw [← h1]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        · intro p _ hpNot
          refine Finset.sum_eq_zero fun b _ => ?_
          have h0 := hIso k (by simpa using hkF) p (by simpa using hpNot)
          have hE := congrFun (congrFun h0 b) a
          simp only [siteBlock, Matrix.zero_apply] at hE
          simp [hE]
      calc ∑ k ∈ ({x, y} : Finset (Label B)), ∑ a : Qubit,
              ∑ p ∈ ({x, y} : Finset (Label B)), ∑ b : Qubit, Complex.normSq (g₁ (b, p) (a, k))
          = ∑ k ∈ ({x, y} : Finset (Label B)), ∑ _a : Qubit, (1 : ℝ) :=
              Finset.sum_congr rfl fun k hkF => Finset.sum_congr rfl fun a _ => hEach k hkF a
        _ = 4 := by simp [Finset.sum_pair hxy]; norm_num
    have hSumP : ∑ p ∈ ({x, y} : Finset (Label B)), ∑ b : Qubit,
        ∑ k : Label B, ∑ a : Qubit, Complex.normSq (g₁ (b, p) (a, k)) = 4 := by
      have hEach : ∀ p ∈ ({x, y} : Finset (Label B)), ∀ b : Qubit,
          ∑ k : Label B, ∑ a : Qubit, Complex.normSq (g₁ (b, p) (a, k)) = 1 := by
        intro p _ b
        have h1 := congrArg Complex.re (congrFun (congrFun hgU.2 (b, p)) (b, p))
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
          Complex.one_re, Complex.re_sum] at h1
        rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), Finset.sum_comm] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      calc ∑ p ∈ ({x, y} : Finset (Label B)), ∑ b : Qubit,
              ∑ k : Label B, ∑ a : Qubit, Complex.normSq (g₁ (b, p) (a, k))
          = ∑ p ∈ ({x, y} : Finset (Label B)), ∑ _b : Qubit, (1 : ℝ) :=
              Finset.sum_congr rfl fun p hpF => Finset.sum_congr rfl fun b _ => hEach p hpF b
        _ = 4 := by simp [Finset.sum_pair hxy]; norm_num
    have hSumInEq : ∑ p ∈ ({x, y} : Finset (Label B)), ∑ b : Qubit,
        ∑ k ∈ ({x, y} : Finset (Label B)), ∑ a : Qubit, Complex.normSq (g₁ (b, p) (a, k)) = 4 := by
      calc ∑ p ∈ ({x, y} : Finset (Label B)), ∑ b : Qubit,
              ∑ k ∈ ({x, y} : Finset (Label B)), ∑ a : Qubit, Complex.normSq (g₁ (b, p) (a, k))
          = ∑ p ∈ ({x, y} : Finset (Label B)), ∑ k ∈ ({x, y} : Finset (Label B)),
              ∑ b : Qubit, ∑ a : Qubit, Complex.normSq (g₁ (b, p) (a, k)) :=
              Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ k ∈ ({x, y} : Finset (Label B)), ∑ p ∈ ({x, y} : Finset (Label B)),
              ∑ b : Qubit, ∑ a : Qubit, Complex.normSq (g₁ (b, p) (a, k)) := Finset.sum_comm
        _ = ∑ k ∈ ({x, y} : Finset (Label B)), ∑ p ∈ ({x, y} : Finset (Label B)),
              ∑ a : Qubit, ∑ b : Qubit, Complex.normSq (g₁ (b, p) (a, k)) :=
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ k ∈ ({x, y} : Finset (Label B)), ∑ a : Qubit,
              ∑ p ∈ ({x, y} : Finset (Label B)), ∑ b : Qubit, Complex.normSq (g₁ (b, p) (a, k)) :=
              Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = 4 := hSumK
    have hOutZero : ∑ p ∈ ({x, y} : Finset (Label B)), ∑ b : Qubit,
        ∑ k ∈ Finset.univ \ ({x, y} : Finset (Label B)), ∑ a : Qubit,
          Complex.normSq (g₁ (b, p) (a, k)) = 0 := by
      have hSplit : ∀ p : Label B, ∀ b : Qubit,
          (∑ k : Label B, ∑ a : Qubit, Complex.normSq (g₁ (b, p) (a, k))) =
          (∑ k ∈ ({x, y} : Finset (Label B)), ∑ a : Qubit, Complex.normSq (g₁ (b, p) (a, k))) +
          (∑ k ∈ Finset.univ \ ({x, y} : Finset (Label B)), ∑ a : Qubit,
            Complex.normSq (g₁ (b, p) (a, k))) := fun p b =>
        (Finset.sum_sdiff (Finset.subset_univ ({x, y} : Finset (Label B)))).symm.trans (add_comm _ _)
      have hTot : ∑ p ∈ ({x, y} : Finset (Label B)), ∑ b : Qubit,
          ((∑ k ∈ ({x, y} : Finset (Label B)), ∑ a : Qubit, Complex.normSq (g₁ (b, p) (a, k))) +
           (∑ k ∈ Finset.univ \ ({x, y} : Finset (Label B)), ∑ a : Qubit,
             Complex.normSq (g₁ (b, p) (a, k)))) = 4 := by
        rw [← hSumP]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun b _ => (hSplit p b).symm
      simp only [Finset.sum_add_distrib] at hTot
      linarith
    intro p hpS k hkNot
    ext b a
    have hpF : p ∈ ({x, y} : Finset (Label B)) := by simpa using hpS
    have hkF : k ∈ Finset.univ \ ({x, y} : Finset (Label B)) := by
      simp [Finset.mem_sdiff, show k ∉ ({x, y} : Finset (Label B)) by simpa using hkNot]
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun p' _ =>
      Finset.sum_nonneg fun b' _ => Finset.sum_nonneg fun k' _ =>
        Finset.sum_nonneg fun a' _ => Complex.normSq_nonneg _).mp hOutZero p hpF
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ =>
      Finset.sum_nonneg fun k' _ => Finset.sum_nonneg fun a' _ =>
        Complex.normSq_nonneg _).mp h1 b (Finset.mem_univ b)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ =>
      Finset.sum_nonneg fun a' _ => Complex.normSq_nonneg _).mp h2 k hkF
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun a' _ => Complex.normSq_nonneg _).mp h3 a
      (Finset.mem_univ a)
    simpa [siteBlock] using Complex.normSq_eq_zero.mp h4
  -- Obtain the non-monomial column `k₀` (must lie in `{x, y}` because `p₁ ≠ p₂` gives `{p₁, p₂} = {x, y}`!):
  unfold IsGloballyMonomialSiteGate at hNotMon
  push_neg at hNotMon
  obtain ⟨k₀, hk₀⟩ := hNotMon
  obtain ⟨p₁, hp₁⟩ := exists_siteBlock_ne_zero_of_unitary hgU.1 k₀
  obtain ⟨p₂, hp₂ne, hp₂⟩ := hk₀ p₁ hp₁
  have hp12 := hColClique k₀ p₁ p₂ (Ne.symm hp₂ne) hp₁ hp₂
  have hxk0 : siteBlock g₁ x k₀ ≠ 0 := by rcases hp12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hyk0 : siteBlock g₁ y k₀ ≠ 0 := by rcases hp12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hk0_in : k₀ ∈ ({x, y} : Set (Label B)) := by
    by_contra hNot; exact hxk0 (hRowPres x (by simp) k₀ hNot)
  -- Check that ALL FOUR blocks `(x, x), (x, y), (y, x), (y, y)` are nonzero!
  have hAll4 : siteBlock g₁ x x ≠ 0 ∧ siteBlock g₁ x y ≠ 0 ∧
      siteBlock g₁ y x ≠ 0 ∧ siteBlock g₁ y y ≠ 0 := by
    have hZeroColContrad : ∀ k' p' : Label B, k' ∈ ({x, y} : Set (Label B)) →
        p' ∈ ({x, y} : Set (Label B)) → siteBlock g₁ p' k' = 0 → False := by
      intro k' p' hk' hp' h0
      -- Let `q'` be the other element of `{x, y}` beside `p'`:
      let q' := if p' = x then y else x
      have hq'In : q' ∈ ({x, y} : Set (Label B)) := by by_cases h : p' = x <;> simp [q', h]
      have hAllOther : ∀ r : Label B, r ≠ q' → siteBlock g₁ r k' = 0 := by
        intro r hrq
        by_cases hrS : r ∈ ({x, y} : Set (Label B))
        · have hrp : r = p' := by
            rcases Set.mem_insert_iff.mp hrS with rfl | hr2 <;>
            rcases Set.mem_insert_iff.mp hp' with rfl | hp2
            · rfl
            · have hp2' := Set.mem_singleton_iff.mp hp2; subst hp2'
              exfalso; apply hrq; simp [q', Ne.symm hxy]
            · have hr2' := Set.mem_singleton_iff.mp hr2; subst hr2'
              exfalso; apply hrq; simp [q']
            · rw [Set.mem_singleton_iff.mp hr2, Set.mem_singleton_iff.mp hp2]
          rw [hrp]; exact h0
        · exact hPres k' hk' r hrS
      have hRowZero := (monomial_col_unitary_and_row_zero hgU.1 hgU.2 hAllOther).2.2
      -- Now for `k₀`: either `k₀ = k'` (contradicts both `hxk0` and `hyk0`!) or `k₀ ≠ k'` (contradicts `siteBlock g₁ q' k₀ ≠ 0`!)
      by_cases hkk : k₀ = k'
      · subst hkk
        rcases Set.mem_insert_iff.mp hp' with rfl | hp2
        · exact hxk0 h0
        · rw [Set.mem_singleton_iff.mp hp2] at h0; exact hyk0 h0
      · have hq0 := hRowZero k₀ hkk
        rcases Set.mem_insert_iff.mp hq'In with hqE | hqE
        · rw [hqE] at hq0; exact hxk0 hq0
        · rw [Set.mem_singleton_iff.mp hqE] at hq0; exact hyk0 hq0
    exact ⟨fun h => hZeroColContrad x x (by simp) (by simp) h,
           fun h => hZeroColContrad y x (by simp) (by simp) h,
           fun h => hZeroColContrad x y (by simp) (by simp) h,
           fun h => hZeroColContrad y y (by simp) (by simp) h⟩
  -- Now extract the pure tensor `V` from column factorization `(u_x, U_x), (u_y, U_y)` & row `x` factorization `(w_x, V_x)`!
  obtain ⟨ux, Ux, hUxl, hUxr, hColX⟩ := hColFact x
  obtain ⟨uy, Uy, hUyl, hUyr, hColY⟩ := hColFact y
  obtain ⟨wx, Vx, hVxl, hVxr, hRowX⟩ := hRowFact x
  let V : QMat := Vxᴴ
  have hVl : Vᴴ * V = 1 := by simp [V, Matrix.conjTranspose_conjTranspose, hVxr]
  have hVr : V * Vᴴ = 1 := by simp [V, Matrix.conjTranspose_conjTranspose, hVxl]
  have hRowX' : ∀ k : Label B, siteBlock g₁ x k = star (wx k) • V := by
    intro k
    have h := congrArg Matrix.conjTranspose (hRowX k)
    rw [siteBlock_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul] at h
    exact h
  have huxx : ux x ≠ 0 := by
    intro h0; apply hAll4.1; rw [hColX x, h0, zero_smul]
  have huyx : uy x ≠ 0 := by
    intro h0; apply hAll4.2.1; rw [hColY x, h0, zero_smul]
  have hUxEq : Ux = ((ux x)⁻¹ * star (wx x)) • V := by
    have h1 := (hColX x).symm.trans (hRowX' x)
    calc Ux = (ux x)⁻¹ • (ux x • Ux) := by rw [smul_smul, inv_mul_cancel₀ huxx, one_smul]
      _ = (ux x)⁻¹ • (star (wx x) • V) := by rw [h1]
      _ = ((ux x)⁻¹ * star (wx x)) • V := by rw [smul_smul]
  have hUyEq : Uy = ((uy x)⁻¹ * star (wx y)) • V := by
    have h1 := (hColY x).symm.trans (hRowX' y)
    calc Uy = (uy x)⁻¹ • (uy x • Uy) := by rw [smul_smul, inv_mul_cancel₀ huyx, one_smul]
      _ = (uy x)⁻¹ • (star (wx y) • V) := by rw [h1]
      _ = ((uy x)⁻¹ * star (wx y)) • V := by rw [smul_smul]
  let vxx : ℂ := star (wx x)
  let vxy : ℂ := star (wx y)
  let vyx : ℂ := uy x * 0 + ux y * ((ux x)⁻¹ * star (wx x))
  let vyy : ℂ := uy y * ((uy x)⁻¹ * star (wx y))
  have hBxx : siteBlock g₁ x x = vxx • V := hRowX' x
  have hBxy : siteBlock g₁ x y = vxy • V := hRowX' y
  have hByx : siteBlock g₁ y x = vyx • V := by
    rw [hColX y, hUxEq, smul_smul]; simp [vyx]
  have hByy : siteBlock g₁ y y = vyy • V := by
    rw [hColY y, hUyEq, smul_smul]
  have hvxx : vxx ≠ 0 := fun h => hAll4.1 (by rw [hBxx, h, zero_smul])
  have hvxy : vxy ≠ 0 := fun h => hAll4.2.1 (by rw [hBxy, h, zero_smul])
  have hvyx : vyx ≠ 0 := fun h => hAll4.2.2.1 (by rw [hByx, h, zero_smul])
  have hvyy : vyy ≠ 0 := fun h => hAll4.2.2.2 (by rw [hByy, h, zero_smul])
  -- Unitarity of `g₁` on columns `x, y`: `(g₁ᴴ * g₁) ((0, y), (0, x)) = 0`!
  have hOrth : star vxy * vxx + star vyy * vyx = 0 := by
    have h1 := congrFun (congrFun hgU.1 (0, y)) (0, x)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
      Ne.symm hxy, and_false, ↓reduceIte] at h1
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), Finset.sum_comm] at h1
    have hSum : ∑ p : Label B, ∑ a : Qubit, star (g₁ (a, p) (0, y)) * g₁ (a, p) (0, x) =
        ((siteBlock g₁ x y)ᴴ * siteBlock g₁ x x + (siteBlock g₁ y y)ᴴ * siteBlock g₁ y x) 0 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Label B)))]
      · rw [Finset.sum_pair hxy]
        simp [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, siteBlock]
      · intro p _ hpNot
        refine Finset.sum_eq_zero fun a _ => ?_
        have h0 := hPres x (by simp) p (by simpa using hpNot)
        have hE := congrFun (congrFun h0 a) 0
        simp only [siteBlock, Matrix.zero_apply] at hE
        rw [hE, mul_zero]
    rw [hSum, hBxx, hBxy, hByx, hByy, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      hVl] at h1
    simpa [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply] using h1
  exact ⟨V, vxx, vxy, vyx, vyy, hVl, hVr, hvxx, hvxy, hvyx, hvyy, hOrth, hBxx, hBxy, hByx, hByy⟩

/-- **SAME-SITE CONJUGATION KILL (`S9-DoubleZero-SameSite-A`, Arbitrary `r_op ∈ {1, 2, 3, 4}`!):**
Under `siteASubgroupSpan ctx = ⊥`, a double-zero-collapsed `{x, y}`-mixing `g₁ ∈ G_A` CANNOT coexist
with an `{x, y}`-escaping globally monomial `g₂ ∈ G_A` (`g₂ᴴ * g₁ * g₂ ∈ G_A` violates `S9-PopClique`!)! -/
theorem singleEdge_doubleZero_sameSite_conj_false_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hxy : x ≠ y) (he : H x y ≠ 0)
    (hSingle : ∀ a b : Label B, H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hBot : siteASubgroupSpan ctx = ⊥)
    {g₁ g₂ : SiteGate B} (hg₁ : localLiftA g₁ ∈ ctx.G) (hg₂ : localLiftA g₂ ∈ ctx.G)
    (hZero₁ : ∀ Z : QMat, pairKraus g₁ x y Z = 0)
    (hZero₁H : ∀ Z : QMat, pairKraus g₁ᴴ x y Z = 0)
    (hPres₁ : LetterPreservesSet ({x, y} : Set (Label B)) (.siteA g₁))
    (hNotMon₁ : ¬ IsGloballyMonomialSiteGate g₁)
    (hMon₂ : IsGloballyMonomialSiteGate g₂)
    (hNotPres₂ : ¬ LetterPreservesSet ({x, y} : Set (Label B)) (.siteA g₂)) :
    False := by
  have hg2U := siteGate_unitary_of_localLiftA_mem_G ctx hg₂
  obtain ⟨V, vxx, vxy, vyx, vyy, hVl, _, hvxx, hvxy, hvyx, hvyy, _, hBxx, hBxy, hByx, hByy⟩ :=
    doubleZero_nonMonomial_preserves_pureTensor ctx H hk x y hxy he hSingle hBot
      hg₁ hZero₁ hZero₁H hPres₁ hNotMon₁
  -- Get bijection `π` for globally monomial `g₂`:
  have hMon₂' := hMon₂
  choose π hπ using hMon₂'
  have hπ_inj : Function.Injective π := by
    intro k₁ k₂ hEq; by_contra hne
    have hZ := (monomial_col_unitary_and_row_zero hg2U.1 hg2U.2 (hπ k₁).2).2.2 k₂ (Ne.symm hne)
    rw [hEq] at hZ; exact (hπ k₂).1 hZ
  have hπ_bij : Function.Bijective π := Finite.injective_iff_bijective.mp hπ_inj
  obtain ⟨k_x, hkx⟩ := hπ_bij.2 x
  obtain ⟨k_y, hky⟩ := hπ_bij.2 y
  have hkxy_ne : k_x ≠ k_y := fun h => hxy (by rw [← hkx, h, hky])
  -- Since `g₂` does NOT preserve `{x, y}`, at least one of `k_x, k_y` is isolated (`∉ {x, y}`)!
  obtain ⟨k₀, hk0x, hk0y, hEsc⟩ := monomial_not_preserves_exists_escape hg2U.1 hg2U.2 hMon₂ hNotPres₂
  -- Conjugate `g₃ := g₂ᴴ * g₁ * g₂ ∈ G_A`:
  let g₃ : SiteGate B := g₂ᴴ * g₁ * g₂
  have hg₃ : localLiftA g₃ ∈ ctx.G :=
    localLiftA_mul_mem_G ctx (localLiftA_mul_mem_G ctx (localLiftA_adj_mem_G ctx g₂ hg₂) hg₁) hg₂
  -- Compute `siteBlock g₃ k_x k_x` and `siteBlock g₃ k_y k_x` (and `k_x k_y`, `k_y k_y`):
  have hConjBlock : ∀ a b : Label B,
      siteBlock g₃ a b = (siteBlock g₂ (π a) a)ᴴ * siteBlock g₁ (π a) (π b) * siteBlock g₂ (π b) b := by
    intro a b
    rw [siteBlock_mul_eq, Finset.sum_eq_single (π b)]
    · rw [siteBlock_mul_eq, Finset.sum_eq_single (π a)]
      · rw [siteBlock_conjTranspose]
      · intro r _ hra
        rw [siteBlock_conjTranspose, (hπ a).2 r hra, Matrix.conjTranspose_zero, Matrix.zero_mul]
      · simp
    · intro r _ hrb; rw [(hπ b).2 r hrb, Matrix.mul_zero]
    · simp
  have hU_unit : ∀ k : Label B, (siteBlock g₂ (π k) k)ᴴ * siteBlock g₂ (π k) k = 1 ∧
      siteBlock g₂ (π k) k * (siteBlock g₂ (π k) k)ᴴ = 1 := fun k =>
    let h := monomial_col_unitary_and_row_zero hg2U.1 hg2U.2 (hπ k).2
    ⟨h.1, h.2.1⟩
  have hMulUnitNe : ∀ (U₁ U₂ : QMat) (c : ℂ), U₁ᴴ * U₁ = 1 → U₂ᴴ * U₂ = 1 → c ≠ 0 →
      U₁ᴴ * (c • V) * U₂ ≠ 0 := by
    intro U₁ U₂ c h1 h2 hc h0
    have hVne : V ≠ 0 := by
      intro hV0; rw [hV0, Matrix.mul_zero] at hVl
      exact zero_ne_one (congrFun (congrFun hVl 0) 0)
    have hEq : c • V = 0 := by
      calc c • V = (U₁ * U₁ᴴ) * (c • V) * (U₂ * U₂ᴴ) := by
              rw [mul_eq_one_comm.mp h1, mul_eq_one_comm.mp h2, Matrix.one_mul, Matrix.mul_one]
        _ = U₁ * (U₁ᴴ * (c • V) * U₂) * U₂ᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    exact hVne ((smul_eq_zero.mp hEq).resolve_left hc)
  have hClique := (isolatedRow_and_isolatedCol_clique_of_siteASubgroupSpan_eq_bot ctx H hk hBot hg₃).2
  -- Either `k₀ = k_x` or `k₀ = k_y`! In either case `k₀` is `H`-isolated and `siteBlock g₃ k_x k₀ ≠ 0 ∧ siteBlock g₃ k_y k₀ ≠ 0`!
  have hIsoK0 : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0 := by
    intro r _
    by_contra hNe
    rcases hSingle k₀ r hNe with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hk0x rfl
    · exact hk0y rfl
  have hH_not : H k_y k_x = 0 ∧ H k_x k_y = 0 := by
    -- Wait: since `k₀ ∈ {k_x, k_y}` and `k₀ ∉ {x, y}`, BOTH `H k_y k_x = 0` and `H k_x k_y = 0`!
    rcases hEsc with ⟨hxk0, _⟩ | ⟨hyk0, _⟩
    · have hkEq : k₀ = k_x := hπ_inj (by
        by_contra hne; exact hxk0 ((hπ k₀).2 x (fun h => hne (h.symm.trans hkx.symm))))
      subst hkEq
      refine ⟨?_, ?_⟩
      · by_contra hNe; rcases hSingle k_y k₀ hNe with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> tauto
      · by_contra hNe; rcases hSingle k₀ k_y hNe with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
    · have hkEq : k₀ = k_y := hπ_inj (by
        by_contra hne; exact hyk0 ((hπ k₀).2 y (fun h => hne (h.symm.trans hky.symm))))
      subst hkEq
      refine ⟨?_, ?_⟩
      · by_contra hNe; rcases hSingle k₀ k_x hNe with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
      · by_contra hNe; rcases hSingle k_x k₀ hNe with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> tauto
  rcases hEsc with ⟨hxk0, _⟩ | ⟨hyk0, _⟩
  · have hkEq : k₀ = k_x := hπ_inj (by
      by_contra hne; exact hxk0 ((hπ k₀).2 x (fun h => hne (h.symm.trans hkx.symm))))
    subst hkEq
    have h1 : siteBlock g₃ k₀ k₀ ≠ 0 := by
      rw [hConjBlock k₀ k₀, hkx, hBxx]
      exact hMulUnitNe _ _ vxx (by simpa [hkx] using (hU_unit k₀).1) (by simpa [hkx] using (hU_unit k₀).1) hvxx
    have h2 : siteBlock g₃ k_y k₀ ≠ 0 := by
      rw [hConjBlock k_y k₀, hky, hkx, hByx]
      exact hMulUnitNe _ _ vyx (by simpa [hky] using (hU_unit k_y).1) (by simpa [hkx] using (hU_unit k₀).1) hvyx
    rcases hClique k₀ hIsoK0 k₀ k_y hkxy_ne hH_not.1 with h0 | h0
    · exact h1 h0
    · exact h2 h0
  · have hkEq : k₀ = k_y := hπ_inj (by
      by_contra hne; exact hyk0 ((hπ k₀).2 y (fun h => hne (h.symm.trans hky.symm))))
    subst hkEq
    have h1 : siteBlock g₃ k_x k₀ ≠ 0 := by
      rw [hConjBlock k_x k₀, hkx, hky, hBxy]
      exact hMulUnitNe _ _ vxy (by simpa [hkx] using (hU_unit k_x).1) (by simpa [hky] using (hU_unit k₀).1) hvxy
    have h2 : siteBlock g₃ k₀ k₀ ≠ 0 := by
      rw [hConjBlock k₀ k₀, hky, hByy]
      exact hMulUnitNe _ _ vyy (by simpa [hky] using (hU_unit k₀).1) (by simpa [hky] using (hU_unit k₀).1) hvyy
    rcases hClique k₀ hIsoK0 k_x k₀ hkxy_ne hH_not.1 with h0 | h0
    · exact h1 h0
    · exact h2 h0

/-- **SAME-SITE CONJUGATION KILL (`S9-DoubleZero-SameSite-B`, Exact Site-B Mirror):** -/
theorem singleEdge_doubleZero_sameSite_conj_false_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hxy : x ≠ y) (he : H x y ≠ 0)
    (hSingle : ∀ a b : Label B, H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hBot : siteBSubgroupSpan ctx = ⊥)
    {g₁ g₂ : SiteGate B} (hg₁ : localLiftB g₁ ∈ ctx.G) (hg₂ : localLiftB g₂ ∈ ctx.G)
    (hZero₁ : ∀ Z : QMat, pairKraus g₁ x y Z = 0)
    (hZero₁H : ∀ Z : QMat, pairKraus g₁ᴴ x y Z = 0)
    (hPres₁ : LetterPreservesSet ({x, y} : Set (Label B)) (.siteB g₁))
    (hNotMon₁ : ¬ IsGloballyMonomialSiteGate g₁)
    (hMon₂ : IsGloballyMonomialSiteGate g₂)
    (hNotPres₂ : ¬ LetterPreservesSet ({x, y} : Set (Label B)) (.siteB g₂)) :
    False := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact singleEdge_doubleZero_sameSite_conj_false_A ctx.swap H hkSw
    x y hxy he hSingle hBot ((localLiftA_mem_G_swap_iff ctx g₁).mpr hg₁)
    ((localLiftA_mem_G_swap_iff ctx g₂).mpr hg₂) hZero₁ hZero₁H hPres₁ hNotMon₁ hMon₂ hNotPres₂

/-- Elementary center of `M₂(ℂ)`: if `Q : QMat` commutes with every `M : QMat`, then `Q = (Q 0 0) • 1`. -/
private theorem qmat_eq_smul_one_of_comm_all (Q : QMat) (hComm : ∀ M : QMat, Q * M = M * Q) :
    Q = (Q 0 0) • (1 : QMat) := by
  have h10 : Q 1 0 = 0 := by
    have h := congrFun (congrFun (hComm (Matrix.single (0 : Qubit) 0 (1 : ℂ))) 1) 0
    simpa [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] using h
  have h01 : Q 0 1 = 0 := by
    have h := congrFun (congrFun (hComm (Matrix.single (1 : Qubit) 1 (1 : ℂ))) 0) 1
    simpa [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] using h
  have h0011 : Q 0 0 = Q 1 1 := by
    have h := congrFun (congrFun (hComm (Matrix.single (0 : Qubit) 1 (1 : ℂ))) 0) 1
    simpa [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] using h
  ext a b
  fin_cases a <;> fin_cases b <;> simp [h10, h01, h0011]

/-- **OPPOSITE-SITE CONJUGATION 2-CASE COMMUTATOR / POPULATION KILL (`S9-DoubleZero-OppSite-A`, Arbitrary `r_op`!):**
Under `siteASubgroupSpan ctx = ⊥`, if a double-zero-collapsed `g₁ ∈ G_A` preserves & mixes `{x, y}` AND
a globally monomial `g₂ ∈ G_B` escapes `{x, y}`, then `W = L_B(g₂ᴴ) * L_A(g₁) * L_B(g₂) ∈ ctx.G` forces
**`fullSliceBSpan ctx ≠ ⊥`** (via non-scalar commutator `[B_{k_y}ᴴ B_{k_x}, M_B] ∈ fullSliceBSpan`,
while the scalar case `B_{k_y}ᴴ B_{k_x} = λ • 1` is killed directly to `False` by `ctx.hAnn.2` + `Tr(ω) = 1`!)! -/
theorem singleEdge_doubleZero_oppSite_fullSliceB_ne_bot
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hxy : x ≠ y) (he : H x y ≠ 0)
    (hSingle : ∀ a b : Label B, H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hBotA : siteASubgroupSpan ctx = ⊥)
    {g₁ g₂ : SiteGate B} (hg₁ : localLiftA g₁ ∈ ctx.G) (hg₂ : localLiftB g₂ ∈ ctx.G)
    (hZero₁ : ∀ Z : QMat, pairKraus g₁ x y Z = 0)
    (hZero₁H : ∀ Z : QMat, pairKraus g₁ᴴ x y Z = 0)
    (hPres₁ : LetterPreservesSet ({x, y} : Set (Label B)) (.siteA g₁))
    (hNotMon₁ : ¬ IsGloballyMonomialSiteGate g₁)
    (hMon₂ : IsGloballyMonomialSiteGate g₂)
    (hNotPres₂ : ¬ LetterPreservesSet ({x, y} : Set (Label B)) (.siteB g₂)) :
    fullSliceBSpan ctx ≠ ⊥ := by
  have hg2U := siteGate_unitary_of_localLiftB_mem_G ctx hg₂
  obtain ⟨V, vxx, vxy, vyx, vyy, hVl, hVr, hvxx, hvxy, hvyx, hvyy, hOrth, hBxx, hBxy, hByx, hByy⟩ :=
    doubleZero_nonMonomial_preserves_pureTensor ctx H hk x y hxy he hSingle hBotA
      hg₁ hZero₁ hZero₁H hPres₁ hNotMon₁
  have hMon₂' := hMon₂
  choose π hπ using hMon₂'
  have hπ_inj : Function.Injective π := by
    intro k₁ k₂ hEq; by_contra hne
    have hZ := (monomial_col_unitary_and_row_zero hg2U.1 hg2U.2 (hπ k₁).2).2.2 k₂ (Ne.symm hne)
    rw [hEq] at hZ; exact (hπ k₂).1 hZ
  have hπ_bij : Function.Bijective π := Finite.injective_iff_bijective.mp hπ_inj
  obtain ⟨k_x, hkx⟩ := hπ_bij.2 x
  obtain ⟨k_y, hky⟩ := hπ_bij.2 y
  have hkxy_ne : k_x ≠ k_y := fun h => hxy (by rw [← hkx, h, hky])
  obtain ⟨k₀, hk0x, hk0y, hEsc⟩ := monomial_not_preserves_exists_escape hg2U.1 hg2U.2 hMon₂ hNotPres₂
  have hH_ky_kx : H k_y k_x = 0 := by
    rcases hEsc with ⟨hxk0, _⟩ | ⟨hyk0, _⟩
    · have hkEq : k₀ = k_x := hπ_inj (by
        by_contra hne; exact hxk0 ((hπ k₀).2 x (fun h => hne (h.symm.trans hkx.symm))))
      subst hkEq
      by_contra hNe; rcases hSingle k_y k₀ hNe with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> tauto
    · have hkEq : k₀ = k_y := hπ_inj (by
        by_contra hne; exact hyk0 ((hπ k₀).2 y (fun h => hne (h.symm.trans hky.symm))))
      subst hkEq
      by_contra hNe; rcases hSingle k₀ k_x hNe with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
  let W : Gate B := localLiftB g₂ᴴ * localLiftA g₁ * localLiftB g₂
  have hWmem : W ∈ ctx.G :=
    ctx.hG_mul _ (ctx.hG_mul _ (localLiftB_adj_mem_G ctx g₂ hg₂) _ hg₁) _ hg₂
  let B_x : QMat := siteBlock g₂ x k_x
  let B_y : QMat := siteBlock g₂ y k_y
  have hBxU := monomial_col_unitary_and_row_zero hg2U.1 hg2U.2 (by simpa [hkx] using (hπ k_x).2)
  have hByU := monomial_col_unitary_and_row_zero hg2U.1 hg2U.2 (by simpa [hky] using (hπ k_y).2)
  have hWblock : ∀ a b : Label B,
      matterBlock W a b = siteBlock g₁ (π a) (π b) ⊗ₖ ((siteBlock g₂ (π a) a)ᴴ * siteBlock g₂ (π b) b) := by
    intro a b
    rw [matterBlock_mul_eq, Finset.sum_eq_single (π b)]
    · rw [matterBlock_mul_eq, Finset.sum_eq_single (π a)]
      · rw [matterBlock_localLiftB_eq, matterBlock_localLiftA_eq, matterBlock_localLiftB_eq,
          siteBlock_conjTranspose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
      · intro r _ hra
        rw [matterBlock_localLiftB_eq, siteBlock_conjTranspose, (hπ a).2 r hra,
          Matrix.conjTranspose_zero]
        have h0 : (1 : QMat) ⊗ₖ (0 : QMat) = 0 := by ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.kroneckerMap_apply]
        rw [h0, Matrix.zero_mul]
      · simp
    · intro r _ hrb
      rw [matterBlock_localLiftB_eq, (hπ b).2 r hrb]
      have h0 : (1 : QMat) ⊗ₖ (0 : QMat) = 0 := by ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.kroneckerMap_apply]
      rw [h0, Matrix.mul_zero]
    · simp
  have hWzero_out : ∀ a : Label B, a ≠ k_x → a ≠ k_y → matterBlock W a k_x = 0 := by
    intro a hax hay
    rw [hWblock a k_x, hkx]
    have hπaNot : π a ∉ ({x, y} : Set (Label B)) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hax (hπ_inj (h.trans hkx.symm)), fun h => hay (hπ_inj (h.trans hky.symm))⟩
    rw [hPres₁ x (by simp) (π a) hπaNot]
    ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.kroneckerMap_apply]
  have hW_kx_kx : matterBlock W k_x k_x = (vxx • V) ⊗ₖ (1 : QMat) := by
    rw [hWblock k_x k_x, hkx, hBxx, hBxU.1]
  have hW_kx_ky : matterBlock W k_x k_y = (vxy • V) ⊗ₖ (B_xᴴ * B_y) := by
    rw [hWblock k_x k_y, hkx, hky, hBxy]
  have hW_ky_kx : matterBlock W k_y k_x = (vyx • V) ⊗ₖ (B_yᴴ * B_x) := by
    rw [hWblock k_y k_x, hky, hkx, hByx]
  have hW_ky_ky : matterBlock W k_y k_y = (vyy • V) ⊗ₖ (1 : QMat) := by
    rw [hWblock k_y k_y, hky, hByy, hByU.1]
  let Q : QMat := B_yᴴ * B_x
  have hQunit : Qᴴ * Q = 1 := by
    calc Qᴴ * Q = B_xᴴ * (B_y * B_yᴴ) * B_x := by
            simp only [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hByU.2.1, Matrix.mul_one, hBxU.1]
  have hX := (single_nonEdge_mem_kernel_and_sectorPure ctx H hk hkxy_ne hH_ky_kx).1
  by_cases hComm : ∀ M_B : QMat, Q * M_B = M_B * Q
  · -- **CASE (ii): `Q = λ • 1` (scalar unitary) → CONTRADICTS `ctx.hAnn.2` at `p = k_x`!**
    exfalso
    have hQeq := qmat_eq_smul_one_of_comm_all Q hComm
    let lam : ℂ := Q 0 0
    have hlam_ne : lam ≠ 0 := by
      intro h0
      rw [hQeq] at hQunit
      change (lam • (1 : QMat))ᴴ * (lam • (1 : QMat)) = 1 at hQunit
      rw [h0, zero_smul, Matrix.mul_zero] at hQunit
      exact zero_ne_one (congrFun (congrFun hQunit 0) 0)
    have hPop := (ctx.hAnn W hWmem _ hX).2 k_x
    rw [compressedEffect_trace_single_eq, hW_kx_ky, hW_kx_kx] at hPop
    have hProd : ((vxy • V) ⊗ₖ (B_xᴴ * B_y))ᴴ * ((vxx • V) ⊗ₖ (1 : QMat)) =
        (star vxy * vxx * lam) • (1 : Matter) := by
      have hQH : (B_xᴴ * B_y)ᴴ = Q := by
        simp [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [Matrix.conjTranspose_kronecker, hQH, hQeq, Matrix.conjTranspose_smul,
        ← Matrix.mul_kronecker_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hVl,
        Matrix.smul_mul, Matrix.mul_one]
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Prod.mk.injEq]
      by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb, lam]
    rw [hProd, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, ctx.ω.trace_one,
      smul_eq_mul, mul_one] at hPop
    exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hvxy) hvxx) hlam_ne hPop
  · -- **CASE (i): `∃ M_B, Q * M_B ≠ M_B * Q` → NONZERO COMMUTATOR IN `fullSliceBSpan ctx`!**
    push_neg at hComm
    obtain ⟨M_B, hMBne⟩ := hComm
    have hCommNe : Q * M_B - M_B * Q ≠ 0 := sub_ne_zero.mpr hMBne
    have hMemB : Q * M_B - M_B * Q ∈ fullSliceBSpan ctx := by
      intro M_A
      -- Evaluate `operatorEffect W (Matrix.single k_x k_y 1) ((V * M_A * Vᴴ) ⊗ₖ M_B ⊗ₖ 1)`!
      have hOpMem : operatorEffect W (Matrix.single k_x k_y (1 : ℂ))
          (((V * M_A * Vᴴ) ⊗ₖ M_B) ⊗ₖ (1 : BusMat B)) ∈ operatorKernelSpan ctx :=
        Submodule.subset_span
          ⟨(⟨W, hWmem⟩, ⟨Matrix.single k_x k_y (1 : ℂ), hX⟩, (V * M_A * Vᴴ) ⊗ₖ M_B, 0), by simp⟩
      have hOpEq : operatorEffect W (Matrix.single k_x k_y (1 : ℂ))
          (((V * M_A * Vᴴ) ⊗ₖ M_B) ⊗ₖ (1 : BusMat B)) =
          (star vxy * vxx) • (M_A ⊗ₖ (Q * M_B - M_B * Q)) := by
        rw [operatorEffect_single_eval]
        rw [← Finset.sum_subset (Finset.subset_univ ({k_x, k_y} : Finset (Label B)))]
        · rw [Finset.sum_pair hkxy_ne, hW_kx_ky, hW_kx_kx, hW_ky_ky, hW_ky_kx]
          have hQH : (B_xᴴ * B_y)ᴴ = Q := by
            simp [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          have hVMA : Vᴴ * (V * M_A * Vᴴ) * V = M_A := by
            calc Vᴴ * (V * M_A * Vᴴ) * V = (Vᴴ * V) * M_A * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
              _ = M_A := by rw [hVl, Matrix.one_mul, Matrix.mul_one]
          have hTerm1 : ((vxy • V) ⊗ₖ (B_xᴴ * B_y))ᴴ * ((V * M_A * Vᴴ) ⊗ₖ M_B) *
              ((vxx • V) ⊗ₖ (1 : QMat)) = (star vxy * vxx) • (M_A ⊗ₖ (Q * M_B)) := by
            rw [Matrix.conjTranspose_kronecker, hQH, Matrix.conjTranspose_smul,
              ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.smul_mul, smul_smul, hVMA, Matrix.mul_one]
            ext ⟨a1, b1⟩ ⟨a2, b2⟩
            simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]; ring
          have hTerm2 : ((vyy • V) ⊗ₖ (1 : QMat))ᴴ * ((V * M_A * Vᴴ) ⊗ₖ M_B) *
              ((vyx • V) ⊗ₖ Q) = (star vyy * vyx) • (M_A ⊗ₖ (M_B * Q)) := by
            rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
              ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.smul_mul, smul_smul, hVMA, Matrix.one_mul]
            ext ⟨a1, b1⟩ ⟨a2, b2⟩
            simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]; ring
          have hNeg : star vyy * vyx = -(star vxy * vxx) := eq_neg_of_add_eq_zero_right hOrth
          rw [hTerm1, hTerm2, hNeg, neg_smul, ← sub_eq_add_neg, ← smul_sub]
          congr 1
          ext ⟨a1, b1⟩ ⟨a2, b2⟩
          simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply]; ring
        · intro a _ haNot
          have hax : a ≠ k_x := fun h => haNot (by simp [h])
          have hay : a ≠ k_y := fun h => haNot (by simp [h])
          rw [hWzero_out a hax hay, Matrix.mul_zero]
      rw [hOpEq] at hOpMem
      have hc : star vxy * vxx ≠ 0 := mul_ne_zero (star_ne_zero.mpr hvxy) hvxx
      have hScaled := (operatorKernelSpan ctx).smul_mem (star vxy * vxx)⁻¹ hOpMem
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hScaled
    intro hBotB
    rw [hBotB] at hMemB
    exact hCommNe (by simpa using hMemB)

/-- **OPPOSITE-SITE CONJUGATION 2-CASE COMMUTATOR / POPULATION KILL (`S9-DoubleZero-OppSite-B`, Exact Site-B Mirror):** -/
theorem singleEdge_doubleZero_oppSite_fullSliceA_ne_bot
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hxy : x ≠ y) (he : H x y ≠ 0)
    (hSingle : ∀ a b : Label B, H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hBotB : siteBSubgroupSpan ctx = ⊥)
    {g₁ g₂ : SiteGate B} (hg₁ : localLiftB g₁ ∈ ctx.G) (hg₂ : localLiftA g₂ ∈ ctx.G)
    (hZero₁ : ∀ Z : QMat, pairKraus g₁ x y Z = 0)
    (hZero₁H : ∀ Z : QMat, pairKraus g₁ᴴ x y Z = 0)
    (hPres₁ : LetterPreservesSet ({x, y} : Set (Label B)) (.siteB g₁))
    (hNotMon₁ : ¬ IsGloballyMonomialSiteGate g₁)
    (hMon₂ : IsGloballyMonomialSiteGate g₂)
    (hNotPres₂ : ¬ LetterPreservesSet ({x, y} : Set (Label B)) (.siteA g₂)) :
    fullSliceASpan ctx ≠ ⊥ := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  have h := singleEdge_doubleZero_oppSite_fullSliceB_ne_bot ctx.swap H hkSw
    x y hxy he hSingle hBotB ((localLiftA_mem_G_swap_iff ctx g₁).mpr hg₁)
    ((localLiftB_mem_G_swap_iff ctx g₂).mpr hg₂) hZero₁ hZero₁H hPres₁ hNotMon₁ hMon₂ hNotPres₂
  -- `fullSliceBSpan ctx.swap = fullSliceASpan ctx`!
  rw [fullSliceBSpan_eq_fullSliceASpan_swap, qctx_swap_swap] at h
  exact h

/-- **ARBITRARY-`r_op` WORD-TO-SLICE TRIGGER (`S9-WordToSlice-DoubleZero`, Arbitrary `r_op ∈ {1, 2, 3, 4}`!):**
For ANY `word : List (LocalLetter B)` with `ctx.T = localCircuit word`, `∀ l ∈ word, l.toMatrix ∈ ctx.G`,
single-edge cross-order `H` on `{x, y}`, and `hCompare`, if every letter in `word` is double-zero-collapsed
on `{x, y}`, then **`fullSliceASpan ctx ≠ ⊥ ∨ fullSliceBSpan ctx ≠ ⊥`** UNCONDITIONALLY! -/
theorem singleEdge_word_to_nonzero_fullSlice_of_doubleZeroCollapse
    (ctx : QuantumContext B) (H : BusMat B) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (x y : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (hSingle : ∀ a b : Label B, H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hAllDZ : ∀ l ∈ word, LetterDoubleZeroCollapsed x y l) :
    fullSliceASpan ctx ≠ ⊥ ∨ fullSliceBSpan ctx ≠ ⊥ := by
  have hxy : x ≠ y := fun h => by have := congrArg Prod.fst h; rw [hx, hy] at this; exact zero_ne_one this
  by_cases hBotA : siteASubgroupSpan ctx = ⊥
  · by_cases hBotB : siteBSubgroupSpan ctx = ⊥
    · -- Every letter in `word` is either `{x, y}`-preserving OR globally monomial!
      have hDich : ∀ l ∈ word, LetterPreservesSet ({x, y} : Set (Label B)) l ∨ LetterIsGloballyMonomial l := by
        intro l hl
        cases l with
        | siteA g =>
            exact singleEdge_doubleZeroCollapse_monomial_or_preserves_A ctx H hk x y hxy he hSingle
              hBotA (hMem _ hl) (hAllDZ _ hl).1 (hAllDZ _ hl).2
        | siteB g =>
            exact singleEdge_doubleZeroCollapse_monomial_or_preserves_B ctx H hk x y hxy he hSingle
              hBotB (hMem _ hl) (hAllDZ _ hl).1 (hAllDZ _ hl).2
      -- Cannot all preserve `{x, y}` (by `S6-WordPreserve`), and cannot all be globally monomial (`H x y ≠ 0`)!
      have hNotAllPres : ¬ ∀ l ∈ word, LetterPreservesSet ({x, y} : Set (Label B)) l := fun hAll =>
        singleEdge_false_of_all_letters_preserve_edge ctx H hd hn hk K f hCompare
          x y hx hy he word hT hAll
      have hNotAllMon : ¬ ∀ l ∈ word, LetterIsGloballyMonomial l := fun hAll =>
        localCircuit_monomial_false_of_H_ne_zero ctx H hk hxy he word hT hAll
      push_neg at hNotAllPres hNotAllMon
      obtain ⟨l₂, hl₂, hNotPres₂⟩ := hNotAllPres
      obtain ⟨l₁, hl₁, hNotMon₁⟩ := hNotAllMon
      have hMon₂ : LetterIsGloballyMonomial l₂ := (hDich l₂ hl₂).resolve_left hNotPres₂
      have hPres₁ : LetterPreservesSet ({x, y} : Set (Label B)) l₁ := (hDich l₁ hl₁).resolve_right hNotMon₁
      cases l₁ with
      | siteA g₁ =>
          cases l₂ with
          | siteA g₂ =>
              exact False.elim (singleEdge_doubleZero_sameSite_conj_false_A ctx H hk x y hxy he
                hSingle hBotA (hMem _ hl₁) (hMem _ hl₂) (hAllDZ _ hl₁).1 (hAllDZ _ hl₁).2
                hPres₁ hNotMon₁ hMon₂ hNotPres₂)
          | siteB g₂ =>
              exact Or.inr (singleEdge_doubleZero_oppSite_fullSliceB_ne_bot ctx H hk x y hxy he
                hSingle hBotA (hMem _ hl₁) (hMem _ hl₂) (hAllDZ _ hl₁).1 (hAllDZ _ hl₁).2
                hPres₁ hNotMon₁ hMon₂ hNotPres₂)
      | siteB g₁ =>
          cases l₂ with
          | siteA g₂ =>
              exact Or.inl (singleEdge_doubleZero_oppSite_fullSliceA_ne_bot ctx H hk x y hxy he
                hSingle hBotB (hMem _ hl₁) (hMem _ hl₂) (hAllDZ _ hl₁).1 (hAllDZ _ hl₁).2
                hPres₁ hNotMon₁ hMon₂ hNotPres₂)
          | siteB g₂ =>
              exact False.elim (singleEdge_doubleZero_sameSite_conj_false_B ctx H hk x y hxy he
                hSingle hBotB (hMem _ hl₁) (hMem _ hl₂) (hAllDZ _ hl₁).1 (hAllDZ _ hl₁).2
                hPres₁ hNotMon₁ hMon₂ hNotPres₂)
    · right
      intro hBotFB; apply hBotB
      exact le_bot_iff.mp ((siteBSubgroupSpan_le_fullSliceBSpan ctx).trans hBotFB.le)
  · left
    intro hBotFA; apply hBotA
    exact le_bot_iff.mp ((siteASubgroupSpan_le_fullSliceASpan ctx).trans hBotFA.le)

/-- **100% UNCONDITIONAL ARBITRARY-WORD SINGLE-EDGE `r_op = 4` CLOSURE (DOUBLE-ZERO-COLLAPSED WORDS):**
ZERO `hBranch`, ZERO `hNe`, ZERO partner-gate witnesses, ZERO monomial-escape assumption! -/
theorem singleEdge_r4_false_of_word_doubleZeroCollapse
    (ctx : QuantumContext B) (H : BusMat B) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (x y : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (hSingle : ∀ a b : Label B, H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hFull : operatorSchmidtRank ctx = 4)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hAllDZ : ∀ l ∈ word, LetterDoubleZeroCollapsed x y l) :
    False := by
  rcases singleEdge_word_to_nonzero_fullSlice_of_doubleZeroCollapse ctx H hd hn hk K f hCompare
      x y hx hy he hSingle word hT hMem hAllDZ with hA | hB
  · have hPos : 0 < Module.finrank ℂ (fullSliceASpan ctx) := by
      by_contra h0; exact hA (Submodule.finrank_eq_zero.mp (by omega))
    obtain ⟨⟨M, hMmem⟩, hMne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPos
    exact ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceA ctx hFull hMmem (by simpa using hMne)
  · have hPos : 0 < Module.finrank ℂ (fullSliceBSpan ctx) := by
      by_contra h0; exact hB (Submodule.finrank_eq_zero.mp (by omega))
    obtain ⟨⟨M, hMmem⟩, hMne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPos
    exact ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceB_canon ctx hFull hMmem (by simpa using hMne)

/-- A `LocalLetter B` has no `{x, y}`-mixing isolated column if no `k ∉ {x, y}` maps simultaneously
to BOTH `x` and `y` (`siteBlock g x k ≠ 0 ∧ siteBlock g y k ≠ 0`). -/
def LetterNoMixedIsolatedCol (x y : Label B) : LocalLetter B → Prop
  | .siteA g => ∀ k : Label B, k ≠ x → k ≠ y → siteBlock g x k = 0 ∨ siteBlock g y k = 0
  | .siteB g => ∀ k : Label B, k ≠ x → k ≠ y → siteBlock g x k = 0 ∨ siteBlock g y k = 0

omit [Nonempty B] in
/-- Helper: if a unitary `SiteGate B` does NOT preserve `{x, y}`, then some isolated `k₀ ∉ {x, y}`
has `siteBlock g x k₀ ≠ 0 ∨ siteBlock g y k₀ ≠ 0`! -/
private theorem exists_isolated_col_hitting_xy_of_not_preserves {g : SiteGate B}
    (hgU : gᴴ * g = 1) (hgUr : g * gᴴ = 1) {x y : Label B} (hxy : x ≠ y)
    (hNotPres : ¬ LetterPreservesSet ({x, y} : Set (Label B)) (.siteA g)) :
    ∃ k₀ : Label B, k₀ ≠ x ∧ k₀ ≠ y ∧ (siteBlock g x k₀ ≠ 0 ∨ siteBlock g y k₀ ≠ 0) := by
  by_contra hAll
  push_neg at hAll
  -- If every `k ∉ {x, y}` has `siteBlock g x k = 0 ∧ siteBlock g y k = 0`, then `gᴴ` maps `{x, y}` into `{x, y}`,
  -- so by unitarity `g` preserves `{x, y}`, contradicting `hNotPres`!
  have hSumRow : ∑ p ∈ ({x, y} : Finset (Label B)), ∑ b : Qubit,
      ∑ k ∈ ({x, y} : Finset (Label B)), ∑ a : Qubit, Complex.normSq (g (b, p) (a, k)) = 4 := by
    have hEach : ∀ p ∈ ({x, y} : Finset (Label B)), ∀ b : Qubit,
        ∑ k ∈ ({x, y} : Finset (Label B)), ∑ a : Qubit, Complex.normSq (g (b, p) (a, k)) = 1 := by
      intro p hpF b
      have h1 := congrArg Complex.re (congrFun (congrFun hgUr (b, p)) (b, p))
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
        Complex.one_re, Complex.re_sum] at h1
      rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), Finset.sum_comm] at h1
      rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Label B)))] at h1
      · rw [← h1]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      · intro k _ hkNot
        have hkx : k ≠ x := fun h => hkNot (by simp [h])
        have hky : k ≠ y := fun h => hkNot (by simp [h])
        refine Finset.sum_eq_zero fun a _ => ?_
        have h0 : siteBlock g p k = 0 := by
          rcases Finset.mem_insert.mp hpF with rfl | hp2
          · exact (hAll k hkx hky).1
          · rw [Finset.mem_singleton.mp hp2]; exact (hAll k hkx hky).2
        have hE := congrFun (congrFun h0 b) a
        simp only [siteBlock, Matrix.zero_apply] at hE
        simp [hE]
    calc ∑ p ∈ ({x, y} : Finset (Label B)), ∑ b : Qubit,
            ∑ k ∈ ({x, y} : Finset (Label B)), ∑ a : Qubit, Complex.normSq (g (b, p) (a, k))
        = ∑ p ∈ ({x, y} : Finset (Label B)), ∑ _b : Qubit, (1 : ℝ) :=
            Finset.sum_congr rfl fun p hpF => Finset.sum_congr rfl fun b _ => hEach p hpF b
      _ = 4 := by simp [Finset.sum_pair hxy]; norm_num
  have hSumCol : ∑ k ∈ ({x, y} : Finset (Label B)), ∑ a : Qubit,
      ∑ p : Label B, ∑ b : Qubit, Complex.normSq (g (b, p) (a, k)) = 4 := by
    have hEach : ∀ k ∈ ({x, y} : Finset (Label B)), ∀ a : Qubit,
        ∑ p : Label B, ∑ b : Qubit, Complex.normSq (g (b, p) (a, k)) = 1 := by
      intro k _ a
      have h1 := congrArg Complex.re (congrFun (congrFun hgU (a, k)) (a, k))
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
        Complex.one_re, Complex.re_sum] at h1
      rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), Finset.sum_comm] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    calc ∑ k ∈ ({x, y} : Finset (Label B)), ∑ a : Qubit,
            ∑ p : Label B, ∑ b : Qubit, Complex.normSq (g (b, p) (a, k))
        = ∑ k ∈ ({x, y} : Finset (Label B)), ∑ _a : Qubit, (1 : ℝ) :=
            Finset.sum_congr rfl fun k hkF => Finset.sum_congr rfl fun a _ => hEach k hkF a
      _ = 4 := by simp [Finset.sum_pair hxy]; norm_num
  have hInEq : ∑ k ∈ ({x, y} : Finset (Label B)), ∑ a : Qubit,
      ∑ p ∈ ({x, y} : Finset (Label B)), ∑ b : Qubit, Complex.normSq (g (b, p) (a, k)) = 4 := by
    calc ∑ k ∈ ({x, y} : Finset (Label B)), ∑ a : Qubit,
            ∑ p ∈ ({x, y} : Finset (Label B)), ∑ b : Qubit, Complex.normSq (g (b, p) (a, k))
        = ∑ k ∈ ({x, y} : Finset (Label B)), ∑ p ∈ ({x, y} : Finset (Label B)),
            ∑ a : Qubit, ∑ b : Qubit, Complex.normSq (g (b, p) (a, k)) :=
            Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ p ∈ ({x, y} : Finset (Label B)), ∑ k ∈ ({x, y} : Finset (Label B)),
            ∑ a : Qubit, ∑ b : Qubit, Complex.normSq (g (b, p) (a, k)) := Finset.sum_comm
      _ = ∑ p ∈ ({x, y} : Finset (Label B)), ∑ k ∈ ({x, y} : Finset (Label B)),
            ∑ b : Qubit, ∑ a : Qubit, Complex.normSq (g (b, p) (a, k)) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ p ∈ ({x, y} : Finset (Label B)), ∑ b : Qubit,
            ∑ k ∈ ({x, y} : Finset (Label B)), ∑ a : Qubit, Complex.normSq (g (b, p) (a, k)) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = 4 := hSumRow
  have hOutZero : ∑ k ∈ ({x, y} : Finset (Label B)), ∑ a : Qubit,
      ∑ p ∈ Finset.univ \ ({x, y} : Finset (Label B)), ∑ b : Qubit,
        Complex.normSq (g (b, p) (a, k)) = 0 := by
    have hSplit : ∀ k : Label B, ∀ a : Qubit,
        (∑ p : Label B, ∑ b : Qubit, Complex.normSq (g (b, p) (a, k))) =
        (∑ p ∈ ({x, y} : Finset (Label B)), ∑ b : Qubit, Complex.normSq (g (b, p) (a, k))) +
        (∑ p ∈ Finset.univ \ ({x, y} : Finset (Label B)), ∑ b : Qubit,
          Complex.normSq (g (b, p) (a, k))) := fun k a =>
      (Finset.sum_sdiff (Finset.subset_univ ({x, y} : Finset (Label B)))).symm.trans (add_comm _ _)
    have hTot : ∑ k ∈ ({x, y} : Finset (Label B)), ∑ a : Qubit,
        ((∑ p ∈ ({x, y} : Finset (Label B)), ∑ b : Qubit, Complex.normSq (g (b, p) (a, k))) +
         (∑ p ∈ Finset.univ \ ({x, y} : Finset (Label B)), ∑ b : Qubit,
           Complex.normSq (g (b, p) (a, k)))) = 4 := by
      rw [← hSumCol]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => (hSplit k a).symm
    simp only [Finset.sum_add_distrib] at hTot
    linarith
  apply hNotPres
  intro k hkS p hpNot
  ext b a
  have hkF : k ∈ ({x, y} : Finset (Label B)) := by simpa using hkS
  have hpF : p ∈ Finset.univ \ ({x, y} : Finset (Label B)) := by
    simp [Finset.mem_sdiff, show p ∉ ({x, y} : Finset (Label B)) by simpa using hpNot]
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ =>
    Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun p' _ =>
      Finset.sum_nonneg fun b' _ => Complex.normSq_nonneg _).mp hOutZero k hkF
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun a' _ =>
    Finset.sum_nonneg fun p' _ => Finset.sum_nonneg fun b' _ =>
      Complex.normSq_nonneg _).mp h1 a (Finset.mem_univ a)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun p' _ =>
    Finset.sum_nonneg fun b' _ => Complex.normSq_nonneg _).mp h2 p hpF
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => Complex.normSq_nonneg _).mp h3 b
    (Finset.mem_univ b)
  simpa [siteBlock] using Complex.normSq_eq_zero.mp h4

/-- **UNIFIED ARBITRARY-WORD SINGLE-EDGE `r_op = 4` CLOSURE (`S9-WordClose-SingleEdge-r4`):**
ZERO `hBranch`, ZERO `hNe`, ZERO partner-gate assumptions, ZERO `HasFactoredColumn`!
Closes BOTH 100% of double-zero-collapsed words AND 100% of entangling-letter words whenever no
letter maps an isolated vertex `k ∉ {x, y}` into BOTH `x` and `y` simultaneously! -/
theorem singleEdge_r4_false_of_word_no_mixed_isolated_col
    (ctx : QuantumContext B) (H : BusMat B) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (x y : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (hSingle : ∀ a b : Label B, H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hFull : operatorSchmidtRank ctx = 4)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hNoMix : ∀ l ∈ word, LetterNoMixedIsolatedCol x y l) :
    False := by
  have hxy : x ≠ y := fun h => by have := congrArg Prod.fst h; rw [hx, hy] at this; exact zero_ne_one this
  by_cases hAllDZ : ∀ l ∈ word, LetterDoubleZeroCollapsed x y l
  · exact singleEdge_r4_false_of_word_doubleZeroCollapse ctx H hd hn hk K f hCompare
      x y hx hy he hSingle hFull word hT hMem hAllDZ
  · -- At least one letter `l₁ ∈ word` (or its adjoint!) is entangling on `{x, y}`!
    by_cases hBotA : siteASubgroupSpan ctx = ⊥
    · by_cases hBotB : siteBSubgroupSpan ctx = ⊥
      · -- At least one letter `l₂ ∈ word` does NOT preserve `{x, y}` (by `S6-WordPreserve`)!
        have hNotAllPres : ¬ ∀ l ∈ word, LetterPreservesSet ({x, y} : Set (Label B)) l := fun hAll =>
          singleEdge_false_of_all_letters_preserve_edge ctx H hd hn hk K f hCompare
            x y hx hy he word hT hAll
        push_neg at hNotAllPres hAllDZ
        obtain ⟨l₂, hl₂, hNotPres₂⟩ := hNotAllPres
        obtain ⟨l₁, hl₁, hNotDZ₁⟩ := hAllDZ
        -- Helper: from `l₂` not preserving `{x, y}` + `hNoMix` + `S9-IsoClique`, extract a MONOMIAL escape `k₀ ↦ x` or `y`!
        have hEscMon : ∀ (g : SiteGate B) (hgU : gᴴ * g = 1 ∧ g * gᴴ = 1)
            (hIsoCl : ∀ k : Label B, (∀ r : Label B, r ≠ k → H k r = 0) →
              ∀ p q : Label B, p ≠ q → H q p = 0 → siteBlock g p k = 0 ∨ siteBlock g q k = 0)
            (hNM : ∀ k : Label B, k ≠ x → k ≠ y → siteBlock g x k = 0 ∨ siteBlock g y k = 0)
            (hNP : ¬ LetterPreservesSet ({x, y} : Set (Label B)) (.siteA g)),
            ∃ k₀ : Label B, k₀ ≠ x ∧ k₀ ≠ y ∧
              ((siteBlock g x k₀ ≠ 0 ∧ ∀ r : Label B, r ≠ x → siteBlock g r k₀ = 0) ∨
               (siteBlock g y k₀ ≠ 0 ∧ ∀ r : Label B, r ≠ y → siteBlock g r k₀ = 0)) := by
          intro g hgU hIsoCl hNM hNP
          obtain ⟨k₀, hk0x, hk0y, hHit⟩ := exists_isolated_col_hitting_xy_of_not_preserves hgU.1 hgU.2 hxy hNP
          have hIsoK0 : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0 := by
            intro r _; by_contra hNe
            rcases hSingle k₀ r hNe with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
          refine ⟨k₀, hk0x, hk0y, ?_⟩
          rcases hHit with hxk0 | hyk0
          · left
            have hy0 : siteBlock g y k₀ = 0 := (hNM k₀ hk0x hk0y).resolve_left hxk0
            refine ⟨hxk0, fun r hrx => ?_⟩
            by_cases hry : r = y
            · rw [hry]; exact hy0
            · have hHrx : H r x = 0 := by
                by_contra hNe
                rcases hSingle r x hNe with ⟨_, hEq⟩ | ⟨hEq, _⟩
                · exact hxy hEq
                · exact hry hEq
              exact (hIsoCl k₀ hIsoK0 x r (Ne.symm hrx) hHrx).resolve_left hxk0
          · right
            have hx0 : siteBlock g x k₀ = 0 := (hNM k₀ hk0x hk0y).resolve_right hyk0
            refine ⟨hyk0, fun r hry => ?_⟩
            by_cases hrx : r = x
            · rw [hrx]; exact hx0
            · have hHry : H r y = 0 := by
                by_contra hNe
                rcases hSingle r y hNe with ⟨hEq, _⟩ | ⟨_, hEq⟩
                · exact hrx hEq
                · exact hxy hEq.symm
              exact (hIsoCl k₀ hIsoK0 y r (Ne.symm hry) hHry).resolve_left hyk0
        -- Extract an entangling gate `g_ent` (either on Site A or Site B) from `hNotDZ₁`:
        -- Note: `pairKraus g x y Z ≠ 0` gives `∃ Z, pairKraus g x y Z ≠ 0` AND symmetric `pairKraus g y x Zᴴ ≠ 0`!
        have hPairSym : ∀ (g : SiteGate B) (Z : QMat), pairKraus g x y Z ≠ 0 → pairKraus g y x Zᴴ ≠ 0 := by
          intro g Z hNe h0
          apply hNe
          have hEq : (pairKraus g y x Zᴴ)ᴴ = pairKraus g x y Z := by
            simp only [pairKraus, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          rw [← hEq, h0, Matrix.conjTranspose_zero]
        have hSingleSym : ∀ a b : Label B, H a b ≠ 0 → (a = y ∧ b = x) ∨ (a = x ∧ b = y) := fun a b h =>
          (hSingle a b h).symm
        have hH_yx : H y x ≠ 0 := by
          by_contra hHyx0
          have hIn := (single_nonEdge_mem_kernel_and_sectorPure ctx H hk hxy hHyx0).1
          have hAdjIn : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single y x (1 : ℂ)) := by
            have hEq : (Matrix.single x y (1 : ℂ))ᴴ = Matrix.single y x (1 : ℂ) := by
              ext a b
              by_cases h1 : y = a <;> by_cases h2 : x = b <;>
                simp [Matrix.conjTranspose_apply, h1, h2]
            rw [← hEq]
            refine ⟨fun j => ?_, fun c => ?_⟩
            · rw [trace_hermitian_mul_conjTranspose _ _
                (compressedEffect_isHermitian ctx.ω.matrix ctx.ω.positive.isHermitian ctx.T j),
                hIn.1 j, star_zero]
            · have hOpH : (orderProj (B := B) c).IsHermitian := by
                rw [Matrix.IsHermitian]; ext a b
                simp only [orderProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
                by_cases hab : a = b
                · subst hab; by_cases hc : a.1 = c <;> simp [hc]
                · simp [hab, Ne.symm hab]
              rw [trace_hermitian_mul_conjTranspose _ _ hOpH, hIn.2 c, star_zero]
          have hTr0 := ((hk _).mp hAdjIn).2
          have hTrEq : (H * Matrix.single y x (1 : ℂ)).trace = H x y := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
            rw [Finset.sum_eq_single x]
            · rw [Finset.sum_eq_single y]
              · simp
              · intro l _ hly; simp [Ne.symm hly]
              · simp
            · intro l _ hlx; exact Finset.sum_eq_zero fun m _ => by simp [Ne.symm hlx]
            · simp
          rw [hTrEq] at hTr0
          exact he hTr0
        -- Now handle the 4 cases `(l₁, l₂) ∈ {A, B} × {A, B}`!
        have hSolveA : ∀ (g_ent : SiteGate B) (hgE : localLiftA g_ent ∈ ctx.G) (Z : QMat)
            (hEnt : pairKraus g_ent x y Z ≠ 0), False := by
          intro g_ent hgE Z hEnt
          cases l₂ with
          | siteA g₂ =>
              have hg₂ : localLiftA g₂ ∈ ctx.G := hMem _ hl₂
              obtain ⟨k₀, hk0x, hk0y, hEsc⟩ := hEscMon g₂
                (siteGate_unitary_of_localLiftA_mem_G ctx hg₂)
                (isolatedRow_and_isolatedCol_clique_of_siteASubgroupSpan_eq_bot ctx H hk hBotA hg₂).2
                (hNoMix _ hl₂) hNotPres₂
              have hIsoK0 : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0 := by
                intro r _; by_contra hNe
                rcases hSingle k₀ r hNe with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
              rcases hEsc with ⟨_, hZ⟩ | ⟨_, hZ⟩
              · exact subgroup_monomial_escape_false_of_entangling_A ctx H hk hBotA hgE hg₂
                  hxy hEnt k₀ hIsoK0 hZ
              · exact subgroup_monomial_escape_false_of_entangling_A ctx H hk hBotA hgE hg₂
                  (Ne.symm hxy) (hPairSym g_ent Z hEnt) k₀ hIsoK0 hZ
          | siteB g₂ =>
              have hg₂ : localLiftB g₂ ∈ ctx.G := hMem _ hl₂
              obtain ⟨k₀, hk0x, hk0y, hEsc⟩ := hEscMon g₂
                (siteGate_unitary_of_localLiftB_mem_G ctx hg₂)
                (isolatedRow_and_isolatedCol_clique_of_siteBSubgroupSpan_eq_bot ctx H hk hBotB hg₂).2
                (hNoMix _ hl₂) hNotPres₂
              have hIsoK0 : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0 := by
                intro r _; by_contra hNe
                rcases hSingle k₀ r hNe with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
              by_cases hZeroB : ∀ W : QMat, pairKraus g₂ x y W = 0
              · rcases hEsc with ⟨hNe, hZ⟩ | ⟨hNe, hZ⟩
                · exact singleEdge_r4_false_of_entangling_and_monomial_escape_A ctx H hk
                    x y hxy he hSingle hFull g_ent g₂ hgE hg₂ hEnt hZeroB k₀ hk0x hk0y hNe hZ
                · exact singleEdge_r4_false_of_entangling_and_monomial_escape_A ctx H hk
                    y x (Ne.symm hxy) hH_yx hSingleSym hFull g_ent g₂ hgE hg₂
                    (hPairSym g_ent Z hEnt) (fun W => by
                      have hEq : (pairKraus g₂ x y Wᴴ)ᴴ = pairKraus g₂ y x W := by
                        simp only [pairKraus, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
                          Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
                      rw [← hEq, hZeroB Wᴴ, Matrix.conjTranspose_zero])
                    k₀ hk0y hk0x hNe hZ
              · -- `g₂` ITSELF is entangling on `{x, y}` AND escapes monomially → killed by `g₂² ∈ G_B`!
                push_neg at hZeroB
                obtain ⟨W, hEntB⟩ := hZeroB
                rcases hEsc with ⟨_, hZ⟩ | ⟨_, hZ⟩
                · exact subgroup_monomial_escape_false_of_entangling_B ctx H hk hBotB hg₂ hg₂
                    hxy hEntB k₀ hIsoK0 hZ
                · exact subgroup_monomial_escape_false_of_entangling_B ctx H hk hBotB hg₂ hg₂
                    (Ne.symm hxy) (hPairSym g₂ W hEntB) k₀ hIsoK0 hZ
        have hSolveB : ∀ (g_ent : SiteGate B) (hgE : localLiftB g_ent ∈ ctx.G) (Z : QMat)
            (hEnt : pairKraus g_ent x y Z ≠ 0), False := by
          intro g_ent hgE Z hEnt
          cases l₂ with
          | siteB g₂ =>
              have hg₂ : localLiftB g₂ ∈ ctx.G := hMem _ hl₂
              obtain ⟨k₀, hk0x, hk0y, hEsc⟩ := hEscMon g₂
                (siteGate_unitary_of_localLiftB_mem_G ctx hg₂)
                (isolatedRow_and_isolatedCol_clique_of_siteBSubgroupSpan_eq_bot ctx H hk hBotB hg₂).2
                (hNoMix _ hl₂) hNotPres₂
              have hIsoK0 : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0 := by
                intro r _; by_contra hNe
                rcases hSingle k₀ r hNe with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
              rcases hEsc with ⟨_, hZ⟩ | ⟨_, hZ⟩
              · exact subgroup_monomial_escape_false_of_entangling_B ctx H hk hBotB hgE hg₂
                  hxy hEnt k₀ hIsoK0 hZ
              · exact subgroup_monomial_escape_false_of_entangling_B ctx H hk hBotB hgE hg₂
                  (Ne.symm hxy) (hPairSym g_ent Z hEnt) k₀ hIsoK0 hZ
          | siteA g₂ =>
              have hg₂ : localLiftA g₂ ∈ ctx.G := hMem _ hl₂
              obtain ⟨k₀, hk0x, hk0y, hEsc⟩ := hEscMon g₂
                (siteGate_unitary_of_localLiftA_mem_G ctx hg₂)
                (isolatedRow_and_isolatedCol_clique_of_siteASubgroupSpan_eq_bot ctx H hk hBotA hg₂).2
                (hNoMix _ hl₂) hNotPres₂
              have hIsoK0 : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0 := by
                intro r _; by_contra hNe
                rcases hSingle k₀ r hNe with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
              by_cases hZeroA : ∀ W : QMat, pairKraus g₂ x y W = 0
              · rcases hEsc with ⟨hNe, hZ⟩ | ⟨hNe, hZ⟩
                · exact singleEdge_r4_false_of_entangling_and_monomial_escape_B ctx H hk
                    x y hxy he hSingle hFull g₂ g_ent hg₂ hgE hEnt hZeroA k₀ hk0x hk0y hNe hZ
                · exact singleEdge_r4_false_of_entangling_and_monomial_escape_B ctx H hk
                    y x (Ne.symm hxy) hH_yx hSingleSym hFull g₂ g_ent hg₂ hgE
                    (hPairSym g_ent Z hEnt) (fun W => by
                      have hEq : (pairKraus g₂ x y Wᴴ)ᴴ = pairKraus g₂ y x W := by
                        simp only [pairKraus, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
                          Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
                      rw [← hEq, hZeroA Wᴴ, Matrix.conjTranspose_zero])
                    k₀ hk0y hk0x hNe hZ
              · push_neg at hZeroA
                obtain ⟨W, hEntA⟩ := hZeroA
                rcases hEsc with ⟨_, hZ⟩ | ⟨_, hZ⟩
                · exact subgroup_monomial_escape_false_of_entangling_A ctx H hk hBotA hg₂ hg₂
                    hxy hEntA k₀ hIsoK0 hZ
                · exact subgroup_monomial_escape_false_of_entangling_A ctx H hk hBotA hg₂ hg₂
                    (Ne.symm hxy) (hPairSym g₂ W hEntA) k₀ hIsoK0 hZ
        cases l₁ with
        | siteA g₁ =>
            simp only [LetterDoubleZeroCollapsed, not_and_or, not_forall] at hNotDZ₁
            rcases hNotDZ₁ with ⟨Z, hEnt⟩ | ⟨Z, hEnt⟩
            · exact hSolveA g₁ (hMem _ hl₁) Z hEnt
            · exact hSolveA g₁ᴴ (localLiftA_adj_mem_G ctx g₁ (hMem _ hl₁)) Z hEnt
        | siteB g₁ =>
            simp only [LetterDoubleZeroCollapsed, not_and_or, not_forall] at hNotDZ₁
            rcases hNotDZ₁ with ⟨Z, hEnt⟩ | ⟨Z, hEnt⟩
            · exact hSolveB g₁ (hMem _ hl₁) Z hEnt
            · exact hSolveB g₁ᴴ (localLiftB_adj_mem_G ctx g₁ (hMem _ hl₁)) Z hEnt
      · have hPos : 0 < Module.finrank ℂ (siteBSubgroupSpan ctx) := by
          by_contra h0; exact hBotB (Submodule.finrank_eq_zero.mp (by omega))
        obtain ⟨⟨N, hNmem⟩, hNne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPos
        exact ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceB_canon ctx hFull
          (siteBSubgroupSpan_le_fullSliceBSpan ctx hNmem) (by simpa using hNne)
    · have hPos : 0 < Module.finrank ℂ (siteASubgroupSpan ctx) := by
        by_contra h0; exact hBotA (Submodule.finrank_eq_zero.mp (by omega))
      obtain ⟨⟨N, hNmem⟩, hNne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPos
      exact ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceA ctx hFull
        (siteASubgroupSpan_le_fullSliceASpan ctx hNmem) (by simpa using hNne)

end ArbitraryWordSingleEdge

/-! ## Section 3: Multi-Edge Tight `2 * α(C) = |C|` Independent-Set Swap Obstruction (`S8-MultiEdge-TightSwap`, Closing `P_4`, `P_6`, `P_{2k}`!) -/

section MultiEdgeTightSwap

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [DecidableEq B] [Nonempty B] in
/-- Finite-dimensional orthogonal-complement uniqueness: inside `W : Submodule ℂ (Label B → ℂ)`,
if `V₁, V₂, R ≤ W`, `V₁ ⊥ R`, `V₂ ⊥ R`, and `finrank W ≤ finrank V₁ + finrank R` and
`finrank W ≤ finrank V₂ + finrank R`, then `V₁ = V₂`! -/
private theorem orthog_complement_eq_of_finrank_sum_ge
    (W V₁ V₂ R : Submodule ℂ (Label B → ℂ))
    (hV1W : V₁ ≤ W) (hV2W : V₂ ≤ W) (hRW : R ≤ W)
    (hOrth1 : ∀ a ∈ V₁, ∀ b ∈ R, ∑ p : Label B, star (a p) * b p = 0)
    (hOrth2 : ∀ a ∈ V₂, ∀ b ∈ R, ∑ p : Label B, star (a p) * b p = 0)
    (hDim1 : Module.finrank ℂ W ≤ Module.finrank ℂ V₁ + Module.finrank ℂ R)
    (hDim2 : Module.finrank ℂ W ≤ Module.finrank ℂ V₂ + Module.finrank ℂ R) :
    V₁ = V₂ := by
  have hDisj : ∀ V : Submodule ℂ (Label B → ℂ),
      (∀ a ∈ V, ∀ b ∈ R, ∑ p : Label B, star (a p) * b p = 0) → Disjoint V R := by
    intro V hO
    rw [Submodule.disjoint_def]
    intro x hxV hxR
    have h0 := hO x hxV x hxR
    have hRe := congrArg Complex.re h0
    simp only [Complex.zero_re, Complex.re_sum] at hRe
    have hNorm : ∑ p : Label B, Complex.normSq (x p) = 0 := by
      rw [← hRe]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    ext p
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => Complex.normSq_nonneg _).mp hNorm p (Finset.mem_univ p))
  -- Direct proof via `W = V₁ ⊔ R = V₂ ⊔ R`!
  have hSup1 : V₁ ⊔ R = W := by
    apply Submodule.eq_of_le_of_finrank_eq (sup_le hV1W hRW)
    have hMod := Submodule.finrank_sup_add_finrank_inf_eq V₁ R
    have hInf0 : Module.finrank ℂ (V₁ ⊓ R : Submodule ℂ (Label B → ℂ)) = 0 := by
      rw [(hDisj V₁ hOrth1).eq_bot, finrank_bot]
    have hLe := Submodule.finrank_mono (sup_le hV1W hRW)
    omega
  have hSup2 : V₂ ⊔ R = W := by
    apply Submodule.eq_of_le_of_finrank_eq (sup_le hV2W hRW)
    have hMod := Submodule.finrank_sup_add_finrank_inf_eq V₂ R
    have hInf0 : Module.finrank ℂ (V₂ ⊓ R : Submodule ℂ (Label B → ℂ)) = 0 := by
      rw [(hDisj V₂ hOrth2).eq_bot, finrank_bot]
    have hLe := Submodule.finrank_mono (sup_le hV2W hRW)
    omega
  have hLe12 : V₁ ≤ V₂ := by
    intro v₁ hv₁
    have hvW : v₁ ∈ V₂ ⊔ R := hSup2.symm ▸ hV1W hv₁
    obtain ⟨v₂, hv₂, r, hr, hEq⟩ := Submodule.mem_sup.mp hvW
    have hr0 : r = 0 := by
      have h0 : ∑ p : Label B, star (r p) * r p = 0 := by
        have hA := hOrth1 v₁ hv₁ r hr
        have hB := hOrth2 v₂ hv₂ r hr
        rw [← hEq] at hA
        have hSub : (∑ p : Label B, star ((v₂ + r) p) * r p) - (∑ p : Label B, star (v₂ p) * r p) =
            ∑ p : Label B, star (r p) * r p := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ => by simp [Pi.add_apply, add_mul]
        rw [← hSub, hA, hB, sub_zero]
      have hRe := congrArg Complex.re h0
      simp only [Complex.zero_re, Complex.re_sum] at hRe
      have hNorm : ∑ p : Label B, Complex.normSq (r p) = 0 := by
        rw [← hRe]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      ext p
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => Complex.normSq_nonneg _).mp hNorm p (Finset.mem_univ p))
    rw [hr0, add_zero] at hEq
    exact hEq ▸ hv₂
  have hLe21 : V₂ ≤ V₁ := by
    intro v₂ hv₂
    have hvW : v₂ ∈ V₁ ⊔ R := hSup1.symm ▸ hV2W hv₂
    obtain ⟨v₁, hv₁, r, hr, hEq⟩ := Submodule.mem_sup.mp hvW
    have hr0 : r = 0 := by
      have h0 : ∑ p : Label B, star (r p) * r p = 0 := by
        have hA := hOrth2 v₂ hv₂ r hr
        have hB := hOrth1 v₁ hv₁ r hr
        rw [← hEq] at hA
        have hSub : (∑ p : Label B, star ((v₁ + r) p) * r p) - (∑ p : Label B, star (v₁ p) * r p) =
            ∑ p : Label B, star (r p) * r p := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ => by simp [Pi.add_apply, add_mul]
        rw [← hSub, hA, hB, sub_zero]
      have hRe := congrArg Complex.re h0
      simp only [Complex.zero_re, Complex.re_sum] at hRe
      have hNorm : ∑ p : Label B, Complex.normSq (r p) = 0 := by
        rw [← hRe]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      ext p
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => Complex.normSq_nonneg _).mp hNorm p (Finset.mem_univ p))
    rw [hr0, add_zero] at hEq
    exact hEq ▸ hv₁
  exact le_antisymm hLe12 hLe21

/-- **MULTI-EDGE TIGHT `2 * α(C) = |C|` INDEPENDENT-SET SWAP OBSTRUCTION (`S8-MultiEdge-TightSwap-A`, Arbitrary `r_op`!):**
Directly extends Module #171's strict `2 * I.card > C.card` bound to tight `C.card = 2 * k` components
(closing `P_4`, `P_6`, `P_{2k}`, etc., directly addressing Codex's Round-6 `P_4` observation!):
if `I₁, I₂, I₃ ⊆ C` are three independent sets of non-isolated vertices with `C.card ≤ 2 * I_r.card`
satisfying `I₁.erase u = I₂.erase v`, `I₂.erase w = I₃.erase z`, `v ∈ I₂, w ∈ I₂, v ≠ w`, `u ≠ z`, `H u z ≠ 0`,
then under `siteASubgroupSpan ctx = ⊥`, NO `g ∈ G_A` can have `pairKraus g x₀ y₀ Z ≠ 0` (`∀ x₀ ≠ y₀`)! -/
theorem multiEdge_siteASubgroupSpan_eq_bot_tightIndependentSetSwap_false
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteASubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x₀ y₀ : Label B} (hxy : x₀ ≠ y₀) {Z : QMat} (hNz : pairKraus g x₀ y₀ Z ≠ 0)
    (C I₁ I₂ I₃ : Finset (Label B))
    (hI1C : I₁ ⊆ C) (hI2C : I₂ ⊆ C) (hI3C : I₃ ⊆ C)
    (hDisc : ∀ i ∈ C, ∀ j ∉ C, H i j = 0)
    (hInd1 : ∀ a ∈ I₁, ∀ b ∈ I₁, a ≠ b → H a b = 0)
    (hInd2 : ∀ a ∈ I₂, ∀ b ∈ I₂, a ≠ b → H a b = 0)
    (hInd3 : ∀ a ∈ I₃, ∀ b ∈ I₃, a ≠ b → H a b = 0)
    (hNonIso1 : ∀ a ∈ I₁, ∃ b : Label B, a ≠ b ∧ H a b ≠ 0)
    (hNonIso2 : ∀ a ∈ I₂, ∃ b : Label B, a ≠ b ∧ H a b ≠ 0)
    (hNonIso3 : ∀ a ∈ I₃, ∃ b : Label B, a ≠ b ∧ H a b ≠ 0)
    (hTight1 : C.card ≤ 2 * I₁.card) (hTight2 : C.card ≤ 2 * I₂.card) (hTight3 : C.card ≤ 2 * I₃.card)
    (u v w z : Label B) (hu1 : u ∈ I₁) (hv2 : v ∈ I₂) (hw2 : w ∈ I₂) (hz3 : z ∈ I₃)
    (hSwap12 : I₁.erase u = I₂.erase v) (hSwap23 : I₂.erase w = I₃.erase z)
    (hvw : v ≠ w) (huz : u ≠ z) (hHuz : H u z ≠ 0) :
    False := by
  have hgU : gᴴ * g = 1 := (siteGate_unitary_of_localLiftA_mem_G ctx hg).1
  let W : Submodule ℂ (Label B → ℂ) := ⨆ a ∈ C, colSpace g a
  have hSat : Module.finrank ℂ W = C.card :=
    multiEdge_siteASubgroupSpan_eq_bot_component_finrank_eq ctx H hk hBot hg C hDisc
  -- Helper: on any tight independent set `I ⊆ C` with `a ∈ I`, `finrank W ≤ finrank (colSpace g a) + finrank (⨆ r ∈ I.erase a, colSpace g r)`
  -- AND `colSpace g a ⊥ (⨆ r ∈ I.erase a, colSpace g r)`!
  have hTightSplit : ∀ (I : Finset (Label B)), I ⊆ C →
      (∀ a ∈ I, ∀ b ∈ I, a ≠ b → H a b = 0) →
      (∀ a ∈ I, ∃ b : Label B, a ≠ b ∧ H a b ≠ 0) →
      C.card ≤ 2 * I.card →
      ∀ a ∈ I,
        colSpace g a ≤ W ∧
        (⨆ r ∈ I.erase a, colSpace g r : Submodule ℂ (Label B → ℂ)) ≤ W ∧
        (∀ x ∈ colSpace g a, ∀ y ∈ (⨆ r ∈ I.erase a, colSpace g r : Submodule ℂ (Label B → ℂ)),
          ∑ p : Label B, star (x p) * y p = 0) ∧
        Module.finrank ℂ W ≤
          Module.finrank ℂ (colSpace g a) +
          Module.finrank ℂ (⨆ r ∈ I.erase a, colSpace g r : Submodule ℂ (Label B → ℂ)) := by
    intro I hIC hInd hNI hTight a haI
    have hEachGe2 : ∀ q ∈ I, 2 ≤ Module.finrank ℂ (colSpace g q) := by
      intro q hq
      obtain ⟨b, hqb, hHqb⟩ := hNI q hq
      have hProp := siteASubgroupSpan_eq_bot_implies_edge_proportional ctx H hk hBot hg hqb hxy Z
      have hPairNe : pairKraus g q b Z ≠ 0 := by
        intro h0; rw [h0, smul_zero] at hProp
        exact hNz ((smul_eq_zero.mp hProp.symm).resolve_left hHqb)
      exact (two_le_finrank_colSpace_of_pairKraus_ne_zero hgU hqb hPairNe).1
    have hOrthPair : ∀ p₁ p₂ : Label B, p₁ ∈ I → p₂ ∈ I → p₁ ≠ p₂ →
        ∀ x ∈ colSpace g p₁, ∀ y ∈ colSpace g p₂, ∑ p : Label B, star (x p) * y p = 0 := by
      intro p₁ p₂ hp1 hp2 hne x hx y hy
      have hX := (single_nonEdge_mem_kernel_and_sectorPure ctx H hk (Ne.symm hne) (hInd p₁ hp1 p₂ hp2 hne)).1
      exact siteASubgroupSpan_eq_bot_implies_colVec_orthog ctx hBot hg hX hx hy
    -- Orthogonality of `colSpace g a` to `⨆ r ∈ I.erase a, colSpace g r`:
    have hOrthA : ∀ x ∈ colSpace g a,
        ∀ y ∈ (⨆ r ∈ I.erase a, colSpace g r : Submodule ℂ (Label B → ℂ)),
        ∑ p : Label B, star (x p) * y p = 0 := by
      intro x hx y hy
      let L : (Label B → ℂ) →ₗ[ℂ] ℂ :=
        { toFun := fun q => ∑ p : Label B, star (x p) * q p
          map_add' := fun q₁ q₂ => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c q => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by ring }
      have hLe : (⨆ r ∈ I.erase a, colSpace g r : Submodule ℂ (Label B → ℂ)) ≤ LinearMap.ker L :=
        iSup₂_le fun r hr => fun q hq =>
          hOrthPair a r haI (Finset.mem_of_mem_erase hr) (Ne.symm (Finset.ne_of_mem_erase hr)) x hx q hq
      exact hLe hy
    -- Lower bound on `finrank (⨆ r ∈ I.erase a, colSpace g r)` via pairwise orthogonality!
    let R : Submodule ℂ (Label B → ℂ) := ⨆ r ∈ I.erase a, colSpace g r
    have hSubR : ∀ r : {r : Label B // r ∈ I.erase a}, colSpace g r.1 ≤ R :=
      fun r => le_iSup₂ (f := fun t (_ : t ∈ I.erase a) => colSpace g t) r.1 r.2
    have hOrthR : ∀ r₁ r₂ : {r : Label B // r ∈ I.erase a}, r₁ ≠ r₂ →
        ∀ x ∈ colSpace g r₁.1, ∀ y ∈ colSpace g r₂.1, ∑ p : Label B, star (x p) * y p = 0 :=
      fun r₁ r₂ hne => hOrthPair r₁.1 r₂.1 (Finset.mem_of_mem_erase r₁.2)
        (Finset.mem_of_mem_erase r₂.2) (fun h => hne (Subtype.ext h))
    have hSumR := sum_finrank_le_finrank_of_pairwise_orthog_sub R
      (fun r : {r : Label B // r ∈ I.erase a} => colSpace g r.1) hSubR hOrthR
    have hLowR : 2 * (I.erase a).card ≤ Module.finrank ℂ R := by
      have h1 : 2 * (I.erase a).card ≤ ∑ r : {r : Label B // r ∈ I.erase a}, Module.finrank ℂ (colSpace g r.1) := by
        calc 2 * (I.erase a).card = ∑ _r : {r : Label B // r ∈ I.erase a}, 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
          _ ≤ ∑ r : {r : Label B // r ∈ I.erase a}, Module.finrank ℂ (colSpace g r.1) :=
                Finset.sum_le_sum fun r _ => hEachGe2 r.1 (Finset.mem_of_mem_erase r.2)
      exact le_trans h1 hSumR
    have hCardErase : (I.erase a).card + 1 = I.card := Finset.card_erase_add_one haI
    have hGe2a := hEachGe2 a haI
    refine ⟨le_iSup₂ (f := fun t (_ : t ∈ C) => colSpace g t) a (hIC haI),
            iSup₂_le fun r hr => le_iSup₂ (f := fun t (_ : t ∈ C) => colSpace g t) r
              (hIC (Finset.mem_of_mem_erase hr)),
            hOrthA, ?_⟩
    rw [hSat]
    have hFin : Module.finrank ℂ R = Module.finrank ℂ (⨆ r ∈ I.erase a, colSpace g r : Submodule ℂ (Label B → ℂ)) := rfl
    omega
  -- Apply `orthog_complement_eq_of_finrank_sum_ge` to `(I₁, I₂)` and `(I₂, I₃)`!
  obtain ⟨huW, hR12W, hOrthU, hDimU⟩ := hTightSplit I₁ hI1C hInd1 hNonIso1 hTight1 u hu1
  obtain ⟨hvW, hR12W', hOrthV, hDimV⟩ := hTightSplit I₂ hI2C hInd2 hNonIso2 hTight2 v hv2
  obtain ⟨hwW, hR23W, hOrthW, hDimW⟩ := hTightSplit I₂ hI2C hInd2 hNonIso2 hTight2 w hw2
  obtain ⟨hzW, hR23W', hOrthZ, hDimZ⟩ := hTightSplit I₃ hI3C hInd3 hNonIso3 hTight3 z hz3
  rw [hSwap12] at hR12W hOrthU hDimU
  rw [hSwap23] at hR23W hOrthW hDimW
  have hUV : colSpace g u = colSpace g v :=
    orthog_complement_eq_of_finrank_sum_ge W (colSpace g u) (colSpace g v)
      (⨆ r ∈ I₂.erase v, colSpace g r : Submodule ℂ (Label B → ℂ))
      huW hvW hR12W' hOrthU hOrthV hDimU hDimV
  have hWZ : colSpace g w = colSpace g z :=
    orthog_complement_eq_of_finrank_sum_ge W (colSpace g w) (colSpace g z)
      (⨆ r ∈ I₃.erase z, colSpace g r : Submodule ℂ (Label B → ℂ))
      hwW hzW hR23W' hOrthW hOrthZ hDimW hDimZ
  -- Since `v, w ∈ I₂` with `v ≠ w`, `colSpace g v ⊥ colSpace g w`, hence `colSpace g u ⊥ colSpace g z`!
  have hOrthUZ : ∀ a ∈ colSpace g u, ∀ b ∈ colSpace g z, ∑ p : Label B, star (a p) * b p = 0 := by
    intro a ha b hb
    rw [hUV] at ha
    rw [← hWZ] at hb
    have hX := (single_nonEdge_mem_kernel_and_sectorPure ctx H hk (Ne.symm hvw) (hInd2 v hv2 w hw2 hvw)).1
    exact siteASubgroupSpan_eq_bot_implies_colVec_orthog ctx hBot hg hX ha hb
  -- Therefore `pairKraus g u z Z = 0`, contradicting edge proportionality (`H u z ≠ 0` & `pairKraus g x₀ y₀ Z ≠ 0`)!
  have hPairUZ0 : pairKraus g u z Z = 0 := by
    ext r c
    simp only [pairKraus, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply]
    -- `∑ p, ∑ a, ∑ b, star (siteBlock g p u a r) * Z a b * siteBlock g p z b c`
    have hRe : ∑ p : Label B, ∑ b : Qubit,
        (∑ a : Qubit, star (siteBlock g p u a r) * Z a b) * siteBlock g p z b c =
        ∑ b : Qubit, ∑ a : Qubit, Z a b *
          (∑ p : Label B, star (siteBlock g p u a r) * siteBlock g p z b c) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => by ring
    rw [hRe]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => ?_
    have h0 := hOrthUZ (fun p => siteBlock g p u a r) (Submodule.subset_span ⟨(a, r), rfl⟩)
      (fun p => siteBlock g p z b c) (Submodule.subset_span ⟨(b, c), rfl⟩)
    rw [h0, mul_zero]
  have hProp := siteASubgroupSpan_eq_bot_implies_edge_proportional ctx H hk hBot hg huz hxy Z
  rw [hPairUZ0, smul_zero] at hProp
  exact hNz ((smul_eq_zero.mp hProp.symm).resolve_left hHuz)

/-- **MULTI-EDGE TIGHT `2 * α(C) = |C|` INDEPENDENT-SET SWAP OBSTRUCTION (`S8-MultiEdge-TightSwap-B`, Exact Site-B Mirror):** -/
theorem multiEdge_siteBSubgroupSpan_eq_bot_tightIndependentSetSwap_false
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteBSubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {x₀ y₀ : Label B} (hxy : x₀ ≠ y₀) {Z : QMat} (hNz : pairKraus g x₀ y₀ Z ≠ 0)
    (C I₁ I₂ I₃ : Finset (Label B))
    (hI1C : I₁ ⊆ C) (hI2C : I₂ ⊆ C) (hI3C : I₃ ⊆ C)
    (hDisc : ∀ i ∈ C, ∀ j ∉ C, H i j = 0)
    (hInd1 : ∀ a ∈ I₁, ∀ b ∈ I₁, a ≠ b → H a b = 0)
    (hInd2 : ∀ a ∈ I₂, ∀ b ∈ I₂, a ≠ b → H a b = 0)
    (hInd3 : ∀ a ∈ I₃, ∀ b ∈ I₃, a ≠ b → H a b = 0)
    (hNonIso1 : ∀ a ∈ I₁, ∃ b : Label B, a ≠ b ∧ H a b ≠ 0)
    (hNonIso2 : ∀ a ∈ I₂, ∃ b : Label B, a ≠ b ∧ H a b ≠ 0)
    (hNonIso3 : ∀ a ∈ I₃, ∃ b : Label B, a ≠ b ∧ H a b ≠ 0)
    (hTight1 : C.card ≤ 2 * I₁.card) (hTight2 : C.card ≤ 2 * I₂.card) (hTight3 : C.card ≤ 2 * I₃.card)
    (u v w z : Label B) (hu1 : u ∈ I₁) (hv2 : v ∈ I₂) (hw2 : w ∈ I₂) (hz3 : z ∈ I₃)
    (hSwap12 : I₁.erase u = I₂.erase v) (hSwap23 : I₂.erase w = I₃.erase z)
    (hvw : v ≠ w) (huz : u ≠ z) (hHuz : H u z ≠ 0) :
    False := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact multiEdge_siteASubgroupSpan_eq_bot_tightIndependentSetSwap_false ctx.swap H hkSw
    hBot ((localLiftA_mem_G_swap_iff ctx g).mpr hg) hxy hNz C I₁ I₂ I₃
    hI1C hI2C hI3C hDisc hInd1 hInd2 hInd3 hNonIso1 hNonIso2 hNonIso3
    hTight1 hTight2 hTight3 u v w z hu1 hv2 hw2 hz3 hSwap12 hSwap23 hvw huz hHuz

/-- **MULTI-EDGE `r_op = 4` TIGHT INDEPENDENT-SET SWAP + ENTANGLING CLOSURE (`S8-MultiEdge-TightSwap-r4-A`):**
ZERO `hZeroB`, ZERO `hNe`, ZERO `HasFactoredColumn`, ZERO `hBranch`! -/
theorem multiEdge_r4_false_of_tightIndependentSetSwap_and_entangling_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (g_A : SiteGate B) (hgA : localLiftA g_A ∈ ctx.G)
    {x₀ y₀ : Label B} (hxy : x₀ ≠ y₀) {Z : QMat} (hEntA : pairKraus g_A x₀ y₀ Z ≠ 0)
    (C I₁ I₂ I₃ : Finset (Label B))
    (hI1C : I₁ ⊆ C) (hI2C : I₂ ⊆ C) (hI3C : I₃ ⊆ C)
    (hDisc : ∀ i ∈ C, ∀ j ∉ C, H i j = 0)
    (hInd1 : ∀ a ∈ I₁, ∀ b ∈ I₁, a ≠ b → H a b = 0)
    (hInd2 : ∀ a ∈ I₂, ∀ b ∈ I₂, a ≠ b → H a b = 0)
    (hInd3 : ∀ a ∈ I₃, ∀ b ∈ I₃, a ≠ b → H a b = 0)
    (hNonIso1 : ∀ a ∈ I₁, ∃ b : Label B, a ≠ b ∧ H a b ≠ 0)
    (hNonIso2 : ∀ a ∈ I₂, ∃ b : Label B, a ≠ b ∧ H a b ≠ 0)
    (hNonIso3 : ∀ a ∈ I₃, ∃ b : Label B, a ≠ b ∧ H a b ≠ 0)
    (hTight1 : C.card ≤ 2 * I₁.card) (hTight2 : C.card ≤ 2 * I₂.card) (hTight3 : C.card ≤ 2 * I₃.card)
    (u v w z : Label B) (hu1 : u ∈ I₁) (hv2 : v ∈ I₂) (hw2 : w ∈ I₂) (hz3 : z ∈ I₃)
    (hSwap12 : I₁.erase u = I₂.erase v) (hSwap23 : I₂.erase w = I₃.erase z)
    (hvw : v ≠ w) (huz : u ≠ z) (hHuz : H u z ≠ 0) :
    False := by
  by_cases hBotA : siteASubgroupSpan ctx = ⊥
  · exact multiEdge_siteASubgroupSpan_eq_bot_tightIndependentSetSwap_false ctx H hk hBotA hgA
      hxy hEntA C I₁ I₂ I₃ hI1C hI2C hI3C hDisc hInd1 hInd2 hInd3 hNonIso1 hNonIso2 hNonIso3
      hTight1 hTight2 hTight3 u v w z hu1 hv2 hw2 hz3 hSwap12 hSwap23 hvw huz hHuz
  · have hPos : 0 < Module.finrank ℂ (siteASubgroupSpan ctx) := by
      by_contra h0; exact hBotA (Submodule.finrank_eq_zero.mp (by omega))
    obtain ⟨⟨N, hNmem⟩, hNne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPos
    exact ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceA ctx hFull
      (siteASubgroupSpan_le_fullSliceASpan ctx hNmem) (by simpa using hNne)

/-- **MULTI-EDGE `r_op = 4` TIGHT INDEPENDENT-SET SWAP + ENTANGLING CLOSURE (`S8-MultiEdge-TightSwap-r4-B`, Exact Site-B Mirror):** -/
theorem multiEdge_r4_false_of_tightIndependentSetSwap_and_entangling_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (g_B : SiteGate B) (hgB : localLiftB g_B ∈ ctx.G)
    {x₀ y₀ : Label B} (hxy : x₀ ≠ y₀) {Z : QMat} (hEntB : pairKraus g_B x₀ y₀ Z ≠ 0)
    (C I₁ I₂ I₃ : Finset (Label B))
    (hI1C : I₁ ⊆ C) (hI2C : I₂ ⊆ C) (hI3C : I₃ ⊆ C)
    (hDisc : ∀ i ∈ C, ∀ j ∉ C, H i j = 0)
    (hInd1 : ∀ a ∈ I₁, ∀ b ∈ I₁, a ≠ b → H a b = 0)
    (hInd2 : ∀ a ∈ I₂, ∀ b ∈ I₂, a ≠ b → H a b = 0)
    (hInd3 : ∀ a ∈ I₃, ∀ b ∈ I₃, a ≠ b → H a b = 0)
    (hNonIso1 : ∀ a ∈ I₁, ∃ b : Label B, a ≠ b ∧ H a b ≠ 0)
    (hNonIso2 : ∀ a ∈ I₂, ∃ b : Label B, a ≠ b ∧ H a b ≠ 0)
    (hNonIso3 : ∀ a ∈ I₃, ∃ b : Label B, a ≠ b ∧ H a b ≠ 0)
    (hTight1 : C.card ≤ 2 * I₁.card) (hTight2 : C.card ≤ 2 * I₂.card) (hTight3 : C.card ≤ 2 * I₃.card)
    (u v w z : Label B) (hu1 : u ∈ I₁) (hv2 : v ∈ I₂) (hw2 : w ∈ I₂) (hz3 : z ∈ I₃)
    (hSwap12 : I₁.erase u = I₂.erase v) (hSwap23 : I₂.erase w = I₃.erase z)
    (hvw : v ≠ w) (huz : u ≠ z) (hHuz : H u z ≠ 0) :
    False := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact multiEdge_r4_false_of_tightIndependentSetSwap_and_entangling_A ctx.swap H hkSw
    (by rw [operatorSchmidtRank_swap_eq, hFull]) g_B
    ((localLiftA_mem_G_swap_iff ctx g_B).mpr hgB) hxy hEntB C I₁ I₂ I₃
    hI1C hI2C hI3C hDisc hInd1 hInd2 hInd3 hNonIso1 hNonIso2 hNonIso3
    hTight1 hTight2 hTight3 u v w z hu1 hv2 hw2 hz3 hSwap12 hSwap23 hvw huz hHuz

/-- **CONCRETE `P_4` 4-VERTEX PATH `r_op = 4` CLOSURE (`S8-MultiEdge-P4-r4-A`, Addressing Codex's Round-6 `P_4` Catch!):**
On ANY `H`-disconnected 4-vertex path component `C = {v₀, v₁, v₂, v₃}` (`v₀ - v₁ - v₂ - v₃`,
where `|C| = 4 = 2 * α(P_4)` fails strict `2 * α > |C|`), if `operatorSchmidtRank ctx = 4` and ANY
`g_A ∈ G_A` is entangling on ANY pair `x₀ ≠ y₀`, then **`False` UNCONDITIONALLY**! -/
theorem multiEdge_r4_false_of_P4_and_entangling_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (g_A : SiteGate B) (hgA : localLiftA g_A ∈ ctx.G)
    {x₀ y₀ : Label B} (hxy : x₀ ≠ y₀) {Z : QMat} (hEntA : pairKraus g_A x₀ y₀ Z ≠ 0)
    (v₀ v₁ v₂ v₃ : Label B)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hDisc : ∀ i ∈ ({v₀, v₁, v₂, v₃} : Finset (Label B)),
      ∀ j ∉ ({v₀, v₁, v₂, v₃} : Finset (Label B)), H i j = 0)
    (hE01 : H v₀ v₁ ≠ 0) (hE21 : H v₂ v₁ ≠ 0) (hE12 : H v₁ v₂ ≠ 0) (hE32 : H v₃ v₂ ≠ 0)
    (hN02 : H v₀ v₂ = 0) (hN20 : H v₂ v₀ = 0)
    (hN03 : H v₀ v₃ = 0) (hN30 : H v₃ v₀ = 0)
    (hN13 : H v₁ v₃ = 0) (hN31 : H v₃ v₁ = 0) :
    False := by
  let C : Finset (Label B) := {v₀, v₁, v₂, v₃}
  let I₁ : Finset (Label B) := {v₀, v₂}
  let I₂ : Finset (Label B) := {v₀, v₃}
  let I₃ : Finset (Label B) := {v₁, v₃}
  have hCardC : C.card ≤ 4 := by
    have h1 : ({v₂, v₃} : Finset (Label B)).card ≤ 2 := by
      have := Finset.card_insert_le v₂ ({v₃} : Finset (Label B)); simp at this; omega
    have h2 : ({v₁, v₂, v₃} : Finset (Label B)).card ≤ 3 := by
      have := Finset.card_insert_le v₁ ({v₂, v₃} : Finset (Label B)); omega
    have h3 := Finset.card_insert_le v₀ ({v₁, v₂, v₃} : Finset (Label B))
    dsimp only [C]; omega
  have hC1 : I₁.card = 2 := Finset.card_pair h02
  have hC2 : I₂.card = 2 := Finset.card_pair h03
  have hC3 : I₃.card = 2 := Finset.card_pair h13
  exact multiEdge_r4_false_of_tightIndependentSetSwap_and_entangling_A ctx H hk hFull g_A hgA
    hxy hEntA C I₁ I₂ I₃
    (by intro a ha; simp [C, I₁] at ha ⊢; tauto)
    (by intro a ha; simp [C, I₂] at ha ⊢; tauto)
    (by intro a ha; simp [C, I₃] at ha ⊢; tauto)
    hDisc
    (by intro a ha b hb hab; simp [I₁] at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact absurd rfl hab | assumption)
    (by intro a ha b hb hab; simp [I₂] at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact absurd rfl hab | assumption)
    (by intro a ha b hb hab; simp [I₃] at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact absurd rfl hab | assumption)
    (by intro a ha; simp [I₁] at ha; rcases ha with rfl | rfl; exact ⟨v₁, h01, hE01⟩; exact ⟨v₁, Ne.symm h12, hE21⟩)
    (by intro a ha; simp [I₂] at ha; rcases ha with rfl | rfl; exact ⟨v₁, h01, hE01⟩; exact ⟨v₂, Ne.symm h23, hE32⟩)
    (by intro a ha; simp [I₃] at ha; rcases ha with rfl | rfl; exact ⟨v₂, h12, hE12⟩; exact ⟨v₂, Ne.symm h23, hE32⟩)
    (by omega) (by omega) (by omega)
    v₂ v₃ v₀ v₁ (by simp [I₁]) (by simp [I₂]) (by simp [I₂]) (by simp [I₃])
    (by ext a; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, I₁, I₂]
        constructor <;> rintro ⟨h1, rfl | rfl⟩ <;> simp_all)
    (by ext a; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, I₂, I₃]
        constructor <;> rintro ⟨h1, rfl | rfl⟩ <;> simp_all [Ne.symm h03, Ne.symm h13])
    (Ne.symm h03) (Ne.symm h12) hE21

/-- **CONCRETE `P_4` 4-VERTEX PATH `r_op = 4` CLOSURE (`S8-MultiEdge-P4-r4-B`, Exact Site-B Mirror):** -/
theorem multiEdge_r4_false_of_P4_and_entangling_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (g_B : SiteGate B) (hgB : localLiftB g_B ∈ ctx.G)
    {x₀ y₀ : Label B} (hxy : x₀ ≠ y₀) {Z : QMat} (hEntB : pairKraus g_B x₀ y₀ Z ≠ 0)
    (v₀ v₁ v₂ v₃ : Label B)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hDisc : ∀ i ∈ ({v₀, v₁, v₂, v₃} : Finset (Label B)),
      ∀ j ∉ ({v₀, v₁, v₂, v₃} : Finset (Label B)), H i j = 0)
    (hE01 : H v₀ v₁ ≠ 0) (hE21 : H v₂ v₁ ≠ 0) (hE12 : H v₁ v₂ ≠ 0) (hE32 : H v₃ v₂ ≠ 0)
    (hN02 : H v₀ v₂ = 0) (hN20 : H v₂ v₀ = 0)
    (hN03 : H v₀ v₃ = 0) (hN30 : H v₃ v₀ = 0)
    (hN13 : H v₁ v₃ = 0) (hN31 : H v₃ v₁ = 0) :
    False := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact multiEdge_r4_false_of_P4_and_entangling_A ctx.swap H hkSw
    (by rw [operatorSchmidtRank_swap_eq, hFull]) g_B
    ((localLiftA_mem_G_swap_iff ctx g_B).mpr hgB) hxy hEntB
    v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23 hDisc hE01 hE21 hE12 hE32
    hN02 hN20 hN03 hN30 hN13 hN31

end MultiEdgeTightSwap

/-! ## Section 4: Universal Non-Commuting Clock `r_op = 3` Any-Nonzero-Slice Exclusion (`S7-NonComm-R3-AnySlice`) -/

section NonCommR3AnySlice

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **UNIVERSAL NON-COMMUTING CLOCK `r_op = 3` ANY-NONZERO-SLICE EXCLUSION (`S7-NonComm-R3-AnySlice-A`):**
At `operatorSchmidtRank ctx = 3` (so `finrank (fullSliceASpan ctx) ≤ 1`), under ANY non-commuting clocks
`ctx.LA 0 * ctx.LA 1 ≠ ctx.LA 1 * ctx.LA 0` (involutive `ZH`, anticommuting Pauli `Z, X`, or non-involutive `SH`!),
if ANY nonzero `M₀ ≠ 0` satisfies `M₀ ∈ fullSliceASpan ctx`, `(ctx.LA 0)ᴴ * M₀ * ctx.LA 0 ∈ fullSliceASpan ctx`,
AND `(ctx.LA 1)ᴴ * M₀ * ctx.LA 0 ∈ fullSliceASpan ctx`, then **`False` UNCONDITIONALLY** (ZERO basis assumption on `M₀`!)! -/
theorem ctx_false_of_r3_noncommuting_clock_any_slice_A
    (ctx : QuantumContext B)
    (hR3 : operatorSchmidtRank ctx = 3)
    (U : QMat) (α : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LA 0 * U = Matrix.diagonal α)
    (hNC : ctx.LA 0 * ctx.LA 1 ≠ ctx.LA 1 * ctx.LA 0)
    (M₀ : QMat) (hM0ne : M₀ ≠ 0)
    (hM0 : M₀ ∈ fullSliceASpan ctx)
    (hM0_00 : (ctx.LA 0)ᴴ * M₀ * ctx.LA 0 ∈ fullSliceASpan ctx)
    (hM0_10 : (ctx.LA 1)ᴴ * M₀ * ctx.LA 0 ∈ fullSliceASpan ctx) :
    False := by
  -- From `finrank (fullSliceASpan ctx) + 3 ≤ 4`, `fullSliceASpan ctx` has `finrank ≤ 1`, hence `= span {M₀}`!
  have hLe1 : Module.finrank ℂ (fullSliceASpan ctx) ≤ 1 := by
    have h := fullSliceASpan_finrank_add_opSchmidtRank_le_four ctx
    rw [hR3] at h; omega
  have hSpanEq : Submodule.span ℂ ({M₀} : Set QMat) = fullSliceASpan ctx := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM0)
    · have hDim1 : Module.finrank ℂ (Submodule.span ℂ ({M₀} : Set QMat)) = 1 :=
        finrank_span_singleton hM0ne
      have hGe : 1 ≤ Module.finrank ℂ (fullSliceASpan ctx) := by
        rw [← hDim1]
        exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM0))
      exact hDim1.trans (le_antisymm hLe1 hGe).symm
  obtain ⟨lam0, hLam0⟩ := Submodule.mem_span_singleton.mp (hSpanEq.symm ▸ hM0_00)
  obtain ⟨mu, hMu⟩ := Submodule.mem_span_singleton.mp (hSpanEq.symm ▸ hM0_10)
  -- Conjugate into the `LA 0`-eigenbasis `U`: `N := Uᴴ * M₀ * U ≠ 0`, `V := Uᴴ * LA 1 * U`!
  obtain ⟨hV01, hV10, hα0, hα1⟩ := noncommuting_clock_offDiag_nonzero_A ctx U α hUl hUr hD0 hNC
  let V : QMat := Uᴴ * ctx.LA 1 * U
  let N : QMat := Uᴴ * M₀ * U
  have hNne : N ≠ 0 := by
    intro h0
    apply hM0ne
    calc M₀ = U * (Uᴴ * M₀ * U) * Uᴴ := by
            simp only [Matrix.mul_assoc]; rw [hUr, Matrix.mul_one, ← Matrix.mul_assoc U, hUr, Matrix.one_mul]
      _ = 0 := by rw [show Uᴴ * M₀ * U = N from rfl, h0, Matrix.mul_zero, Matrix.zero_mul]
  -- `α 0 ≠ α 1` (since `LA 0` is not scalar — otherwise `LA 0 * LA 1 = LA 1 * LA 0`!)
  have hα01 : α 0 ≠ α 1 := by
    intro hEq
    apply hNC
    have hLA0 : ctx.LA 0 = (α 0) • (1 : QMat) := by
      have hDiag : Matrix.diagonal α = (α 0) • (1 : QMat) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [hEq]
      calc ctx.LA 0 = U * (Uᴴ * ctx.LA 0 * U) * Uᴴ := by
              simp only [Matrix.mul_assoc]; rw [hUr, Matrix.mul_one, ← Matrix.mul_assoc U, hUr, Matrix.one_mul]
        _ = U * ((α 0) • (1 : QMat)) * Uᴴ := by rw [hD0, hDiag]
        _ = (α 0) • (1 : QMat) := by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUr]
    rw [hLA0, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  -- Unitarity of `Matrix.diagonal α` gives `star (α c) * α c = 1`!
  have hD0H : Uᴴ * (ctx.LA 0)ᴴ * U = (Matrix.diagonal α)ᴴ := by
    have h := congrArg Matrix.conjTranspose hD0
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using h
  have hVH : Uᴴ * (ctx.LA 1)ᴴ * U = Vᴴ := by
    simp [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hUnitA : ∀ c : Qubit, star (α c) * α c = 1 := by
    intro c
    have hU0 : (Matrix.diagonal α)ᴴ * Matrix.diagonal α = 1 := by
      calc (Matrix.diagonal α)ᴴ * Matrix.diagonal α
          = Uᴴ * ((ctx.LA 0)ᴴ * ctx.LA 0) * U := by
              rw [← hD0H, ← hD0]
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc U, hUr, Matrix.one_mul]
        _ = 1 := by rw [(ctx.hLA_unit 0).1, Matrix.mul_one, hUl]
    have hE := congrFun (congrFun hU0 c) c
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_two] using hE
  -- Two exact matrix equations for `N`:
  -- (1) `(diag α)ᴴ * N * diag α = lam0 • N`
  -- (2) `Vᴴ * N * diag α = mu • N`
  have hEq1 : (Matrix.diagonal α)ᴴ * N * Matrix.diagonal α = lam0 • N := by
    calc (Matrix.diagonal α)ᴴ * N * Matrix.diagonal α
        = Uᴴ * ((ctx.LA 0)ᴴ * M₀ * ctx.LA 0) * U := by
            rw [← hD0H, ← hD0]; simp only [N, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc U, hUr, Matrix.one_mul, ← Matrix.mul_assoc U, hUr, Matrix.one_mul]
      _ = Uᴴ * (lam0 • M₀) * U := by rw [hLam0]
      _ = lam0 • N := by simp [N]
  have hEq2 : Vᴴ * N * Matrix.diagonal α = mu • N := by
    calc Vᴴ * N * Matrix.diagonal α
        = Uᴴ * ((ctx.LA 1)ᴴ * M₀ * ctx.LA 0) * U := by
            rw [← hVH, ← hD0]; simp only [N, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc U, hUr, Matrix.one_mul, ← Matrix.mul_assoc U, hUr, Matrix.one_mul]
      _ = Uᴴ * (mu • M₀) * U := by rw [hMu]
      _ = mu • N := by simp [N]
  -- Entrywise consequences of `hEq1`:
  have h1_00 : N 0 0 = lam0 * N 0 0 := by
    have h := congrFun (congrFun hEq1 0) 0
    simp [Matrix.mul_apply, Matrix.diagonal_apply] at h
    rw [← Complex.star_def] at h
    have hS : star (α 0) * N 0 0 * α 0 = (star (α 0) * α 0) * N 0 0 := by ring
    rw [hS, hUnitA 0, one_mul] at h; exact h
  have h1_11 : N 1 1 = lam0 * N 1 1 := by
    have h := congrFun (congrFun hEq1 1) 1
    simp [Matrix.mul_apply, Matrix.diagonal_apply] at h
    rw [← Complex.star_def] at h
    have hS : star (α 1) * N 1 1 * α 1 = (star (α 1) * α 1) * N 1 1 := by ring
    rw [hS, hUnitA 1, one_mul] at h; exact h
  have h1_01 : star (α 0) * α 1 * N 0 1 = lam0 * N 0 1 := by
    have h := congrFun (congrFun hEq1 0) 1
    simp [Matrix.mul_apply, Matrix.diagonal_apply] at h
    rw [← Complex.star_def] at h
    linear_combination h
  have h1_10 : star (α 1) * α 0 * N 1 0 = lam0 * N 1 0 := by
    have h := congrFun (congrFun hEq1 1) 0
    simp [Matrix.mul_apply, Matrix.diagonal_apply] at h
    rw [← Complex.star_def] at h
    linear_combination h
  have hPhase01 : star (α 0) * α 1 ≠ 1 := by
    intro h1
    apply hα01
    calc α 0 = α 0 * 1 := (mul_one _).symm
      _ = α 0 * (star (α 0) * α 1) := by rw [h1]
      _ = (star (α 0) * α 0) * α 1 := by ring
      _ = α 1 := by rw [hUnitA 0, one_mul]
  have hPhase10 : star (α 1) * α 0 ≠ 1 := by
    intro h1
    apply hα01
    calc α 0 = 1 * α 0 := (one_mul _).symm
      _ = (star (α 1) * α 1) * α 0 := by rw [hUnitA 1]
      _ = α 1 * (star (α 1) * α 0) := by ring
      _ = α 1 := by rw [h1, mul_one]
  -- Split on `lam0 = 1` (then `N` is diagonal!) vs `lam0 ≠ 1` (then `N` is off-diagonal!)!
  by_cases hLam1 : lam0 = 1
  · -- `N` is DIAGONAL: `N 0 1 = 0 ∧ N 1 0 = 0`!
    have hN01 : N 0 1 = 0 := by
      rw [hLam1, one_mul] at h1_01
      have hSub : (star (α 0) * α 1 - 1) * N 0 1 = 0 := by linear_combination h1_01
      exact (mul_eq_zero.mp hSub).resolve_left (sub_ne_zero.mpr hPhase01)
    have hN10 : N 1 0 = 0 := by
      rw [hLam1, one_mul] at h1_10
      have hSub : (star (α 1) * α 0 - 1) * N 1 0 = 0 := by linear_combination h1_10
      exact (mul_eq_zero.mp hSub).resolve_left (sub_ne_zero.mpr hPhase10)
    -- Now check `(1, 0)` and `(0, 1)` entries of `hEq2`:
    have h2_10 := congrFun (congrFun hEq2 1) 0
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, hN10] at h2_10
    have hN00 : N 0 0 = 0 := by
      rcases h2_10 with (h | h) | h
      · exact absurd h hV01
      · exact h
      · exact absurd h hα0
    have h2_01 := congrFun (congrFun hEq2 0) 1
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, hN01] at h2_01
    have hN11 : N 1 1 = 0 := by
      rcases h2_01 with (h | h) | h
      · exact absurd h hV10
      · exact h
      · exact absurd h hα1
    apply hNne
    ext a b; fin_cases a <;> fin_cases b <;> simp [hN00, hN01, hN10, hN11]
  · -- `N` is OFF-DIAGONAL: `N 0 0 = 0 ∧ N 1 1 = 0`!
    have hN00 : N 0 0 = 0 := by
      have hSub : (1 - lam0) * N 0 0 = 0 := by linear_combination h1_00
      exact (mul_eq_zero.mp hSub).resolve_left (sub_ne_zero.mpr (Ne.symm hLam1))
    have hN11 : N 1 1 = 0 := by
      have hSub : (1 - lam0) * N 1 1 = 0 := by linear_combination h1_11
      exact (mul_eq_zero.mp hSub).resolve_left (sub_ne_zero.mpr (Ne.symm hLam1))
    -- Check `(1, 1)` and `(0, 0)` entries of `hEq2`:
    have h2_11 := congrFun (congrFun hEq2 1) 1
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, hN11] at h2_11
    have hN01 : N 0 1 = 0 := by
      rcases h2_11 with (h | h) | h
      · exact absurd h hV01
      · exact h
      · exact absurd h hα1
    have h2_00 := congrFun (congrFun hEq2 0) 0
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, hN00] at h2_00
    have hN10 : N 1 0 = 0 := by
      rcases h2_00 with (h | h) | h
      · exact absurd h hV10
      · exact h
      · exact absurd h hα0
    apply hNne
    ext a b; fin_cases a <;> fin_cases b <;> simp [hN00, hN01, hN10, hN11]

/-- **UNIVERSAL NON-COMMUTING CLOCK `r_op = 3` ANY-NONZERO-SLICE EXCLUSION (`S7-NonComm-R3-AnySlice-B`, Exact Site-B Mirror):** -/
theorem ctx_false_of_r3_noncommuting_clock_any_slice_B
    (ctx : QuantumContext B)
    (hR3 : operatorSchmidtRank ctx = 3)
    (U : QMat) (α : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LB 0 * U = Matrix.diagonal α)
    (hNC : ctx.LB 0 * ctx.LB 1 ≠ ctx.LB 1 * ctx.LB 0)
    (M₀ : QMat) (hM0ne : M₀ ≠ 0)
    (hM0 : M₀ ∈ fullSliceBSpan ctx)
    (hM0_00 : (ctx.LB 0)ᴴ * M₀ * ctx.LB 0 ∈ fullSliceBSpan ctx)
    (hM0_10 : (ctx.LB 1)ᴴ * M₀ * ctx.LB 0 ∈ fullSliceBSpan ctx) :
    False := by
  rw [fullSliceBSpan_eq_fullSliceASpan_swap] at hM0 hM0_00 hM0_10
  exact ctx_false_of_r3_noncommuting_clock_any_slice_A ctx.swap
    (by rw [operatorSchmidtRank_swap_eq, hR3]) U α hUl hUr hD0 hNC
    M₀ hM0ne hM0 hM0_00 hM0_10

end NonCommR3AnySlice

/-! ## Section 5: Standalone Chart-Level Consumer Returns (`11/1000`, ZERO `hBranch`, ZERO `hNe`) -/

section StandaloneConsumerReturns

/-- **STANDALONE CONSUMER RETURN (Arbitrary-Word Single-Edge `r_op = 4`, Double-Zero-Collapsed → `11/1000`, ZERO `hBranch`, ZERO `hNe`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_singleEdge_r4_word_doubleZeroCollapse
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest)) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label (Fin rest) → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (x y : Label (Fin rest)) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (hSingle : ∀ a b : Label (Fin rest), H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hFull : operatorSchmidtRank ctx = 4)
    (word : List (LocalLetter (Fin rest))) (hT : ctx.T = localCircuit word)
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hAllDZ : ∀ l ∈ word, LetterDoubleZeroCollapsed x y l) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (singleEdge_r4_false_of_word_doubleZeroCollapse ctx H hd hn hk K f hCompare
    x y hx hy he hSingle hFull word hT hMem hAllDZ).elim

/-- **STANDALONE CONSUMER RETURN (Unified Arbitrary-Word Single-Edge `r_op = 4`, No Mixed Isolated Col → `11/1000`, ZERO `hBranch`, ZERO `hNe`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_singleEdge_r4_word_no_mixed_isolated_col
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest)) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label (Fin rest) → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (x y : Label (Fin rest)) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (hSingle : ∀ a b : Label (Fin rest), H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hFull : operatorSchmidtRank ctx = 4)
    (word : List (LocalLetter (Fin rest))) (hT : ctx.T = localCircuit word)
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hNoMix : ∀ l ∈ word, LetterNoMixedIsolatedCol x y l) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (singleEdge_r4_false_of_word_no_mixed_isolated_col ctx H hd hn hk K f hCompare
    x y hx hy he hSingle hFull word hT hMem hNoMix).elim

/-- **STANDALONE CONSUMER RETURN (`S8-MultiEdge-TightSwap-r4-A` → `11/1000`, ZERO `hBranch`, ZERO `hNe`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_multiEdge_r4_tightIndependentSetSwap_entangling_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (g_A : SiteGate (Fin rest)) (hgA : localLiftA g_A ∈ ctx.G)
    {x₀ y₀ : Label (Fin rest)} (hxy : x₀ ≠ y₀) {Z : QMat} (hEntA : pairKraus g_A x₀ y₀ Z ≠ 0)
    (C I₁ I₂ I₃ : Finset (Label (Fin rest)))
    (hI1C : I₁ ⊆ C) (hI2C : I₂ ⊆ C) (hI3C : I₃ ⊆ C)
    (hDisc : ∀ i ∈ C, ∀ j ∉ C, H i j = 0)
    (hInd1 : ∀ a ∈ I₁, ∀ b ∈ I₁, a ≠ b → H a b = 0)
    (hInd2 : ∀ a ∈ I₂, ∀ b ∈ I₂, a ≠ b → H a b = 0)
    (hInd3 : ∀ a ∈ I₃, ∀ b ∈ I₃, a ≠ b → H a b = 0)
    (hNonIso1 : ∀ a ∈ I₁, ∃ b : Label (Fin rest), a ≠ b ∧ H a b ≠ 0)
    (hNonIso2 : ∀ a ∈ I₂, ∃ b : Label (Fin rest), a ≠ b ∧ H a b ≠ 0)
    (hNonIso3 : ∀ a ∈ I₃, ∃ b : Label (Fin rest), a ≠ b ∧ H a b ≠ 0)
    (hTight1 : C.card ≤ 2 * I₁.card) (hTight2 : C.card ≤ 2 * I₂.card) (hTight3 : C.card ≤ 2 * I₃.card)
    (u v w z : Label (Fin rest)) (hu1 : u ∈ I₁) (hv2 : v ∈ I₂) (hw2 : w ∈ I₂) (hz3 : z ∈ I₃)
    (hSwap12 : I₁.erase u = I₂.erase v) (hSwap23 : I₂.erase w = I₃.erase z)
    (hvw : v ≠ w) (huz : u ≠ z) (hHuz : H u z ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (multiEdge_r4_false_of_tightIndependentSetSwap_and_entangling_A ctx H hk hFull g_A hgA
    hxy hEntA C I₁ I₂ I₃ hI1C hI2C hI3C hDisc hInd1 hInd2 hInd3 hNonIso1 hNonIso2 hNonIso3
    hTight1 hTight2 hTight3 u v w z hu1 hv2 hw2 hz3 hSwap12 hSwap23 hvw huz hHuz).elim

/-- **STANDALONE CONSUMER RETURN (`S8-MultiEdge-TightSwap-r4-B` → `11/1000`, ZERO `hBranch`, ZERO `hNe`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_multiEdge_r4_tightIndependentSetSwap_entangling_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (g_B : SiteGate (Fin rest)) (hgB : localLiftB g_B ∈ ctx.G)
    {x₀ y₀ : Label (Fin rest)} (hxy : x₀ ≠ y₀) {Z : QMat} (hEntB : pairKraus g_B x₀ y₀ Z ≠ 0)
    (C I₁ I₂ I₃ : Finset (Label (Fin rest)))
    (hI1C : I₁ ⊆ C) (hI2C : I₂ ⊆ C) (hI3C : I₃ ⊆ C)
    (hDisc : ∀ i ∈ C, ∀ j ∉ C, H i j = 0)
    (hInd1 : ∀ a ∈ I₁, ∀ b ∈ I₁, a ≠ b → H a b = 0)
    (hInd2 : ∀ a ∈ I₂, ∀ b ∈ I₂, a ≠ b → H a b = 0)
    (hInd3 : ∀ a ∈ I₃, ∀ b ∈ I₃, a ≠ b → H a b = 0)
    (hNonIso1 : ∀ a ∈ I₁, ∃ b : Label (Fin rest), a ≠ b ∧ H a b ≠ 0)
    (hNonIso2 : ∀ a ∈ I₂, ∃ b : Label (Fin rest), a ≠ b ∧ H a b ≠ 0)
    (hNonIso3 : ∀ a ∈ I₃, ∃ b : Label (Fin rest), a ≠ b ∧ H a b ≠ 0)
    (hTight1 : C.card ≤ 2 * I₁.card) (hTight2 : C.card ≤ 2 * I₂.card) (hTight3 : C.card ≤ 2 * I₃.card)
    (u v w z : Label (Fin rest)) (hu1 : u ∈ I₁) (hv2 : v ∈ I₂) (hw2 : w ∈ I₂) (hz3 : z ∈ I₃)
    (hSwap12 : I₁.erase u = I₂.erase v) (hSwap23 : I₂.erase w = I₃.erase z)
    (hvw : v ≠ w) (huz : u ≠ z) (hHuz : H u z ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (multiEdge_r4_false_of_tightIndependentSetSwap_and_entangling_B ctx H hk hFull g_B hgB
    hxy hEntB C I₁ I₂ I₃ hI1C hI2C hI3C hDisc hInd1 hInd2 hInd3 hNonIso1 hNonIso2 hNonIso3
    hTight1 hTight2 hTight3 u v w z hu1 hv2 hw2 hz3 hSwap12 hSwap23 hvw huz hHuz).elim

/-- **STANDALONE CONSUMER RETURN (`S8-MultiEdge-P4-r4-A` → `11/1000`, ZERO `hBranch`, ZERO `hNe`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_multiEdge_r4_P4_entangling_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (g_A : SiteGate (Fin rest)) (hgA : localLiftA g_A ∈ ctx.G)
    {x₀ y₀ : Label (Fin rest)} (hxy : x₀ ≠ y₀) {Z : QMat} (hEntA : pairKraus g_A x₀ y₀ Z ≠ 0)
    (v₀ v₁ v₂ v₃ : Label (Fin rest))
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hDisc : ∀ i ∈ ({v₀, v₁, v₂, v₃} : Finset (Label (Fin rest))),
      ∀ j ∉ ({v₀, v₁, v₂, v₃} : Finset (Label (Fin rest))), H i j = 0)
    (hE01 : H v₀ v₁ ≠ 0) (hE21 : H v₂ v₁ ≠ 0) (hE12 : H v₁ v₂ ≠ 0) (hE32 : H v₃ v₂ ≠ 0)
    (hN02 : H v₀ v₂ = 0) (hN20 : H v₂ v₀ = 0)
    (hN03 : H v₀ v₃ = 0) (hN30 : H v₃ v₀ = 0)
    (hN13 : H v₁ v₃ = 0) (hN31 : H v₃ v₁ = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (multiEdge_r4_false_of_P4_and_entangling_A ctx H hk hFull g_A hgA hxy hEntA
    v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23 hDisc hE01 hE21 hE12 hE32
    hN02 hN20 hN03 hN30 hN13 hN31).elim

/-- **STANDALONE CONSUMER RETURN (`S8-MultiEdge-P4-r4-B` → `11/1000`, ZERO `hBranch`, ZERO `hNe`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_multiEdge_r4_P4_entangling_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (g_B : SiteGate (Fin rest)) (hgB : localLiftB g_B ∈ ctx.G)
    {x₀ y₀ : Label (Fin rest)} (hxy : x₀ ≠ y₀) {Z : QMat} (hEntB : pairKraus g_B x₀ y₀ Z ≠ 0)
    (v₀ v₁ v₂ v₃ : Label (Fin rest))
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hDisc : ∀ i ∈ ({v₀, v₁, v₂, v₃} : Finset (Label (Fin rest))),
      ∀ j ∉ ({v₀, v₁, v₂, v₃} : Finset (Label (Fin rest))), H i j = 0)
    (hE01 : H v₀ v₁ ≠ 0) (hE21 : H v₂ v₁ ≠ 0) (hE12 : H v₁ v₂ ≠ 0) (hE32 : H v₃ v₂ ≠ 0)
    (hN02 : H v₀ v₂ = 0) (hN20 : H v₂ v₀ = 0)
    (hN03 : H v₀ v₃ = 0) (hN30 : H v₃ v₀ = 0)
    (hN13 : H v₁ v₃ = 0) (hN31 : H v₃ v₁ = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (multiEdge_r4_false_of_P4_and_entangling_B ctx H hk hFull g_B hgB hxy hEntB
    v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23 hDisc hE01 hE21 hE12 hE32
    hN02 hN20 hN03 hN30 hN13 hN31).elim

/-- **STANDALONE CONSUMER RETURN (`S7-NonComm-R3-AnySlice-A` → `11/1000`, ZERO `hBranch`, ZERO Basis Assumption on `M₀`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_r3_noncommuting_clock_any_slice_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (hR3 : operatorSchmidtRank ctx = 3)
    (U : QMat) (α : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LA 0 * U = Matrix.diagonal α)
    (hNC : ctx.LA 0 * ctx.LA 1 ≠ ctx.LA 1 * ctx.LA 0)
    (M₀ : QMat) (hM0ne : M₀ ≠ 0)
    (hM0 : M₀ ∈ fullSliceASpan ctx)
    (hM0_00 : (ctx.LA 0)ᴴ * M₀ * ctx.LA 0 ∈ fullSliceASpan ctx)
    (hM0_10 : (ctx.LA 1)ᴴ * M₀ * ctx.LA 0 ∈ fullSliceASpan ctx) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_r3_noncommuting_clock_any_slice_A ctx hR3 U α hUl hUr hD0 hNC
    M₀ hM0ne hM0 hM0_00 hM0_10).elim

/-- **STANDALONE CONSUMER RETURN (`S7-NonComm-R3-AnySlice-B` → `11/1000`, ZERO `hBranch`, ZERO Basis Assumption on `M₀`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_r3_noncommuting_clock_any_slice_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (hR3 : operatorSchmidtRank ctx = 3)
    (U : QMat) (α : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LB 0 * U = Matrix.diagonal α)
    (hNC : ctx.LB 0 * ctx.LB 1 ≠ ctx.LB 1 * ctx.LB 0)
    (M₀ : QMat) (hM0ne : M₀ ≠ 0)
    (hM0 : M₀ ∈ fullSliceBSpan ctx)
    (hM0_00 : (ctx.LB 0)ᴴ * M₀ * ctx.LB 0 ∈ fullSliceBSpan ctx)
    (hM0_10 : (ctx.LB 1)ᴴ * M₀ * ctx.LB 0 ∈ fullSliceBSpan ctx) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_r3_noncommuting_clock_any_slice_B ctx hR3 U α hUl hUr hD0 hNC
    M₀ hM0ne hM0 hM0_00 hM0_10).elim

end StandaloneConsumerReturns

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIWordClosure
