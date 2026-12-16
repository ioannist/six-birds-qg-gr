import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIFullR4AndR3Close

/-!
# Native Strict-B2 `r = 2` Cross-Order IG/GI: Resonant All-Clock, Uniform Multi-Edge & `r_op = 3` Word Closures (Module #178)

Thin child module importing frozen Module #177 (`HeadlineShadowGQuantumB2NativeR2IGGIFullR4AndR3Close.lean`)
under `ROUTE-IGGI-A-SIGNED-CLOCK-CAPTURE` (`WAVE-20261202G-IGGI-A-RESONANT-MULTIEDGE-R3-CLOSE-NEON`, Round 9).

Zero `hBranch` wrappers, zero per-witness `hNe` hypotheses, zero `HasFactoredColumn` assumptions,
and zero standalone `D_A`/`D_B` gates. All theorems use ONLY standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]`.

## New Uniform Obstructions & Closures

1. **Section 1 (`S11-AllClock-MixedIso` — Resonant & Non-Resonant Mixed-Isolated-Column Closures):**
   - `mixed_isolated_col_false_of_proportional_row_block_A` (`_B` mirror): for ALL clocks (resonant
     AND non-resonant!) and ALL `r_op ∈ {1, 2, 3, 4}`, any `H`-isolated column `k₀` with
     `siteBlock g x k₀ = u_x • U ≠ 0` and any `r ≠ k₀` with `siteBlock g x r = c • U ≠ 0`
     immediately contradicts `ctx.hAnn.2` + `ctx.ω.trace_one`!
   - `mixed_isolated_col_sq_clique_support_A` (`_B` mirror): for ALL clocks and ALL `r_op`, under
     `site[AB]SubgroupSpan ctx = ⊥`, `g * g` has column `k₀` unitarily factored and supported on a
     clique of `G_H`.
   - `mixed_isolated_col_crossSite_phi_mem_fullSliceB` (`_A` mirror): for ALL clocks (including
     strictly resonant clocks!), any `g_A ∈ G_A` with a mixed isolated column `k₀` supported on an
     edge component `{x, y}` and an invertible partner block `siteBlock g_A x r` (`r ≠ k₀`), paired
     with ANY `g_B ∈ G_B` under `siteSubgroupSpan = ⊥`, injects
     `Φ_{g_B, u}(M_B) := u x • (K_{xx}(M_B) - K_{yy}(M_B)) + u y • K_{xy}(M_B) - ((u x * u x) / u y) • K_{yx}(M_B)`
     directly into `fullSliceBSpan ctx`!
   - `mixed_isolated_col_r4_crossSite_symm_identities_A` (`_B` mirror): at `r_op = 4`, combining
     `Φ_{g_B, u}(M_B) = 0` with `(Φ_{g_B, u}(M_Bᴴ))ᴴ = 0` and `|u x|² + |u y|² = 1` derives BOTH
     `(star (u x) * u y) • K_{xy}(M_B) = (u x * star (u y)) • K_{yx}(M_B)` AND
     `u x • (K_{xx}(M_B) - K_{yy}(M_B)) + ((‖u y‖² - ‖u x‖²) / star (u y)) • K_{xy}(M_B) = 0`,
     yielding all-clock (resonant AND non-resonant!) `False` closures for balanced distinct-diagonal,
     double-zero distinct-diagonal, and unbalanced diagonal-equal entangling opposite-site partners!

2. **Section 2 (`S11-MultiEdge-Uniform` — Arbitrary Multi-Edge `m * K_2` & `K_3` / `K_n` Word Closures):**
   - `multiEdge_edge_diff_pairKraus_proportional_A` (`_B` mirror): on ANY multi-edge graph `H`,
     under `site[AB]SubgroupSpan ctx = ⊥`, the edge-difference probe
     `H y₂ x₂ • E_{x₁, y₁} - H y₁ x₁ • E_{x₂, y₂} ∈ InQuantumShadowKernel` forces
     `H y₂ x₂ • pairKraus g y₁ x₁ Z = H y₁ x₁ • pairKraus g y₂ x₂ Z` for ALL `Z : QMat`!
   - `multiEdge_doubleZero_one_edge_iff_all_edges_A` (`_B` mirror): double-zero on EVEN ONE edge of
     `H` transfers uniformly to EVERY edge of `H` and forces every row & column of `g` to be
     clique-supported!
   - `multiEdge_word_false_of_all_preserve_cross_edge`: arbitrary-graph (`m * K_2`, `K_3`, `K_n`)
     word closure whenever all letters preserve a cross-order edge `{x, y}`.
   - `multiEdge_cross_and_same_order_edge_D_opKer_A` (`_B` mirror) &
     `multiEdge_r4_cross_and_same_order_edge_proportional_collapse_A` (`_B` mirror): on ANY `K_3` or
     `K_n` (`n ≥ 3`) having a cross-order edge `(x, y)` and a same-order edge `(u, v)`,
     `localLift[AB] g * ctx.D` on `X_diff` produces the exact operator-kernel equation and collapses
     proportional `C_B`-eigenbasis images to `pairKraus g y x Z = 0`!
   - `multiEdge_r4_false_of_word_entangling_and_monomial_nonEdge_pullback_A` (`_B` mirror):
     direct `word : List (LocalLetter B)` extraction firing Module #177's arbitrary-graph pullback.

3. **Section 3 (`S11-R3-Uniform` — `r_op = 3` Structural Alignment & Direct Word-Level Closures):**
   - `r3_fullSliceA_conjTranspose_proportional` (`_B` mirror): at `r_op = 3` on symmetric `H`,
     any missing-edge `M₀ := pairKraus g j i Z ≠ 0` satisfies `∃ μ : ℂ, M₀ᴴ = μ • M₀`.
   - `r3_false_of_two_indep_fullSliceA` (`_B` mirror): universal rank-3 closure for ALL clocks
     (commuting AND non-commuting!) whenever two linearly independent matrices enter `fullSlice[AB]Span ctx`.
   - `r3_noncommuting_clock_false_of_word_siteA_same_and_cross_nonEdge` (`_B` mirror):
     direct `word : List (LocalLetter B)` extraction firing Module #177's `r_op = 3` non-commuting
     clock exclusion with ZERO manual `(W₁, W₂, M₁, M₂, hWit1, hWit2)` hypotheses!

4. **Section 4:** Standalone chart-level `11/1000` consumer returns (ZERO `hBranch`, ZERO `hNe`).
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIUniformR4R3Close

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
open HeadlineShadowGQuantumB2NativeR2IGGIWordClosure
open HeadlineShadowGQuantumB2NativeR2IGGIFullR4AndR3Close

open private matterBlock from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private inQuantumShadowKernel_swap_iff from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private qctx_swap_swap swapWholeMatrix_localLiftA swapWholeMatrix_localLiftB
  localLiftA_mem_G_swap_iff localLiftB_mem_G_swap_iff from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIUniformExit
open private operatorEffect_single_eval from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGISingleAndMultiEdgeClose
open private siteBlock_conjTranspose matterBlock_localLiftA_eq matterBlock_localLiftB_eq
  matterBlock_mul_eq siteBlock_mul_eq siteGate_unitary_of_localLiftB_mem_G from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIWordClosure

private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)

/-! ## Local Private Helpers -/

section LocalHelpers

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [DecidableEq B] [Nonempty B] in
private theorem localLiftA_mul_eq (g₁ g₂ : SiteGate B) :
    localLiftA (g₁ * g₂) = localLiftA g₁ * localLiftA g₂ := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [Matrix.mul_apply, HeadlineShadowGQFTExclusion.localLiftA_apply]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
  simp_rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  by_cases hb : b1 = b2
  · subst hb
    simp only [↓reduceIte, one_mul]
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_eq_single b1]
    · simp [HeadlineShadowGQFTExclusion.localLiftA_apply]
    · intro b _ hbb; simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hbb]
    · simp
  · simp only [if_neg hb, zero_mul]
    symm
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => ?_
    by_cases h1 : b1 = b
    · subst h1; simp [hb]
    · simp [h1]

omit [DecidableEq B] [Nonempty B] in
private theorem pairKraus_conjTranspose_eq (g : SiteGate B) (u v : Label B) (Z : QMat) :
    (pairKraus g u v Z)ᴴ = pairKraus g v u Zᴴ := by
  simp only [pairKraus, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

omit [DecidableEq B] [Nonempty B] in
private theorem orderKraus_total_adj_eq_sum_pairKraus (g : SiteGate B) (X : BusMat B) (Z : QMat) :
    orderKrausMap gᴴ X 0 Z + orderKrausMap gᴴ X 1 Z =
      ∑ i : Label B, ∑ j : Label B, X i j • pairKraus g j i Z := by
  simp only [orderKrausMap, LinearMap.coe_mk, AddHom.coe_mk, pairKraus]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have hEq : siteBlock gᴴ j p * Z * (siteBlock gᴴ i p)ᴴ =
      (siteBlock g p j)ᴴ * Z * siteBlock g p i := by
    rw [siteBlock_conjTranspose, siteBlock_conjTranspose, Matrix.conjTranspose_conjTranspose]
  match p.1 with
  | ⟨0, _⟩ => simp [hEq]
  | ⟨1, _⟩ => simp [hEq]

private theorem pairKraus_eq_zero_of_siteASubgroupSpan_eq_bot
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteASubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {u v : Label B} (huv : u ≠ v) (hMissing : H u v = 0) (Z : QMat) :
    pairKraus g u v Z = 0 := by
  have hgH : localLiftA gᴴ ∈ ctx.G := localLiftA_adj_mem_G ctx g hg
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single v u (1 : ℂ)) :=
    (single_nonEdge_mem_kernel_and_sectorPure ctx H hk (Ne.symm huv) hMissing).1
  have hMem := orderKraus_total_mem_siteASubgroupSpan ctx gᴴ hgH (Matrix.single v u (1 : ℂ)) hX Z
  rw [hBot] at hMem
  have hZero : orderKrausMap gᴴ (Matrix.single v u (1 : ℂ)) 0 Z +
      orderKrausMap gᴴ (Matrix.single v u (1 : ℂ)) 1 Z = 0 := by simpa using hMem
  rw [orderKraus_total_adj_eq_sum_pairKraus, Finset.sum_eq_single v] at hZero
  · rw [Finset.sum_eq_single u] at hZero
    · simpa [Matrix.single_apply] using hZero
    · intro j _ hju; simp [Ne.symm hju]
    · simp
  · intro i _ hiv; exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hiv]
  · simp

private theorem pairKraus_eq_zero_of_siteBSubgroupSpan_eq_bot
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteBSubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {u v : Label B} (huv : u ≠ v) (hMissing : H u v = 0) (Z : QMat) :
    pairKraus g u v Z = 0 := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact pairKraus_eq_zero_of_siteASubgroupSpan_eq_bot ctx.swap H hkSw hBot
    ((localLiftA_mem_G_swap_iff ctx g).mpr hg) huv hMissing Z

end LocalHelpers

/-! ## Section 1: Resonant & All-Clock Mixed-Isolated-Column Closures -/

section AllClockMixedIsolatedCol

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **ALL-CLOCK PROPORTIONAL-ROW POPULATION KILL (`S11-PropRow-PopKill-A`, ALL Clocks, ALL `r_op`, ANY `H`!):**
Under `siteASubgroupSpan ctx = ⊥`, if `localLiftA g ∈ ctx.G` has an `H`-isolated column `k₀`
with `siteBlock g x k₀ = u_x • U` (`u_x ≠ 0, Uᴴ U = 1`) and ANY `r ≠ k₀` has `siteBlock g x r = c • U`
(`c ≠ 0`), then `ctx.hAnn.2` at `p = x` on `E_{k₀, r}` contradicts `ctx.ω.trace_one = 1`!
Works for **EVERY clock (resonant AND non-resonant!)** and **EVERY `r_op ∈ {1, 2, 3, 4}`**! -/
theorem mixed_isolated_col_false_of_proportional_row_block_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x k₀ r : Label B} (hrk : r ≠ k₀) (hHrk : H r k₀ = 0)
    (u_x c : ℂ) (U : QMat) (hUl : Uᴴ * U = 1)
    (hux : u_x ≠ 0) (hc : c ≠ 0)
    (hxk : siteBlock g x k₀ = u_x • U)
    (hxr : siteBlock g x r = c • U) :
    False := by
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single k₀ r (1 : ℂ)) :=
    (single_nonEdge_mem_kernel_and_sectorPure ctx H hk (Ne.symm hrk) hHrk).1
  have hPop := (ctx.hAnn (localLiftA g) hg _ hX).2 x
  rw [compressedEffect_trace_single_eq, matterBlock_localLiftA_eq, matterBlock_localLiftA_eq,
    hxk, hxr, Matrix.smul_kronecker, Matrix.smul_kronecker, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul, hUl, Matrix.mul_one] at hPop
  have hId : (1 : QMat) ⊗ₖ (1 : QMat) = (1 : Matter) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha, hb]
  rw [hId, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, ctx.ω.trace_one, mul_one] at hPop
  exact mul_ne_zero (star_ne_zero.mpr hc) hux hPop

/-- **ALL-CLOCK PROPORTIONAL-ROW POPULATION KILL (`S11-PropRow-PopKill-B`, Exact Site-B Mirror):** -/
theorem mixed_isolated_col_false_of_proportional_row_block_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {x k₀ r : Label B} (hrk : r ≠ k₀) (hHrk : H r k₀ = 0)
    (u_x c : ℂ) (U : QMat) (hUl : Uᴴ * U = 1)
    (hux : u_x ≠ 0) (hc : c ≠ 0)
    (hxk : siteBlock g x k₀ = u_x • U)
    (hxr : siteBlock g x r = c • U) :
    False := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact mixed_isolated_col_false_of_proportional_row_block_A ctx.swap H hkSw
    ((localLiftA_mem_G_swap_iff ctx g).mpr hg) hrk hHrk u_x c U hUl hux hc hxk hxr

/-- **ALL-CLOCK SQUARE-CLIQUE OBSTRUCTION (`S11-Sq-Clique-A`, ALL Clocks, ALL `r_op`, ANY `H`!):**
Under `siteASubgroupSpan ctx = ⊥`, if `localLiftA g ∈ ctx.G` and `k₀` is `H`-isolated, then
`localLiftA (g * g) ∈ ctx.G` forces column `k₀` of `g * g` to be supported on a CLIQUE of `G_H`! -/
theorem mixed_isolated_col_sq_clique_support_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteASubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    (k₀ : Label B) (hIsoOut : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0) :
    ∀ p q : Label B, p ≠ q → H q p = 0 →
      siteBlock (g * g) p k₀ = 0 ∨ siteBlock (g * g) q k₀ = 0 := by
  have hgg : localLiftA (g * g) ∈ ctx.G := by
    rw [localLiftA_mul_eq]
    exact ctx.hG_mul _ hg _ hg
  have hggH : localLiftA (g * g)ᴴ ∈ ctx.G := localLiftA_adj_mem_G ctx (g * g) hgg
  obtain ⟨u, U, hUl, _, hCol⟩ :=
    multiEdge_siteASubgroupSpan_eq_bot_isolated_colFactored ctx H hk hBot hgg k₀ hIsoOut
  have hRowH : HasFactoredColumn ((g * g)ᴴ)ᴴ k₀ u U := by
    simpa [Matrix.conjTranspose_conjTranspose] using hCol
  intro p q hpq hHqp
  rcases factoredRow_nonEdge_support_disjoint_A ctx H hk hggH k₀ u U hUl hRowH hpq hHqp with h0 | h0
  · left; rw [siteBlock_conjTranspose] at h0
    have := congrArg Matrix.conjTranspose h0; simpa using this
  · right; rw [siteBlock_conjTranspose] at h0
    have := congrArg Matrix.conjTranspose h0; simpa using this

/-- **ALL-CLOCK SQUARE-CLIQUE OBSTRUCTION (`S11-Sq-Clique-B`, Exact Site-B Mirror):** -/
theorem mixed_isolated_col_sq_clique_support_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteBSubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    (k₀ : Label B) (hIsoOut : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0) :
    ∀ p q : Label B, p ≠ q → H q p = 0 →
      siteBlock (g * g) p k₀ = 0 ∨ siteBlock (g * g) q k₀ = 0 := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact mixed_isolated_col_sq_clique_support_A ctx.swap H hkSw hBot
    ((localLiftA_mem_G_swap_iff ctx g).mpr hg) k₀ hIsoOut

/-- **ALL-CLOCK CROSS-SITE `Φ_{g_B, u}` FULL-SLICE CAPTURE (`S11-CrossSite-Phi-B`, RESONANT & NON-RESONANT!):**
For ANY clock (resonant OR non-resonant!) and ANY graph `H` where `{x, y}` is an isolated edge
component (`∀ q ∉ {x, y}, H q x = 0 ∧ H q y = 0`), if `localLiftA g_A ∈ ctx.G` has an `H`-isolated
column `k₀` supported on `{x, y}` with `siteBlock g_A x k₀ = u x • U ≠ 0`, `siteBlock g_A y k₀ = u y • U ≠ 0`
and ANY `r ≠ k₀` with right-invertible `(siteBlock g_A x r)ᴴ`, then for EVERY `localLiftB g_B ∈ ctx.G`
(under `siteBSubgroupSpan ctx = ⊥`) and EVERY `M_B : QMat`:
`u x • (pairKraus g_B x x M_B - pairKraus g_B y y M_B) + u y • pairKraus g_B x y M_B - ((u x * u x) / u y) • pairKraus g_B y x M_B ∈ fullSliceBSpan ctx`! -/
theorem mixed_isolated_col_crossSite_phi_mem_fullSliceB
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBotA : siteASubgroupSpan ctx = ⊥) (hBotB : siteBSubgroupSpan ctx = ⊥)
    {g_A g_B : SiteGate B} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x y : Label B} (hxy : x ≠ y)
    (hCompOut : ∀ q : Label B, q ≠ x → q ≠ y → H q x = 0 ∧ H q y = 0)
    (k₀ : Label B)
    (hIsoOut : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0)
    (hIsoIn : ∀ r : Label B, r ≠ k₀ → H r k₀ = 0)
    (hxk : siteBlock g_A x k₀ ≠ 0) (hyk : siteBlock g_A y k₀ ≠ 0)
    (hSupp : ∀ p : Label B, p ≠ x → p ≠ y → siteBlock g_A p k₀ = 0)
    {r : Label B} (hrk : r ≠ k₀)
    (hInvA : ∃ Ainv : QMat, (siteBlock g_A x r)ᴴ * Ainv = 1) :
    ∃ (u : Label B → ℂ),
      u x ≠ 0 ∧ u y ≠ 0 ∧ Complex.normSq (u x) + Complex.normSq (u y) = 1 ∧
      Complex.normSq (u x) = ∑ a : Qubit, Complex.normSq (g_A (a, x) (0, k₀)) ∧
      Complex.normSq (u y) = ∑ a : Qubit, Complex.normSq (g_A (a, y) (0, k₀)) ∧
      ∀ M_B : QMat,
        u x • (pairKraus g_B x x M_B - pairKraus g_B y y M_B) +
          u y • pairKraus g_B x y M_B -
          ((u x * u x) / u y) • pairKraus g_B y x M_B ∈ fullSliceBSpan ctx := by
  have hgAU := siteGate_unitary_of_localLiftA_mem_G ctx hgA
  obtain ⟨u, U, hUl, hUr, hCol⟩ :=
    multiEdge_siteASubgroupSpan_eq_bot_isolated_colFactored ctx H hk hBotA hgA k₀ hIsoOut
  have hux : u x ≠ 0 := fun h0 => hxk (by rw [hCol x, h0, zero_smul])
  have huy : u y ≠ 0 := fun h0 => hyk (by rw [hCol y, h0, zero_smul])
  have hColNorm : ∀ p : Label B,
      Complex.normSq (u p) = ∑ a : Qubit, Complex.normSq (g_A (a, p) (0, k₀)) := by
    intro p
    have hBlk : ∀ a : Qubit, g_A (a, p) (0, k₀) = u p * U a 0 := fun a => by
      have := congrFun (congrFun (hCol p) a) 0
      simpa [siteBlock, Matrix.smul_apply, smul_eq_mul] using this
    have hU00 : ∑ a : Qubit, Complex.normSq (U a 0) = 1 := by
      have hE := congrArg Complex.re (congrFun (congrFun hUl 0) 0)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
        Complex.one_re, Complex.re_sum] at hE
      rw [← hE]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    calc Complex.normSq (u p) = Complex.normSq (u p) * ∑ a : Qubit, Complex.normSq (U a 0) := by
            rw [hU00, mul_one]
      _ = ∑ a : Qubit, Complex.normSq (u p) * Complex.normSq (U a 0) := by rw [Finset.mul_sum]
      _ = ∑ a : Qubit, Complex.normSq (g_A (a, p) (0, k₀)) := by
            refine Finset.sum_congr rfl fun a _ => by rw [hBlk a, map_mul]
  have hNormSum : Complex.normSq (u x) + Complex.normSq (u y) = 1 := by
    have h1 := congrArg Complex.re (congrFun (congrFun hgAU.1 (0, k₀)) (0, k₀))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
      Complex.one_re, Complex.re_sum] at h1
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), Finset.sum_comm] at h1
    rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Label B)))] at h1
    · rw [Finset.sum_pair hxy] at h1
      have hTerm : ∀ p : Label B,
          ∑ a : Qubit, (star (g_A (a, p) (0, k₀)) * g_A (a, p) (0, k₀)).re = Complex.normSq (u p) := by
        intro p
        rw [hColNorm p]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      rw [hTerm x, hTerm y] at h1
      exact h1
    · intro p _ hpNot
      have hpx : p ≠ x := fun h => hpNot (by simp [h])
      have hpy : p ≠ y := fun h => hpNot (by simp [h])
      refine Finset.sum_eq_zero fun a _ => ?_
      have hE := congrFun (congrFun (hSupp p hpx hpy) a) 0
      simp only [siteBlock, Matrix.zero_apply] at hE
      simp [hE]
  -- Eliminate `(siteBlock g_A y r)ᴴ` via column orthogonality `g_Aᴴ * g_A = 1` at `(r, k₀)`.
  let A : QMat := (siteBlock g_A x r)ᴴ
  have hElimY : (siteBlock g_A y r)ᴴ = (-(u x / u y)) • A := by
    have hOrth : (siteBlock g_A x r)ᴴ * siteBlock g_A x k₀ +
        (siteBlock g_A y r)ᴴ * siteBlock g_A y k₀ = 0 := by
      have hSum := siteBlock_mul_eq g_Aᴴ g_A r k₀
      rw [hgAU.1] at hSum
      have hZero : siteBlock (1 : SiteGate B) r k₀ = 0 := by ext a b; simp [siteBlock, hrk]
      rw [hZero] at hSum
      rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Label B)))] at hSum
      · rw [Finset.sum_pair hxy, siteBlock_conjTranspose, siteBlock_conjTranspose] at hSum
        exact hSum.symm
      · intro p _ hpNot
        have hpx : p ≠ x := fun h => hpNot (by simp [h])
        have hpy : p ≠ y := fun h => hpNot (by simp [h])
        rw [hSupp p hpx hpy, Matrix.mul_zero]
    rw [hCol x, hCol y, Matrix.mul_smul, Matrix.mul_smul] at hOrth
    have hMulU : (u x • A + u y • (siteBlock g_A y r)ᴴ) * U = 0 := by
      simpa [A, Matrix.add_mul, Matrix.smul_mul] using hOrth
    have hEq0 : u x • A + u y • (siteBlock g_A y r)ᴴ = 0 := by
      calc u x • A + u y • (siteBlock g_A y r)ᴴ
          = ((u x • A + u y • (siteBlock g_A y r)ᴴ) * U) * Uᴴ := by
              rw [Matrix.mul_assoc, hUr, Matrix.mul_one]
        _ = 0 := by rw [hMulU, Matrix.zero_mul]
    have hNeg := eq_neg_of_add_eq_zero_right hEq0
    have hSc := congrArg (fun M => (u y)⁻¹ • M) hNeg
    simp only [smul_smul, inv_mul_cancel₀ huy, one_smul, smul_neg] at hSc
    rw [hSc, ← neg_smul, div_eq_inv_mul]
  obtain ⟨Ainv, hAinv⟩ := hInvA
  let W : Gate B := localLiftB g_B * localLiftA g_A
  have hWmem : W ∈ ctx.G := ctx.hG_mul _ hgB _ hgA
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single k₀ r (1 : ℂ)) :=
    (single_nonEdge_mem_kernel_and_sectorPure ctx H hk (Ne.symm hrk) (hIsoIn r hrk)).1
  have hWk0 : ∀ p : Label B,
      matterBlock W p k₀ = (u x • U) ⊗ₖ siteBlock g_B p x + (u y • U) ⊗ₖ siteBlock g_B p y := by
    intro p
    rw [matterBlock_mul_eq, ← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Label B)))]
    · rw [Finset.sum_pair hxy, matterBlock_localLiftB_eq, matterBlock_localLiftB_eq,
        matterBlock_localLiftA_eq, matterBlock_localLiftA_eq, hCol x, hCol y,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    · intro q _ hqNot
      have hqx : q ≠ x := fun h => hqNot (by simp [h])
      have hqy : q ≠ y := fun h => hqNot (by simp [h])
      rw [matterBlock_localLiftA_eq, hSupp q hqx hqy]
      have h0 : (0 : QMat) ⊗ₖ (1 : QMat) = 0 := by ext ⟨_, _⟩ ⟨_, _⟩; simp
      rw [h0, Matrix.mul_zero]
  have hWr : ∀ p : Label B,
      matterBlock W p r = ∑ q : Label B, siteBlock g_A q r ⊗ₖ siteBlock g_B p q := by
    intro p
    rw [matterBlock_mul_eq]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [matterBlock_localLiftB_eq, matterBlock_localLiftA_eq, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  refine ⟨u, hux, huy, hNormSum, hColNorm x, hColNorm y, fun M_B E => ?_⟩
  let M_A : QMat := Ainv * E * Uᴴ
  have hAMU : A * M_A * U = E := by
    simp only [A, M_A, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (siteBlock g_A x r)ᴴ Ainv, hAinv, Matrix.one_mul, hUl, Matrix.mul_one]
  have hMem : operatorEffect W (Matrix.single k₀ r (1 : ℂ))
      ((M_A ⊗ₖ M_B) ⊗ₖ (1 : BusMat B)) ∈ operatorKernelSpan ctx :=
    Submodule.subset_span
      ⟨(⟨W, hWmem⟩, ⟨Matrix.single k₀ r (1 : ℂ), hX⟩, M_A ⊗ₖ M_B, 0), by simp⟩
  have hEval : operatorEffect W (Matrix.single k₀ r (1 : ℂ))
      ((M_A ⊗ₖ M_B) ⊗ₖ (1 : BusMat B)) =
      E ⊗ₖ (u x • (pairKraus g_B x x M_B - pairKraus g_B y y M_B) +
        u y • pairKraus g_B x y M_B - ((u x * u x) / u y) • pairKraus g_B y x M_B) := by
    rw [operatorEffect_single_eval]
    have hTermP : ∀ p : Label B,
        (matterBlock W p r)ᴴ * (M_A ⊗ₖ M_B) * matterBlock W p k₀ =
          ∑ q : Label B,
            ((siteBlock g_A q r)ᴴ * M_A * (u x • U)) ⊗ₖ ((siteBlock g_B p q)ᴴ * M_B * siteBlock g_B p x) +
          ∑ q : Label B,
            ((siteBlock g_A q r)ᴴ * M_A * (u y • U)) ⊗ₖ ((siteBlock g_B p q)ᴴ * M_B * siteBlock g_B p y) := by
      intro p
      rw [hWr p, hWk0 p, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
      simp only [Matrix.mul_add, Finset.sum_add_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun q _ => ?_ <;>
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp_rw [hTermP]
    rw [Finset.sum_add_distrib]
    have hSumSwap : ∀ (z : Label B) (c_z : ℂ),
        ∑ p : Label B, ∑ q : Label B,
            ((siteBlock g_A q r)ᴴ * M_A * (c_z • U)) ⊗ₖ ((siteBlock g_B p q)ᴴ * M_B * siteBlock g_B p z) =
          ∑ q : Label B, ((siteBlock g_A q r)ᴴ * M_A * (c_z • U)) ⊗ₖ pairKraus g_B q z M_B := by
      intro z c_z
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [pairKraus, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
    rw [hSumSwap x (u x), hSumSwap y (u y)]
    -- Drop `q ∉ {x, y}` because `siteBSubgroupSpan ctx = ⊥` kills `pairKraus g_B q x M_B` and `pairKraus g_B q y M_B`!
    have hDropX : ∑ q : Label B, ((siteBlock g_A q r)ᴴ * M_A * (u x • U)) ⊗ₖ pairKraus g_B q x M_B =
        ((siteBlock g_A x r)ᴴ * M_A * (u x • U)) ⊗ₖ pairKraus g_B x x M_B +
        ((siteBlock g_A y r)ᴴ * M_A * (u x • U)) ⊗ₖ pairKraus g_B y x M_B := by
      rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Label B)))]
      · rw [Finset.sum_pair hxy]
      · intro q _ hqNot
        have hqx : q ≠ x := fun h => hqNot (by simp [h])
        have hqy : q ≠ y := fun h => hqNot (by simp [h])
        rw [pairKraus_eq_zero_of_siteBSubgroupSpan_eq_bot ctx H hk hBotB hgB hqx (hCompOut q hqx hqy).1 M_B]
        ext ⟨_, _⟩ ⟨_, _⟩; simp
    have hDropY : ∑ q : Label B, ((siteBlock g_A q r)ᴴ * M_A * (u y • U)) ⊗ₖ pairKraus g_B q y M_B =
        ((siteBlock g_A x r)ᴴ * M_A * (u y • U)) ⊗ₖ pairKraus g_B x y M_B +
        ((siteBlock g_A y r)ᴴ * M_A * (u y • U)) ⊗ₖ pairKraus g_B y y M_B := by
      rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Label B)))]
      · rw [Finset.sum_pair hxy]
      · intro q _ hqNot
        have hqx : q ≠ x := fun h => hqNot (by simp [h])
        have hqy : q ≠ y := fun h => hqNot (by simp [h])
        rw [pairKraus_eq_zero_of_siteBSubgroupSpan_eq_bot ctx H hk hBotB hgB hqy (hCompOut q hqx hqy).2 M_B]
        ext ⟨_, _⟩ ⟨_, _⟩; simp
    rw [hDropX, hDropY, hElimY]
    have hAx : ∀ c : ℂ, (siteBlock g_A x r)ᴴ * M_A * (c • U) = c • E := fun c => by
      rw [Matrix.mul_smul]; exact congrArg (c • ·) hAMU
    have hAy : ∀ c : ℂ, (-(u x / u y) • A) * M_A * (c • U) = (-(u x / u y) * c) • E := fun c => by
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hAMU]
    rw [hAx (u x), hAy (u x), hAx (u y), hAy (u y)]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      smul_eq_mul]
    field_simp [huy]
    ring
  rwa [hEval] at hMem

/-- **ALL-CLOCK CROSS-SITE `Φ_{g_A, u}` FULL-SLICE CAPTURE (`S11-CrossSite-Phi-A`, Exact Site-A Mirror):** -/
theorem mixed_isolated_col_crossSite_phi_mem_fullSliceA
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBotA : siteASubgroupSpan ctx = ⊥) (hBotB : siteBSubgroupSpan ctx = ⊥)
    {g_A g_B : SiteGate B} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x y : Label B} (hxy : x ≠ y)
    (hCompOut : ∀ q : Label B, q ≠ x → q ≠ y → H q x = 0 ∧ H q y = 0)
    (k₀ : Label B)
    (hIsoOut : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0)
    (hIsoIn : ∀ r : Label B, r ≠ k₀ → H r k₀ = 0)
    (hxk : siteBlock g_B x k₀ ≠ 0) (hyk : siteBlock g_B y k₀ ≠ 0)
    (hSupp : ∀ p : Label B, p ≠ x → p ≠ y → siteBlock g_B p k₀ = 0)
    {r : Label B} (hrk : r ≠ k₀)
    (hInvB : ∃ Binv : QMat, (siteBlock g_B x r)ᴴ * Binv = 1) :
    ∃ (u : Label B → ℂ),
      u x ≠ 0 ∧ u y ≠ 0 ∧ Complex.normSq (u x) + Complex.normSq (u y) = 1 ∧
      Complex.normSq (u x) = ∑ a : Qubit, Complex.normSq (g_B (a, x) (0, k₀)) ∧
      Complex.normSq (u y) = ∑ a : Qubit, Complex.normSq (g_B (a, y) (0, k₀)) ∧
      ∀ M_A : QMat,
        u x • (pairKraus g_A x x M_A - pairKraus g_A y y M_A) +
          u y • pairKraus g_A x y M_A -
          ((u x * u x) / u y) • pairKraus g_A y x M_A ∈ fullSliceASpan ctx := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  obtain ⟨u, hux, huy, hNorm, hNx, hNy, hMem⟩ :=
    mixed_isolated_col_crossSite_phi_mem_fullSliceB ctx.swap H hkSw hBotB hBotA
      ((localLiftA_mem_G_swap_iff ctx g_B).mpr hgB)
      ((localLiftB_mem_G_swap_iff ctx g_A).mpr hgA)
      hxy hCompOut k₀ hIsoOut hIsoIn hxk hyk hSupp hrk hInvB
  refine ⟨u, hux, huy, hNorm, hNx, hNy, fun M_A => ?_⟩
  have h := hMem M_A
  rwa [fullSliceBSpan_eq_fullSliceASpan_swap, qctx_swap_swap] at h

/-- **ALL-CLOCK `r_op = 4` CROSS-SITE ADJOINT-SYMMETRY IDENTITIES (`S11-CrossSite-Symm-A`, RESONANT & NON-RESONANT!):**
At `operatorSchmidtRank ctx = 4`, `Φ_{g_B, u}(M_B) = 0` for all `M_B`; combining `Φ(M_B) = 0` with
`(Φ(M_Bᴴ))ᴴ = 0` and `‖u x‖² + ‖u y‖² = 1` eliminates `K_{xx} - K_{yy}` and forces BOTH:
1. `(star (u x) * u y) • pairKraus g_B x y M_B = (u x * star (u y)) • pairKraus g_B y x M_B`, AND
2. `u x • (pairKraus g_B x x M_B - pairKraus g_B y y M_B) + (((Complex.normSq (u y) - Complex.normSq (u x) : ℝ) : ℂ) / star (u y)) • pairKraus g_B x y M_B = 0`! -/
theorem mixed_isolated_col_r4_crossSite_symm_identities_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g_A g_B : SiteGate B} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x y : Label B} (hxy : x ≠ y)
    (hCompOut : ∀ q : Label B, q ≠ x → q ≠ y → H q x = 0 ∧ H q y = 0)
    (k₀ : Label B)
    (hIsoOut : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0)
    (hIsoIn : ∀ r : Label B, r ≠ k₀ → H r k₀ = 0)
    (hxk : siteBlock g_A x k₀ ≠ 0) (hyk : siteBlock g_A y k₀ ≠ 0)
    (hSupp : ∀ p : Label B, p ≠ x → p ≠ y → siteBlock g_A p k₀ = 0)
    {r : Label B} (hrk : r ≠ k₀)
    (hInvA : ∃ Ainv : QMat, (siteBlock g_A x r)ᴴ * Ainv = 1) :
    ∃ (u : Label B → ℂ),
      u x ≠ 0 ∧ u y ≠ 0 ∧ Complex.normSq (u x) + Complex.normSq (u y) = 1 ∧
      Complex.normSq (u x) = ∑ a : Qubit, Complex.normSq (g_A (a, x) (0, k₀)) ∧
      Complex.normSq (u y) = ∑ a : Qubit, Complex.normSq (g_A (a, y) (0, k₀)) ∧
      (∀ M_B : QMat,
        (star (u x) * u y) • pairKraus g_B x y M_B =
          (u x * star (u y)) • pairKraus g_B y x M_B) ∧
      (∀ M_B : QMat,
        u x • (pairKraus g_B x x M_B - pairKraus g_B y y M_B) +
          (((Complex.normSq (u y) - Complex.normSq (u x) : ℝ) : ℂ) / star (u y)) •
            pairKraus g_B x y M_B = 0) := by
  have hBotA : siteASubgroupSpan ctx = ⊥ := by
    have hLe := siteASubgroupSpan_finrank_add_opSchmidtRank_le_four ctx
    rw [hFull] at hLe; exact Submodule.finrank_eq_zero.mp (by omega)
  have hBotB : siteBSubgroupSpan ctx = ⊥ := by
    have hLe := siteASubgroupSpan_finrank_add_opSchmidtRank_le_four ctx.swap
    rw [operatorSchmidtRank_swap_eq, hFull] at hLe
    change siteASubgroupSpan ctx.swap = ⊥
    exact Submodule.finrank_eq_zero.mp (by omega)
  obtain ⟨u, hux, huy, hNorm, hNx, hNy, hMem⟩ :=
    mixed_isolated_col_crossSite_phi_mem_fullSliceB ctx H hk hBotA hBotB hgA hgB
      hxy hCompOut k₀ hIsoOut hIsoIn hxk hyk hSupp hrk hInvA
  have hPhi0 : ∀ M_B : QMat,
      u x • (pairKraus g_B x x M_B - pairKraus g_B y y M_B) +
        u y • pairKraus g_B x y M_B -
        ((u x * u x) / u y) • pairKraus g_B y x M_B = 0 := by
    intro M_B
    by_contra hne
    exact ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceB_canon ctx hFull (hMem M_B) hne
  have hStarUy : star (u y) ≠ 0 := star_ne_zero.mpr huy
  have hNormC : u x * star (u x) + u y * star (u y) = 1 := by
    have h1 := congrArg (fun r : ℝ => (r : ℂ)) hNorm
    simp only [Complex.ofReal_add, Complex.ofReal_one] at h1
    simpa [Complex.star_def, Complex.mul_conj] using h1
  have hSymm : ∀ M_B : QMat,
      (star (u x) * u y) • pairKraus g_B x y M_B =
        (u x * star (u y)) • pairKraus g_B y x M_B := by
    intro M_B
    have h1 := hPhi0 M_B
    have h2 := congrArg Matrix.conjTranspose (hPhi0 M_Bᴴ)
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_zero, pairKraus_conjTranspose_eq, Matrix.conjTranspose_conjTranspose] at h2
    have hComb : star (u x) • (u x • (pairKraus g_B x x M_B - pairKraus g_B y y M_B) +
        u y • pairKraus g_B x y M_B - ((u x * u x) / u y) • pairKraus g_B y x M_B) -
      u x • (star (u x) • (pairKraus g_B x x M_B - pairKraus g_B y y M_B) +
        star (u y) • pairKraus g_B y x M_B - star ((u x * u x) / u y) • pairKraus g_B x y M_B) = 0 := by
      rw [h1, h2, smul_zero, smul_zero, sub_self]
    have hEq : ((star (u x) * u y + u x * star ((u x * u x) / u y)) • pairKraus g_B x y M_B) -
        ((star (u x) * ((u x * u x) / u y) + u x * star (u y)) • pairKraus g_B y x M_B) = 0 := by
      ext a b
      have hE := congrFun (congrFun hComb a) b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul] at hE ⊢
      linear_combination hE
    have hC1 : star (u x) * u y + u x * star ((u x * u x) / u y) = star (u x) / star (u y) := by
      simp only [Complex.star_def, map_div₀, map_mul]
      have hStarUy' : starRingEnd ℂ (u y) ≠ 0 := hStarUy
      have hNormC' : u x * starRingEnd ℂ (u x) + u y * starRingEnd ℂ (u y) = 1 := hNormC
      field_simp [hStarUy']
      linear_combination (starRingEnd ℂ (u x)) * hNormC'
    have hC2 : star (u x) * ((u x * u x) / u y) + u x * star (u y) = u x / u y := by
      calc star (u x) * ((u x * u x) / u y) + u x * star (u y)
          = u x * (u x * star (u x) + u y * star (u y)) / u y := by field_simp [huy]
        _ = u x / u y := by rw [hNormC, mul_one]
    rw [hC1, hC2] at hEq
    have hDiff := sub_eq_zero.mp hEq
    have hMul := congrArg (fun M => (u y * star (u y)) • M) hDiff
    simp only [smul_smul] at hMul
    have hL : (u y * star (u y)) * (star (u x) / star (u y)) = star (u x) * u y := by
      field_simp [hStarUy]
    have hR : (u y * star (u y)) * (u x / u y) = u x * star (u y) := by
      field_simp [huy]
    rwa [hL, hR] at hMul
  refine ⟨u, hux, huy, hNorm, hNx, hNy, hSymm, fun M_B => ?_⟩
  have h1 := hPhi0 M_B
  have hS := hSymm M_B
  have hKyx : pairKraus g_B y x M_B = ((star (u x) * u y) / (u x * star (u y))) • pairKraus g_B x y M_B := by
    have hSc := congrArg (fun M => (u x * star (u y))⁻¹ • M) hS.symm
    have hDen : u x * star (u y) ≠ 0 := mul_ne_zero hux hStarUy
    simp only [smul_smul, inv_mul_cancel₀ hDen, one_smul] at hSc
    rw [hSc, div_eq_inv_mul]
  rw [hKyx, smul_smul] at h1
  have hCoeff : u y - ((u x * u x) / u y) * ((star (u x) * u y) / (u x * star (u y))) =
      (((Complex.normSq (u y) - Complex.normSq (u x) : ℝ) : ℂ) / star (u y)) := by
    rw [Complex.ofReal_sub, ← Complex.mul_conj (u y), ← Complex.mul_conj (u x)]
    simp only [← Complex.star_def]
    field_simp [hux, huy, hStarUy]
  ext a b
  have hE := congrFun (congrFun h1 a) b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
    smul_eq_mul] at hE ⊢
  rw [← hCoeff]
  linear_combination hE

/-- **ALL-CLOCK `r_op = 4` CROSS-SITE ADJOINT-SYMMETRY IDENTITIES (`S11-CrossSite-Symm-B`, Exact Site-B Mirror):** -/
theorem mixed_isolated_col_r4_crossSite_symm_identities_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g_A g_B : SiteGate B} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x y : Label B} (hxy : x ≠ y)
    (hCompOut : ∀ q : Label B, q ≠ x → q ≠ y → H q x = 0 ∧ H q y = 0)
    (k₀ : Label B)
    (hIsoOut : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0)
    (hIsoIn : ∀ r : Label B, r ≠ k₀ → H r k₀ = 0)
    (hxk : siteBlock g_B x k₀ ≠ 0) (hyk : siteBlock g_B y k₀ ≠ 0)
    (hSupp : ∀ p : Label B, p ≠ x → p ≠ y → siteBlock g_B p k₀ = 0)
    {r : Label B} (hrk : r ≠ k₀)
    (hInvB : ∃ Binv : QMat, (siteBlock g_B x r)ᴴ * Binv = 1) :
    ∃ (u : Label B → ℂ),
      u x ≠ 0 ∧ u y ≠ 0 ∧ Complex.normSq (u x) + Complex.normSq (u y) = 1 ∧
      Complex.normSq (u x) = ∑ a : Qubit, Complex.normSq (g_B (a, x) (0, k₀)) ∧
      Complex.normSq (u y) = ∑ a : Qubit, Complex.normSq (g_B (a, y) (0, k₀)) ∧
      (∀ M_A : QMat,
        (star (u x) * u y) • pairKraus g_A x y M_A =
          (u x * star (u y)) • pairKraus g_A y x M_A) ∧
      (∀ M_A : QMat,
        u x • (pairKraus g_A x x M_A - pairKraus g_A y y M_A) +
          (((Complex.normSq (u y) - Complex.normSq (u x) : ℝ) : ℂ) / star (u y)) •
            pairKraus g_A x y M_A = 0) := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact mixed_isolated_col_r4_crossSite_symm_identities_A ctx.swap H hkSw
    (by rw [operatorSchmidtRank_swap_eq, hFull])
    ((localLiftA_mem_G_swap_iff ctx g_B).mpr hgB)
    ((localLiftB_mem_G_swap_iff ctx g_A).mpr hgA)
    hxy hCompOut k₀ hIsoOut hIsoIn hxk hyk hSupp hrk hInvB

/-- **ALL-CLOCK `r_op = 4` RESONANT/NON-RESONANT CLOSURE (Opposite-Site Double-Zero with Distinct Diagonal Blocks A):**
Works for **EVERY clock** (including strictly resonant clocks `η = ζ = -1`!), balanced OR unbalanced! -/
theorem mixed_isolated_col_r4_false_of_oppSite_doubleZero_distinct_diag_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g_A g_B : SiteGate B} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x y : Label B} (hxy : x ≠ y)
    (hCompOut : ∀ q : Label B, q ≠ x → q ≠ y → H q x = 0 ∧ H q y = 0)
    (k₀ : Label B)
    (hIsoOut : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0)
    (hIsoIn : ∀ r : Label B, r ≠ k₀ → H r k₀ = 0)
    (hxk : siteBlock g_A x k₀ ≠ 0) (hyk : siteBlock g_A y k₀ ≠ 0)
    (hSupp : ∀ p : Label B, p ≠ x → p ≠ y → siteBlock g_A p k₀ = 0)
    {r : Label B} (hrk : r ≠ k₀)
    (hInvA : ∃ Ainv : QMat, (siteBlock g_A x r)ᴴ * Ainv = 1)
    {M_B : QMat} (hKxy0 : pairKraus g_B x y M_B = 0)
    (hDiagNe : pairKraus g_B x x M_B ≠ pairKraus g_B y y M_B) :
    False := by
  obtain ⟨u, hux, _, _, _, _, _, hDiag⟩ :=
    mixed_isolated_col_r4_crossSite_symm_identities_A ctx H hk hFull hgA hgB
      hxy hCompOut k₀ hIsoOut hIsoIn hxk hyk hSupp hrk hInvA
  have h0 := hDiag M_B
  rw [hKxy0, smul_zero, add_zero] at h0
  exact hDiagNe (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hux))

/-- **ALL-CLOCK `r_op = 4` RESONANT/NON-RESONANT CLOSURE (Opposite-Site Double-Zero with Distinct Diagonal Blocks B):** -/
theorem mixed_isolated_col_r4_false_of_oppSite_doubleZero_distinct_diag_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g_A g_B : SiteGate B} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x y : Label B} (hxy : x ≠ y)
    (hCompOut : ∀ q : Label B, q ≠ x → q ≠ y → H q x = 0 ∧ H q y = 0)
    (k₀ : Label B)
    (hIsoOut : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0)
    (hIsoIn : ∀ r : Label B, r ≠ k₀ → H r k₀ = 0)
    (hxk : siteBlock g_B x k₀ ≠ 0) (hyk : siteBlock g_B y k₀ ≠ 0)
    (hSupp : ∀ p : Label B, p ≠ x → p ≠ y → siteBlock g_B p k₀ = 0)
    {r : Label B} (hrk : r ≠ k₀)
    (hInvB : ∃ Binv : QMat, (siteBlock g_B x r)ᴴ * Binv = 1)
    {M_A : QMat} (hKxy0 : pairKraus g_A x y M_A = 0)
    (hDiagNe : pairKraus g_A x x M_A ≠ pairKraus g_A y y M_A) :
    False := by
  obtain ⟨u, hux, _, _, _, _, _, hDiag⟩ :=
    mixed_isolated_col_r4_crossSite_symm_identities_B ctx H hk hFull hgA hgB
      hxy hCompOut k₀ hIsoOut hIsoIn hxk hyk hSupp hrk hInvB
  have h0 := hDiag M_A
  rw [hKxy0, smul_zero, add_zero] at h0
  exact hDiagNe (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hux))

/-- **ALL-CLOCK `r_op = 4` BALANCED MIXED-ISOLATED-COL CLOSURE (`S11-Res-Balanced-DistinctDiag-A`, ZERO `pairKraus = 0` Needed!):**
When column `k₀` is balanced (`‖u x‖² = ‖u y‖²`), `pairKraus g_B x x M_B = pairKraus g_B y y M_B`
is forced for EVERY `g_B ∈ G_B` and EVERY `M_B : QMat` (even if `g_B` is entangling on `{x, y}` and
even under strictly resonant clocks)! -/
theorem mixed_isolated_col_r4_false_of_balanced_oppSite_distinct_diag_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g_A g_B : SiteGate B} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x y : Label B} (hxy : x ≠ y)
    (hCompOut : ∀ q : Label B, q ≠ x → q ≠ y → H q x = 0 ∧ H q y = 0)
    (k₀ : Label B)
    (hIsoOut : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0)
    (hIsoIn : ∀ r : Label B, r ≠ k₀ → H r k₀ = 0)
    (hxk : siteBlock g_A x k₀ ≠ 0) (hyk : siteBlock g_A y k₀ ≠ 0)
    (hSupp : ∀ p : Label B, p ≠ x → p ≠ y → siteBlock g_A p k₀ = 0)
    (hBal : ∑ a : Qubit, Complex.normSq (g_A (a, x) (0, k₀)) =
      ∑ a : Qubit, Complex.normSq (g_A (a, y) (0, k₀)))
    {r : Label B} (hrk : r ≠ k₀)
    (hInvA : ∃ Ainv : QMat, (siteBlock g_A x r)ᴴ * Ainv = 1)
    {M_B : QMat} (hDiagNe : pairKraus g_B x x M_B ≠ pairKraus g_B y y M_B) :
    False := by
  obtain ⟨u, hux, _, _, hNx, hNy, _, hDiag⟩ :=
    mixed_isolated_col_r4_crossSite_symm_identities_A ctx H hk hFull hgA hgB
      hxy hCompOut k₀ hIsoOut hIsoIn hxk hyk hSupp hrk hInvA
  have hEqN : Complex.normSq (u y) - Complex.normSq (u x) = 0 := by linarith
  have h0 := hDiag M_B
  rw [hEqN] at h0
  simp only [Complex.ofReal_zero, zero_div, zero_smul, add_zero] at h0
  exact hDiagNe (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hux))

/-- **ALL-CLOCK `r_op = 4` BALANCED MIXED-ISOLATED-COL CLOSURE (`S11-Res-Balanced-DistinctDiag-B`, Exact Site-B Mirror):** -/
theorem mixed_isolated_col_r4_false_of_balanced_oppSite_distinct_diag_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g_A g_B : SiteGate B} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x y : Label B} (hxy : x ≠ y)
    (hCompOut : ∀ q : Label B, q ≠ x → q ≠ y → H q x = 0 ∧ H q y = 0)
    (k₀ : Label B)
    (hIsoOut : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0)
    (hIsoIn : ∀ r : Label B, r ≠ k₀ → H r k₀ = 0)
    (hxk : siteBlock g_B x k₀ ≠ 0) (hyk : siteBlock g_B y k₀ ≠ 0)
    (hSupp : ∀ p : Label B, p ≠ x → p ≠ y → siteBlock g_B p k₀ = 0)
    (hBal : ∑ a : Qubit, Complex.normSq (g_B (a, x) (0, k₀)) =
      ∑ a : Qubit, Complex.normSq (g_B (a, y) (0, k₀)))
    {r : Label B} (hrk : r ≠ k₀)
    (hInvB : ∃ Binv : QMat, (siteBlock g_B x r)ᴴ * Binv = 1)
    {M_A : QMat} (hDiagNe : pairKraus g_A x x M_A ≠ pairKraus g_A y y M_A) :
    False := by
  obtain ⟨u, hux, _, _, hNx, hNy, _, hDiag⟩ :=
    mixed_isolated_col_r4_crossSite_symm_identities_B ctx H hk hFull hgA hgB
      hxy hCompOut k₀ hIsoOut hIsoIn hxk hyk hSupp hrk hInvB
  have hEqN : Complex.normSq (u y) - Complex.normSq (u x) = 0 := by linarith
  have h0 := hDiag M_A
  rw [hEqN] at h0
  simp only [Complex.ofReal_zero, zero_div, zero_smul, add_zero] at h0
  exact hDiagNe (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hux))

/-- **ALL-CLOCK `r_op = 4` UNBALANCED MIXED-ISOLATED-COL CLOSURE (`S11-Res-Unbalanced-Entangling-A`, ALL Clocks!):**
When column `k₀` is unbalanced (`‖u x‖² ≠ ‖u y‖²`), any opposite-site `g_B ∈ G_B` with
`pairKraus g_B x x M_B = pairKraus g_B y y M_B` and `pairKraus g_B x y M_B ≠ 0` yields `False`! -/
theorem mixed_isolated_col_r4_false_of_unbalanced_oppSite_diag_eq_entangling_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g_A g_B : SiteGate B} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x y : Label B} (hxy : x ≠ y)
    (hCompOut : ∀ q : Label B, q ≠ x → q ≠ y → H q x = 0 ∧ H q y = 0)
    (k₀ : Label B)
    (hIsoOut : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0)
    (hIsoIn : ∀ r : Label B, r ≠ k₀ → H r k₀ = 0)
    (hxk : siteBlock g_A x k₀ ≠ 0) (hyk : siteBlock g_A y k₀ ≠ 0)
    (hSupp : ∀ p : Label B, p ≠ x → p ≠ y → siteBlock g_A p k₀ = 0)
    (hUnbal : ∑ a : Qubit, Complex.normSq (g_A (a, x) (0, k₀)) ≠
      ∑ a : Qubit, Complex.normSq (g_A (a, y) (0, k₀)))
    {r : Label B} (hrk : r ≠ k₀)
    (hInvA : ∃ Ainv : QMat, (siteBlock g_A x r)ᴴ * Ainv = 1)
    {M_B : QMat} (hDiagEq : pairKraus g_B x x M_B = pairKraus g_B y y M_B)
    (hEnt : pairKraus g_B x y M_B ≠ 0) :
    False := by
  obtain ⟨u, _, huy, _, hNx, hNy, _, hDiag⟩ :=
    mixed_isolated_col_r4_crossSite_symm_identities_A ctx H hk hFull hgA hgB
      hxy hCompOut k₀ hIsoOut hIsoIn hxk hyk hSupp hrk hInvA
  have hNeN : Complex.normSq (u y) - Complex.normSq (u x) ≠ 0 := by
    intro h0; apply hUnbal; linarith
  have h0 := hDiag M_B
  rw [hDiagEq, sub_self, smul_zero, zero_add] at h0
  have hCoeffNe : (((Complex.normSq (u y) - Complex.normSq (u x) : ℝ) : ℂ) / star (u y)) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr hNeN) (star_ne_zero.mpr huy)
  exact hEnt ((smul_eq_zero.mp h0).resolve_left hCoeffNe)

/-- **ALL-CLOCK `r_op = 4` UNBALANCED MIXED-ISOLATED-COL CLOSURE (`S11-Res-Unbalanced-Entangling-B`, Exact Site-B Mirror):** -/
theorem mixed_isolated_col_r4_false_of_unbalanced_oppSite_diag_eq_entangling_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g_A g_B : SiteGate B} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x y : Label B} (hxy : x ≠ y)
    (hCompOut : ∀ q : Label B, q ≠ x → q ≠ y → H q x = 0 ∧ H q y = 0)
    (k₀ : Label B)
    (hIsoOut : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0)
    (hIsoIn : ∀ r : Label B, r ≠ k₀ → H r k₀ = 0)
    (hxk : siteBlock g_B x k₀ ≠ 0) (hyk : siteBlock g_B y k₀ ≠ 0)
    (hSupp : ∀ p : Label B, p ≠ x → p ≠ y → siteBlock g_B p k₀ = 0)
    (hUnbal : ∑ a : Qubit, Complex.normSq (g_B (a, x) (0, k₀)) ≠
      ∑ a : Qubit, Complex.normSq (g_B (a, y) (0, k₀)))
    {r : Label B} (hrk : r ≠ k₀)
    (hInvB : ∃ Binv : QMat, (siteBlock g_B x r)ᴴ * Binv = 1)
    {M_A : QMat} (hDiagEq : pairKraus g_A x x M_A = pairKraus g_A y y M_A)
    (hEnt : pairKraus g_A x y M_A ≠ 0) :
    False := by
  obtain ⟨u, _, huy, _, hNx, hNy, _, hDiag⟩ :=
    mixed_isolated_col_r4_crossSite_symm_identities_B ctx H hk hFull hgA hgB
      hxy hCompOut k₀ hIsoOut hIsoIn hxk hyk hSupp hrk hInvB
  have hNeN : Complex.normSq (u y) - Complex.normSq (u x) ≠ 0 := by
    intro h0; apply hUnbal; linarith
  have h0 := hDiag M_A
  rw [hDiagEq, sub_self, smul_zero, zero_add] at h0
  have hCoeffNe : (((Complex.normSq (u y) - Complex.normSq (u x) : ℝ) : ℂ) / star (u y)) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr hNeN) (star_ne_zero.mpr huy)
  exact hEnt ((smul_eq_zero.mp h0).resolve_left hCoeffNe)

end AllClockMixedIsolatedCol

/-! ## Section 2: Uniform Multi-Edge `r_op ∈ {3, 4}` Word-Level Closures (`m * K_2`, `K_3`, `K_n`, General `H`) -/

section MultiEdgeUniform

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **UNIVERSAL MULTI-EDGE EDGE-DIFFERENCE `pairKraus` PROPORTIONALITY (`S11-EdgeDiff-Prop-A`, Arbitrary `H`!):**
For ANY multi-edge graph `H` (`∀ i, H i i = 0`) and ANY two directed edges `(x₁, y₁), (x₂, y₂)`
(`x₁ ≠ y₁, x₂ ≠ y₂`), under `siteASubgroupSpan ctx = ⊥`, the kernel probe
`H y₂ x₂ • E_{x₁, y₁} - H y₁ x₁ • E_{x₂, y₂} ∈ InQuantumShadowKernel` forces
`H y₂ x₂ • pairKraus g y₁ x₁ Z = H y₁ x₁ • pairKraus g y₂ x₂ Z` for EVERY `localLiftA g ∈ ctx.G`
and EVERY `Z : QMat`! -/
theorem multiEdge_edge_diff_pairKraus_proportional_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteASubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x₁ y₁ x₂ y₂ : Label B} (h1 : x₁ ≠ y₁) (h2 : x₂ ≠ y₂) (Z : QMat) :
    H y₂ x₂ • pairKraus g y₁ x₁ Z = H y₁ x₁ • pairKraus g y₂ x₂ Z := by
  let X : BusMat B := H y₂ x₂ • Matrix.single x₁ y₁ (1 : ℂ) - H y₁ x₁ • Matrix.single x₂ y₂ (1 : ℂ)
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    rw [hk]
    refine ⟨fun i => ?_, ?_⟩
    · simp only [X, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      have h1' : ¬ (x₁ = i ∧ y₁ = i) := fun ⟨ha, hb⟩ => h1 (ha.trans hb.symm)
      have h2' : ¬ (x₂ = i ∧ y₂ = i) := fun ⟨ha, hb⟩ => h2 (ha.trans hb.symm)
      simp [h1', h2']
    · have hTrSingle : ∀ a b : Label B, (H * Matrix.single a b (1 : ℂ)).trace = H b a := by
        intro a b
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro k _ hka; simp [Ne.symm hka]
          · simp
        · intro k _ hkb; exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hkb]
        · simp
      simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul, hTrSingle]
      ring
  have hgH : localLiftA gᴴ ∈ ctx.G := localLiftA_adj_mem_G ctx g hg
  have hMem := orderKraus_total_mem_siteASubgroupSpan ctx gᴴ hgH X hX Z
  rw [hBot] at hMem
  have hZero : orderKrausMap gᴴ X 0 Z + orderKrausMap gᴴ X 1 Z = 0 := by simpa using hMem
  have hEval : orderKrausMap gᴴ X 0 Z + orderKrausMap gᴴ X 1 Z =
      H y₂ x₂ • pairKraus g y₁ x₁ Z - H y₁ x₁ • pairKraus g y₂ x₂ Z := by
    rw [orderKraus_total_adj_eq_sum_pairKraus]
    simp only [X, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_smul,
      Finset.sum_sub_distrib]
    have hS : ∀ (c : ℂ) (a b : Label B),
        ∑ i : Label B, ∑ j : Label B, (c * Matrix.single a b (1 : ℂ) i j) • pairKraus g j i Z =
          c • pairKraus g b a Z := by
      intro c a b
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hjb; simp [Ne.symm hjb]
        · simp
      · intro i _ hia; exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hia]
      · simp
    rw [hS (H y₂ x₂) x₁ y₁, hS (H y₁ x₁) x₂ y₂]
  rw [hEval] at hZero
  exact sub_eq_zero.mp hZero

/-- **UNIVERSAL MULTI-EDGE EDGE-DIFFERENCE `pairKraus` PROPORTIONALITY (`S11-EdgeDiff-Prop-B`, Exact Site-B Mirror):** -/
theorem multiEdge_edge_diff_pairKraus_proportional_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteBSubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {x₁ y₁ x₂ y₂ : Label B} (h1 : x₁ ≠ y₁) (h2 : x₂ ≠ y₂) (Z : QMat) :
    H y₂ x₂ • pairKraus g y₁ x₁ Z = H y₁ x₁ • pairKraus g y₂ x₂ Z := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact multiEdge_edge_diff_pairKraus_proportional_A ctx.swap H hkSw hBot
    ((localLiftA_mem_G_swap_iff ctx g).mpr hg) h1 h2 Z

/-- **UNIVERSAL MULTI-EDGE DOUBLE-ZERO TRANSFER & CLIQUE SUPPORT (`S11-DoubleZero-Transfer-A`, Arbitrary `H`!):**
Under `siteASubgroupSpan ctx = ⊥`, if `localLiftA g ∈ ctx.G` is double-zero on EVEN ONE edge
`(x₀, y₀)` (`x₀ ≠ y₀, H x₀ y₀ ≠ 0, H y₀ x₀ ≠ 0`), then `g` is double-zero on EVERY edge `(x, y)`
of `H` (`x ≠ y, H x y ≠ 0, H y x ≠ 0`) AND every row & column of `g` is supported on a CLIQUE of `G_H`! -/
theorem multiEdge_doubleZero_one_edge_transfers_all_edges_and_clique_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteASubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x₀ y₀ : Label B} (hxy0 : x₀ ≠ y₀) (he0 : H x₀ y₀ ≠ 0)
    (hZero : ∀ Z : QMat, pairKraus g x₀ y₀ Z = 0)
    (hZeroH : ∀ Z : QMat, pairKraus gᴴ x₀ y₀ Z = 0) :
    (∀ x y : Label B, x ≠ y → H x y ≠ 0 → H y x ≠ 0 →
      (∀ Z : QMat, pairKraus g x y Z = 0) ∧ (∀ Z : QMat, pairKraus gᴴ x y Z = 0)) ∧
    (∀ p i j : Label B, i ≠ j → H j i = 0 → siteBlock g p i = 0 ∨ siteBlock g p j = 0) ∧
    (∀ k p q : Label B, p ≠ q → H q p = 0 → siteBlock g p k = 0 ∨ siteBlock g q k = 0) := by
  have hgH : localLiftA gᴴ ∈ ctx.G := localLiftA_adj_mem_G ctx g hg
  have hClique := multiEdge_doubleZero_all_rows_and_cols_clique_A ctx H hk hBot hg hxy0 he0 hZero hZeroH
  refine ⟨fun x y hxy _ _ => ⟨fun Z => ?_, fun Z => ?_⟩, hClique.1, hClique.2⟩
  · have hEq := multiEdge_edge_diff_pairKraus_proportional_A ctx H hk hBot hg (Ne.symm hxy) (Ne.symm hxy0) Z
    rw [hZero Z, smul_zero] at hEq
    exact (smul_eq_zero.mp hEq).resolve_left he0
  · have hEq := multiEdge_edge_diff_pairKraus_proportional_A ctx H hk hBot hgH (Ne.symm hxy) (Ne.symm hxy0) Z
    rw [hZeroH Z, smul_zero] at hEq
    exact (smul_eq_zero.mp hEq).resolve_left he0

/-- **UNIVERSAL MULTI-EDGE DOUBLE-ZERO TRANSFER & CLIQUE SUPPORT (`S11-DoubleZero-Transfer-B`, Exact Site-B Mirror):** -/
theorem multiEdge_doubleZero_one_edge_transfers_all_edges_and_clique_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteBSubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {x₀ y₀ : Label B} (hxy0 : x₀ ≠ y₀) (he0 : H x₀ y₀ ≠ 0)
    (hZero : ∀ Z : QMat, pairKraus g x₀ y₀ Z = 0)
    (hZeroH : ∀ Z : QMat, pairKraus gᴴ x₀ y₀ Z = 0) :
    (∀ x y : Label B, x ≠ y → H x y ≠ 0 → H y x ≠ 0 →
      (∀ Z : QMat, pairKraus g x y Z = 0) ∧ (∀ Z : QMat, pairKraus gᴴ x y Z = 0)) ∧
    (∀ p i j : Label B, i ≠ j → H j i = 0 → siteBlock g p i = 0 ∨ siteBlock g p j = 0) ∧
    (∀ k p q : Label B, p ≠ q → H q p = 0 → siteBlock g p k = 0 ∨ siteBlock g q k = 0) := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact multiEdge_doubleZero_one_edge_transfers_all_edges_and_clique_A ctx.swap H hkSw hBot
    ((localLiftA_mem_G_swap_iff ctx g).mpr hg) hxy0 he0 hZero hZeroH

/-- **ARBITRARY MULTI-EDGE WORD-PRESERVING CROSS-EDGE CLOSURE (`S11-MultiEdge-AllPreserve`, Covers `m * K_2`, `K_3`, `K_n`, ANY `H`, ALL `r_op`!):**
On ANY graph `H` (ZERO `hSingle`, ZERO `r_op` restriction, ZERO manual witnesses!), if every letter
of `word` preserves a cross-order edge `{x, y}` (`x.1 = 0, y.1 = 1, H x y ≠ 0`), then `False`! -/
theorem multiEdge_word_false_of_all_preserve_cross_edge
    (ctx : QuantumContext B) (H : BusMat B) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (x y : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hAllPres : ∀ l ∈ word, LetterPreservesSet ({x, y} : Set (Label B)) l) :
    False :=
  singleEdge_false_of_all_letters_preserve_edge ctx H hd hn hk K f hCompare
    x y hx hy he word hT hAllPres

/-- **MULTI-EDGE `K_3` / `K_n` MIXED CROSS+SAME-ORDER EDGE CLOCK CAPTURE (`S11-K3-LA-D-A`, Arbitrary `r_op`!):**
On ANY multi-edge graph `H` having a cross-order edge `(x, y)` (`x.1 = 0, y.1 = 1, H y x ≠ 0`) and
a same-order edge `(u, v)` (`u ≠ v, u.1 = 1, v.1 = 1, H v u ≠ 0`) — automatic on EVERY triangle `K_3`
and EVERY `K_n` (`n ≥ 3`) with a cross-order edge! — under `siteASubgroupSpan ctx = ⊥`, evaluating
`localLiftA g * ctx.D ∈ ctx.G` on `X_diff = H v u • E_{x, y} - H y x • E_{u, v}` proves:
`((LA 1)ᴴ K LA 0) ⊗ₖ (E * C_B) - ((LA 1)ᴴ K LA 1) ⊗ₖ E ∈ operatorKernelSpan ctx`
for `K := H v u • pairKraus g y x Z`, `C_B := (LB 1)ᴴ * LB 0`, and EVERY `E : QMat`! -/
theorem multiEdge_cross_and_same_order_edge_D_opKer_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteASubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x y u v : Label B} (hxy : x ≠ y) (huv : u ≠ v)
    (hx : x.1 = 0) (hy : y.1 = 1) (hu : u.1 = 1) (hv : v.1 = 1)
    (Z E : QMat) :
    ((ctx.LA 1)ᴴ * (H v u • pairKraus g y x Z) * ctx.LA 0) ⊗ₖ (E * ((ctx.LB 1)ᴴ * ctx.LB 0)) -
      ((ctx.LA 1)ᴴ * (H v u • pairKraus g y x Z) * ctx.LA 1) ⊗ₖ E ∈ operatorKernelSpan ctx := by
  let X : BusMat B := H v u • Matrix.single x y (1 : ℂ) - H y x • Matrix.single u v (1 : ℂ)
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    rw [hk]
    refine ⟨fun i => ?_, ?_⟩
    · simp only [X, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      have h1' : ¬ (x = i ∧ y = i) := fun ⟨ha, hb⟩ => hxy (ha.trans hb.symm)
      have h2' : ¬ (u = i ∧ v = i) := fun ⟨ha, hb⟩ => huv (ha.trans hb.symm)
      simp [h1', h2']
    · have hTrSingle : ∀ a b : Label B, (H * Matrix.single a b (1 : ℂ)).trace = H b a := by
        intro a b
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro k _ hka; simp [Ne.symm hka]
          · simp
        · intro k _ hkb; exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hkb]
        · simp
      simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul, hTrSingle]
      ring
  have hProp := multiEdge_edge_diff_pairKraus_proportional_A ctx H hk hBot hg hxy huv Z
  let W : Gate B := localLiftA g * sharedTemporalOp (B := B) ctx.LA ctx.LB
  have hWmem : W ∈ ctx.G := ctx.hG_mul _ hg _ ctx.hD_mem
  let M_B : QMat := ctx.LB 1 * E * (ctx.LB 1)ᴴ
  have hMem : operatorEffect W X ((Z ⊗ₖ M_B) ⊗ₖ (1 : BusMat B)) ∈ operatorKernelSpan ctx :=
    Submodule.subset_span ⟨(⟨W, hWmem⟩, ⟨X, hX⟩, Z ⊗ₖ M_B, 0), by simp⟩
  have hOpLin : operatorEffect W X ((Z ⊗ₖ M_B) ⊗ₖ (1 : BusMat B)) =
      H v u • operatorEffect W (Matrix.single x y (1 : ℂ)) ((Z ⊗ₖ M_B) ⊗ₖ (1 : BusMat B)) -
      H y x • operatorEffect W (Matrix.single u v (1 : ℂ)) ((Z ⊗ₖ M_B) ⊗ₖ (1 : BusMat B)) := by
    simp only [X, operatorEffect, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_smul,
      Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
  have hSingleA : ∀ a b : Label B,
      operatorEffect (localLiftA g) (Matrix.single a b (1 : ℂ)) ((Z ⊗ₖ M_B) ⊗ₖ (1 : BusMat B)) =
        pairKraus g b a Z ⊗ₖ M_B := by
    intro a b
    rw [operatorEffect_single_eval]
    calc ∑ p : Label B, (matterBlock (localLiftA g) p b)ᴴ * (Z ⊗ₖ M_B) * matterBlock (localLiftA g) p a
        = ∑ p : Label B, ((siteBlock g p b)ᴴ * Z * siteBlock g p a) ⊗ₖ M_B := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [matterBlock_localLiftA_eq, matterBlock_localLiftA_eq, Matrix.conjTranspose_kronecker,
              Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
              Matrix.one_mul, Matrix.mul_one]
      _ = pairKraus g b a Z ⊗ₖ M_B := by
            ext ⟨a1, b1⟩ ⟨a2, b2⟩
            simp only [pairKraus, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  have hB11 : (ctx.LB 1)ᴴ * M_B * ctx.LB 1 = E := by
    simp only [M_B, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ctx.LB 1)ᴴ, (ctx.hLB_unit 1).1, Matrix.one_mul, Matrix.mul_one]
  have hB10 : (ctx.LB 1)ᴴ * M_B * ctx.LB 0 = E * ((ctx.LB 1)ᴴ * ctx.LB 0) := by
    simp only [M_B, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ctx.LB 1)ᴴ, (ctx.hLB_unit 1).1, Matrix.one_mul]
  rw [hOpLin, operatorEffect_mul_sharedTemporalOp_single_eq, operatorEffect_mul_sharedTemporalOp_single_eq,
    hSingleA x y, hSingleA u v, hx, hy, hu, hv,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    hB10, hB11] at hMem
  have hEq : H v u • (((ctx.LA 1)ᴴ * pairKraus g y x Z * ctx.LA 0) ⊗ₖ (E * ((ctx.LB 1)ᴴ * ctx.LB 0))) -
      H y x • (((ctx.LA 1)ᴴ * pairKraus g v u Z * ctx.LA 1) ⊗ₖ E) =
      ((ctx.LA 1)ᴴ * (H v u • pairKraus g y x Z) * ctx.LA 0) ⊗ₖ (E * ((ctx.LB 1)ᴴ * ctx.LB 0)) -
      ((ctx.LA 1)ᴴ * (H v u • pairKraus g y x Z) * ctx.LA 1) ⊗ₖ E := by
    rw [← Matrix.smul_kronecker, ← Matrix.smul_kronecker]
    congr 1
    · congr 1; simp only [Matrix.mul_smul, Matrix.smul_mul]
    · congr 1
      calc H y x • ((ctx.LA 1)ᴴ * pairKraus g v u Z * ctx.LA 1)
          = (ctx.LA 1)ᴴ * (H y x • pairKraus g v u Z) * ctx.LA 1 := by
              simp only [Matrix.mul_smul, Matrix.smul_mul]
        _ = (ctx.LA 1)ᴴ * (H v u • pairKraus g y x Z) * ctx.LA 1 := by rw [← hProp]
  rwa [hEq] at hMem

/-- **MULTI-EDGE `K_3` / `K_n` MIXED CROSS+SAME-ORDER EDGE CLOCK CAPTURE (`S11-K3-LA-D-B`, Exact Site-B Mirror):** -/
theorem multiEdge_cross_and_same_order_edge_D_opKer_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteBSubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {x y u v : Label B} (hxy : x ≠ y) (huv : u ≠ v)
    (hx : x.1 = 0) (hy : y.1 = 1) (hu : u.1 = 1) (hv : v.1 = 1)
    (Z E : QMat) :
    (E * ((ctx.LA 1)ᴴ * ctx.LA 0)) ⊗ₖ ((ctx.LB 1)ᴴ * (H v u • pairKraus g y x Z) * ctx.LB 0) -
      E ⊗ₖ ((ctx.LB 1)ᴴ * (H v u • pairKraus g y x Z) * ctx.LB 1) ∈ operatorKernelSpan ctx := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  have h := multiEdge_cross_and_same_order_edge_D_opKer_A ctx.swap H hkSw hBot
    ((localLiftA_mem_G_swap_iff ctx g).mpr hg) hxy huv hx hy hu hv Z E
  -- Transport back from `operatorKernelSpan ctx.swap` via `swapPathMatrix`!
  have hSwapMem : ∀ O ∈ operatorKernelSpan ctx.swap, swapPathMatrix O ∈ operatorKernelSpan ctx := by
    intro O hO
    have hSwapMul : ∀ A B' : Gate B, swapWholeMatrix (A * B') = swapWholeMatrix A * swapWholeMatrix B' := by
      intro A B'; ext u v
      simp only [swapWholeMatrix, Matrix.submatrix_apply, Matrix.mul_apply]
      exact (Equiv.sum_comp (swapWholeEquiv (Label B)) _).symm
    have hSwapAdj : ∀ A : Gate B, swapWholeMatrix Aᴴ = (swapWholeMatrix A)ᴴ := by
      intro A; ext u v; simp [swapWholeMatrix, Matrix.conjTranspose_apply]
    have hSwapBlk : ∀ (A : Gate B) (s r : Label B),
        swapPathMatrix (matterBlock A s r) = matterBlock (swapWholeMatrix A) s r := by
      intro A s r; ext ⟨a1, b1⟩ ⟨a2, b2⟩; rfl
    have hSwapKron : ∀ (M : Matter) (D : BusMat B),
        swapWholeMatrix (M ⊗ₖ D) = swapPathMatrix M ⊗ₖ D := by
      intro M D; ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      simp [swapWholeMatrix, swapWholeEquiv, swapPathMatrix, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply]
    have hSwapOne : swapPathMatrix (1 : Matter) = (1 : Matter) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
        simp [swapPathMatrix, Matrix.submatrix_apply, Matrix.one_apply, ha, hb]
    have hSwapAdd : ∀ A B' : Gate B, swapWholeMatrix (A + B') = swapWholeMatrix A + swapWholeMatrix B' := by
      intro A B'; ext u v; rfl
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hO
    · rintro _ ⟨⟨⟨W, hW⟩, ⟨X, hX⟩, M, d⟩, rfl⟩
      have hW' : swapWholeMatrix W ∈ ctx.G := by simpa [QuantumContext.swap] using hW
      have hX' : InQuantumShadowKernel ctx.ω.matrix ctx.T X := (inQuantumShadowKernel_swap_iff ctx X).mp hX
      have hEq : swapPathMatrix (operatorEffect W X (M ⊗ₖ (1 : BusMat B) + (1 : Matter) ⊗ₖ Matrix.diagonal d)) =
          operatorEffect (swapWholeMatrix W) X
            ((swapPathMatrix M) ⊗ₖ (1 : BusMat B) + (1 : Matter) ⊗ₖ Matrix.diagonal d) := by
        have hSumS : ∀ (f : Label B → Matter),
            swapPathMatrix (∑ r : Label B, f r) = ∑ r : Label B, swapPathMatrix (f r) := by
          intro f; ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [swapPathMatrix, Matrix.submatrix_apply, Matrix.sum_apply]
        have hSmulS : ∀ (c : ℂ) (N : Matter), swapPathMatrix (c • N) = c • swapPathMatrix N := by
          intro c N; ext ⟨a1, b1⟩ ⟨a2, b2⟩; rfl
        simp only [operatorEffect, hSumS, hSmulS]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        congr 1
        rw [hSwapBlk, hSwapMul, hSwapMul, hSwapAdj, hSwapAdd, hSwapKron, hSwapKron, hSwapOne]
      rw [hEq]
      exact Submodule.subset_span ⟨(⟨swapWholeMatrix W, hW'⟩, ⟨X, hX'⟩, swapPathMatrix M, d), rfl⟩
    · simp [swapPathMatrix]
    · intro x y _ _ hx' hy'
      have : swapPathMatrix (x + y) = swapPathMatrix x + swapPathMatrix y := by ext ⟨_, _⟩ ⟨_, _⟩; rfl
      rw [this]; exact Submodule.add_mem _ hx' hy'
    · intro c x _ hx'
      have : swapPathMatrix (c • x) = c • swapPathMatrix x := by ext ⟨_, _⟩ ⟨_, _⟩; rfl
      rw [this]; exact Submodule.smul_mem _ c hx'
  have hS := hSwapMem _ h
  have hSubSwap : ∀ A₁ B₁ A₂ B₂ : QMat,
      swapPathMatrix (A₁ ⊗ₖ B₁ - A₂ ⊗ₖ B₂) = B₁ ⊗ₖ A₁ - B₂ ⊗ₖ A₂ := by
    intro A₁ B₁ A₂ B₂; ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [swapPathMatrix, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    ring
  rwa [hSubSwap] at hS

/-- **MULTI-EDGE `K_3` / `K_n` `r_op = 4` PROPORTIONAL-SLICE DOUBLE-ZERO COLLAPSE (`S11-K3-PropCollapse-A`):**
On ANY multi-edge graph `H` with a cross-order edge `(x, y)` (`x.1 = 0, y.1 = 1`) and a same-order
edge `(u, v)` (`u ≠ v, u.1 = 1, v.1 = 1, H v u ≠ 0`) — automatic on EVERY `K_3` and `K_n` (`n ≥ 3`)
with a cross-order edge — if the two `C_B`-eigenbasis images
`M₀ := (LA 1)ᴴ * (H v u • pairKraus g y x Z) * (β 0 • LA 0 - LA 1)` and
`M₁ := (LA 1)ᴴ * (H v u • pairKraus g y x Z) * (β 1 • LA 0 - LA 1)`
are nonzero-proportional (`∃ c ≠ 0, M₁ = c • M₀`), then at `operatorSchmidtRank ctx = 4`,
**`pairKraus g y x Z = 0`**! -/
theorem multiEdge_r4_cross_and_same_order_edge_proportional_collapse_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x y u v : Label B} (hxy : x ≠ y) (huv : u ≠ v)
    (hx : x.1 = 0) (hy : y.1 = 1) (hu : u.1 = 1) (hv : v.1 = 1)
    (hHvu : H v u ≠ 0) (Z : QMat)
    (U_B : QMat) (β : Qubit → ℂ)
    (hUBl : U_Bᴴ * U_B = 1) (hUBr : U_B * U_Bᴴ = 1)
    (hCB : U_Bᴴ * ((ctx.LB 1)ᴴ * ctx.LB 0) * U_B = Matrix.diagonal β)
    (hProp : ∃ c : ℂ, c ≠ 0 ∧
      (ctx.LA 1)ᴴ * (H v u • pairKraus g y x Z) * (β 1 • ctx.LA 0 - ctx.LA 1) =
        c • ((ctx.LA 1)ᴴ * (H v u • pairKraus g y x Z) * (β 0 • ctx.LA 0 - ctx.LA 1))) :
    pairKraus g y x Z = 0 := by
  have hBotA : siteASubgroupSpan ctx = ⊥ := by
    have hLe := siteASubgroupSpan_finrank_add_opSchmidtRank_le_four ctx
    rw [hFull] at hLe; exact Submodule.finrank_eq_zero.mp (by omega)
  let C_B : QMat := (ctx.LB 1)ᴴ * ctx.LB 0
  let K : QMat := H v u • pairKraus g y x Z
  let M₀ : QMat := (ctx.LA 1)ᴴ * K * (β 0 • ctx.LA 0 - ctx.LA 1)
  let M₁ : QMat := (ctx.LA 1)ᴴ * K * (β 1 • ctx.LA 0 - ctx.LA 1)
  have hCB_eq : C_B = U_B * Matrix.diagonal β * U_Bᴴ := by
    calc C_B = U_B * (U_Bᴴ * C_B * U_B) * U_Bᴴ := by
            simp only [Matrix.mul_assoc]; rw [hUBr, Matrix.mul_one, ← Matrix.mul_assoc U_B, hUBr, Matrix.one_mul]
      _ = U_B * Matrix.diagonal β * U_Bᴴ := by rw [hCB]
  have hβ01 : β 0 ≠ β 1 := by
    intro hEq
    apply ctx.hTO_not_prop.2 (β 0)
    have hDiag : Matrix.diagonal β = β 0 • (1 : QMat) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [hEq]
    have hCsc : C_B = β 0 • (1 : QMat) := by
      rw [hCB_eq, hDiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUBr]
    calc ctx.LB 0 = (ctx.LB 1 * (ctx.LB 1)ᴴ) * ctx.LB 0 := by rw [(ctx.hLB_unit 1).2, Matrix.one_mul]
      _ = ctx.LB 1 * C_B := by simp only [C_B, Matrix.mul_assoc]
      _ = β 0 • ctx.LB 1 := by rw [hCsc, Matrix.mul_smul, Matrix.mul_one]
  have hRightEig : ∀ k l : Qubit,
      (U_B * Matrix.single k l (1 : ℂ) * U_Bᴴ) * C_B = β l • (U_B * Matrix.single k l (1 : ℂ) * U_Bᴴ) := by
    intro k l
    have hInner : Matrix.single k l (1 : ℂ) * Matrix.diagonal β = β l • Matrix.single k l (1 : ℂ) := by
      ext a b; fin_cases k <;> fin_cases l <;> fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Matrix.single_apply, Matrix.diagonal_apply]
    calc (U_B * Matrix.single k l (1 : ℂ) * U_Bᴴ) * C_B
        = U_B * (Matrix.single k l (1 : ℂ) * Matrix.diagonal β) * U_Bᴴ := by
            rw [hCB_eq]; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc U_Bᴴ U_B, hUBl, Matrix.one_mul]
      _ = β l • (U_B * Matrix.single k l (1 : ℂ) * U_Bᴴ) := by
            rw [hInner, Matrix.mul_smul, Matrix.smul_mul]
  have hBasisMem : ∀ (k l : Qubit),
      ((ctx.LA 1)ᴴ * K * (β l • ctx.LA 0 - ctx.LA 1)) ⊗ₖ
        (U_B * Matrix.single k l (1 : ℂ) * U_Bᴴ) ∈ operatorKernelSpan ctx := by
    intro k l
    let Ekl : QMat := U_B * Matrix.single k l (1 : ℂ) * U_Bᴴ
    have hM := multiEdge_cross_and_same_order_edge_D_opKer_A ctx H hk hBotA hg hxy huv hx hy hu hv Z Ekl
    rw [hRightEig k l, Matrix.kronecker_smul, ← Matrix.smul_kronecker] at hM
    have hEq : (β l • ((ctx.LA 1)ᴴ * K * ctx.LA 0)) ⊗ₖ Ekl - ((ctx.LA 1)ᴴ * K * ctx.LA 1) ⊗ₖ Ekl =
        ((ctx.LA 1)ᴴ * K * (β l • ctx.LA 0 - ctx.LA 1)) ⊗ₖ Ekl := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.mul_sub,
        Matrix.mul_smul, smul_eq_mul]
      ring
    rwa [hEq] at hM
  have hExpand : ∀ (M : QMat) (E : QMat),
      (∀ k l : Qubit, M ⊗ₖ (U_B * Matrix.single k l (1 : ℂ) * U_Bᴴ) ∈ operatorKernelSpan ctx) →
      M ⊗ₖ E ∈ operatorKernelSpan ctx := by
    intro M E hAll
    have hE : E = ∑ k : Qubit, ∑ l : Qubit,
        ((U_Bᴴ * E * U_B) k l) • (U_B * Matrix.single k l (1 : ℂ) * U_Bᴴ) := by
      have hMid : U_Bᴴ * E * U_B = ∑ k : Qubit, ∑ l : Qubit,
          ((U_Bᴴ * E * U_B) k l) • Matrix.single k l (1 : ℂ) := by
        ext a b
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro l _ hlb; simp [hlb]
          · simp
        · intro k _ hka; exact Finset.sum_eq_zero fun l _ => by simp [hka]
        · simp
      calc E = U_B * (U_Bᴴ * E * U_B) * U_Bᴴ := by
              simp only [Matrix.mul_assoc]; rw [hUBr, Matrix.mul_one, ← Matrix.mul_assoc U_B, hUBr, Matrix.one_mul]
        _ = U_B * (∑ k : Qubit, ∑ l : Qubit, ((U_Bᴴ * E * U_B) k l) • Matrix.single k l (1 : ℂ)) * U_Bᴴ := by
              rw [← hMid]
        _ = ∑ k : Qubit, ∑ l : Qubit, ((U_Bᴴ * E * U_B) k l) • (U_B * Matrix.single k l (1 : ℂ) * U_Bᴴ) := by
              simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hE]
    have hK : M ⊗ₖ (∑ k : Qubit, ∑ l : Qubit,
        ((U_Bᴴ * E * U_B) k l) • (U_B * Matrix.single k l (1 : ℂ) * U_Bᴴ)) =
        ∑ k : Qubit, ∑ l : Qubit,
          ((U_Bᴴ * E * U_B) k l) • (M ⊗ₖ (U_B * Matrix.single k l (1 : ℂ) * U_Bᴴ)) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hK]
    exact Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ =>
      (operatorKernelSpan ctx).smul_mem _ (hAll k l)
  obtain ⟨c, hc, h10⟩ := hProp
  have h10' : M₁ = c • M₀ := h10
  have hIn : M₀ ∈ fullSliceASpan ctx := fun E => hExpand M₀ E fun k l => by
    fin_cases l
    · exact hBasisMem k 0
    · have h1 := hBasisMem k 1
      change M₁ ⊗ₖ (U_B * Matrix.single k 1 (1 : ℂ) * U_Bᴴ) ∈ operatorKernelSpan ctx at h1
      rw [h10', Matrix.smul_kronecker] at h1
      have hSc := (operatorKernelSpan ctx).smul_mem c⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hSc
  have hM0_0 : M₀ = 0 := by
    by_contra hne
    exact ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceA ctx hFull hIn hne
  have hM1_0 : M₁ = 0 := by rw [h10', hM0_0, smul_zero]
  have hDiff : (β 0 - β 1) • ((ctx.LA 1)ᴴ * K * ctx.LA 0) = 0 := by
    have hSub : M₀ - M₁ = (β 0 - β 1) • ((ctx.LA 1)ᴴ * K * ctx.LA 0) := by
      simp only [M₀, M₁, Matrix.mul_sub, Matrix.mul_smul, sub_smul]
      abel
    rw [← hSub, hM0_0, hM1_0, sub_self]
  have hK0 : (ctx.LA 1)ᴴ * K * ctx.LA 0 = 0 := (smul_eq_zero.mp hDiff).resolve_left (sub_ne_zero.mpr hβ01)
  have hK : K = 0 := by
    calc K = ctx.LA 1 * ((ctx.LA 1)ᴴ * K * ctx.LA 0) * (ctx.LA 0)ᴴ := by
            simp only [Matrix.mul_assoc]
            rw [(ctx.hLA_unit 0).2, Matrix.mul_one, ← Matrix.mul_assoc (ctx.LA 1), (ctx.hLA_unit 1).2, Matrix.one_mul]
      _ = 0 := by rw [hK0, Matrix.mul_zero, Matrix.zero_mul]
  exact (smul_eq_zero.mp hK).resolve_left hHvu

/-- **MULTI-EDGE `K_3` / `K_n` `r_op = 4` PROPORTIONAL-SLICE DOUBLE-ZERO COLLAPSE (`S11-K3-PropCollapse-B`, Exact Site-B Mirror):** -/
theorem multiEdge_r4_cross_and_same_order_edge_proportional_collapse_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {x y u v : Label B} (hxy : x ≠ y) (huv : u ≠ v)
    (hx : x.1 = 0) (hy : y.1 = 1) (hu : u.1 = 1) (hv : v.1 = 1)
    (hHvu : H v u ≠ 0) (Z : QMat)
    (U_A : QMat) (α : Qubit → ℂ)
    (hUAl : U_Aᴴ * U_A = 1) (hUAr : U_A * U_Aᴴ = 1)
    (hCA : U_Aᴴ * ((ctx.LA 1)ᴴ * ctx.LA 0) * U_A = Matrix.diagonal α)
    (hProp : ∃ c : ℂ, c ≠ 0 ∧
      (ctx.LB 1)ᴴ * (H v u • pairKraus g y x Z) * (α 1 • ctx.LB 0 - ctx.LB 1) =
        c • ((ctx.LB 1)ᴴ * (H v u • pairKraus g y x Z) * (α 0 • ctx.LB 0 - ctx.LB 1))) :
    pairKraus g y x Z = 0 := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact multiEdge_r4_cross_and_same_order_edge_proportional_collapse_A ctx.swap H hkSw
    (by rw [operatorSchmidtRank_swap_eq, hFull])
    ((localLiftA_mem_G_swap_iff ctx g).mpr hg) hxy huv hx hy hu hv hHvu Z U_A α hUAl hUAr hCA hProp

/-- **DIRECT WORD-EXTRACTED ARBITRARY MULTI-EDGE `r_op = 4` MONOMIAL-PULLBACK CLOSURE (`S11-MultiEdge-WordPullback-A`):**
Extracts `localLiftA g_A ∈ ctx.G` and `localLiftB g_B ∈ ctx.G` directly from `word : List (LocalLetter B)`
to fire Module #177's `multiEdge_r4_false_of_entangling_and_monomial_pullback_A` on ANY multi-edge
graph `H` (`K_3`, `K_n`, `2*K_2`, `m*K_2`, etc.)! -/
theorem multiEdge_r4_false_of_word_entangling_and_monomial_nonEdge_pullback_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g_A g_B : SiteGate B} (hInA : LocalLetter.siteA g_A ∈ word) (hInB : LocalLetter.siteB g_B ∈ word)
    {x₀ y₀ k₀ k₁ : Label B} (hk01 : k₀ ≠ k₁) (hMissing : H k₀ k₁ = 0)
    (hCol0 : ∀ r : Label B, r ≠ x₀ → siteBlock g_B r k₀ = 0)
    (hCol1 : ∀ r : Label B, r ≠ y₀ → siteBlock g_B r k₁ = 0)
    {Z : QMat} (hEnt : pairKraus g_A x₀ y₀ Z ≠ 0) :
    False :=
  multiEdge_r4_false_of_entangling_and_monomial_pullback_A ctx H hk hFull
    (hMem _ hInA) (hMem _ hInB) hk01 hMissing hCol0 hCol1 hEnt

/-- **DIRECT WORD-EXTRACTED ARBITRARY MULTI-EDGE `r_op = 4` MONOMIAL-PULLBACK CLOSURE (`S11-MultiEdge-WordPullback-B`, Exact Site-B Mirror):** -/
theorem multiEdge_r4_false_of_word_entangling_and_monomial_nonEdge_pullback_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g_A g_B : SiteGate B} (hInA : LocalLetter.siteA g_A ∈ word) (hInB : LocalLetter.siteB g_B ∈ word)
    {x₀ y₀ k₀ k₁ : Label B} (hk01 : k₀ ≠ k₁) (hMissing : H k₀ k₁ = 0)
    (hCol0 : ∀ r : Label B, r ≠ x₀ → siteBlock g_A r k₀ = 0)
    (hCol1 : ∀ r : Label B, r ≠ y₀ → siteBlock g_A r k₁ = 0)
    {Z : QMat} (hEnt : pairKraus g_B x₀ y₀ Z ≠ 0) :
    False :=
  multiEdge_r4_false_of_entangling_and_monomial_pullback_B ctx H hk hFull
    (hMem _ hInA) (hMem _ hInB) hk01 hMissing hCol0 hCol1 hEnt

end MultiEdgeUniform

/-! ## Section 3: Uniform `r_op = 3` Structural Alignment & Word-Level Closures -/

section Rank3Uniform

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **UNIVERSAL `r_op = 3` TWO-INDEPENDENT-SLICE CLOSURE (`S11-R3-TwoIndep-A`, ALL Clocks — Commuting AND Non-Commuting!):**
At `operatorSchmidtRank ctx = 3`, `finrank (fullSliceASpan ctx) ≤ 1`, so ANY two linearly
independent matrices `M₁, M₂ ∈ fullSliceASpan ctx` immediately yield `False`! -/
theorem r3_false_of_two_indep_fullSliceA
    (ctx : QuantumContext B) (hGe3 : 3 ≤ operatorSchmidtRank ctx)
    {M₁ M₂ : QMat} (h1 : M₁ ∈ fullSliceASpan ctx) (h2 : M₂ ∈ fullSliceASpan ctx)
    (hIndep : ∀ a b : ℂ, a • M₁ + b • M₂ = 0 → a = 0 ∧ b = 0) :
    False := by
  have hLe := fullSliceASpan_finrank_add_opSchmidtRank_le_four ctx
  let v : Fin 2 → fullSliceASpan ctx := ![⟨M₁, h1⟩, ⟨M₂, h2⟩]
  have hLI : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hVal : g 0 • M₁ + g 1 • M₂ = 0 := by
      have hEq := congrArg Subtype.val hg
      simpa [v, Fin.sum_univ_two] using hEq
    obtain ⟨h0, h1'⟩ := hIndep (g 0) (g 1) hVal
    intro i; fin_cases i <;> assumption
  have hGe2 : 2 ≤ Module.finrank ℂ (fullSliceASpan ctx) := by
    simpa using hLI.fintype_card_le_finrank
  omega

/-- **UNIVERSAL `r_op = 3` TWO-INDEPENDENT-SLICE CLOSURE (`S11-R3-TwoIndep-B`, Exact Site-B Mirror):** -/
theorem r3_false_of_two_indep_fullSliceB
    (ctx : QuantumContext B) (hGe3 : 3 ≤ operatorSchmidtRank ctx)
    {M₁ M₂ : QMat} (h1 : M₁ ∈ fullSliceBSpan ctx) (h2 : M₂ ∈ fullSliceBSpan ctx)
    (hIndep : ∀ a b : ℂ, a • M₁ + b • M₂ = 0 → a = 0 ∧ b = 0) :
    False := by
  rw [fullSliceBSpan_eq_fullSliceASpan_swap] at h1 h2
  exact r3_false_of_two_indep_fullSliceA ctx.swap (by rw [operatorSchmidtRank_swap_eq]; exact hGe3)
    h1 h2 hIndep

/-- **`r_op = 3` CONJUGATE-TRANSPOSE PROPORTIONALITY (`S11-R3-ConjTranspose-Prop-A`):**
At `operatorSchmidtRank ctx = 3` on any symmetric graph `H`, every nonzero missing-edge
`pairKraus g j i Z` satisfies `∃ μ : ℂ, (pairKraus g j i Z)ᴴ = μ • pairKraus g j i Z`
(forcing every rank-3 missing-edge slice to be proportional to a Hermitian matrix)! -/
theorem r3_fullSliceA_conjTranspose_proportional
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hR3 : operatorSchmidtRank ctx = 3)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {i j : Label B} (hij : i ≠ j) (hMissJI : H j i = 0) (hMissIJ : H i j = 0)
    {Z : QMat} (hNe : pairKraus g j i Z ≠ 0) :
    ∃ μ : ℂ, (pairKraus g j i Z)ᴴ = μ • pairKraus g j i Z := by
  have hM1 : pairKraus g j i Z ∈ fullSliceASpan ctx :=
    (pairKraus_clock_conj_mem_fullSliceA ctx H hk hg hij hMissJI Z).1
  have hM2 : (pairKraus g j i Z)ᴴ ∈ fullSliceASpan ctx := by
    rw [pairKraus_conjTranspose_eq]
    exact (pairKraus_clock_conj_mem_fullSliceA ctx H hk hg (Ne.symm hij) hMissIJ Zᴴ).1
  have hLe1 : Module.finrank ℂ (fullSliceASpan ctx) ≤ 1 := by
    have h := fullSliceASpan_finrank_add_opSchmidtRank_le_four ctx
    rw [hR3] at h; omega
  have hSpanEq : Submodule.span ℂ ({pairKraus g j i Z} : Set QMat) = fullSliceASpan ctx := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM1)
    · have hDim1 : Module.finrank ℂ (Submodule.span ℂ ({pairKraus g j i Z} : Set QMat)) = 1 :=
        finrank_span_singleton hNe
      have hGe : 1 ≤ Module.finrank ℂ (fullSliceASpan ctx) := by
        rw [← hDim1]
        exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM1))
      exact hDim1.trans (le_antisymm hLe1 hGe).symm
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp (hSpanEq.symm ▸ hM2)
  exact ⟨μ, hμ.symm⟩

/-- **`r_op = 3` CONJUGATE-TRANSPOSE PROPORTIONALITY (`S11-R3-ConjTranspose-Prop-B`, Exact Site-B Mirror):** -/
theorem r3_fullSliceB_conjTranspose_proportional
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hR3 : operatorSchmidtRank ctx = 3)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {i j : Label B} (hij : i ≠ j) (hMissJI : H j i = 0) (hMissIJ : H i j = 0)
    {Z : QMat} (hNe : pairKraus g j i Z ≠ 0) :
    ∃ μ : ℂ, (pairKraus g j i Z)ᴴ = μ • pairKraus g j i Z := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact r3_fullSliceA_conjTranspose_proportional ctx.swap H hkSw
    (by rw [operatorSchmidtRank_swap_eq, hR3])
    ((localLiftA_mem_G_swap_iff ctx g).mpr hg) hij hMissJI hMissIJ hNe

/-- **DIRECT WORD-EXTRACTED `r_op = 3` NON-COMMUTING CLOCK CLOSURE (`S11-R3-WordExtract-A`):**
Extracts `localLiftA g₁, localLiftA g₂ ∈ ctx.G` directly from `word : List (LocalLetter B)`
(`hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G`) to fire Module #177's `ctx_false_of_r3_noncommuting_clock_siteA_missing_edges`
with ZERO manual `(W₁, W₂, M₁, M₂, hWit1, hWit2)` hypotheses! -/
theorem r3_noncommuting_clock_false_of_word_siteA_same_and_cross_nonEdge
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hR3 : operatorSchmidtRank ctx = 3)
    (U : QMat) (α : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LA 0 * U = Matrix.diagonal α)
    (hNC : ctx.LA 0 * ctx.LA 1 ≠ ctx.LA 1 * ctx.LA 0)
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g₁ g₂ : SiteGate B}
    (hIn1 : LocalLetter.siteA g₁ ∈ word) (hIn2 : LocalLetter.siteA g₂ ∈ word)
    {i₁ j₁ i₂ j₂ : Label B}
    (h1ne : i₁ ≠ j₁) (h1miss : H j₁ i₁ = 0) (hi1 : i₁.1 = 0) (hj1 : j₁.1 = 0)
    (h2ne : i₂ ≠ j₂) (h2miss : H j₂ i₂ = 0) (hi2 : i₂.1 = 0) (hj2 : j₂.1 = 1)
    {Z₁ Z₂ : QMat} (hEnt1 : pairKraus g₁ j₁ i₁ Z₁ ≠ 0) (hEnt2 : pairKraus g₂ j₂ i₂ Z₂ ≠ 0) :
    False :=
  ctx_false_of_r3_noncommuting_clock_siteA_missing_edges ctx H hk hR3 U α hUl hUr hD0 hNC
    (hMem _ hIn1) (hMem _ hIn2) h1ne h1miss hi1 hj1 h2ne h2miss hi2 hj2 hEnt1 hEnt2

/-- **DIRECT WORD-EXTRACTED `r_op = 3` NON-COMMUTING CLOCK CLOSURE (`S11-R3-WordExtract-B`, Exact Site-B Mirror):** -/
theorem r3_noncommuting_clock_false_of_word_siteB_same_and_cross_nonEdge
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hR3 : operatorSchmidtRank ctx = 3)
    (U : QMat) (α : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LB 0 * U = Matrix.diagonal α)
    (hNC : ctx.LB 0 * ctx.LB 1 ≠ ctx.LB 1 * ctx.LB 0)
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g₁ g₂ : SiteGate B}
    (hIn1 : LocalLetter.siteB g₁ ∈ word) (hIn2 : LocalLetter.siteB g₂ ∈ word)
    {i₁ j₁ i₂ j₂ : Label B}
    (h1ne : i₁ ≠ j₁) (h1miss : H j₁ i₁ = 0) (hi1 : i₁.1 = 0) (hj1 : j₁.1 = 0)
    (h2ne : i₂ ≠ j₂) (h2miss : H j₂ i₂ = 0) (hi2 : i₂.1 = 0) (hj2 : j₂.1 = 1)
    {Z₁ Z₂ : QMat} (hEnt1 : pairKraus g₁ j₁ i₁ Z₁ ≠ 0) (hEnt2 : pairKraus g₂ j₂ i₂ Z₂ ≠ 0) :
    False :=
  ctx_false_of_r3_noncommuting_clock_siteB_missing_edges ctx H hk hR3 U α hUl hUr hD0 hNC
    (hMem _ hIn1) (hMem _ hIn2) h1ne h1miss hi1 hj1 h2ne h2miss hi2 hj2 hEnt1 hEnt2

end Rank3Uniform

/-! ## Section 4: Standalone Chart-Level `11/1000` Consumer Returns (ZERO `hBranch`, ZERO `hNe`) -/

section StandaloneConsumerReturns

/-- **STANDALONE CONSUMER RETURN (All-Clock Proportional-Row Mixed Isolated Column A → `11/1000`, ALL Clocks, ALL `r_op`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_mixed_isolated_col_proportional_row_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate (Fin rest)} (hg : localLiftA g ∈ ctx.G)
    {x k₀ r : Label (Fin rest)} (hrk : r ≠ k₀) (hHrk : H r k₀ = 0)
    (u_x c : ℂ) (U : QMat) (hUl : Uᴴ * U = 1)
    (hux : u_x ≠ 0) (hc : c ≠ 0)
    (hxk : siteBlock g x k₀ = u_x • U)
    (hxr : siteBlock g x r = c • U) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (mixed_isolated_col_false_of_proportional_row_block_A ctx H hk hg hrk hHrk u_x c U hUl hux hc hxk hxr).elim

/-- **STANDALONE CONSUMER RETURN (All-Clock Proportional-Row Mixed Isolated Column B → `11/1000`, ALL Clocks, ALL `r_op`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_mixed_isolated_col_proportional_row_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate (Fin rest)} (hg : localLiftB g ∈ ctx.G)
    {x k₀ r : Label (Fin rest)} (hrk : r ≠ k₀) (hHrk : H r k₀ = 0)
    (u_x c : ℂ) (U : QMat) (hUl : Uᴴ * U = 1)
    (hux : u_x ≠ 0) (hc : c ≠ 0)
    (hxk : siteBlock g x k₀ = u_x • U)
    (hxr : siteBlock g x r = c • U) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (mixed_isolated_col_false_of_proportional_row_block_B ctx H hk hg hrk hHrk u_x c U hUl hux hc hxk hxr).elim

/-- **STANDALONE CONSUMER RETURN (All-Clock `r_op = 4` Resonant/Non-Resonant Mixed-Iso + Opposite-Site Distinct Diag A → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_mixed_isolated_col_r4_oppSite_distinct_diag_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g_A g_B : SiteGate (Fin rest)} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x y : Label (Fin rest)} (hxy : x ≠ y)
    (hCompOut : ∀ q : Label (Fin rest), q ≠ x → q ≠ y → H q x = 0 ∧ H q y = 0)
    (k₀ : Label (Fin rest))
    (hIsoOut : ∀ r : Label (Fin rest), r ≠ k₀ → H k₀ r = 0)
    (hIsoIn : ∀ r : Label (Fin rest), r ≠ k₀ → H r k₀ = 0)
    (hxk : siteBlock g_A x k₀ ≠ 0) (hyk : siteBlock g_A y k₀ ≠ 0)
    (hSupp : ∀ p : Label (Fin rest), p ≠ x → p ≠ y → siteBlock g_A p k₀ = 0)
    {r : Label (Fin rest)} (hrk : r ≠ k₀)
    (hInvA : ∃ Ainv : QMat, (siteBlock g_A x r)ᴴ * Ainv = 1)
    {M_B : QMat} (hKxy0 : pairKraus g_B x y M_B = 0)
    (hDiagNe : pairKraus g_B x x M_B ≠ pairKraus g_B y y M_B) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (mixed_isolated_col_r4_false_of_oppSite_doubleZero_distinct_diag_A ctx H hk hFull hgA hgB
    hxy hCompOut k₀ hIsoOut hIsoIn hxk hyk hSupp hrk hInvA hKxy0 hDiagNe).elim

/-- **STANDALONE CONSUMER RETURN (All-Clock `r_op = 4` Resonant/Non-Resonant Mixed-Iso + Opposite-Site Distinct Diag B → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_mixed_isolated_col_r4_oppSite_distinct_diag_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g_A g_B : SiteGate (Fin rest)} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x y : Label (Fin rest)} (hxy : x ≠ y)
    (hCompOut : ∀ q : Label (Fin rest), q ≠ x → q ≠ y → H q x = 0 ∧ H q y = 0)
    (k₀ : Label (Fin rest))
    (hIsoOut : ∀ r : Label (Fin rest), r ≠ k₀ → H k₀ r = 0)
    (hIsoIn : ∀ r : Label (Fin rest), r ≠ k₀ → H r k₀ = 0)
    (hxk : siteBlock g_B x k₀ ≠ 0) (hyk : siteBlock g_B y k₀ ≠ 0)
    (hSupp : ∀ p : Label (Fin rest), p ≠ x → p ≠ y → siteBlock g_B p k₀ = 0)
    {r : Label (Fin rest)} (hrk : r ≠ k₀)
    (hInvB : ∃ Binv : QMat, (siteBlock g_B x r)ᴴ * Binv = 1)
    {M_A : QMat} (hKxy0 : pairKraus g_A x y M_A = 0)
    (hDiagNe : pairKraus g_A x x M_A ≠ pairKraus g_A y y M_A) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (mixed_isolated_col_r4_false_of_oppSite_doubleZero_distinct_diag_B ctx H hk hFull hgA hgB
    hxy hCompOut k₀ hIsoOut hIsoIn hxk hyk hSupp hrk hInvB hKxy0 hDiagNe).elim

/-- **STANDALONE CONSUMER RETURN (All-Clock `r_op = 4` Balanced Mixed-Iso + Opposite-Site Distinct Diag A → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_mixed_isolated_col_r4_balanced_distinct_diag_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g_A g_B : SiteGate (Fin rest)} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x y : Label (Fin rest)} (hxy : x ≠ y)
    (hCompOut : ∀ q : Label (Fin rest), q ≠ x → q ≠ y → H q x = 0 ∧ H q y = 0)
    (k₀ : Label (Fin rest))
    (hIsoOut : ∀ r : Label (Fin rest), r ≠ k₀ → H k₀ r = 0)
    (hIsoIn : ∀ r : Label (Fin rest), r ≠ k₀ → H r k₀ = 0)
    (hxk : siteBlock g_A x k₀ ≠ 0) (hyk : siteBlock g_A y k₀ ≠ 0)
    (hSupp : ∀ p : Label (Fin rest), p ≠ x → p ≠ y → siteBlock g_A p k₀ = 0)
    (hBal : ∑ a : Qubit, Complex.normSq (g_A (a, x) (0, k₀)) =
      ∑ a : Qubit, Complex.normSq (g_A (a, y) (0, k₀)))
    {r : Label (Fin rest)} (hrk : r ≠ k₀)
    (hInvA : ∃ Ainv : QMat, (siteBlock g_A x r)ᴴ * Ainv = 1)
    {M_B : QMat} (hDiagNe : pairKraus g_B x x M_B ≠ pairKraus g_B y y M_B) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (mixed_isolated_col_r4_false_of_balanced_oppSite_distinct_diag_A ctx H hk hFull hgA hgB
    hxy hCompOut k₀ hIsoOut hIsoIn hxk hyk hSupp hBal hrk hInvA hDiagNe).elim

/-- **STANDALONE CONSUMER RETURN (All-Clock `r_op = 4` Balanced Mixed-Iso + Opposite-Site Distinct Diag B → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_mixed_isolated_col_r4_balanced_distinct_diag_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g_A g_B : SiteGate (Fin rest)} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x y : Label (Fin rest)} (hxy : x ≠ y)
    (hCompOut : ∀ q : Label (Fin rest), q ≠ x → q ≠ y → H q x = 0 ∧ H q y = 0)
    (k₀ : Label (Fin rest))
    (hIsoOut : ∀ r : Label (Fin rest), r ≠ k₀ → H k₀ r = 0)
    (hIsoIn : ∀ r : Label (Fin rest), r ≠ k₀ → H r k₀ = 0)
    (hxk : siteBlock g_B x k₀ ≠ 0) (hyk : siteBlock g_B y k₀ ≠ 0)
    (hSupp : ∀ p : Label (Fin rest), p ≠ x → p ≠ y → siteBlock g_B p k₀ = 0)
    (hBal : ∑ a : Qubit, Complex.normSq (g_B (a, x) (0, k₀)) =
      ∑ a : Qubit, Complex.normSq (g_B (a, y) (0, k₀)))
    {r : Label (Fin rest)} (hrk : r ≠ k₀)
    (hInvB : ∃ Binv : QMat, (siteBlock g_B x r)ᴴ * Binv = 1)
    {M_A : QMat} (hDiagNe : pairKraus g_A x x M_A ≠ pairKraus g_A y y M_A) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (mixed_isolated_col_r4_false_of_balanced_oppSite_distinct_diag_B ctx H hk hFull hgA hgB
    hxy hCompOut k₀ hIsoOut hIsoIn hxk hyk hSupp hBal hrk hInvB hDiagNe).elim

/-- **STANDALONE CONSUMER RETURN (All-Clock `r_op = 4` Unbalanced Mixed-Iso + Opposite-Site Diag-Eq Entangling A → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_mixed_isolated_col_r4_unbalanced_entangling_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g_A g_B : SiteGate (Fin rest)} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x y : Label (Fin rest)} (hxy : x ≠ y)
    (hCompOut : ∀ q : Label (Fin rest), q ≠ x → q ≠ y → H q x = 0 ∧ H q y = 0)
    (k₀ : Label (Fin rest))
    (hIsoOut : ∀ r : Label (Fin rest), r ≠ k₀ → H k₀ r = 0)
    (hIsoIn : ∀ r : Label (Fin rest), r ≠ k₀ → H r k₀ = 0)
    (hxk : siteBlock g_A x k₀ ≠ 0) (hyk : siteBlock g_A y k₀ ≠ 0)
    (hSupp : ∀ p : Label (Fin rest), p ≠ x → p ≠ y → siteBlock g_A p k₀ = 0)
    (hUnbal : ∑ a : Qubit, Complex.normSq (g_A (a, x) (0, k₀)) ≠
      ∑ a : Qubit, Complex.normSq (g_A (a, y) (0, k₀)))
    {r : Label (Fin rest)} (hrk : r ≠ k₀)
    (hInvA : ∃ Ainv : QMat, (siteBlock g_A x r)ᴴ * Ainv = 1)
    {M_B : QMat} (hDiagEq : pairKraus g_B x x M_B = pairKraus g_B y y M_B)
    (hEnt : pairKraus g_B x y M_B ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (mixed_isolated_col_r4_false_of_unbalanced_oppSite_diag_eq_entangling_A ctx H hk hFull hgA hgB
    hxy hCompOut k₀ hIsoOut hIsoIn hxk hyk hSupp hUnbal hrk hInvA hDiagEq hEnt).elim

/-- **STANDALONE CONSUMER RETURN (All-Clock `r_op = 4` Unbalanced Mixed-Iso + Opposite-Site Diag-Eq Entangling B → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_mixed_isolated_col_r4_unbalanced_entangling_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g_A g_B : SiteGate (Fin rest)} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x y : Label (Fin rest)} (hxy : x ≠ y)
    (hCompOut : ∀ q : Label (Fin rest), q ≠ x → q ≠ y → H q x = 0 ∧ H q y = 0)
    (k₀ : Label (Fin rest))
    (hIsoOut : ∀ r : Label (Fin rest), r ≠ k₀ → H k₀ r = 0)
    (hIsoIn : ∀ r : Label (Fin rest), r ≠ k₀ → H r k₀ = 0)
    (hxk : siteBlock g_B x k₀ ≠ 0) (hyk : siteBlock g_B y k₀ ≠ 0)
    (hSupp : ∀ p : Label (Fin rest), p ≠ x → p ≠ y → siteBlock g_B p k₀ = 0)
    (hUnbal : ∑ a : Qubit, Complex.normSq (g_B (a, x) (0, k₀)) ≠
      ∑ a : Qubit, Complex.normSq (g_B (a, y) (0, k₀)))
    {r : Label (Fin rest)} (hrk : r ≠ k₀)
    (hInvB : ∃ Binv : QMat, (siteBlock g_B x r)ᴴ * Binv = 1)
    {M_A : QMat} (hDiagEq : pairKraus g_A x x M_A = pairKraus g_A y y M_A)
    (hEnt : pairKraus g_A x y M_A ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (mixed_isolated_col_r4_false_of_unbalanced_oppSite_diag_eq_entangling_B ctx H hk hFull hgA hgB
    hxy hCompOut k₀ hIsoOut hIsoIn hxk hyk hSupp hUnbal hrk hInvB hDiagEq hEnt).elim

/-- **STANDALONE CONSUMER RETURN (Arbitrary Multi-Edge All-Preserve Cross-Edge Word → `11/1000`, ALL `r_op`, ANY `H`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_multiEdge_word_all_preserve_cross_edge
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest)) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label (Fin rest) → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (x y : Label (Fin rest)) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (word : List (LocalLetter (Fin rest))) (hT : ctx.T = localCircuit word)
    (hAllPres : ∀ l ∈ word, LetterPreservesSet ({x, y} : Set (Label (Fin rest))) l) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (multiEdge_word_false_of_all_preserve_cross_edge ctx H hd hn hk K f hCompare
    x y hx hy he word hT hAllPres).elim

/-- **STANDALONE CONSUMER RETURN (Word-Extracted Multi-Edge `r_op = 4` Monomial Pullback A → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_multiEdge_r4_word_pullback_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (word : List (LocalLetter (Fin rest)))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g_A g_B : SiteGate (Fin rest)}
    (hInA : LocalLetter.siteA g_A ∈ word) (hInB : LocalLetter.siteB g_B ∈ word)
    {x₀ y₀ k₀ k₁ : Label (Fin rest)} (hk01 : k₀ ≠ k₁) (hMissing : H k₀ k₁ = 0)
    (hCol0 : ∀ r : Label (Fin rest), r ≠ x₀ → siteBlock g_B r k₀ = 0)
    (hCol1 : ∀ r : Label (Fin rest), r ≠ y₀ → siteBlock g_B r k₁ = 0)
    {Z : QMat} (hEnt : pairKraus g_A x₀ y₀ Z ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (multiEdge_r4_false_of_word_entangling_and_monomial_nonEdge_pullback_A ctx H hk hFull
    word hMem hInA hInB hk01 hMissing hCol0 hCol1 hEnt).elim

/-- **STANDALONE CONSUMER RETURN (Word-Extracted Multi-Edge `r_op = 4` Monomial Pullback B → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_multiEdge_r4_word_pullback_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (word : List (LocalLetter (Fin rest)))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g_A g_B : SiteGate (Fin rest)}
    (hInA : LocalLetter.siteA g_A ∈ word) (hInB : LocalLetter.siteB g_B ∈ word)
    {x₀ y₀ k₀ k₁ : Label (Fin rest)} (hk01 : k₀ ≠ k₁) (hMissing : H k₀ k₁ = 0)
    (hCol0 : ∀ r : Label (Fin rest), r ≠ x₀ → siteBlock g_A r k₀ = 0)
    (hCol1 : ∀ r : Label (Fin rest), r ≠ y₀ → siteBlock g_A r k₁ = 0)
    {Z : QMat} (hEnt : pairKraus g_B x₀ y₀ Z ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (multiEdge_r4_false_of_word_entangling_and_monomial_nonEdge_pullback_B ctx H hk hFull
    word hMem hInA hInB hk01 hMissing hCol0 hCol1 hEnt).elim

/-- **STANDALONE CONSUMER RETURN (Universal `r_op = 3` Two-Independent-Slice A → `11/1000`, ALL Clocks!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_r3_two_indep_fullSliceA
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (hGe3 : 3 ≤ operatorSchmidtRank ctx)
    {M₁ M₂ : QMat} (h1 : M₁ ∈ fullSliceASpan ctx) (h2 : M₂ ∈ fullSliceASpan ctx)
    (hIndep : ∀ a b : ℂ, a • M₁ + b • M₂ = 0 → a = 0 ∧ b = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (r3_false_of_two_indep_fullSliceA ctx hGe3 h1 h2 hIndep).elim

/-- **STANDALONE CONSUMER RETURN (Universal `r_op = 3` Two-Independent-Slice B → `11/1000`, ALL Clocks!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_r3_two_indep_fullSliceB
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (hGe3 : 3 ≤ operatorSchmidtRank ctx)
    {M₁ M₂ : QMat} (h1 : M₁ ∈ fullSliceBSpan ctx) (h2 : M₂ ∈ fullSliceBSpan ctx)
    (hIndep : ∀ a b : ℂ, a • M₁ + b • M₂ = 0 → a = 0 ∧ b = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (r3_false_of_two_indep_fullSliceB ctx hGe3 h1 h2 hIndep).elim

/-- **STANDALONE CONSUMER RETURN (Direct Word-Extracted `r_op = 3` Non-Commuting Clock A → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_r3_word_noncommuting_clock_siteA
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hR3 : operatorSchmidtRank ctx = 3)
    (U : QMat) (α : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LA 0 * U = Matrix.diagonal α)
    (hNC : ctx.LA 0 * ctx.LA 1 ≠ ctx.LA 1 * ctx.LA 0)
    (word : List (LocalLetter (Fin rest)))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g₁ g₂ : SiteGate (Fin rest)}
    (hIn1 : LocalLetter.siteA g₁ ∈ word) (hIn2 : LocalLetter.siteA g₂ ∈ word)
    {i₁ j₁ i₂ j₂ : Label (Fin rest)}
    (h1ne : i₁ ≠ j₁) (h1miss : H j₁ i₁ = 0) (hi1 : i₁.1 = 0) (hj1 : j₁.1 = 0)
    (h2ne : i₂ ≠ j₂) (h2miss : H j₂ i₂ = 0) (hi2 : i₂.1 = 0) (hj2 : j₂.1 = 1)
    {Z₁ Z₂ : QMat} (hEnt1 : pairKraus g₁ j₁ i₁ Z₁ ≠ 0) (hEnt2 : pairKraus g₂ j₂ i₂ Z₂ ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (r3_noncommuting_clock_false_of_word_siteA_same_and_cross_nonEdge ctx H hk hR3
    U α hUl hUr hD0 hNC word hMem hIn1 hIn2 h1ne h1miss hi1 hj1 h2ne h2miss hi2 hj2 hEnt1 hEnt2).elim

/-- **STANDALONE CONSUMER RETURN (Direct Word-Extracted `r_op = 3` Non-Commuting Clock B → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_r3_word_noncommuting_clock_siteB
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hR3 : operatorSchmidtRank ctx = 3)
    (U : QMat) (α : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LB 0 * U = Matrix.diagonal α)
    (hNC : ctx.LB 0 * ctx.LB 1 ≠ ctx.LB 1 * ctx.LB 0)
    (word : List (LocalLetter (Fin rest)))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g₁ g₂ : SiteGate (Fin rest)}
    (hIn1 : LocalLetter.siteB g₁ ∈ word) (hIn2 : LocalLetter.siteB g₂ ∈ word)
    {i₁ j₁ i₂ j₂ : Label (Fin rest)}
    (h1ne : i₁ ≠ j₁) (h1miss : H j₁ i₁ = 0) (hi1 : i₁.1 = 0) (hj1 : j₁.1 = 0)
    (h2ne : i₂ ≠ j₂) (h2miss : H j₂ i₂ = 0) (hi2 : i₂.1 = 0) (hj2 : j₂.1 = 1)
    {Z₁ Z₂ : QMat} (hEnt1 : pairKraus g₁ j₁ i₁ Z₁ ≠ 0) (hEnt2 : pairKraus g₂ j₂ i₂ Z₂ ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (r3_noncommuting_clock_false_of_word_siteB_same_and_cross_nonEdge ctx H hk hR3
    U α hUl hUr hD0 hNC word hMem hIn1 hIn2 h1ne h1miss hi1 hj1 h2ne h2miss hi2 hj2 hEnt1 hEnt2).elim

end StandaloneConsumerReturns

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIUniformR4R3Close
