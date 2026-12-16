import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIWordClosure

/-!
# Native Strict-B2 `r = 2` Cross-Order IG/GI: Full `r_op = 4` & Direct Extracted-Context `r_op = 3` Closures (Module #177)

Thin child module importing frozen Module #176 (`HeadlineShadowGQuantumB2NativeR2IGGIWordClosure.lean`)
under `ROUTE-IGGI-A-SIGNED-CLOCK-CAPTURE` (`WAVE-20261202F-IGGI-A-CLOSING-RESIDUALS-NEON`, Round 8).

Zero `hBranch` wrappers, zero per-witness `hNe` hypotheses, zero `HasFactoredColumn` assumptions,
and zero standalone `D_A`/`D_B` gates. All theorems use ONLY standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]`.

## New Uniform Obstructions & Closures

1. **Section 1 (`S10-NonRes-MixedIso` & `S10-SingleSite-Idempotent`):**
   - `mixed_isolated_col_fullSliceA_ne_bot_of_nonresonant_clocks` (`_B` mirror): for ANY `r_op`
     and ANY graph `H`, a mixed isolated column `k₀` (`∀ r ≠ k₀, H k₀ r = 0 ∧ H r k₀ = 0`)
     supported on `{x, y}` (`x.1 = 0, y.1 = 1`) under non-resonant clocks
     `η ∉ {ζ, star ζ}` forces `fullSliceASpan ctx ≠ ⊥` via `ctx.D * localLiftA g`!
   - `singleEdge_r4_uncond_false_of_nonresonant_clocks`: **100% unconditional single-edge
     `r_op = 4` arbitrary-word closure under non-resonant clocks — ZERO `LetterNoMixedIsolatedCol`,
     ZERO `hBranch`, ZERO `hNe`, ZERO partner-gate assumptions!**
   - `singleSite_r4_false_of_mixed_isolated_col_A` (`_B` mirror): even under **resonant** clocks,
     any single-site `ctx.T = localLiftA g` (`localLiftB g`) with a mixed isolated column `k₀`
     violates `hCompare` via idempotence `(R_{k₀, k₀})² = 1` (`(2‖u_x‖² - 1)² ≠ 1`)!
2. **Section 2 (`S10-MultiEdge-DoubleZero-Clique` & `S10-MultiEdge-MonomialPullback`):**
   - `multiEdge_doubleZero_all_rows_and_cols_clique_A` (`_B` mirror): for ARBITRARY multi-edge `H`
     (including `K_3`, `K_n`, `2*K_2`, `m*K_2`) and ARBITRARY `r_op`, under `siteASubgroupSpan = ⊥`,
     any gate double-zero-collapsed on even one edge has EVERY row and EVERY column supported on a
     clique of `G_H`!
   - `multiEdge_entangling_and_monomial_pullback_mem_fullSliceA` (`_B` mirror) & `r_op = 4`
     `False` closures: on ANY multi-edge graph `H` (including `K_3`, `K_n`, `m*K_2`), if `g_A ∈ G_A`
     is entangling on `(x₀, y₀)` and `g_B ∈ G_B` has two monomial columns `k₀ ↦ x₀`, `k₁ ↦ y₀`
     with `H k₁ k₀ = 0`, then `localLiftA g_A * localLiftB g_B` directly injects
     `pairKraus g_A x₀ y₀ Z` into `fullSliceASpan ctx` (ZERO `hSingle`, ZERO `pairKraus g_B = 0`!)!
3. **Section 3 (`S10-Commutator-Dim2`, Closing BOTH `r_op = 3` AND `r_op = 4` for ALL Clocks!):**
   - `two_le_finrank_commutatorSpan_of_not_scalar`: elementary 3-case linear independence of
     `[Q, E00], [Q, E01], [Q, E10]` proves `2 ≤ finrank {Q M - M Q}` for EVERY non-scalar `Q`!
   - `singleEdge_doubleZero_oppSite_two_le_finrank_fullSliceB` (`_A` mirror) &
     `singleEdge_r3_or_r4_false_of_word_doubleZeroCollapse_of_siteSubgroupBot`: closes BOTH
     `r_op = 3` AND `r_op = 4` double-zero single-edge words whether clocks commute or NOT!
4. **Section 4 (`S10-R3-Direct-WD`, Directly Answering Codex's Round-7 Catch!):**
   - `operatorEffect_mul_sharedTemporalOp_single_eq`: exact identity
     `opEff (W * D) (E_{i, j}) ((M_A ⊗ M_B) ⊗ 1) = (LA j.1ᴴ ⊗ LB j.1ᴴ) * opEff W (E_{i, j}) ((M_A ⊗ M_B) ⊗ 1) * (LA i.1 ⊗ LB i.1)`.
   - `clock_conj_mem_fullSliceA_of_missing_edge_witness` (`_B` mirror) &
     `ctx_false_of_r3_noncommuting_clock_same_and_cross_missing_edges_A` (`_B` mirror): derives
     BOTH `(LA 0)ᴴ M₀ LA 0` and `(LA 1)ᴴ M₀ LA 0` in `fullSliceASpan ctx` directly from `ctx.hD_mem`
     and `ctx.hG_mul` (aligning any same-order-0 and cross-order `(0, 1)` nonzero slice witnesses
     via `finrank ≤ 1` at `r_op = 3`), firing Module #176's `ctx_false_of_r3_noncommuting_clock_any_slice_A/B`!
5. **Section 5:** Standalone chart-level `11/1000` consumer returns (ZERO `hBranch`, ZERO `hNe`).
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIFullR4AndR3Close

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
  matterBlock_mul_eq siteBlock_mul_eq siteGate_unitary_of_localLiftB_mem_G
  monomial_col_unitary_and_row_zero monomial_not_preserves_exists_escape
  doubleZero_nonMonomial_preserves_pureTensor qmat_eq_smul_one_of_comm_all from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIWordClosure

private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)

/-! ## Section 1: Non-Resonant Mixed-Isolated-Column Obstruction & Single-Site Idempotent Closure (`S10-NonRes-MixedIso`) -/

section NonResonantMixedIsolatedCol

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
/-- Helper: `matterBlock (sharedTemporalOp LA LB) p k = if p = k then LA p.1 ⊗ₖ LB p.1 else 0`. -/
private theorem matterBlock_sharedTemporalOp_one (LA LB : Qubit → QMat) (p k : Label B) :
    matterBlock (sharedTemporalOp (B := B) LA LB) p k =
      if p = k then LA p.1 ⊗ₖ LB p.1 else 0 := by
  have h := matterBlock_sharedTemporalOp_pow (B := B) LA LB 1 p k
  simpa using h

omit [Nonempty B] in
/-- Helper: `matterBlock (sharedTemporalOp LA LB * W) p k = (LA p.1 ⊗ₖ LB p.1) * matterBlock W p k`. -/
private theorem matterBlock_sharedTemporalOp_mul (LA LB : Qubit → QMat) (W : Gate B) (p k : Label B) :
    matterBlock (sharedTemporalOp (B := B) LA LB * W) p k =
      (LA p.1 ⊗ₖ LB p.1) * matterBlock W p k := by
  rw [matterBlock_mul_eq, Finset.sum_eq_single p]
  · rw [matterBlock_sharedTemporalOp_one, if_pos rfl]
  · intro t _ htp
    rw [matterBlock_sharedTemporalOp_one, if_neg (Ne.symm htp), Matrix.zero_mul]
  · simp

omit [Nonempty B] in
/-- Helper: `matterBlock (W * sharedTemporalOp LA LB) p k = matterBlock W p k * (LA k.1 ⊗ₖ LB k.1)`. -/
private theorem matterBlock_mul_sharedTemporalOp (LA LB : Qubit → QMat) (W : Gate B) (p k : Label B) :
    matterBlock (W * sharedTemporalOp (B := B) LA LB) p k =
      matterBlock W p k * (LA k.1 ⊗ₖ LB k.1) := by
  rw [matterBlock_mul_eq, Finset.sum_eq_single k]
  · rw [matterBlock_sharedTemporalOp_one, if_pos rfl]
  · intro t _ htk
    rw [matterBlock_sharedTemporalOp_one, if_neg htk, Matrix.mul_zero]
  · simp

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Helper: for any unitary `U : QMat`, `{U * Matrix.single k l 1 * Uᴴ : k, l ∈ Qubit}` spans `M₂(ℂ)`. -/
private theorem qmat_eq_sum_conj_single (U : QMat) (hUr : U * Uᴴ = 1) (E : QMat) :
    E = ∑ k : Qubit, ∑ l : Qubit,
      ((Uᴴ * E * U) k l) • (U * Matrix.single k l (1 : ℂ) * Uᴴ) := by
  have hMid : Uᴴ * E * U = ∑ k : Qubit, ∑ l : Qubit,
      ((Uᴴ * E * U) k l) • Matrix.single k l (1 : ℂ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro l _ hlb; simp [hlb]
      · simp
    · intro k _ hka
      exact Finset.sum_eq_zero fun l _ => by simp [hka]
    · simp
  calc E = U * (Uᴴ * E * U) * Uᴴ := by
          simp only [Matrix.mul_assoc]; rw [hUr, Matrix.mul_one, ← Matrix.mul_assoc U, hUr, Matrix.one_mul]
    _ = U * (∑ k : Qubit, ∑ l : Qubit,
          ((Uᴴ * E * U) k l) • Matrix.single k l (1 : ℂ)) * Uᴴ := by rw [← hMid]
    _ = ∑ k : Qubit, ∑ l : Qubit,
          ((Uᴴ * E * U) k l) • (U * Matrix.single k l (1 : ℂ) * Uᴴ) := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- **NON-RESONANT CLOCK MIXED-ISOLATED-COLUMN OBSTRUCTION (`S10-NonRes-MixedIso-A`, ARBITRARY `r_op`, ARBITRARY `H`!):**
Under `siteASubgroupSpan ctx = ⊥`, if `localLiftA g ∈ ctx.G` has an `H`-isolated column `k₀`
supported on `{x, y}` (`x.1 = 0, y.1 = 1`) with BOTH `siteBlock g x k₀ ≠ 0` and `siteBlock g y k₀ ≠ 0`,
and the clock relative unitaries `C_A := (LA 1)ᴴ * LA 0` and `C_B := (LB 1)ᴴ * LB 0` are non-resonant
(`α 0 * star (α 1) ≠ β 0 * star (β 1)` and `α 0 * star (α 1) ≠ β 1 * star (β 0)` in their eigenbases),
then `ctx.D * localLiftA g ∈ ctx.G` forces **`fullSliceASpan ctx ≠ ⊥`**! -/
theorem mixed_isolated_col_fullSliceA_ne_bot_of_nonresonant_clocks
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteASubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1)
    (k₀ : Label B)
    (hIsoOut : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0)
    (hIsoIn : ∀ r : Label B, r ≠ k₀ → H r k₀ = 0)
    (hxk : siteBlock g x k₀ ≠ 0) (hyk : siteBlock g y k₀ ≠ 0)
    (hSupp : ∀ r : Label B, r ≠ x → r ≠ y → siteBlock g r k₀ = 0)
    (U_A U_B : QMat) (α β : Qubit → ℂ)
    (hUAl : U_Aᴴ * U_A = 1) (hUAr : U_A * U_Aᴴ = 1)
    (hUBl : U_Bᴴ * U_B = 1) (hUBr : U_B * U_Bᴴ = 1)
    (hCA : U_Aᴴ * ((ctx.LA 1)ᴴ * ctx.LA 0) * U_A = Matrix.diagonal α)
    (hCB : U_Bᴴ * ((ctx.LB 1)ᴴ * ctx.LB 0) * U_B = Matrix.diagonal β)
    (hNonRes1 : α 0 * star (α 1) ≠ β 0 * star (β 1))
    (hNonRes2 : α 0 * star (α 1) ≠ β 1 * star (β 0)) :
    fullSliceASpan ctx ≠ ⊥ := by
  have hxy : x ≠ y := fun h => by have := congrArg Prod.fst h; rw [hx, hy] at this; exact zero_ne_one this
  have hgU := siteGate_unitary_of_localLiftA_mem_G ctx hg
  -- Step 1: Column `k₀` is unitarily factored: `siteBlock g p k₀ = u p • U`.
  obtain ⟨u, U, hUl, hUr, hCol⟩ :=
    multiEdge_siteASubgroupSpan_eq_bot_isolated_colFactored ctx H hk hBot hg k₀ hIsoOut
  have hux : u x ≠ 0 := fun h0 => hxk (by rw [hCol x, h0, zero_smul])
  have huy : u y ≠ 0 := fun h0 => hyk (by rw [hCol y, h0, zero_smul])
  have hU_ne : U ≠ 0 := fun h0 => hxk (by rw [hCol x, h0, smul_zero])
  have hu_out : ∀ r : Label B, r ≠ x → r ≠ y → u r = 0 := by
    intro r hrx hry
    have h0 := hSupp r hrx hry
    rw [hCol r] at h0
    exact (smul_eq_zero.mp h0).resolve_right hU_ne
  -- Step 2: `‖u x‖² + ‖u y‖² = 1`, hence `‖u x‖² < 1`, so some `r ≠ k₀` has `siteBlock g x r ≠ 0`!
  have hNormSum : Complex.normSq (u x) + Complex.normSq (u y) = 1 := by
    have h1 := congrArg Complex.re (congrFun (congrFun hgU.1 (0, k₀)) (0, k₀))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
      Complex.one_re, Complex.re_sum] at h1
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), Finset.sum_comm] at h1
    rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Label B)))] at h1
    · rw [Finset.sum_pair hxy] at h1
      have hTerm : ∀ p : Label B,
          ∑ a : Qubit, (star (g (a, p) (0, k₀)) * g (a, p) (0, k₀)).re = Complex.normSq (u p) := by
        intro p
        have hBlk : ∀ a : Qubit, g (a, p) (0, k₀) = u p * U a 0 := fun a => by
          have := congrFun (congrFun (hCol p) a) 0
          simpa [siteBlock, Matrix.smul_apply, smul_eq_mul] using this
        have hU00 : ∑ a : Qubit, Complex.normSq (U a 0) = 1 := by
          have hE := congrArg Complex.re (congrFun (congrFun hUl 0) 0)
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
            Complex.one_re, Complex.re_sum] at hE
          rw [← hE]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        calc ∑ a : Qubit, (star (g (a, p) (0, k₀)) * g (a, p) (0, k₀)).re
            = ∑ a : Qubit, Complex.normSq (u p) * Complex.normSq (U a 0) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [hBlk a, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
                  map_mul]
          _ = Complex.normSq (u p) * ∑ a : Qubit, Complex.normSq (U a 0) := by
                rw [← Finset.mul_sum]
          _ = Complex.normSq (u p) := by rw [hU00, mul_one]
      rw [hTerm x, hTerm y] at h1
      exact h1
    · intro r _ hrNot
      have hrx : r ≠ x := fun h => hrNot (by simp [h])
      have hry : r ≠ y := fun h => hrNot (by simp [h])
      refine Finset.sum_eq_zero fun a _ => ?_
      have hE := congrFun (congrFun (hSupp r hrx hry) a) 0
      simp only [siteBlock, Matrix.zero_apply] at hE
      simp [hE]
  have hExR : ∃ r : Label B, r ≠ k₀ ∧ siteBlock g x r ≠ 0 := by
    by_contra hAll
    push_neg at hAll
    have h1 := congrArg Complex.re (congrFun (congrFun hgU.2 (0, x)) (0, x))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
      Complex.one_re, Complex.re_sum] at h1
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), Finset.sum_comm] at h1
    rw [Finset.sum_eq_single k₀] at h1
    · have hTermK0 : ∑ a : Qubit, (g (0, x) (a, k₀) * star (g (0, x) (a, k₀))).re =
          Complex.normSq (u x) := by
        have hBlk : ∀ a : Qubit, g (0, x) (a, k₀) = u x * U 0 a := fun a => by
          have := congrFun (congrFun (hCol x) 0) a
          simpa [siteBlock, Matrix.smul_apply, smul_eq_mul] using this
        have hU00 : ∑ a : Qubit, Complex.normSq (U 0 a) = 1 := by
          have hE := congrArg Complex.re (congrFun (congrFun hUr 0) 0)
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
            Complex.one_re, Complex.re_sum] at hE
          rw [← hE]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        calc ∑ a : Qubit, (g (0, x) (a, k₀) * star (g (0, x) (a, k₀))).re
            = ∑ a : Qubit, Complex.normSq (u x) * Complex.normSq (U 0 a) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [hBlk a, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, map_mul]
          _ = Complex.normSq (u x) * ∑ a : Qubit, Complex.normSq (U 0 a) := by
                rw [← Finset.mul_sum]
          _ = Complex.normSq (u x) := by rw [hU00, mul_one]
      rw [hTermK0] at h1
      have hPosY : 0 < Complex.normSq (u y) := Complex.normSq_pos.mpr huy
      linarith
    · intro r _ hrk
      refine Finset.sum_eq_zero fun a _ => ?_
      have hE := congrFun (congrFun (hAll r hrk) 0) a
      simp only [siteBlock, Matrix.zero_apply] at hE
      simp [hE]
    · simp
  obtain ⟨r, hrk, hxr⟩ := hExR
  let A : QMat := (siteBlock g x r)ᴴ
  have hAne : A ≠ 0 := fun h0 => hxr (by have := congrArg Matrix.conjTranspose h0; simpa [A] using this)
  -- Step 3: Column orthogonality `gᴴ * g = 1` at `(r, k₀)` eliminates `(siteBlock g y r)ᴴ`!
  have hElimY : u y • (siteBlock g y r)ᴴ = -(u x • A) := by
    have hOrth : (siteBlock g x r)ᴴ * siteBlock g x k₀ + (siteBlock g y r)ᴴ * siteBlock g y k₀ = 0 := by
      have hSum := siteBlock_mul_eq gᴴ g r k₀
      rw [hgU.1] at hSum
      have hZero : siteBlock (1 : SiteGate B) r k₀ = 0 := by
        ext a b; simp [siteBlock, hrk]
      rw [hZero] at hSum
      rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Label B)))] at hSum
      · rw [Finset.sum_pair hxy, siteBlock_conjTranspose, siteBlock_conjTranspose] at hSum
        exact hSum.symm
      · intro p _ hpNot
        have hpx : p ≠ x := fun h => hpNot (by simp [h])
        have hpy : p ≠ y := fun h => hpNot (by simp [h])
        rw [hSupp p hpx hpy, Matrix.mul_zero]
    rw [hCol x, hCol y, Matrix.mul_smul, Matrix.mul_smul] at hOrth
    have hMulU : (u x • A + u y • (siteBlock g y r)ᴴ) * U = 0 := by
      simpa [A, Matrix.add_mul, Matrix.smul_mul] using hOrth
    have hEq0 : u x • A + u y • (siteBlock g y r)ᴴ = 0 := by
      calc u x • A + u y • (siteBlock g y r)ᴴ
          = ((u x • A + u y • (siteBlock g y r)ᴴ) * U) * Uᴴ := by
              rw [Matrix.mul_assoc, hUr, Matrix.mul_one]
        _ = 0 := by rw [hMulU, Matrix.zero_mul]
    exact eq_neg_of_add_eq_zero_right hEq0
  -- Step 4: Evaluate `W := sharedTemporalOp ctx.LA ctx.LB * localLiftA g ∈ ctx.G` on `E_{k₀, r}`!
  let W : Gate B := sharedTemporalOp (B := B) ctx.LA ctx.LB * localLiftA g
  have hWmem : W ∈ ctx.G := ctx.hG_mul _ ctx.hD_mem _ hg
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single k₀ r (1 : ℂ)) :=
    (single_nonEdge_mem_kernel_and_sectorPure ctx H hk (Ne.symm hrk) (hIsoIn r hrk)).1
  let C_A : QMat := (ctx.LA 1)ᴴ * ctx.LA 0
  let C_B : QMat := (ctx.LB 1)ᴴ * ctx.LB 0
  have hOpMem : ∀ M_A M_B : QMat,
      (A * M_A * U) ⊗ₖ M_B - (A * (C_A * M_A * C_Aᴴ) * U) ⊗ₖ (C_B * M_B * C_Bᴴ) ∈
        operatorKernelSpan ctx := by
    intro M_A M_B
    let P_A : QMat := ctx.LA 0 * M_A * (ctx.LA 0)ᴴ
    let P_B : QMat := ctx.LB 0 * M_B * (ctx.LB 0)ᴴ
    have hMem0 : operatorEffect W (Matrix.single k₀ r (1 : ℂ)) ((P_A ⊗ₖ P_B) ⊗ₖ (1 : BusMat B)) ∈
        operatorKernelSpan ctx :=
      Submodule.subset_span
        ⟨(⟨W, hWmem⟩, ⟨Matrix.single k₀ r (1 : ℂ), hX⟩, P_A ⊗ₖ P_B, 0), by simp⟩
    have hEval : operatorEffect W (Matrix.single k₀ r (1 : ℂ)) ((P_A ⊗ₖ P_B) ⊗ₖ (1 : BusMat B)) =
        u x • ((A * M_A * U) ⊗ₖ M_B - (A * (C_A * M_A * C_Aᴴ) * U) ⊗ₖ (C_B * M_B * C_Bᴴ)) := by
      rw [operatorEffect_single_eval]
      rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Label B)))]
      · rw [Finset.sum_pair hxy]
        have hWblock : ∀ p k : Label B,
            matterBlock W p k = (ctx.LA p.1 * siteBlock g p k) ⊗ₖ ctx.LB p.1 := fun p k => by
          rw [matterBlock_sharedTemporalOp_mul, matterBlock_localLiftA_eq,
            ← Matrix.mul_kronecker_mul, Matrix.mul_one]
        have hL0A : (ctx.LA 0)ᴴ * P_A * ctx.LA 0 = M_A := by
          simp only [P_A, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (ctx.LA 0)ᴴ, (ctx.hLA_unit 0).1, Matrix.one_mul, Matrix.mul_one]
        have hL0B : (ctx.LB 0)ᴴ * P_B * ctx.LB 0 = M_B := by
          simp only [P_B, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (ctx.LB 0)ᴴ, (ctx.hLB_unit 0).1, Matrix.one_mul, Matrix.mul_one]
        have hL1A : (ctx.LA 1)ᴴ * P_A * ctx.LA 1 = C_A * M_A * C_Aᴴ := by
          simp only [P_A, C_A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
        have hL1B : (ctx.LB 1)ᴴ * P_B * ctx.LB 1 = C_B * M_B * C_Bᴴ := by
          simp only [P_B, C_B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
        have hTx : (matterBlock W x r)ᴴ * (P_A ⊗ₖ P_B) * matterBlock W x k₀ =
            u x • ((A * M_A * U) ⊗ₖ M_B) := by
          rw [hWblock x r, hWblock x k₀, hx, hCol x, Matrix.conjTranspose_kronecker,
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul]
          have hAeq : (siteBlock g x r)ᴴ * (ctx.LA 0)ᴴ * P_A * (ctx.LA 0 * (u x • U)) =
              u x • (A * M_A * U) := by
            rw [Matrix.mul_smul, Matrix.mul_smul]
            congr 1
            calc (siteBlock g x r)ᴴ * (ctx.LA 0)ᴴ * P_A * (ctx.LA 0 * U)
                = A * ((ctx.LA 0)ᴴ * P_A * ctx.LA 0) * U := by simp only [A, Matrix.mul_assoc]
              _ = A * M_A * U := by rw [hL0A]
          rw [hAeq, hL0B, Matrix.smul_kronecker]
        have hTy : (matterBlock W y r)ᴴ * (P_A ⊗ₖ P_B) * matterBlock W y k₀ =
            -(u x • ((A * (C_A * M_A * C_Aᴴ) * U) ⊗ₖ (C_B * M_B * C_Bᴴ))) := by
          rw [hWblock y r, hWblock y k₀, hy, hCol y, Matrix.conjTranspose_kronecker,
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul]
          have hAeq : (siteBlock g y r)ᴴ * (ctx.LA 1)ᴴ * P_A * (ctx.LA 1 * (u y • U)) =
              -(u x • (A * (C_A * M_A * C_Aᴴ) * U)) := by
            rw [Matrix.mul_smul, Matrix.mul_smul]
            calc u y • ((siteBlock g y r)ᴴ * (ctx.LA 1)ᴴ * P_A * (ctx.LA 1 * U))
                = (u y • (siteBlock g y r)ᴴ) * ((ctx.LA 1)ᴴ * P_A * ctx.LA 1) * U := by
                    simp only [Matrix.smul_mul, Matrix.mul_assoc]
              _ = (-(u x • A)) * (C_A * M_A * C_Aᴴ) * U := by rw [hElimY, hL1A]
              _ = -(u x • (A * (C_A * M_A * C_Aᴴ) * U)) := by
                    simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc]
          have hNegK : ∀ X Y : QMat, (-X) ⊗ₖ Y = -(X ⊗ₖ Y) := fun X Y => by
            ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.kroneckerMap_apply]
          rw [hAeq, hL1B, hNegK, Matrix.smul_kronecker]
        rw [hTx, hTy, ← sub_eq_add_neg, ← smul_sub]
      · intro p _ hpNot
        have hpx : p ≠ x := fun h => hpNot (by simp [h])
        have hpy : p ≠ y := fun h => hpNot (by simp [h])
        have h0 : matterBlock W p k₀ = 0 := by
          rw [matterBlock_sharedTemporalOp_mul, matterBlock_localLiftA_eq, hSupp p hpx hpy]
          ext ⟨_, _⟩ ⟨_, _⟩; simp
        rw [h0, Matrix.mul_zero]
    rw [hEval] at hMem0
    have hSc := (operatorKernelSpan ctx).smul_mem (u x)⁻¹ hMem0
    rwa [smul_smul, inv_mul_cancel₀ hux, one_smul] at hSc
  -- Step 5: Spectral properties of `C_A` and `C_B` (`|α i|² = 1`, `|β i|² = 1`, `α 0 ≠ α 1`, `α 0 * star (α 1) ≠ 1`)!
  have hCA_unit : C_Aᴴ * C_A = 1 := by
    calc C_Aᴴ * C_A = (ctx.LA 0)ᴴ * (ctx.LA 1 * (ctx.LA 1)ᴴ) * ctx.LA 0 := by
            simp only [C_A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [(ctx.hLA_unit 1).2, Matrix.mul_one, (ctx.hLA_unit 0).1]
  have hCB_unit : C_Bᴴ * C_B = 1 := by
    calc C_Bᴴ * C_B = (ctx.LB 0)ᴴ * (ctx.LB 1 * (ctx.LB 1)ᴴ) * ctx.LB 0 := by
            simp only [C_B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [(ctx.hLB_unit 1).2, Matrix.mul_one, (ctx.hLB_unit 0).1]
  have hUnitAlpha : ∀ c : Qubit, star (α c) * α c = 1 := by
    intro c
    have hD : (Matrix.diagonal α)ᴴ * Matrix.diagonal α = 1 := by
      calc (Matrix.diagonal α)ᴴ * Matrix.diagonal α
          = (U_Aᴴ * C_A * U_A)ᴴ * (U_Aᴴ * C_A * U_A) := by rw [← hCA]
        _ = U_Aᴴ * C_Aᴴ * (U_A * U_Aᴴ) * C_A * U_A := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = U_Aᴴ * (C_Aᴴ * C_A) * U_A := by
              rw [hUAr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hCA_unit, Matrix.mul_one, hUAl]
    have hE := congrFun (congrFun hD c) c
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_two] using hE
  have hUnitBeta : ∀ c : Qubit, star (β c) * β c = 1 := by
    intro c
    have hD : (Matrix.diagonal β)ᴴ * Matrix.diagonal β = 1 := by
      calc (Matrix.diagonal β)ᴴ * Matrix.diagonal β
          = (U_Bᴴ * C_B * U_B)ᴴ * (U_Bᴴ * C_B * U_B) := by rw [← hCB]
        _ = U_Bᴴ * C_Bᴴ * (U_B * U_Bᴴ) * C_B * U_B := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = U_Bᴴ * (C_Bᴴ * C_B) * U_B := by
              rw [hUBr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hCB_unit, Matrix.mul_one, hUBl]
    have hE := congrFun (congrFun hD c) c
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_two] using hE
  have hα01 : α 0 ≠ α 1 := by
    intro hEq
    apply ctx.hTO_not_prop.1 (α 0)
    have hCA_eq : C_A = α 0 • (1 : QMat) := by
      have hDiag : Matrix.diagonal α = α 0 • (1 : QMat) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [hEq]
      calc C_A = U_A * (U_Aᴴ * C_A * U_A) * U_Aᴴ := by
              simp only [Matrix.mul_assoc]; rw [hUAr, Matrix.mul_one, ← Matrix.mul_assoc U_A, hUAr, Matrix.one_mul]
        _ = U_A * (α 0 • (1 : QMat)) * U_Aᴴ := by rw [hCA, hDiag]
        _ = α 0 • (1 : QMat) := by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUAr]
    calc ctx.LA 0 = (ctx.LA 1 * (ctx.LA 1)ᴴ) * ctx.LA 0 := by rw [(ctx.hLA_unit 1).2, Matrix.one_mul]
      _ = ctx.LA 1 * C_A := by simp only [C_A, Matrix.mul_assoc]
      _ = α 0 • ctx.LA 1 := by rw [hCA_eq, Matrix.mul_smul, Matrix.mul_one]
  have hEtaNe1 : α 0 * star (α 1) ≠ 1 := by
    intro h1
    apply hα01
    calc α 0 = α 0 * (star (α 1) * α 1) := by rw [hUnitAlpha 1, mul_one]
      _ = (α 0 * star (α 1)) * α 1 := by ring
      _ = α 1 := by rw [h1, one_mul]
  -- Conjugation action of `C_A` and `C_B` on eigenbasis matrix units:
  have hConjUnit : ∀ (V D : QMat) (d : Qubit → ℂ),
      Vᴴ * V = 1 → V * Vᴴ = 1 → Vᴴ * D * V = Matrix.diagonal d →
      ∀ i j : Qubit,
        D * (V * Matrix.single i j (1 : ℂ) * Vᴴ) * Dᴴ =
          (d i * star (d j)) • (V * Matrix.single i j (1 : ℂ) * Vᴴ) := by
    intro V D d hVl hVr hDiag i j
    have hD_eq : D = V * Matrix.diagonal d * Vᴴ := by
      calc D = V * (Vᴴ * D * V) * Vᴴ := by
              simp only [Matrix.mul_assoc]; rw [hVr, Matrix.mul_one, ← Matrix.mul_assoc V, hVr, Matrix.one_mul]
        _ = V * Matrix.diagonal d * Vᴴ := by rw [hDiag]
    have hDH_eq : Dᴴ = V * (Matrix.diagonal d)ᴴ * Vᴴ := by
      rw [hD_eq]; simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hInner : Matrix.diagonal d * Matrix.single i j (1 : ℂ) * (Matrix.diagonal d)ᴴ =
        (d i * star (d j)) • Matrix.single i j (1 : ℂ) := by
      ext a b
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Matrix.diagonal_apply,
          Matrix.single_apply, Fin.sum_univ_two]
    calc D * (V * Matrix.single i j (1 : ℂ) * Vᴴ) * Dᴴ
        = V * (Matrix.diagonal d * Matrix.single i j (1 : ℂ) * (Matrix.diagonal d)ᴴ) * Vᴴ := by
            rw [hDH_eq, hD_eq]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Vᴴ V, hVl, Matrix.one_mul, ← Matrix.mul_assoc Vᴴ V, hVl, Matrix.one_mul]
      _ = (d i * star (d j)) • (V * Matrix.single i j (1 : ℂ) * Vᴴ) := by
            rw [hInner, Matrix.mul_smul, Matrix.smul_mul]
  -- Step 6: Both `A * F01 * U` and `A * F10 * U` lie in `fullSliceASpan ctx`!
  let F01 : QMat := U_A * Matrix.single (0 : Qubit) 1 (1 : ℂ) * U_Aᴴ
  let F10 : QMat := U_A * Matrix.single (1 : Qubit) 0 (1 : ℂ) * U_Aᴴ
  have hNonZeroProd : ∀ (i j k l : Qubit), i ≠ j →
      1 - (α i * star (α j)) * (β k * star (β l)) ≠ 0 := by
    intro i j k l hij h0
    have hEq : (α i * star (α j)) * (β k * star (β l)) = 1 := (sub_eq_zero.mp h0).symm
    have hInv : α i * star (α j) = β l * star (β k) := by
      calc α i * star (α j)
          = (α i * star (α j)) * ((star (β k) * β k) * (star (β l) * β l)) := by
              rw [hUnitBeta k, hUnitBeta l, mul_one, mul_one]
        _ = ((α i * star (α j)) * (β k * star (β l))) * (β l * star (β k)) := by ring
        _ = β l * star (β k) := by rw [hEq, one_mul]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp only [Fin.mk_zero, Fin.mk_one] at hInv ⊢
    · exact hij rfl
    · exact hij rfl
    · exact hij rfl
    · exact hij rfl
    · rw [mul_comm (β 0), hUnitBeta 0] at hInv; exact hEtaNe1 hInv
    · exact hNonRes2 hInv
    · exact hNonRes1 hInv
    · rw [mul_comm (β 1), hUnitBeta 1] at hInv; exact hEtaNe1 hInv
    · rw [mul_comm (β 0), hUnitBeta 0] at hInv
      apply hEtaNe1
      have hStar := congrArg star hInv
      simpa [mul_comm] using hStar
    · apply hNonRes1
      have hStar := congrArg star hInv
      simpa [mul_comm] using hStar
    · apply hNonRes2
      have hStar := congrArg star hInv
      simpa [mul_comm] using hStar
    · rw [mul_comm (β 1), hUnitBeta 1] at hInv
      apply hEtaNe1
      have hStar := congrArg star hInv
      simpa [mul_comm] using hStar
    · exact hij rfl
    · exact hij rfl
    · exact hij rfl
    · exact hij rfl
  have hInSlice : ∀ i j : Qubit, i ≠ j →
      A * (U_A * Matrix.single i j (1 : ℂ) * U_Aᴴ) * U ∈ fullSliceASpan ctx := by
    intro i j hij E
    let Fij : QMat := U_A * Matrix.single i j (1 : ℂ) * U_Aᴴ
    have hBasisMem : ∀ k l : Qubit,
        (A * Fij * U) ⊗ₖ (U_B * Matrix.single k l (1 : ℂ) * U_Bᴴ) ∈ operatorKernelSpan ctx := by
      intro k l
      let Ekl : QMat := U_B * Matrix.single k l (1 : ℂ) * U_Bᴴ
      have hM := hOpMem Fij Ekl
      rw [hConjUnit U_A C_A α hUAl hUAr hCA i j, hConjUnit U_B C_B β hUBl hUBr hCB k l,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_kronecker, Matrix.kronecker_smul,
        smul_smul] at hM
      have hSub : (A * Fij * U) ⊗ₖ Ekl -
          ((α i * star (α j)) * (β k * star (β l))) • ((A * Fij * U) ⊗ₖ Ekl) =
          (1 - (α i * star (α j)) * (β k * star (β l))) • ((A * Fij * U) ⊗ₖ Ekl) := by
        rw [sub_smul, one_smul]
      rw [hSub] at hM
      have hc := hNonZeroProd i j k l hij
      have hSc := (operatorKernelSpan ctx).smul_mem (1 - (α i * star (α j)) * (β k * star (β l)))⁻¹ hM
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hSc
    rw [qmat_eq_sum_conj_single U_B hUBr E]
    have hExpand : (A * Fij * U) ⊗ₖ
        (∑ k : Qubit, ∑ l : Qubit, ((U_Bᴴ * E * U_B) k l) • (U_B * Matrix.single k l (1 : ℂ) * U_Bᴴ)) =
        ∑ k : Qubit, ∑ l : Qubit,
          ((U_Bᴴ * E * U_B) k l) • ((A * Fij * U) ⊗ₖ (U_B * Matrix.single k l (1 : ℂ) * U_Bᴴ)) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hExpand]
    exact Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ =>
      (operatorKernelSpan ctx).smul_mem _ (hBasisMem k l)
  -- Step 7: At least one of `A * F01 * U` or `A * F10 * U` is nonzero!
  have hNeOr : A * F01 * U ≠ 0 ∨ A * F10 * U ≠ 0 := by
    by_contra hBoth
    push_neg at hBoth
    have hEq0 : ∀ i j : Qubit, A * (U_A * Matrix.single i j (1 : ℂ) * U_Aᴴ) * U = 0 →
        ∀ a : Qubit, (A * U_A) a i = 0 := by
      intro i j hZ a
      have hZ' : (A * U_A) * Matrix.single i j (1 : ℂ) = 0 := by
        calc (A * U_A) * Matrix.single i j (1 : ℂ)
            = (A * (U_A * Matrix.single i j (1 : ℂ) * U_Aᴴ) * U) * (Uᴴ * U_A) := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul, hUAl, Matrix.mul_one]
          _ = 0 := by rw [hZ, Matrix.zero_mul]
      have hE := congrFun (congrFun hZ' a) j
      rw [Matrix.mul_apply, Finset.sum_eq_single i] at hE
      · simpa [Matrix.single_apply] using hE
      · intro k _ hki; simp [Ne.symm hki]
      · simp
    have hAU_zero : A * U_A = 0 := by
      ext a i
      fin_cases i
      · exact hEq0 0 1 hBoth.1 a
      · exact hEq0 1 0 hBoth.2 a
    apply hAne
    calc A = (A * U_A) * U_Aᴴ := by rw [Matrix.mul_assoc, hUAr, Matrix.mul_one]
      _ = 0 := by rw [hAU_zero, Matrix.zero_mul]
  intro hBotF
  rcases hNeOr with h01 | h10
  · have hM := hInSlice 0 1 zero_ne_one
    rw [hBotF] at hM
    exact h01 (by simpa using hM)
  · have hM := hInSlice 1 0 one_ne_zero
    rw [hBotF] at hM
    exact h10 (by simpa using hM)

/-- **NON-RESONANT CLOCK MIXED-ISOLATED-COLUMN OBSTRUCTION (`S10-NonRes-MixedIso-B`, Exact Site-B Mirror):** -/
theorem mixed_isolated_col_fullSliceB_ne_bot_of_nonresonant_clocks
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteBSubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1)
    (k₀ : Label B)
    (hIsoOut : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0)
    (hIsoIn : ∀ r : Label B, r ≠ k₀ → H r k₀ = 0)
    (hxk : siteBlock g x k₀ ≠ 0) (hyk : siteBlock g y k₀ ≠ 0)
    (hSupp : ∀ r : Label B, r ≠ x → r ≠ y → siteBlock g r k₀ = 0)
    (U_A U_B : QMat) (α β : Qubit → ℂ)
    (hUAl : U_Aᴴ * U_A = 1) (hUAr : U_A * U_Aᴴ = 1)
    (hUBl : U_Bᴴ * U_B = 1) (hUBr : U_B * U_Bᴴ = 1)
    (hCA : U_Aᴴ * ((ctx.LA 1)ᴴ * ctx.LA 0) * U_A = Matrix.diagonal α)
    (hCB : U_Bᴴ * ((ctx.LB 1)ᴴ * ctx.LB 0) * U_B = Matrix.diagonal β)
    (hNonRes1 : α 0 * star (α 1) ≠ β 0 * star (β 1))
    (hNonRes2 : α 0 * star (α 1) ≠ β 1 * star (β 0)) :
    fullSliceBSpan ctx ≠ ⊥ := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  have hNonRes1' : β 0 * star (β 1) ≠ α 0 * star (α 1) := Ne.symm hNonRes1
  have hNonRes2' : β 0 * star (β 1) ≠ α 1 * star (α 0) := by
    intro hEq
    apply hNonRes2
    have hStar := congrArg star hEq
    simpa [mul_comm] using hStar.symm
  have h := mixed_isolated_col_fullSliceA_ne_bot_of_nonresonant_clocks ctx.swap H hkSw hBot
    ((localLiftA_mem_G_swap_iff ctx g).mpr hg) hx hy k₀ hIsoOut hIsoIn hxk hyk hSupp
    U_B U_A β α hUBl hUBr hUAl hUAr hCB hCA hNonRes1' hNonRes2'
  rwa [fullSliceBSpan_eq_fullSliceASpan_swap]

/-- **100% UNCONDITIONAL SINGLE-EDGE `r_op = 4` ARBITRARY-WORD CLOSURE UNDER NON-RESONANT CLOCKS
(`S10-SingleEdge-r4-NonRes-Uncond`):**
Eliminates `LetterNoMixedIsolatedCol` completely! ZERO `hBranch`, ZERO `hNe`, ZERO `HasFactoredColumn`,
ZERO `LetterNoMixedIsolatedCol`, ZERO partner-gate assumptions! -/
theorem singleEdge_r4_uncond_false_of_nonresonant_clocks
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
    (U_A U_B : QMat) (α β : Qubit → ℂ)
    (hUAl : U_Aᴴ * U_A = 1) (hUAr : U_A * U_Aᴴ = 1)
    (hUBl : U_Bᴴ * U_B = 1) (hUBr : U_B * U_Bᴴ = 1)
    (hCA : U_Aᴴ * ((ctx.LA 1)ᴴ * ctx.LA 0) * U_A = Matrix.diagonal α)
    (hCB : U_Bᴴ * ((ctx.LB 1)ᴴ * ctx.LB 0) * U_B = Matrix.diagonal β)
    (hNonRes1 : α 0 * star (α 1) ≠ β 0 * star (β 1))
    (hNonRes2 : α 0 * star (α 1) ≠ β 1 * star (β 0)) :
    False := by
  by_cases hNoMix : ∀ l ∈ word, LetterNoMixedIsolatedCol x y l
  · exact singleEdge_r4_false_of_word_no_mixed_isolated_col ctx H hd hn hk K f hCompare
      x y hx hy he hSingle hFull word hT hMem hNoMix
  · -- Some letter `l ∈ word` has a mixed isolated column `k₀ ∉ {x, y}` hitting BOTH `x` and `y`!
    by_cases hBotA : siteASubgroupSpan ctx = ⊥
    · by_cases hBotB : siteBSubgroupSpan ctx = ⊥
      · push_neg at hNoMix
        obtain ⟨l, hl, hMix⟩ := hNoMix
        have hIsoOut : ∀ k₀ : Label B, k₀ ≠ x → k₀ ≠ y → ∀ r : Label B, r ≠ k₀ → H k₀ r = 0 := by
          intro k₀ hk0x hk0y r _; by_contra hNe
          rcases hSingle k₀ r hNe with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
        have hIsoIn : ∀ k₀ : Label B, k₀ ≠ x → k₀ ≠ y → ∀ r : Label B, r ≠ k₀ → H r k₀ = 0 := by
          intro k₀ hk0x hk0y r _; by_contra hNe
          rcases hSingle r k₀ hNe with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> tauto
        have hxy : x ≠ y := fun h => by have := congrArg Prod.fst h; rw [hx, hy] at this; exact zero_ne_one this
        cases l with
        | siteA g =>
            simp only [LetterNoMixedIsolatedCol, not_forall, not_or] at hMix
            obtain ⟨k₀, hk0x, hk0y, hxk, hyk⟩ := hMix
            have hClique := (isolatedRow_and_isolatedCol_clique_of_siteASubgroupSpan_eq_bot
              ctx H hk hBotA (hMem _ hl)).2 k₀ (hIsoOut k₀ hk0x hk0y)
            have hSupp : ∀ r : Label B, r ≠ x → r ≠ y → siteBlock g r k₀ = 0 := by
              intro r hrx hry
              have hHrx : H r x = 0 := by
                by_contra hNe
                rcases hSingle r x hNe with ⟨_, hEq⟩ | ⟨hEq, _⟩
                · exact hxy hEq
                · exact hry hEq
              exact (hClique x r (Ne.symm hrx) hHrx).resolve_left hxk
            have hFA := mixed_isolated_col_fullSliceA_ne_bot_of_nonresonant_clocks ctx H hk hBotA
              (hMem _ hl) hx hy k₀ (hIsoOut k₀ hk0x hk0y) (hIsoIn k₀ hk0x hk0y) hxk hyk hSupp
              U_A U_B α β hUAl hUAr hUBl hUBr hCA hCB hNonRes1 hNonRes2
            have hPos : 0 < Module.finrank ℂ (fullSliceASpan ctx) := by
              by_contra h0; exact hFA (Submodule.finrank_eq_zero.mp (by omega))
            obtain ⟨⟨M, hM⟩, hMne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPos
            exact ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceA ctx hFull hM (by simpa using hMne)
        | siteB g =>
            simp only [LetterNoMixedIsolatedCol, not_forall, not_or] at hMix
            obtain ⟨k₀, hk0x, hk0y, hxk, hyk⟩ := hMix
            have hClique := (isolatedRow_and_isolatedCol_clique_of_siteBSubgroupSpan_eq_bot
              ctx H hk hBotB (hMem _ hl)).2 k₀ (hIsoOut k₀ hk0x hk0y)
            have hSupp : ∀ r : Label B, r ≠ x → r ≠ y → siteBlock g r k₀ = 0 := by
              intro r hrx hry
              have hHrx : H r x = 0 := by
                by_contra hNe
                rcases hSingle r x hNe with ⟨_, hEq⟩ | ⟨hEq, _⟩
                · exact hxy hEq
                · exact hry hEq
              exact (hClique x r (Ne.symm hrx) hHrx).resolve_left hxk
            have hFB := mixed_isolated_col_fullSliceB_ne_bot_of_nonresonant_clocks ctx H hk hBotB
              (hMem _ hl) hx hy k₀ (hIsoOut k₀ hk0x hk0y) (hIsoIn k₀ hk0x hk0y) hxk hyk hSupp
              U_A U_B α β hUAl hUAr hUBl hUBr hCA hCB hNonRes1 hNonRes2
            have hPos : 0 < Module.finrank ℂ (fullSliceBSpan ctx) := by
              by_contra h0; exact hFB (Submodule.finrank_eq_zero.mp (by omega))
            obtain ⟨⟨M, hM⟩, hMne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPos
            exact ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceB_canon ctx hFull hM (by simpa using hMne)
      · have hPos : 0 < Module.finrank ℂ (siteBSubgroupSpan ctx) := by
          by_contra h0; exact hBotB (Submodule.finrank_eq_zero.mp (by omega))
        obtain ⟨⟨N, hN⟩, hNne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPos
        exact ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceB_canon ctx hFull
          (siteBSubgroupSpan_le_fullSliceBSpan ctx hN) (by simpa using hNne)
    · have hPos : 0 < Module.finrank ℂ (siteASubgroupSpan ctx) := by
        by_contra h0; exact hBotA (Submodule.finrank_eq_zero.mp (by omega))
      obtain ⟨⟨N, hN⟩, hNne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPos
      exact ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceA ctx hFull
        (siteASubgroupSpan_le_fullSliceASpan ctx hN) (by simpa using hNne)

/-- Helper: at `operatorSchmidtRank ctx = 4`, left multiplication by `R ⊗ₖ 1` on `ctx.ω.matrix` is faithful! -/
private theorem qmat_eq_zero_of_kronecker_one_mul_omega_eq_zero
    (ctx : QuantumContext B) (hFull : operatorSchmidtRank ctx = 4)
    {R : QMat} (hZero : (R ⊗ₖ (1 : QMat)) * ctx.ω.matrix = 0) : R = 0 := by
  have hKerBot : LinearMap.ker (marginalMapA ctx) = ⊥ := by
    have hRN := LinearMap.finrank_range_add_finrank_ker (marginalMapA ctx)
    have hDimQ : Module.finrank ℂ QMat = 4 := by simp [QMat, CMatrix, Module.finrank_matrix]
    have hRg : Module.finrank ℂ (LinearMap.range (marginalMapA ctx)) = 4 := hFull
    rw [hDimQ, hRg] at hRN
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hMem : R ∈ LinearMap.ker (marginalMapA ctx) := by
    rw [LinearMap.mem_ker]
    ext E
    simp only [marginalMapA, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
    have hFact : R ⊗ₖ E = ((1 : QMat) ⊗ₖ E) * (R ⊗ₖ (1 : QMat)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    calc (ctx.ω.matrix * (R ⊗ₖ E)).trace
        = (ctx.ω.matrix * ((1 : QMat) ⊗ₖ E) * (R ⊗ₖ (1 : QMat))).trace := by
            rw [hFact, Matrix.mul_assoc]
      _ = ((R ⊗ₖ (1 : QMat)) * (ctx.ω.matrix * ((1 : QMat) ⊗ₖ E))).trace :=
            Matrix.trace_mul_comm _ _
      _ = (((R ⊗ₖ (1 : QMat)) * ctx.ω.matrix) * ((1 : QMat) ⊗ₖ E)).trace := by
            rw [Matrix.mul_assoc]
      _ = 0 := by rw [hZero, Matrix.zero_mul, Matrix.trace_zero]
  rw [hKerBot] at hMem
  simpa using hMem

/-- **SINGLE-SITE `r_op = 4` MIXED-ISOLATED-COLUMN IDEMPOTENT CLOSURE (`S10-SingleSite-Idempotent-A`):**
Works EVEN UNDER RESONANT CLOCKS! If `ctx.T = localLiftA g` (any single-site A circuit!) at
`operatorSchmidtRank ctx = 4`, then NO `H`-isolated column `k₀` of `g` can be supported on `{x, y}`
with `x.1 = 0, y.1 = 1` and BOTH `siteBlock g x k₀ ≠ 0` and `siteBlock g y k₀ ≠ 0`! -/
theorem singleSite_r4_false_of_mixed_isolated_col_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hFull : operatorSchmidtRank ctx = 4)
    {g : SiteGate B} (hT : ctx.T = localLiftA g)
    {x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1)
    (k₀ : Label B) (hIsoOut : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0)
    (hxk : siteBlock g x k₀ ≠ 0) (hyk : siteBlock g y k₀ ≠ 0)
    (hSupp : ∀ r : Label B, r ≠ x → r ≠ y → siteBlock g r k₀ = 0) :
    False := by
  have hxy : x ≠ y := fun h => by have := congrArg Prod.fst h; rw [hx, hy] at this; exact zero_ne_one this
  have hg : localLiftA g ∈ ctx.G := hT ▸ ctx.hT_mem
  have hgU := siteGate_unitary_of_localLiftA_mem_G ctx hg
  have hBotA : siteASubgroupSpan ctx = ⊥ := by
    have hLe := siteASubgroupSpan_finrank_add_opSchmidtRank_le_four ctx
    rw [hFull] at hLe
    exact Submodule.finrank_eq_zero.mp (by omega)
  obtain ⟨u, U, hUl, _, hCol⟩ :=
    multiEdge_siteASubgroupSpan_eq_bot_isolated_colFactored ctx H hk hBotA hg k₀ hIsoOut
  have hux : u x ≠ 0 := fun h0 => hxk (by rw [hCol x, h0, zero_smul])
  have huy : u y ≠ 0 := fun h0 => hyk (by rw [hCol y, h0, zero_smul])
  -- Compute `matterBlock (reachedOrderReflection ctx) j i = R j i ⊗ₖ 1`!
  let sgn : Label B → ℂ := fun p => if p.1 = 0 then 1 else -1
  let R : Label B → Label B → QMat := fun j i =>
    ∑ p : Label B, sgn p • ((siteBlock g p j)ᴴ * siteBlock g p i)
  have hReflBlk : ∀ j i : Label B,
      matterBlock (reachedOrderReflection ctx) j i = R j i ⊗ₖ (1 : QMat) := by
    intro j i
    have hZblk : ∀ p q : Label B,
        matterBlock (outputOrderSign (M := Label B) Prod.fst) p q =
          if p = q then sgn p • (1 : Matter) else 0 := by
      intro p q
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      by_cases hpq : p = q
      · subst hpq
        simp [matterBlock, outputOrderSign, Matrix.submatrix_apply, Matrix.diagonal_apply, sgn,
          Matrix.one_apply]
      · simp [matterBlock, outputOrderSign, Matrix.submatrix_apply, hpq]
    have hTadj : ctx.Tᴴ = localLiftA gᴴ := by
      rw [hT]; ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      simp only [Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftA_apply]
      by_cases hb : b1 = b2
      · subst hb; simp
      · simp [hb, Ne.symm hb]
    calc matterBlock (reachedOrderReflection ctx) j i
        = ∑ p : Label B, matterBlock (ctx.Tᴴ * outputOrderSign Prod.fst) j p * matterBlock ctx.T p i :=
            matterBlock_mul_eq _ _ j i
      _ = ∑ p : Label B, (sgn p • matterBlock ctx.Tᴴ j p) * matterBlock ctx.T p i := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [matterBlock_mul_eq, Finset.sum_eq_single p]
            · rw [hZblk p p, if_pos rfl, Matrix.mul_smul, Matrix.mul_one]
            · intro q _ hqp; rw [hZblk q p, if_neg hqp, Matrix.mul_zero]
            · simp
      _ = ∑ p : Label B, sgn p • (((siteBlock g p j)ᴴ * siteBlock g p i) ⊗ₖ (1 : QMat)) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [hTadj, hT, matterBlock_localLiftA_eq, matterBlock_localLiftA_eq,
              siteBlock_conjTranspose, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      _ = R j i ⊗ₖ (1 : QMat) := by
            ext ⟨a1, b1⟩ ⟨a2, b2⟩
            simp only [R, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
              smul_eq_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => by ring
  -- Off-diagonal blocks `R j i = 0` for `j ≠ i` via `hCompare` + faithfulness at `r_op = 4`!
  have hOffZero : ∀ j i : Label B, j ≠ i → R j i = 0 := by
    intro j i hji
    apply qmat_eq_zero_of_kronecker_one_mul_omega_eq_zero ctx hFull
    have hBlk : matterBlock (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) j i = 0 := by
      rw [hCompare]
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp [matterBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hji]
    have hLHS : matterBlock (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) j i =
        (R j i ⊗ₖ (1 : QMat)) * ctx.ω.matrix := by
      rw [matterBlock_mul_eq, Finset.sum_eq_single i]
      · rw [hReflBlk j i]
        have hOM : matterBlock (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) i i = ctx.ω.matrix := by
          ext ⟨_, _⟩ ⟨_, _⟩; simp [matterBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
        rw [hOM]
      · intro t _ hti
        have hOM : matterBlock (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) t i = 0 := by
          ext ⟨_, _⟩ ⟨_, _⟩; simp [matterBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hti]
        rw [hOM, Matrix.mul_zero]
      · simp
    rwa [hLHS] at hBlk
  -- `(reachedOrderReflection ctx)² = 1` ⇒ `(R k₀ k₀)² = 1`!
  have hSq1 : R k₀ k₀ * R k₀ k₀ = 1 := by
    have hReflSq : reachedOrderReflection ctx * reachedOrderReflection ctx = 1 := by
      have hZsq : outputOrderSign (M := Label B) Prod.fst * outputOrderSign Prod.fst = 1 := by
        rw [outputOrderSign, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; ext i; by_cases h : i.2.1 = 0 <;> simp [h]
      have hTunit := ctx.hG_unit ctx.T ctx.hT_mem
      calc reachedOrderReflection ctx * reachedOrderReflection ctx
          = ctx.Tᴴ * outputOrderSign Prod.fst * (ctx.T * ctx.Tᴴ) * outputOrderSign Prod.fst * ctx.T := by
              simp only [reachedOrderReflection, Matrix.mul_assoc]
        _ = ctx.Tᴴ * (outputOrderSign Prod.fst * outputOrderSign Prod.fst) * ctx.T := by
              rw [hTunit.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hZsq, Matrix.mul_one, hTunit.1]
    have hBlk := matterBlock_mul_eq (reachedOrderReflection ctx) (reachedOrderReflection ctx) k₀ k₀
    rw [hReflSq] at hBlk
    have hOneBlk : matterBlock (1 : Gate B) k₀ k₀ = 1 := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [matterBlock, Matrix.submatrix_apply, Matrix.one_apply]
    rw [hOneBlk, Finset.sum_eq_single k₀] at hBlk
    · rw [hReflBlk k₀ k₀, ← Matrix.mul_kronecker_mul, Matrix.mul_one] at hBlk
      ext a b
      have hE := congrFun (congrFun hBlk (a, 0)) (b, 0)
      simpa [Matrix.kroneckerMap_apply, Matrix.one_apply] using hE.symm
    · intro t _ htk
      rw [hReflBlk k₀ t, hOffZero k₀ t (Ne.symm htk)]
      have h0 : (0 : QMat) ⊗ₖ (1 : QMat) = 0 := by ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.kroneckerMap_apply]
      rw [h0, Matrix.zero_mul]
    · simp
  -- Compute `R k₀ k₀ = (‖u x‖² - ‖u y‖²) • 1` and `‖u x‖² + ‖u y‖² = 1`!
  have hNormSum : Complex.normSq (u x) + Complex.normSq (u y) = 1 := by
    have h1 := congrArg Complex.re (congrFun (congrFun hgU.1 (0, k₀)) (0, k₀))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
      Complex.one_re, Complex.re_sum] at h1
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), Finset.sum_comm] at h1
    rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Label B)))] at h1
    · rw [Finset.sum_pair hxy] at h1
      have hTerm : ∀ p : Label B,
          ∑ a : Qubit, (star (g (a, p) (0, k₀)) * g (a, p) (0, k₀)).re = Complex.normSq (u p) := by
        intro p
        have hBlk : ∀ a : Qubit, g (a, p) (0, k₀) = u p * U a 0 := fun a => by
          have := congrFun (congrFun (hCol p) a) 0
          simpa [siteBlock, Matrix.smul_apply, smul_eq_mul] using this
        have hU00 : ∑ a : Qubit, Complex.normSq (U a 0) = 1 := by
          have hE := congrArg Complex.re (congrFun (congrFun hUl 0) 0)
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
            Complex.one_re, Complex.re_sum] at hE
          rw [← hE]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        calc ∑ a : Qubit, (star (g (a, p) (0, k₀)) * g (a, p) (0, k₀)).re
            = ∑ a : Qubit, Complex.normSq (u p) * Complex.normSq (U a 0) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [hBlk a, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, map_mul]
          _ = Complex.normSq (u p) * ∑ a : Qubit, Complex.normSq (U a 0) := by rw [← Finset.mul_sum]
          _ = Complex.normSq (u p) := by rw [hU00, mul_one]
      rw [hTerm x, hTerm y] at h1
      exact h1
    · intro r _ hrNot
      have hrx : r ≠ x := fun h => hrNot (by simp [h])
      have hry : r ≠ y := fun h => hrNot (by simp [h])
      refine Finset.sum_eq_zero fun a _ => ?_
      have hE := congrFun (congrFun (hSupp r hrx hry) a) 0
      simp only [siteBlock, Matrix.zero_apply] at hE
      simp [hE]
  have hRk0 : R k₀ k₀ = (((Complex.normSq (u x) - Complex.normSq (u y) : ℝ) : ℂ)) • (1 : QMat) := by
    dsimp only [R]
    rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Label B)))]
    · rw [Finset.sum_pair hxy, hCol x, hCol y, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
        hUl]
      simp only [sgn, hx, hy, ↓reduceIte, one_ne_zero, smul_smul, one_mul, Complex.star_def]
      rw [mul_comm (starRingEnd ℂ (u x)), Complex.mul_conj,
        mul_comm (starRingEnd ℂ (u y)), Complex.mul_conj,
        ← add_smul, Complex.ofReal_sub]
      congr 1; ring
    · intro p _ hpNot
      have hpx : p ≠ x := fun h => hpNot (by simp [h])
      have hpy : p ≠ y := fun h => hpNot (by simp [h])
      rw [hSupp p hpx hpy, Matrix.mul_zero, smul_zero]
  rw [hRk0, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul] at hSq1
  have h00 := congrArg Complex.re (congrFun (congrFun hSq1 0) 0)
  simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
    Complex.one_re, ← Complex.ofReal_mul, Complex.ofReal_re] at h00
  have hPosX : 0 < Complex.normSq (u x) := Complex.normSq_pos.mpr hux
  have hPosY : 0 < Complex.normSq (u y) := Complex.normSq_pos.mpr huy
  nlinarith

/-- **SINGLE-SITE `r_op = 4` MIXED-ISOLATED-COLUMN IDEMPOTENT CLOSURE (`S10-SingleSite-Idempotent-B`, Exact Site-B Mirror):** -/
theorem singleSite_r4_false_of_mixed_isolated_col_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hFull : operatorSchmidtRank ctx = 4)
    {g : SiteGate B} (hT : ctx.T = localLiftB g)
    {x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1)
    (k₀ : Label B) (hIsoOut : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0)
    (hxk : siteBlock g x k₀ ≠ 0) (hyk : siteBlock g y k₀ ≠ 0)
    (hSupp : ∀ r : Label B, r ≠ x → r ≠ y → siteBlock g r k₀ = 0) :
    False := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  have hTsw : ctx.swap.T = localLiftA g := by
    change swapWholeMatrix ctx.T = localLiftA g
    rw [hT, swapWholeMatrix_localLiftB]
  have hCompSw : reachedOrderReflection ctx.swap * (ctx.swap.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (swapPathMatrix K * ctx.swap.ω.matrix) ⊗ₖ Matrix.diagonal f := by
    have hZsw : swapWholeMatrix (outputOrderSign (M := Label B) Prod.fst) = outputOrderSign Prod.fst := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      simp only [swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply, outputOrderSign,
        Matrix.diagonal_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.prodComm_apply,
        Prod.swap_prod_mk, Equiv.refl_apply, Prod.mk.injEq]
      by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;>
        simp [ha, hb, hm]
    have hSwapMul : ∀ X Y : Gate B, swapWholeMatrix (X * Y) = swapWholeMatrix X * swapWholeMatrix Y := by
      intro X Y; ext u v
      simp only [swapWholeMatrix, Matrix.submatrix_apply, Matrix.mul_apply]
      exact (Equiv.sum_comp (swapWholeEquiv (Label B)) _).symm
    have hSwapAdj : ∀ X : Gate B, swapWholeMatrix Xᴴ = (swapWholeMatrix X)ᴴ := by
      intro X; ext u v; simp [swapWholeMatrix, Matrix.conjTranspose_apply]
    have hSwapKron : ∀ (M : Matter) (D : BusMat B),
        swapWholeMatrix (M ⊗ₖ D) = swapPathMatrix M ⊗ₖ D := by
      intro M D; ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      simp [swapWholeMatrix, swapWholeEquiv, swapPathMatrix, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply]
    have hSwapPathMul : ∀ M₁ M₂ : Matter,
        swapPathMatrix (M₁ * M₂) = swapPathMatrix M₁ * swapPathMatrix M₂ := by
      intro M₁ M₂; ext u v
      simp only [swapPathMatrix, Matrix.submatrix_apply, Matrix.mul_apply]
      exact (Equiv.sum_comp (Equiv.prodComm Qubit Qubit) _).symm
    have hReflSw : reachedOrderReflection ctx.swap = swapWholeMatrix (reachedOrderReflection ctx) := by
      simp only [reachedOrderReflection, QuantumContext.swap, hSwapMul, hSwapAdj, hZsw]
    have hOmSw : ctx.swap.ω.matrix = swapPathMatrix ctx.ω.matrix := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩; rfl
    have hApplied := congrArg swapWholeMatrix hCompare
    rw [hSwapMul, hSwapKron, hSwapKron, hSwapPathMul, ← hReflSw, ← hOmSw] at hApplied
    exact hApplied
  exact singleSite_r4_false_of_mixed_isolated_col_A ctx.swap H hkSw
    (swapPathMatrix K) f hCompSw (by rw [operatorSchmidtRank_swap_eq, hFull])
    hTsw hx hy k₀ hIsoOut hxk hyk hSupp

end NonResonantMixedIsolatedCol

/-! ## Section 2: Multi-Edge Clique-Support & Universal Arbitrary-Graph Monomial Pullback (`K_3`, `m * K_2`, Any `H`) -/

section MultiEdgeCliqueAndMonomialPullback

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **UNIVERSAL MULTI-EDGE DOUBLE-ZERO CLIQUE-SUPPORT THEOREM (`S10-MultiEdge-DoubleZero-Clique-A`, ARBITRARY `H`, ARBITRARY `r_op`!):**
Under `siteASubgroupSpan ctx = ⊥`, if `localLiftA g ∈ ctx.G` is double-zero-collapsed on EVEN ONE
edge `(x, y)` (`x ≠ y, H x y ≠ 0`), then EVERY row `p` AND EVERY column `k` of `g` has support
equal to a CLIQUE of `G_H` (covers `K_3`, `K_n`, `2*K_2`, `m*K_2`, and every multi-edge graph)! -/
theorem multiEdge_doubleZero_all_rows_and_cols_clique_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteASubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x y : Label B} (hxy : x ≠ y) (he : H x y ≠ 0)
    (hZero : ∀ Z : QMat, pairKraus g x y Z = 0)
    (hZeroH : ∀ Z : QMat, pairKraus gᴴ x y Z = 0) :
    (∀ p i j : Label B, i ≠ j → H j i = 0 → siteBlock g p i = 0 ∨ siteBlock g p j = 0) ∧
    (∀ k p q : Label B, p ≠ q → H q p = 0 → siteBlock g p k = 0 ∨ siteBlock g q k = 0) := by
  have hgH : localLiftA gᴴ ∈ ctx.G := localLiftA_adj_mem_G ctx g hg
  have hColFact := multiEdge_siteASubgroupSpan_eq_bot_global_colFactored_of_one_edge_zero
    ctx H hk hBot hg hxy he hZero
  have hRowFact := multiEdge_siteASubgroupSpan_eq_bot_global_colFactored_of_one_edge_zero
    ctx H hk hBot hgH hxy he hZeroH
  refine ⟨?_, ?_⟩
  · intro p i j hij hHji
    obtain ⟨w, V, hVl, _, hRow⟩ := hRowFact p
    exact factoredRow_nonEdge_support_disjoint_A ctx H hk hg p w V hVl hRow hij hHji
  · intro k p q hpq hHqp
    obtain ⟨u, U, hUl, _, hCol⟩ := hColFact k
    have hRowH : HasFactoredColumn (gᴴ)ᴴ k u U := by
      simpa [Matrix.conjTranspose_conjTranspose] using hCol
    rcases factoredRow_nonEdge_support_disjoint_A ctx H hk hgH k u U hUl hRowH hpq hHqp with h0 | h0
    · left; rw [siteBlock_conjTranspose] at h0
      have := congrArg Matrix.conjTranspose h0; simpa using this
    · right; rw [siteBlock_conjTranspose] at h0
      have := congrArg Matrix.conjTranspose h0; simpa using this

/-- **UNIVERSAL MULTI-EDGE DOUBLE-ZERO CLIQUE-SUPPORT THEOREM (`S10-MultiEdge-DoubleZero-Clique-B`, Exact Site-B Mirror):** -/
theorem multiEdge_doubleZero_all_rows_and_cols_clique_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteBSubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {x y : Label B} (hxy : x ≠ y) (he : H x y ≠ 0)
    (hZero : ∀ Z : QMat, pairKraus g x y Z = 0)
    (hZeroH : ∀ Z : QMat, pairKraus gᴴ x y Z = 0) :
    (∀ p i j : Label B, i ≠ j → H j i = 0 → siteBlock g p i = 0 ∨ siteBlock g p j = 0) ∧
    (∀ k p q : Label B, p ≠ q → H q p = 0 → siteBlock g p k = 0 ∨ siteBlock g q k = 0) := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact multiEdge_doubleZero_all_rows_and_cols_clique_A ctx.swap H hkSw hBot
    ((localLiftA_mem_G_swap_iff ctx g).mpr hg) hxy he hZero hZeroH

/-- **UNIVERSAL ARBITRARY-GRAPH MONOMIAL-PULLBACK SLICE INJECTION (`S10-MultiEdge-Pullback-A`, ARBITRARY `H` including `K_3`/`m*K_2`, ARBITRARY `r_op`!):**
On ANY graph `H` (ZERO `hSingle`, ZERO `pairKraus g_B = 0`, ZERO global monomiality of `g_B`!),
if `localLiftA g_A ∈ ctx.G` and `localLiftB g_B ∈ ctx.G` has TWO monomial columns `k₀ ↦ x₀` and
`k₁ ↦ y₀` where `(k₀, k₁)` is ANY non-edge (`k₀ ≠ k₁, H k₀ k₁ = 0`), then `localLiftA g_A * localLiftB g_B`
injects `pairKraus g_A x₀ y₀ Z` directly into `fullSliceASpan ctx` for EVERY `Z : QMat`! -/
theorem multiEdge_entangling_and_monomial_pullback_mem_fullSliceA
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g_A g_B : SiteGate B} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x₀ y₀ k₀ k₁ : Label B} (hk01 : k₀ ≠ k₁) (hMissing : H k₀ k₁ = 0)
    (hCol0 : ∀ r : Label B, r ≠ x₀ → siteBlock g_B r k₀ = 0)
    (hCol1 : ∀ r : Label B, r ≠ y₀ → siteBlock g_B r k₁ = 0)
    (Z : QMat) :
    pairKraus g_A x₀ y₀ Z ∈ fullSliceASpan ctx := by
  have hgBU := siteGate_unitary_of_localLiftB_mem_G ctx hgB
  have hB0U := monomial_col_unitary_and_row_zero hgBU.1 hgBU.2 hCol0
  have hB1U := monomial_col_unitary_and_row_zero hgBU.1 hgBU.2 hCol1
  let B₀ : QMat := siteBlock g_B x₀ k₀
  let B₁ : QMat := siteBlock g_B y₀ k₁
  let W : Gate B := localLiftA g_A * localLiftB g_B
  have hWmem : W ∈ ctx.G := ctx.hG_mul _ hgA _ hgB
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single k₁ k₀ (1 : ℂ)) :=
    (single_nonEdge_mem_kernel_and_sectorPure ctx H hk (Ne.symm hk01) hMissing).1
  have hWk0 : ∀ p : Label B, matterBlock W p k₀ = siteBlock g_A p x₀ ⊗ₖ B₀ := by
    intro p
    rw [matterBlock_mul_eq, Finset.sum_eq_single x₀]
    · rw [matterBlock_localLiftA_eq, matterBlock_localLiftB_eq, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul]
    · intro r _ hrx
      rw [matterBlock_localLiftB_eq, hCol0 r hrx]
      have h0 : (1 : QMat) ⊗ₖ (0 : QMat) = 0 := by ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.kroneckerMap_apply]
      rw [h0, Matrix.mul_zero]
    · simp
  have hWk1 : ∀ p : Label B, matterBlock W p k₁ = siteBlock g_A p y₀ ⊗ₖ B₁ := by
    intro p
    rw [matterBlock_mul_eq, Finset.sum_eq_single y₀]
    · rw [matterBlock_localLiftA_eq, matterBlock_localLiftB_eq, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul]
    · intro r _ hry
      rw [matterBlock_localLiftB_eq, hCol1 r hry]
      have h0 : (1 : QMat) ⊗ₖ (0 : QMat) = 0 := by ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.kroneckerMap_apply]
      rw [h0, Matrix.mul_zero]
    · simp
  intro E
  have hMem : operatorEffect W (Matrix.single k₁ k₀ (1 : ℂ))
      ((Z ⊗ₖ (B₀ * E * B₁ᴴ)) ⊗ₖ (1 : BusMat B)) ∈ operatorKernelSpan ctx :=
    Submodule.subset_span
      ⟨(⟨W, hWmem⟩, ⟨Matrix.single k₁ k₀ (1 : ℂ), hX⟩, Z ⊗ₖ (B₀ * E * B₁ᴴ), 0), by simp⟩
  have hEval : operatorEffect W (Matrix.single k₁ k₀ (1 : ℂ))
      ((Z ⊗ₖ (B₀ * E * B₁ᴴ)) ⊗ₖ (1 : BusMat B)) = pairKraus g_A x₀ y₀ Z ⊗ₖ E := by
    rw [operatorEffect_single_eval]
    have hMid : B₀ᴴ * (B₀ * E * B₁ᴴ) * B₁ = E := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc B₀ᴴ B₀, hB0U.1, Matrix.one_mul, hB1U.1, Matrix.mul_one]
    calc ∑ p : Label B, (matterBlock W p k₀)ᴴ * (Z ⊗ₖ (B₀ * E * B₁ᴴ)) * matterBlock W p k₁
        = ∑ p : Label B, ((siteBlock g_A p x₀)ᴴ * Z * siteBlock g_A p y₀) ⊗ₖ E := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [hWk0 p, hWk1 p, Matrix.conjTranspose_kronecker,
              ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hMid]
      _ = pairKraus g_A x₀ y₀ Z ⊗ₖ E := by
            ext ⟨a1, b1⟩ ⟨a2, b2⟩
            simp only [pairKraus, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rwa [hEval] at hMem

/-- **UNIVERSAL ARBITRARY-GRAPH MONOMIAL-PULLBACK SLICE INJECTION (`S10-MultiEdge-Pullback-B`, Exact Site-B Mirror):** -/
theorem multiEdge_entangling_and_monomial_pullback_mem_fullSliceB
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g_A g_B : SiteGate B} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x₀ y₀ k₀ k₁ : Label B} (hk01 : k₀ ≠ k₁) (hMissing : H k₀ k₁ = 0)
    (hCol0 : ∀ r : Label B, r ≠ x₀ → siteBlock g_A r k₀ = 0)
    (hCol1 : ∀ r : Label B, r ≠ y₀ → siteBlock g_A r k₁ = 0)
    (Z : QMat) :
    pairKraus g_B x₀ y₀ Z ∈ fullSliceBSpan ctx := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  rw [fullSliceBSpan_eq_fullSliceASpan_swap]
  exact multiEdge_entangling_and_monomial_pullback_mem_fullSliceA ctx.swap H hkSw
    ((localLiftA_mem_G_swap_iff ctx g_B).mpr hgB)
    ((localLiftB_mem_G_swap_iff ctx g_A).mpr hgA)
    hk01 hMissing hCol0 hCol1 Z

/-- **UNIVERSAL ARBITRARY-GRAPH `r_op = 4` MONOMIAL-PULLBACK CLOSURE (`S10-MultiEdge-Pullback-r4-A`, Covers `K_3`, `K_n`, `2*K_2`, `m*K_2`, Any `H`!):** -/
theorem multiEdge_r4_false_of_entangling_and_monomial_pullback_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g_A g_B : SiteGate B} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x₀ y₀ k₀ k₁ : Label B} (hk01 : k₀ ≠ k₁) (hMissing : H k₀ k₁ = 0)
    (hCol0 : ∀ r : Label B, r ≠ x₀ → siteBlock g_B r k₀ = 0)
    (hCol1 : ∀ r : Label B, r ≠ y₀ → siteBlock g_B r k₁ = 0)
    {Z : QMat} (hEnt : pairKraus g_A x₀ y₀ Z ≠ 0) :
    False :=
  ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceA ctx hFull
    (multiEdge_entangling_and_monomial_pullback_mem_fullSliceA ctx H hk hgA hgB
      hk01 hMissing hCol0 hCol1 Z) hEnt

/-- **UNIVERSAL ARBITRARY-GRAPH `r_op = 4` MONOMIAL-PULLBACK CLOSURE (`S10-MultiEdge-Pullback-r4-B`, Exact Site-B Mirror):** -/
theorem multiEdge_r4_false_of_entangling_and_monomial_pullback_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g_A g_B : SiteGate B} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x₀ y₀ k₀ k₁ : Label B} (hk01 : k₀ ≠ k₁) (hMissing : H k₀ k₁ = 0)
    (hCol0 : ∀ r : Label B, r ≠ x₀ → siteBlock g_A r k₀ = 0)
    (hCol1 : ∀ r : Label B, r ≠ y₀ → siteBlock g_A r k₁ = 0)
    {Z : QMat} (hEnt : pairKraus g_B x₀ y₀ Z ≠ 0) :
    False :=
  ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceB_canon ctx hFull
    (multiEdge_entangling_and_monomial_pullback_mem_fullSliceB ctx H hk hgA hgB
      hk01 hMissing hCol0 hCol1 Z) hEnt

end MultiEdgeCliqueAndMonomialPullback

/-! ## Section 3: 2D Commutator Subspace Bound & Double-Zero `r_op ∈ {3, 4}` Closure (Commuting AND Non-Commuting Clocks!) -/

section Rank3DoubleZeroCommutatorDim2

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Elementary 2D commutator-subspace lower bound: for ANY non-scalar `Q : QMat`
(`∃ M, Q * M ≠ M * Q`), any submodule `S ≤ M₂(ℂ)` containing `{Q * M - M * Q | M : QMat}`
has **`2 ≤ Module.finrank ℂ S`**! (No spectral theorem needed — explicit 3-case linear
independence of `[Q, E00], [Q, E01], [Q, E10]`!) -/
theorem two_le_finrank_of_commutator_subset (Q : QMat) (S : Submodule ℂ QMat)
    (hNotComm : ∃ M : QMat, Q * M ≠ M * Q)
    (hSub : ∀ M : QMat, Q * M - M * Q ∈ S) :
    2 ≤ Module.finrank ℂ S := by
  have hPair : ∀ (C₁ C₂ : QMat), C₁ ∈ S → C₂ ∈ S →
      (∀ a b : ℂ, a • C₁ + b • C₂ = 0 → a = 0 ∧ b = 0) → 2 ≤ Module.finrank ℂ S := by
    intro C₁ C₂ h1 h2 hIndep
    let v : Fin 2 → S := ![⟨C₁, h1⟩, ⟨C₂, h2⟩]
    have hLI : LinearIndependent ℂ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hVal : g 0 • C₁ + g 1 • C₂ = 0 := by
        have hEq := congrArg Subtype.val hg
        simpa [v, Fin.sum_univ_two] using hEq
      obtain ⟨h0, h1'⟩ := hIndep (g 0) (g 1) hVal
      intro i; fin_cases i <;> assumption
    simpa using hLI.fintype_card_le_finrank
  let E00 : QMat := Matrix.single (0 : Qubit) 0 (1 : ℂ)
  let E01 : QMat := Matrix.single (0 : Qubit) 1 (1 : ℂ)
  let E10 : QMat := Matrix.single (1 : Qubit) 0 (1 : ℂ)
  by_cases h01 : Q 0 1 ≠ 0
  · refine hPair (Q * E00 - E00 * Q) (Q * E10 - E10 * Q) (hSub E00) (hSub E10) fun a b h => ?_
    have h00 := congrFun (congrFun h 0) 0
    simp [E00, E10, Matrix.mul_apply, Matrix.single_apply] at h00
    have hb : b = 0 := h00.resolve_right h01
    subst hb
    have h01' := congrFun (congrFun h 0) 1
    simp [E00, E10, Matrix.mul_apply, Matrix.single_apply] at h01'
    exact ⟨h01'.resolve_right h01, rfl⟩
  · push_neg at h01
    by_cases h10 : Q 1 0 ≠ 0
    · refine hPair (Q * E00 - E00 * Q) (Q * E01 - E01 * Q) (hSub E00) (hSub E01) fun a b h => ?_
      have h00 := congrFun (congrFun h 0) 0
      simp [E00, E01, Matrix.mul_apply, Matrix.single_apply] at h00
      have hb : b = 0 := h00.resolve_right h10
      subst hb
      have h10' := congrFun (congrFun h 1) 0
      simp [E00, E01, Matrix.mul_apply, Matrix.single_apply] at h10'
      exact ⟨h10'.resolve_right h10, rfl⟩
    · push_neg at h10
      have hDiagNe : Q 0 0 ≠ Q 1 1 := by
        intro hEq
        obtain ⟨M, hMne⟩ := hNotComm
        apply hMne
        have hQsc : Q = Q 0 0 • (1 : QMat) := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [h01, h10, hEq]
        rw [hQsc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      refine hPair (Q * E01 - E01 * Q) (Q * E10 - E10 * Q) (hSub E01) (hSub E10) fun a b h => ?_
      have h01' := congrFun (congrFun h 0) 1
      simp [E01, E10, Matrix.mul_apply, Matrix.single_apply] at h01'
      have h10' := congrFun (congrFun h 1) 0
      simp [E01, E10, Matrix.mul_apply, Matrix.single_apply] at h10'
      exact ⟨h01'.resolve_right (sub_ne_zero.mpr hDiagNe),
        h10'.resolve_right (sub_ne_zero.mpr (Ne.symm hDiagNe))⟩

/-- **UPGRADED OPPOSITE-SITE 2D COMMUTATOR BOUND (`S10-DoubleZero-OppSite-Dim2-A`, Arbitrary `r_op`!):**
Upgrades Module #176's `singleEdge_doubleZero_oppSite_fullSliceB_ne_bot` from `finrank ≥ 1` to
**`2 ≤ Module.finrank ℂ (fullSliceBSpan ctx)`**, killing BOTH `r_op = 4` AND `r_op = 3`
(for COMMUTING AND NON-COMMUTING clocks alike!)! -/
theorem singleEdge_doubleZero_oppSite_two_le_finrank_fullSliceB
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
    2 ≤ Module.finrank ℂ (fullSliceBSpan ctx) := by
  have hg2U := siteGate_unitary_of_localLiftB_mem_G ctx hg₂
  obtain ⟨V, vxx, vxy, vyx, vyy, hVl, _, hvxx, hvxy, _, _, hOrth, hBxx, hBxy, hByx, hByy⟩ :=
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
  · exfalso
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
  · push_neg at hComm
    refine two_le_finrank_of_commutator_subset Q (fullSliceBSpan ctx) hComm fun M_B M_A => ?_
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

/-- **UPGRADED OPPOSITE-SITE 2D COMMUTATOR BOUND (`S10-DoubleZero-OppSite-Dim2-B`, Exact Site-B Mirror):** -/
theorem singleEdge_doubleZero_oppSite_two_le_finrank_fullSliceA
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
    2 ≤ Module.finrank ℂ (fullSliceASpan ctx) := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  have h := singleEdge_doubleZero_oppSite_two_le_finrank_fullSliceB ctx.swap H hkSw
    x y hxy he hSingle hBotB ((localLiftA_mem_G_swap_iff ctx g₁).mpr hg₁)
    ((localLiftB_mem_G_swap_iff ctx g₂).mpr hg₂) hZero₁ hZero₁H hPres₁ hNotMon₁ hMon₂ hNotPres₂
  rwa [fullSliceBSpan_eq_fullSliceASpan_swap, qctx_swap_swap] at h

/-- **RANK-3 & RANK-4 DOUBLE-ZERO ARBITRARY-WORD CLOSURE (`S10-SingleEdge-r3-r4-DoubleZero`, COMMUTING OR NON-COMMUTING CLOCKS!):**
For ANY `3 ≤ operatorSchmidtRank ctx` (BOTH `r_op = 3` AND `r_op = 4`, commuting OR non-commuting clocks!),
any double-zero-collapsed single-edge `word` with `siteASubgroupSpan = ⊥ ∧ siteBSubgroupSpan = ⊥`
yields **`False` UNCONDITIONALLY**! -/
theorem singleEdge_r3_or_r4_false_of_word_doubleZeroCollapse_of_siteSubgroupBot
    (ctx : QuantumContext B) (H : BusMat B) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (x y : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (hSingle : ∀ a b : Label B, H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hGe3 : 3 ≤ operatorSchmidtRank ctx)
    (hBotA : siteASubgroupSpan ctx = ⊥) (hBotB : siteBSubgroupSpan ctx = ⊥)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hAllDZ : ∀ l ∈ word, LetterDoubleZeroCollapsed x y l) :
    False := by
  have hxy : x ≠ y := fun h => by have := congrArg Prod.fst h; rw [hx, hy] at this; exact zero_ne_one this
  have hDich : ∀ l ∈ word, LetterPreservesSet ({x, y} : Set (Label B)) l ∨ LetterIsGloballyMonomial l := by
    intro l hl
    cases l with
    | siteA g =>
        exact singleEdge_doubleZeroCollapse_monomial_or_preserves_A ctx H hk x y hxy he hSingle
          hBotA (hMem _ hl) (hAllDZ _ hl).1 (hAllDZ _ hl).2
    | siteB g =>
        exact singleEdge_doubleZeroCollapse_monomial_or_preserves_B ctx H hk x y hxy he hSingle
          hBotB (hMem _ hl) (hAllDZ _ hl).1 (hAllDZ _ hl).2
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
          exact singleEdge_doubleZero_sameSite_conj_false_A ctx H hk x y hxy he
            hSingle hBotA (hMem _ hl₁) (hMem _ hl₂) (hAllDZ _ hl₁).1 (hAllDZ _ hl₁).2
            hPres₁ hNotMon₁ hMon₂ hNotPres₂
      | siteB g₂ =>
          have hGe2 := singleEdge_doubleZero_oppSite_two_le_finrank_fullSliceB ctx H hk x y hxy he
            hSingle hBotA (hMem _ hl₁) (hMem _ hl₂) (hAllDZ _ hl₁).1 (hAllDZ _ hl₁).2
            hPres₁ hNotMon₁ hMon₂ hNotPres₂
          have hLe := fullSliceASpan_finrank_add_opSchmidtRank_le_four ctx.swap
          rw [← fullSliceBSpan_eq_fullSliceASpan_swap, operatorSchmidtRank_swap_eq] at hLe
          omega
  | siteB g₁ =>
      cases l₂ with
      | siteA g₂ =>
          have hGe2 := singleEdge_doubleZero_oppSite_two_le_finrank_fullSliceA ctx H hk x y hxy he
            hSingle hBotB (hMem _ hl₁) (hMem _ hl₂) (hAllDZ _ hl₁).1 (hAllDZ _ hl₁).2
            hPres₁ hNotMon₁ hMon₂ hNotPres₂
          have hLe := fullSliceASpan_finrank_add_opSchmidtRank_le_four ctx
          omega
      | siteB g₂ =>
          exact singleEdge_doubleZero_sameSite_conj_false_B ctx H hk x y hxy he
            hSingle hBotB (hMem _ hl₁) (hMem _ hl₂) (hAllDZ _ hl₁).1 (hAllDZ _ hl₁).2
            hPres₁ hNotMon₁ hMon₂ hNotPres₂

end Rank3DoubleZeroCommutatorDim2

/-! ## Section 4: Direct Extracted-Context `r_op = 3` Clock-Conjugation Derivation (`S10-R3-Direct-WD`) -/

section DirectExtractedWordR3ClockConj

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
/-- **EXACT `W * D` RIGHT-CONJUGATION IDENTITY (`S10-R3-WD-Id`):**
For ANY `W : Gate B`, ANY `i j : Label B`, and ANY `M : Matter`:
`operatorEffect (W * sharedTemporalOp LA LB) (Matrix.single i j 1) (M ⊗ₖ 1)`
equals `((LA j.1)ᴴ ⊗ₖ (LB j.1)ᴴ) * operatorEffect W (Matrix.single i j 1) (M ⊗ₖ 1) * (LA i.1 ⊗ₖ LB i.1)`. -/
theorem operatorEffect_mul_sharedTemporalOp_single_eq
    (LA LB : Qubit → QMat) (W : Gate B) (i j : Label B) (M : Matter) :
    operatorEffect (W * sharedTemporalOp (B := B) LA LB) (Matrix.single i j (1 : ℂ))
        (M ⊗ₖ (1 : BusMat B)) =
      ((LA j.1)ᴴ ⊗ₖ (LB j.1)ᴴ) *
        operatorEffect W (Matrix.single i j (1 : ℂ)) (M ⊗ₖ (1 : BusMat B)) *
        (LA i.1 ⊗ₖ LB i.1) := by
  rw [operatorEffect_single_eval, operatorEffect_single_eval, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [matterBlock_mul_sharedTemporalOp, matterBlock_mul_sharedTemporalOp,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker]
  simp only [Matrix.mul_assoc]

/-- **DIRECT EXTRACTED-CONTEXT CLOCK-CONJUGATION IN `fullSliceASpan` (`S10-R3-Direct-WD-A`):**
Directly from `ctx.hD_mem` + `ctx.hG_mul` (ZERO extra clock assumptions!), if ANY `W ∈ ctx.G`
witnesses `M₀` on a missing edge `(i, j)` (`i ≠ j, H j i = 0`), then BOTH `M₀ ∈ fullSliceASpan ctx`
AND **`(ctx.LA j.1)ᴴ * M₀ * ctx.LA i.1 ∈ fullSliceASpan ctx`**! -/
theorem clock_conj_mem_fullSliceA_of_missing_edge_witness
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {W : Gate B} (hW : W ∈ ctx.G)
    {i j : Label B} (hij : i ≠ j) (hMissing : H j i = 0)
    {M₀ : QMat}
    (hWit : ∀ E : QMat, ∃ M_A : QMat,
      operatorEffect W (Matrix.single i j (1 : ℂ)) ((M_A ⊗ₖ E) ⊗ₖ (1 : BusMat B)) = M₀ ⊗ₖ E) :
    M₀ ∈ fullSliceASpan ctx ∧ (ctx.LA j.1)ᴴ * M₀ * ctx.LA i.1 ∈ fullSliceASpan ctx := by
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single i j (1 : ℂ)) :=
    (single_nonEdge_mem_kernel_and_sectorPure ctx H hk hij hMissing).1
  have hWD : W * sharedTemporalOp (B := B) ctx.LA ctx.LB ∈ ctx.G :=
    ctx.hG_mul _ hW _ ctx.hD_mem
  refine ⟨fun E => ?_, fun E => ?_⟩
  · obtain ⟨M_A, hEq⟩ := hWit E
    rw [← hEq]
    exact Submodule.subset_span
      ⟨(⟨W, hW⟩, ⟨Matrix.single i j (1 : ℂ), hX⟩, M_A ⊗ₖ E, 0), by simp⟩
  · let E' : QMat := ctx.LB j.1 * E * (ctx.LB i.1)ᴴ
    obtain ⟨M_A, hEq⟩ := hWit E'
    have hMem : operatorEffect (W * sharedTemporalOp (B := B) ctx.LA ctx.LB)
        (Matrix.single i j (1 : ℂ)) ((M_A ⊗ₖ E') ⊗ₖ (1 : BusMat B)) ∈ operatorKernelSpan ctx :=
      Submodule.subset_span
        ⟨(⟨W * sharedTemporalOp (B := B) ctx.LA ctx.LB, hWD⟩,
          ⟨Matrix.single i j (1 : ℂ), hX⟩, M_A ⊗ₖ E', 0), by simp⟩
    rw [operatorEffect_mul_sharedTemporalOp_single_eq, hEq,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul] at hMem
    have hB : (ctx.LB j.1)ᴴ * E' * ctx.LB i.1 = E := by
      simp only [E', Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ctx.LB j.1)ᴴ, (ctx.hLB_unit j.1).1, Matrix.one_mul,
        (ctx.hLB_unit i.1).1, Matrix.mul_one]
    rwa [hB] at hMem

/-- **DIRECT EXTRACTED-CONTEXT CLOCK-CONJUGATION IN `fullSliceBSpan` (`S10-R3-Direct-WD-B`, Exact Site-B Mirror):** -/
theorem clock_conj_mem_fullSliceB_of_missing_edge_witness
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {W : Gate B} (hW : W ∈ ctx.G)
    {i j : Label B} (hij : i ≠ j) (hMissing : H j i = 0)
    {M₀ : QMat}
    (hWit : ∀ E : QMat, ∃ M_B : QMat,
      operatorEffect W (Matrix.single i j (1 : ℂ)) ((E ⊗ₖ M_B) ⊗ₖ (1 : BusMat B)) = E ⊗ₖ M₀) :
    M₀ ∈ fullSliceBSpan ctx ∧ (ctx.LB j.1)ᴴ * M₀ * ctx.LB i.1 ∈ fullSliceBSpan ctx := by
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single i j (1 : ℂ)) :=
    (single_nonEdge_mem_kernel_and_sectorPure ctx H hk hij hMissing).1
  have hWD : W * sharedTemporalOp (B := B) ctx.LA ctx.LB ∈ ctx.G :=
    ctx.hG_mul _ hW _ ctx.hD_mem
  refine ⟨fun E => ?_, fun E => ?_⟩
  · obtain ⟨M_B, hEq⟩ := hWit E
    rw [← hEq]
    exact Submodule.subset_span
      ⟨(⟨W, hW⟩, ⟨Matrix.single i j (1 : ℂ), hX⟩, E ⊗ₖ M_B, 0), by simp⟩
  · let E' : QMat := ctx.LA j.1 * E * (ctx.LA i.1)ᴴ
    obtain ⟨M_B, hEq⟩ := hWit E'
    have hMem : operatorEffect (W * sharedTemporalOp (B := B) ctx.LA ctx.LB)
        (Matrix.single i j (1 : ℂ)) ((E' ⊗ₖ M_B) ⊗ₖ (1 : BusMat B)) ∈ operatorKernelSpan ctx :=
      Submodule.subset_span
        ⟨(⟨W * sharedTemporalOp (B := B) ctx.LA ctx.LB, hWD⟩,
          ⟨Matrix.single i j (1 : ℂ), hX⟩, E' ⊗ₖ M_B, 0), by simp⟩
    rw [operatorEffect_mul_sharedTemporalOp_single_eq, hEq,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul] at hMem
    have hA : (ctx.LA j.1)ᴴ * E' * ctx.LA i.1 = E := by
      simp only [E', Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ctx.LA j.1)ᴴ, (ctx.hLA_unit j.1).1, Matrix.one_mul,
        (ctx.hLA_unit i.1).1, Matrix.mul_one]
    rwa [hA] at hMem

/-- Direct `localLiftA g` specialization of `clock_conj_mem_fullSliceA_of_missing_edge_witness`! -/
theorem pairKraus_clock_conj_mem_fullSliceA
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {i j : Label B} (hij : i ≠ j) (hMissing : H j i = 0) (Z : QMat) :
    pairKraus g j i Z ∈ fullSliceASpan ctx ∧
      (ctx.LA j.1)ᴴ * pairKraus g j i Z * ctx.LA i.1 ∈ fullSliceASpan ctx := by
  refine clock_conj_mem_fullSliceA_of_missing_edge_witness ctx H hk hg hij hMissing fun E => ⟨Z, ?_⟩
  rw [operatorEffect_single_eval]
  calc ∑ p : Label B, (matterBlock (localLiftA g) p j)ᴴ * (Z ⊗ₖ E) * matterBlock (localLiftA g) p i
      = ∑ p : Label B, ((siteBlock g p j)ᴴ * Z * siteBlock g p i) ⊗ₖ E := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [matterBlock_localLiftA_eq, matterBlock_localLiftA_eq, Matrix.conjTranspose_kronecker,
            Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            Matrix.one_mul, Matrix.mul_one]
    _ = pairKraus g j i Z ⊗ₖ E := by
          ext ⟨a1, b1⟩ ⟨a2, b2⟩
          simp only [pairKraus, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

/-- Direct `localLiftB g` specialization of `clock_conj_mem_fullSliceB_of_missing_edge_witness`! -/
theorem pairKraus_clock_conj_mem_fullSliceB
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {i j : Label B} (hij : i ≠ j) (hMissing : H j i = 0) (Z : QMat) :
    pairKraus g j i Z ∈ fullSliceBSpan ctx ∧
      (ctx.LB j.1)ᴴ * pairKraus g j i Z * ctx.LB i.1 ∈ fullSliceBSpan ctx := by
  refine clock_conj_mem_fullSliceB_of_missing_edge_witness ctx H hk hg hij hMissing fun E => ⟨Z, ?_⟩
  rw [operatorEffect_single_eval]
  calc ∑ p : Label B, (matterBlock (localLiftB g) p j)ᴴ * (E ⊗ₖ Z) * matterBlock (localLiftB g) p i
      = ∑ p : Label B, E ⊗ₖ ((siteBlock g p j)ᴴ * Z * siteBlock g p i) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [matterBlock_localLiftB_eq, matterBlock_localLiftB_eq, Matrix.conjTranspose_kronecker,
            Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            Matrix.one_mul, Matrix.mul_one]
    _ = E ⊗ₖ pairKraus g j i Z := by
          ext ⟨a1, b1⟩ ⟨a2, b2⟩
          simp only [pairKraus, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

/-- **DIRECT EXTRACTED-CONTEXT `r_op = 3` NON-COMMUTING CLOCK CLOSURE (`S10-R3-Extracted-A`, Directly Answering Codex's Round-7 Catch!):**
ZERO supplied `(LA 0)ᴴ M₀ LA 0` or `(LA 1)ᴴ M₀ LA 0` hypotheses!
Given ANY same-order-0 missing-edge witness `(W₁, i₁, j₁, M₁ ≠ 0)` AND ANY cross-order `(0, 1)`
missing-edge witness `(W₂, i₂, j₂, M₂ ≠ 0)` in `ctx.G` (`M₁, M₂` need NOT be equal!), `ctx.hD_mem` +
`ctx.hG_mul` + `finrank (fullSliceASpan ctx) ≤ 1` derive BOTH clock-conjugated slice memberships
on the SAME `M₁` and fire Module #176's `ctx_false_of_r3_noncommuting_clock_any_slice_A` to `False`! -/
theorem ctx_false_of_r3_noncommuting_clock_same_and_cross_missing_edges_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hR3 : operatorSchmidtRank ctx = 3)
    (U : QMat) (α : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LA 0 * U = Matrix.diagonal α)
    (hNC : ctx.LA 0 * ctx.LA 1 ≠ ctx.LA 1 * ctx.LA 0)
    {W₁ W₂ : Gate B} (hW₁ : W₁ ∈ ctx.G) (hW₂ : W₂ ∈ ctx.G)
    {i₁ j₁ i₂ j₂ : Label B}
    (h1ne : i₁ ≠ j₁) (h1miss : H j₁ i₁ = 0) (hi1 : i₁.1 = 0) (hj1 : j₁.1 = 0)
    (h2ne : i₂ ≠ j₂) (h2miss : H j₂ i₂ = 0) (hi2 : i₂.1 = 0) (hj2 : j₂.1 = 1)
    {M₁ M₂ : QMat} (hM1ne : M₁ ≠ 0) (hM2ne : M₂ ≠ 0)
    (hWit1 : ∀ E : QMat, ∃ M_A : QMat,
      operatorEffect W₁ (Matrix.single i₁ j₁ (1 : ℂ)) ((M_A ⊗ₖ E) ⊗ₖ (1 : BusMat B)) = M₁ ⊗ₖ E)
    (hWit2 : ∀ E : QMat, ∃ M_A : QMat,
      operatorEffect W₂ (Matrix.single i₂ j₂ (1 : ℂ)) ((M_A ⊗ₖ E) ⊗ₖ (1 : BusMat B)) = M₂ ⊗ₖ E) :
    False := by
  have ⟨hM1, hM1_00⟩ := clock_conj_mem_fullSliceA_of_missing_edge_witness ctx H hk hW₁ h1ne h1miss hWit1
  have ⟨hM2, hM2_10⟩ := clock_conj_mem_fullSliceA_of_missing_edge_witness ctx H hk hW₂ h2ne h2miss hWit2
  rw [hi1, hj1] at hM1_00
  rw [hi2, hj2] at hM2_10
  -- Because `finrank (fullSliceASpan ctx) ≤ 1`, `M₂ = c • M₁` for some `c ≠ 0`!
  have hLe1 : Module.finrank ℂ (fullSliceASpan ctx) ≤ 1 := by
    have h := fullSliceASpan_finrank_add_opSchmidtRank_le_four ctx
    rw [hR3] at h; omega
  have hSpanEq : Submodule.span ℂ ({M₁} : Set QMat) = fullSliceASpan ctx := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM1)
    · have hDim1 : Module.finrank ℂ (Submodule.span ℂ ({M₁} : Set QMat)) = 1 :=
        finrank_span_singleton hM1ne
      have hGe : 1 ≤ Module.finrank ℂ (fullSliceASpan ctx) := by
        rw [← hDim1]
        exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM1))
      exact hDim1.trans (le_antisymm hLe1 hGe).symm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hSpanEq.symm ▸ hM2)
  have hcNe : c ≠ 0 := fun h0 => hM2ne (by rw [← hc, h0, zero_smul])
  have hM1_10 : (ctx.LA 1)ᴴ * M₁ * ctx.LA 0 ∈ fullSliceASpan ctx := by
    rw [← hc, Matrix.mul_smul, Matrix.smul_mul] at hM2_10
    have hSc := (fullSliceASpan ctx).smul_mem c⁻¹ hM2_10
    rwa [smul_smul, inv_mul_cancel₀ hcNe, one_smul] at hSc
  exact ctx_false_of_r3_noncommuting_clock_any_slice_A ctx hR3 U α hUl hUr hD0 hNC
    M₁ hM1ne hM1 hM1_00 hM1_10

/-- **DIRECT EXTRACTED-CONTEXT `r_op = 3` NON-COMMUTING CLOCK CLOSURE (`S10-R3-Extracted-B`, Exact Site-B Mirror):** -/
theorem ctx_false_of_r3_noncommuting_clock_same_and_cross_missing_edges_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hR3 : operatorSchmidtRank ctx = 3)
    (U : QMat) (α : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LB 0 * U = Matrix.diagonal α)
    (hNC : ctx.LB 0 * ctx.LB 1 ≠ ctx.LB 1 * ctx.LB 0)
    {W₁ W₂ : Gate B} (hW₁ : W₁ ∈ ctx.G) (hW₂ : W₂ ∈ ctx.G)
    {i₁ j₁ i₂ j₂ : Label B}
    (h1ne : i₁ ≠ j₁) (h1miss : H j₁ i₁ = 0) (hi1 : i₁.1 = 0) (hj1 : j₁.1 = 0)
    (h2ne : i₂ ≠ j₂) (h2miss : H j₂ i₂ = 0) (hi2 : i₂.1 = 0) (hj2 : j₂.1 = 1)
    {M₁ M₂ : QMat} (hM1ne : M₁ ≠ 0) (hM2ne : M₂ ≠ 0)
    (hWit1 : ∀ E : QMat, ∃ M_B : QMat,
      operatorEffect W₁ (Matrix.single i₁ j₁ (1 : ℂ)) ((E ⊗ₖ M_B) ⊗ₖ (1 : BusMat B)) = E ⊗ₖ M₁)
    (hWit2 : ∀ E : QMat, ∃ M_B : QMat,
      operatorEffect W₂ (Matrix.single i₂ j₂ (1 : ℂ)) ((E ⊗ₖ M_B) ⊗ₖ (1 : BusMat B)) = E ⊗ₖ M₂) :
    False := by
  have ⟨hM1, hM1_00⟩ := clock_conj_mem_fullSliceB_of_missing_edge_witness ctx H hk hW₁ h1ne h1miss hWit1
  have ⟨hM2, hM2_10⟩ := clock_conj_mem_fullSliceB_of_missing_edge_witness ctx H hk hW₂ h2ne h2miss hWit2
  rw [hi1, hj1] at hM1_00
  rw [hi2, hj2] at hM2_10
  have hLe1 : Module.finrank ℂ (fullSliceBSpan ctx) ≤ 1 := by
    have h := fullSliceASpan_finrank_add_opSchmidtRank_le_four ctx.swap
    rw [← fullSliceBSpan_eq_fullSliceASpan_swap, operatorSchmidtRank_swap_eq, hR3] at h
    omega
  have hSpanEq : Submodule.span ℂ ({M₁} : Set QMat) = fullSliceBSpan ctx := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM1)
    · have hDim1 : Module.finrank ℂ (Submodule.span ℂ ({M₁} : Set QMat)) = 1 :=
        finrank_span_singleton hM1ne
      have hGe : 1 ≤ Module.finrank ℂ (fullSliceBSpan ctx) := by
        rw [← hDim1]
        exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM1))
      exact hDim1.trans (le_antisymm hLe1 hGe).symm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hSpanEq.symm ▸ hM2)
  have hcNe : c ≠ 0 := fun h0 => hM2ne (by rw [← hc, h0, zero_smul])
  have hM1_10 : (ctx.LB 1)ᴴ * M₁ * ctx.LB 0 ∈ fullSliceBSpan ctx := by
    rw [← hc, Matrix.mul_smul, Matrix.smul_mul] at hM2_10
    have hSc := (fullSliceBSpan ctx).smul_mem c⁻¹ hM2_10
    rwa [smul_smul, inv_mul_cancel₀ hcNe, one_smul] at hSc
  exact ctx_false_of_r3_noncommuting_clock_any_slice_B ctx hR3 U α hUl hUr hD0 hNC
    M₁ hM1ne hM1 hM1_00 hM1_10

/-- Direct Site-A `g₁, g₂ ∈ G_A` specialization of `ctx_false_of_r3_noncommuting_clock_same_and_cross_missing_edges_A`! -/
theorem ctx_false_of_r3_noncommuting_clock_siteA_missing_edges
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hR3 : operatorSchmidtRank ctx = 3)
    (U : QMat) (α : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LA 0 * U = Matrix.diagonal α)
    (hNC : ctx.LA 0 * ctx.LA 1 ≠ ctx.LA 1 * ctx.LA 0)
    {g₁ g₂ : SiteGate B} (hg₁ : localLiftA g₁ ∈ ctx.G) (hg₂ : localLiftA g₂ ∈ ctx.G)
    {i₁ j₁ i₂ j₂ : Label B}
    (h1ne : i₁ ≠ j₁) (h1miss : H j₁ i₁ = 0) (hi1 : i₁.1 = 0) (hj1 : j₁.1 = 0)
    (h2ne : i₂ ≠ j₂) (h2miss : H j₂ i₂ = 0) (hi2 : i₂.1 = 0) (hj2 : j₂.1 = 1)
    {Z₁ Z₂ : QMat} (hEnt1 : pairKraus g₁ j₁ i₁ Z₁ ≠ 0) (hEnt2 : pairKraus g₂ j₂ i₂ Z₂ ≠ 0) :
    False := by
  have hWit : ∀ (g : SiteGate B) (i j : Label B) (Z E : QMat),
      operatorEffect (localLiftA g) (Matrix.single i j (1 : ℂ)) ((Z ⊗ₖ E) ⊗ₖ (1 : BusMat B)) =
        pairKraus g j i Z ⊗ₖ E := by
    intro g i j Z E
    rw [operatorEffect_single_eval]
    calc ∑ p : Label B, (matterBlock (localLiftA g) p j)ᴴ * (Z ⊗ₖ E) * matterBlock (localLiftA g) p i
        = ∑ p : Label B, ((siteBlock g p j)ᴴ * Z * siteBlock g p i) ⊗ₖ E := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [matterBlock_localLiftA_eq, matterBlock_localLiftA_eq, Matrix.conjTranspose_kronecker,
              Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
              Matrix.one_mul, Matrix.mul_one]
      _ = pairKraus g j i Z ⊗ₖ E := by
            ext ⟨a1, b1⟩ ⟨a2, b2⟩
            simp only [pairKraus, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  exact ctx_false_of_r3_noncommuting_clock_same_and_cross_missing_edges_A ctx H hk hR3
    U α hUl hUr hD0 hNC hg₁ hg₂ h1ne h1miss hi1 hj1 h2ne h2miss hi2 hj2 hEnt1 hEnt2
    (fun E => ⟨Z₁, hWit g₁ i₁ j₁ Z₁ E⟩) (fun E => ⟨Z₂, hWit g₂ i₂ j₂ Z₂ E⟩)

/-- Direct Site-B `g₁, g₂ ∈ G_B` specialization of `ctx_false_of_r3_noncommuting_clock_same_and_cross_missing_edges_B`! -/
theorem ctx_false_of_r3_noncommuting_clock_siteB_missing_edges
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hR3 : operatorSchmidtRank ctx = 3)
    (U : QMat) (α : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LB 0 * U = Matrix.diagonal α)
    (hNC : ctx.LB 0 * ctx.LB 1 ≠ ctx.LB 1 * ctx.LB 0)
    {g₁ g₂ : SiteGate B} (hg₁ : localLiftB g₁ ∈ ctx.G) (hg₂ : localLiftB g₂ ∈ ctx.G)
    {i₁ j₁ i₂ j₂ : Label B}
    (h1ne : i₁ ≠ j₁) (h1miss : H j₁ i₁ = 0) (hi1 : i₁.1 = 0) (hj1 : j₁.1 = 0)
    (h2ne : i₂ ≠ j₂) (h2miss : H j₂ i₂ = 0) (hi2 : i₂.1 = 0) (hj2 : j₂.1 = 1)
    {Z₁ Z₂ : QMat} (hEnt1 : pairKraus g₁ j₁ i₁ Z₁ ≠ 0) (hEnt2 : pairKraus g₂ j₂ i₂ Z₂ ≠ 0) :
    False := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact ctx_false_of_r3_noncommuting_clock_siteA_missing_edges ctx.swap H hkSw
    (by rw [operatorSchmidtRank_swap_eq, hR3]) U α hUl hUr hD0 hNC
    ((localLiftA_mem_G_swap_iff ctx g₁).mpr hg₁)
    ((localLiftA_mem_G_swap_iff ctx g₂).mpr hg₂)
    h1ne h1miss hi1 hj1 h2ne h2miss hi2 hj2 hEnt1 hEnt2

end DirectExtractedWordR3ClockConj

/-! ## Section 5: Standalone Chart-Level `11/1000` Consumer Returns (ZERO `hBranch`, ZERO `hNe`) -/

section StandaloneConsumerReturns

/-- **STANDALONE CONSUMER RETURN (100% Unconditional Single-Edge `r_op = 4` Non-Resonant Word → `11/1000`, ZERO `LetterNoMixedIsolatedCol`, ZERO `hBranch`, ZERO `hNe`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_singleEdge_r4_uncond_nonresonant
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
    (U_A U_B : QMat) (α β : Qubit → ℂ)
    (hUAl : U_Aᴴ * U_A = 1) (hUAr : U_A * U_Aᴴ = 1)
    (hUBl : U_Bᴴ * U_B = 1) (hUBr : U_B * U_Bᴴ = 1)
    (hCA : U_Aᴴ * ((ctx.LA 1)ᴴ * ctx.LA 0) * U_A = Matrix.diagonal α)
    (hCB : U_Bᴴ * ((ctx.LB 1)ᴴ * ctx.LB 0) * U_B = Matrix.diagonal β)
    (hNonRes1 : α 0 * star (α 1) ≠ β 0 * star (β 1))
    (hNonRes2 : α 0 * star (α 1) ≠ β 1 * star (β 0)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (singleEdge_r4_uncond_false_of_nonresonant_clocks ctx H hd hn hk K f hCompare
    x y hx hy he hSingle hFull word hT hMem U_A U_B α β hUAl hUAr hUBl hUBr
    hCA hCB hNonRes1 hNonRes2).elim

/-- **STANDALONE CONSUMER RETURN (Single-Site `r_op = 4` Mixed Isolated Column A → `11/1000`, Works Even Under Resonant Clocks!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_singleSite_r4_mixed_isolated_col_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label (Fin rest) → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hFull : operatorSchmidtRank ctx = 4)
    {g : SiteGate (Fin rest)} (hT : ctx.T = localLiftA g)
    {x y : Label (Fin rest)} (hx : x.1 = 0) (hy : y.1 = 1)
    (k₀ : Label (Fin rest)) (hIsoOut : ∀ r : Label (Fin rest), r ≠ k₀ → H k₀ r = 0)
    (hxk : siteBlock g x k₀ ≠ 0) (hyk : siteBlock g y k₀ ≠ 0)
    (hSupp : ∀ r : Label (Fin rest), r ≠ x → r ≠ y → siteBlock g r k₀ = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (singleSite_r4_false_of_mixed_isolated_col_A ctx H hk K f hCompare hFull hT hx hy k₀
    hIsoOut hxk hyk hSupp).elim

/-- **STANDALONE CONSUMER RETURN (Single-Site `r_op = 4` Mixed Isolated Column B → `11/1000`, Exact Site-B Mirror):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_singleSite_r4_mixed_isolated_col_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label (Fin rest) → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hFull : operatorSchmidtRank ctx = 4)
    {g : SiteGate (Fin rest)} (hT : ctx.T = localLiftB g)
    {x y : Label (Fin rest)} (hx : x.1 = 0) (hy : y.1 = 1)
    (k₀ : Label (Fin rest)) (hIsoOut : ∀ r : Label (Fin rest), r ≠ k₀ → H k₀ r = 0)
    (hxk : siteBlock g x k₀ ≠ 0) (hyk : siteBlock g y k₀ ≠ 0)
    (hSupp : ∀ r : Label (Fin rest), r ≠ x → r ≠ y → siteBlock g r k₀ = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (singleSite_r4_false_of_mixed_isolated_col_B ctx H hk K f hCompare hFull hT hx hy k₀
    hIsoOut hxk hyk hSupp).elim

/-- **STANDALONE CONSUMER RETURN (Arbitrary Multi-Edge `r_op = 4` Monomial Pullback A — Covers `K_3`, `m*K_2`, Any `H` → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_multiEdge_r4_entangling_monomial_pullback_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g_A g_B : SiteGate (Fin rest)} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x₀ y₀ k₀ k₁ : Label (Fin rest)} (hk01 : k₀ ≠ k₁) (hMissing : H k₀ k₁ = 0)
    (hCol0 : ∀ r : Label (Fin rest), r ≠ x₀ → siteBlock g_B r k₀ = 0)
    (hCol1 : ∀ r : Label (Fin rest), r ≠ y₀ → siteBlock g_B r k₁ = 0)
    {Z : QMat} (hEnt : pairKraus g_A x₀ y₀ Z ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (multiEdge_r4_false_of_entangling_and_monomial_pullback_A ctx H hk hFull hgA hgB
    hk01 hMissing hCol0 hCol1 hEnt).elim

/-- **STANDALONE CONSUMER RETURN (Arbitrary Multi-Edge `r_op = 4` Monomial Pullback B → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_multiEdge_r4_entangling_monomial_pullback_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g_A g_B : SiteGate (Fin rest)} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x₀ y₀ k₀ k₁ : Label (Fin rest)} (hk01 : k₀ ≠ k₁) (hMissing : H k₀ k₁ = 0)
    (hCol0 : ∀ r : Label (Fin rest), r ≠ x₀ → siteBlock g_A r k₀ = 0)
    (hCol1 : ∀ r : Label (Fin rest), r ≠ y₀ → siteBlock g_A r k₁ = 0)
    {Z : QMat} (hEnt : pairKraus g_B x₀ y₀ Z ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (multiEdge_r4_false_of_entangling_and_monomial_pullback_B ctx H hk hFull hgA hgB
    hk01 hMissing hCol0 hCol1 hEnt).elim

/-- **STANDALONE CONSUMER RETURN (Rank-3 & Rank-4 Double-Zero Arbitrary Word → `11/1000`, Commuting OR Non-Commuting Clocks!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_singleEdge_r3_or_r4_word_doubleZeroCollapse_siteSubgroupBot
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest)) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label (Fin rest) → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (x y : Label (Fin rest)) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (hSingle : ∀ a b : Label (Fin rest), H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hGe3 : 3 ≤ operatorSchmidtRank ctx)
    (hBotA : siteASubgroupSpan ctx = ⊥) (hBotB : siteBSubgroupSpan ctx = ⊥)
    (word : List (LocalLetter (Fin rest))) (hT : ctx.T = localCircuit word)
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hAllDZ : ∀ l ∈ word, LetterDoubleZeroCollapsed x y l) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (singleEdge_r3_or_r4_false_of_word_doubleZeroCollapse_of_siteSubgroupBot ctx H hd hn hk K f hCompare
    x y hx hy he hSingle hGe3 hBotA hBotB word hT hMem hAllDZ).elim

/-- **STANDALONE CONSUMER RETURN (Direct Extracted-Context `r_op = 3` Non-Commuting Clock A → `11/1000`, ZERO Supplied Clock-Conj Slices!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_r3_noncommuting_clock_extracted_missing_edges_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hR3 : operatorSchmidtRank ctx = 3)
    (U : QMat) (α : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LA 0 * U = Matrix.diagonal α)
    (hNC : ctx.LA 0 * ctx.LA 1 ≠ ctx.LA 1 * ctx.LA 0)
    {W₁ W₂ : Gate (Fin rest)} (hW₁ : W₁ ∈ ctx.G) (hW₂ : W₂ ∈ ctx.G)
    {i₁ j₁ i₂ j₂ : Label (Fin rest)}
    (h1ne : i₁ ≠ j₁) (h1miss : H j₁ i₁ = 0) (hi1 : i₁.1 = 0) (hj1 : j₁.1 = 0)
    (h2ne : i₂ ≠ j₂) (h2miss : H j₂ i₂ = 0) (hi2 : i₂.1 = 0) (hj2 : j₂.1 = 1)
    {M₁ M₂ : QMat} (hM1ne : M₁ ≠ 0) (hM2ne : M₂ ≠ 0)
    (hWit1 : ∀ E : QMat, ∃ M_A : QMat,
      operatorEffect W₁ (Matrix.single i₁ j₁ (1 : ℂ)) ((M_A ⊗ₖ E) ⊗ₖ (1 : BusMat (Fin rest))) = M₁ ⊗ₖ E)
    (hWit2 : ∀ E : QMat, ∃ M_A : QMat,
      operatorEffect W₂ (Matrix.single i₂ j₂ (1 : ℂ)) ((M_A ⊗ₖ E) ⊗ₖ (1 : BusMat (Fin rest))) = M₂ ⊗ₖ E) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_r3_noncommuting_clock_same_and_cross_missing_edges_A ctx H hk hR3
    U α hUl hUr hD0 hNC hW₁ hW₂ h1ne h1miss hi1 hj1 h2ne h2miss hi2 hj2 hM1ne hM2ne hWit1 hWit2).elim

/-- **STANDALONE CONSUMER RETURN (Direct Extracted-Context `r_op = 3` Non-Commuting Clock B → `11/1000`, Exact Site-B Mirror):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_r3_noncommuting_clock_extracted_missing_edges_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hR3 : operatorSchmidtRank ctx = 3)
    (U : QMat) (α : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LB 0 * U = Matrix.diagonal α)
    (hNC : ctx.LB 0 * ctx.LB 1 ≠ ctx.LB 1 * ctx.LB 0)
    {W₁ W₂ : Gate (Fin rest)} (hW₁ : W₁ ∈ ctx.G) (hW₂ : W₂ ∈ ctx.G)
    {i₁ j₁ i₂ j₂ : Label (Fin rest)}
    (h1ne : i₁ ≠ j₁) (h1miss : H j₁ i₁ = 0) (hi1 : i₁.1 = 0) (hj1 : j₁.1 = 0)
    (h2ne : i₂ ≠ j₂) (h2miss : H j₂ i₂ = 0) (hi2 : i₂.1 = 0) (hj2 : j₂.1 = 1)
    {M₁ M₂ : QMat} (hM1ne : M₁ ≠ 0) (hM2ne : M₂ ≠ 0)
    (hWit1 : ∀ E : QMat, ∃ M_B : QMat,
      operatorEffect W₁ (Matrix.single i₁ j₁ (1 : ℂ)) ((E ⊗ₖ M_B) ⊗ₖ (1 : BusMat (Fin rest))) = E ⊗ₖ M₁)
    (hWit2 : ∀ E : QMat, ∃ M_B : QMat,
      operatorEffect W₂ (Matrix.single i₂ j₂ (1 : ℂ)) ((E ⊗ₖ M_B) ⊗ₖ (1 : BusMat (Fin rest))) = E ⊗ₖ M₂) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_r3_noncommuting_clock_same_and_cross_missing_edges_B ctx H hk hR3
    U α hUl hUr hD0 hNC hW₁ hW₂ h1ne h1miss hi1 hj1 h2ne h2miss hi2 hj2 hM1ne hM2ne hWit1 hWit2).elim

/-- **STANDALONE CONSUMER RETURN (Direct Site-A `g₁, g₂ ∈ G_A` Missing-Edge `r_op = 3` Non-Commuting Clock → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_r3_noncommuting_clock_siteA_missing_edges
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hR3 : operatorSchmidtRank ctx = 3)
    (U : QMat) (α : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LA 0 * U = Matrix.diagonal α)
    (hNC : ctx.LA 0 * ctx.LA 1 ≠ ctx.LA 1 * ctx.LA 0)
    {g₁ g₂ : SiteGate (Fin rest)} (hg₁ : localLiftA g₁ ∈ ctx.G) (hg₂ : localLiftA g₂ ∈ ctx.G)
    {i₁ j₁ i₂ j₂ : Label (Fin rest)}
    (h1ne : i₁ ≠ j₁) (h1miss : H j₁ i₁ = 0) (hi1 : i₁.1 = 0) (hj1 : j₁.1 = 0)
    (h2ne : i₂ ≠ j₂) (h2miss : H j₂ i₂ = 0) (hi2 : i₂.1 = 0) (hj2 : j₂.1 = 1)
    {Z₁ Z₂ : QMat} (hEnt1 : pairKraus g₁ j₁ i₁ Z₁ ≠ 0) (hEnt2 : pairKraus g₂ j₂ i₂ Z₂ ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_r3_noncommuting_clock_siteA_missing_edges ctx H hk hR3 U α hUl hUr hD0 hNC
    hg₁ hg₂ h1ne h1miss hi1 hj1 h2ne h2miss hi2 hj2 hEnt1 hEnt2).elim

/-- **STANDALONE CONSUMER RETURN (Direct Site-B `g₁, g₂ ∈ G_B` Missing-Edge `r_op = 3` Non-Commuting Clock → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_r3_noncommuting_clock_siteB_missing_edges
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hR3 : operatorSchmidtRank ctx = 3)
    (U : QMat) (α : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LB 0 * U = Matrix.diagonal α)
    (hNC : ctx.LB 0 * ctx.LB 1 ≠ ctx.LB 1 * ctx.LB 0)
    {g₁ g₂ : SiteGate (Fin rest)} (hg₁ : localLiftB g₁ ∈ ctx.G) (hg₂ : localLiftB g₂ ∈ ctx.G)
    {i₁ j₁ i₂ j₂ : Label (Fin rest)}
    (h1ne : i₁ ≠ j₁) (h1miss : H j₁ i₁ = 0) (hi1 : i₁.1 = 0) (hj1 : j₁.1 = 0)
    (h2ne : i₂ ≠ j₂) (h2miss : H j₂ i₂ = 0) (hi2 : i₂.1 = 0) (hj2 : j₂.1 = 1)
    {Z₁ Z₂ : QMat} (hEnt1 : pairKraus g₁ j₁ i₁ Z₁ ≠ 0) (hEnt2 : pairKraus g₂ j₂ i₂ Z₂ ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_r3_noncommuting_clock_siteB_missing_edges ctx H hk hR3 U α hUl hUr hD0 hNC
    hg₁ hg₂ h1ne h1miss hi1 hj1 h2ne h2miss hi2 hj2 hEnt1 hEnt2).elim

end StandaloneConsumerReturns

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIFullR4AndR3Close
