import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIUniformR4R3Close

/-!
# Native Strict-B2 `r = 2` Cross-Order IG/GI: All-Rank Same-Ray, Commuting `hLA_sim`, & Uniform Word Extraction (Module #183)

Thin child module importing frozen Module #182
(`HeadlineShadowGQuantumB2NativeR2IGGIUniformR4R3Close.lean`) under
`ROUTE-IGGI-A-SIGNED-CLOCK-CAPTURE` (`WAVE-20261202H-IGGI-A-WORD-EXTRACTION-CLOSE-NEON`, Round 10).

Zero `hBranch` wrappers, zero per-witness `hNe` hypotheses, zero `HasFactoredColumn` assumptions,
and zero standalone `D_A`/`D_B` gates. All theorems use ONLY standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]`.

## New Uniform Obstructions & Closures

1. **Section 1 (`AllRankSameRayAndNonResonant` — ALL `r_op ∈ {1, 2, 3, 4}`!):**
   - `ctx_false_of_clock_rank1_proj_mem_fullSliceB` (`_A` mirror): for EVERY `r_op ∈ {1, 2, 3, 4}`
     (including `r_op = 1` product states and `r_op = 2`!), if ANY rank-1 eigenprojector
     `eigenUnit U i₀ i₀ ∈ fullSlice[BA]Span ctx` of `relativeClock[BA] ctx`, PSD zero-diagonal
     killing forces `relativeClock[BA] ctx ∈ site[BA]Commutant ctx.ω.matrix`, yielding `False`!
   - `ctx_false_of_clock_conj_diff_subset_fullSliceB` (`_A` mirror): for EVERY `r_op ∈ {1, 2, 3, 4}`,
     if `∀ M, M - R * M * Rᴴ ∈ fullSlice[BA]Span ctx`, then `eigenUnit U 1 0 ∈ fullSlice[BA]Span ctx`
     → `False`!
   - `mixed_isolated_col_rightInv_of_second_isolated_col_A` (`_B` mirror): automatically derives
     `∃ Ainv, (siteBlock g x r)ᴴ * Ainv = 1` whenever ANY second isolated column `r ≠ k₀` hits `x`,
     eliminating the manual `hInvA`/`hInvB` premise!
   - `mixed_isolated_col_false_of_nonresonant_clocks_any_rank_A` (`_B` mirror): upgrades Module #177's
     non-resonant mixed-isolated-column obstruction from `r_op = 4` only to **ALL `r_op ∈ {1, 2, 3, 4}`**
     by injecting `eigenUnit U_B 1 0` directly into `fullSliceBSpan ctx`!

2. **Section 2 (`CommutingClockSimAndAllClockR3` — Literal `hLA_sim`/`hLB_sim` & Unified ALL-Clock `r_op = 3`):**
   - `commuting_clock_swap_eigenvalues_A` (`_B` mirror): from `ctx.LA 0 * ctx.LA 1 = ctx.LA 1 * ctx.LA 0`,
     literal `ctx.hLA_sim`, and `ctx.hTO_not_prop`, proves `Uᴴ * ctx.LA 1 * U = diagonal (λ ∘ swap)`
     and `Uᴴ * relativeClockA ctx * U = diagonal (μ, star μ)` with `μ := λ 0 * star (λ 1)`
     satisfying `μ ≠ 1 ∧ μ ≠ -1 ∧ μ ≠ star μ`!
   - `commuting_clock_r3_false_of_same_and_cross_missing_edges_A` (`_B` mirror): closes commuting
     `hLA_sim`-valid clocks at `r_op = 3` on symmetric `H` via Section 1's rank-1 projector &
     off-diagonal `eigenUnit` exclusions plus `star μ ≠ μ`!
   - `r3_all_clocks_false_of_word_same_and_cross_nonEdge_A` (`_B` mirror): **UNIFIED ALL-CLOCK
     `r_op = 3` word closure** (ZERO clock-commutativity hypothesis!) dispatching cleanly between
     commuting and non-commuting clocks!

3. **Section 3 (`ResonantSingleEdgeR4WordExtract` — All-Clock Single-Site & Resonant Single-Edge `r_op = 4`):**
   - `singleSite_r4_uncond_false_A` (`_B` mirror): **100% unconditional ALL-CLOCK single-site
     `r_op = 4` closure** (ZERO resonance hypothesis, ZERO `LetterNoMixedIsolatedCol`!).
   - `mixed_isolated_col_pairKraus_adj_ne_zero_A` (`_B` mirror): **automatically derives**
     `∃ M, pairKraus gᴴ x y M ≠ 0` for every mixed-isolated-column gate on single-edge `H` at
     `r_op = 4` across ALL clocks (eliminating manual `pairKraus ≠ 0`!).
   - `singleEdge_r4_all_clocks_false_of_word_mixed_col_and_oppSite_monomial_escape_A` (`_B` mirror):
     directly from `word`, closes ANY word having a mixed-isolated-column letter on one site and ANY
     globally monomial non-preserving letter on the opposite site across **ALL clocks** (resonant &
     non-resonant, balanced & unbalanced, even with `I₂` on every block, ZERO `hInvA`/`pairKraus`!).
   - `mixed_isolated_col_all_clocks_false_of_antidiag_block_ratio_A` (`_B` mirror): **ALL clocks &
     ALL `r_op ∈ {1, 2, 3, 4}`** — proves `(A * eigenUnit U_A 0 1 * U) ⊗ₖ 1, (A * eigenUnit U_A 1 0 * U) ⊗ₖ 1 ∈ operatorKernelSpan ctx`
     for every clock, forcing `1 ∈ operatorKernelSpan ctx` → `False` whenever `U_Aᴴ * (Ainv * Uᴴ) * U_A`
     is anti-diagonal!
   - `mixed_isolated_col_all_clocks_preserving_oppSite_pop_zero_A` (`_B` mirror): exact per-row
     population annihilation identity at `p ∈ {x, y}` for `W = localLiftB g_B * localLiftA g_A`
     when `g_B` preserves `{x, y}` (ALL clocks, ALL `r_op`).

4. **Section 4 (`MultiEdgeR4WordExtract` — Uniform Multi-Edge `r_op = 4` Word Closures):**
   - `multiEdge_r4_false_of_word_entangling_and_monomial_nonAut_A` (`_B` mirror): arbitrary multi-edge
     `H`, eliminates manual `(x₀, y₀, k₀, k₁)` witnesses whenever any globally monomial opposite-site
     letter in `word` is not a graph automorphism of `H`!
   - `multiEdge_r4_false_of_word_entangling_and_monomial_aut_weight_mismatch_A` (`_B` mirror):
     arbitrary multi-edge `H`, closes even **graph-automorphism** monomial edge-swappers whenever
     `Complex.normSq (H v₂ u₂ * H (π v₁) (π u₁)) ≠ Complex.normSq (H v₁ u₁ * H (π v₂) (π u₂))`
     via exact Frobenius-norm invertibility of `E ↦ c₁ • E - c₂ • (Q_L * E * Q_R)`!
   - `multiEdge_r4_false_of_isolated_cross_edge_nonresonant_mixed_col_A` (`_B` mirror): arbitrary
     multi-edge `H` with an isolated cross-order edge component (`m * K_2`, ZERO `hSingle`!).

5. **Section 5 (`StandaloneConsumerReturns`):** Standalone chart-level `11/1000` consumer returns.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIWordExtractClose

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
open HeadlineShadowGQuantumB2NativeR2IGGIUniformR4R3Close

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
  monomial_col_unitary_and_row_zero monomial_not_preserves_exists_escape from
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

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Any PSD matrix with zero diagonal entry `M u u = 0` has the entire `u`-th row equal to zero. -/
private theorem posSemidef_entry_eq_zero_of_diag_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : CMatrix n n} (hM : M.PosSemidef) {u : n} (hu : M u u = 0) (v : n) :
    M u v = 0 := by
  by_cases huv : u = v
  · subst huv; exact hu
  · by_contra hne
    have hHerm : M v u = star (M u v) := by
      have := congrFun (congrFun hM.1.eq v) u
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hQuad : ∀ c : ℂ, 0 ≤ ((star c * M u v + c * M v u + M v v)).re := by
      intro c
      let w : n → ℂ := fun k => if k = u then c else if k = v then 1 else 0
      have h0 := hM.2 (Finsupp.equivFunOnFinite.symm w)
      have hEval : star w ⬝ᵥ M.mulVec w = star c * M u v + c * M v u + M v v := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        have hRow : ∀ k : n, (∑ l : n, M k l * w l) = M k u * c + M k v := by
          intro k
          rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset n))]
          · rw [Finset.sum_pair huv]; simp [w, Ne.symm huv]
          · intro l _ hl
            have hlu : l ≠ u := fun h => hl (by simp [h])
            have hlv : l ≠ v := fun h => hl (by simp [h])
            simp [w, hlu, hlv]
        simp_rw [hRow]
        rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset n))]
        · rw [Finset.sum_pair huv]
          simp [w, Ne.symm huv, hu]
          ring
        · intro k _ hk
          have hku : k ≠ u := fun h => hk (by simp [h])
          have hkv : k ≠ v := fun h => hk (by simp [h])
          simp [w, hku, hkv]
      have h0' : (0 : ℂ) ≤ star w ⬝ᵥ M.mulVec w := by
        have hEqF : (Finsupp.equivFunOnFinite.symm w).sum (fun i xi =>
            (Finsupp.equivFunOnFinite.symm w).sum (fun j xj => star xi * M i j * xj)) =
            star w ⬝ᵥ M.mulVec w := by
          rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Finsupp.equivFunOnFinite, mul_assoc]
        rwa [hEqF] at h0
      rw [hEval] at h0'
      exact (Complex.le_def.mp h0').1
    let r : ℝ := (M v v).re + 1
    have hNpos : (0 : ℝ) < Complex.normSq (M u v) := Complex.normSq_pos.mpr hne
    let c : ℂ := -((r / Complex.normSq (M u v) : ℝ) : ℂ) * M u v
    have hRe := hQuad c
    have hCalc : star c * M u v + c * M v u = -((2 * r : ℝ) : ℂ) := by
      rw [hHerm]
      simp only [c, star_neg, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hProd : starRingEnd ℂ (M u v) * M u v = ((Complex.normSq (M u v) : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
      have hProd' : M u v * starRingEnd ℂ (M u v) = ((Complex.normSq (M u v) : ℝ) : ℂ) :=
        Complex.mul_conj (M u v)
      calc -((r / Complex.normSq (M u v) : ℝ) : ℂ) * starRingEnd ℂ (M u v) * M u v +
            -((r / Complex.normSq (M u v) : ℝ) : ℂ) * M u v * starRingEnd ℂ (M u v)
          = -((r / Complex.normSq (M u v) : ℝ) : ℂ) * (starRingEnd ℂ (M u v) * M u v) +
            -((r / Complex.normSq (M u v) : ℝ) : ℂ) * (M u v * starRingEnd ℂ (M u v)) := by ring
        _ = -((r / Complex.normSq (M u v) : ℝ) : ℂ) * ((Complex.normSq (M u v) : ℝ) : ℂ) +
            -((r / Complex.normSq (M u v) : ℝ) : ℂ) * ((Complex.normSq (M u v) : ℝ) : ℂ) := by
              rw [hProd, hProd']
        _ = -((2 * r : ℝ) : ℂ) := by
              push_cast
              field_simp [ne_of_gt hNpos]
              ring
    rw [hCalc] at hRe
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hRe
    have hMv_nonneg : 0 ≤ (M v v).re := by
      have h0 := hQuad 0
      simpa using h0
    dsimp only [r] at hRe
    linarith

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Diagonalizing expansion of any `2×2` matrix in a unitary basis `U`. -/
private theorem qmat_expand_eigenUnit {U : QMat} (hUr : U * Uᴴ = 1) (E : QMat) :
    E = ∑ k : Qubit, ∑ l : Qubit, ((Uᴴ * E * U) k l) • eigenUnit U k l := by
  have hInner : Uᴴ * E * U = ∑ k : Qubit, ∑ l : Qubit,
      ((Uᴴ * E * U) k l) • Matrix.single k l (1 : ℂ) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [hlj]
      · simp
    · intro k _ hki
      exact Finset.sum_eq_zero fun l _ => by simp [hki]
    · simp
  calc E = (U * Uᴴ) * E * (U * Uᴴ) := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
    _ = U * (Uᴴ * E * U) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (∑ k : Qubit, ∑ l : Qubit, ((Uᴴ * E * U) k l) • Matrix.single k l (1 : ℂ)) * Uᴴ := by
          conv_lhs => rw [hInner]
    _ = ∑ k : Qubit, ∑ l : Qubit, ((Uᴴ * E * U) k l) • eigenUnit U k l := by
          simp only [eigenUnit, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Conjugation of `eigenUnit U i j` by a diagonalized unitary `R` (`Uᴴ R U = diagonal γ`). -/
private theorem eigenUnit_conj_by_diag {U R : QMat} {γ : Qubit → ℂ}
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (hDiag : Uᴴ * R * U = Matrix.diagonal γ)
    (i j : Qubit) :
    R * eigenUnit U i j * Rᴴ = (γ i * star (γ j)) • eigenUnit U i j := by
  have hR : R = U * Matrix.diagonal γ * Uᴴ := by
    calc R = (U * Uᴴ) * R * (U * Uᴴ) := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * R * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal γ * Uᴴ := by rw [hDiag]
  rw [hR]
  simp only [eigenUnit, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hUl, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U, hUl, Matrix.one_mul]
  have hInner : Matrix.diagonal γ * Matrix.single i j (1 : ℂ) * (Matrix.diagonal γ)ᴴ =
      (γ i * star (γ j)) • Matrix.single i j (1 : ℂ) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.single_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]
  rw [← Matrix.mul_assoc (Matrix.diagonal γ), ← Matrix.mul_assoc (Matrix.diagonal γ * _),
    hInner, Matrix.smul_mul, Matrix.mul_smul]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Eigenvalues of any diagonalized unitary lie on the unit circle. -/
private theorem diag_unitary_norm_one {U R : QMat} {γ : Qubit → ℂ}
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (hRr : R * Rᴴ = 1)
    (hDiag : Uᴴ * R * U = Matrix.diagonal γ) (k : Qubit) :
    γ k * star (γ k) = 1 := by
  have hD : Matrix.diagonal γ * (Matrix.diagonal γ)ᴴ = 1 := by
    rw [← hDiag, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Uᴴ * R * U * (Uᴴ * (Rᴴ * U))
        = Uᴴ * R * (U * Uᴴ) * Rᴴ * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (R * Rᴴ) * U := by rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRr, Matrix.mul_one, hUl]
  have hE := congrFun (congrFun hD k) k
  simpa [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hE

/-- Core `D * localLiftA g` operator-kernel difference identity on any factored mixed isolated column `k₀`
(works for **ALL clocks**, **ALL `r_op ∈ {1, 2, 3, 4}`**, and **ANY graph `H`**!). -/
private theorem mixed_isolated_col_D_diff_mem_opKer_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1)
    (k₀ : Label B) (hIsoIn : ∀ r : Label B, r ≠ k₀ → H r k₀ = 0)
    (u : Label B → ℂ) (U : QMat) (hUr : U * Uᴴ = 1)
    (hux : u x ≠ 0) (huy : u y ≠ 0)
    (hColX : siteBlock g x k₀ = u x • U) (hColY : siteBlock g y k₀ = u y • U)
    (hSupp : ∀ p : Label B, p ≠ x → p ≠ y → siteBlock g p k₀ = 0)
    {r : Label B} (hrk : r ≠ k₀) :
    ∀ M_A M_B : QMat,
      ((siteBlock g x r)ᴴ * M_A * U) ⊗ₖ M_B -
        ((siteBlock g x r)ᴴ * (relativeClockA ctx * M_A * (relativeClockA ctx)ᴴ) * U) ⊗ₖ
          (relativeClockB ctx * M_B * (relativeClockB ctx)ᴴ) ∈ operatorKernelSpan ctx := by
  have hxy : x ≠ y := fun h => by have := congrArg Prod.fst h; rw [hx, hy] at this; exact zero_ne_one this
  have hgU := siteGate_unitary_of_localLiftA_mem_G ctx hg
  let A : QMat := (siteBlock g x r)ᴴ
  have hElimY : (siteBlock g y r)ᴴ = (-(u x / u y)) • A := by
    have hOrth : (siteBlock g x r)ᴴ * siteBlock g x k₀ +
        (siteBlock g y r)ᴴ * siteBlock g y k₀ = 0 := by
      have hSum := siteBlock_mul_eq gᴴ g r k₀
      rw [hgU.1] at hSum
      have hZero : siteBlock (1 : SiteGate B) r k₀ = 0 := by ext a b; simp [siteBlock, hrk]
      rw [hZero] at hSum
      rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Label B)))] at hSum
      · rw [Finset.sum_pair hxy, siteBlock_conjTranspose, siteBlock_conjTranspose] at hSum
        exact hSum.symm
      · intro p _ hpNot
        have hpx : p ≠ x := fun h => hpNot (by simp [h])
        have hpy : p ≠ y := fun h => hpNot (by simp [h])
        rw [hSupp p hpx hpy, Matrix.mul_zero]
    rw [hColX, hColY, Matrix.mul_smul, Matrix.mul_smul] at hOrth
    have hMulU : (u x • A + u y • (siteBlock g y r)ᴴ) * U = 0 := by
      simpa [A, Matrix.add_mul, Matrix.smul_mul] using hOrth
    have hEq0 : u x • A + u y • (siteBlock g y r)ᴴ = 0 := by
      calc u x • A + u y • (siteBlock g y r)ᴴ
          = ((u x • A + u y • (siteBlock g y r)ᴴ) * U) * Uᴴ := by
              rw [Matrix.mul_assoc, hUr, Matrix.mul_one]
        _ = 0 := by rw [hMulU, Matrix.zero_mul]
    have hNeg := eq_neg_of_add_eq_zero_right hEq0
    have hSc := congrArg (fun M => (u y)⁻¹ • M) hNeg
    simp only [smul_smul, inv_mul_cancel₀ huy, one_smul, smul_neg] at hSc
    rw [hSc, ← neg_smul, div_eq_inv_mul]
  let W : Gate B := sharedTemporalOp (B := B) ctx.LA ctx.LB * localLiftA g
  have hWmem : W ∈ ctx.G := ctx.hG_mul _ ctx.hD_mem _ hg
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single k₀ r (1 : ℂ)) :=
    (single_nonEdge_mem_kernel_and_sectorPure ctx H hk (Ne.symm hrk) (hIsoIn r hrk)).1
  have hDblk : ∀ p q : Label B,
      matterBlock (sharedTemporalOp (B := B) ctx.LA ctx.LB) p q =
        if p = q then ctx.LA p.1 ⊗ₖ ctx.LB p.1 else 0 := by
    intro p q
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    by_cases hpq : p = q
    · subst hpq
      simp only [matterBlock, sharedTemporalOp, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, ↓reduceIte]
      rcases p with ⟨q, b⟩
      fin_cases q <;> simp [orderProj]
    · simp [matterBlock, sharedTemporalOp, Matrix.submatrix_apply, orderProj, hpq]
  have hWblk : ∀ p q : Label B,
      matterBlock W p q = (ctx.LA p.1 * siteBlock g p q) ⊗ₖ ctx.LB p.1 := by
    intro p q
    rw [matterBlock_mul_eq, Finset.sum_eq_single p]
    · rw [hDblk p p, if_pos rfl, matterBlock_localLiftA_eq, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    · intro t _ htp; rw [hDblk p t, if_neg (Ne.symm htp), Matrix.zero_mul]
    · simp
  intro M_A M_B
  let N_A : QMat := ctx.LA 0 * M_A * (ctx.LA 0)ᴴ
  let N_B : QMat := ctx.LB 0 * M_B * (ctx.LB 0)ᴴ
  have hMem : operatorEffect W (Matrix.single k₀ r (1 : ℂ))
      ((N_A ⊗ₖ N_B) ⊗ₖ (1 : BusMat B)) ∈ operatorKernelSpan ctx :=
    Submodule.subset_span
      ⟨(⟨W, hWmem⟩, ⟨Matrix.single k₀ r (1 : ℂ), hX⟩, N_A ⊗ₖ N_B, 0), by simp⟩
  have hEval : operatorEffect W (Matrix.single k₀ r (1 : ℂ))
      ((N_A ⊗ₖ N_B) ⊗ₖ (1 : BusMat B)) =
      u x • ((A * M_A * U) ⊗ₖ M_B -
        (A * (relativeClockA ctx * M_A * (relativeClockA ctx)ᴴ) * U) ⊗ₖ
          (relativeClockB ctx * M_B * (relativeClockB ctx)ᴴ)) := by
    rw [operatorEffect_single_eval,
      ← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Label B)))]
    · rw [Finset.sum_pair hxy, hWblk x r, hWblk x k₀, hWblk y r, hWblk y k₀, hx, hy, hColX, hColY]
      have hLA0 : (ctx.LA 0)ᴴ * N_A * ctx.LA 0 = M_A := by
        simp only [N_A, Matrix.mul_assoc]
        rw [(ctx.hLA_unit 0).1, Matrix.mul_one, ← Matrix.mul_assoc, (ctx.hLA_unit 0).1, Matrix.one_mul]
      have hLB0 : (ctx.LB 0)ᴴ * N_B * ctx.LB 0 = M_B := by
        simp only [N_B, Matrix.mul_assoc]
        rw [(ctx.hLB_unit 0).1, Matrix.mul_one, ← Matrix.mul_assoc, (ctx.hLB_unit 0).1, Matrix.one_mul]
      have hLA1 : (ctx.LA 1)ᴴ * N_A * ctx.LA 1 =
          relativeClockA ctx * M_A * (relativeClockA ctx)ᴴ := by
        simp only [N_A, relativeClockA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      have hLB1 : (ctx.LB 1)ᴴ * N_B * ctx.LB 1 =
          relativeClockB ctx * M_B * (relativeClockB ctx)ᴴ := by
        simp only [N_B, relativeClockB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      have hTx : ((ctx.LA 0 * siteBlock g x r) ⊗ₖ ctx.LB 0)ᴴ * (N_A ⊗ₖ N_B) *
          ((ctx.LA 0 * (u x • U)) ⊗ₖ ctx.LB 0) = u x • ((A * M_A * U) ⊗ₖ M_B) := by
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_kronecker, hLB0]
        congr 1; congr 1
        calc (siteBlock g x r)ᴴ * (ctx.LA 0)ᴴ * N_A * (ctx.LA 0 * U)
            = A * ((ctx.LA 0)ᴴ * N_A * ctx.LA 0) * U := by simp only [A, Matrix.mul_assoc]
          _ = A * M_A * U := by rw [hLA0]
      have hTy : ((ctx.LA 1 * siteBlock g y r) ⊗ₖ ctx.LB 1)ᴴ * (N_A ⊗ₖ N_B) *
          ((ctx.LA 1 * (u y • U)) ⊗ₖ ctx.LB 1) =
          (-u x) • ((A * (relativeClockA ctx * M_A * (relativeClockA ctx)ᴴ) * U) ⊗ₖ
            (relativeClockB ctx * M_B * (relativeClockB ctx)ᴴ)) := by
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.conjTranspose_mul, hElimY, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_kronecker, hLB1]
        have hCoeff : -(u x / u y) * u y = -u x := by field_simp [huy]
        rw [hCoeff]
        congr 1; congr 1
        calc A * (ctx.LA 1)ᴴ * N_A * (ctx.LA 1 * U)
            = A * ((ctx.LA 1)ᴴ * N_A * ctx.LA 1) * U := by simp only [Matrix.mul_assoc]
          _ = A * (relativeClockA ctx * M_A * (relativeClockA ctx)ᴴ) * U := by rw [hLA1]
      rw [hTx, hTy, neg_smul, ← sub_eq_add_neg, ← smul_sub]
    · intro p _ hpNot
      have hpx : p ≠ x := fun h => hpNot (by simp [h])
      have hpy : p ≠ y := fun h => hpNot (by simp [h])
      rw [hWblk p k₀, hSupp p hpx hpy, Matrix.mul_zero]
      have h0 : (0 : QMat) ⊗ₖ ctx.LB p.1 = 0 := by ext ⟨_, _⟩ ⟨_, _⟩; simp
      rw [h0, Matrix.mul_zero]
  rw [hEval] at hMem
  have hSc := (operatorKernelSpan ctx).smul_mem (u x)⁻¹ hMem
  rwa [smul_smul, inv_mul_cancel₀ hux, one_smul] at hSc

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- For any unitary `Q_L, Q_R` and scalars `c₁, c₂` with `‖c₁‖² ≠ ‖c₂‖²`, the linear map
`E ↦ c₁ • E - c₂ • (Q_L * E * Q_R)` on `M₂(ℂ)` is surjective (invertible)! -/
private theorem qmat_linear_diff_unitary_surjective
    (c₁ c₂ : ℂ) (hNormNe : Complex.normSq c₁ ≠ Complex.normSq c₂)
    (Q_L Q_R : QMat) (hQLl : Q_Lᴴ * Q_L = 1) (hQRr : Q_R * Q_Rᴴ = 1) :
    Function.Surjective (fun E : QMat => c₁ • E - c₂ • (Q_L * E * Q_R)) := by
  let T : QMat →ₗ[ℂ] QMat :=
    { toFun := fun E => c₁ • E - c₂ • (Q_L * E * Q_R)
      map_add' := fun E₁ E₂ => by
        simp only [Matrix.mul_add, Matrix.add_mul, smul_add]; abel
      map_smul' := fun a E => by
        simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_comm a] }
  have hInj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro E hE
    rw [LinearMap.mem_ker] at hE
    have hEq : c₁ • E = c₂ • (Q_L * E * Q_R) := sub_eq_zero.mp hE
    have hTr : ((c₁ • E)ᴴ * (c₁ • E)).trace = ((c₂ • (Q_L * E * Q_R))ᴴ * (c₂ • (Q_L * E * Q_R))).trace :=
      congrArg (fun M => (Mᴴ * M).trace) hEq
    have hL : ((c₁ • E)ᴴ * (c₁ • E)).trace = (Complex.normSq c₁ : ℂ) * (Eᴴ * E).trace := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
        smul_eq_mul, Complex.star_def, mul_comm (starRingEnd ℂ c₁), Complex.mul_conj]
    have hR : ((c₂ • (Q_L * E * Q_R))ᴴ * (c₂ • (Q_L * E * Q_R))).trace =
        (Complex.normSq c₂ : ℂ) * (Eᴴ * E).trace := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
        smul_eq_mul, Complex.star_def, mul_comm (starRingEnd ℂ c₂), Complex.mul_conj]
      congr 1
      have hMid : (Q_L * E * Q_R)ᴴ * (Q_L * E * Q_R) = Q_Rᴴ * (Eᴴ * E) * Q_R := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Q_Lᴴ Q_L, hQLl, Matrix.one_mul]
      rw [hMid, Matrix.trace_mul_comm, ← Matrix.mul_assoc Q_R Q_Rᴴ, hQRr, Matrix.one_mul]
    rw [hL, hR] at hTr
    have hDiff : ((Complex.normSq c₁ : ℂ) - (Complex.normSq c₂ : ℂ)) * (Eᴴ * E).trace = 0 := by
      linear_combination hTr
    have hCoeffNe : ((Complex.normSq c₁ : ℂ) - (Complex.normSq c₂ : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_sub, ne_eq, Complex.ofReal_eq_zero]
      exact sub_ne_zero.mpr hNormNe
    have hFrob0 : (Eᴴ * E).trace = 0 := (mul_eq_zero.mp hDiff).resolve_left hCoeffNe
    have hRe0 := congrArg Complex.re hFrob0
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.zero_re, Complex.re_sum] at hRe0
    have hTerm : ∀ i j : Qubit, (star (E j i) * E j i).re = Complex.normSq (E j i) := fun i j => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    simp_rw [hTerm] at hRe0
    ext j i
    have hSumI : ∑ k : Qubit, Complex.normSq (E k i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
        Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _).mp hRe0 i (Finset.mem_univ i)
    have hEntry0 : Complex.normSq (E j i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _).mp hSumI j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hEntry0
  exact LinearMap.injective_iff_surjective.mp hInj

end LocalHelpers

/-! ## Section 1: Universal All-Rank (`r_op ∈ {1, 2, 3, 4}`) Same-Ray & Non-Resonant Closures -/

section AllRankSameRayAndNonResonant

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **UNIVERSAL ALL-RANK RANK-1 CLOCK EIGENPROJECTOR EXCLUSION (`S12-AllRank-Rank1Proj-B`, ALL `r_op ∈ {1, 2, 3, 4}`!):**
For ANY `QuantumContext B` regardless of `operatorSchmidtRank ctx ∈ {1, 2, 3, 4}` (including `r_op = 1`
product states and `r_op = 2`!), if a rank-1 eigenprojector `eigenUnit U_B i₀ i₀` of `relativeClockB ctx`
lies in `fullSliceBSpan ctx`, then PSD zero-diagonal killing forces `relativeClockB ctx ∈ siteBCommutant ctx.ω.matrix`,
contradicting `ctx.hTO_not_same_ray_B`! -/
theorem ctx_false_of_clock_rank1_proj_mem_fullSliceB
    (ctx : QuantumContext B)
    (U_B : QMat) (β : Qubit → ℂ)
    (hUBl : U_Bᴴ * U_B = 1) (hUBr : U_B * U_Bᴴ = 1)
    (hCB : U_Bᴴ * relativeClockB ctx * U_B = Matrix.diagonal β)
    (i₀ : Qubit) (hProj : eigenUnit U_B i₀ i₀ ∈ fullSliceBSpan ctx) :
    False := by
  let W : Matter := (1 : QMat) ⊗ₖ U_B
  have hWl : Wᴴ * W = 1 := by
    simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUBl]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha, hb]
  have hWr : W * Wᴴ = 1 := by
    simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUBr]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha, hb]
  let Ω : Matter := Wᴴ * ctx.ω.matrix * W
  have hΩ_psd : Ω.PosSemidef := by
    have h := ctx.ω.positive.conjTranspose_mul_mul_same W
    simpa [Ω, Matrix.mul_assoc] using h
  have hDiag0 : ∀ a : Qubit, Ω (a, i₀) (a, i₀) = 0 := by
    intro a
    have hTr := ctx_operatorKernelSpan_trace_zero ctx (hProj (Matrix.single a a (1 : ℂ)))
    have hEq : (ctx.ω.matrix * (Matrix.single a a (1 : ℂ) ⊗ₖ eigenUnit U_B i₀ i₀)).trace =
        Ω (a, i₀) (a, i₀) := by
      have hFact : Matrix.single a a (1 : ℂ) ⊗ₖ eigenUnit U_B i₀ i₀ =
          W * (Matrix.single a a (1 : ℂ) ⊗ₖ Matrix.single i₀ i₀ (1 : ℂ)) * Wᴴ := by
        simp only [W, eigenUnit, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      have hTrRot : (ctx.ω.matrix * (Matrix.single a a (1 : ℂ) ⊗ₖ eigenUnit U_B i₀ i₀)).trace =
          (Ω * (Matrix.single a a (1 : ℂ) ⊗ₖ Matrix.single i₀ i₀ (1 : ℂ))).trace := by
        rw [hFact, ← Matrix.mul_assoc ctx.ω.matrix, Matrix.trace_mul_comm]
        simp only [Ω, Matrix.mul_assoc]
      rw [hTrRot]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single i₀]
            · simp [Matrix.kroneckerMap_apply]
            · intro b _ hbi; simp [Matrix.kroneckerMap_apply, Ne.symm hbi]
            · simp
          · intro a' _ ha'
            exact Finset.sum_eq_zero fun b _ => by
              simp [Matrix.kroneckerMap_apply, Matrix.single_apply, Ne.symm ha']
          · simp
        · intro b _ hbi
          exact Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ => by
            simp [Matrix.kroneckerMap_apply, Matrix.single_apply, Ne.symm hbi]
        · simp
      · intro a' _ ha'
        exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a'' _ =>
          Finset.sum_eq_zero fun b'' _ => by
            simp [Matrix.kroneckerMap_apply, Matrix.single_apply, Ne.symm ha']
      · simp
    rwa [hEq] at hTr
  have hOff0 : ∀ a₁ a₂ b₁ b₂ : Qubit, b₁ ≠ b₂ → Ω (a₁, b₁) (a₂, b₂) = 0 := by
    intro a₁ a₂ b₁ b₂ hne
    by_cases hb1 : b₁ = i₀
    · subst hb1
      exact posSemidef_entry_eq_zero_of_diag_zero hΩ_psd (hDiag0 a₁) (a₂, b₂)
    · have hb2 : b₂ = i₀ := by
        have h1 : b₁.val < 2 := b₁.isLt
        have h2 : b₂.val < 2 := b₂.isLt
        have h3 : i₀.val < 2 := i₀.isLt
        apply Fin.ext
        have hne' : b₁.val ≠ b₂.val := fun h => hne (Fin.ext h)
        have hb1' : b₁.val ≠ i₀.val := fun h => hb1 (Fin.ext h)
        omega
      subst hb2
      have hHerm := congrFun (congrFun hΩ_psd.1.eq (a₁, b₁)) (a₂, b₂)
      simp only [Matrix.conjTranspose_apply] at hHerm
      rw [← hHerm, posSemidef_entry_eq_zero_of_diag_zero hΩ_psd (hDiag0 a₂) (a₁, b₁), star_zero]
  have hΩ_comm : ((1 : QMat) ⊗ₖ Matrix.diagonal β) * Ω = Ω * ((1 : QMat) ⊗ₖ Matrix.diagonal β) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    have hL : (((1 : QMat) ⊗ₖ Matrix.diagonal β) * Ω) (a₁, b₁) (a₂, b₂) = β b₁ * Ω (a₁, b₁) (a₂, b₂) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single b₁]
        · simp [Matrix.kroneckerMap_apply]
        · intro b _ hb; simp [Matrix.kroneckerMap_apply, Ne.symm hb]
        · simp
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [Matrix.kroneckerMap_apply, Ne.symm ha]
      · simp
    have hR : (Ω * ((1 : QMat) ⊗ₖ Matrix.diagonal β)) (a₁, b₁) (a₂, b₂) = Ω (a₁, b₁) (a₂, b₂) * β b₂ := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a₂]
      · rw [Finset.sum_eq_single b₂]
        · simp [Matrix.kroneckerMap_apply]
        · intro b _ hb; simp [Matrix.kroneckerMap_apply, hb]
        · simp
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [Matrix.kroneckerMap_apply, ha]
      · simp
    rw [hL, hR]
    by_cases hbb : b₁ = b₂
    · subst hbb; ring
    · simp [hOff0 a₁ a₂ b₁ b₂ hbb]
  have hCommB : relativeClockB ctx ∈ siteBCommutant ctx.ω.matrix := by
    change ((1 : QMat) ⊗ₖ relativeClockB ctx) * ctx.ω.matrix =
      ctx.ω.matrix * ((1 : QMat) ⊗ₖ relativeClockB ctx)
    have hR : (1 : QMat) ⊗ₖ relativeClockB ctx = W * ((1 : QMat) ⊗ₖ Matrix.diagonal β) * Wᴴ := by
      have hRB : relativeClockB ctx = U_B * Matrix.diagonal β * U_Bᴴ := by
        calc relativeClockB ctx = (U_B * U_Bᴴ) * relativeClockB ctx * (U_B * U_Bᴴ) := by
                rw [hUBr, Matrix.one_mul, Matrix.mul_one]
          _ = U_B * (U_Bᴴ * relativeClockB ctx * U_B) * U_Bᴴ := by simp only [Matrix.mul_assoc]
          _ = U_B * Matrix.diagonal β * U_Bᴴ := by rw [hCB]
      rw [hRB]
      simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hω : ctx.ω.matrix = W * Ω * Wᴴ := by
      calc ctx.ω.matrix = (W * Wᴴ) * ctx.ω.matrix * (W * Wᴴ) := by rw [hWr, Matrix.one_mul, Matrix.mul_one]
        _ = W * Ω * Wᴴ := by simp only [Ω, Matrix.mul_assoc]
    rw [hR, hω]
    calc W * ((1 : QMat) ⊗ₖ Matrix.diagonal β) * Wᴴ * (W * Ω * Wᴴ)
        = W * ((1 : QMat) ⊗ₖ Matrix.diagonal β) * (Wᴴ * W) * Ω * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * (((1 : QMat) ⊗ₖ Matrix.diagonal β) * Ω) * Wᴴ := by
            rw [hWl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = W * (Ω * ((1 : QMat) ⊗ₖ Matrix.diagonal β)) * Wᴴ := by rw [hΩ_comm]
      _ = W * Ω * (Wᴴ * W) * ((1 : QMat) ⊗ₖ Matrix.diagonal β) * Wᴴ := by
            rw [hWl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = W * Ω * Wᴴ * (W * ((1 : QMat) ⊗ₖ Matrix.diagonal β) * Wᴴ) := by simp only [Matrix.mul_assoc]
  exact ctx_false_of_relativeClock_commutant_B ctx (relativeClockB ctx)
    (relativeClockB_nonscalar ctx) rfl hCommB

/-- **UNIVERSAL ALL-RANK RANK-1 CLOCK EIGENPROJECTOR EXCLUSION (`S12-AllRank-Rank1Proj-A`, Exact Site-A Mirror):** -/
theorem ctx_false_of_clock_rank1_proj_mem_fullSliceA
    (ctx : QuantumContext B)
    (U_A : QMat) (α : Qubit → ℂ)
    (hUAl : U_Aᴴ * U_A = 1) (hUAr : U_A * U_Aᴴ = 1)
    (hCA : U_Aᴴ * relativeClockA ctx * U_A = Matrix.diagonal α)
    (i₀ : Qubit) (hProj : eigenUnit U_A i₀ i₀ ∈ fullSliceASpan ctx) :
    False := by
  have hProjSw : eigenUnit U_A i₀ i₀ ∈ fullSliceBSpan ctx.swap := by
    rw [fullSliceBSpan_eq_fullSliceASpan_swap, qctx_swap_swap]
    exact hProj
  exact ctx_false_of_clock_rank1_proj_mem_fullSliceB ctx.swap U_A α hUAl hUAr hCA i₀ hProjSw

/-- **UNIVERSAL ALL-RANK CLOCK CONJUGATION-DIFFERENCE EXCLUSION (`S12-AllRank-ClockConjDiff-B`, ALL `r_op ∈ {1, 2, 3, 4}`!):** -/
theorem ctx_false_of_clock_conj_diff_subset_fullSliceB
    (ctx : QuantumContext B)
    (hDiff : ∀ M_B : QMat,
      M_B - relativeClockB ctx * M_B * (relativeClockB ctx)ᴴ ∈ fullSliceBSpan ctx) :
    False := by
  obtain ⟨U_B, β, hUBl, hUBr, hCB, hβ01⟩ := exists_relativeClockB_diag ctx
  have hCB_u : relativeClockB ctx * (relativeClockB ctx)ᴴ = 1 := by
    simp only [relativeClockB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ctx.LB 0), (ctx.hLB_unit 0).2, Matrix.one_mul, (ctx.hLB_unit 1).1]
  have hUnit0 := diag_unitary_norm_one hUBl hUBr hCB_u hCB 0
  have hConj := eigenUnit_conj_by_diag hUBl hUBr hCB 1 0
  have hMem := hDiff (eigenUnit U_B 1 0)
  rw [hConj] at hMem
  have hSub : eigenUnit U_B 1 0 - (β 1 * star (β 0)) • eigenUnit U_B 1 0 =
      (1 - β 1 * star (β 0)) • eigenUnit U_B 1 0 := by rw [sub_smul, one_smul]
  rw [hSub] at hMem
  have hNe : 1 - β 1 * star (β 0) ≠ 0 := by
    intro h0
    have hEq : β 1 * star (β 0) = 1 := (sub_eq_zero.mp h0).symm
    apply hβ01
    calc β 0 = 1 * β 0 := (one_mul _).symm
      _ = (β 1 * star (β 0)) * β 0 := by rw [hEq]
      _ = β 1 * (β 0 * star (β 0)) := by ring
      _ = β 1 := by rw [hUnit0, mul_one]
  have hIn : eigenUnit U_B 1 0 ∈ fullSliceBSpan ctx := by
    have hSc := (fullSliceBSpan ctx).smul_mem (1 - β 1 * star (β 0))⁻¹ hMem
    rwa [smul_smul, inv_mul_cancel₀ hNe, one_smul] at hSc
  exact ctx_false_of_eigenUnit_in_fullSliceBSpan ctx U_B β hUBl hUBr hCB hβ01 hIn

/-- **UNIVERSAL ALL-RANK CLOCK CONJUGATION-DIFFERENCE EXCLUSION (`S12-AllRank-ClockConjDiff-A`, Exact Site-A Mirror):** -/
theorem ctx_false_of_clock_conj_diff_subset_fullSliceA
    (ctx : QuantumContext B)
    (hDiff : ∀ M_A : QMat,
      M_A - relativeClockA ctx * M_A * (relativeClockA ctx)ᴴ ∈ fullSliceASpan ctx) :
    False := by
  refine ctx_false_of_clock_conj_diff_subset_fullSliceB ctx.swap fun M_A => ?_
  rw [fullSliceBSpan_eq_fullSliceASpan_swap, qctx_swap_swap]
  exact hDiff M_A

/-- **AUTOMATIC RIGHT-INVERTIBILITY FROM ANY SECOND ISOLATED COLUMN (`S12-AutoRightInv-A`, Eliminates Manual `hInvA`!):** -/
theorem mixed_isolated_col_rightInv_of_second_isolated_col_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteASubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x r : Label B} (hIsoR : ∀ q : Label B, q ≠ r → H r q = 0)
    (hxr : siteBlock g x r ≠ 0) :
    ∃ Ainv : QMat, (siteBlock g x r)ᴴ * Ainv = 1 := by
  obtain ⟨w, W, hWl, _, hCol⟩ :=
    multiEdge_siteASubgroupSpan_eq_bot_isolated_colFactored ctx H hk hBot hg r hIsoR
  have hwx : w x ≠ 0 := fun h0 => hxr (by rw [hCol x, h0, zero_smul])
  refine ⟨(star (w x))⁻¹ • W, ?_⟩
  rw [hCol x, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ (star_ne_zero.mpr hwx), one_smul, hWl]

/-- **AUTOMATIC RIGHT-INVERTIBILITY FROM ANY SECOND ISOLATED COLUMN (`S12-AutoRightInv-B`, Exact Site-B Mirror):** -/
theorem mixed_isolated_col_rightInv_of_second_isolated_col_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteBSubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {x r : Label B} (hIsoR : ∀ q : Label B, q ≠ r → H r q = 0)
    (hxr : siteBlock g x r ≠ 0) :
    ∃ Binv : QMat, (siteBlock g x r)ᴴ * Binv = 1 := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact mixed_isolated_col_rightInv_of_second_isolated_col_A ctx.swap H hkSw hBot
    ((localLiftA_mem_G_swap_iff ctx g).mpr hg) hIsoR hxr

/-- **ALL-RANK NON-RESONANT MIXED-ISOLATED-COLUMN CLOSURE (`S12-AllRank-NonRes-MixedIso-A`, ALL `r_op ∈ {1, 2, 3, 4}`!):**
Upgrades Module #177's non-resonant mixed-isolated-column obstruction from `r_op = 4` ONLY to **EVERY
`r_op ∈ {1, 2, 3, 4}` (including `r_op = 1` product states, `r_op = 2`, and `r_op = 3`!)** by injecting
`eigenUnit U_B 1 0` directly into `fullSliceBSpan ctx` and firing `ctx_false_of_eigenUnit_in_fullSliceBSpan`! -/
theorem mixed_isolated_col_false_of_nonresonant_clocks_any_rank_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1)
    (k₀ : Label B) (hIsoIn : ∀ r : Label B, r ≠ k₀ → H r k₀ = 0)
    (u : Label B → ℂ) (U : QMat) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hux : u x ≠ 0) (huy : u y ≠ 0)
    (hColX : siteBlock g x k₀ = u x • U) (hColY : siteBlock g y k₀ = u y • U)
    (hSupp : ∀ p : Label B, p ≠ x → p ≠ y → siteBlock g p k₀ = 0)
    {r : Label B} (hrk : r ≠ k₀)
    (hInvA : ∃ Ainv : QMat, (siteBlock g x r)ᴴ * Ainv = 1)
    (U_A U_B : QMat) (α β : Qubit → ℂ)
    (hUAl : U_Aᴴ * U_A = 1) (hUAr : U_A * U_Aᴴ = 1)
    (hUBl : U_Bᴴ * U_B = 1) (hUBr : U_B * U_Bᴴ = 1)
    (hCA : U_Aᴴ * relativeClockA ctx * U_A = Matrix.diagonal α)
    (hCB : U_Bᴴ * relativeClockB ctx * U_B = Matrix.diagonal β)
    (hNonRes1 : α 0 * star (α 1) ≠ β 0 * star (β 1))
    (hNonRes2 : α 0 * star (α 1) ≠ β 1 * star (β 0)) :
    False := by
  let A : QMat := (siteBlock g x r)ᴴ
  obtain ⟨Ainv, hAinv⟩ := hInvA
  have hOpMem := mixed_isolated_col_D_diff_mem_opKer_A ctx H hk hg hx hy k₀ hIsoIn u U hUr hux huy
    hColX hColY hSupp hrk
  have hCA_u : relativeClockA ctx * (relativeClockA ctx)ᴴ = 1 := by
    simp only [relativeClockA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ctx.LA 0), (ctx.hLA_unit 0).2, Matrix.one_mul, (ctx.hLA_unit 1).1]
  have hCB_u : relativeClockB ctx * (relativeClockB ctx)ᴴ = 1 := by
    simp only [relativeClockB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ctx.LB 0), (ctx.hLB_unit 0).2, Matrix.one_mul, (ctx.hLB_unit 1).1]
  have hUnitA := diag_unitary_norm_one hUAl hUAr hCA_u hCA
  have hUnitB := diag_unitary_norm_one hUBl hUBr hCB_u hCB
  have hβ01 : β 0 ≠ β 1 := by
    intro hEq
    apply ctx.hTO_not_prop.2 (β 0)
    have hRB : relativeClockB ctx = β 0 • (1 : QMat) := by
      have hD : Matrix.diagonal β = β 0 • (1 : QMat) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [hEq]
      calc relativeClockB ctx = (U_B * U_Bᴴ) * relativeClockB ctx * (U_B * U_Bᴴ) := by
              rw [hUBr, Matrix.one_mul, Matrix.mul_one]
        _ = U_B * (U_Bᴴ * relativeClockB ctx * U_B) * U_Bᴴ := by simp only [Matrix.mul_assoc]
        _ = U_B * (β 0 • (1 : QMat)) * U_Bᴴ := by rw [hCB, hD]
        _ = β 0 • (1 : QMat) := by rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUBr]
    calc ctx.LB 0 = ctx.LB 1 * relativeClockB ctx := by
            simp only [relativeClockB, ← Matrix.mul_assoc, (ctx.hLB_unit 1).2, Matrix.one_mul]
      _ = β 0 • ctx.LB 1 := by rw [hRB, Matrix.mul_smul, Matrix.mul_one]
  have hZetaNe1 : β 1 * star (β 0) ≠ 1 := by
    intro hEq
    apply hβ01
    calc β 0 = 1 * β 0 := (one_mul _).symm
      _ = (β 1 * star (β 0)) * β 0 := by rw [hEq]
      _ = β 1 * (β 0 * star (β 0)) := by ring
      _ = β 1 := by rw [hUnitB 0, mul_one]
  have hNonZero : ∀ i j : Qubit, 1 - (α i * star (α j)) * (β 1 * star (β 0)) ≠ 0 := by
    intro i j h0
    have hEq : (α i * star (α j)) * (β 1 * star (β 0)) = 1 := (sub_eq_zero.mp h0).symm
    fin_cases i <;> fin_cases j
    · change (α 0 * star (α 0)) * (β 1 * star (β 0)) = 1 at hEq
      rw [hUnitA 0, one_mul] at hEq; exact hZetaNe1 hEq
    · change (α 0 * star (α 1)) * (β 1 * star (β 0)) = 1 at hEq
      apply hNonRes1
      calc α 0 * star (α 1) = (α 0 * star (α 1)) * ((β 1 * star (β 0)) * (β 0 * star (β 1))) := by
              have hP : (β 1 * star (β 0)) * (β 0 * star (β 1)) = 1 := by
                calc (β 1 * star (β 0)) * (β 0 * star (β 1))
                    = (β 1 * star (β 1)) * (β 0 * star (β 0)) := by ring
                  _ = 1 := by rw [hUnitB 1, hUnitB 0, mul_one]
              rw [hP, mul_one]
        _ = ((α 0 * star (α 1)) * (β 1 * star (β 0))) * (β 0 * star (β 1)) := by ring
        _ = β 0 * star (β 1) := by rw [hEq, one_mul]
    · change (α 1 * star (α 0)) * (β 1 * star (β 0)) = 1 at hEq
      apply hNonRes2
      have hStar := congrArg star hEq
      simp only [star_mul', star_star, star_one] at hStar
      have hStar' : (β 0 * star (β 1)) * (α 0 * star (α 1)) = 1 := by linear_combination hStar
      calc α 0 * star (α 1) = (α 0 * star (α 1)) * ((β 0 * star (β 1)) * (β 1 * star (β 0))) := by
              have hP : (β 0 * star (β 1)) * (β 1 * star (β 0)) = 1 := by
                calc (β 0 * star (β 1)) * (β 1 * star (β 0))
                    = (β 0 * star (β 0)) * (β 1 * star (β 1)) := by ring
                  _ = 1 := by rw [hUnitB 0, hUnitB 1, mul_one]
              rw [hP, mul_one]
        _ = ((β 0 * star (β 1)) * (α 0 * star (α 1))) * (β 1 * star (β 0)) := by ring
        _ = β 1 * star (β 0) := by rw [hStar', one_mul]
    · change (α 1 * star (α 1)) * (β 1 * star (β 0)) = 1 at hEq
      rw [hUnitA 1, one_mul] at hEq; exact hZetaNe1 hEq
  have hBasisMem : ∀ i j : Qubit,
      (A * eigenUnit U_A i j * U) ⊗ₖ eigenUnit U_B 1 0 ∈ operatorKernelSpan ctx := by
    intro i j
    have hM := hOpMem (eigenUnit U_A i j) (eigenUnit U_B 1 0)
    rw [eigenUnit_conj_by_diag hUAl hUAr hCA i j, eigenUnit_conj_by_diag hUBl hUBr hCB 1 0,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul] at hM
    have hSub : (A * eigenUnit U_A i j * U) ⊗ₖ eigenUnit U_B 1 0 -
        ((α i * star (α j)) * (β 1 * star (β 0))) •
          ((A * eigenUnit U_A i j * U) ⊗ₖ eigenUnit U_B 1 0) =
        (1 - (α i * star (α j)) * (β 1 * star (β 0))) •
          ((A * eigenUnit U_A i j * U) ⊗ₖ eigenUnit U_B 1 0) := by rw [sub_smul, one_smul]
    rw [hSub] at hM
    have hSc := (operatorKernelSpan ctx).smul_mem (1 - (α i * star (α j)) * (β 1 * star (β 0)))⁻¹ hM
    rwa [smul_smul, inv_mul_cancel₀ (hNonZero i j), one_smul] at hSc
  have hInSliceB : eigenUnit U_B 1 0 ∈ fullSliceBSpan ctx := by
    intro E
    let M : QMat := Ainv * E * Uᴴ
    have hEeq : E = ∑ i : Qubit, ∑ j : Qubit,
        ((U_Aᴴ * M * U_A) i j) • (A * eigenUnit U_A i j * U) := by
      have hAMU : A * M * U = E := by
        simp only [A, M, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (siteBlock g x r)ᴴ Ainv, hAinv, Matrix.one_mul, hUl, Matrix.mul_one]
      calc E = A * M * U := hAMU.symm
        _ = A * (∑ i : Qubit, ∑ j : Qubit, ((U_Aᴴ * M * U_A) i j) • eigenUnit U_A i j) * U := by
              rw [← qmat_expand_eigenUnit hUAr M]
        _ = ∑ i : Qubit, ∑ j : Qubit, ((U_Aᴴ * M * U_A) i j) • (A * eigenUnit U_A i j * U) := by
              simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hKron : E ⊗ₖ eigenUnit U_B 1 0 = ∑ i : Qubit, ∑ j : Qubit,
        ((U_Aᴴ * M * U_A) i j) • ((A * eigenUnit U_A i j * U) ⊗ₖ eigenUnit U_B 1 0) := by
      rw [hEeq]
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hKron]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      (operatorKernelSpan ctx).smul_mem _ (hBasisMem i j)
  exact ctx_false_of_eigenUnit_in_fullSliceBSpan ctx U_B β hUBl hUBr hCB hβ01 hInSliceB

/-- **ALL-RANK NON-RESONANT MIXED-ISOLATED-COLUMN CLOSURE (`S12-AllRank-NonRes-MixedIso-B`, Exact Site-B Mirror):** -/
theorem mixed_isolated_col_false_of_nonresonant_clocks_any_rank_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1)
    (k₀ : Label B) (hIsoIn : ∀ r : Label B, r ≠ k₀ → H r k₀ = 0)
    (u : Label B → ℂ) (U : QMat) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hux : u x ≠ 0) (huy : u y ≠ 0)
    (hColX : siteBlock g x k₀ = u x • U) (hColY : siteBlock g y k₀ = u y • U)
    (hSupp : ∀ p : Label B, p ≠ x → p ≠ y → siteBlock g p k₀ = 0)
    {r : Label B} (hrk : r ≠ k₀)
    (hInvB : ∃ Binv : QMat, (siteBlock g x r)ᴴ * Binv = 1)
    (U_A U_B : QMat) (α β : Qubit → ℂ)
    (hUAl : U_Aᴴ * U_A = 1) (hUAr : U_A * U_Aᴴ = 1)
    (hUBl : U_Bᴴ * U_B = 1) (hUBr : U_B * U_Bᴴ = 1)
    (hCA : U_Aᴴ * relativeClockA ctx * U_A = Matrix.diagonal α)
    (hCB : U_Bᴴ * relativeClockB ctx * U_B = Matrix.diagonal β)
    (hNonRes1 : α 0 * star (α 1) ≠ β 0 * star (β 1))
    (hNonRes2 : α 0 * star (α 1) ≠ β 1 * star (β 0)) :
    False := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  have hNR1 : β 0 * star (β 1) ≠ α 0 * star (α 1) := Ne.symm hNonRes1
  have hNR2 : β 0 * star (β 1) ≠ α 1 * star (α 0) := by
    intro hEq
    apply hNonRes2
    have hStar := congrArg star hEq
    simpa [mul_comm] using hStar.symm
  exact mixed_isolated_col_false_of_nonresonant_clocks_any_rank_A ctx.swap H hkSw
    ((localLiftA_mem_G_swap_iff ctx g).mpr hg) hx hy k₀ hIsoIn u U hUl hUr hux huy
    hColX hColY hSupp hrk hInvB U_B U_A β α hUBl hUBr hUAl hUAr hCB hCA hNR1 hNR2

end AllRankSameRayAndNonResonant

/-! ## Section 2: Literal `hLA_sim`/`hLB_sim` Commuting-Clock Structure & Unified ALL-Clock `r_op = 3` Closures -/

section CommutingClockSimAndAllClockR3

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **LITERAL `hLA_sim` COMMUTING-CLOCK EIGENVALUE SWAP (`S12-CommClock-SwapEigs-A`):**
For ANY commuting clocks (`ctx.LA 0 * ctx.LA 1 = ctx.LA 1 * ctx.LA 0`) diagonalized by `U`
(`Uᴴ * ctx.LA 0 * U = diagonal λ`), literal `ctx.hLA_sim` + `ctx.hTO_not_prop` force:
1. `Uᴴ * ctx.LA 1 * U = diagonal (fun i => if i = 0 then λ 1 else λ 0)` (exact eigenvalue swap!),
2. `Uᴴ * relativeClockA ctx * U = diagonal (fun i => if i = 0 then λ 0 * star (λ 1) else λ 1 * star (λ 0))`,
3. `μ := λ 0 * star (λ 1)` satisfies `μ ≠ 1 ∧ μ ≠ -1 ∧ μ ≠ star μ`! -/
theorem commuting_clock_swap_eigenvalues_A
    (ctx : QuantumContext B)
    (U : QMat) (lam : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LA 0 * U = Matrix.diagonal lam)
    (hComm : ctx.LA 0 * ctx.LA 1 = ctx.LA 1 * ctx.LA 0) :
    Uᴴ * ctx.LA 1 * U = Matrix.diagonal (fun i : Qubit => if i = 0 then lam 1 else lam 0) ∧
    Uᴴ * relativeClockA ctx * U = Matrix.diagonal
      (fun i : Qubit => if i = 0 then lam 0 * star (lam 1) else lam 1 * star (lam 0)) ∧
    lam 0 * star (lam 1) ≠ 1 ∧
    lam 0 * star (lam 1) ≠ -1 ∧
    lam 0 * star (lam 1) ≠ star (lam 0 * star (lam 1)) := by
  obtain ⟨UA, hUAl, hUAr, hSim⟩ := ctx.hLA_sim
  have hUnit0 := diag_unitary_norm_one hUl hUr (ctx.hLA_unit 0).2 hD0
  -- Step 1: `lam 0 ≠ lam 1` (else `LA 0` is scalar and `LA 1 = UA LA 0 UAᴴ = LA 0`).
  have hLamNe : lam 0 ≠ lam 1 := by
    intro hEq
    apply ctx.hTO_not_prop.1 1
    have hLA0sc : ctx.LA 0 = lam 0 • (1 : QMat) := by
      have hD : Matrix.diagonal lam = lam 0 • (1 : QMat) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [hEq]
      calc ctx.LA 0 = (U * Uᴴ) * ctx.LA 0 * (U * Uᴴ) := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᴴ * ctx.LA 0 * U) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (lam 0 • (1 : QMat)) * Uᴴ := by rw [hD0, hD]
        _ = lam 0 • (1 : QMat) := by rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUr]
    rw [one_smul, hSim, hLA0sc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUAr]
  -- Step 2: `D1 := Uᴴ * LA 1 * U` commutes with `diagonal lam`, hence is diagonal!
  let D1 : QMat := Uᴴ * ctx.LA 1 * U
  have hD1Comm : Matrix.diagonal lam * D1 = D1 * Matrix.diagonal lam := by
    rw [← hD0]
    calc Uᴴ * ctx.LA 0 * U * (Uᴴ * ctx.LA 1 * U)
        = Uᴴ * (ctx.LA 0 * ctx.LA 1) * U := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul]
      _ = Uᴴ * (ctx.LA 1 * ctx.LA 0) * U := by rw [hComm]
      _ = Uᴴ * ctx.LA 1 * U * (Uᴴ * ctx.LA 0 * U) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul]
  have hD1_01 : D1 0 1 = 0 := by
    have hE := congrFun (congrFun hD1Comm 0) 1
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, ↓reduceIte, zero_ne_one,
      zero_mul, mul_zero, add_zero, zero_add] at hE
    have hDiff : (lam 0 - lam 1) * D1 0 1 = 0 := by linear_combination hE
    exact (mul_eq_zero.mp hDiff).resolve_left (sub_ne_zero.mpr hLamNe)
  have hD1_10 : D1 1 0 = 0 := by
    have hE := congrFun (congrFun hD1Comm 1) 0
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, ↓reduceIte, one_ne_zero,
      zero_mul, mul_zero, add_zero, zero_add] at hE
    have hDiff : (lam 1 - lam 0) * D1 1 0 = 0 := by linear_combination hE
    exact (mul_eq_zero.mp hDiff).resolve_left (sub_ne_zero.mpr (Ne.symm hLamNe))
  -- Step 3: Trace and determinant equality from `hSim` force `(D1 0 0, D1 1 1) = (lam 1, lam 0)`.
  have hTrEq : D1 0 0 + D1 1 1 = lam 0 + lam 1 := by
    have h1 : D1.trace = (Uᴴ * ctx.LA 0 * U).trace := by
      calc D1.trace = (Uᴴ * (ctx.LA 1 * U)).trace := by simp only [D1, Matrix.mul_assoc]
        _ = (ctx.LA 1 * (U * Uᴴ)).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
        _ = (ctx.LA 1).trace := by rw [hUr, Matrix.mul_one]
        _ = (UA * (ctx.LA 0 * UAᴴ)).trace := by rw [hSim, Matrix.mul_assoc]
        _ = (ctx.LA 0 * (UAᴴ * UA)).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
        _ = (ctx.LA 0).trace := by rw [hUAl, Matrix.mul_one]
        _ = (ctx.LA 0 * (U * Uᴴ)).trace := by rw [hUr, Matrix.mul_one]
        _ = (Uᴴ * (ctx.LA 0 * U)).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = (Uᴴ * ctx.LA 0 * U).trace := by simp only [Matrix.mul_assoc]
    rw [hD0] at h1
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using h1
  have hDetEq : D1 0 0 * D1 1 1 = lam 0 * lam 1 := by
    have hD1det : D1.det = D1 0 0 * D1 1 1 := by
      rw [Matrix.det_fin_two, hD1_01, hD1_10]; ring
    have hD0det : (Matrix.diagonal lam).det = lam 0 * lam 1 := by simp
    have hUdet : Uᴴ.det * U.det = 1 := by
      rw [← Matrix.det_mul, hUl, Matrix.det_one]
    have hUAdet : UA.det * UAᴴ.det = 1 := by
      rw [← Matrix.det_mul, hUAr, Matrix.det_one]
    calc D1 0 0 * D1 1 1 = D1.det := hD1det.symm
      _ = Uᴴ.det * (ctx.LA 1).det * U.det := by simp only [D1, Matrix.det_mul]
      _ = (Uᴴ.det * U.det) * (UA.det * (ctx.LA 0).det * UAᴴ.det) := by
            rw [hSim, Matrix.det_mul, Matrix.det_mul]; ring
      _ = (Uᴴ.det * U.det) * ((UA.det * UAᴴ.det) * (ctx.LA 0).det) := by ring
      _ = (Uᴴ.det * U.det) * (ctx.LA 0).det := by rw [hUAdet, one_mul]
      _ = (Uᴴ * ctx.LA 0 * U).det := by simp only [Matrix.det_mul]; ring
      _ = lam 0 * lam 1 := by rw [hD0, hD0det]
  have hSwap : D1 0 0 = lam 1 ∧ D1 1 1 = lam 0 := by
    have hProd : (D1 0 0 - lam 0) * (D1 0 0 - lam 1) = 0 := by
      linear_combination D1 0 0 * hTrEq - hDetEq
    rcases mul_eq_zero.mp hProd with h0 | h1
    · exfalso
      have hd0 : D1 0 0 = lam 0 := sub_eq_zero.mp h0
      have hd1 : D1 1 1 = lam 1 := by linear_combination hTrEq - hd0
      have hD1eq : D1 = Matrix.diagonal lam := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [hd0, hd1, hD1_01, hD1_10]
      apply ctx.hTO_not_prop.1 1
      rw [one_smul]
      calc ctx.LA 0 = (U * Uᴴ) * ctx.LA 0 * (U * Uᴴ) := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᴴ * ctx.LA 0 * U) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * D1 * Uᴴ := by rw [hD0, hD1eq]
        _ = (U * Uᴴ) * ctx.LA 1 * (U * Uᴴ) := by simp only [D1, Matrix.mul_assoc]
        _ = ctx.LA 1 := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
    · have hd0 : D1 0 0 = lam 1 := sub_eq_zero.mp h1
      exact ⟨hd0, by linear_combination hTrEq - hd0⟩
  have hD1diag : Uᴴ * ctx.LA 1 * U = Matrix.diagonal (fun i : Qubit => if i = 0 then lam 1 else lam 0) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [D1, hSwap.1, hSwap.2, hD1_01, hD1_10]
  have hRelDiag : Uᴴ * relativeClockA ctx * U = Matrix.diagonal
      (fun i : Qubit => if i = 0 then lam 0 * star (lam 1) else lam 1 * star (lam 0)) := by
    have hEq : Uᴴ * relativeClockA ctx * U = (Uᴴ * ctx.LA 1 * U)ᴴ * (Uᴴ * ctx.LA 0 * U) := by
      simp only [relativeClockA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul]
    rw [hEq, hD1diag, hD0]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]
  have hMuNe1 : lam 0 * star (lam 1) ≠ 1 := by
    intro hEq
    apply hLamNe
    calc lam 0 = lam 0 * (lam 1 * star (lam 1)) := by rw [hUnit0 1, mul_one]
      _ = (lam 0 * star (lam 1)) * lam 1 := by ring
      _ = lam 1 := by rw [hEq, one_mul]
  have hMuNeNeg1 : lam 0 * star (lam 1) ≠ -1 := by
    intro hEq
    have hNeg : lam 0 = -lam 1 := by
      calc lam 0 = lam 0 * (lam 1 * star (lam 1)) := by rw [hUnit0 1, mul_one]
        _ = (lam 0 * star (lam 1)) * lam 1 := by ring
        _ = -lam 1 := by rw [hEq, neg_one_mul]
    apply ctx.hTO_not_prop.1 (-1)
    have hDeq : Uᴴ * ctx.LA 0 * U = (-1 : ℂ) • (Uᴴ * ctx.LA 1 * U) := by
      rw [hD0, hD1diag]
      ext a b; fin_cases a <;> fin_cases b <;> simp [hNeg]
    calc ctx.LA 0 = (U * Uᴴ) * ctx.LA 0 * (U * Uᴴ) := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * ctx.LA 0 * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = (-1 : ℂ) • (U * (Uᴴ * ctx.LA 1 * U) * Uᴴ) := by
            rw [hDeq, Matrix.mul_smul, Matrix.smul_mul]
      _ = (-1 : ℂ) • ((U * Uᴴ) * ctx.LA 1 * (U * Uᴴ)) := by simp only [Matrix.mul_assoc]
      _ = (-1 : ℂ) • ctx.LA 1 := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
  have hMuNeStar : lam 0 * star (lam 1) ≠ star (lam 0 * star (lam 1)) := by
    intro hEq
    have hSq : (lam 0 * star (lam 1)) * (lam 0 * star (lam 1)) = 1 := by
      calc (lam 0 * star (lam 1)) * (lam 0 * star (lam 1))
          = (lam 0 * star (lam 1)) * star (lam 0 * star (lam 1)) := by
              conv_lhs => rhs; rw [hEq]
        _ = (lam 0 * star (lam 0)) * (lam 1 * star (lam 1)) := by
              simp only [star_mul', star_star]; ring
        _ = 1 := by rw [hUnit0 0, hUnit0 1, mul_one]
    have hFac : (lam 0 * star (lam 1) - 1) * (lam 0 * star (lam 1) + 1) = 0 := by
      linear_combination hSq
    rcases mul_eq_zero.mp hFac with h1 | h2
    · exact hMuNe1 (sub_eq_zero.mp h1)
    · exact hMuNeNeg1 (eq_neg_of_add_eq_zero_left h2)
  exact ⟨hD1diag, hRelDiag, hMuNe1, hMuNeNeg1, hMuNeStar⟩

/-- **LITERAL `hLB_sim` COMMUTING-CLOCK EIGENVALUE SWAP (`S12-CommClock-SwapEigs-B`, Exact Site-B Mirror):** -/
theorem commuting_clock_swap_eigenvalues_B
    (ctx : QuantumContext B)
    (U : QMat) (lam : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LB 0 * U = Matrix.diagonal lam)
    (hComm : ctx.LB 0 * ctx.LB 1 = ctx.LB 1 * ctx.LB 0) :
    Uᴴ * ctx.LB 1 * U = Matrix.diagonal (fun i : Qubit => if i = 0 then lam 1 else lam 0) ∧
    Uᴴ * relativeClockB ctx * U = Matrix.diagonal
      (fun i : Qubit => if i = 0 then lam 0 * star (lam 1) else lam 1 * star (lam 0)) ∧
    lam 0 * star (lam 1) ≠ 1 ∧
    lam 0 * star (lam 1) ≠ -1 ∧
    lam 0 * star (lam 1) ≠ star (lam 0 * star (lam 1)) :=
  commuting_clock_swap_eigenvalues_A ctx.swap U lam hUl hUr hD0 hComm

/-- **COMMUTING `hLA_sim`-VALID CLOCK `r_op = 3` CLOSURE (`S12-R3-CommClock-A`):**
Completes Module #177's non-commuting `r_op = 3` theorem to **COMMUTING `hLA_sim`-valid clocks**!
From any same-order-0 missing-edge slice witness and any cross-order `(0, 1)` missing-edge slice
witness on site A:
1. `commuting_clock_swap_eigenvalues_A` forces `(LA 1)ᴴ M (LA 0)` to have pairwise distinct
   eigenvalues `{μ, star μ, 1}` on `{F_{00}, F_{11}, span{F_{01}, F_{10}}}`!
2. Rank-1 projectors `F_{00}, F_{11}` are killed for ALL `r_op` by `ctx_false_of_clock_rank1_proj_mem_fullSliceA`!
3. Single off-diagonal `F_{01}` or `F_{10}` is killed for ALL `r_op` by `ctx_false_of_eigenUnit_in_fullSliceASpan`!
4. Any combination `m_{01} F_{01} + m_{10} F_{10}` with BOTH `m_{01} ≠ 0, m_{10} ≠ 0` is split by
   `(LA 0)ᴴ M (LA 0) = star μ • m_{01} F_{01} + μ • m_{10} F_{10}` (`star μ ≠ μ`!), yielding two
   linearly independent elements of `fullSliceASpan ctx` (contradicting `r_op = 3`)! -/
theorem commuting_clock_r3_false_of_same_and_cross_missing_edges_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hR3 : operatorSchmidtRank ctx = 3)
    (U : QMat) (lam : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LA 0 * U = Matrix.diagonal lam)
    (hComm : ctx.LA 0 * ctx.LA 1 = ctx.LA 1 * ctx.LA 0)
    {g₁ g₂ : SiteGate B} (hg₁ : localLiftA g₁ ∈ ctx.G) (hg₂ : localLiftA g₂ ∈ ctx.G)
    {i₁ j₁ i₂ j₂ : Label B}
    (h1ne : i₁ ≠ j₁) (h1miss : H j₁ i₁ = 0) (hi1 : i₁.1 = 0) (hj1 : j₁.1 = 0)
    (h2ne : i₂ ≠ j₂) (h2miss : H j₂ i₂ = 0) (hi2 : i₂.1 = 0) (hj2 : j₂.1 = 1)
    {Z₁ Z₂ : QMat} (hEnt1 : pairKraus g₁ j₁ i₁ Z₁ ≠ 0) (hEnt2 : pairKraus g₂ j₂ i₂ Z₂ ≠ 0) :
    False := by
  obtain ⟨hD1, hRelDiag, hMuNe1, hMuNeNeg1, hMuNeStar⟩ :=
    commuting_clock_swap_eigenvalues_A ctx U lam hUl hUr hD0 hComm
  let μ : ℂ := lam 0 * star (lam 1)
  let M₀ : QMat := pairKraus g₁ j₁ i₁ Z₁
  let M₂ : QMat := pairKraus g₂ j₂ i₂ Z₂
  have h1 := pairKraus_clock_conj_mem_fullSliceA ctx H hk hg₁ h1ne h1miss Z₁
  have h2 := pairKraus_clock_conj_mem_fullSliceA ctx H hk hg₂ h2ne h2miss Z₂
  have hM0_in : M₀ ∈ fullSliceASpan ctx := h1.1
  have hM0_same : (ctx.LA 0)ᴴ * M₀ * ctx.LA 0 ∈ fullSliceASpan ctx := by
    have h := h1.2; rwa [hi1, hj1] at h
  have hM2_in : M₂ ∈ fullSliceASpan ctx := h2.1
  have hM2_cross : (ctx.LA 1)ᴴ * M₂ * ctx.LA 0 ∈ fullSliceASpan ctx := by
    have h := h2.2; rwa [hi2, hj2] at h
  -- At `r_op = 3`, `finrank(fullSliceASpan ctx) ≤ 1`, so `fullSliceASpan ctx = ℂ • M₀`!
  have hLe1 : Module.finrank ℂ (fullSliceASpan ctx) ≤ 1 := by
    have h := fullSliceASpan_finrank_add_opSchmidtRank_le_four ctx
    rw [hR3] at h; omega
  have hSpanEq : Submodule.span ℂ ({M₀} : Set QMat) = fullSliceASpan ctx := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM0_in)
    · have hDim1 : Module.finrank ℂ (Submodule.span ℂ ({M₀} : Set QMat)) = 1 :=
        finrank_span_singleton hEnt1
      have hGe : 1 ≤ Module.finrank ℂ (fullSliceASpan ctx) := by
        rw [← hDim1]
        exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM0_in))
      exact hDim1.trans (le_antisymm hLe1 hGe).symm
  -- Align `M₂ = c₂ • M₀` (`c₂ ≠ 0`), so BOTH `(LA 0)ᴴ M₀ LA 0` and `(LA 1)ᴴ M₀ LA 0` are scalar multiples of `M₀`!
  obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp (hSpanEq.symm ▸ hM2_in)
  have hc2_ne : c₂ ≠ 0 := fun h0 => hEnt2 (by change M₂ = 0; rw [← hc₂, h0, zero_smul])
  have hM0_cross : (ctx.LA 1)ᴴ * M₀ * ctx.LA 0 ∈ fullSliceASpan ctx := by
    have hEq : (ctx.LA 1)ᴴ * M₂ * ctx.LA 0 = c₂ • ((ctx.LA 1)ᴴ * M₀ * ctx.LA 0) := by
      rw [← hc₂, Matrix.mul_smul, Matrix.smul_mul]
    rw [hEq] at hM2_cross
    have hSc := (fullSliceASpan ctx).smul_mem c₂⁻¹ hM2_cross
    rwa [smul_smul, inv_mul_cancel₀ hc2_ne, one_smul] at hSc
  obtain ⟨α_s, hαs⟩ := Submodule.mem_span_singleton.mp (hSpanEq.symm ▸ hM0_same)
  obtain ⟨α_c, hαc⟩ := Submodule.mem_span_singleton.mp (hSpanEq.symm ▸ hM0_cross)
  -- Express `N := Uᴴ * M₀ * U` in the `U`-basis!
  let N : QMat := Uᴴ * M₀ * U
  have hN_ne : N ≠ 0 := by
    intro h0; apply hEnt1
    change M₀ = 0
    calc M₀ = (U * Uᴴ) * M₀ * (U * Uᴴ) := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
      _ = U * N * Uᴴ := by simp only [N, Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have hUnit0 := diag_unitary_norm_one hUl hUr (ctx.hLA_unit 0).2 hD0
  have hD0_conj : (Matrix.diagonal lam)ᴴ * N * Matrix.diagonal lam = α_s • N := by
    have hEq : (Matrix.diagonal lam)ᴴ * N * Matrix.diagonal lam =
        Uᴴ * ((ctx.LA 0)ᴴ * M₀ * ctx.LA 0) * U := by
      rw [← hD0]
      simp only [N, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul, ← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul]
    rw [hEq, ← hαs, Matrix.mul_smul, Matrix.smul_mul]
  have hD1_conj : (Matrix.diagonal (fun i : Qubit => if i = 0 then lam 1 else lam 0))ᴴ * N *
      Matrix.diagonal lam = α_c • N := by
    have hEq : (Matrix.diagonal (fun i : Qubit => if i = 0 then lam 1 else lam 0))ᴴ * N *
        Matrix.diagonal lam = Uᴴ * ((ctx.LA 1)ᴴ * M₀ * ctx.LA 0) * U := by
      rw [← hD1, ← hD0]
      simp only [N, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul, ← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul]
    rw [hEq, ← hαc, Matrix.mul_smul, Matrix.smul_mul]
  -- Extract entrywise eigenvalue equations from `hD0_conj` and `hD1_conj` via one clean diagonal-conjugation helper!
  have hDiagMul : ∀ (d₁ d₂ : Qubit → ℂ) (a b : Qubit),
      ((Matrix.diagonal d₁)ᴴ * N * Matrix.diagonal d₂) a b = star (d₁ a) * N a b * d₂ b := by
    intro d₁ d₂ a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hka; simp [hka]
      · simp
    · intro k _ hkb; simp [hkb]
    · simp
  have hS_00 : N 0 0 = α_s * N 0 0 := by
    have hE := congrFun (congrFun hD0_conj 0) 0
    rw [hDiagMul, Matrix.smul_apply, smul_eq_mul] at hE
    have hU0 : star (lam 0) * lam 0 = 1 := by rw [mul_comm]; exact hUnit0 0
    calc N 0 0 = (star (lam 0) * lam 0) * N 0 0 := by rw [hU0, one_mul]
      _ = α_s * N 0 0 := by linear_combination hE
  have hS_11 : N 1 1 = α_s * N 1 1 := by
    have hE := congrFun (congrFun hD0_conj 1) 1
    rw [hDiagMul, Matrix.smul_apply, smul_eq_mul] at hE
    have hU1 : star (lam 1) * lam 1 = 1 := by rw [mul_comm]; exact hUnit0 1
    calc N 1 1 = (star (lam 1) * lam 1) * N 1 1 := by rw [hU1, one_mul]
      _ = α_s * N 1 1 := by linear_combination hE
  have hS_01 : star μ * N 0 1 = α_s * N 0 1 := by
    have hE := congrFun (congrFun hD0_conj 0) 1
    rw [hDiagMul, Matrix.smul_apply, smul_eq_mul] at hE
    have hStarMu : star μ = star (lam 0) * lam 1 := by simp [μ, star_mul', mul_comm]
    rw [hStarMu]; linear_combination hE
  have hS_10 : μ * N 1 0 = α_s * N 1 0 := by
    have hE := congrFun (congrFun hD0_conj 1) 0
    rw [hDiagMul, Matrix.smul_apply, smul_eq_mul] at hE
    dsimp only [μ]; linear_combination hE
  have hC_00 : μ * N 0 0 = α_c * N 0 0 := by
    have hE := congrFun (congrFun hD1_conj 0) 0
    rw [hDiagMul, Matrix.smul_apply, smul_eq_mul] at hE
    simp only [↓reduceIte] at hE
    dsimp only [μ]; linear_combination hE
  have hC_11 : star μ * N 1 1 = α_c * N 1 1 := by
    have hE := congrFun (congrFun hD1_conj 1) 1
    rw [hDiagMul, Matrix.smul_apply, smul_eq_mul] at hE
    simp only [one_ne_zero, ↓reduceIte] at hE
    have hStarMu : star μ = star (lam 0) * lam 1 := by simp [μ, star_mul', mul_comm]
    rw [hStarMu]; linear_combination hE
  have hC_01 : N 0 1 = α_c * N 0 1 := by
    have hE := congrFun (congrFun hD1_conj 0) 1
    rw [hDiagMul, Matrix.smul_apply, smul_eq_mul] at hE
    simp only [↓reduceIte] at hE
    have hU1 : star (lam 1) * lam 1 = 1 := by rw [mul_comm]; exact hUnit0 1
    calc N 0 1 = (star (lam 1) * lam 1) * N 0 1 := by rw [hU1, one_mul]
      _ = α_c * N 0 1 := by linear_combination hE
  have hC_10 : N 1 0 = α_c * N 1 0 := by
    have hE := congrFun (congrFun hD1_conj 1) 0
    rw [hDiagMul, Matrix.smul_apply, smul_eq_mul] at hE
    simp only [one_ne_zero, ↓reduceIte] at hE
    have hU0 : star (lam 0) * lam 0 = 1 := by rw [mul_comm]; exact hUnit0 0
    calc N 1 0 = (star (lam 0) * lam 0) * N 1 0 := by rw [hU0, one_mul]
      _ = α_c * N 1 0 := by linear_combination hE
  -- Every entry has a UNIQUE pair of eigenvalues `(α_s, α_c)` in `{(1, μ), (1, star μ), (star μ, 1), (μ, 1)}`!
  -- Thus `N` has AT MOST ONE nonzero entry, so `M₀` is proportional to a SINGLE `eigenUnit U a b`!
  have hStarMuNe1 : star μ ≠ 1 := fun h => hMuNe1 (by simpa using congrArg star h)
  by_cases h00 : N 0 0 ≠ 0
  · have hαc_eq : α_c = μ := by
      have h : (μ - α_c) * N 0 0 = 0 := by linear_combination hC_00
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right h00)).symm
    have h11 : N 1 1 = 0 := by
      have h : (star μ - μ) * N 1 1 = 0 := by rw [hαc_eq] at hC_11; linear_combination hC_11
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm hMuNeStar))
    have h01 : N 0 1 = 0 := by
      have h : (1 - μ) * N 0 1 = 0 := by rw [hαc_eq] at hC_01; linear_combination hC_01
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm hMuNe1))
    have h10 : N 1 0 = 0 := by
      have h : (1 - μ) * N 1 0 = 0 := by rw [hαc_eq] at hC_10; linear_combination hC_10
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm hMuNe1))
    have hM0_eq : M₀ = N 0 0 • eigenUnit U 0 0 := by
      rw [qmat_expand_eigenUnit hUr M₀]
      simp [N, Fin.sum_univ_two, h11, h01, h10]
    have hProj : eigenUnit U 0 0 ∈ fullSliceASpan ctx := by
      rw [hM0_eq] at hM0_in
      have hSc := (fullSliceASpan ctx).smul_mem (N 0 0)⁻¹ hM0_in
      rwa [smul_smul, inv_mul_cancel₀ h00, one_smul] at hSc
    exact ctx_false_of_clock_rank1_proj_mem_fullSliceA ctx U _ hUl hUr hRelDiag 0 hProj
  · push_neg at h00
    by_cases h11 : N 1 1 ≠ 0
    · have hαc_eq : α_c = star μ := by
        have h : (star μ - α_c) * N 1 1 = 0 := by linear_combination hC_11
        exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right h11)).symm
      have h01 : N 0 1 = 0 := by
        have h : (1 - star μ) * N 0 1 = 0 := by rw [hαc_eq] at hC_01; linear_combination hC_01
        exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm hStarMuNe1))
      have h10 : N 1 0 = 0 := by
        have h : (1 - star μ) * N 1 0 = 0 := by rw [hαc_eq] at hC_10; linear_combination hC_10
        exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm hStarMuNe1))
      have hM0_eq : M₀ = N 1 1 • eigenUnit U 1 1 := by
        rw [qmat_expand_eigenUnit hUr M₀]
        simp [N, Fin.sum_univ_two, h00, h01, h10]
      have hProj : eigenUnit U 1 1 ∈ fullSliceASpan ctx := by
        rw [hM0_eq] at hM0_in
        have hSc := (fullSliceASpan ctx).smul_mem (N 1 1)⁻¹ hM0_in
        rwa [smul_smul, inv_mul_cancel₀ h11, one_smul] at hSc
      exact ctx_false_of_clock_rank1_proj_mem_fullSliceA ctx U _ hUl hUr hRelDiag 1 hProj
    · push_neg at h11
      have hRelNe : (if (0 : Qubit) = 0 then lam 0 * star (lam 1) else lam 1 * star (lam 0)) ≠
          (if (1 : Qubit) = 0 then lam 0 * star (lam 1) else lam 1 * star (lam 0)) := by
        simpa [μ, star_mul', mul_comm] using hMuNeStar
      by_cases h10 : N 1 0 ≠ 0
      · have hαs_eq : α_s = μ := by
          have h : (μ - α_s) * N 1 0 = 0 := by linear_combination hS_10
          exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right h10)).symm
        have h01 : N 0 1 = 0 := by
          have h : (star μ - μ) * N 0 1 = 0 := by rw [hαs_eq] at hS_01; linear_combination hS_01
          exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm hMuNeStar))
        have hM0_eq : M₀ = N 1 0 • eigenUnit U 1 0 := by
          rw [qmat_expand_eigenUnit hUr M₀]
          simp [N, Fin.sum_univ_two, h00, h11, h01]
        have hE10 : eigenUnit U 1 0 ∈ fullSliceASpan ctx := by
          rw [hM0_eq] at hM0_in
          have hSc := (fullSliceASpan ctx).smul_mem (N 1 0)⁻¹ hM0_in
          rwa [smul_smul, inv_mul_cancel₀ h10, one_smul] at hSc
        exact ctx_false_of_eigenUnit_in_fullSliceASpan ctx U _ hUl hUr hRelDiag hRelNe hE10
      · push_neg at h10
        have h01 : N 0 1 ≠ 0 := by
          intro h0
          apply hN_ne
          ext a b; fin_cases a <;> fin_cases b <;> assumption
        have hM0_eq : M₀ = N 0 1 • eigenUnit U 0 1 := by
          rw [qmat_expand_eigenUnit hUr M₀]
          simp [N, Fin.sum_univ_two, h00, h11, h10]
        have hE01 : eigenUnit U 0 1 ∈ fullSliceASpan ctx := by
          rw [hM0_eq] at hM0_in
          have hSc := (fullSliceASpan ctx).smul_mem (N 0 1)⁻¹ hM0_in
          rwa [smul_smul, inv_mul_cancel₀ h01, one_smul] at hSc
        -- Swap `U` columns via `X = Matrix.of ![![0,1],![1,0]]` so `eigenUnit U 0 1 = eigenUnit (U * X) 1 0`!
        let X : QMat := Matrix.of ![![0, 1], ![1, 0]]
        have hXl : Xᴴ * X = 1 := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]
        have hXr : X * Xᴴ = 1 := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]
        have hUXl : (U * X)ᴴ * (U * X) = 1 := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hUl, Matrix.one_mul, hXl]
        have hUXr : (U * X) * (U * X)ᴴ = 1 := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc X Xᴴ, hXr, Matrix.one_mul, hUr]
        have hUXdiag : (U * X)ᴴ * relativeClockA ctx * (U * X) = Matrix.diagonal
            (fun i : Qubit => if i = 0 then lam 1 * star (lam 0) else lam 0 * star (lam 1)) := by
          calc (U * X)ᴴ * relativeClockA ctx * (U * X)
              = Xᴴ * (Uᴴ * relativeClockA ctx * U) * X := by
                  rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
            _ = Xᴴ * Matrix.diagonal
                  (fun i : Qubit => if i = 0 then lam 0 * star (lam 1) else lam 1 * star (lam 0)) * X := by
                  rw [hRelDiag]
            _ = _ := by
                  ext a b; fin_cases a <;> fin_cases b <;>
                    simp [X, Matrix.mul_apply, Fin.sum_univ_two]
        have hE10' : eigenUnit (U * X) 1 0 = eigenUnit U 0 1 := by
          simp only [eigenUnit, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          have hMid : X * Matrix.single (1 : Qubit) 0 (1 : ℂ) * Xᴴ = Matrix.single (0 : Qubit) 1 (1 : ℂ) := by
            ext a b; fin_cases a <;> fin_cases b <;>
              simp [X, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
          rw [← Matrix.mul_assoc X, ← Matrix.mul_assoc (X * _), hMid]
        have hRelNe' : (if (0 : Qubit) = 0 then lam 1 * star (lam 0) else lam 0 * star (lam 1)) ≠
            (if (1 : Qubit) = 0 then lam 1 * star (lam 0) else lam 0 * star (lam 1)) := by
          simpa [μ, star_mul', mul_comm] using hMuNeStar.symm
        exact ctx_false_of_eigenUnit_in_fullSliceASpan ctx (U * X) _ hUXl hUXr hUXdiag hRelNe'
          (hE10'.symm ▸ hE01)

/-- **COMMUTING `hLB_sim`-VALID CLOCK `r_op = 3` CLOSURE (`S12-R3-CommClock-B`, Exact Site-B Mirror):** -/
theorem commuting_clock_r3_false_of_same_and_cross_missing_edges_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hR3 : operatorSchmidtRank ctx = 3)
    (U : QMat) (lam : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LB 0 * U = Matrix.diagonal lam)
    (hComm : ctx.LB 0 * ctx.LB 1 = ctx.LB 1 * ctx.LB 0)
    {g₁ g₂ : SiteGate B} (hg₁ : localLiftB g₁ ∈ ctx.G) (hg₂ : localLiftB g₂ ∈ ctx.G)
    {i₁ j₁ i₂ j₂ : Label B}
    (h1ne : i₁ ≠ j₁) (h1miss : H j₁ i₁ = 0) (hi1 : i₁.1 = 0) (hj1 : j₁.1 = 0)
    (h2ne : i₂ ≠ j₂) (h2miss : H j₂ i₂ = 0) (hi2 : i₂.1 = 0) (hj2 : j₂.1 = 1)
    {Z₁ Z₂ : QMat} (hEnt1 : pairKraus g₁ j₁ i₁ Z₁ ≠ 0) (hEnt2 : pairKraus g₂ j₂ i₂ Z₂ ≠ 0) :
    False := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact commuting_clock_r3_false_of_same_and_cross_missing_edges_A ctx.swap H hkSw
    (by rw [operatorSchmidtRank_swap_eq, hR3]) U lam hUl hUr hD0 hComm
    ((localLiftA_mem_G_swap_iff ctx g₁).mpr hg₁) ((localLiftA_mem_G_swap_iff ctx g₂).mpr hg₂)
    h1ne h1miss hi1 hj1 h2ne h2miss hi2 hj2 hEnt1 hEnt2

/-- **UNIFIED ALL-CLOCK `r_op = 3` WORD CLOSURE (`S12-R3-AllClocks-Word-A`, ZERO Commutativity Premise!):**
Dispatches cleanly between commuting and non-commuting clocks (using literal `ctx.hLA_sim` on the
commuting branch and Module #178 on the non-commuting branch) with ZERO clock-commutativity hypothesis! -/
theorem r3_all_clocks_false_of_word_same_and_cross_nonEdge_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hR3 : operatorSchmidtRank ctx = 3)
    (U : QMat) (lam : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LA 0 * U = Matrix.diagonal lam)
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g₁ g₂ : SiteGate B}
    (hIn1 : LocalLetter.siteA g₁ ∈ word) (hIn2 : LocalLetter.siteA g₂ ∈ word)
    {i₁ j₁ i₂ j₂ : Label B}
    (h1ne : i₁ ≠ j₁) (h1miss : H j₁ i₁ = 0) (hi1 : i₁.1 = 0) (hj1 : j₁.1 = 0)
    (h2ne : i₂ ≠ j₂) (h2miss : H j₂ i₂ = 0) (hi2 : i₂.1 = 0) (hj2 : j₂.1 = 1)
    {Z₁ Z₂ : QMat} (hEnt1 : pairKraus g₁ j₁ i₁ Z₁ ≠ 0) (hEnt2 : pairKraus g₂ j₂ i₂ Z₂ ≠ 0) :
    False := by
  by_cases hComm : ctx.LA 0 * ctx.LA 1 = ctx.LA 1 * ctx.LA 0
  · exact commuting_clock_r3_false_of_same_and_cross_missing_edges_A ctx H hk hR3 U lam hUl hUr
      hD0 hComm (hMem _ hIn1) (hMem _ hIn2) h1ne h1miss hi1 hj1 h2ne h2miss hi2 hj2 hEnt1 hEnt2
  · exact r3_noncommuting_clock_false_of_word_siteA_same_and_cross_nonEdge ctx H hk hR3 U lam
      hUl hUr hD0 hComm word hMem hIn1 hIn2 h1ne h1miss hi1 hj1 h2ne h2miss hi2 hj2 hEnt1 hEnt2

/-- **UNIFIED ALL-CLOCK `r_op = 3` WORD CLOSURE (`S12-R3-AllClocks-Word-B`, Exact Site-B Mirror):** -/
theorem r3_all_clocks_false_of_word_same_and_cross_nonEdge_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hR3 : operatorSchmidtRank ctx = 3)
    (U : QMat) (lam : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LB 0 * U = Matrix.diagonal lam)
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g₁ g₂ : SiteGate B}
    (hIn1 : LocalLetter.siteB g₁ ∈ word) (hIn2 : LocalLetter.siteB g₂ ∈ word)
    {i₁ j₁ i₂ j₂ : Label B}
    (h1ne : i₁ ≠ j₁) (h1miss : H j₁ i₁ = 0) (hi1 : i₁.1 = 0) (hj1 : j₁.1 = 0)
    (h2ne : i₂ ≠ j₂) (h2miss : H j₂ i₂ = 0) (hi2 : i₂.1 = 0) (hj2 : j₂.1 = 1)
    {Z₁ Z₂ : QMat} (hEnt1 : pairKraus g₁ j₁ i₁ Z₁ ≠ 0) (hEnt2 : pairKraus g₂ j₂ i₂ Z₂ ≠ 0) :
    False := by
  by_cases hComm : ctx.LB 0 * ctx.LB 1 = ctx.LB 1 * ctx.LB 0
  · exact commuting_clock_r3_false_of_same_and_cross_missing_edges_B ctx H hk hR3 U lam hUl hUr
      hD0 hComm (hMem _ hIn1) (hMem _ hIn2) h1ne h1miss hi1 hj1 h2ne h2miss hi2 hj2 hEnt1 hEnt2
  · exact r3_noncommuting_clock_false_of_word_siteB_same_and_cross_nonEdge ctx H hk hR3 U lam
      hUl hUr hD0 hComm word hMem hIn1 hIn2 h1ne h1miss hi1 hj1 h2ne h2miss hi2 hj2 hEnt1 hEnt2

end CommutingClockSimAndAllClockR3

/-! ## Section 3: All-Clock Single-Site & Resonant Single-Edge `r_op = 4` Word-Level Closures -/

section ResonantSingleEdgeR4WordExtract

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **100% UNCONDITIONAL ALL-CLOCK SINGLE-SITE `r_op = 4` CLOSURE (`S12-SingleSite-r4-Uncond-A`):**
Works for **EVERY clock** (resonant AND non-resonant!), ZERO `LetterNoMixedIsolatedCol`, ZERO `hBranch`,
ZERO `hNe`! Any single-site circuit `ctx.T = localLiftA g` on a single-edge graph `H` at `r_op = 4`
is unconditionally `False`! -/
theorem singleSite_r4_uncond_false_A
    (ctx : QuantumContext B) (H : BusMat B) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (x y : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (hSingle : ∀ a b : Label B, H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hFull : operatorSchmidtRank ctx = 4)
    {g : SiteGate B} (hT : ctx.T = localLiftA g) :
    False := by
  have hg : localLiftA g ∈ ctx.G := hT ▸ ctx.hT_mem
  have hBotA : siteASubgroupSpan ctx = ⊥ := by
    have hLe := siteASubgroupSpan_finrank_add_opSchmidtRank_le_four ctx
    rw [hFull] at hLe; exact Submodule.finrank_eq_zero.mp (by omega)
  by_cases hNoMix : LetterNoMixedIsolatedCol x y (.siteA g)
  · refine singleEdge_r4_false_of_word_no_mixed_isolated_col ctx H hd hn hk K f hCompare
      x y hx hy he hSingle hFull [.siteA g] ?_ ?_ ?_
    · simp [localCircuit, LocalLetter.toMatrix, hT]
    · intro l hl; simp only [List.mem_singleton] at hl; subst hl; exact hg
    · intro l hl; simp only [List.mem_singleton] at hl; subst hl; exact hNoMix
  · simp only [LetterNoMixedIsolatedCol, not_forall, not_or] at hNoMix
    obtain ⟨k₀, hk0x, hk0y, hxk, hyk⟩ := hNoMix
    have hxy : x ≠ y := fun h => by have := congrArg Prod.fst h; rw [hx, hy] at this; exact zero_ne_one this
    have hIsoOut : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0 := by
      intro r _; by_contra hNe
      rcases hSingle k₀ r hNe with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
    have hClique := (isolatedRow_and_isolatedCol_clique_of_siteASubgroupSpan_eq_bot
      ctx H hk hBotA hg).2 k₀ hIsoOut
    have hSupp : ∀ r : Label B, r ≠ x → r ≠ y → siteBlock g r k₀ = 0 := by
      intro r hrx hry
      have hHrx : H r x = 0 := by
        by_contra hNe
        rcases hSingle r x hNe with ⟨_, hEq⟩ | ⟨hEq, _⟩
        · exact hxy hEq
        · exact hry hEq
      exact (hClique x r (Ne.symm hrx) hHrx).resolve_left hxk
    exact singleSite_r4_false_of_mixed_isolated_col_A ctx H hk K f hCompare hFull hT hx hy k₀
      hIsoOut hxk hyk hSupp

/-- **100% UNCONDITIONAL ALL-CLOCK SINGLE-SITE `r_op = 4` CLOSURE (`S12-SingleSite-r4-Uncond-B`, Exact Site-B Mirror):** -/
theorem singleSite_r4_uncond_false_B
    (ctx : QuantumContext B) (H : BusMat B) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (x y : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (hSingle : ∀ a b : Label B, H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hFull : operatorSchmidtRank ctx = 4)
    {g : SiteGate B} (hT : ctx.T = localLiftB g) :
    False := by
  have hg : localLiftB g ∈ ctx.G := hT ▸ ctx.hT_mem
  have hBotB : siteBSubgroupSpan ctx = ⊥ := by
    have hLe := siteASubgroupSpan_finrank_add_opSchmidtRank_le_four ctx.swap
    rw [operatorSchmidtRank_swap_eq, hFull] at hLe
    change siteASubgroupSpan ctx.swap = ⊥
    exact Submodule.finrank_eq_zero.mp (by omega)
  by_cases hNoMix : LetterNoMixedIsolatedCol x y (.siteB g)
  · refine singleEdge_r4_false_of_word_no_mixed_isolated_col ctx H hd hn hk K f hCompare
      x y hx hy he hSingle hFull [.siteB g] ?_ ?_ ?_
    · simp [localCircuit, LocalLetter.toMatrix, hT]
    · intro l hl; simp only [List.mem_singleton] at hl; subst hl; exact hg
    · intro l hl; simp only [List.mem_singleton] at hl; subst hl; exact hNoMix
  · simp only [LetterNoMixedIsolatedCol, not_forall, not_or] at hNoMix
    obtain ⟨k₀, hk0x, hk0y, hxk, hyk⟩ := hNoMix
    have hxy : x ≠ y := fun h => by have := congrArg Prod.fst h; rw [hx, hy] at this; exact zero_ne_one this
    have hIsoOut : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0 := by
      intro r _; by_contra hNe
      rcases hSingle k₀ r hNe with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
    have hClique := (isolatedRow_and_isolatedCol_clique_of_siteBSubgroupSpan_eq_bot
      ctx H hk hBotB hg).2 k₀ hIsoOut
    have hSupp : ∀ r : Label B, r ≠ x → r ≠ y → siteBlock g r k₀ = 0 := by
      intro r hrx hry
      have hHrx : H r x = 0 := by
        by_contra hNe
        rcases hSingle r x hNe with ⟨_, hEq⟩ | ⟨hEq, _⟩
        · exact hxy hEq
        · exact hry hEq
      exact (hClique x r (Ne.symm hrx) hHrx).resolve_left hxk
    exact singleSite_r4_false_of_mixed_isolated_col_B ctx H hk K f hCompare hFull hT hx hy k₀
      hIsoOut hxk hyk hSupp

/-- **AUTOMATIC ADJOINT ENTANGLING WITNESS FROM ANY MIXED ISOLATED COLUMN (`S12-AutoPairKrausAdj-A`, ALL Clocks!):**
Eliminates manual `pairKraus ≠ 0` witnesses! Under `siteASubgroupSpan ctx = ⊥`, if `localLiftA g ∈ ctx.G`
has an `H`-isolated column `k₀` supported on `{x, y}` (`x ≠ y, H x y ≠ 0`) with BOTH
`siteBlock g x k₀ ≠ 0` and `siteBlock g y k₀ ≠ 0`, then AUTOMATICALLY **`∃ Z : QMat, pairKraus gᴴ x y Z ≠ 0`**! -/
theorem mixed_isolated_col_pairKraus_adj_ne_zero_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteASubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x y : Label B} (hxy : x ≠ y) (he : H x y ≠ 0)
    (k₀ : Label B)
    (hIsoOut : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0)
    (hIsoIn : ∀ r : Label B, r ≠ k₀ → H r k₀ = 0)
    (hxk : siteBlock g x k₀ ≠ 0) (hyk : siteBlock g y k₀ ≠ 0)
    (hSupp : ∀ p : Label B, p ≠ x → p ≠ y → siteBlock g p k₀ = 0) :
    ∃ Z : QMat, pairKraus gᴴ x y Z ≠ 0 := by
  by_contra hAllZero
  push_neg at hAllZero
  have hgH : localLiftA gᴴ ∈ ctx.G := localLiftA_adj_mem_G ctx g hg
  have hgU := siteGate_unitary_of_localLiftA_mem_G ctx hg
  -- Column `k₀` is factored: `siteBlock g p k₀ = u p • U`.
  obtain ⟨u, U, hUl, hUr, hCol⟩ :=
    multiEdge_siteASubgroupSpan_eq_bot_isolated_colFactored ctx H hk hBot hg k₀ hIsoOut
  have hux : u x ≠ 0 := fun h0 => hxk (by rw [hCol x, h0, zero_smul])
  have huy : u y ≠ 0 := fun h0 => hyk (by rw [hCol y, h0, zero_smul])
  -- Since `pairKraus gᴴ x y Z = 0` for all `Z`, column `x` of `gᴴ` (= row `x` of `g`) is ALSO factored!
  obtain ⟨v, V, hVl, hVr, hRowH⟩ :=
    multiEdge_siteASubgroupSpan_eq_bot_global_colFactored_of_one_edge_zero ctx H hk hBot hgH hxy he hAllZero x
  -- Compare at `k₀`: `siteBlock g x k₀ = u x • U` and `(siteBlock g x k₀)ᴴ = v k₀ • V`, so `Vᴴ = c₀ • U`!
  have hAtK0 : siteBlock g x k₀ = star (v k₀) • Vᴴ := by
    have h := congrArg Matrix.conjTranspose (hRowH k₀)
    simpa [siteBlock_conjTranspose, Matrix.conjTranspose_smul] using h
  have hvk0 : v k₀ ≠ 0 := fun h0 => hxk (by rw [hAtK0, h0, star_zero, zero_smul])
  have hVH : Vᴴ = (u x / star (v k₀)) • U := by
    have hEq : star (v k₀) • Vᴴ = u x • U := hAtK0.symm.trans (hCol x)
    have hSc := congrArg (fun M => (star (v k₀))⁻¹ • M) hEq
    simp only [smul_smul, inv_mul_cancel₀ (star_ne_zero.mpr hvk0), one_smul] at hSc
    rw [hSc, div_eq_inv_mul]
  -- Since `‖u x‖² + ‖u y‖² = 1` and `u y ≠ 0`, `‖u x‖² < 1`, so some `r ≠ k₀` has `siteBlock g x r ≠ 0`!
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
      rw [hTerm x, hTerm y] at h1; exact h1
    · intro p _ hpNot
      have hpx : p ≠ x := fun h => hpNot (by simp [h])
      have hpy : p ≠ y := fun h => hpNot (by simp [h])
      refine Finset.sum_eq_zero fun a _ => ?_
      have hE := congrFun (congrFun (hSupp p hpx hpy) a) 0
      simp only [siteBlock, Matrix.zero_apply] at hE; simp [hE]
  have hExR : ∃ r : Label B, r ≠ k₀ ∧ siteBlock g x r ≠ 0 := by
    by_contra hNone
    push_neg at hNone
    have hRowSum := siteBlock_mul_eq g gᴴ x x
    rw [hgU.2] at hRowSum
    have hOne : siteBlock (1 : SiteGate B) x x = 1 := by ext a b; simp [siteBlock, Matrix.one_apply]
    rw [hOne, Finset.sum_eq_single k₀] at hRowSum
    · rw [siteBlock_conjTranspose, hCol x, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hUr] at hRowSum
      have h00 := congrArg Complex.re (congrFun (congrFun hRowSum 0) 0)
      simp only [Matrix.one_apply, ↓reduceIte, Complex.one_re, Matrix.smul_apply, smul_eq_mul,
        mul_one, Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at h00
      have hPosY : 0 < Complex.normSq (u y) := Complex.normSq_pos.mpr huy
      linarith
    · intro r _ hrk; rw [hNone r hrk, Matrix.zero_mul]
    · simp
  obtain ⟨r, hrk, hxr⟩ := hExR
  have hAtR : siteBlock g x r = (star (v r) * (u x / star (v k₀))) • U := by
    have h := congrArg Matrix.conjTranspose (hRowH r)
    simpa [siteBlock_conjTranspose, Matrix.conjTranspose_smul, hVH, smul_smul] using h
  have hcNe : star (v r) * (u x / star (v k₀)) ≠ 0 := fun h0 => hxr (by rw [hAtR, h0, zero_smul])
  exact mixed_isolated_col_false_of_proportional_row_block_A ctx H hk hg hrk (hIsoIn r hrk)
    (u x) (star (v r) * (u x / star (v k₀))) U hUl hux hcNe (hCol x) hAtR

/-- **AUTOMATIC ADJOINT ENTANGLING WITNESS FROM ANY MIXED ISOLATED COLUMN (`S12-AutoPairKrausAdj-B`, Exact Site-B Mirror):** -/
theorem mixed_isolated_col_pairKraus_adj_ne_zero_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteBSubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {x y : Label B} (hxy : x ≠ y) (he : H x y ≠ 0)
    (k₀ : Label B)
    (hIsoOut : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0)
    (hIsoIn : ∀ r : Label B, r ≠ k₀ → H r k₀ = 0)
    (hxk : siteBlock g x k₀ ≠ 0) (hyk : siteBlock g y k₀ ≠ 0)
    (hSupp : ∀ p : Label B, p ≠ x → p ≠ y → siteBlock g p k₀ = 0) :
    ∃ Z : QMat, pairKraus gᴴ x y Z ≠ 0 := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact mixed_isolated_col_pairKraus_adj_ne_zero_A ctx.swap H hkSw hBot
    ((localLiftA_mem_G_swap_iff ctx g).mpr hg) hxy he k₀ hIsoOut hIsoIn hxk hyk hSupp

/-- **ALL-CLOCK SINGLE-EDGE `r_op = 4` WORD CLOSURE FOR MIXED-ISO + OPPOSITE-SITE MONOMIAL ESCAPE (`S12-AllClock-MonEscape-A`):**
Works across **ALL clocks** (including strictly resonant `η = ζ = -1`, balanced AND unbalanced, even
when `g_B` has `I₂` on every block!) with **ZERO manual `pairKraus ≠ 0`, ZERO `hInvA`, ZERO `distinct_diag`!** -/
theorem singleEdge_r4_all_clocks_false_of_word_mixed_col_and_oppSite_monomial_escape_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hxy : x ≠ y) (he : H x y ≠ 0)
    (hSingle : ∀ a b : Label B, H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hFull : operatorSchmidtRank ctx = 4)
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g_A g_B : SiteGate B}
    (hInA : LocalLetter.siteA g_A ∈ word) (hInB : LocalLetter.siteB g_B ∈ word)
    (hMixA : ¬ LetterNoMixedIsolatedCol x y (.siteA g_A))
    (hMonB : IsGloballyMonomialSiteGate g_B)
    (hEscB : ¬ LetterPreservesSet ({x, y} : Set (Label B)) (.siteB g_B)) :
    False := by
  have hgA : localLiftA g_A ∈ ctx.G := hMem _ hInA
  have hgB : localLiftB g_B ∈ ctx.G := hMem _ hInB
  have hBotA : siteASubgroupSpan ctx = ⊥ := by
    have hLe := siteASubgroupSpan_finrank_add_opSchmidtRank_le_four ctx
    rw [hFull] at hLe; exact Submodule.finrank_eq_zero.mp (by omega)
  simp only [LetterNoMixedIsolatedCol, not_forall, not_or] at hMixA
  obtain ⟨k₀, hk0x, hk0y, hxk, hyk⟩ := hMixA
  have hIsoOut : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0 := by
    intro r _; by_contra hNe
    rcases hSingle k₀ r hNe with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
  have hIsoIn : ∀ r : Label B, r ≠ k₀ → H r k₀ = 0 := by
    intro r _; by_contra hNe
    rcases hSingle r k₀ hNe with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> tauto
  have hClique := (isolatedRow_and_isolatedCol_clique_of_siteASubgroupSpan_eq_bot
    ctx H hk hBotA hgA).2 k₀ hIsoOut
  have hSupp : ∀ p : Label B, p ≠ x → p ≠ y → siteBlock g_A p k₀ = 0 := by
    intro p hpx hpy
    have hHpx : H p x = 0 := by
      by_contra hNe
      rcases hSingle p x hNe with ⟨_, hEq⟩ | ⟨hEq, _⟩
      · exact hxy hEq
      · exact hpy hEq
    exact (hClique x p (Ne.symm hpx) hHpx).resolve_left hxk
  -- Automatic entangling witness `pairKraus g_Aᴴ x y Z ≠ 0`!
  obtain ⟨Z, hEnt⟩ := mixed_isolated_col_pairKraus_adj_ne_zero_A ctx H hk hBotA hgA hxy he k₀
    hIsoOut hIsoIn hxk hyk hSupp
  -- Extract the two monomial preimage columns `k_x ↦ x, k_y ↦ y` of `g_B` with `H k_x k_y = 0`!
  have hgBU := siteGate_unitary_of_localLiftB_mem_G ctx hgB
  have hMonB' := hMonB
  choose π hπ using hMonB'
  have hπ_inj : Function.Injective π := by
    intro k₁ k₂ hEq; by_contra hne
    have hZ := (monomial_col_unitary_and_row_zero hgBU.1 hgBU.2 (hπ k₁).2).2.2 k₂ (Ne.symm hne)
    rw [hEq] at hZ; exact (hπ k₂).1 hZ
  have hπ_bij : Function.Bijective π := Finite.injective_iff_bijective.mp hπ_inj
  obtain ⟨k_x, hkx⟩ := hπ_bij.2 x
  obtain ⟨k_y, hky⟩ := hπ_bij.2 y
  have hkxy_ne : k_x ≠ k_y := fun h => hxy (by rw [← hkx, h, hky])
  obtain ⟨k_e, hkex, hkey, hEsc⟩ := monomial_not_preserves_exists_escape hgBU.1 hgBU.2 hMonB hEscB
  have hH_kx_ky : H k_x k_y = 0 := by
    rcases hEsc with ⟨hxk, _⟩ | ⟨hyk, _⟩
    · have hkEq : k_e = k_x := hπ_inj (by
        by_contra hne; exact hxk ((hπ k_e).2 x (fun h => hne (h.symm.trans hkx.symm))))
      subst hkEq
      by_contra hNe; rcases hSingle k_e k_y hNe with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
    · have hkEq : k_e = k_y := hπ_inj (by
        by_contra hne; exact hyk ((hπ k_e).2 y (fun h => hne (h.symm.trans hky.symm))))
      subst hkEq
      by_contra hNe; rcases hSingle k_x k_e hNe with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> tauto
  have hColX : ∀ r : Label B, r ≠ x → siteBlock g_B r k_x = 0 := by
    intro r hr; exact (hπ k_x).2 r (by rwa [hkx])
  have hColY : ∀ r : Label B, r ≠ y → siteBlock g_B r k_y = 0 := by
    intro r hr; exact (hπ k_y).2 r (by rwa [hky])
  exact multiEdge_r4_false_of_entangling_and_monomial_pullback_A ctx H hk hFull
    (localLiftA_adj_mem_G ctx g_A hgA) hgB hkxy_ne hH_kx_ky hColX hColY hEnt

/-- **ALL-CLOCK SINGLE-EDGE `r_op = 4` WORD CLOSURE FOR MIXED-ISO + OPPOSITE-SITE MONOMIAL ESCAPE (`S12-AllClock-MonEscape-B`, Exact Site-B Mirror):** -/
theorem singleEdge_r4_all_clocks_false_of_word_mixed_col_and_oppSite_monomial_escape_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hxy : x ≠ y) (he : H x y ≠ 0)
    (hSingle : ∀ a b : Label B, H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hFull : operatorSchmidtRank ctx = 4)
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g_A g_B : SiteGate B}
    (hInA : LocalLetter.siteA g_A ∈ word) (hInB : LocalLetter.siteB g_B ∈ word)
    (hMixB : ¬ LetterNoMixedIsolatedCol x y (.siteB g_B))
    (hMonA : IsGloballyMonomialSiteGate g_A)
    (hEscA : ¬ LetterPreservesSet ({x, y} : Set (Label B)) (.siteA g_A)) :
    False := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  let swapLetter : LocalLetter B → LocalLetter B
    | .siteA g => .siteB g
    | .siteB g => .siteA g
  have hMemSw : ∀ l ∈ word.map swapLetter, l.toMatrix ∈ ctx.swap.G := by
    intro l hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    cases l₀ with
    | siteA g => exact (localLiftB_mem_G_swap_iff ctx g).mpr (hMem _ hl₀)
    | siteB g => exact (localLiftA_mem_G_swap_iff ctx g).mpr (hMem _ hl₀)
  exact singleEdge_r4_all_clocks_false_of_word_mixed_col_and_oppSite_monomial_escape_A ctx.swap H hkSw
    x y hxy he hSingle (by rw [operatorSchmidtRank_swap_eq, hFull]) (word.map swapLetter) hMemSw
    (List.mem_map.mpr ⟨.siteB g_B, hInB, rfl⟩) (List.mem_map.mpr ⟨.siteA g_A, hInA, rfl⟩)
    hMixB hMonA hEscA

/-- **ALL-CLOCK, ALL-RANK ANTI-DIAGONAL BLOCK-RATIO EXCLUSION (`S12-AllClock-AntiDiag-A`, ALL Clocks, ALL `r_op ∈ {1, 2, 3, 4}`!):**
For **EVERY clock** (including strictly resonant `η = ζ = -1`!) and **EVERY `r_op ∈ {1, 2, 3, 4}`**,
`D * localLiftA g` puts BOTH `(A * eigenUnit U_A 0 1 * U) ⊗ₖ 1` and `(A * eigenUnit U_A 1 0 * U) ⊗ₖ 1`
into `operatorKernelSpan ctx`! Whenever `U_Aᴴ * (Ainv * Uᴴ) * U_A` is anti-diagonal (zero diagonal
entries, e.g., `W = X` when `C_A = -i Z`), `1 ∈ operatorKernelSpan ctx`, contradicting `ctx.ω.trace_one`! -/
theorem mixed_isolated_col_all_clocks_false_of_antidiag_block_ratio_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1)
    (k₀ : Label B) (hIsoIn : ∀ r : Label B, r ≠ k₀ → H r k₀ = 0)
    (u : Label B → ℂ) (U : QMat) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hux : u x ≠ 0) (huy : u y ≠ 0)
    (hColX : siteBlock g x k₀ = u x • U) (hColY : siteBlock g y k₀ = u y • U)
    (hSupp : ∀ p : Label B, p ≠ x → p ≠ y → siteBlock g p k₀ = 0)
    {r : Label B} (hrk : r ≠ k₀)
    (Ainv : QMat) (hAinv : (siteBlock g x r)ᴴ * Ainv = 1)
    (U_A : QMat) (α : Qubit → ℂ)
    (hUAl : U_Aᴴ * U_A = 1) (hUAr : U_A * U_Aᴴ = 1)
    (hCA : U_Aᴴ * relativeClockA ctx * U_A = Matrix.diagonal α)
    (hDiag00 : (U_Aᴴ * (Ainv * Uᴴ) * U_A) 0 0 = 0)
    (hDiag11 : (U_Aᴴ * (Ainv * Uᴴ) * U_A) 1 1 = 0) :
    False := by
  let A : QMat := (siteBlock g x r)ᴴ
  have hOpMem := mixed_isolated_col_D_diff_mem_opKer_A ctx H hk hg hx hy k₀ hIsoIn u U hUr hux huy
    hColX hColY hSupp hrk
  have hCA_u : relativeClockA ctx * (relativeClockA ctx)ᴴ = 1 := by
    simp only [relativeClockA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ctx.LA 0), (ctx.hLA_unit 0).2, Matrix.one_mul, (ctx.hLA_unit 1).1]
  have hCB_u : relativeClockB ctx * (relativeClockB ctx)ᴴ = 1 := by
    simp only [relativeClockB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ctx.LB 0), (ctx.hLB_unit 0).2, Matrix.one_mul, (ctx.hLB_unit 1).1]
  have hUnitA := diag_unitary_norm_one hUAl hUAr hCA_u hCA
  have hα01 : α 0 ≠ α 1 := by
    intro hEq
    apply ctx.hTO_not_prop.1 (α 0)
    have hRA : relativeClockA ctx = α 0 • (1 : QMat) := by
      have hD : Matrix.diagonal α = α 0 • (1 : QMat) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [hEq]
      calc relativeClockA ctx = (U_A * U_Aᴴ) * relativeClockA ctx * (U_A * U_Aᴴ) := by
              rw [hUAr, Matrix.one_mul, Matrix.mul_one]
        _ = U_A * (U_Aᴴ * relativeClockA ctx * U_A) * U_Aᴴ := by simp only [Matrix.mul_assoc]
        _ = U_A * (α 0 • (1 : QMat)) * U_Aᴴ := by rw [hCA, hD]
        _ = α 0 • (1 : QMat) := by rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUAr]
    calc ctx.LA 0 = ctx.LA 1 * relativeClockA ctx := by
            simp only [relativeClockA, ← Matrix.mul_assoc, (ctx.hLA_unit 1).2, Matrix.one_mul]
      _ = α 0 • ctx.LA 1 := by rw [hRA, Matrix.mul_smul, Matrix.mul_one]
  have hOffMem : ∀ i j : Qubit, i ≠ j →
      (A * eigenUnit U_A i j * U) ⊗ₖ (1 : QMat) ∈ operatorKernelSpan ctx := by
    intro i j hij
    have hM := hOpMem (eigenUnit U_A i j) (1 : QMat)
    rw [eigenUnit_conj_by_diag hUAl hUAr hCA i j, Matrix.mul_one, hCB_u,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_kronecker] at hM
    have hSub : (A * eigenUnit U_A i j * U) ⊗ₖ (1 : QMat) -
        (α i * star (α j)) • ((A * eigenUnit U_A i j * U) ⊗ₖ (1 : QMat)) =
        (1 - α i * star (α j)) • ((A * eigenUnit U_A i j * U) ⊗ₖ (1 : QMat)) := by
      rw [sub_smul, one_smul]
    rw [hSub] at hM
    have hNe : 1 - α i * star (α j) ≠ 0 := by
      intro h0
      have hEq : α i * star (α j) = 1 := (sub_eq_zero.mp h0).symm
      have hEq' : α i = α j := by
        calc α i = α i * (α j * star (α j)) := by rw [hUnitA j, mul_one]
          _ = (α i * star (α j)) * α j := by ring
          _ = α j := by rw [hEq, one_mul]
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · exact hα01 hEq'
      · exact hα01 hEq'.symm
      · exact hij rfl
    have hSc := (operatorKernelSpan ctx).smul_mem (1 - α i * star (α j))⁻¹ hM
    rwa [smul_smul, inv_mul_cancel₀ hNe, one_smul] at hSc
  -- Expand `Ainv * Uᴴ = c01 • F01 + c10 • F10` and multiply on left by `A`, right by `U` to get `1 ⊗ 1`!
  let M : QMat := Ainv * Uᴴ
  have hIdEq : (1 : QMat) =
      ((U_Aᴴ * M * U_A) 0 1) • (A * eigenUnit U_A 0 1 * U) +
      ((U_Aᴴ * M * U_A) 1 0) • (A * eigenUnit U_A 1 0 * U) := by
    have hAMU : A * M * U = 1 := by
      simp only [A, M, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (siteBlock g x r)ᴴ Ainv, hAinv, Matrix.one_mul, hUl]
    have hMexp : M = ((U_Aᴴ * M * U_A) 0 1) • eigenUnit U_A 0 1 +
        ((U_Aᴴ * M * U_A) 1 0) • eigenUnit U_A 1 0 := by
      conv_lhs => rw [qmat_expand_eigenUnit hUAr M]
      simp [M, Fin.sum_univ_two, hDiag00, hDiag11]
    calc (1 : QMat) = A * M * U := hAMU.symm
      _ = A * (((U_Aᴴ * M * U_A) 0 1) • eigenUnit U_A 0 1 +
            ((U_Aᴴ * M * U_A) 1 0) • eigenUnit U_A 1 0) * U := by rw [← hMexp]
      _ = _ := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hOneMem : (1 : Matter) ∈ operatorKernelSpan ctx := by
    have hOneKron : (1 : Matter) = (1 : QMat) ⊗ₖ (1 : QMat) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha, hb]
    have hOneEq : (1 : Matter) = (((U_Aᴴ * M * U_A) 0 1) • (A * eigenUnit U_A 0 1 * U) +
        ((U_Aᴴ * M * U_A) 1 0) • (A * eigenUnit U_A 1 0 * U)) ⊗ₖ (1 : QMat) := by
      rw [hOneKron]; exact congrArg (· ⊗ₖ (1 : QMat)) hIdEq
    rw [hOneEq]
    have hDist : (((U_Aᴴ * M * U_A) 0 1) • (A * eigenUnit U_A 0 1 * U) +
        ((U_Aᴴ * M * U_A) 1 0) • (A * eigenUnit U_A 1 0 * U)) ⊗ₖ (1 : QMat) =
        ((U_Aᴴ * M * U_A) 0 1) • ((A * eigenUnit U_A 0 1 * U) ⊗ₖ (1 : QMat)) +
        ((U_Aᴴ * M * U_A) 1 0) • ((A * eigenUnit U_A 1 0 * U) ⊗ₖ (1 : QMat)) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hDist]
    exact (operatorKernelSpan ctx).add_mem
      ((operatorKernelSpan ctx).smul_mem _ (hOffMem 0 1 zero_ne_one))
      ((operatorKernelSpan ctx).smul_mem _ (hOffMem 1 0 one_ne_zero))
  exact ctx_operatorKernelSpan_excludes_one ctx hOneMem

/-- **ALL-CLOCK, ALL-RANK ANTI-DIAGONAL BLOCK-RATIO EXCLUSION (`S12-AllClock-AntiDiag-B`, Exact Site-B Mirror):** -/
theorem mixed_isolated_col_all_clocks_false_of_antidiag_block_ratio_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1)
    (k₀ : Label B) (hIsoIn : ∀ r : Label B, r ≠ k₀ → H r k₀ = 0)
    (u : Label B → ℂ) (U : QMat) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hux : u x ≠ 0) (huy : u y ≠ 0)
    (hColX : siteBlock g x k₀ = u x • U) (hColY : siteBlock g y k₀ = u y • U)
    (hSupp : ∀ p : Label B, p ≠ x → p ≠ y → siteBlock g p k₀ = 0)
    {r : Label B} (hrk : r ≠ k₀)
    (Binv : QMat) (hBinv : (siteBlock g x r)ᴴ * Binv = 1)
    (U_B : QMat) (β : Qubit → ℂ)
    (hUBl : U_Bᴴ * U_B = 1) (hUBr : U_B * U_Bᴴ = 1)
    (hCB : U_Bᴴ * relativeClockB ctx * U_B = Matrix.diagonal β)
    (hDiag00 : (U_Bᴴ * (Binv * Uᴴ) * U_B) 0 0 = 0)
    (hDiag11 : (U_Bᴴ * (Binv * Uᴴ) * U_B) 1 1 = 0) :
    False := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact mixed_isolated_col_all_clocks_false_of_antidiag_block_ratio_A ctx.swap H hkSw
    ((localLiftA_mem_G_swap_iff ctx g).mpr hg) hx hy k₀ hIsoIn u U hUl hUr hux huy
    hColX hColY hSupp hrk Binv hBinv U_B β hUBl hUBr hCB hDiag00 hDiag11

/-- **ALL-CLOCK PER-ROW POPULATION IDENTITY FOR PRESERVING OPPOSITE-SITE GATES (`S12-AllClock-PresPop-A`, ALL Clocks, ALL `r_op`!):**
When `g_A` has a factored mixed isolated column `k₀` supported on `{x, y}` and `g_B` preserves `{x, y}`,
`ctx.hAnn.2` on `W = localLiftB g_B * localLiftA g_A` at ANY single row `p ∈ {x, y}` and `E_{k₀, r}`
gives the exact per-row population annihilation identity (even when `g_B` satisfies every summed
Module #178 `Φ_{g_B, u} = 0` matter identity!):
`(ctx.ω.matrix * (((siteBlock g_A x r)ᴴ * U) ⊗ₖ (u x • (B_{p,x}ᴴ B_{p,x} - B_{p,y}ᴴ B_{p,y}) + u y • B_{p,x}ᴴ B_{p,y} - (u x^2 / u y) • B_{p,y}ᴴ B_{p,x}))).trace = 0`! -/
theorem mixed_isolated_col_all_clocks_preserving_oppSite_pop_zero_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g_A g_B : SiteGate B} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x y : Label B} (hxy : x ≠ y)
    (k₀ : Label B) (hIsoIn : ∀ r : Label B, r ≠ k₀ → H r k₀ = 0)
    (u : Label B → ℂ) (U : QMat) (hUr : U * Uᴴ = 1)
    (huy : u y ≠ 0)
    (hColX : siteBlock g_A x k₀ = u x • U) (hColY : siteBlock g_A y k₀ = u y • U)
    (hSupp : ∀ p : Label B, p ≠ x → p ≠ y → siteBlock g_A p k₀ = 0)
    {r : Label B} (hrk : r ≠ k₀)
    {p : Label B} (hPresRow : ∀ q : Label B, q ≠ x → q ≠ y → siteBlock g_B p q = 0) :
    (ctx.ω.matrix * (((siteBlock g_A x r)ᴴ * U) ⊗ₖ
      (u x • ((siteBlock g_B p x)ᴴ * siteBlock g_B p x - (siteBlock g_B p y)ᴴ * siteBlock g_B p y) +
       u y • ((siteBlock g_B p x)ᴴ * siteBlock g_B p y) -
       ((u x * u x) / u y) • ((siteBlock g_B p y)ᴴ * siteBlock g_B p x)))).trace = 0 := by
  have hgAU := siteGate_unitary_of_localLiftA_mem_G ctx hgA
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
      · intro q _ hqNot
        have hqx : q ≠ x := fun h => hqNot (by simp [h])
        have hqy : q ≠ y := fun h => hqNot (by simp [h])
        rw [hSupp q hqx hqy, Matrix.mul_zero]
    rw [hColX, hColY, Matrix.mul_smul, Matrix.mul_smul] at hOrth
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
  let W : Gate B := localLiftB g_B * localLiftA g_A
  have hWmem : W ∈ ctx.G := ctx.hG_mul _ hgB _ hgA
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single k₀ r (1 : ℂ)) :=
    (single_nonEdge_mem_kernel_and_sectorPure ctx H hk (Ne.symm hrk) (hIsoIn r hrk)).1
  have hPop := (ctx.hAnn W hWmem _ hX).2 p
  rw [compressedEffect_trace_single_eq] at hPop
  have hWk0 : matterBlock W p k₀ = (u x • U) ⊗ₖ siteBlock g_B p x + (u y • U) ⊗ₖ siteBlock g_B p y := by
    rw [matterBlock_mul_eq, ← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Label B)))]
    · rw [Finset.sum_pair hxy, matterBlock_localLiftB_eq, matterBlock_localLiftB_eq,
        matterBlock_localLiftA_eq, matterBlock_localLiftA_eq, hColX, hColY,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    · intro q _ hqNot
      have hqx : q ≠ x := fun h => hqNot (by simp [h])
      have hqy : q ≠ y := fun h => hqNot (by simp [h])
      rw [matterBlock_localLiftA_eq, hSupp q hqx hqy]
      have h0 : (0 : QMat) ⊗ₖ (1 : QMat) = 0 := by ext ⟨_, _⟩ ⟨_, _⟩; simp
      rw [h0, Matrix.mul_zero]
  have hWr : matterBlock W p r = siteBlock g_A x r ⊗ₖ siteBlock g_B p x +
      siteBlock g_A y r ⊗ₖ siteBlock g_B p y := by
    rw [matterBlock_mul_eq, ← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Label B)))]
    · rw [Finset.sum_pair hxy, matterBlock_localLiftB_eq, matterBlock_localLiftB_eq,
        matterBlock_localLiftA_eq, matterBlock_localLiftA_eq,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    · intro q _ hqNot
      have hqx : q ≠ x := fun h => hqNot (by simp [h])
      have hqy : q ≠ y := fun h => hqNot (by simp [h])
      rw [matterBlock_localLiftB_eq, hPresRow q hqx hqy]
      have h0 : (1 : QMat) ⊗ₖ (0 : QMat) = 0 := by ext ⟨_, _⟩ ⟨_, _⟩; simp
      rw [h0, Matrix.zero_mul]
  have hProd : (matterBlock W p r)ᴴ * matterBlock W p k₀ =
      (A * U) ⊗ₖ (u x • ((siteBlock g_B p x)ᴴ * siteBlock g_B p x - (siteBlock g_B p y)ᴴ * siteBlock g_B p y) +
        u y • ((siteBlock g_B p x)ᴴ * siteBlock g_B p y) -
        ((u x * u x) / u y) • ((siteBlock g_B p y)ᴴ * siteBlock g_B p x)) := by
    rw [hWr, hWk0, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, hElimY, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [A, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.kroneckerMap_apply, smul_eq_mul]
    field_simp [huy]
    ring
  rw [hProd] at hPop
  exact hPop

/-- **ALL-CLOCK PER-ROW POPULATION IDENTITY FOR PRESERVING OPPOSITE-SITE GATES (`S12-AllClock-PresPop-B`, Exact Site-B Mirror):** -/
theorem mixed_isolated_col_all_clocks_preserving_oppSite_pop_zero_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g_A g_B : SiteGate B} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x y : Label B} (hxy : x ≠ y)
    (k₀ : Label B) (hIsoIn : ∀ r : Label B, r ≠ k₀ → H r k₀ = 0)
    (u : Label B → ℂ) (U : QMat) (hUr : U * Uᴴ = 1)
    (huy : u y ≠ 0)
    (hColX : siteBlock g_B x k₀ = u x • U) (hColY : siteBlock g_B y k₀ = u y • U)
    (hSupp : ∀ p : Label B, p ≠ x → p ≠ y → siteBlock g_B p k₀ = 0)
    {r : Label B} (hrk : r ≠ k₀)
    {p : Label B} (hPresRow : ∀ q : Label B, q ≠ x → q ≠ y → siteBlock g_A p q = 0) :
    (ctx.ω.matrix * ((u x • ((siteBlock g_A p x)ᴴ * siteBlock g_A p x - (siteBlock g_A p y)ᴴ * siteBlock g_A p y) +
       u y • ((siteBlock g_A p x)ᴴ * siteBlock g_A p y) -
       ((u x * u x) / u y) • ((siteBlock g_A p y)ᴴ * siteBlock g_A p x)) ⊗ₖ
      ((siteBlock g_B x r)ᴴ * U))).trace = 0 := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  have h := mixed_isolated_col_all_clocks_preserving_oppSite_pop_zero_A ctx.swap H hkSw
    ((localLiftA_mem_G_swap_iff ctx g_B).mpr hgB)
    ((localLiftB_mem_G_swap_iff ctx g_A).mpr hgA)
    hxy k₀ hIsoIn u U hUr huy hColX hColY hSupp hrk hPresRow
  -- Trace of `swapPathMatrix M * swapPathMatrix N` equals trace of `M * N`.
  let P := (siteBlock g_B x r)ᴴ * U
  let Q := u x • ((siteBlock g_A p x)ᴴ * siteBlock g_A p x - (siteBlock g_A p y)ᴴ * siteBlock g_A p y) +
      u y • ((siteBlock g_A p x)ᴴ * siteBlock g_A p y) -
      ((u x * u x) / u y) • ((siteBlock g_A p y)ᴴ * siteBlock g_A p x)
  have hTrEq : (ctx.ω.matrix * (Q ⊗ₖ P)).trace = (ctx.swap.ω.matrix * (P ⊗ₖ Q)).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun a₂ _ => ?_
    change ctx.ω.matrix (a₁, b₁) (a₂, b₂) * (Q a₂ a₁ * P b₂ b₁) =
      ctx.ω.matrix (a₁, b₁) (a₂, b₂) * (P b₂ b₁ * Q a₂ a₁)
    ring
  rw [hTrEq]; exact h

end ResonantSingleEdgeR4WordExtract

/-! ## Section 4: Uniform Multi-Edge `r_op = 4` Word-Level Closures -/

section MultiEdgeR4WordExtract

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **ARBITRARY MULTI-EDGE `r_op = 4` NON-AUTOMORPHISM MONOMIAL WORD CLOSURE (`S12-MultiEdge-NonAut-A`):**
Eliminates ALL manual `(x₀, y₀, k₀, k₁)` column witnesses on ANY multi-edge graph `H` (`m * K_2`,
`K_3`, `K_n`, general `H`)! Uses Module #178's `multiEdge_edge_diff_pairKraus_proportional_A` to
propagate entangling from ANY single edge `(u₀, v₀)` to EVERY edge of `H`, immediately firing
Module #177's arbitrary-graph monomial pullback whenever ANY globally monomial opposite-site letter
`g_B ∈ word` fails to be a graph automorphism of `H`! -/
theorem multiEdge_r4_false_of_word_entangling_and_monomial_nonAut_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g_A g_B : SiteGate B}
    (hInA : LocalLetter.siteA g_A ∈ word) (hInB : LocalLetter.siteB g_B ∈ word)
    {u₀ v₀ : Label B} (huv0 : u₀ ≠ v₀)
    {Z : QMat} (hEnt0 : pairKraus g_A v₀ u₀ Z ≠ 0)
    (π : Label B → Label B)
    (hMonB : ∀ k : Label B, siteBlock g_B (π k) k ≠ 0 ∧ ∀ r : Label B, r ≠ π k → siteBlock g_B r k = 0)
    {k₀ k₁ : Label B} (hk01 : k₀ ≠ k₁) (hMiss : H k₀ k₁ = 0) (hImgEdge : H (π k₁) (π k₀) ≠ 0) :
    False := by
  have hgA : localLiftA g_A ∈ ctx.G := hMem _ hInA
  have hgB : localLiftB g_B ∈ ctx.G := hMem _ hInB
  have hgBU := siteGate_unitary_of_localLiftB_mem_G ctx hgB
  have hBotA : siteASubgroupSpan ctx = ⊥ := by
    have hLe := siteASubgroupSpan_finrank_add_opSchmidtRank_le_four ctx
    rw [hFull] at hLe; exact Submodule.finrank_eq_zero.mp (by omega)
  have hπ_inj : Function.Injective π := by
    intro a b hEq; by_contra hne
    have hZ := (monomial_col_unitary_and_row_zero hgBU.1 hgBU.2 (hMonB a).2).2.2 b (Ne.symm hne)
    rw [hEq] at hZ; exact (hMonB b).1 hZ
  have hπne : π k₀ ≠ π k₁ := fun h => hk01 (hπ_inj h)
  -- Propagate `pairKraus g_A v₀ u₀ Z ≠ 0` uniformly to `pairKraus g_A (π k₁) (π k₀) Z ≠ 0`!
  have hProp := multiEdge_edge_diff_pairKraus_proportional_A ctx H hk hBotA hgA huv0 hπne Z
  have hEntImg : pairKraus g_A (π k₁) (π k₀) Z ≠ 0 := by
    intro h0
    rw [h0, smul_zero] at hProp
    exact hEnt0 ((smul_eq_zero.mp hProp).resolve_left hImgEdge)
  have hEntSym : pairKraus g_A (π k₀) (π k₁) Zᴴ ≠ 0 := by
    intro h0
    apply hEntImg
    have h := congrArg Matrix.conjTranspose h0
    simpa [pairKraus, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using h
  exact multiEdge_r4_false_of_entangling_and_monomial_pullback_A ctx H hk hFull hgA hgB
    hk01 hMiss (hMonB k₀).2 (hMonB k₁).2 hEntSym

/-- **ARBITRARY MULTI-EDGE `r_op = 4` NON-AUTOMORPHISM MONOMIAL WORD CLOSURE (`S12-MultiEdge-NonAut-B`, Exact Site-B Mirror):** -/
theorem multiEdge_r4_false_of_word_entangling_and_monomial_nonAut_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g_A g_B : SiteGate B}
    (hInA : LocalLetter.siteA g_A ∈ word) (hInB : LocalLetter.siteB g_B ∈ word)
    {u₀ v₀ : Label B} (huv0 : u₀ ≠ v₀)
    {Z : QMat} (hEnt0 : pairKraus g_B v₀ u₀ Z ≠ 0)
    (π : Label B → Label B)
    (hMonA : ∀ k : Label B, siteBlock g_A (π k) k ≠ 0 ∧ ∀ r : Label B, r ≠ π k → siteBlock g_A r k = 0)
    {k₀ k₁ : Label B} (hk01 : k₀ ≠ k₁) (hMiss : H k₀ k₁ = 0) (hImgEdge : H (π k₁) (π k₀) ≠ 0) :
    False := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  let swapLetter : LocalLetter B → LocalLetter B
    | .siteA g => .siteB g
    | .siteB g => .siteA g
  have hMemSw : ∀ l ∈ word.map swapLetter, l.toMatrix ∈ ctx.swap.G := by
    intro l hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    cases l₀ with
    | siteA g => exact (localLiftB_mem_G_swap_iff ctx g).mpr (hMem _ hl₀)
    | siteB g => exact (localLiftA_mem_G_swap_iff ctx g).mpr (hMem _ hl₀)
  exact multiEdge_r4_false_of_word_entangling_and_monomial_nonAut_A ctx.swap H hkSw
    (by rw [operatorSchmidtRank_swap_eq, hFull]) (word.map swapLetter) hMemSw
    (List.mem_map.mpr ⟨.siteB g_B, hInB, rfl⟩) (List.mem_map.mpr ⟨.siteA g_A, hInA, rfl⟩)
    huv0 hEnt0 π hMonA hk01 hMiss hImgEdge

/-- **ARBITRARY MULTI-EDGE `r_op = 4` AUTOMORPHISM WEIGHT-MISMATCH WORD CLOSURE (`S12-MultiEdge-AutWeight-A`):**
Even when a globally monomial opposite-site gate `g_B ∈ word` IS a graph automorphism of `H` (mapping
edges `(u₁, v₁) ↦ (π u₁, π v₁)` and `(u₂, v₂) ↦ (π u₂, π v₂)`), testing `W = localLiftA g_A * localLiftB g_B`
on the exact edge-difference kernel probe `X_diff = H v₂ u₂ • E_{u₁, v₁} - H v₁ u₁ • E_{u₂, v₂}` yields
`pairKraus g_A (π v₁) (π u₁) Z ⊗ₖ (c₁ • E - c₂ • (Q_L * E * Q_R)) ∈ opKer`; whenever
`Complex.normSq c₁ ≠ Complex.normSq c₂`, Frobenius-norm invertibility injects `pairKraus ≠ 0` directly
into `fullSliceASpan ctx` → **`False`**! -/
theorem multiEdge_r4_false_of_word_entangling_and_monomial_aut_weight_mismatch_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g_A g_B : SiteGate B}
    (hInA : LocalLetter.siteA g_A ∈ word) (hInB : LocalLetter.siteB g_B ∈ word)
    (π : Label B → Label B)
    (hMonB : ∀ k : Label B, siteBlock g_B (π k) k ≠ 0 ∧ ∀ r : Label B, r ≠ π k → siteBlock g_B r k = 0)
    {u₁ v₁ u₂ v₂ : Label B} (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂)
    (hNormNe : Complex.normSq (H v₂ u₂ * H (π v₁) (π u₁)) ≠
      Complex.normSq (H v₁ u₁ * H (π v₂) (π u₂)))
    {Z : QMat} (hEnt : pairKraus g_A (π v₁) (π u₁) Z ≠ 0) :
    False := by
  have hgA : localLiftA g_A ∈ ctx.G := hMem _ hInA
  have hgB : localLiftB g_B ∈ ctx.G := hMem _ hInB
  have hgBU := siteGate_unitary_of_localLiftB_mem_G ctx hgB
  have hBotA : siteASubgroupSpan ctx = ⊥ := by
    have hLe := siteASubgroupSpan_finrank_add_opSchmidtRank_le_four ctx
    rw [hFull] at hLe; exact Submodule.finrank_eq_zero.mp (by omega)
  have hπ_inj : Function.Injective π := by
    intro a b hEq; by_contra hne
    have hZ := (monomial_col_unitary_and_row_zero hgBU.1 hgBU.2 (hMonB a).2).2.2 b (Ne.symm hne)
    rw [hEq] at hZ; exact (hMonB b).1 hZ
  have hπ1 : π u₁ ≠ π v₁ := fun h => h1 (hπ_inj h)
  have hπ2 : π u₂ ≠ π v₂ := fun h => h2 (hπ_inj h)
  -- Kernel membership of `X_diff := H v₂ u₂ • E_{u₁, v₁} - H v₁ u₁ • E_{u₂, v₂}`!
  let X_diff : BusMat B := H v₂ u₂ • Matrix.single u₁ v₁ (1 : ℂ) - H v₁ u₁ • Matrix.single u₂ v₂ (1 : ℂ)
  have hXker : InQuantumShadowKernel ctx.ω.matrix ctx.T X_diff := by
    rw [hk]
    refine ⟨fun i => ?_, ?_⟩
    · simp only [X_diff, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      by_cases hi1 : u₁ = i ∧ v₁ = i
      · exact (h1 (hi1.1.trans hi1.2.symm)).elim
      · by_cases hi2 : u₂ = i ∧ v₂ = i
        · exact (h2 (hi2.1.trans hi2.2.symm)).elim
        · simp [hi1, hi2]
    · have hTrSingle : ∀ a b : Label B, (H * Matrix.single a b (1 : ℂ)).trace = H b a := by
        intro a b
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro k _ hka; simp [Ne.symm hka]
          · simp
        · intro i _ hib
          exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hib]
        · simp
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_smul, hTrSingle u₁ v₁, hTrSingle u₂ v₂, smul_eq_mul, smul_eq_mul]
      ring
  let W : Gate B := localLiftA g_A * localLiftB g_B
  have hWmem : W ∈ ctx.G := ctx.hG_mul _ hgA _ hgB
  have hWk : ∀ p k : Label B, matterBlock W p k = siteBlock g_A p (π k) ⊗ₖ siteBlock g_B (π k) k := by
    intro p k
    rw [matterBlock_mul_eq, Finset.sum_eq_single (π k)]
    · rw [matterBlock_localLiftA_eq, matterBlock_localLiftB_eq, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul]
    · intro r _ hr
      rw [matterBlock_localLiftB_eq, (hMonB k).2 r hr]
      have h0 : (1 : QMat) ⊗ₖ (0 : QMat) = 0 := by ext ⟨_, _⟩ ⟨_, _⟩; simp
      rw [h0, Matrix.mul_zero]
    · simp
  let U1 : QMat := siteBlock g_B (π u₁) u₁
  let V1 : QMat := siteBlock g_B (π v₁) v₁
  let U2 : QMat := siteBlock g_B (π u₂) u₂
  let V2 : QMat := siteBlock g_B (π v₂) v₂
  have hU1 := monomial_col_unitary_and_row_zero hgBU.1 hgBU.2 (hMonB u₁).2
  have hV1 := monomial_col_unitary_and_row_zero hgBU.1 hgBU.2 (hMonB v₁).2
  have hU2 := monomial_col_unitary_and_row_zero hgBU.1 hgBU.2 (hMonB u₂).2
  have hV2 := monomial_col_unitary_and_row_zero hgBU.1 hgBU.2 (hMonB v₂).2
  have hProp := multiEdge_edge_diff_pairKraus_proportional_A ctx H hk hBotA hgA hπ1 hπ2 Z
  -- Linearity of `operatorEffect W X_diff`:
  have hOpLin : ∀ E : QMat,
      (H (π v₁) (π u₁) • (H v₂ u₂ • (pairKraus g_A (π v₁) (π u₁) Z ⊗ₖ (V1ᴴ * E * U1)) -
        H v₁ u₁ • (pairKraus g_A (π v₂) (π u₂) Z ⊗ₖ (V2ᴴ * E * U2)))) ∈ operatorKernelSpan ctx := by
    intro E
    have hMem : operatorEffect W X_diff ((Z ⊗ₖ E) ⊗ₖ (1 : BusMat B)) ∈ operatorKernelSpan ctx :=
      Submodule.subset_span ⟨(⟨W, hWmem⟩, ⟨X_diff, hXker⟩, Z ⊗ₖ E, 0), by simp⟩
    have hEval : operatorEffect W X_diff ((Z ⊗ₖ E) ⊗ₖ (1 : BusMat B)) =
        H v₂ u₂ • (pairKraus g_A (π v₁) (π u₁) Z ⊗ₖ (V1ᴴ * E * U1)) -
        H v₁ u₁ • (pairKraus g_A (π v₂) (π u₂) Z ⊗ₖ (V2ᴴ * E * U2)) := by
      have hSingle : ∀ a b : Label B,
          operatorEffect W (Matrix.single a b (1 : ℂ)) ((Z ⊗ₖ E) ⊗ₖ (1 : BusMat B)) =
            pairKraus g_A (π b) (π a) Z ⊗ₖ ((siteBlock g_B (π b) b)ᴴ * E * siteBlock g_B (π a) a) := by
        intro a b
        rw [operatorEffect_single_eval]
        calc ∑ p : Label B, (matterBlock W p b)ᴴ * (Z ⊗ₖ E) * matterBlock W p a
            = ∑ p : Label B, ((siteBlock g_A p (π b))ᴴ * Z * siteBlock g_A p (π a)) ⊗ₖ
                ((siteBlock g_B (π b) b)ᴴ * E * siteBlock g_B (π a) a) := by
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [hWk p b, hWk p a, Matrix.conjTranspose_kronecker,
                  ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          _ = _ := by
                ext ⟨a1, b1⟩ ⟨a2, b2⟩
                simp only [pairKraus, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
      have hSplit : operatorEffect W X_diff ((Z ⊗ₖ E) ⊗ₖ (1 : BusMat B)) =
          H v₂ u₂ • operatorEffect W (Matrix.single u₁ v₁ (1 : ℂ)) ((Z ⊗ₖ E) ⊗ₖ (1 : BusMat B)) -
          H v₁ u₁ • operatorEffect W (Matrix.single u₂ v₂ (1 : ℂ)) ((Z ⊗ₖ E) ⊗ₖ (1 : BusMat B)) := by
        simp only [operatorEffect, X_diff, Matrix.sub_apply, Matrix.smul_apply, sub_smul,
          smul_assoc, Finset.sum_sub_distrib, Finset.smul_sum]
      rw [hSplit, hSingle u₁ v₁, hSingle u₂ v₂]
    rw [hEval] at hMem
    exact (operatorKernelSpan ctx).smul_mem _ hMem
  -- Substitute `E' := V1 * E * U1ᴴ` to get `pairKraus g_A (π v₁) (π u₁) Z ⊗ₖ (c₁ • E - c₂ • (Q_L * E * Q_R)) ∈ opKer`!
  let c₁ : ℂ := H v₂ u₂ * H (π v₁) (π u₁)
  let c₂ : ℂ := H v₁ u₁ * H (π v₂) (π u₂)
  let Q_L : QMat := V2ᴴ * V1
  let Q_R : QMat := U1ᴴ * U2
  have hQLl : Q_Lᴴ * Q_L = 1 := by
    simp only [Q_L, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V2 V2ᴴ, hV2.2.1, Matrix.one_mul, hV1.1]
  have hQRr : Q_R * Q_Rᴴ = 1 := by
    simp only [Q_R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U2 U2ᴴ, hU2.2.1, Matrix.one_mul, hU1.1]
  have hInSlice : pairKraus g_A (π v₁) (π u₁) Z ∈ fullSliceASpan ctx := by
    intro E_target
    obtain ⟨E, hE⟩ := qmat_linear_diff_unitary_surjective c₁ c₂ hNormNe Q_L Q_R hQLl hQRr E_target
    have hM := hOpLin (V1 * E * U1ᴴ)
    have hV1EU1 : V1ᴴ * (V1 * E * U1ᴴ) * U1 = E := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V1ᴴ V1, hV1.1, Matrix.one_mul, hU1.1, Matrix.mul_one]
    have hV2EU2 : V2ᴴ * (V1 * E * U1ᴴ) * U2 = Q_L * E * Q_R := by
      simp only [Q_L, Q_R, Matrix.mul_assoc]
    rw [hV1EU1, hV2EU2] at hM
    have hFact : H (π v₁) (π u₁) • (H v₂ u₂ • (pairKraus g_A (π v₁) (π u₁) Z ⊗ₖ E) -
        H v₁ u₁ • (pairKraus g_A (π v₂) (π u₂) Z ⊗ₖ (Q_L * E * Q_R))) =
        pairKraus g_A (π v₁) (π u₁) Z ⊗ₖ (c₁ • E - c₂ • (Q_L * E * Q_R)) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      have hPe := congrFun (congrFun hProp a1) a2
      simp only [Matrix.smul_apply, smul_eq_mul] at hPe
      simp only [c₁, c₂, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
      linear_combination -(H v₁ u₁ * (Q_L * E * Q_R) b1 b2) * hPe.symm
    dsimp only at hE
    rw [hFact, hE] at hM
    exact hM
  exact ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceA ctx hFull hInSlice hEnt

/-- **ARBITRARY MULTI-EDGE `r_op = 4` AUTOMORPHISM WEIGHT-MISMATCH WORD CLOSURE (`S12-MultiEdge-AutWeight-B`, Exact Site-B Mirror):** -/
theorem multiEdge_r4_false_of_word_entangling_and_monomial_aut_weight_mismatch_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g_A g_B : SiteGate B}
    (hInA : LocalLetter.siteA g_A ∈ word) (hInB : LocalLetter.siteB g_B ∈ word)
    (π : Label B → Label B)
    (hMonA : ∀ k : Label B, siteBlock g_A (π k) k ≠ 0 ∧ ∀ r : Label B, r ≠ π k → siteBlock g_A r k = 0)
    {u₁ v₁ u₂ v₂ : Label B} (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂)
    (hNormNe : Complex.normSq (H v₂ u₂ * H (π v₁) (π u₁)) ≠
      Complex.normSq (H v₁ u₁ * H (π v₂) (π u₂)))
    {Z : QMat} (hEnt : pairKraus g_B (π v₁) (π u₁) Z ≠ 0) :
    False := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  let swapLetter : LocalLetter B → LocalLetter B
    | .siteA g => .siteB g
    | .siteB g => .siteA g
  have hMemSw : ∀ l ∈ word.map swapLetter, l.toMatrix ∈ ctx.swap.G := by
    intro l hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    cases l₀ with
    | siteA g => exact (localLiftB_mem_G_swap_iff ctx g).mpr (hMem _ hl₀)
    | siteB g => exact (localLiftA_mem_G_swap_iff ctx g).mpr (hMem _ hl₀)
  exact multiEdge_r4_false_of_word_entangling_and_monomial_aut_weight_mismatch_A ctx.swap H hkSw
    (by rw [operatorSchmidtRank_swap_eq, hFull]) (word.map swapLetter) hMemSw
    (List.mem_map.mpr ⟨.siteB g_B, hInB, rfl⟩) (List.mem_map.mpr ⟨.siteA g_A, hInA, rfl⟩)
    π hMonA h1 h2 hNormNe hEnt

/-- **ARBITRARY MULTI-EDGE ISOLATED CROSS-ORDER EDGE NON-RESONANT MIXED-COL CLOSURE (`S12-MultiEdge-IsoCross-A`, Covers `m * K_2`, ZERO `hSingle`!):** -/
theorem multiEdge_r4_false_of_isolated_cross_edge_nonresonant_mixed_col_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBotA : siteASubgroupSpan ctx = ⊥)
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g : SiteGate B} (hIn : LocalLetter.siteA g ∈ word)
    {x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1)
    (hCompIn : ∀ p : Label B, p ≠ x → p ≠ y → H p x = 0)
    (k₀ : Label B)
    (hIsoOut : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0)
    (hIsoIn : ∀ r : Label B, r ≠ k₀ → H r k₀ = 0)
    (hxk : siteBlock g x k₀ ≠ 0) (hyk : siteBlock g y k₀ ≠ 0)
    {r : Label B} (hrk : r ≠ k₀) (hIsoR : ∀ q : Label B, q ≠ r → H r q = 0)
    (hxr : siteBlock g x r ≠ 0)
    (U_A U_B : QMat) (α β : Qubit → ℂ)
    (hUAl : U_Aᴴ * U_A = 1) (hUAr : U_A * U_Aᴴ = 1)
    (hUBl : U_Bᴴ * U_B = 1) (hUBr : U_B * U_Bᴴ = 1)
    (hCA : U_Aᴴ * relativeClockA ctx * U_A = Matrix.diagonal α)
    (hCB : U_Bᴴ * relativeClockB ctx * U_B = Matrix.diagonal β)
    (hNonRes1 : α 0 * star (α 1) ≠ β 0 * star (β 1))
    (hNonRes2 : α 0 * star (α 1) ≠ β 1 * star (β 0)) :
    False := by
  have hg : localLiftA g ∈ ctx.G := hMem _ hIn
  obtain ⟨u, U, hUl, hUr, hCol⟩ :=
    multiEdge_siteASubgroupSpan_eq_bot_isolated_colFactored ctx H hk hBotA hg k₀ hIsoOut
  have hux : u x ≠ 0 := fun h0 => hxk (by rw [hCol x, h0, zero_smul])
  have huy : u y ≠ 0 := fun h0 => hyk (by rw [hCol y, h0, zero_smul])
  have hClique := (isolatedRow_and_isolatedCol_clique_of_siteASubgroupSpan_eq_bot
    ctx H hk hBotA hg).2 k₀ hIsoOut
  have hSupp : ∀ p : Label B, p ≠ x → p ≠ y → siteBlock g p k₀ = 0 := fun p hpx hpy =>
    (hClique x p (Ne.symm hpx) (hCompIn p hpx hpy)).resolve_left hxk
  have hInvA := mixed_isolated_col_rightInv_of_second_isolated_col_A ctx H hk hBotA hg hIsoR hxr
  exact mixed_isolated_col_false_of_nonresonant_clocks_any_rank_A ctx H hk hg hx hy k₀ hIsoIn
    u U hUl hUr hux huy (hCol x) (hCol y) hSupp hrk hInvA U_A U_B α β hUAl hUAr hUBl hUBr
    hCA hCB hNonRes1 hNonRes2

/-- **ARBITRARY MULTI-EDGE ISOLATED CROSS-ORDER EDGE NON-RESONANT MIXED-COL CLOSURE (`S12-MultiEdge-IsoCross-B`, Exact Site-B Mirror):** -/
theorem multiEdge_r4_false_of_isolated_cross_edge_nonresonant_mixed_col_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBotB : siteBSubgroupSpan ctx = ⊥)
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g : SiteGate B} (hIn : LocalLetter.siteB g ∈ word)
    {x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1)
    (hCompIn : ∀ p : Label B, p ≠ x → p ≠ y → H p x = 0)
    (k₀ : Label B)
    (hIsoOut : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0)
    (hIsoIn : ∀ r : Label B, r ≠ k₀ → H r k₀ = 0)
    (hxk : siteBlock g x k₀ ≠ 0) (hyk : siteBlock g y k₀ ≠ 0)
    {r : Label B} (hrk : r ≠ k₀) (hIsoR : ∀ q : Label B, q ≠ r → H r q = 0)
    (hxr : siteBlock g x r ≠ 0)
    (U_A U_B : QMat) (α β : Qubit → ℂ)
    (hUAl : U_Aᴴ * U_A = 1) (hUAr : U_A * U_Aᴴ = 1)
    (hUBl : U_Bᴴ * U_B = 1) (hUBr : U_B * U_Bᴴ = 1)
    (hCA : U_Aᴴ * relativeClockA ctx * U_A = Matrix.diagonal α)
    (hCB : U_Bᴴ * relativeClockB ctx * U_B = Matrix.diagonal β)
    (hNonRes1 : α 0 * star (α 1) ≠ β 0 * star (β 1))
    (hNonRes2 : α 0 * star (α 1) ≠ β 1 * star (β 0)) :
    False := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  let swapLetter : LocalLetter B → LocalLetter B
    | .siteA g => .siteB g
    | .siteB g => .siteA g
  have hMemSw : ∀ l ∈ word.map swapLetter, l.toMatrix ∈ ctx.swap.G := by
    intro l hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    cases l₀ with
    | siteA g => exact (localLiftB_mem_G_swap_iff ctx g).mpr (hMem _ hl₀)
    | siteB g => exact (localLiftA_mem_G_swap_iff ctx g).mpr (hMem _ hl₀)
  have hNR1 : β 0 * star (β 1) ≠ α 0 * star (α 1) := Ne.symm hNonRes1
  have hNR2 : β 0 * star (β 1) ≠ α 1 * star (α 0) := by
    intro hEq
    apply hNonRes2
    have hStar := congrArg star hEq
    simpa [mul_comm] using hStar.symm
  exact multiEdge_r4_false_of_isolated_cross_edge_nonresonant_mixed_col_A ctx.swap H hkSw hBotB
    (word.map swapLetter) hMemSw (List.mem_map.mpr ⟨.siteB g, hIn, rfl⟩) hx hy hCompIn k₀
    hIsoOut hIsoIn hxk hyk hrk hIsoR hxr U_B U_A β α hUBl hUBr hUAl hUAr hCB hCA hNR1 hNR2

end MultiEdgeR4WordExtract

/-! ## Section 5: Standalone Chart-Level `11/1000` Consumer Returns (ZERO `hBranch`, ZERO `hNe`) -/

section StandaloneConsumerReturns

/-- **STANDALONE CONSUMER RETURN (All-Rank `r_op ∈ {1, 2, 3, 4}` Non-Resonant Mixed-Isolated-Col A → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_mixed_isolated_col_nonresonant_any_rank_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate (Fin rest)} (hg : localLiftA g ∈ ctx.G)
    {x y : Label (Fin rest)} (hx : x.1 = 0) (hy : y.1 = 1)
    (k₀ : Label (Fin rest)) (hIsoIn : ∀ r : Label (Fin rest), r ≠ k₀ → H r k₀ = 0)
    (u : Label (Fin rest) → ℂ) (U : QMat) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hux : u x ≠ 0) (huy : u y ≠ 0)
    (hColX : siteBlock g x k₀ = u x • U) (hColY : siteBlock g y k₀ = u y • U)
    (hSupp : ∀ p : Label (Fin rest), p ≠ x → p ≠ y → siteBlock g p k₀ = 0)
    {r : Label (Fin rest)} (hrk : r ≠ k₀)
    (hInvA : ∃ Ainv : QMat, (siteBlock g x r)ᴴ * Ainv = 1)
    (U_A U_B : QMat) (α β : Qubit → ℂ)
    (hUAl : U_Aᴴ * U_A = 1) (hUAr : U_A * U_Aᴴ = 1)
    (hUBl : U_Bᴴ * U_B = 1) (hUBr : U_B * U_Bᴴ = 1)
    (hCA : U_Aᴴ * relativeClockA ctx * U_A = Matrix.diagonal α)
    (hCB : U_Bᴴ * relativeClockB ctx * U_B = Matrix.diagonal β)
    (hNonRes1 : α 0 * star (α 1) ≠ β 0 * star (β 1))
    (hNonRes2 : α 0 * star (α 1) ≠ β 1 * star (β 0)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (mixed_isolated_col_false_of_nonresonant_clocks_any_rank_A ctx H hk hg hx hy k₀ hIsoIn u U hUl hUr
    hux huy hColX hColY hSupp hrk hInvA U_A U_B α β hUAl hUAr hUBl hUBr hCA hCB hNonRes1 hNonRes2).elim

/-- **STANDALONE CONSUMER RETURN (All-Rank `r_op ∈ {1, 2, 3, 4}` Non-Resonant Mixed-Isolated-Col B → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_mixed_isolated_col_nonresonant_any_rank_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate (Fin rest)} (hg : localLiftB g ∈ ctx.G)
    {x y : Label (Fin rest)} (hx : x.1 = 0) (hy : y.1 = 1)
    (k₀ : Label (Fin rest)) (hIsoIn : ∀ r : Label (Fin rest), r ≠ k₀ → H r k₀ = 0)
    (u : Label (Fin rest) → ℂ) (U : QMat) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hux : u x ≠ 0) (huy : u y ≠ 0)
    (hColX : siteBlock g x k₀ = u x • U) (hColY : siteBlock g y k₀ = u y • U)
    (hSupp : ∀ p : Label (Fin rest), p ≠ x → p ≠ y → siteBlock g p k₀ = 0)
    {r : Label (Fin rest)} (hrk : r ≠ k₀)
    (hInvB : ∃ Binv : QMat, (siteBlock g x r)ᴴ * Binv = 1)
    (U_A U_B : QMat) (α β : Qubit → ℂ)
    (hUAl : U_Aᴴ * U_A = 1) (hUAr : U_A * U_Aᴴ = 1)
    (hUBl : U_Bᴴ * U_B = 1) (hUBr : U_B * U_Bᴴ = 1)
    (hCA : U_Aᴴ * relativeClockA ctx * U_A = Matrix.diagonal α)
    (hCB : U_Bᴴ * relativeClockB ctx * U_B = Matrix.diagonal β)
    (hNonRes1 : α 0 * star (α 1) ≠ β 0 * star (β 1))
    (hNonRes2 : α 0 * star (α 1) ≠ β 1 * star (β 0)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (mixed_isolated_col_false_of_nonresonant_clocks_any_rank_B ctx H hk hg hx hy k₀ hIsoIn u U hUl hUr
    hux huy hColX hColY hSupp hrk hInvB U_A U_B α β hUAl hUAr hUBl hUBr hCA hCB hNonRes1 hNonRes2).elim

/-- **STANDALONE CONSUMER RETURN (Unified ALL-Clock `r_op = 3` Word Closure A — Commuting & Non-Commuting → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_r3_all_clocks_word_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hR3 : operatorSchmidtRank ctx = 3)
    (U : QMat) (lam : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LA 0 * U = Matrix.diagonal lam)
    (word : List (LocalLetter (Fin rest)))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g₁ g₂ : SiteGate (Fin rest)}
    (hIn1 : LocalLetter.siteA g₁ ∈ word) (hIn2 : LocalLetter.siteA g₂ ∈ word)
    {i₁ j₁ i₂ j₂ : Label (Fin rest)}
    (h1ne : i₁ ≠ j₁) (h1miss : H j₁ i₁ = 0) (hi1 : i₁.1 = 0) (hj1 : j₁.1 = 0)
    (h2ne : i₂ ≠ j₂) (h2miss : H j₂ i₂ = 0) (hi2 : i₂.1 = 0) (hj2 : j₂.1 = 1)
    {Z₁ Z₂ : QMat} (hEnt1 : pairKraus g₁ j₁ i₁ Z₁ ≠ 0) (hEnt2 : pairKraus g₂ j₂ i₂ Z₂ ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (r3_all_clocks_false_of_word_same_and_cross_nonEdge_A ctx H hk hR3 U lam hUl hUr hD0 word hMem
    hIn1 hIn2 h1ne h1miss hi1 hj1 h2ne h2miss hi2 hj2 hEnt1 hEnt2).elim

/-- **STANDALONE CONSUMER RETURN (Unified ALL-Clock `r_op = 3` Word Closure B — Commuting & Non-Commuting → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_r3_all_clocks_word_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hR3 : operatorSchmidtRank ctx = 3)
    (U : QMat) (lam : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LB 0 * U = Matrix.diagonal lam)
    (word : List (LocalLetter (Fin rest)))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g₁ g₂ : SiteGate (Fin rest)}
    (hIn1 : LocalLetter.siteB g₁ ∈ word) (hIn2 : LocalLetter.siteB g₂ ∈ word)
    {i₁ j₁ i₂ j₂ : Label (Fin rest)}
    (h1ne : i₁ ≠ j₁) (h1miss : H j₁ i₁ = 0) (hi1 : i₁.1 = 0) (hj1 : j₁.1 = 0)
    (h2ne : i₂ ≠ j₂) (h2miss : H j₂ i₂ = 0) (hi2 : i₂.1 = 0) (hj2 : j₂.1 = 1)
    {Z₁ Z₂ : QMat} (hEnt1 : pairKraus g₁ j₁ i₁ Z₁ ≠ 0) (hEnt2 : pairKraus g₂ j₂ i₂ Z₂ ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (r3_all_clocks_false_of_word_same_and_cross_nonEdge_B ctx H hk hR3 U lam hUl hUr hD0 word hMem
    hIn1 hIn2 h1ne h1miss hi1 hj1 h2ne h2miss hi2 hj2 hEnt1 hEnt2).elim

/-- **STANDALONE CONSUMER RETURN (100% Unconditional ALL-Clock Single-Site `r_op = 4` A → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_singleSite_r4_uncond_A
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
    {g : SiteGate (Fin rest)} (hT : ctx.T = localLiftA g) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (singleSite_r4_uncond_false_A ctx H hd hn hk K f hCompare x y hx hy he hSingle hFull hT).elim

/-- **STANDALONE CONSUMER RETURN (100% Unconditional ALL-Clock Single-Site `r_op = 4` B → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_singleSite_r4_uncond_B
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
    {g : SiteGate (Fin rest)} (hT : ctx.T = localLiftB g) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (singleSite_r4_uncond_false_B ctx H hd hn hk K f hCompare x y hx hy he hSingle hFull hT).elim

/-- **STANDALONE CONSUMER RETURN (All-Clock Single-Edge `r_op = 4` Mixed-Col + Monomial-Escape A → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_singleEdge_r4_all_clocks_monomial_escape_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label (Fin rest)) (hxy : x ≠ y) (he : H x y ≠ 0)
    (hSingle : ∀ a b : Label (Fin rest), H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hFull : operatorSchmidtRank ctx = 4)
    (word : List (LocalLetter (Fin rest)))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g_A g_B : SiteGate (Fin rest)}
    (hInA : LocalLetter.siteA g_A ∈ word) (hInB : LocalLetter.siteB g_B ∈ word)
    (hMixA : ¬ LetterNoMixedIsolatedCol x y (.siteA g_A))
    (hMonB : IsGloballyMonomialSiteGate g_B)
    (hEscB : ¬ LetterPreservesSet ({x, y} : Set (Label (Fin rest))) (.siteB g_B)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (singleEdge_r4_all_clocks_false_of_word_mixed_col_and_oppSite_monomial_escape_A ctx H hk
    x y hxy he hSingle hFull word hMem hInA hInB hMixA hMonB hEscB).elim

/-- **STANDALONE CONSUMER RETURN (All-Clock Single-Edge `r_op = 4` Mixed-Col + Monomial-Escape B → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_singleEdge_r4_all_clocks_monomial_escape_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label (Fin rest)) (hxy : x ≠ y) (he : H x y ≠ 0)
    (hSingle : ∀ a b : Label (Fin rest), H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hFull : operatorSchmidtRank ctx = 4)
    (word : List (LocalLetter (Fin rest)))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g_A g_B : SiteGate (Fin rest)}
    (hInA : LocalLetter.siteA g_A ∈ word) (hInB : LocalLetter.siteB g_B ∈ word)
    (hMixB : ¬ LetterNoMixedIsolatedCol x y (.siteB g_B))
    (hMonA : IsGloballyMonomialSiteGate g_A)
    (hEscA : ¬ LetterPreservesSet ({x, y} : Set (Label (Fin rest))) (.siteA g_A)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (singleEdge_r4_all_clocks_false_of_word_mixed_col_and_oppSite_monomial_escape_B ctx H hk
    x y hxy he hSingle hFull word hMem hInA hInB hMixB hMonA hEscA).elim

/-- **STANDALONE CONSUMER RETURN (All-Clock, All-Rank Anti-Diagonal Block-Ratio A → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_mixed_isolated_col_antidiag_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate (Fin rest)} (hg : localLiftA g ∈ ctx.G)
    {x y : Label (Fin rest)} (hx : x.1 = 0) (hy : y.1 = 1)
    (k₀ : Label (Fin rest)) (hIsoIn : ∀ r : Label (Fin rest), r ≠ k₀ → H r k₀ = 0)
    (u : Label (Fin rest) → ℂ) (U : QMat) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hux : u x ≠ 0) (huy : u y ≠ 0)
    (hColX : siteBlock g x k₀ = u x • U) (hColY : siteBlock g y k₀ = u y • U)
    (hSupp : ∀ p : Label (Fin rest), p ≠ x → p ≠ y → siteBlock g p k₀ = 0)
    {r : Label (Fin rest)} (hrk : r ≠ k₀)
    (Ainv : QMat) (hAinv : (siteBlock g x r)ᴴ * Ainv = 1)
    (U_A : QMat) (α : Qubit → ℂ)
    (hUAl : U_Aᴴ * U_A = 1) (hUAr : U_A * U_Aᴴ = 1)
    (hCA : U_Aᴴ * relativeClockA ctx * U_A = Matrix.diagonal α)
    (hDiag00 : (U_Aᴴ * (Ainv * Uᴴ) * U_A) 0 0 = 0)
    (hDiag11 : (U_Aᴴ * (Ainv * Uᴴ) * U_A) 1 1 = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (mixed_isolated_col_all_clocks_false_of_antidiag_block_ratio_A ctx H hk hg hx hy k₀ hIsoIn u U hUl hUr
    hux huy hColX hColY hSupp hrk Ainv hAinv U_A α hUAl hUAr hCA hDiag00 hDiag11).elim

/-- **STANDALONE CONSUMER RETURN (All-Clock, All-Rank Anti-Diagonal Block-Ratio B → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_mixed_isolated_col_antidiag_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate (Fin rest)} (hg : localLiftB g ∈ ctx.G)
    {x y : Label (Fin rest)} (hx : x.1 = 0) (hy : y.1 = 1)
    (k₀ : Label (Fin rest)) (hIsoIn : ∀ r : Label (Fin rest), r ≠ k₀ → H r k₀ = 0)
    (u : Label (Fin rest) → ℂ) (U : QMat) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hux : u x ≠ 0) (huy : u y ≠ 0)
    (hColX : siteBlock g x k₀ = u x • U) (hColY : siteBlock g y k₀ = u y • U)
    (hSupp : ∀ p : Label (Fin rest), p ≠ x → p ≠ y → siteBlock g p k₀ = 0)
    {r : Label (Fin rest)} (hrk : r ≠ k₀)
    (Binv : QMat) (hBinv : (siteBlock g x r)ᴴ * Binv = 1)
    (U_B : QMat) (β : Qubit → ℂ)
    (hUBl : U_Bᴴ * U_B = 1) (hUBr : U_B * U_Bᴴ = 1)
    (hCB : U_Bᴴ * relativeClockB ctx * U_B = Matrix.diagonal β)
    (hDiag00 : (U_Bᴴ * (Binv * Uᴴ) * U_B) 0 0 = 0)
    (hDiag11 : (U_Bᴴ * (Binv * Uᴴ) * U_B) 1 1 = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (mixed_isolated_col_all_clocks_false_of_antidiag_block_ratio_B ctx H hk hg hx hy k₀ hIsoIn u U hUl hUr
    hux huy hColX hColY hSupp hrk Binv hBinv U_B β hUBl hUBr hCB hDiag00 hDiag11).elim

/-- **STANDALONE CONSUMER RETURN (Multi-Edge `r_op = 4` Non-Automorphism Monomial Word A → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_multiEdge_r4_word_nonAut_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (word : List (LocalLetter (Fin rest)))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g_A g_B : SiteGate (Fin rest)}
    (hInA : LocalLetter.siteA g_A ∈ word) (hInB : LocalLetter.siteB g_B ∈ word)
    {u₀ v₀ : Label (Fin rest)} (huv0 : u₀ ≠ v₀)
    {Z : QMat} (hEnt0 : pairKraus g_A v₀ u₀ Z ≠ 0)
    (π : Label (Fin rest) → Label (Fin rest))
    (hMonB : ∀ k : Label (Fin rest), siteBlock g_B (π k) k ≠ 0 ∧ ∀ r : Label (Fin rest), r ≠ π k → siteBlock g_B r k = 0)
    {k₀ k₁ : Label (Fin rest)} (hk01 : k₀ ≠ k₁) (hMiss : H k₀ k₁ = 0) (hImgEdge : H (π k₁) (π k₀) ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (multiEdge_r4_false_of_word_entangling_and_monomial_nonAut_A ctx H hk hFull word hMem
    hInA hInB huv0 hEnt0 π hMonB hk01 hMiss hImgEdge).elim

/-- **STANDALONE CONSUMER RETURN (Multi-Edge `r_op = 4` Non-Automorphism Monomial Word B → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_multiEdge_r4_word_nonAut_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (word : List (LocalLetter (Fin rest)))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g_A g_B : SiteGate (Fin rest)}
    (hInA : LocalLetter.siteA g_A ∈ word) (hInB : LocalLetter.siteB g_B ∈ word)
    {u₀ v₀ : Label (Fin rest)} (huv0 : u₀ ≠ v₀)
    {Z : QMat} (hEnt0 : pairKraus g_B v₀ u₀ Z ≠ 0)
    (π : Label (Fin rest) → Label (Fin rest))
    (hMonA : ∀ k : Label (Fin rest), siteBlock g_A (π k) k ≠ 0 ∧ ∀ r : Label (Fin rest), r ≠ π k → siteBlock g_A r k = 0)
    {k₀ k₁ : Label (Fin rest)} (hk01 : k₀ ≠ k₁) (hMiss : H k₀ k₁ = 0) (hImgEdge : H (π k₁) (π k₀) ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (multiEdge_r4_false_of_word_entangling_and_monomial_nonAut_B ctx H hk hFull word hMem
    hInA hInB huv0 hEnt0 π hMonA hk01 hMiss hImgEdge).elim

/-- **STANDALONE CONSUMER RETURN (Multi-Edge `r_op = 4` Automorphism Weight-Mismatch Word A → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_multiEdge_r4_word_aut_weight_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (word : List (LocalLetter (Fin rest)))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g_A g_B : SiteGate (Fin rest)}
    (hInA : LocalLetter.siteA g_A ∈ word) (hInB : LocalLetter.siteB g_B ∈ word)
    (π : Label (Fin rest) → Label (Fin rest))
    (hMonB : ∀ k : Label (Fin rest), siteBlock g_B (π k) k ≠ 0 ∧ ∀ r : Label (Fin rest), r ≠ π k → siteBlock g_B r k = 0)
    {u₁ v₁ u₂ v₂ : Label (Fin rest)} (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂)
    (hNormNe : Complex.normSq (H v₂ u₂ * H (π v₁) (π u₁)) ≠
      Complex.normSq (H v₁ u₁ * H (π v₂) (π u₂)))
    {Z : QMat} (hEnt : pairKraus g_A (π v₁) (π u₁) Z ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (multiEdge_r4_false_of_word_entangling_and_monomial_aut_weight_mismatch_A ctx H hk hFull word hMem
    hInA hInB π hMonB h1 h2 hNormNe hEnt).elim

/-- **STANDALONE CONSUMER RETURN (Multi-Edge `r_op = 4` Automorphism Weight-Mismatch Word B → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_multiEdge_r4_word_aut_weight_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (word : List (LocalLetter (Fin rest)))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    {g_A g_B : SiteGate (Fin rest)}
    (hInA : LocalLetter.siteA g_A ∈ word) (hInB : LocalLetter.siteB g_B ∈ word)
    (π : Label (Fin rest) → Label (Fin rest))
    (hMonA : ∀ k : Label (Fin rest), siteBlock g_A (π k) k ≠ 0 ∧ ∀ r : Label (Fin rest), r ≠ π k → siteBlock g_A r k = 0)
    {u₁ v₁ u₂ v₂ : Label (Fin rest)} (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂)
    (hNormNe : Complex.normSq (H v₂ u₂ * H (π v₁) (π u₁)) ≠
      Complex.normSq (H v₁ u₁ * H (π v₂) (π u₂)))
    {Z : QMat} (hEnt : pairKraus g_B (π v₁) (π u₁) Z ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (multiEdge_r4_false_of_word_entangling_and_monomial_aut_weight_mismatch_B ctx H hk hFull word hMem
    hInA hInB π hMonA h1 h2 hNormNe hEnt).elim

end StandaloneConsumerReturns

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIWordExtractClose
