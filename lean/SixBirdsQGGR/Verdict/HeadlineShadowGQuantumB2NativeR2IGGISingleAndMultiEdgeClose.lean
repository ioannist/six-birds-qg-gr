import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIUniformExit

/-! # Operator-Schmidt Symmetry, Commuting-Clock Off-Diagonal Vandermonde (`S7-Clock-Comm-OffDiag`), General Multi-Edge `S8` Structure, and Intrinsic Single/Multi-Edge `r_op = 4` + `S6-WordPreserve` Unconditional Closures for `V2.V.ROWS.Q.2.IGGI_A`

**Wave:** `WAVE-20261202C-IGGI-A-SINGLE-EDGE-AND-MULTIEDGE-CLOSE-NEON` (Round 5)
**Leaf:** `V2.V.ROWS.Q.2.IGGI_A` (`w = 8.0`)
**Route:** `ROUTE-IGGI-A-SIGNED-CLOCK-CAPTURE`

## Architecture & Scope (ZERO Custom `hBranch` Wrapper Callbacks, ZERO Standalone `D_A` / `D_B`)

Thin child module of frozen Module #165 (`HeadlineShadowGQuantumB2NativeR2IGGIUniformExit.lean`) delivering:
1. **Section 1 — Canonical Operator-Schmidt Swap Symmetry & Same-Order Commuting-Clock Off-Diagonal Vandermonde (`S7-Clock-Comm-OffDiag`):**
   - `operatorSchmidtRank_swap_eq`: exact `operatorSchmidtRank ctx.swap = operatorSchmidtRank ctx`
     (via explicit `4 × 4` pairing matrix transpose rank equality `Matrix.rank_transpose`), unifying
     Site-A and Site-B rank-nullity (`S7-Rank-B` and `S7-Full-B` directly on `operatorSchmidtRank ctx`).
   - `ctx_false_of_commuting_clock_sameOrder_offDiag_A` & `_B`: for commuting clocks `(U, α, β)`
     and ANY `M : QMat` whose same-order `D^n`-conjugation orbit `((LA c)^n)ᴴ * M * (LA c)^n` lies in
     `fullSliceASpan ctx` (`c = 0` or `c = 1`), if EITHER `(Uᴴ * M * U) 1 0 ≠ 0` OR `(Uᴴ * M * U) 0 1 ≠ 0`,
     3-point Vandermonde on `{1, γ, γ⁻¹}` (`γ = α₁ / α₀ ∉ {1, -1}`) isolates `eigenUnit U 1 0`
     (or `eigenUnit (U * X₂) 1 0`) into `fullSliceASpan ctx` → **`False` FOR EVERY `ω` (`r_op = 1, 2, 3, 4`)**!
     Combined with Module #165's `S7-Clock-Comm-Diag`, this classifies ALL surviving commuting-clock
     `D^n`-invariant matrices to rank-1 diagonal (`eigenUnit U 0 0` or `eigenUnit U 1 1`).

2. **Section 2 — General Multi-Edge Codimension-1 `S8` Structure Theorems (`siteASubgroupSpan = ⊥` for ARBITRARY `H`):**
   - `siteASubgroupSpan_eq_bot_implies_edge_proportional`: for ARBITRARY multi-edge codimension-1 `H`
     (`∀ i, H i i = 0`, `hk`), `siteASubgroupSpan ctx = ⊥` forces exact proportionality
     `H i₂ j₂ • pairKraus g i₁ j₁ Z = H i₁ j₁ • pairKraus g i₂ j₂ Z` for ALL `i₁ ≠ j₁, i₂ ≠ j₂`.
   - `multiEdge_siteASubgroupSpan_eq_bot_global_colFactored_of_one_edge_zero` & Site-B mirror:
     if `pairKraus g x₀ y₀ = 0` on **JUST ONE** edge `H x₀ y₀ ≠ 0` of arbitrary multi-edge `H`, then
     `pairKraus g i j = 0` for ALL `i ≠ j` and **`g` is GLOBALLY unitarily column-factored at EVERY label `k : Label B`**!
   - `multiEdge_siteASubgroupSpan_eq_bot_component_finrank_eq` &
     `multiEdge_siteASubgroupSpan_eq_bot_isolated_colFactored` & Site-B mirrors:
     exact component dimension saturation `finrank (⨆ i ∈ S, colSpace g i) = S.card` for every
     `H`-disconnected subset `S`, forcing unitary column factorization at EVERY isolated vertex of
     arbitrary multi-edge `H`!

3. **Section 3 — Intrinsic Single-Edge & Multi-Edge `r_op = 4` Closures (ZERO Manual `HasFactoredColumn` / `u_i, U_i`) & Arbitrary-Word `S6-WordPreserve`:**
   - `singleEdge_r4_false_of_nonEdge_crossEffect_nonzero_A` & `_B`: automatically splits on
     `siteBSubgroupSpan ctx = ⊥` vs `≠ ⊥`, derives unitary factored columns at non-edges via `S8`,
     and closes `operatorSchmidtRank ctx = 4` unconditionally whenever `operatorEffect (L_A(g_A) * L_B(g_B)) (E_{i, j}) (M ⊗ 1) ≠ 0`!
   - `multiEdge_r4_false_of_zeroCollapse_crossEffect_nonzero_A` & `_B`: works for **ARBITRARY multi-edge `H`**
     and ANY non-edge `(i, j)` (INCLUDING `i = x₀, j ∉ {x₀, y₀}`!), automatically deriving global
     column factorization via `S8-MultiEdge-ZeroCollapse` and closing `SA0_SB0_*_r4` intrinsically!
   - `singleEdge_false_of_all_letters_preserve_edge` (`S6-WordPreserve`): by induction on arbitrary-length
     `word : List (LocalLetter B)`, if every letter preserves the cross-order edge `{x, y}`, then
     `ctx.T = localCircuit word` preserves `{x, y}` → **`False` UNCONDITIONALLY** (arbitrary `|B|`, arbitrary `ω`)!

4. **Section 4 — Standalone Unconditional Chart-Level Consumer Returns (`11/1000`, ZERO `hBranch`!).**
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGISingleAndMultiEdgeClose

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

open private matterBlock from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private inQuantumShadowKernel_swap_iff from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private qctx_swap_swap swapWholeMatrix_localLiftA swapWholeMatrix_localLiftB
  localLiftA_mem_G_swap_iff localLiftB_mem_G_swap_iff
  operatorEffect_matter_eq_sum_ue one_le_finrank_colSpace
  sum_finrank_le_card_of_pairwise_orthog hasFactoredColumn_of_finrank_colSpace_eq_one from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIUniformExit

private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)

/-! ## Section 1: Exact Operator-Schmidt Swap Symmetry & Same-Order Commuting-Clock Off-Diagonal Vandermonde (`S7-Clock-Comm-OffDiag`) -/

section OpSchmidtSymAndSameOrderVandermonde

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Explicit `4 × 4` bipartite pairing matrix `P(ctx)_{(a₁,a₂),(b₁,b₂)} = Tr(ctx.ω * (E_{a₁,a₂} ⊗ E_{b₁,b₂}))`. -/
private def marginalPairingMatrix (ctx : QuantumContext B) :
    CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  Matrix.of fun p q =>
    (ctx.ω.matrix * (Matrix.single p.1 p.2 (1 : ℂ) ⊗ₖ Matrix.single q.1 q.2 (1 : ℂ))).trace

/-- Exact transpose relation `marginalPairingMatrix ctx.swap = (marginalPairingMatrix ctx)ᵀ`. -/
private theorem marginalPairingMatrix_swap (ctx : QuantumContext B) :
    marginalPairingMatrix ctx.swap = (marginalPairingMatrix ctx)ᵀ := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp only [marginalPairingMatrix, Matrix.transpose_apply, Matrix.of_apply]
  change (swapPathMatrix ctx.ω.matrix *
      (Matrix.single a1 a2 (1 : ℂ) ⊗ₖ Matrix.single b1 b2 (1 : ℂ))).trace =
    (ctx.ω.matrix * (Matrix.single b1 b2 (1 : ℂ) ⊗ₖ Matrix.single a1 a2 (1 : ℂ))).trace
  have hSwapProd :
      swapPathMatrix (ctx.ω.matrix * (Matrix.single b1 b2 (1 : ℂ) ⊗ₖ Matrix.single a1 a2 (1 : ℂ))) =
        swapPathMatrix ctx.ω.matrix *
          (Matrix.single a1 a2 (1 : ℂ) ⊗ₖ Matrix.single b1 b2 (1 : ℂ)) := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    simp only [swapPathMatrix, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.single_apply]
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_comm]
    refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
    simp [mul_comm]
  rw [← hSwapProd]
  simp only [Matrix.trace, Matrix.diag_apply, swapPathMatrix, Matrix.submatrix_apply,
    Equiv.prodComm_apply]
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_comm]
  simp only [Prod.swap_prod_mk]

/-- `operatorSchmidtRank ctx = (marginalPairingMatrix ctx)ᵀ.rank` (and hence `= (marginalPairingMatrix ctx).rank`). -/
private theorem operatorSchmidtRank_eq_pairingMatrix_rank (ctx : QuantumContext B) :
    operatorSchmidtRank ctx = (marginalPairingMatrix ctx).rank := by
  let e1 : QMat ≃ₗ[ℂ] ((Qubit × Qubit) → ℂ) :=
    { toFun := fun M p => M p.1 p.2
      invFun := fun v => Matrix.of fun a b => v (a, b)
      left_inv := fun M => by ext a b; rfl
      right_inv := fun v => by ext ⟨a, b⟩; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e2 : (QMat →ₗ[ℂ] ℂ) ≃ₗ[ℂ] ((Qubit × Qubit) → ℂ) :=
    { toFun := fun f q => f (Matrix.single q.1 q.2 (1 : ℂ))
      invFun := fun w =>
        { toFun := fun E => ∑ q : Qubit × Qubit, E q.1 q.2 * w q
          map_add' := fun E₁ E₂ => by
            simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c E => by
            simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring }
      left_inv := fun f => by
        ext E
        have hE : E = ∑ q : Qubit × Qubit, E q.1 q.2 • Matrix.single q.1 q.2 (1 : ℂ) := by
          ext a b
          simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
          rw [Finset.sum_eq_single (a, b)]
          · simp
          · intro q _ hq
            have hNe : ¬(q.1 = a ∧ q.2 = b) := fun ⟨h1, h2⟩ => hq (Prod.ext h1 h2)
            simp [hNe]
          · simp
        conv_rhs => rw [hE]
        simp only [map_sum, map_smul, smul_eq_mul]
        rfl
      right_inv := fun w => by
        ext ⟨a, b⟩
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single (a, b)]
        · simp
        · intro q _ hq
          have hNe : ¬(a = q.1 ∧ b = q.2) := fun ⟨h1, h2⟩ => hq (Prod.ext h1.symm h2.symm)
          simp [hNe]
        · simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hComm : e2.toLinearMap ∘ₗ marginalMapA ctx =
      (marginalPairingMatrix ctx)ᵀ.mulVecLin ∘ₗ e1.toLinearMap := by
    ext M q
    simp only [LinearMap.comp_apply, e2, e1, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      marginalPairingMatrix, Matrix.of_apply, marginalMapA]
    have hM : M = ∑ p : Qubit × Qubit, M p.1 p.2 • Matrix.single p.1 p.2 (1 : ℂ) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (a, b)]
      · simp
      · intro p _ hp
        have hNe : ¬(p.1 = a ∧ p.2 = b) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
        simp [hNe]
      · simp
    conv_lhs => rw [hM]
    have hKronSum :
        (∑ p : Qubit × Qubit, M p.1 p.2 • Matrix.single p.1 p.2 (1 : ℂ)) ⊗ₖ
          Matrix.single q.1 q.2 (1 : ℂ) =
        ∑ p : Qubit × Qubit,
          M p.1 p.2 • (Matrix.single p.1 p.2 (1 : ℂ) ⊗ₖ Matrix.single q.1 q.2 (1 : ℂ)) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hKronSum, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]
  have hRangeEq :
      LinearMap.range (e2.toLinearMap ∘ₗ marginalMapA ctx) =
        LinearMap.range ((marginalPairingMatrix ctx)ᵀ.mulVecLin) := by
    rw [hComm, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  have hDim1 :
      Module.finrank ℂ (LinearMap.range (e2.toLinearMap ∘ₗ marginalMapA ctx)) =
        operatorSchmidtRank ctx := by
    rw [LinearMap.range_comp]
    exact LinearEquiv.finrank_map_eq e2 (LinearMap.range (marginalMapA ctx))
  rw [← hDim1, hRangeEq]
  change (marginalPairingMatrix ctx)ᵀ.rank = (marginalPairingMatrix ctx).rank
  exact Matrix.rank_transpose (marginalPairingMatrix ctx)

/-- **EXACT OPERATOR-SCHMIDT SWAP SYMMETRY (`operatorSchmidtRank_swap_eq`):**
`operatorSchmidtRank ctx.swap = operatorSchmidtRank ctx` for EVERY `ctx : QuantumContext B`! -/
theorem operatorSchmidtRank_swap_eq (ctx : QuantumContext B) :
    operatorSchmidtRank ctx.swap = operatorSchmidtRank ctx := by
  rw [operatorSchmidtRank_eq_pairingMatrix_rank ctx.swap,
    operatorSchmidtRank_eq_pairingMatrix_rank ctx,
    marginalPairingMatrix_swap ctx]
  exact Matrix.rank_transpose (marginalPairingMatrix ctx)

/-- Canonical Site-B rank-nullity bound using `operatorSchmidtRank ctx` directly (no `.swap`). -/
theorem fullSliceBSpan_finrank_add_opSchmidtRank_le_four_canon (ctx : QuantumContext B) :
    Module.finrank ℂ (fullSliceBSpan ctx) + operatorSchmidtRank ctx ≤ 4 := by
  rw [← operatorSchmidtRank_swap_eq ctx]
  exact fullSliceBSpan_finrank_add_opSchmidtRank_le_four ctx

/-- Canonical Site-B full-rank exclusion using `operatorSchmidtRank ctx = 4` directly! -/
theorem ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceB_canon (ctx : QuantumContext B)
    (hFull : operatorSchmidtRank ctx = 4)
    {M : QMat} (hMem : M ∈ fullSliceBSpan ctx) (hNe : M ≠ 0) :
    False :=
  ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceB ctx
    (by rw [operatorSchmidtRank_swap_eq, hFull]) hMem hNe

/-- Pauli `X₂` swaps qubit indices `0 ↔ 1`, is unitary, and satisfies `eigenUnit (U * X₂) 1 0 = eigenUnit U 0 1`. -/
private def pauliX2 : QMat := Matrix.of fun a b : Qubit => if a ≠ b then 1 else 0

private theorem pauliX2_unitary : pauliX2ᴴ * pauliX2 = 1 ∧ pauliX2 * pauliX2ᴴ = 1 := by
  have hSelf : pauliX2ᴴ = pauliX2 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX2]
  have hSq : pauliX2 * pauliX2 = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pauliX2, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨by rw [hSelf, hSq], by rw [hSelf, hSq]⟩

private theorem eigenUnit_mul_pauliX2 (U : QMat) :
    eigenUnit (U * pauliX2) 1 0 = eigenUnit U 0 1 := by
  have hSwap : pauliX2 * Matrix.single (1 : Qubit) 0 (1 : ℂ) * pauliX2ᴴ =
      Matrix.single (0 : Qubit) 1 (1 : ℂ) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [pauliX2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  simp only [eigenUnit, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  calc U * (pauliX2 * (Matrix.single (1 : Qubit) 0 (1 : ℂ) * (pauliX2ᴴ * Uᴴ)))
      = U * ((pauliX2 * Matrix.single (1 : Qubit) 0 (1 : ℂ) * pauliX2ᴴ) * Uᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.single (0 : Qubit) 1 (1 : ℂ) * Uᴴ) := by rw [hSwap]

/-- **UNCONDITIONAL COMMUTING-CLOCK SAME-ORDER OFF-DIAGONAL VANDERMONDE ISOLATION (`S7-Clock-Comm-OffDiag-A`):**
Suppose `ctx.LA 0, ctx.LA 1` are simultaneously diagonalized by unitary `U` as
`Uᴴ * ctx.LA 0 * U = diag α`, `Uᴴ * ctx.LA 1 * U = diag β`, and some `M : QMat` has its same-order
`D^n`-conjugation orbit `∀ n : ℕ, ((ctx.LA c)^n)ᴴ * M * (ctx.LA c)^n ∈ fullSliceASpan ctx`
(for `c = 0` OR `c = 1`, supplied automatically by `rightClock_orderKraus_mem_fullSliceASpan` or
`crossSite_factorColumnPullback_mem_fullSliceASpan` on ANY same-order non-edge!).
If **EITHER** off-diagonal entry `(Uᴴ * M * U) 1 0 ≠ 0` **OR** `(Uᴴ * M * U) 0 1 ≠ 0`, then
3-point Vandermonde on `{1, γ, γ⁻¹}` (`γ = α₁ / α₀ ∉ {1, -1}`) isolates `eigenUnit U 1 0` (or
`eigenUnit U 0 1 = eigenUnit (U * pauliX2) 1 0`) into `fullSliceASpan ctx` → **`False` FOR EVERY `ω` (`r_op = 1, 2, 3, 4`)**! -/
theorem ctx_false_of_commuting_clock_sameOrder_offDiag_A (ctx : QuantumContext B)
    (U : QMat) (α β : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LA 0 * U = Matrix.diagonal α)
    (hD1 : Uᴴ * ctx.LA 1 * U = Matrix.diagonal β)
    (c : Qubit) (M : QMat)
    (hOrb : ∀ n : ℕ, ((ctx.LA c) ^ n)ᴴ * M * (ctx.LA c) ^ n ∈ fullSliceASpan ctx)
    (hOff : (Uᴴ * M * U) 1 0 ≠ 0 ∨ (Uᴴ * M * U) 0 1 ≠ 0) :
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
  -- `relativeClockA ctx = (ctx.LA 1)ᴴ * ctx.LA 0` is diagonalized by `U` with `lam 0 = γ⁻¹ ≠ γ = lam 1`!
  let lam : Qubit → ℂ := fun a => star (β a) * α a
  have hDiagRel : Uᴴ * relativeClockA ctx * U = Matrix.diagonal lam := by
    have hD1H : Uᴴ * (ctx.LA 1)ᴴ * U = Matrix.diagonal (fun a => star (β a)) := by
      have h1 := congrArg Matrix.conjTranspose hD1
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h1
      rw [Matrix.mul_assoc, h1]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.conjTranspose_apply]
      · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
    calc Uᴴ * relativeClockA ctx * U
        = Uᴴ * ((ctx.LA 1)ᴴ * (1 * ctx.LA 0)) * U := by
            simp only [relativeClockA, Matrix.one_mul]
      _ = Uᴴ * ((ctx.LA 1)ᴴ * ((U * Uᴴ) * ctx.LA 0)) * U := by rw [hUr]
      _ = (Uᴴ * (ctx.LA 1)ᴴ * U) * (Uᴴ * ctx.LA 0 * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun a => star (β a)) * Matrix.diagonal α := by rw [hD1H, hD0]
      _ = Matrix.diagonal lam := by rw [Matrix.diagonal_mul_diagonal]
  have hlam01 : lam 0 ≠ lam 1 := by
    have hL0 : lam 0 = γ⁻¹ := by
      simp only [lam, hβ0, hStar1, γ]
      field_simp [hα0, hα1]
    have hL1 : lam 1 = γ := by
      simp only [lam, hβ1, hStar0, γ]
      field_simp [hα0]
    rw [hL0, hL1]
    exact hγ_inv_ne_γ
  -- Diagonal entries of `ctx.LA c`: `δ = α` if `c = 0`, `δ = β` if `c = 1`, with ratio `r := δ 1 / δ 0 ∈ {γ, γ⁻¹}`!
  let δ : Qubit → ℂ := fun a => if c = 0 then α a else β a
  have hDc : Uᴴ * ctx.LA c * U = Matrix.diagonal δ := by
    rcases (show c = 0 ∨ c = 1 by fin_cases c <;> simp) with rfl | rfl
    · simpa [δ] using hD0
    · simpa [δ] using hD1
  have hStarδ : ∀ a : Qubit, star (δ a) = (δ a)⁻¹ := by
    intro a
    rcases (show c = 0 ∨ c = 1 by fin_cases c <;> simp) with rfl | rfl
    · rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl <;>
        simpa [δ] using (by first | exact hStar0 | exact hStar1)
    · rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl
      · simpa [δ, hβ0] using hStar1
      · simpa [δ, hβ1] using hStar0
  have hδ0 : δ 0 ≠ 0 := by
    rcases (show c = 0 ∨ c = 1 by fin_cases c <;> simp) with rfl | rfl
    · simpa [δ] using hα0
    · simpa [δ, hβ0] using hα1
  have hδ1 : δ 1 ≠ 0 := by
    rcases (show c = 0 ∨ c = 1 by fin_cases c <;> simp) with rfl | rfl
    · simpa [δ] using hα1
    · simpa [δ, hβ1] using hα0
  let r : ℂ := δ 1 / δ 0
  have hr_eq : r = γ ∨ r = γ⁻¹ := by
    rcases (show c = 0 ∨ c = 1 by fin_cases c <;> simp) with rfl | rfl
    · left; simp [r, δ, γ]
    · right; simp [r, δ, hβ0, hβ1, γ]
  have hr_ne0 : r ≠ 0 := by rcases hr_eq with h | h <;> rw [h] <;> simp [hγ_ne0]
  have hr_ne1 : r ≠ 1 := by rcases hr_eq with h | h <;> rw [h] <;> assumption
  have hr_inv_ne1 : r⁻¹ ≠ 1 := fun h => hr_ne1 (by simpa using congrArg Inv.inv h)
  have hr_inv_ne_r : r⁻¹ ≠ r := by
    rcases hr_eq with h | h
    · rw [h]; exact hγ_inv_ne_γ
    · rw [h, inv_inv]; exact hγ_inv_ne_γ.symm
  -- Power formula `Uᴴ * (((ctx.LA c)^n)ᴴ * M * (ctx.LA c)^n) * U`!
  let C : QMat := Uᴴ * M * U
  have hPcAll : ∀ n : ℕ, Uᴴ * (ctx.LA c) ^ n * U = Matrix.diagonal (fun a => (δ a) ^ n) := by
    intro n
    induction n with
    | zero => simp [hUl]
    | succ k ih =>
        calc Uᴴ * (ctx.LA c) ^ (k + 1) * U
            = (Uᴴ * (ctx.LA c) ^ k * U) * (Uᴴ * ctx.LA c * U) := by
                rw [pow_succ]; simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc U, hUr, Matrix.one_mul]
          _ = Matrix.diagonal (fun a => (δ a) ^ k) * Matrix.diagonal δ := by rw [ih, hDc]
          _ = Matrix.diagonal (fun a => (δ a) ^ (k + 1)) := by
                rw [Matrix.diagonal_mul_diagonal]; rfl
  have hE (n : ℕ) (a b : Qubit) :
      (Uᴴ * (((ctx.LA c) ^ n)ᴴ * M * (ctx.LA c) ^ n) * U) a b =
        (star (δ a) * δ b) ^ n * C a b := by
    have hPcH : Uᴴ * ((ctx.LA c) ^ n)ᴴ * U = Matrix.diagonal (fun a => (star (δ a)) ^ n) := by
      have h1 := congrArg Matrix.conjTranspose (hPcAll n)
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h1
      rw [Matrix.mul_assoc, h1]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.conjTranspose_apply]
      · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
    have hConj : Uᴴ * (((ctx.LA c) ^ n)ᴴ * M * (ctx.LA c) ^ n) * U =
        Matrix.diagonal (fun a => (star (δ a)) ^ n) * C * Matrix.diagonal (fun b => (δ b) ^ n) := by
      calc Uᴴ * (((ctx.LA c) ^ n)ᴴ * M * (ctx.LA c) ^ n) * U
          = Uᴴ * ((ctx.LA c) ^ n)ᴴ * (1 * M * 1) * (ctx.LA c) ^ n * U := by
              simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = Uᴴ * ((ctx.LA c) ^ n)ᴴ * ((U * Uᴴ) * M * (U * Uᴴ)) * (ctx.LA c) ^ n * U := by
              rw [hUr]
        _ = (Uᴴ * ((ctx.LA c) ^ n)ᴴ * U) * C * (Uᴴ * (ctx.LA c) ^ n * U) := by
              simp only [C, Matrix.mul_assoc]
        _ = Matrix.diagonal (fun a => (star (δ a)) ^ n) * C * Matrix.diagonal (fun b => (δ b) ^ n) := by
              rw [hPcH, hPcAll n]
    rw [hConj]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_pow]
    ring
  have h00_mul : star (δ 0) * δ 0 = 1 := by rw [hStarδ 0]; exact inv_mul_cancel₀ hδ0
  have h11_mul : star (δ 1) * δ 1 = 1 := by rw [hStarδ 1]; exact inv_mul_cancel₀ hδ1
  have h01_mul : star (δ 0) * δ 1 = r := by rw [hStarδ 0]; simp [r, div_eq_inv_mul]
  have h10_mul : star (δ 1) * δ 0 = r⁻¹ := by rw [hStarδ 1]; simp [r, div_eq_inv_mul]
  let M0 : QMat := ((ctx.LA c) ^ 0)ᴴ * M * (ctx.LA c) ^ 0
  let M1 : QMat := ((ctx.LA c) ^ 1)ᴴ * M * (ctx.LA c) ^ 1
  let M2 : QMat := ((ctx.LA c) ^ 2)ᴴ * M * (ctx.LA c) ^ 2
  rcases hOff with h10 | h01
  · -- Case 1: `C 1 0 ≠ 0` → Vandermonde polynomial `(t - 1)(t - r)` isolates `eigenUnit U 1 0`!
    have hDen : (r⁻¹ - 1) * (r⁻¹ - r) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hr_inv_ne1) (sub_ne_zero.mpr hr_inv_ne_r)
    let k10 : ℂ := ((r⁻¹ - 1) * (r⁻¹ - r))⁻¹ * (C 1 0)⁻¹
    let S10 : QMat := k10 • (M2 - (1 + r) • M1 + r • M0)
    have hS10_mem : S10 ∈ fullSliceASpan ctx :=
      (fullSliceASpan ctx).smul_mem k10
        ((fullSliceASpan ctx).add_mem
          ((fullSliceASpan ctx).sub_mem (hOrb 2) ((fullSliceASpan ctx).smul_mem _ (hOrb 1)))
          ((fullSliceASpan ctx).smul_mem _ (hOrb 0)))
    have hS10_eq : S10 = eigenUnit U 1 0 := by
      have hConj : Uᴴ * S10 * U = Matrix.single (1 : Qubit) 0 (1 : ℂ) := by
        ext a b
        have hLHS : (Uᴴ * S10 * U) a b =
            k10 * ((Uᴴ * M2 * U) a b - (1 + r) * (Uᴴ * M1 * U) a b + r * (Uᴴ * M0 * U) a b) := by
          simp only [S10, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
            smul_eq_mul]
        rw [hLHS, hE 0 a b, hE 1 a b, hE 2 a b]
        rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl <;>
        rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl
        · rw [h00_mul]; simp only [Matrix.single_apply, show (1 : Qubit) ≠ 0 by decide, false_and, ↓reduceIte, pow_zero, pow_one, one_mul]; ring
        · rw [h01_mul]; simp only [Matrix.single_apply, show (1 : Qubit) ≠ 0 by decide, false_and, ↓reduceIte, pow_zero, pow_one, one_mul]; ring
        · rw [h10_mul]
          simp only [Matrix.single_apply, and_self, ↓reduceIte, pow_zero, pow_one, one_mul, k10]
          have hFac : (r⁻¹) ^ 2 * C 1 0 - (1 + r) * (r⁻¹ * C 1 0) + r * C 1 0 =
              ((r⁻¹ - 1) * (r⁻¹ - r)) * C 1 0 := by ring
          rw [hFac]
          calc (((r⁻¹ - 1) * (r⁻¹ - r))⁻¹ * (C 1 0)⁻¹) * (((r⁻¹ - 1) * (r⁻¹ - r)) * C 1 0)
              = (((r⁻¹ - 1) * (r⁻¹ - r))⁻¹ * ((r⁻¹ - 1) * (r⁻¹ - r))) * ((C 1 0)⁻¹ * C 1 0) := by ring
            _ = 1 := by rw [inv_mul_cancel₀ hDen, inv_mul_cancel₀ h10, one_mul]
        · rw [h11_mul]; simp only [Matrix.single_apply, show (0 : Qubit) ≠ 1 by decide, and_false, ↓reduceIte, pow_zero, pow_one, one_mul]; ring
      calc S10 = U * (Uᴴ * S10 * U) * Uᴴ := by
              simp only [Matrix.mul_assoc]
              rw [hUr, Matrix.mul_one, ← Matrix.mul_assoc U, hUr, Matrix.one_mul]
        _ = eigenUnit U 1 0 := by rw [hConj]; rfl
    rw [hS10_eq] at hS10_mem
    exact ctx_false_of_eigenUnit_in_fullSliceASpan ctx U lam hUl hUr hDiagRel hlam01 hS10_mem
  · -- Case 2: `C 0 1 ≠ 0` → Vandermonde polynomial `(t - 1)(t - r⁻¹)` isolates `eigenUnit U 0 1 = eigenUnit (U * X₂) 1 0`!
    have hDen : (r - 1) * (r - r⁻¹) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hr_ne1) (sub_ne_zero.mpr hr_inv_ne_r.symm)
    let k01 : ℂ := ((r - 1) * (r - r⁻¹))⁻¹ * (C 0 1)⁻¹
    let S01 : QMat := k01 • (M2 - (1 + r⁻¹) • M1 + r⁻¹ • M0)
    have hS01_mem : S01 ∈ fullSliceASpan ctx :=
      (fullSliceASpan ctx).smul_mem k01
        ((fullSliceASpan ctx).add_mem
          ((fullSliceASpan ctx).sub_mem (hOrb 2) ((fullSliceASpan ctx).smul_mem _ (hOrb 1)))
          ((fullSliceASpan ctx).smul_mem _ (hOrb 0)))
    have hS01_eq : S01 = eigenUnit (U * pauliX2) 1 0 := by
      rw [eigenUnit_mul_pauliX2]
      have hConj : Uᴴ * S01 * U = Matrix.single (0 : Qubit) 1 (1 : ℂ) := by
        ext a b
        have hLHS : (Uᴴ * S01 * U) a b =
            k01 * ((Uᴴ * M2 * U) a b - (1 + r⁻¹) * (Uᴴ * M1 * U) a b + r⁻¹ * (Uᴴ * M0 * U) a b) := by
          simp only [S01, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
            smul_eq_mul]
        rw [hLHS, hE 0 a b, hE 1 a b, hE 2 a b]
        rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl <;>
        rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl
        · rw [h00_mul]; simp only [Matrix.single_apply, show (1 : Qubit) ≠ 0 by decide, and_false, ↓reduceIte, pow_zero, pow_one, one_mul]; ring
        · rw [h01_mul]
          simp only [Matrix.single_apply, and_self, ↓reduceIte, pow_zero, pow_one, one_mul, k01]
          have hFac : r ^ 2 * C 0 1 - (1 + r⁻¹) * (r * C 0 1) + r⁻¹ * C 0 1 =
              ((r - 1) * (r - r⁻¹)) * C 0 1 := by ring
          rw [hFac]
          calc (((r - 1) * (r - r⁻¹))⁻¹ * (C 0 1)⁻¹) * (((r - 1) * (r - r⁻¹)) * C 0 1)
              = (((r - 1) * (r - r⁻¹))⁻¹ * ((r - 1) * (r - r⁻¹))) * ((C 0 1)⁻¹ * C 0 1) := by ring
            _ = 1 := by rw [inv_mul_cancel₀ hDen, inv_mul_cancel₀ h01, one_mul]
        · rw [h10_mul]; simp only [Matrix.single_apply, show (0 : Qubit) ≠ 1 by decide, false_and, ↓reduceIte, pow_zero, pow_one, one_mul]; ring
        · rw [h11_mul]; simp only [Matrix.single_apply, show (0 : Qubit) ≠ 1 by decide, false_and, ↓reduceIte, pow_zero, pow_one, one_mul]; ring
      calc S01 = U * (Uᴴ * S01 * U) * Uᴴ := by
              simp only [Matrix.mul_assoc]
              rw [hUr, Matrix.mul_one, ← Matrix.mul_assoc U, hUr, Matrix.one_mul]
        _ = eigenUnit U 0 1 := by rw [hConj]; rfl
    rw [hS01_eq] at hS01_mem
    have hUX_l : (U * pauliX2)ᴴ * (U * pauliX2) = 1 := by
      calc (U * pauliX2)ᴴ * (U * pauliX2)
          = pauliX2ᴴ * (Uᴴ * U) * pauliX2 := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hUl, Matrix.mul_one, pauliX2_unitary.1]
    have hUX_r : (U * pauliX2) * (U * pauliX2)ᴴ = 1 := by
      calc (U * pauliX2) * (U * pauliX2)ᴴ
          = U * (pauliX2 * pauliX2ᴴ) * Uᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [pauliX2_unitary.2, Matrix.mul_one, hUr]
    let lamSw : Qubit → ℂ := fun a => if a = 0 then lam 1 else lam 0
    have hDiagSw : (U * pauliX2)ᴴ * relativeClockA ctx * (U * pauliX2) = Matrix.diagonal lamSw := by
      calc (U * pauliX2)ᴴ * relativeClockA ctx * (U * pauliX2)
          = pauliX2ᴴ * (Uᴴ * relativeClockA ctx * U) * pauliX2 := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = pauliX2ᴴ * Matrix.diagonal lam * pauliX2 := by rw [hDiagRel]
        _ = Matrix.diagonal lamSw := by
              ext a b
              fin_cases a <;> fin_cases b <;>
                simp [pauliX2, lamSw, Matrix.mul_apply, Matrix.conjTranspose_apply,
                  Matrix.diagonal_apply, Fin.sum_univ_two]
    have hlamSw : lamSw 0 ≠ lamSw 1 := by
      simp only [lamSw, ↓reduceIte, show (1 : Qubit) ≠ 0 by decide]
      exact hlam01.symm
    exact ctx_false_of_eigenUnit_in_fullSliceASpan ctx (U * pauliX2) lamSw hUX_l hUX_r hDiagSw
      hlamSw hS01_mem

/-- **UNCONDITIONAL COMMUTING-CLOCK SAME-ORDER OFF-DIAGONAL VANDERMONDE ISOLATION (`S7-Clock-Comm-OffDiag-B`, Exact Site-B Mirror):** -/
theorem ctx_false_of_commuting_clock_sameOrder_offDiag_B (ctx : QuantumContext B)
    (U : QMat) (α β : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LB 0 * U = Matrix.diagonal α)
    (hD1 : Uᴴ * ctx.LB 1 * U = Matrix.diagonal β)
    (c : Qubit) (M : QMat)
    (hOrb : ∀ n : ℕ, ((ctx.LB c) ^ n)ᴴ * M * (ctx.LB c) ^ n ∈ fullSliceBSpan ctx)
    (hOff : (Uᴴ * M * U) 1 0 ≠ 0 ∨ (Uᴴ * M * U) 0 1 ≠ 0) :
    False := by
  have hOrbSw : ∀ n : ℕ, ((ctx.swap.LA c) ^ n)ᴴ * M * (ctx.swap.LA c) ^ n ∈ fullSliceASpan ctx.swap := by
    intro n
    rw [← fullSliceBSpan_eq_fullSliceASpan_swap]
    exact hOrb n
  exact ctx_false_of_commuting_clock_sameOrder_offDiag_A ctx.swap U α β hUl hUr hD0 hD1 c M hOrbSw hOff

end OpSchmidtSymAndSameOrderVandermonde

/-! ## Section 2: General Multi-Edge Codimension-1 `S8` Structure Theorems (`siteASubgroupSpan = ⊥` for ARBITRARY `H`) -/

section MultiEdgeStructure

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Bare pair Kraus operator `pairKraus g i j Z := ∑ p, (siteBlock g p i)ᴴ * Z * siteBlock g p j`. -/
def pairKraus (g : SiteGate B) (i j : Label B) (Z : QMat) : QMat :=
  ∑ p : Label B, (siteBlock g p i)ᴴ * Z * siteBlock g p j

omit [DecidableEq B] [Nonempty B] in
/-- Exact identity linking `orderKrausMap gᴴ` on a general `X : BusMat B` to `pairKraus g`:
`orderKrausMap gᴴ X 0 Z + orderKrausMap gᴴ X 1 Z = ∑ i, ∑ j, X j i • pairKraus g i j Z`. -/
private theorem orderKraus_total_adj_eq_sum_pairKraus (g : SiteGate B) (X : BusMat B) (Z : QMat) :
    orderKrausMap gᴴ X 0 Z + orderKrausMap gᴴ X 1 Z =
      ∑ i : Label B, ∑ j : Label B, X j i • pairKraus g i j Z := by
  have hBlk (r q : Label B) : siteBlock gᴴ r q = (siteBlock g q r)ᴴ := by
    ext x y; simp [siteBlock, Matrix.conjTranspose_apply]
  have hSingle (c : Qubit) :
      orderKrausMap gᴴ X c Z =
        ∑ i : Label B, ∑ j : Label B, X j i •
          ∑ p : Label B, if p.1 = c then (siteBlock g p i)ᴴ * Z * siteBlock g p j else 0 := by
    simp only [orderKrausMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 = c
    · simp only [hp, ↓reduceIte, hBlk i p, hBlk j p, Matrix.conjTranspose_conjTranspose]
    · simp [hp]
  rw [hSingle 0, hSingle 1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  unfold pairKraus
  refine Finset.sum_congr rfl fun p _ => ?_
  have h01 : p.1 = 0 ∨ p.1 = 1 := by generalize p.1 = q; fin_cases q <;> simp
  rcases h01 with h0 | h1
  · simp [h0]
  · simp [h1]

/-- **GENERAL MULTI-EDGE CODIMENSION-1 PROPORTIONALITY (`S8-MultiEdge-Prop-A`):**
For **ARBITRARY** multi-edge codimension-1 `H` (`∀ i, H i i = 0`, `hk`), if `siteASubgroupSpan ctx = ⊥`,
then for EVERY `localLiftA g ∈ ctx.G`, EVERY two off-diagonal pairs `(i₁, j₁)` (`i₁ ≠ j₁`) and
`(i₂, j₂)` (`i₂ ≠ j₂`), and EVERY `Z : QMat`:
`H i₂ j₂ • pairKraus g i₁ j₁ Z = H i₁ j₁ • pairKraus g i₂ j₂ Z`! -/
theorem siteASubgroupSpan_eq_bot_implies_edge_proportional
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteASubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {i₁ j₁ i₂ j₂ : Label B} (h1 : i₁ ≠ j₁) (h2 : i₂ ≠ j₂) (Z : QMat) :
    H i₂ j₂ • pairKraus g i₁ j₁ Z = H i₁ j₁ • pairKraus g i₂ j₂ Z := by
  let X : BusMat B :=
    H i₂ j₂ • Matrix.single j₁ i₁ (1 : ℂ) - H i₁ j₁ • Matrix.single j₂ i₂ (1 : ℂ)
  have hX_mem : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    rw [hk]
    refine ⟨fun k => ?_, ?_⟩
    · simp only [X, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      have hn1 : ¬(j₁ = k ∧ i₁ = k) := fun ⟨ha, hb⟩ => h1 (hb.trans ha.symm)
      have hn2 : ¬(j₂ = k ∧ i₂ = k) := fun ⟨ha, hb⟩ => h2 (hb.trans ha.symm)
      simp [hn1, hn2]
    · have hTrSingle (a b : Label B) : (H * Matrix.single b a (1 : ℂ)).trace = H a b := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro k _ hkb; simp [Ne.symm hkb]
          · simp
        · intro k _ hka
          exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hka]
        · simp
      simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        hTrSingle i₁ j₁, hTrSingle i₂ j₂, smul_eq_mul]
      ring
  have hgH : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  have hZero := orderKraus_total_mem_siteASubgroupSpan ctx gᴴ hgH X hX_mem Z
  rw [hBot, Submodule.mem_bot, orderKraus_total_adj_eq_sum_pairKraus] at hZero
  have hEval :
      (∑ i : Label B, ∑ j : Label B, X j i • pairKraus g i j Z) =
        H i₂ j₂ • pairKraus g i₁ j₁ Z - H i₁ j₁ • pairKraus g i₂ j₂ Z := by
    have hSplit :
        (∑ i : Label B, ∑ j : Label B, X j i • pairKraus g i j Z) =
          (∑ i : Label B, ∑ j : Label B,
            (H i₂ j₂ * Matrix.single j₁ i₁ (1 : ℂ) j i) • pairKraus g i j Z) -
          (∑ i : Label B, ∑ j : Label B,
            (H i₁ j₁ * Matrix.single j₂ i₂ (1 : ℂ) j i) • pairKraus g i j Z) := by
      simp only [X, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_smul,
        Finset.sum_sub_distrib]
    rw [hSplit]
    have hTerm (c : ℂ) (a b : Label B) :
        (∑ i : Label B, ∑ j : Label B,
          (c * Matrix.single b a (1 : ℂ) j i) • pairKraus g i j Z) =
        c • pairKraus g a b Z := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hjb; simp [Ne.symm hjb]
        · simp
      · intro i _ hia
        exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hia]
      · simp
    rw [hTerm (H i₂ j₂) i₁ j₁, hTerm (H i₁ j₁) i₂ j₂]
  rw [hEval] at hZero
  exact sub_eq_zero.mp hZero

omit [DecidableEq B] [Nonempty B] in
/-- If `∀ Z : QMat, pairKraus g i j Z = 0`, then `colSpace g i` and `colSpace g j` are orthogonal! -/
theorem colVec_orthog_of_pairKraus_eq_zero {g : SiteGate B} {i j : Label B}
    (hZero : ∀ Z : QMat, pairKraus g i j Z = 0)
    {u v : Label B → ℂ} (hu : u ∈ colSpace g i) (hv : v ∈ colSpace g j) :
    ∑ p : Label B, star (u p) * v p = 0 := by
  have hGen (c a d b : Qubit) :
      ∑ p : Label B, star (siteBlock g p i c a) * siteBlock g p j d b = 0 := by
    have hE := congrFun (congrFun (hZero (Matrix.single c d (1 : ℂ))) a) b
    have hEval : (pairKraus g i j (Matrix.single c d (1 : ℂ))) a b =
        ∑ p : Label B, star (siteBlock g p i c a) * siteBlock g p j d b := by
      simp only [pairKraus, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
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
    rwa [hEval] at hE
  have hFixV (c a : Qubit) : ∑ p : Label B, star (siteBlock g p i c a) * v p = 0 := by
    let L : (Label B → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun w => ∑ p : Label B, star (siteBlock g p i c a) * w p
        map_add' := fun w₁ w₂ => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r w => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring }
    have hLe : colSpace g j ≤ LinearMap.ker L :=
      Submodule.span_le.mpr (by rintro _ ⟨⟨d, b⟩, rfl⟩; exact hGen c a d b)
    exact hLe hv
  let Lstar : (Label B → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun w => ∑ p : Label B, star (v p) * w p
      map_add' := fun w₁ w₂ => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring }
  have hLeU : colSpace g i ≤ LinearMap.ker Lstar :=
    Submodule.span_le.mpr (by
      rintro _ ⟨⟨c, a⟩, rfl⟩
      change ∑ p : Label B, star (v p) * siteBlock g p i c a = 0
      simpa [star_sum, star_mul', mul_comm] using congrArg star (hFixV c a))
  have hRes : ∑ p : Label B, star (v p) * u p = 0 := hLeU hu
  simpa [star_sum, star_mul', mul_comm] using congrArg star hRes

/-- **GENERAL MULTI-EDGE ZERO-COLLAPSE THEOREM (`S8-MultiEdge-ZeroCollapse-A`):**
For **ARBITRARY** multi-edge codimension-1 `H` with `siteASubgroupSpan ctx = ⊥`, if `localLiftA g ∈ ctx.G`
has `∀ Z, pairKraus g x₀ y₀ Z = 0` on **JUST ONE** edge `(x₀, y₀)` (`x₀ ≠ y₀`, `H x₀ y₀ ≠ 0`), then:
1. `pairKraus g i j Z = 0` for **ALL `i ≠ j`** and ALL `Z : QMat`, AND
2. **`g` IS GLOBALLY UNITARILY COLUMN-FACTORED AT EVERY SINGLE LABEL `k : Label B`**
   (`∀ k : Label B, ∃ u U, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ HasFactoredColumn g k u U`)! -/
theorem multiEdge_siteASubgroupSpan_eq_bot_global_colFactored_of_one_edge_zero
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteASubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x₀ y₀ : Label B} (hxy : x₀ ≠ y₀) (hHne : H x₀ y₀ ≠ 0)
    (hEdgeZero : ∀ Z : QMat, pairKraus g x₀ y₀ Z = 0) :
    ∀ k : Label B, ∃ (u : Label B → ℂ) (U : QMat),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ HasFactoredColumn g k u U := by
  have hgU : gᴴ * g = 1 := (siteGate_unitary_of_localLiftA_mem_G ctx hg).1
  have hAllPairZero (i j : Label B) (hij : i ≠ j) (Z : QMat) : pairKraus g i j Z = 0 := by
    have hProp := siteASubgroupSpan_eq_bot_implies_edge_proportional ctx H hk hBot hg hij hxy Z
    rw [hEdgeZero Z, smul_zero] at hProp
    exact (smul_eq_zero.mp hProp).resolve_left hHne
  have hOrth : ∀ i j : Label B, i ≠ j →
      ∀ u ∈ colSpace g i, ∀ v ∈ colSpace g j, ∑ p : Label B, star (u p) * v p = 0 :=
    fun i j hij _ hu _ hv => colVec_orthog_of_pairKraus_eq_zero (hAllPairZero i j hij) hu hv
  have hSumLe : ∑ r : Label B, Module.finrank ℂ (colSpace g r) ≤ Fintype.card (Label B) :=
    sum_finrank_le_card_of_pairwise_orthog (fun k => colSpace g k) hOrth
  have hOne : ∀ k : Label B, 1 ≤ Module.finrank ℂ (colSpace g k) :=
    fun k => one_le_finrank_colSpace hgU k
  intro k
  have hRkEq : Module.finrank ℂ (colSpace g k) = 1 := by
    have hSplit :
        Module.finrank ℂ (colSpace g k) +
          ∑ r ∈ Finset.univ.erase k, Module.finrank ℂ (colSpace g r) =
        ∑ r : Label B, Module.finrank ℂ (colSpace g r) :=
      Finset.add_sum_erase Finset.univ (fun r => Module.finrank ℂ (colSpace g r)) (Finset.mem_univ k)
    have hRest : (Finset.univ.erase k).card ≤
        ∑ r ∈ Finset.univ.erase k, Module.finrank ℂ (colSpace g r) := by
      calc (Finset.univ.erase k).card = ∑ _r ∈ Finset.univ.erase k, 1 := by simp
        _ ≤ ∑ r ∈ Finset.univ.erase k, Module.finrank ℂ (colSpace g r) :=
              Finset.sum_le_sum fun r _ => hOne r
    have hErase : (Finset.univ.erase k).card + 1 = Fintype.card (Label B) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ]
      exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨k⟩)
    have hGe1 := hOne k
    omega
  exact hasFactoredColumn_of_finrank_colSpace_eq_one hgU k hRkEq

/-- **GENERAL MULTI-EDGE ZERO-COLLAPSE THEOREM (`S8-MultiEdge-ZeroCollapse-B`, Exact Site-B Mirror):** -/
theorem multiEdge_siteBSubgroupSpan_eq_bot_global_colFactored_of_one_edge_zero
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteBSubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {x₀ y₀ : Label B} (hxy : x₀ ≠ y₀) (hHne : H x₀ y₀ ≠ 0)
    (hEdgeZero : ∀ Z : QMat, pairKraus g x₀ y₀ Z = 0) :
    ∀ k : Label B, ∃ (u : Label B → ℂ) (U : QMat),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ HasFactoredColumn g k u U := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact multiEdge_siteASubgroupSpan_eq_bot_global_colFactored_of_one_edge_zero ctx.swap H hkSw
    hBot ((localLiftA_mem_G_swap_iff ctx g).mpr hg) hxy hHne hEdgeZero

omit [Nonempty B] in
/-- **GENERAL SUBSET DIMENSION LOWER BOUND:** For ANY unitary `g : SiteGate B` (`gᴴ * g = 1`)
and ANY subset `S : Finset (Label B)`, `S.card ≤ Module.finrank ℂ (⨆ i ∈ S, colSpace g i)`! -/
theorem card_le_finrank_colSpace_biSup {g : SiteGate B} (hgU : gᴴ * g = 1) (S : Finset (Label B)) :
    S.card ≤ Module.finrank ℂ (⨆ i ∈ S, colSpace g i : Submodule ℂ (Label B → ℂ)) := by
  let W : Submodule ℂ (Label B → ℂ) := ⨆ i ∈ S, colSpace g i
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
  let v : Qubit × {i : Label B // i ∈ S} → Tsub := fun as =>
    ⟨fun cp => g cp (as.1, as.2.1), fun c => by
      have hMem : (fun p => siteBlock g p as.2.1 c as.1) ∈ colSpace g as.2.1 :=
        Submodule.subset_span ⟨(c, as.1), rfl⟩
      exact (le_iSup₂ (f := fun i (_ : i ∈ S) => colSpace g i) as.2.1 as.2.2) hMem⟩
  have hLI : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hSum as
    have h0 : (∑ bt : Qubit × {i : Label B // i ∈ S}, coeff bt • (v bt).1) = 0 := by
      have hVal := congrArg (Submodule.subtype Tsub) hSum
      simpa [map_sum, map_smul] using hVal
    have hDot : ∑ cp : Qubit × Label B, star (g cp (as.1, as.2.1)) *
        (∑ bt : Qubit × {i : Label B // i ∈ S}, coeff bt • (v bt).1) cp = 0 := by
      rw [h0]; simp
    have hEval :
        (∑ cp : Qubit × Label B, star (g cp (as.1, as.2.1)) *
          (∑ bt : Qubit × {i : Label B // i ∈ S}, coeff bt • (v bt).1) cp) = coeff as := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_eq_single as]
      · have hUnit := congrFun (congrFun hgU (as.1, as.2.1)) (as.1, as.2.1)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hUnit
        calc ∑ cp : Qubit × Label B, star (g cp (as.1, as.2.1)) * (coeff as * g cp (as.1, as.2.1))
            = coeff as * ∑ cp : Qubit × Label B, star (g cp (as.1, as.2.1)) * g cp (as.1, as.2.1) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ = coeff as := by rw [hUnit, mul_one]
      · intro bt _ hNe
        have hPairNe : (as.1, as.2.1) ≠ (bt.1, bt.2.1) := by
          intro hEq
          apply hNe
          rcases as with ⟨a1, ⟨i1, hi1⟩⟩; rcases bt with ⟨a2, ⟨i2, hi2⟩⟩
          simp only [Prod.mk.injEq] at hEq
          exact Prod.ext hEq.1.symm (Subtype.ext hEq.2.symm)
        have hUnit := congrFun (congrFun hgU (as.1, as.2.1)) (bt.1, bt.2.1)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne hPairNe] at hUnit
        calc ∑ cp : Qubit × Label B, star (g cp (as.1, as.2.1)) * (coeff bt * g cp (bt.1, bt.2.1))
            = coeff bt * ∑ cp : Qubit × Label B, star (g cp (as.1, as.2.1)) * g cp (bt.1, bt.2.1) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [hUnit, mul_zero]
      · simp
    exact hEval.symm.trans hDot
  have hCard := hLI.fintype_card_le_finrank
  rw [hDimT, Fintype.card_prod, Fintype.card_coe] at hCard
  have hQ : Fintype.card Qubit = 2 := by decide
  rw [hQ] at hCard
  change S.card ≤ Module.finrank ℂ W
  omega

/-- **GENERAL MULTI-EDGE COMPONENT DIMENSION SATURATION (`S8-MultiEdge-ComponentSat-A`):**
For ARBITRARY multi-edge `H` with `siteASubgroupSpan ctx = ⊥`, ANY `localLiftA g ∈ ctx.G`, and ANY
`H`-disconnected subset `S : Finset (Label B)` (`∀ i ∈ S, ∀ j ∉ S, H i j = 0`), the column-subspace
span over `S` saturates its exact cardinality: `Module.finrank ℂ (⨆ i ∈ S, colSpace g i) = S.card`! -/
theorem multiEdge_siteASubgroupSpan_eq_bot_component_finrank_eq
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteASubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    (S : Finset (Label B))
    (hDisc : ∀ i ∈ S, ∀ j ∉ S, H i j = 0) :
    Module.finrank ℂ (⨆ i ∈ S, colSpace g i : Submodule ℂ (Label B → ℂ)) = S.card := by
  have hgU : gᴴ * g = 1 := (siteGate_unitary_of_localLiftA_mem_G ctx hg).1
  let Sc : Finset (Label B) := Finset.univ \ S
  let V : Bool → Submodule ℂ (Label B → ℂ) := fun b =>
    if b then (⨆ i ∈ S, colSpace g i) else (⨆ j ∈ Sc, colSpace g j)
  have hOrthS : ∀ u ∈ (⨆ i ∈ S, colSpace g i : Submodule ℂ (Label B → ℂ)),
      ∀ v ∈ (⨆ j ∈ Sc, colSpace g j : Submodule ℂ (Label B → ℂ)),
      ∑ p : Label B, star (u p) * v p = 0 := by
    have hPair (i : Label B) (hi : i ∈ S) (j : Label B) (hj : j ∈ Sc) :
        ∀ u ∈ colSpace g i, ∀ v ∈ colSpace g j, ∑ p : Label B, star (u p) * v p = 0 := by
      have hjNot : j ∉ S := (Finset.mem_sdiff.mp hj).2
      have hij : i ≠ j := fun hEq => hjNot (hEq ▸ hi)
      have hX := (single_nonEdge_mem_kernel_and_sectorPure ctx H hk (Ne.symm hij) (hDisc i hi j hjNot)).1
      exact fun u hu v hv => siteASubgroupSpan_eq_bot_implies_colVec_orthog ctx hBot hg hX hu hv
    intro u hu v hv
    -- Fix `u ∈ colSpace g i` (`i ∈ S`) and extend `v` across `⨆ j ∈ Sc, colSpace g j` via linearity:
    have hFixU (i : Label B) (hi : i ∈ S) (w : Label B → ℂ) (hw : w ∈ colSpace g i) :
        ∑ p : Label B, star (w p) * v p = 0 := by
      let L : (Label B → ℂ) →ₗ[ℂ] ℂ :=
        { toFun := fun z => ∑ p : Label B, star (w p) * z p
          map_add' := fun z₁ z₂ => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r z => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by ring }
      have hLe : (⨆ j ∈ Sc, colSpace g j) ≤ LinearMap.ker L :=
        iSup₂_le fun j hj => fun z hz => hPair i hi j hj w hw z hz
      exact hLe hv
    let Lstar : (Label B → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun z => ∑ p : Label B, star (v p) * z p
        map_add' := fun z₁ z₂ => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r z => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring }
    have hLeU : (⨆ i ∈ S, colSpace g i) ≤ LinearMap.ker Lstar :=
      iSup₂_le fun i hi => fun w hw => by
        change ∑ p : Label B, star (v p) * w p = 0
        simpa [star_sum, star_mul', mul_comm] using congrArg star (hFixU i hi w hw)
    have hRes : ∑ p : Label B, star (v p) * u p = 0 := hLeU hu
    simpa [star_sum, star_mul', mul_comm] using congrArg star hRes
  have hOrth : ∀ a b : Bool, a ≠ b →
      ∀ u ∈ V a, ∀ v ∈ V b, ∑ p : Label B, star (u p) * v p = 0 := by
    intro a b hab u hu v hv
    cases a <;> cases b
    · exact absurd rfl hab
    · have h := hOrthS v hv u hu
      simpa [star_sum, star_mul', mul_comm] using congrArg star h
    · exact hOrthS u hu v hv
    · exact absurd rfl hab
  have hSumLe : ∑ b : Bool, Module.finrank ℂ (V b) ≤ Fintype.card (Label B) :=
    sum_finrank_le_card_of_pairwise_orthog V hOrth
  have hBoolSum : (∑ b : Bool, Module.finrank ℂ (V b)) =
      Module.finrank ℂ (⨆ i ∈ S, colSpace g i : Submodule ℂ (Label B → ℂ)) +
      Module.finrank ℂ (⨆ j ∈ Sc, colSpace g j : Submodule ℂ (Label B → ℂ)) := by
    rw [Fintype.sum_bool]
    simp [V]
  rw [hBoolSum] at hSumLe
  have hLowS := card_le_finrank_colSpace_biSup hgU S
  have hLowSc := card_le_finrank_colSpace_biSup hgU Sc
  have hCardAdd : S.card + Sc.card = Fintype.card (Label B) := by
    have hSdiff : Sc.card = (Finset.univ : Finset (Label B)).card - (S ∩ Finset.univ).card :=
      Finset.card_sdiff
    rw [Finset.inter_univ, Finset.card_univ] at hSdiff
    have hLeCard : S.card ≤ Fintype.card (Label B) := Finset.card_le_univ S
    omega
  omega

/-- **GENERAL MULTI-EDGE ISOLATED-VERTEX COLUMN FACTORIZATION (`S8-MultiEdge-Isolated-A`):**
For **ARBITRARY** multi-edge `H` with `siteASubgroupSpan ctx = ⊥`, EVERY `localLiftA g ∈ ctx.G`
is **unitarily column-factored at EVERY `H`-isolated vertex `k`** (`∀ j ≠ k, H k j = 0`)! -/
theorem multiEdge_siteASubgroupSpan_eq_bot_isolated_colFactored
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteASubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    (k : Label B) (hIso : ∀ j : Label B, j ≠ k → H k j = 0) :
    ∃ (u : Label B → ℂ) (U : QMat),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ HasFactoredColumn g k u U := by
  have hgU : gᴴ * g = 1 := (siteGate_unitary_of_localLiftA_mem_G ctx hg).1
  have hSat := multiEdge_siteASubgroupSpan_eq_bot_component_finrank_eq ctx H hk hBot hg {k}
    (fun i hi j hj => by
      rw [Finset.mem_singleton] at hi hj
      subst hi
      exact hIso j hj)
  have hBiSup : (⨆ i ∈ ({k} : Finset (Label B)), colSpace g i) = colSpace g k := by
    simp
  rw [hBiSup, Finset.card_singleton] at hSat
  exact hasFactoredColumn_of_finrank_colSpace_eq_one hgU k hSat

/-- **GENERAL MULTI-EDGE ISOLATED-VERTEX COLUMN FACTORIZATION (`S8-MultiEdge-Isolated-B`, Exact Site-B Mirror):** -/
theorem multiEdge_siteBSubgroupSpan_eq_bot_isolated_colFactored
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBot : siteBSubgroupSpan ctx = ⊥)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    (k : Label B) (hIso : ∀ j : Label B, j ≠ k → H k j = 0) :
    ∃ (u : Label B → ℂ) (U : QMat),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ HasFactoredColumn g k u U := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact multiEdge_siteASubgroupSpan_eq_bot_isolated_colFactored ctx.swap H hkSw
    hBot ((localLiftA_mem_G_swap_iff ctx g).mpr hg) k hIso

end MultiEdgeStructure

/-! ## Section 3: Intrinsic `r_op = 4` Single-Edge & Multi-Edge Closures (ZERO Manual `HasFactoredColumn`) + Arbitrary-Word `S6-WordPreserve` -/

section IntrinsicR4AndWordPreserve

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **INTRINSIC BILINEAR NON-VANISHING LIFT:**
When `g_B` has unitarily factored columns `(u_i, U_i)` and `(u_j, U_j)` at `i, j` (`Matrix.single i j 1 ∈ ker_T`),
ANY nonzero matter-effect `operatorEffect (L_A(g_A) * L_B(g_B)) (E_{i, j}) (M ⊗ 1) ≠ 0`
produces a nonzero element of `fullSliceASpan ctx` → **`False` for EVERY `operatorSchmidtRank ctx = 4`**! -/
private theorem ctx_false_of_r4_factoredColumns_crossEffect_nonzero_A
    (ctx : QuantumContext B) (hFull : operatorSchmidtRank ctx = 4)
    (g_A g_B : SiteGate B) (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    (i j : Label B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single i j (1 : ℂ)))
    (u_i u_j : Label B → ℂ) (U_i U_j : QMat)
    (hUi : U_iᴴ * U_i = 1) (hUj : U_jᴴ * U_j = 1)
    (hCol_i : HasFactoredColumn g_B i u_i U_i) (hCol_j : HasFactoredColumn g_B j u_j U_j)
    (M : Matter)
    (hNe : operatorEffect (localLiftA g_A * localLiftB g_B) (Matrix.single i j (1 : ℂ))
      (M ⊗ₖ (1 : BusMat B)) ≠ 0) :
    False := by
  -- If ALL `Z : QMat` vanished on the `S7-Cross` pullback, then `operatorEffect` on `Z ⊗ E` would vanish
  -- for every `Z, E : QMat`, hence on all `M : Matter` by basis decomposition, contradicting `hNe`!
  by_contra hNotFalse
  have hAllZ : ∀ Z : QMat,
      (∑ p : Label B,
        (∑ s : Label B, u_j s • siteBlock g_A p s)ᴴ * Z *
          (∑ r : Label B, u_i r • siteBlock g_A p r)) = 0 := by
    intro Z
    by_contra hZNe
    have hMem := crossSite_factorColumnPullback_mem_fullSliceASpan ctx g_A g_B hgA hgB i j hX
      u_i u_j U_i U_j hUi hUj hCol_i hCol_j 0 Z
    simp only [pow_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hMem
    exact ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceA ctx hFull hMem hZNe
  apply hNe
  let W₀ : Gate B := localLiftA g_A * localLiftB g_B
  rw [operatorEffect_matter_eq_sum_ue]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp only [Matrix.single_apply, and_self, ↓reduceIte, one_smul]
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
      have hKronTerm (Z E : QMat) :
          (∑ p : Label B, (matterBlock W₀ p j)ᴴ * (Z ⊗ₖ E) * matterBlock W₀ p i) = 0 := by
        have hP (p : Label B) :
            (matterBlock W₀ p j)ᴴ * (Z ⊗ₖ E) * matterBlock W₀ p i =
              ((∑ s : Label B, u_j s • siteBlock g_A p s)ᴴ * Z *
                (∑ r : Label B, u_i r • siteBlock g_A p r)) ⊗ₖ (U_jᴴ * E * U_i) := by
          rw [matterBlock_localLiftA_mul_localLiftB_of_factoredColumn g_A g_B j u_j U_j hCol_j p,
            matterBlock_localLiftA_mul_localLiftB_of_factoredColumn g_A g_B i u_i U_i hCol_i p,
            Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        simp_rw [hP]
        have hSumK :
            (∑ p : Label B,
              ((∑ s : Label B, u_j s • siteBlock g_A p s)ᴴ * Z *
                (∑ r : Label B, u_i r • siteBlock g_A p r)) ⊗ₖ (U_jᴴ * E * U_i)) =
            (∑ p : Label B,
              (∑ s : Label B, u_j s • siteBlock g_A p s)ᴴ * Z *
                (∑ r : Label B, u_i r • siteBlock g_A p r)) ⊗ₖ (U_jᴴ * E * U_i) := by
          ext ⟨x1, y1⟩ ⟨x2, y2⟩
          simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
        rw [hSumK, hAllZ Z]
        ext ⟨x1, y1⟩ ⟨x2, y2⟩
        simp [Matrix.kroneckerMap_apply]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a2 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b2 _ => ?_
      rw [← Finset.smul_sum, hKronTerm, smul_zero]
    · intro k _ hkj; simp [Ne.symm hkj]
    · simp
  · intro k _ hki
    exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hki]
  · simp

/-- **INTRINSIC SINGLE-EDGE `r_op = 4` NON-EDGE CROSS-EFFECT CLOSURE (`S8-SingleEdge-r4-A`, ZERO Manual `HasFactoredColumn`!):**
On ANY single-edge `H` (`{x, y}`, `x ≠ y`) with `operatorSchmidtRank ctx = 4`:
if ANY `g_A ∈ G_A, g_B ∈ G_B`, ANY two distinct non-edge labels `i ≠ j` (`i, j ∉ {x, y}`), and ANY
`M : Matter` satisfy `operatorEffect (localLiftA g_A * localLiftB g_B) (Matrix.single i j 1) (M ⊗ 1) ≠ 0`,
then **`False` UNCONDITIONALLY** (automatically dispatching `siteBSubgroupSpan ctx ≠ ⊥` via `S7-Full-B`,
and `siteBSubgroupSpan ctx = ⊥` via `S8` + `S7-Cross` + `S7-Full-A`!)! -/
theorem singleEdge_r4_false_of_nonEdge_crossEffect_nonzero_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hxy : x ≠ y)
    (hSingle : ∀ a b : Label B, H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hFull : operatorSchmidtRank ctx = 4)
    (g_A g_B : SiteGate B) (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    (i j : Label B) (hij : i ≠ j)
    (hix : i ≠ x) (hiy : i ≠ y) (hjx : j ≠ x) (hjy : j ≠ y)
    (M : Matter)
    (hNe : operatorEffect (localLiftA g_A * localLiftB g_B) (Matrix.single i j (1 : ℂ))
      (M ⊗ₖ (1 : BusMat B)) ≠ 0) :
    False := by
  by_cases hBotB : siteBSubgroupSpan ctx = ⊥
  · obtain ⟨u_i, U_i, hUil, _, hCol_i⟩ :=
      singleEdge_siteBSubgroupSpan_eq_bot_implies_nonEdge_colFactored ctx H hk x y hxy hSingle
        hBotB hgB i hix hiy
    obtain ⟨u_j, U_j, hUjl, _, hCol_j⟩ :=
      singleEdge_siteBSubgroupSpan_eq_bot_implies_nonEdge_colFactored ctx H hk x y hxy hSingle
        hBotB hgB j hjx hjy
    have hHji : H j i = 0 := by
      by_contra hH
      rcases hSingle j i hH with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    have hX := (single_nonEdge_mem_kernel_and_sectorPure ctx H hk hij hHji).1
    exact ctx_false_of_r4_factoredColumns_crossEffect_nonzero_A ctx hFull g_A g_B hgA hgB
      i j hX u_i u_j U_i U_j hUil hUjl hCol_i hCol_j M hNe
  · have hPos : 0 < Module.finrank ℂ (siteBSubgroupSpan ctx) := by
      by_contra h0
      exact hBotB (Submodule.finrank_eq_zero.mp (by omega))
    obtain ⟨⟨N, hNmem⟩, hNne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPos
    exact ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceB_canon ctx hFull
      (siteBSubgroupSpan_le_fullSliceBSpan ctx hNmem) (by simpa using hNne)

omit [Nonempty B] in
private theorem operatorEffect_single_eval (W : Gate B) (i j : Label B) (M : Matter) :
    operatorEffect W (Matrix.single i j (1 : ℂ)) (M ⊗ₖ (1 : BusMat B)) =
      ∑ p : Label B, (matterBlock W p j)ᴴ * M * matterBlock W p i := by
  rw [operatorEffect_matter_eq_sum_ue]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Ne.symm hkj]
    · simp
  · intro k _ hki
    exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hki]
  · simp

omit [Nonempty B] in
private theorem swapPathMatrix_operatorEffect_single (W : Gate B) (i j : Label B) (M : Matter) :
    swapPathMatrix (operatorEffect (swapWholeMatrix W) (Matrix.single i j (1 : ℂ))
      (M ⊗ₖ (1 : BusMat B))) =
      operatorEffect W (Matrix.single i j (1 : ℂ)) (swapPathMatrix M ⊗ₖ (1 : BusMat B)) := by
  rw [operatorEffect_single_eval, operatorEffect_single_eval]
  have hSwapSum (f : Label B → Matter) :
      swapPathMatrix (∑ p : Label B, f p) = ∑ p : Label B, swapPathMatrix (f p) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [swapPathMatrix, Matrix.sum_apply]
  rw [hSwapSum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hMB (r c : Label B) :
      matterBlock (swapWholeMatrix W) r c = swapPathMatrix (matterBlock W r c) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [matterBlock, swapWholeMatrix, swapWholeEquiv, swapPathMatrix, Matrix.submatrix_apply]
  have hSwapMul (A C : Matter) :
      swapPathMatrix (A * C) = swapPathMatrix A * swapPathMatrix C := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [swapPathMatrix, Matrix.submatrix_apply, Matrix.mul_apply, Equiv.prodComm_apply]
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_comm]
    simp only [Prod.swap_prod_mk]
  have hSwapAdj (A : Matter) : swapPathMatrix Aᴴ = (swapPathMatrix A)ᴴ := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [swapPathMatrix, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
  have hSwapSwap (A : Matter) : swapPathMatrix (swapPathMatrix A) = A := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩; rfl
  rw [hMB p j, hMB p i, hSwapMul, hSwapMul, hSwapAdj, hSwapSwap, hSwapSwap]

/-- **INTRINSIC SINGLE-EDGE `r_op = 4` NON-EDGE CROSS-EFFECT CLOSURE (`S8-SingleEdge-r4-B`, Exact Site-B Mirror):** -/
theorem singleEdge_r4_false_of_nonEdge_crossEffect_nonzero_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hxy : x ≠ y)
    (hSingle : ∀ a b : Label B, H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hFull : operatorSchmidtRank ctx = 4)
    (g_A g_B : SiteGate B) (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    (i j : Label B) (hij : i ≠ j)
    (hix : i ≠ x) (hiy : i ≠ y) (hjx : j ≠ x) (hjy : j ≠ y)
    (M : Matter)
    (hNe : operatorEffect (localLiftB g_B * localLiftA g_A) (Matrix.single i j (1 : ℂ))
      (M ⊗ₖ (1 : BusMat B)) ≠ 0) :
    False := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  have hNeSw : operatorEffect (localLiftA g_B * localLiftB g_A) (Matrix.single i j (1 : ℂ))
      (swapPathMatrix M ⊗ₖ (1 : BusMat B)) ≠ 0 := by
    intro h0
    apply hNe
    have hW : swapWholeMatrix (localLiftA g_B * localLiftB g_A) = localLiftB g_B * localLiftA g_A := by
      rw [swapWholeMatrix_mul, swapWholeMatrix_localLiftA, swapWholeMatrix_localLiftB]
    have hEq := swapPathMatrix_operatorEffect_single (localLiftA g_B * localLiftB g_A) i j M
    rw [hW, h0] at hEq
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    have hE := congrFun (congrFun hEq (b1, a1)) (b2, a2)
    simpa [swapPathMatrix, Matrix.submatrix_apply] using hE
  exact singleEdge_r4_false_of_nonEdge_crossEffect_nonzero_A ctx.swap H hkSw x y hxy hSingle
    (by rw [operatorSchmidtRank_swap_eq, hFull]) g_B g_A
    ((localLiftA_mem_G_swap_iff ctx g_B).mpr hgB)
    ((localLiftB_mem_G_swap_iff ctx g_A).mpr hgA)
    i j hij hix hiy hjx hjy (swapPathMatrix M) hNeSw

/-- **INTRINSIC MULTI-EDGE `r_op = 4` ZERO-COLLAPSE CROSS-EFFECT CLOSURE (`S8-MultiEdge-ZeroCollapse-r4-A`):**
Works for **ARBITRARY multi-edge `H`** AND **ANY non-edge `(i, j)` (`i ≠ j, H j i = 0`, INCLUDING `i = x₀` or `j = y₀`!)**:
if `operatorSchmidtRank ctx = 4`, `g_B ∈ G_B` has `pairKraus g_B x₀ y₀ = 0` on ANY ONE edge `H x₀ y₀ ≠ 0`,
and `operatorEffect (localLiftA g_A * localLiftB g_B) (Matrix.single i j 1) (M ⊗ 1) ≠ 0`, then **`False` UNCONDITIONALLY**!
(Automatically closes `SA0_SB0_Res_r4` and `SA0_SB0_Rot_r4` with ZERO manual `HasFactoredColumn` / `u_i, U_i`!) -/
theorem multiEdge_r4_false_of_zeroCollapse_crossEffect_nonzero_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (g_A g_B : SiteGate B) (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x₀ y₀ : Label B} (hxy : x₀ ≠ y₀) (hHne : H x₀ y₀ ≠ 0)
    (hEdgeZero : ∀ Z : QMat, pairKraus g_B x₀ y₀ Z = 0)
    (i j : Label B) (hij : i ≠ j) (hHji : H j i = 0)
    (M : Matter)
    (hNe : operatorEffect (localLiftA g_A * localLiftB g_B) (Matrix.single i j (1 : ℂ))
      (M ⊗ₖ (1 : BusMat B)) ≠ 0) :
    False := by
  by_cases hBotB : siteBSubgroupSpan ctx = ⊥
  · obtain ⟨u_i, U_i, hUil, _, hCol_i⟩ :=
      multiEdge_siteBSubgroupSpan_eq_bot_global_colFactored_of_one_edge_zero ctx H hk
        hBotB hgB hxy hHne hEdgeZero i
    obtain ⟨u_j, U_j, hUjl, _, hCol_j⟩ :=
      multiEdge_siteBSubgroupSpan_eq_bot_global_colFactored_of_one_edge_zero ctx H hk
        hBotB hgB hxy hHne hEdgeZero j
    have hX := (single_nonEdge_mem_kernel_and_sectorPure ctx H hk hij hHji).1
    exact ctx_false_of_r4_factoredColumns_crossEffect_nonzero_A ctx hFull g_A g_B hgA hgB
      i j hX u_i u_j U_i U_j hUil hUjl hCol_i hCol_j M hNe
  · have hPos : 0 < Module.finrank ℂ (siteBSubgroupSpan ctx) := by
      by_contra h0
      exact hBotB (Submodule.finrank_eq_zero.mp (by omega))
    obtain ⟨⟨N, hNmem⟩, hNne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPos
    exact ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceB_canon ctx hFull
      (siteBSubgroupSpan_le_fullSliceBSpan ctx hNmem) (by simpa using hNne)

/-- **INTRINSIC MULTI-EDGE `r_op = 4` ZERO-COLLAPSE CROSS-EFFECT CLOSURE (`S8-MultiEdge-ZeroCollapse-r4-B`, Exact Site-B Mirror):** -/
theorem multiEdge_r4_false_of_zeroCollapse_crossEffect_nonzero_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (g_A g_B : SiteGate B) (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x₀ y₀ : Label B} (hxy : x₀ ≠ y₀) (hHne : H x₀ y₀ ≠ 0)
    (hEdgeZero : ∀ Z : QMat, pairKraus g_A x₀ y₀ Z = 0)
    (i j : Label B) (hij : i ≠ j) (hHji : H j i = 0)
    (M : Matter)
    (hNe : operatorEffect (localLiftB g_B * localLiftA g_A) (Matrix.single i j (1 : ℂ))
      (M ⊗ₖ (1 : BusMat B)) ≠ 0) :
    False := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  have hNeSw : operatorEffect (localLiftA g_B * localLiftB g_A) (Matrix.single i j (1 : ℂ))
      (swapPathMatrix M ⊗ₖ (1 : BusMat B)) ≠ 0 := by
    intro h0
    apply hNe
    have hW : swapWholeMatrix (localLiftA g_B * localLiftB g_A) = localLiftB g_B * localLiftA g_A := by
      rw [swapWholeMatrix_mul, swapWholeMatrix_localLiftA, swapWholeMatrix_localLiftB]
    have hEq := swapPathMatrix_operatorEffect_single (localLiftA g_B * localLiftB g_A) i j M
    rw [hW, h0] at hEq
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    have hE := congrFun (congrFun hEq (b1, a1)) (b2, a2)
    simpa [swapPathMatrix, Matrix.submatrix_apply] using hE
  exact multiEdge_r4_false_of_zeroCollapse_crossEffect_nonzero_A ctx.swap H hkSw
    (by rw [operatorSchmidtRank_swap_eq, hFull]) g_B g_A
    ((localLiftA_mem_G_swap_iff ctx g_B).mpr hgB)
    ((localLiftB_mem_G_swap_iff ctx g_A).mpr hgA)
    hxy hHne hEdgeZero i j hij hHji (swapPathMatrix M) hNeSw

/-- A `LocalLetter B` preserves a bus subset `S : Set (Label B)` when it maps no label in `S` outside `S`. -/
def LetterPreservesSet (S : Set (Label B)) : LocalLetter B → Prop
  | .siteA g => ∀ k ∈ S, ∀ p, p ∉ S → siteBlock g p k = 0
  | .siteB g => ∀ k ∈ S, ∀ p, p ∉ S → siteBlock g p k = 0

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem matterBlock_localLetter_eq_zero_of_preserves (S : Set (Label B)) (l : LocalLetter B)
    (hPres : LetterPreservesSet S l) {k p : Label B} (hk : k ∈ S) (hp : p ∉ S) :
    matterBlock l.toMatrix p k = 0 := by
  cases l with
  | siteA g =>
      have h0 : siteBlock g p k = 0 := hPres k hk p hp
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      have hE := congrFun (congrFun h0 a1) a2
      simp only [matterBlock, LocalLetter.toMatrix, Matrix.submatrix_apply,
        HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.zero_apply]
      by_cases hb : b1 = b2
      · subst hb; simpa [siteBlock] using hE
      · simp [hb]
  | siteB g =>
      have h0 : siteBlock g p k = 0 := hPres k hk p hp
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      have hE := congrFun (congrFun h0 b1) b2
      simp only [matterBlock, LocalLetter.toMatrix, Matrix.submatrix_apply,
        HeadlineShadowGQFTExclusion.localLiftB_apply, Matrix.zero_apply]
      by_cases ha : a1 = a2
      · subst ha; simpa [siteBlock] using hE
      · simp [ha]

omit [Nonempty B] in
/-- Inductive preservation of a bus subset `S` across ANY arbitrary-length `localCircuit word`. -/
theorem localCircuit_preserves_set (S : Set (Label B)) (word : List (LocalLetter B))
    (hAll : ∀ l ∈ word, LetterPreservesSet S l) :
    ∀ k ∈ S, ∀ p, p ∉ S → matterBlock (localCircuit word) p k = 0 := by
  induction word with
  | nil =>
      intro k hk p hp
      have hpk : p ≠ k := fun hEq => hp (hEq ▸ hk)
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp [localCircuit, matterBlock, Matrix.submatrix_apply, hpk]
  | cons l s ih =>
      intro k hk p hp
      have hPresL : LetterPreservesSet S l := hAll l (by simp)
      have hPresS : ∀ l' ∈ s, LetterPreservesSet S l' := fun l' hl' => hAll l' (by simp [hl'])
      have hIH := ih hPresS
      have hMulBlock :
          matterBlock (localCircuit (l :: s)) p k =
            ∑ r : Label B, matterBlock (localCircuit s) p r * matterBlock l.toMatrix r k := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp only [localCircuit, matterBlock, Matrix.submatrix_apply, Matrix.mul_apply,
          Matrix.sum_apply]
        rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_comm]
      rw [hMulBlock]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : r ∈ S
      · rw [hIH r hr p hp, Matrix.zero_mul]
      · rw [matterBlock_localLetter_eq_zero_of_preserves S l hPresL hk hr, Matrix.mul_zero]

/-- **UNCONDITIONAL ARBITRARY-WORD `S6-WordPreserve` EXCLUSION (Arbitrary `|B|`, Arbitrary `ω`, Arbitrary Word Length!):**
On ANY strict-B2 cross-order `QuantumContext B` with `ctx.T = localCircuit word`, reached comparison
`reachedOrderReflection ctx * (ω ⊗ 1) = (K ω) ⊗ diag(f)`, and marked cross-order edge `H x y ≠ 0`
(`x.1 = 0, y.1 = 1`), if EVERY letter in `word` preserves `{x, y}`, then **`False` UNCONDITIONALLY**!
(Hence EVERY valid cross-order circuit MUST contain at least one letter escaping `{x, y}`!) -/
theorem singleEdge_false_of_all_letters_preserve_edge
    (ctx : QuantumContext B) (H : BusMat B) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (x y : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hAll : ∀ l ∈ word, LetterPreservesSet ({x, y} : Set (Label B)) l) :
    False := by
  have hxy : x ≠ y := fun hEq => by
    have h1 := congrArg Prod.fst hEq
    rw [hx, hy] at h1
    exact zero_ne_one h1
  have hPres := localCircuit_preserves_set ({x, y} : Set (Label B)) word hAll
  refine ctx_false_of_marked_edge_maps_into_one_per_order ctx H hd hn hk K f hCompare
    x y hxy he x y hx hy ?_ ?_
  · intro p hp0 hpx
    have hpy : p ≠ y := fun hEq => by rw [hEq, hy] at hp0; exact one_ne_zero hp0
    have hpNot : p ∉ ({x, y} : Set (Label B)) := by simp [hpx, hpy]
    have hBlock : matterBlock ctx.T p x = 0 := by
      rw [hT]; exact hPres x (by simp) p hpNot
    simp [hBlock]
  · intro p hp1 hpy
    have hpx : p ≠ x := fun hEq => by rw [hEq, hx] at hp1; exact zero_ne_one hp1
    have hpNot : p ∉ ({x, y} : Set (Label B)) := by simp [hpx, hpy]
    have hBlock : matterBlock ctx.T p x = 0 := by
      rw [hT]; exact hPres x (by simp) p hpNot
    simp [hBlock]

end IntrinsicR4AndWordPreserve

/-! ## Section 4: Standalone Unconditional Chart-Level Consumer Returns (`11/1000`, ZERO `hBranch`!) -/

section StandaloneConsumerReturns

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S7-Clock-Comm-OffDiag-A` → `11/1000`, Arbitrary `r_op`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_commuting_clock_sameOrder_offDiag_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (U : QMat) (α β : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LA 0 * U = Matrix.diagonal α)
    (hD1 : Uᴴ * ctx.LA 1 * U = Matrix.diagonal β)
    (c : Qubit) (M : QMat)
    (hOrb : ∀ n : ℕ, ((ctx.LA c) ^ n)ᴴ * M * (ctx.LA c) ^ n ∈ fullSliceASpan ctx)
    (hOff : (Uᴴ * M * U) 1 0 ≠ 0 ∨ (Uᴴ * M * U) 0 1 ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_commuting_clock_sameOrder_offDiag_A ctx U α β hUl hUr hD0 hD1 c M hOrb hOff).elim

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S7-Clock-Comm-OffDiag-B` → `11/1000`, Arbitrary `r_op`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_commuting_clock_sameOrder_offDiag_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (U : QMat) (α β : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hD0 : Uᴴ * ctx.LB 0 * U = Matrix.diagonal α)
    (hD1 : Uᴴ * ctx.LB 1 * U = Matrix.diagonal β)
    (c : Qubit) (M : QMat)
    (hOrb : ∀ n : ℕ, ((ctx.LB c) ^ n)ᴴ * M * (ctx.LB c) ^ n ∈ fullSliceBSpan ctx)
    (hOff : (Uᴴ * M * U) 1 0 ≠ 0 ∨ (Uᴴ * M * U) 0 1 ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_false_of_commuting_clock_sameOrder_offDiag_B ctx U α β hUl hUr hD0 hD1 c M hOrb hOff).elim

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S8-SingleEdge-r4-A` → `11/1000`, Intrinsic, ZERO `HasFactoredColumn`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_singleEdge_r4_nonEdge_crossEffect_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label (Fin rest)) (hxy : x ≠ y)
    (hSingle : ∀ a b : Label (Fin rest), H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hFull : operatorSchmidtRank ctx = 4)
    (g_A g_B : SiteGate (Fin rest)) (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    (i j : Label (Fin rest)) (hij : i ≠ j)
    (hix : i ≠ x) (hiy : i ≠ y) (hjx : j ≠ x) (hjy : j ≠ y)
    (M : Matter)
    (hNe : operatorEffect (localLiftA g_A * localLiftB g_B) (Matrix.single i j (1 : ℂ))
      (M ⊗ₖ (1 : BusMat (Fin rest))) ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (singleEdge_r4_false_of_nonEdge_crossEffect_nonzero_A ctx H hk x y hxy hSingle hFull
    g_A g_B hgA hgB i j hij hix hiy hjx hjy M hNe).elim

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S8-SingleEdge-r4-B` → `11/1000`, Intrinsic, ZERO `HasFactoredColumn`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_singleEdge_r4_nonEdge_crossEffect_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label (Fin rest)) (hxy : x ≠ y)
    (hSingle : ∀ a b : Label (Fin rest), H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hFull : operatorSchmidtRank ctx = 4)
    (g_A g_B : SiteGate (Fin rest)) (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    (i j : Label (Fin rest)) (hij : i ≠ j)
    (hix : i ≠ x) (hiy : i ≠ y) (hjx : j ≠ x) (hjy : j ≠ y)
    (M : Matter)
    (hNe : operatorEffect (localLiftB g_B * localLiftA g_A) (Matrix.single i j (1 : ℂ))
      (M ⊗ₖ (1 : BusMat (Fin rest))) ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (singleEdge_r4_false_of_nonEdge_crossEffect_nonzero_B ctx H hk x y hxy hSingle hFull
    g_A g_B hgA hgB i j hij hix hiy hjx hjy M hNe).elim

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S8-MultiEdge-ZeroCollapse-r4-A` → `11/1000`, Arbitrary Multi-Edge `H`, Intrinsic, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_multiEdge_r4_zeroCollapse_crossEffect_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (g_A g_B : SiteGate (Fin rest)) (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x₀ y₀ : Label (Fin rest)} (hxy : x₀ ≠ y₀) (hHne : H x₀ y₀ ≠ 0)
    (hEdgeZero : ∀ Z : QMat, pairKraus g_B x₀ y₀ Z = 0)
    (i j : Label (Fin rest)) (hij : i ≠ j) (hHji : H j i = 0)
    (M : Matter)
    (hNe : operatorEffect (localLiftA g_A * localLiftB g_B) (Matrix.single i j (1 : ℂ))
      (M ⊗ₖ (1 : BusMat (Fin rest))) ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (multiEdge_r4_false_of_zeroCollapse_crossEffect_nonzero_A ctx H hk hFull
    g_A g_B hgA hgB hxy hHne hEdgeZero i j hij hHji M hNe).elim

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S8-MultiEdge-ZeroCollapse-r4-B` → `11/1000`, Arbitrary Multi-Edge `H`, Intrinsic, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_multiEdge_r4_zeroCollapse_crossEffect_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    (g_A g_B : SiteGate (Fin rest)) (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x₀ y₀ : Label (Fin rest)} (hxy : x₀ ≠ y₀) (hHne : H x₀ y₀ ≠ 0)
    (hEdgeZero : ∀ Z : QMat, pairKraus g_A x₀ y₀ Z = 0)
    (i j : Label (Fin rest)) (hij : i ≠ j) (hHji : H j i = 0)
    (M : Matter)
    (hNe : operatorEffect (localLiftB g_B * localLiftA g_A) (Matrix.single i j (1 : ℂ))
      (M ⊗ₖ (1 : BusMat (Fin rest))) ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (multiEdge_r4_false_of_zeroCollapse_crossEffect_nonzero_B ctx H hk hFull
    g_A g_B hgA hgB hxy hHne hEdgeZero i j hij hHji M hNe).elim

/-- **STANDALONE UNCONDITIONAL CONSUMER RETURN (`S6-WordPreserve` → `11/1000`, Arbitrary `|B|`, Arbitrary `ω`, Arbitrary Word Length, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_singleEdge_all_letters_preserve_edge
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest)) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label (Fin rest) → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (x y : Label (Fin rest)) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (word : List (LocalLetter (Fin rest))) (hT : ctx.T = localCircuit word)
    (hAll : ∀ l ∈ word, LetterPreservesSet ({x, y} : Set (Label (Fin rest))) l) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (singleEdge_false_of_all_letters_preserve_edge ctx H hd hn hk K f hCompare
    x y hx hy he word hT hAll).elim

end StandaloneConsumerReturns

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGISingleAndMultiEdgeClose
