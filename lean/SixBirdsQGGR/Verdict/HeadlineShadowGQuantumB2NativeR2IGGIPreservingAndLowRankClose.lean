import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIWordExtractClose

/-!
# Native Strict-B2 `r = 2` Cross-Order IG/GI: Universal `hCompare`+`Tᴴ`, Complete `Ker_T` `X_skew`, Squared-Gate Collapse & Equal-Weight Automorphisms (Module #189)

Thin strictly additive child module importing frozen Module #188
(`HeadlineShadowGQuantumB2NativeR2IGGIWordExtractClose.lean`) under
`ROUTE-IGGI-A-SIGNED-CLOCK-CAPTURE` (`WAVE-20261202I-IGGI-A-RESONANT-PRESERVING-AND-LOWRANK-CLOSE-NEON`, Round 11).

Zero `hBranch` wrappers, zero per-witness `hNe` hypotheses, zero `HasFactoredColumn` assumptions,
and zero standalone `D_A`/`D_B` gates. All theorems use ONLY standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]`.

## New Uniform Obstructions & Closures

1. **Section 1 (`UniversalHCompareAndAdjointT` — ALL `r_op ∈ {1, 2, 3, 4}`, ALL Clocks, ALL Graphs `H`, ZERO `word` Premise!):**
   - `compressedEffect_entry_eq_trace_matterBlock`: exact block-trace formula
     `compressedEffect ω W p a b = (ω * ((matterBlock W p a)ᴴ * matterBlock W p b)).trace`.
   - `compressedEffect_sum_order_zero_and_one_of_hCompare`: from literal `hCompare` (`F = Matrix.diagonal f`)
     and unitarity of `ctx.T`, proves `∑_{p.1 = 0} D_p(T)_{a,b} = 0` and `∑_{p.1 = 1} D_p(T)_{a,b} = 0`
     for every `a ≠ b`.
   - `exists_sameOrder_pair_compressedEffect_ne_zero_of_hCompare`: from `hk`, `hCompare`, and any edge
     `x ≠ y, H y x ≠ 0`, automatically extracts `p₀ ≠ p₁` of the SAME order (`p₀.1 = p₁.1`) with
     `D_{p₀}(T)_{y,x} ≠ 0` and `D_{p₁}(T)_{y,x} ≠ 0` (and nonzero blocks `T_{p₀,x}, T_{p₀,y}, T_{p₁,x}, T_{p₁,y}`).
   - `singleEdge_exists_isolated_row_active_of_hCompare`: on ANY single-edge cross-order `H` across ALL
     `r_op ∈ {1, 2, 3, 4}`, automatically extracts an isolated active row `k₀ ∉ {x, y}` (`D_{k₀}(T)_{y,x} ≠ 0`).
   - `ctx_T_adj_pop_and_matter_zero_of_missing_edge`: exact `ctx.hAnn` annihilation equations for `ctx.Tᴴ ∈ ctx.G`.
   - `bipartite_cross_order_false_of_hCompare_sameOrder_row_pop_ne_zero` &
     `bipartite_cross_order_false_of_hCompare_proportional_active_rows`: closes ANY bipartite cross-order graph `H`
     (single-edge, `m * K_2`, `K_{m,n}`) across ALL `r_op ∈ {1, 2, 3, 4}` and ALL clocks whenever active
     same-order rows have nonzero adjoint population pairing (e.g. proportional unitary blocks).
   - `hCompare_scalarK_block_omega_zero` & `hCompare_scalarK_invertible_omega_clock_split`: for scalar `K = c • 1`,
     proves `(c * f a)^2 = 1`, `T_{p,a} * ω = 0` on the forbidden order, `H a b ≠ 0 → f a = f b`, and for
     invertible `ω`, proves `D_a(Tᴴ)`, `B_M(Tᴴ)`, and `B_M(D * Tᴴ)` are all diagonal, yielding the exact
     order-split clock identity on `∑_{a.1 = 1} T_{p,a} (N - (C_A ⊗ C_B) N (C_A ⊗ C_B)ᴴ) T_{q,a}ᴴ`.

2. **Section 2 (`CompleteKerSkewEdgeClosures` — Complete `Ker_T` Skew-Edge Probe `X_skew`, ALL `r_op ∈ {1, 2, 3, 4}`, ALL Clocks, ALL Graphs `H`!):**
   - `skewEdge_mem_kernel`: `X_skew H x y := H x y • E_{x,y} - H y x • E_{y,x} ∈ Ker_T` for EVERY `x ≠ y` and `H`.
   - `skewEdge_pairKraus_diff_mem_fullSliceA/B` & `skewEdge_pairKraus_eq_of_r4_A/B`: exact `pairKraus` symmetry
     `H x y • pairKraus g y x Z = H y x • pairKraus g x y Z` at `r_op = 4` (directly closing skew violations).
   - `mixed_isolated_col_skew_phase_lock_A/B`: exact phase lock `H x y * u y * star (u x) = H y x * u x * star (u y)`
     across ALL `r_op ∈ {1, 2, 3, 4}` and ALL clocks.
   - `mixed_isolated_col_skew_clock_imag_zero_A/B`: `(ω * (C_A ⊗ C_B - C_Aᴴ ⊗ C_Bᴴ)).trace = 0` across ALL `r_op`.
   - `mixed_isolated_col_preserving_oppSite_skew_zero_A/B`: exact Site-B-only skew trace identity for ANY
     `{x, y}`-preserving opposite-site gate (`U` cancels completely!).
   - `skewEdge_clock_conj_mem_opKer_r4_A/B` & `skewEdge_clock_diag_false_of_i_clock_nonres_A/B`: `W = localLift[AB] g * D`
     on `X_skew(H, x, y)` yields `A₁ ⊗ E₁ - (C_Aᴴ A₁ C_Aᴴ) ⊗ (C_Bᴴ E₁ C_Bᴴ) ∈ opKer`, closing diagonal `A₁ ≠ 0`
     across ALL multi-edge/single-edge `H` at `r_op = 4` when `α 0^2 = -1`, `β 0^2 ≠ -1` (ZERO opposite-site gate!).

3. **Section 3 (`ResonantSingleEdgeSquaredCollapse` — Single-Edge `r_op = 4` `g²` Collapse & Sandwich Identities, ALL Clocks, ZERO Opposite-Site Premise!):**
   - `singleEdge_r4_mixed_col_false_of_singleton_isolated_row_A/B`: `g² ∈ ctx.G` kills EVERY single-edge `r_op = 4`
     mixed-isolated-column gate that has ANY singleton isolated row touching `{x, y}` across ALL clocks!
   - `singleEdge_r4_mixed_col_exists_mixed_isolated_row_A/B`: proves every surviving single-edge `r_op = 4`
     mixed-isolated-column gate MUST have a mixed isolated row `p₀ ∉ {x, y}` (`g_{p₀,x} ≠ 0 ∧ g_{p₀,y} ≠ 0`).
   - `mixed_isolated_col_direct_and_adj_pop_zero_A/B`: direct row-`x` and adjoint row-`x` population orthogonality.
   - `mixed_isolated_col_clock_sandwich_pop_zero_A/B`: exact `W = localLift[AB] gᴴ * D * localLift[AB] g` sandwich identity.
   - `mixed_isolated_col_and_row_skew_sandwich_zero_A/B`: exact `W = localLift[AB] g * D * localLift[AB] g` skew sandwich identity.

4. **Section 4 (`MultiEdgeEqualWeightAutClosure` — General Equal-Weight Automorphism Closure at `r_op = 4`):**
   - `multiEdge_r4_false_of_word_entangling_and_monomial_aut_injective_diff_A/B`: closes multi-edge `r_op = 4`
     monomial graph automorphisms (including EQUAL-WEIGHT automorphisms `‖c₁‖² = ‖c₂‖²`!) via finite-dimensional
     injectivity ⇒ surjectivity (`LinearMap.injective_iff_surjective`).

5. **Section 5 (`StandaloneConsumerReturns`):** Standalone chart-level `11/1000` consumer returns.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIPreservingAndLowRankClose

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
open HeadlineShadowGQuantumB2NativeR2IGGIWordExtractClose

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
  monomial_col_unitary_and_row_zero from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIWordClosure
open private posSemidef_entry_eq_zero_of_diag_zero qmat_expand_eigenUnit
  eigenUnit_conj_by_diag from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIWordExtractClose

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
private theorem matterBlock_conjTranspose_eq (W : Gate B) (p q : Label B) :
    matterBlock Wᴴ p q = (matterBlock W q p)ᴴ := by
  ext a b
  simp [matterBlock, Matrix.submatrix_apply, Matrix.conjTranspose_apply]

omit [Fintype B] [Nonempty B] in
private theorem matterBlock_sharedTemporalOp_eq (LA LB : Qubit → QMat) (p q : Label B) :
    matterBlock (sharedTemporalOp (B := B) LA LB) p q =
      if p = q then LA p.1 ⊗ₖ LB p.1 else 0 := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  by_cases hpq : p = q
  · subst hpq
    simp only [matterBlock, sharedTemporalOp, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, ↓reduceIte]
    rcases p with ⟨q, b⟩
    fin_cases q <;> simp [orderProj]
  · simp [matterBlock, sharedTemporalOp, Matrix.submatrix_apply, orderProj, hpq]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem trace_swap_kronecker (ω : Matter) (P Q : QMat) :
    (ω * (Q ⊗ₖ P)).trace = ((ω.reindex (Equiv.prodComm Qubit Qubit) (Equiv.prodComm Qubit Qubit)) * (P ⊗ₖ Q)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun a₂ _ => ?_
  change ω (a₁, b₁) (a₂, b₂) * (Q a₂ a₁ * P b₂ b₁) =
    ω (a₁, b₁) (a₂, b₂) * (P b₂ b₁ * Q a₂ a₁)
  ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- For a PSD matrix `ω` and any matrix `A`, `Tr(ω * Aᴴ * A) = 0` implies `A * ω = 0`! -/
private theorem mul_eq_zero_of_posSemidef_trace_conj_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {ω A : CMatrix n n} (hω : ω.PosSemidef) (hTr : (ω * (Aᴴ * A)).trace = 0) :
    A * ω = 0 := by
  have hPsd : (A * ω * Aᴴ).PosSemidef := hω.mul_mul_conjTranspose_same A
  have hTr' : (A * ω * Aᴴ).trace = 0 := by
    calc (A * ω * Aᴴ).trace = (Aᴴ * (A * ω)).trace := Matrix.trace_mul_comm _ _
      _ = ((Aᴴ * A) * ω).trace := by rw [Matrix.mul_assoc]
      _ = (ω * (Aᴴ * A)).trace := Matrix.trace_mul_comm _ _
      _ = 0 := hTr
  have hDiagNonneg : ∀ i : n, 0 ≤ ((A * ω * Aᴴ) i i).re := fun i => by
    have h0 := hPsd.2 (Finsupp.single i 1)
    have hEval : (Finsupp.single i (1 : ℂ)).sum (fun r xr =>
        (Finsupp.single i (1 : ℂ)).sum (fun c xc => star xr * (A * ω * Aᴴ) r c * xc)) =
        (A * ω * Aᴴ) i i := by simp
    rw [hEval] at h0
    exact (Complex.le_def.mp h0).1
  have hDiagIm : ∀ i : n, ((A * ω * Aᴴ) i i).im = 0 := fun i => by
    have hH := congrFun (congrFun hPsd.1.eq i) i
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at hH
    have hIm := congrArg Complex.im hH
    simp only [Complex.conj_im] at hIm
    linarith
  have hDiagRe0 : ∀ i : n, ((A * ω * Aᴴ) i i).re = 0 := by
    have hSum0 : ∑ i : n, ((A * ω * Aᴴ) i i).re = 0 := by
      have hRe := congrArg Complex.re hTr'
      simpa [Matrix.trace, Matrix.diag] using hRe
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hDiagNonneg k).mp hSum0 i (Finset.mem_univ i)
  have hDiag0 : ∀ i : n, (A * ω * Aᴴ) i i = 0 := fun i =>
    Complex.ext (hDiagRe0 i) (hDiagIm i)
  have hAωA : A * ω * Aᴴ = 0 := by
    ext i j
    exact posSemidef_entry_eq_zero_of_diag_zero hPsd (hDiag0 i) j
  -- Now prove `A * ω = 0` entrywise via `vᴴ ω v = 0 → ω v = 0` on every row of `A`!
  ext i j
  have hRow : (A * ω) i j = 0 := by
    -- Let `u k := star (A i k)`; then `(A * ω * Aᴴ) i i = star u ⬝ᵥ ω.mulVec u = 0`.
    -- Form `M := [[ω, ω * u], [(ω * u)ᴴ, 0]]`? Even simpler: `((A * ω) i j)` via `ω.mulVec (fun k => star (A i k))`!
    let w : n → ℂ := fun k => star (A i k)
    have hQuad0 : star w ⬝ᵥ ω.mulVec w = 0 := by
      have h0 := congrFun (congrFun hAωA i) i
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply] at h0
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, w, star_star]
      rw [← h0]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    -- Apply PSD nonnegativity to `t • w + e_j` for all `t : ℂ`!
    by_contra hne
    have hEval : (ω.mulVec w) j = star ((A * ω) i j) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, w]
      rw [star_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hωH : star (ω k j) = ω j k := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hω.1.eq j) k
      rw [star_mul', ← hωH, mul_comm]
    have hValNe : (ω.mulVec w) j ≠ 0 := by
      intro h0; apply hne
      have := congrArg star h0
      rw [hEval, star_star, star_zero] at this
      exact this
    have hForm : ∀ t : ℂ, 0 ≤ (t * (ω.mulVec w) j + star t * star ((ω.mulVec w) j) + ω j j).re := by
      intro t
      let v : n → ℂ := fun k => (if k = j then (1 : ℂ) else 0) + t * w k
      have hv0 := hω.2 (Finsupp.equivFunOnFinite.symm v)
      have hEqF : (Finsupp.equivFunOnFinite.symm v).sum (fun r xr =>
          (Finsupp.equivFunOnFinite.symm v).sum (fun c xc => star xr * ω r c * xc)) =
          star v ⬝ᵥ ω.mulVec v := by
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp [Finsupp.equivFunOnFinite, mul_assoc]
      rw [hEqF] at hv0
      have hExp : star v ⬝ᵥ ω.mulVec v =
          t * (ω.mulVec w) j + star t * star ((ω.mulVec w) j) + ω j j := by
        have hSym : star w ⬝ᵥ (fun r => ω r j) = star ((ω.mulVec w) j) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
          rw [star_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hωH : star (ω j r) = ω r j := by
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hω.1.eq r) j
          rw [star_mul', hωH, mul_comm]
        have hSplit : ∀ r : n,
            (ω.mulVec v) r = ω r j + t * (ω.mulVec w) r := fun r => by
          simp only [Matrix.mulVec, dotProduct, v]
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_eq_single j]
            · simp
            · intro c _ hcj; simp [hcj]
            · simp
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
        have hExp1 : star v ⬝ᵥ ω.mulVec v =
            ω j j + t * (ω.mulVec w) j + star t * (star w ⬝ᵥ (fun r => ω r j)) +
            (star t * t) * (star w ⬝ᵥ ω.mulVec w) := by
          simp only [dotProduct, Pi.star_apply]
          simp_rw [hSplit]
          have hStep : ∀ r : n,
              star (v r) * (ω r j + t * (ω.mulVec w) r) =
              ((if r = j then (1 : ℂ) else 0) * ω r j + t * ((if r = j then (1 : ℂ) else 0) * (ω.mulVec w) r)) +
              (star t * (star (w r) * ω r j) + (star t * t) * (star (w r) * (ω.mulVec w) r)) := fun r => by
            dsimp only [v]
            rw [star_add, star_mul']
            by_cases hrj : r = j
            · subst hrj; simp; ring
            · simp [hrj]; ring
          simp_rw [hStep, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hS1 : (∑ r : n, (if r = j then (1 : ℂ) else 0) * ω r j) = ω j j := by
            rw [Finset.sum_eq_single j] <;> simp (config := { contextual := true })
          have hS2 : (∑ r : n, (if r = j then (1 : ℂ) else 0) * (ω.mulVec w) r) = (ω.mulVec w) j := by
            rw [Finset.sum_eq_single j] <;> simp (config := { contextual := true })
          rw [hS1, hS2]
          ring
        rw [hExp1, hQuad0, mul_zero, add_zero, hSym]
        ring
      rw [hExp] at hv0
      exact (Complex.le_def.mp hv0).1
    let z := (ω.mulVec w) j
    let r : ℝ := (ω j j).re + 1
    have hNpos : (0 : ℝ) < Complex.normSq z := Complex.normSq_pos.mpr hValNe
    let t0 : ℂ := -((r / Complex.normSq z : ℝ) : ℂ) * star z
    have hRe := hForm t0
    have hCalc : t0 * z + star t0 * star z = -((2 * r : ℝ) : ℂ) := by
      have hP1 : star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      have hP2 : z * star z = ((Complex.normSq z : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      have hSt : star t0 = -((r / Complex.normSq z : ℝ) : ℂ) * z := by
        simp only [t0, star_mul', star_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      rw [hSt]
      calc t0 * z + -((r / Complex.normSq z : ℝ) : ℂ) * z * star z
          = -((r / Complex.normSq z : ℝ) : ℂ) * (star z * z) +
            -((r / Complex.normSq z : ℝ) : ℂ) * (z * star z) := by dsimp only [t0]; ring
        _ = -((r / Complex.normSq z : ℝ) : ℂ) * ((Complex.normSq z : ℝ) : ℂ) +
            -((r / Complex.normSq z : ℝ) : ℂ) * ((Complex.normSq z : ℝ) : ℂ) := by rw [hP1, hP2]
        _ = -((2 * r : ℝ) : ℂ) := by
            push_cast
            have hNz : (Complex.normSq z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hNpos)
            field_simp [hNz]; ring
    have hωDiagNonneg : 0 ≤ (ω j j).re := by
      have h0 := hω.2 (Finsupp.single j 1)
      have hEv : (Finsupp.single j (1 : ℂ)).sum (fun r xr =>
          (Finsupp.single j (1 : ℂ)).sum (fun c xc => star xr * ω r c * xc)) = ω j j := by simp
      rw [hEv] at h0
      exact (Complex.le_def.mp h0).1
    rw [hCalc] at hRe
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hRe
    dsimp only [r] at hRe
    linarith
  exact hRow

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- For a finite sum of `A_kᴴ * A_k`, if the sum is `0` then every `A_k = 0`. -/
private theorem eq_zero_of_sum_conjTranspose_mul_eq_zero {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {S : Finset ι} {f : ι → CMatrix n n} (hSum : ∑ k ∈ S, (f k)ᴴ * f k = 0)
    {k : ι} (hk : k ∈ S) : f k = 0 := by
  have hTr0 : (∑ j ∈ S, ((f j)ᴴ * f j).trace).re = 0 := by
    rw [← Matrix.trace_sum, hSum, Matrix.trace_zero, Complex.zero_re]
  have hTerm : ∀ j : ι, (((f j)ᴴ * f j).trace).re = ∑ a : n, ∑ b : n, Complex.normSq (f j b a) := by
    intro j
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  rw [Complex.re_sum] at hTr0
  simp_rw [hTerm] at hTr0
  have hk0 : ∑ a : n, ∑ b : n, Complex.normSq (f k b a) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _).mp hTr0 k hk
  ext b a
  have ha0 : ∑ b' : n, Complex.normSq (f k b' a) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a' _ =>
      Finset.sum_nonneg fun b' _ => Complex.normSq_nonneg _).mp hk0 a (Finset.mem_univ a)
  have hb0 : Complex.normSq (f k b a) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => Complex.normSq_nonneg _).mp ha0 b (Finset.mem_univ b)
  exact Complex.normSq_eq_zero.mp hb0

end LocalHelpers

/-! ## Section 1: Universal `hCompare` + `Tᴴ` Native Extraction & Direct-`False` Closures (ALL `r_op ∈ {1, 2, 3, 4}`!) -/

section UniversalHCompareAndAdjointT

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
/-- Exact block-trace formula for `compressedEffect`:
`compressedEffect ω W p a b = (ω * ((matterBlock W p a)ᴴ * matterBlock W p b)).trace`. -/
theorem compressedEffect_entry_eq_trace_matterBlock
    (ω : Matter) (W : Gate B) (p a b : Label B) :
    compressedEffect ω W p a b =
      (ω * ((matterBlock W p a)ᴴ * matterBlock W p b)).trace := by
  simp only [compressedEffect, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  congr 1
  have hProdSum : ∀ f : Path × Label B → ℂ, ∑ x : Path × Label B, f x = ∑ q : Path, ∑ l : Label B, f (q, l) :=
    fun f => Fintype.sum_prod_type f
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.single_apply, matterBlock, Matrix.submatrix_apply]
  rw [hProdSum]
  simp_rw [hProdSum]
  rw [Finset.sum_comm, Finset.sum_eq_single p]
  · refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single p]
      · simp
      · intro y _ hyp; simp [Ne.symm hyp]
      · simp
    · intro x _ hxq; exact Finset.sum_eq_zero fun y _ => by simp [hxq]
    · simp
  · intro l _ hlp
    refine Finset.sum_eq_zero fun q _ => ?_
    have h0 : (∑ x : Path, ∑ y : Label B,
        star (W (x, y) (s, a)) * ((if x = q then (1 : ℂ) else 0) * (if p = y ∧ p = l then 1 else 0))) = 0 :=
      Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp [Ne.symm hlp]
    rw [h0, zero_mul]
  · simp

/-- **UNIVERSAL `hCompare` ORDER-SECTOR SUM VANISHING (ALL `r_op ∈ {1, 2, 3, 4}`, ALL Clocks, ALL Graphs `H`):**
From literal `hCompare : reachedOrderReflection ctx * (ω ⊗ 1) = (K * ω) ⊗ diag(f)` and unitarity of
`ctx.T`, BOTH the order-`0` sum and order-`1` sum of `compressedEffect ω T p a b` vanish identically for
every off-diagonal pair `a ≠ b`! -/
theorem compressedEffect_sum_order_zero_and_one_of_hCompare
    (ctx : QuantumContext B) (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    {a b : Label B} (hab : a ≠ b) :
    (∑ p ∈ Finset.univ.filter (fun p : Label B => p.1 = 0),
        compressedEffect ctx.ω.matrix ctx.T p a b = 0) ∧
    (∑ p ∈ Finset.univ.filter (fun p : Label B => p.1 = 1),
        compressedEffect ctx.ω.matrix ctx.T p a b = 0) := by
  have hTU := ctx.hG_unit ctx.T ctx.hT_mem
  have hSumAll : ∑ p : Label B, compressedEffect ctx.ω.matrix ctx.T p a b = 0 := by
    simp_rw [compressedEffect_entry_eq_trace_matterBlock]
    rw [← Matrix.trace_sum, ← Matrix.mul_sum]
    have hOrth : ∑ p : Label B, (matterBlock ctx.T p a)ᴴ * matterBlock ctx.T p b = 0 := by
      have hMul := matterBlock_mul_eq ctx.Tᴴ ctx.T a b
      rw [hTU.1] at hMul
      have hZero : matterBlock (1 : Gate B) a b = 0 := by
        ext r s; simp [matterBlock, Matrix.submatrix_apply, hab]
      rw [hZero] at hMul
      simp_rw [matterBlock_conjTranspose_eq] at hMul
      exact hMul.symm
    rw [hOrth, Matrix.mul_zero, Matrix.trace_zero]
  have hDiff : (∑ p ∈ Finset.univ.filter (fun p : Label B => p.1 = 0),
        compressedEffect ctx.ω.matrix ctx.T p a b) -
      (∑ p ∈ Finset.univ.filter (fun p : Label B => p.1 = 1),
        compressedEffect ctx.ω.matrix ctx.T p a b) = 0 := by
    -- Compute the `(a, b)` block of `reachedOrderReflection ctx * (ω ⊗ 1)` from `hCompare`: it is `0`!
    have hBlk0 : matterBlock (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) a b = 0 := by
      rw [hCompare]
      ext r s
      simp [matterBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hab]
    have hTr0 : (matterBlock (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) a b).trace = 0 := by
      rw [hBlk0, Matrix.trace_zero]
    have hBlkExp : matterBlock (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) a b =
        (∑ p : Label B, (if p.1 = 0 then (1 : ℂ) else -1) •
          ((matterBlock ctx.T p a)ᴴ * matterBlock ctx.T p b)) * ctx.ω.matrix := by
      have h1 : matterBlock (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) a b =
          matterBlock (reachedOrderReflection ctx) a b * ctx.ω.matrix := by
        rw [matterBlock_mul_eq, Finset.sum_eq_single b]
        · have hKb : matterBlock (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) b b = ctx.ω.matrix := by
            ext r s; simp [matterBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
          rw [hKb]
        · intro q _ hqb
          have hKq : matterBlock (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) q b = 0 := by
            ext r s; simp [matterBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hqb]
          rw [hKq, Matrix.mul_zero]
        · simp
      rw [h1]
      congr 1
      simp only [reachedOrderReflection]
      rw [matterBlock_mul_eq]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [matterBlock_mul_eq, Finset.sum_eq_single p]
      · have hSign : matterBlock (outputOrderSign (M := Label B) Prod.fst) p p =
            (if p.1 = 0 then (1 : ℂ) else -1) • (1 : Matter) := by
          ext r s
          by_cases hrs : r = s
          · subst hrs; simp [matterBlock, Matrix.submatrix_apply, outputOrderSign]
          · simp [matterBlock, Matrix.submatrix_apply, outputOrderSign, hrs]
        rw [hSign, matterBlock_conjTranspose_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      · intro q _ hqp
        have hSign0 : matterBlock (outputOrderSign (M := Label B) Prod.fst) q p = 0 := by
          ext r s
          have hne : (r, q) ≠ (s, p) := fun h => hqp (congrArg Prod.snd h)
          simp [matterBlock, Matrix.submatrix_apply, outputOrderSign, Matrix.diagonal_apply_ne _ hne]
        rw [hSign0, Matrix.mul_zero]
      · simp
    rw [hBlkExp, Matrix.trace_mul_comm, Matrix.mul_sum, Matrix.trace_sum] at hTr0
    have hPart : (∑ p : Label B, (ctx.ω.matrix * ((if p.1 = 0 then (1 : ℂ) else -1) •
          ((matterBlock ctx.T p a)ᴴ * matterBlock ctx.T p b))).trace) =
        (∑ p ∈ Finset.univ.filter (fun p : Label B => p.1 = 0),
          compressedEffect ctx.ω.matrix ctx.T p a b) -
        (∑ p ∈ Finset.univ.filter (fun p : Label B => p.1 = 1),
          compressedEffect ctx.ω.matrix ctx.T p a b) := by
      have hDisj : Disjoint (Finset.univ.filter (fun p : Label B => p.1 = 0))
          (Finset.univ.filter (fun p : Label B => p.1 = 1)) := by
        rw [Finset.disjoint_left]
        intro p hp0 hp1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp0 hp1
        rw [hp0] at hp1; exact zero_ne_one hp1
      have hCov : Finset.univ.filter (fun p : Label B => p.1 = 0) ∪
          Finset.univ.filter (fun p : Label B => p.1 = 1) = (Finset.univ : Finset (Label B)) := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases p with ⟨q, b'⟩; fin_cases q <;> simp
      conv_lhs => rw [← hCov, Finset.sum_union hDisj]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun p hp => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [if_pos hp, one_smul, compressedEffect_entry_eq_trace_matterBlock]
      · refine Finset.sum_congr rfl fun p hp => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hne : p.1 ≠ 0 := by rw [hp]; exact one_ne_zero
        rw [if_neg hne, neg_one_smul, Matrix.mul_neg, Matrix.trace_neg,
          compressedEffect_entry_eq_trace_matterBlock]
    rw [← hPart]; exact hTr0
  have hSumSplit : (∑ p ∈ Finset.univ.filter (fun p : Label B => p.1 = 0),
        compressedEffect ctx.ω.matrix ctx.T p a b) +
      (∑ p ∈ Finset.univ.filter (fun p : Label B => p.1 = 1),
        compressedEffect ctx.ω.matrix ctx.T p a b) = 0 := by
    have hDisj : Disjoint (Finset.univ.filter (fun p : Label B => p.1 = 0))
        (Finset.univ.filter (fun p : Label B => p.1 = 1)) := by
      rw [Finset.disjoint_left]
      intro p hp0 hp1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp0 hp1
      rw [hp0] at hp1; exact zero_ne_one hp1
    have hCov : Finset.univ.filter (fun p : Label B => p.1 = 0) ∪
        Finset.univ.filter (fun p : Label B => p.1 = 1) = (Finset.univ : Finset (Label B)) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases p with ⟨q, b'⟩; fin_cases q <;> simp
    rw [← Finset.sum_union hDisj, hCov]; exact hSumAll
  constructor
  · linear_combination (1 / 2 : ℂ) * hSumSplit + (1 / 2 : ℂ) * hDiff
  · linear_combination (1 / 2 : ℂ) * hSumSplit - (1 / 2 : ℂ) * hDiff

/-- **AUTOMATIC SAME-ORDER ACTIVE-ROW PAIR EXTRACTOR FROM `hCompare` (ALL `r_op ∈ {1, 2, 3, 4}`, ALL Graphs `H`!):**
From `hk`, `hCompare`, and ANY edge `x ≠ y, H y x ≠ 0`, automatically extracts TWO DISTINCT labels
`p₀ ≠ p₁` of the **SAME ORDER** (`p₀.1 = p₁.1`) with BOTH `compressedEffect ω T p₀ y x ≠ 0` and
`compressedEffect ω T p₁ y x ≠ 0` (hence `matterBlock T p₀ x ≠ 0, T p₀ y ≠ 0, T p₁ x ≠ 0, T p₁ y ≠ 0`)! -/
theorem exists_sameOrder_pair_compressedEffect_ne_zero_of_hCompare
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    {x y : Label B} (hxy : x ≠ y) (hHyx : H y x ≠ 0) :
    ∃ p₀ p₁ : Label B, p₀ ≠ p₁ ∧ p₀.1 = p₁.1 ∧
      compressedEffect ctx.ω.matrix ctx.T p₀ y x ≠ 0 ∧
      compressedEffect ctx.ω.matrix ctx.T p₁ y x ≠ 0 ∧
      matterBlock ctx.T p₀ x ≠ 0 ∧ matterBlock ctx.T p₀ y ≠ 0 ∧
      matterBlock ctx.T p₁ x ≠ 0 ∧ matterBlock ctx.T p₁ y ≠ 0 := by
  -- First, `Matrix.single x y 1 ∉ Ker_T`, so some `p₀` has `(compressedEffect ω T p₀ * E_{x,y}).trace ≠ 0`, i.e., `D_{p₀} y x ≠ 0`!
  have hNotKer : ¬ InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single x y (1 : ℂ)) := by
    rw [hk]
    intro ⟨_, hTr⟩
    have hEq : (H * Matrix.single x y (1 : ℂ)).trace = H y x := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single x]
        · simp
        · intro k _ hkx; simp [Ne.symm hkx]
        · simp
      · intro i _ hiy
        exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hiy]
      · simp
    rw [hEq] at hTr; exact hHyx hTr
  have hOrd0 : ∀ c : Qubit, (orderProj (B := B) c * Matrix.single x y (1 : ℂ)).trace = 0 := by
    intro c
    rw [trace_orderProj_mul]
    refine Finset.sum_eq_zero fun s _ => ?_
    simp only [Matrix.single_apply]
    split_ifs with h
    · exact (hxy (h.1.trans h.2.symm)).elim
    · rfl
  have hEx0 : ∃ p₀ : Label B, compressedEffect ctx.ω.matrix ctx.T p₀ y x ≠ 0 := by
    by_contra hAll
    push_neg at hAll
    apply hNotKer
    refine ⟨fun j => ?_, hOrd0⟩
    have hTrEq : (compressedEffect ctx.ω.matrix ctx.T j * Matrix.single x y (1 : ℂ)).trace =
        compressedEffect ctx.ω.matrix ctx.T j y x := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single x]
        · simp
        · intro k _ hkx; simp [Ne.symm hkx]
        · simp
      · intro i _ hiy
        exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hiy]
      · simp
    rw [hTrEq]; exact hAll j
  obtain ⟨p₀, hp₀⟩ := hEx0
  have hSums := compressedEffect_sum_order_zero_and_one_of_hCompare ctx K f hCompare (Ne.symm hxy)
  have hSecSum : ∑ p ∈ Finset.univ.filter (fun p : Label B => p.1 = p₀.1),
      compressedEffect ctx.ω.matrix ctx.T p y x = 0 := by
    rcases p₀ with ⟨q₀, b₀⟩
    fin_cases q₀
    · exact hSums.1
    · exact hSums.2
  have hEx1 : ∃ p₁ ∈ Finset.univ.filter (fun p : Label B => p.1 = p₀.1),
      p₁ ≠ p₀ ∧ compressedEffect ctx.ω.matrix ctx.T p₁ y x ≠ 0 := by
    by_contra hNone
    push_neg at hNone
    rw [Finset.sum_eq_single p₀] at hSecSum
    · exact hp₀ hSecSum
    · intro p hp hne; exact hNone p hp hne
    · intro hNot; exact (hNot (by simp)).elim
  obtain ⟨p₁, hp₁Mem, hp₁ne, hp₁⟩ := hEx1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁Mem
  have hBlks : ∀ p : Label B, compressedEffect ctx.ω.matrix ctx.T p y x ≠ 0 →
      matterBlock ctx.T p x ≠ 0 ∧ matterBlock ctx.T p y ≠ 0 := by
    intro p hp
    rw [compressedEffect_entry_eq_trace_matterBlock] at hp
    refine ⟨fun h0 => hp (by rw [h0, Matrix.mul_zero, Matrix.mul_zero, Matrix.trace_zero]),
      fun h0 => hp (by rw [h0, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero])⟩
  exact ⟨p₀, p₁, Ne.symm hp₁ne, hp₁Mem.symm, hp₀, hp₁,
    (hBlks p₀ hp₀).1, (hBlks p₀ hp₀).2, (hBlks p₁ hp₁).1, (hBlks p₁ hp₁).2⟩

/-- **AUTOMATIC ISOLATED ACTIVE-ROW EXTRACTOR ON SINGLE-EDGE CROSS-ORDER `H` (ALL `r_op ∈ {1, 2, 3, 4}`!):**
On ANY single-edge cross-order `H` (`x.1 = 0, y.1 = 1`), `hCompare` automatically guarantees an isolated
label `k₀ ∉ {x, y}` (`k₀ ≠ x ∧ k₀ ≠ y`) with `compressedEffect ω T k₀ y x ≠ 0` (`T_{k₀,x} ≠ 0 ∧ T_{k₀,y} ≠ 0`)! -/
theorem singleEdge_exists_isolated_row_active_of_hCompare
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    {x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1) (hHyx : H y x ≠ 0) :
    ∃ k₀ : Label B, k₀ ≠ x ∧ k₀ ≠ y ∧
      compressedEffect ctx.ω.matrix ctx.T k₀ y x ≠ 0 ∧
      matterBlock ctx.T k₀ x ≠ 0 ∧ matterBlock ctx.T k₀ y ≠ 0 := by
  have hxy : x ≠ y := fun h => by have := congrArg Prod.fst h; rw [hx, hy] at this; exact zero_ne_one this
  obtain ⟨p₀, p₁, hne, hord, hp0, hp1, hx0, hy0, hx1, hy1⟩ :=
    exists_sameOrder_pair_compressedEffect_ne_zero_of_hCompare ctx H hk K f hCompare hxy hHyx
  by_cases hp0x : p₀ = x
  · refine ⟨p₁, fun h => hne (hp0x.trans h.symm), fun h => ?_, hp1, hx1, hy1⟩
    have := hord.symm; rw [h, hp0x, hx, hy] at this; exact one_ne_zero this
  · by_cases hp0y : p₀ = y
    · refine ⟨p₁, fun h => ?_, fun h => hne (hp0y.trans h.symm), hp1, hx1, hy1⟩
      have := hord.symm; rw [h, hp0y, hx, hy] at this; exact zero_ne_one this
    · exact ⟨p₀, hp0x, hp0y, hp0, hx0, hy0⟩

/-- **ADJOINT `Tᴴ` ANNIHILATION ON ANY MISSING EDGE (ALL `r_op ∈ {1, 2, 3, 4}`, ALL Graphs `H`!):**
From `ctx.hAnn` on `ctx.Tᴴ ∈ ctx.G` and ANY missing edge `p₀ ≠ p₁, H p₁ p₀ = 0`:
both the adjoint population pairing `(ω * (T_{p₀,a} * T_{p₁,a}ᴴ)).trace = 0` for every column `a`
AND the adjoint matter pairing `(ω * (∑ a, T_{p₀,a} * M * T_{p₁,a}ᴴ)).trace = 0` for every `M : Matter`! -/
theorem ctx_T_adj_pop_and_matter_zero_of_missing_edge
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {p₀ p₁ : Label B} (hne : p₀ ≠ p₁) (hMiss : H p₁ p₀ = 0) :
    (∀ a : Label B, (ctx.ω.matrix * (matterBlock ctx.T p₀ a * (matterBlock ctx.T p₁ a)ᴴ)).trace = 0) ∧
    (∀ M : Matter, (ctx.ω.matrix * (∑ a : Label B,
      matterBlock ctx.T p₀ a * M * (matterBlock ctx.T p₁ a)ᴴ)).trace = 0) := by
  have hTadj : ctx.Tᴴ ∈ ctx.G := ctx.hG_adj ctx.T ctx.hT_mem
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single p₀ p₁ (1 : ℂ)) :=
    (single_nonEdge_mem_kernel_and_sectorPure ctx H hk hne hMiss).1
  have hAnn := ctx.hAnn ctx.Tᴴ hTadj (Matrix.single p₀ p₁ (1 : ℂ)) hX
  constructor
  · intro a
    have hPop := hAnn.2 a
    have hTrEq : (compressedEffect ctx.ω.matrix ctx.Tᴴ a * Matrix.single p₀ p₁ (1 : ℂ)).trace =
        compressedEffect ctx.ω.matrix ctx.Tᴴ a p₁ p₀ := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [Finset.sum_eq_single p₁]
      · rw [Finset.sum_eq_single p₀]
        · simp
        · intro k _ hk0; simp [Ne.symm hk0]
        · simp
      · intro i _ hi1; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hi1]
      · simp
    rw [hTrEq, compressedEffect_entry_eq_trace_matterBlock, matterBlock_conjTranspose_eq,
      matterBlock_conjTranspose_eq, Matrix.conjTranspose_conjTranspose] at hPop
    -- Note `hPop` has `(ω * (T_{p₁,a} * T_{p₀,a}ᴴ)).trace = 0`; take star / Hermiticity of `ω`!
    have hStar := congrArg star hPop
    rw [star_zero, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ctx.ω.positive.1.eq, Matrix.trace_mul_comm] at hStar
    exact hStar
  · intro M
    have hMem : operatorEffect ctx.Tᴴ (Matrix.single p₀ p₁ (1 : ℂ)) (M ⊗ₖ (1 : BusMat B)) ∈
        operatorKernelSpan ctx :=
      Submodule.subset_span ⟨(⟨ctx.Tᴴ, hTadj⟩, ⟨Matrix.single p₀ p₁ (1 : ℂ), hX⟩, M, 0), by simp⟩
    have hZero := ctx_operatorKernelSpan_trace_zero ctx hMem
    rw [operatorEffect_single_eval] at hZero
    simp_rw [matterBlock_conjTranspose_eq, Matrix.conjTranspose_conjTranspose] at hZero
    -- `hZero` is `(ω * ∑ a, T_{p₁,a} * M * T_{p₀,a}ᴴ).trace = 0`; substitute `Mᴴ` and take star!
    have hMem' : operatorEffect ctx.Tᴴ (Matrix.single p₀ p₁ (1 : ℂ)) (Mᴴ ⊗ₖ (1 : BusMat B)) ∈
        operatorKernelSpan ctx :=
      Submodule.subset_span ⟨(⟨ctx.Tᴴ, hTadj⟩, ⟨Matrix.single p₀ p₁ (1 : ℂ), hX⟩, Mᴴ, 0), by simp⟩
    have hZero' := ctx_operatorKernelSpan_trace_zero ctx hMem'
    rw [operatorEffect_single_eval] at hZero'
    simp_rw [matterBlock_conjTranspose_eq, Matrix.conjTranspose_conjTranspose] at hZero'
    have hStar := congrArg star hZero'
    rw [star_zero, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, ctx.ω.positive.1.eq,
      Matrix.conjTranspose_sum, Matrix.trace_mul_comm] at hStar
    have hSumEq : (∑ a : Label B, (matterBlock ctx.T p₁ a * Mᴴ * (matterBlock ctx.T p₀ a)ᴴ)ᴴ) =
        ∑ a : Label B, matterBlock ctx.T p₀ a * M * (matterBlock ctx.T p₁ a)ᴴ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rwa [hSumEq] at hStar

/-- **UNIVERSAL BIPARTITE CROSS-ORDER `hCompare` + `Tᴴ` CLOSURE (ALL `r_op ∈ {1, 2, 3, 4}`, ALL Clocks, ZERO `word`!):**
On ANY bipartite cross-order graph `H` (`∀ a b, a.1 = b.1 → H a b = 0`, covering EVERY single-edge cross-order `H`,
EVERY `m * K_2`, EVERY `K_{m,n}`!) at ANY rank `r_op ∈ {1, 2, 3, 4}` and ANY clocks: if every pair of
same-order active rows `(p₀, p₁)` (`p₀ ≠ p₁, p₀.1 = p₁.1, D_{p₀}(T)_{y,x} ≠ 0, D_{p₁}(T)_{y,x} ≠ 0`) has
some column `a` with `(ω * (T_{p₀,a} * T_{p₁,a}ᴴ)).trace ≠ 0`, then **`False`**! -/
theorem bipartite_cross_order_false_of_hCompare_sameOrder_row_pop_ne_zero
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hBip : ∀ a b : Label B, a.1 = b.1 → H a b = 0)
    {x y : Label B} (hxy : x ≠ y) (hHyx : H y x ≠ 0)
    (hPopNe : ∀ p₀ p₁ : Label B, p₀ ≠ p₁ → p₀.1 = p₁.1 →
      compressedEffect ctx.ω.matrix ctx.T p₀ y x ≠ 0 →
      compressedEffect ctx.ω.matrix ctx.T p₁ y x ≠ 0 →
      ∃ a : Label B, (ctx.ω.matrix * (matterBlock ctx.T p₀ a * (matterBlock ctx.T p₁ a)ᴴ)).trace ≠ 0) :
    False := by
  obtain ⟨p₀, p₁, hne, hord, hp0, hp1, _, _, _, _⟩ :=
    exists_sameOrder_pair_compressedEffect_ne_zero_of_hCompare ctx H hk K f hCompare hxy hHyx
  obtain ⟨a, haNe⟩ := hPopNe p₀ p₁ hne hord hp0 hp1
  exact haNe ((ctx_T_adj_pop_and_matter_zero_of_missing_edge ctx H hk hne (hBip p₁ p₀ hord.symm)).1 a)

/-- **COROLLARY (Proportional Unitary Blocks on Same-Order Active Rows → `False`, ALL `r_op ∈ {1, 2, 3, 4}`, ALL Bipartite Cross-Order `H`!):**
Directly closes every circuit where active same-order rows share a unitary up to nonzero scalars
(`T_{p₀,a} = c₀ • U, T_{p₁,a} = c₁ • U`), covering single-edge, equal-weight `2*K_2`, and `r_op ∈ {1, 2, 3, 4}`! -/
theorem bipartite_cross_order_false_of_hCompare_proportional_active_rows
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hBip : ∀ a b : Label B, a.1 = b.1 → H a b = 0)
    {x y : Label B} (hxy : x ≠ y) (hHyx : H y x ≠ 0)
    (hProp : ∀ p₀ p₁ : Label B, p₀ ≠ p₁ → p₀.1 = p₁.1 →
      compressedEffect ctx.ω.matrix ctx.T p₀ y x ≠ 0 →
      compressedEffect ctx.ω.matrix ctx.T p₁ y x ≠ 0 →
      ∃ (a : Label B) (c₀ c₁ : ℂ) (U : Matter),
        c₀ ≠ 0 ∧ c₁ ≠ 0 ∧ U * Uᴴ = 1 ∧
        matterBlock ctx.T p₀ a = c₀ • U ∧ matterBlock ctx.T p₁ a = c₁ • U) :
    False := by
  refine bipartite_cross_order_false_of_hCompare_sameOrder_row_pop_ne_zero
    ctx H hk K f hCompare hBip hxy hHyx fun p₀ p₁ hne hord hp0 hp1 => ?_
  obtain ⟨a, c₀, c₁, U, hc0, hc1, hUr, h0, h1⟩ := hProp p₀ p₁ hne hord hp0 hp1
  refine ⟨a, ?_⟩
  have hProd : (c₀ • U) * (c₁ • U)ᴴ = (c₀ * star c₁) • (1 : Matter) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hUr]
  rw [h0, h1, hProd, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, ctx.ω.trace_one,
    smul_eq_mul, mul_one]
  exact mul_ne_zero hc0 (star_ne_zero.mpr hc1)

/-- **SCALAR-`K` `hCompare` FORBIDDEN-ORDER KILLING (`ALL r_op ∈ {1, 2, 3, 4}`, ALL Graphs `H`!):**
When `hCompare` has `K = c • 1` (`c ≠ 0`), proves `(c * f a)^2 = 1` for every `a`, AND
`matterBlock ctx.T p a * ctx.ω.matrix = 0` whenever `(c * f a = 1 ∧ p.1 = 1) ∨ (c * f a = -1 ∧ p.1 = 0)`,
implying `H a b ≠ 0 → f a = f b`! -/
theorem hCompare_scalarK_block_omega_zero
    (ctx : QuantumContext B) (c : ℂ) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      ((c • (1 : Matter)) * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    (∀ a : Label B, c * f a = 1 ∨ c * f a = -1) ∧
    (∀ (p a : Label B), ((c * f a = 1 ∧ p.1 = 1) ∨ (c * f a = -1 ∧ p.1 = 0)) →
      matterBlock ctx.T p a * ctx.ω.matrix = 0) := by
  have hTU := ctx.hG_unit ctx.T ctx.hT_mem
  have hR_sq : reachedOrderReflection ctx * reachedOrderReflection ctx = 1 := by
    have hSignSq : outputOrderSign (M := Label B) Prod.fst * outputOrderSign (M := Label B) Prod.fst = 1 := by
      rw [outputOrderSign, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        split_ifs <;> norm_num
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    calc reachedOrderReflection ctx * reachedOrderReflection ctx
        = ctx.Tᴴ * outputOrderSign Prod.fst * (ctx.T * ctx.Tᴴ) * outputOrderSign Prod.fst * ctx.T := by
            simp only [reachedOrderReflection, Matrix.mul_assoc]
      _ = ctx.Tᴴ * (outputOrderSign Prod.fst * outputOrderSign Prod.fst) * ctx.T := by
            rw [hTU.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSignSq, Matrix.mul_one, hTU.1]
  have hCompSimpl : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      ctx.ω.matrix ⊗ₖ Matrix.diagonal (fun a => c * f a) := by
    rw [hCompare, Matrix.smul_mul, Matrix.one_mul]
    ext ⟨r1, a1⟩ ⟨r2, a2⟩
    by_cases ha : a1 = a2
    · subst ha; simp [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]; ring
    · simp [Matrix.kroneckerMap_apply, ha]
  have hSq : ∀ a : Label B, c * f a = 1 ∨ c * f a = -1 := by
    intro a
    have hId : ctx.ω.matrix ⊗ₖ (1 : BusMat B) =
        ctx.ω.matrix ⊗ₖ Matrix.diagonal (fun b => (c * f b) * (c * f b)) := by
      calc ctx.ω.matrix ⊗ₖ (1 : BusMat B)
          = (reachedOrderReflection ctx * reachedOrderReflection ctx) * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) := by
              rw [hR_sq, Matrix.one_mul]
        _ = reachedOrderReflection ctx * (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) := by
              rw [Matrix.mul_assoc]
        _ = reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ Matrix.diagonal (fun b => c * f b)) := by
              rw [hCompSimpl]
        _ = (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) *
              ((1 : Matter) ⊗ₖ Matrix.diagonal (fun b => c * f b)) := by
              rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
        _ = (ctx.ω.matrix ⊗ₖ Matrix.diagonal (fun b => c * f b)) *
              ((1 : Matter) ⊗ₖ Matrix.diagonal (fun b => c * f b)) := by rw [hCompSimpl]
        _ = ctx.ω.matrix ⊗ₖ Matrix.diagonal (fun b => (c * f b) * (c * f b)) := by
              rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    have hBlk := congrArg (fun M => (matterBlock M a a).trace) hId
    dsimp only at hBlk
    have hL : (matterBlock (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) a a).trace = 1 := by
      have : matterBlock (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) a a = ctx.ω.matrix := by
        ext r s; simp [matterBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
      rw [this, ctx.ω.trace_one]
    have hR : (matterBlock (ctx.ω.matrix ⊗ₖ Matrix.diagonal (fun b => (c * f b) * (c * f b))) a a).trace =
        (c * f a) * (c * f a) := by
      have : matterBlock (ctx.ω.matrix ⊗ₖ Matrix.diagonal (fun b => (c * f b) * (c * f b))) a a =
          ((c * f a) * (c * f a)) • ctx.ω.matrix := by
        ext r s; simp [matterBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, mul_comm]
      rw [this, Matrix.trace_smul, ctx.ω.trace_one, smul_eq_mul, mul_one]
    rw [hL, hR] at hBlk
    exact mul_self_eq_one_iff.mp hBlk.symm
  refine ⟨hSq, ?_⟩
  intro p a hCase
  -- Compute `(1 ⊗ P_c) = (1 ± outputOrderSign)/2`, take `(a, a)` block trace against `ω` → sum of PSD terms = 0!
  have hBlkR : (matterBlock (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) a a).trace =
      (c * f a) := by
    rw [hCompSimpl]
    have : matterBlock (ctx.ω.matrix ⊗ₖ Matrix.diagonal (fun b => c * f b)) a a = (c * f a) • ctx.ω.matrix := by
      ext r s; simp [matterBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, mul_comm]
    rw [this, Matrix.trace_smul, ctx.ω.trace_one, smul_eq_mul, mul_one]
  have hSum1 : ∑ q : Label B, (ctx.ω.matrix * ((matterBlock ctx.T q a)ᴴ * matterBlock ctx.T q a)).trace = 1 := by
    rw [← Matrix.trace_sum, ← Matrix.mul_sum]
    have hId1 : ∑ q : Label B, (matterBlock ctx.T q a)ᴴ * matterBlock ctx.T q a = 1 := by
      have hMul := matterBlock_mul_eq ctx.Tᴴ ctx.T a a
      rw [hTU.1] at hMul
      have hOne : matterBlock (1 : Gate B) a a = 1 := by
        ext r s; simp [matterBlock, Matrix.submatrix_apply, Matrix.one_apply]
      rw [hOne] at hMul
      simp_rw [matterBlock_conjTranspose_eq] at hMul
      exact hMul.symm
    rw [hId1, Matrix.mul_one, ctx.ω.trace_one]
  have hDiff1 : (∑ q ∈ Finset.univ.filter (fun q : Label B => q.1 = 0),
        (ctx.ω.matrix * ((matterBlock ctx.T q a)ᴴ * matterBlock ctx.T q a)).trace) -
      (∑ q ∈ Finset.univ.filter (fun q : Label B => q.1 = 1),
        (ctx.ω.matrix * ((matterBlock ctx.T q a)ᴴ * matterBlock ctx.T q a)).trace) = c * f a := by
    have hBlkExp : matterBlock (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) a a =
        (∑ q : Label B, (if q.1 = 0 then (1 : ℂ) else -1) •
          ((matterBlock ctx.T q a)ᴴ * matterBlock ctx.T q a)) * ctx.ω.matrix := by
      have h1 : matterBlock (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) a a =
          matterBlock (reachedOrderReflection ctx) a a * ctx.ω.matrix := by
        rw [matterBlock_mul_eq, Finset.sum_eq_single a]
        · have hKa : matterBlock (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) a a = ctx.ω.matrix := by
            ext r s; simp [matterBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
          rw [hKa]
        · intro q _ hqa
          have hKq : matterBlock (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) q a = 0 := by
            ext r s; simp [matterBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hqa]
          rw [hKq, Matrix.mul_zero]
        · simp
      rw [h1]; congr 1
      simp only [reachedOrderReflection]; rw [matterBlock_mul_eq]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [matterBlock_mul_eq, Finset.sum_eq_single q]
      · have hSign : matterBlock (outputOrderSign (M := Label B) Prod.fst) q q =
            (if q.1 = 0 then (1 : ℂ) else -1) • (1 : Matter) := by
          ext r s
          by_cases hrs : r = s
          · subst hrs; simp [matterBlock, Matrix.submatrix_apply, outputOrderSign]
          · simp [matterBlock, Matrix.submatrix_apply, outputOrderSign, hrs]
        rw [hSign, matterBlock_conjTranspose_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      · intro r _ hrq
        have hSign0 : matterBlock (outputOrderSign (M := Label B) Prod.fst) r q = 0 := by
          ext r' s'
          have hne : (r', r) ≠ (s', q) := fun h => hrq (congrArg Prod.snd h)
          simp [matterBlock, Matrix.submatrix_apply, outputOrderSign, Matrix.diagonal_apply_ne _ hne]
        rw [hSign0, Matrix.mul_zero]
      · simp
    rw [hBlkExp, Matrix.trace_mul_comm, Matrix.mul_sum, Matrix.trace_sum] at hBlkR
    have hDisj : Disjoint (Finset.univ.filter (fun q : Label B => q.1 = 0))
        (Finset.univ.filter (fun q : Label B => q.1 = 1)) := by
      rw [Finset.disjoint_left]; intro q h0 h1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
      rw [h0] at h1; exact zero_ne_one h1
    have hCov : Finset.univ.filter (fun q : Label B => q.1 = 0) ∪
        Finset.univ.filter (fun q : Label B => q.1 = 1) = (Finset.univ : Finset (Label B)) := by
      ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases q with ⟨q1, b1⟩; fin_cases q1 <;> simp
    rw [← hCov, Finset.sum_union hDisj] at hBlkR
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← hBlkR]
    congr 1
    · refine Finset.sum_congr rfl fun q hq => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rw [if_pos hq, one_smul]
    · refine Finset.sum_congr rfl fun q hq => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rw [if_neg (by rw [hq]; exact one_ne_zero), neg_one_smul, Matrix.mul_neg, Matrix.trace_neg]
  have hSumSplit : (∑ q ∈ Finset.univ.filter (fun q : Label B => q.1 = 0),
        (ctx.ω.matrix * ((matterBlock ctx.T q a)ᴴ * matterBlock ctx.T q a)).trace) +
      (∑ q ∈ Finset.univ.filter (fun q : Label B => q.1 = 1),
        (ctx.ω.matrix * ((matterBlock ctx.T q a)ᴴ * matterBlock ctx.T q a)).trace) = 1 := by
    have hDisj : Disjoint (Finset.univ.filter (fun q : Label B => q.1 = 0))
        (Finset.univ.filter (fun q : Label B => q.1 = 1)) := by
      rw [Finset.disjoint_left]; intro q h0 h1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
      rw [h0] at h1; exact zero_ne_one h1
    have hCov : Finset.univ.filter (fun q : Label B => q.1 = 0) ∪
        Finset.univ.filter (fun q : Label B => q.1 = 1) = (Finset.univ : Finset (Label B)) := by
      ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases q with ⟨q1, b1⟩; fin_cases q1 <;> simp
    rw [← Finset.sum_union hDisj, hCov]; exact hSum1
  have hNonneg : ∀ q : Label B,
      0 ≤ ((ctx.ω.matrix * ((matterBlock ctx.T q a)ᴴ * matterBlock ctx.T q a)).trace).re ∧
      ((ctx.ω.matrix * ((matterBlock ctx.T q a)ᴴ * matterBlock ctx.T q a)).trace).im = 0 := by
    intro q
    have hPsd := ctx.ω.positive.mul_mul_conjTranspose_same (matterBlock ctx.T q a)
    have hEqTr : (ctx.ω.matrix * ((matterBlock ctx.T q a)ᴴ * matterBlock ctx.T q a)).trace =
        (matterBlock ctx.T q a * ctx.ω.matrix * (matterBlock ctx.T q a)ᴴ).trace := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [hEqTr]
    constructor
    · simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      have h0 := hPsd.2 (Finsupp.single i 1)
      have hEv : (Finsupp.single i (1 : ℂ)).sum (fun r xr =>
          (Finsupp.single i (1 : ℂ)).sum (fun c xc =>
            star xr * (matterBlock ctx.T q a * ctx.ω.matrix * (matterBlock ctx.T q a)ᴴ) r c * xc)) =
          (matterBlock ctx.T q a * ctx.ω.matrix * (matterBlock ctx.T q a)ᴴ) i i := by simp
      rw [hEv] at h0; exact (Complex.le_def.mp h0).1
    · simp only [Matrix.trace, Matrix.diag, Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hH := congrFun (congrFun hPsd.1.eq i) i
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at hH
      have hIm := congrArg Complex.im hH
      simp only [Complex.conj_im] at hIm; linarith
  -- Extract the vanishing of the forbidden-order sum and kill the `p`-th term!
  have hTerm0 : (ctx.ω.matrix * ((matterBlock ctx.T p a)ᴴ * matterBlock ctx.T p a)).trace = 0 := by
    rcases hCase with ⟨hfa, hp1⟩ | ⟨hfa, hp0⟩
    · have hS1 : ∑ q ∈ Finset.univ.filter (fun q : Label B => q.1 = 1),
          (ctx.ω.matrix * ((matterBlock ctx.T q a)ᴴ * matterBlock ctx.T q a)).trace = 0 := by
        rw [hfa] at hDiff1; linear_combination (1 / 2 : ℂ) * hSumSplit - (1 / 2 : ℂ) * hDiff1
      have hRe0 := congrArg Complex.re hS1
      rw [Complex.re_sum, Complex.zero_re] at hRe0
      have hpRe : ((ctx.ω.matrix * ((matterBlock ctx.T p a)ᴴ * matterBlock ctx.T p a)).trace).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun q _ => (hNonneg q).1).mp hRe0 p (by simp [hp1])
      exact Complex.ext hpRe (hNonneg p).2
    · have hS0 : ∑ q ∈ Finset.univ.filter (fun q : Label B => q.1 = 0),
          (ctx.ω.matrix * ((matterBlock ctx.T q a)ᴴ * matterBlock ctx.T q a)).trace = 0 := by
        rw [hfa] at hDiff1; linear_combination (1 / 2 : ℂ) * hSumSplit + (1 / 2 : ℂ) * hDiff1
      have hRe0 := congrArg Complex.re hS0
      rw [Complex.re_sum, Complex.zero_re] at hRe0
      have hpRe : ((ctx.ω.matrix * ((matterBlock ctx.T p a)ᴴ * matterBlock ctx.T p a)).trace).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun q _ => (hNonneg q).1).mp hRe0 p (by simp [hp0])
      exact Complex.ext hpRe (hNonneg p).2
  exact mul_eq_zero_of_posSemidef_trace_conj_eq_zero ctx.ω.positive hTerm0

/-- **SCALAR-`K` INVERTIBLE-`ω` ORDER-SPLIT CLOCK IDENTITY (ALL Clocks, ALL Cross-Order Graphs `H`!):**
When `hCompare` has scalar `K = c • 1` (`c ≠ 0`), `ω` is invertible (`ω * ωinv = 1`), and `H` has ANY
cross-order edge `(x, y)` (`x.1 = 0, y.1 = 1, H y x ≠ 0`):
for EVERY `p ≠ q` and EVERY `N : Matter`, comparing `W = ctx.Tᴴ` and `W = D * ctx.Tᴴ` splits the `a.1 = 0`
terms off completely and yields:
`(ctx.ω.matrix * ∑_{a.1 = 1} T_{p,a} * (N - (C_A ⊗ C_B) * N * (C_A ⊗ C_B)ᴴ) * T_{q,a}ᴴ).trace = 0`! -/
theorem hCompare_scalarK_invertible_omega_clock_split
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c : ℂ) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      ((c • (1 : Matter)) * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ωinv : Matter) (hωinv : ctx.ω.matrix * ωinv = 1)
    {x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1) (hHyx : H y x ≠ 0)
    {p q : Label B} (hpq : p ≠ q) (N : Matter) :
    (ctx.ω.matrix * (∑ a ∈ Finset.univ.filter (fun a : Label B => a.1 = 1),
      matterBlock ctx.T p a *
        (N - (relativeClockA ctx ⊗ₖ relativeClockB ctx) * N * (relativeClockA ctx ⊗ₖ relativeClockB ctx)ᴴ) *
        (matterBlock ctx.T q a)ᴴ)).trace = 0 := by
  have hSc := hCompare_scalarK_block_omega_zero ctx c f hCompare
  have hZeroForb : ∀ (r a : Label B), ((c * f a = 1 ∧ r.1 = 1) ∨ (c * f a = -1 ∧ r.1 = 0)) →
      matterBlock ctx.T r a = 0 := fun r a h => by
    calc matterBlock ctx.T r a = (matterBlock ctx.T r a * ctx.ω.matrix) * ωinv := by
            rw [Matrix.mul_assoc, hωinv, Matrix.mul_one]
      _ = 0 := by rw [hSc.2 r a h, Matrix.zero_mul]
  -- For any `W` with `W_{a, r} = U_a * T_{r, a}ᴴ`, `W` has ZERO cross-order `operatorEffect` on `(x, y)`!
  -- Using `X_diff := H y x • E_{p, q} - H q p • E_{x, y} ∈ Ker_T` kills `H q p` completely!
  let X_diff : BusMat B := H y x • Matrix.single p q (1 : ℂ) - H q p • Matrix.single x y (1 : ℂ)
  have hxy : x ≠ y := fun h => by have := congrArg Prod.fst h; rw [hx, hy] at this; exact zero_ne_one this
  have hXker : InQuantumShadowKernel ctx.ω.matrix ctx.T X_diff := by
    rw [hk]
    refine ⟨fun i => ?_, ?_⟩
    · simp only [X_diff, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      by_cases h1 : p = i ∧ q = i
      · exact (hpq (h1.1.trans h1.2.symm)).elim
      · by_cases h2 : x = i ∧ y = i
        · exact (hxy (h2.1.trans h2.2.symm)).elim
        · simp [h1, h2]
    · have hTrS : ∀ u v : Label B, (H * Matrix.single u v (1 : ℂ)).trace = H v u := fun u v => by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        rw [Finset.sum_eq_single v]
        · rw [Finset.sum_eq_single u]
          · simp
          · intro k _ hku; simp [Ne.symm hku]
          · simp
        · intro i _ hiv; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hiv]
        · simp
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_smul, hTrS p q, hTrS x y, smul_eq_mul, smul_eq_mul]; ring
  -- Helper: for ANY `W ∈ ctx.G` whose blocks factor as `W_{a, r} = U_a * (T_{r, a})ᴴ`,
  -- `(x, y)` contributes `0` to `operatorEffect W X_diff (M ⊗ 1)` because `x.1 = 0, y.1 = 1`!
  have hCross0 : ∀ (a : Label B) (U_a M : Matter),
      (U_a * (matterBlock ctx.T y a)ᴴ)ᴴ * M * (U_a * (matterBlock ctx.T x a)ᴴ) = 0 := by
    intro a U_a M
    rcases hSc.1 a with h1 | hm1
    · rw [hZeroForb y a (Or.inl ⟨h1, hy⟩), Matrix.conjTranspose_zero, Matrix.mul_zero,
        Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul]
    · rw [hZeroForb x a (Or.inr ⟨hm1, hx⟩), Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.mul_zero]
  have hLinearOp : ∀ (W : Gate B) (M : Matter),
      operatorEffect W X_diff (M ⊗ₖ (1 : BusMat B)) =
      H y x • operatorEffect W (Matrix.single p q (1 : ℂ)) (M ⊗ₖ (1 : BusMat B)) -
      H q p • operatorEffect W (Matrix.single x y (1 : ℂ)) (M ⊗ₖ (1 : BusMat B)) := fun W M => by
    simp only [operatorEffect, X_diff, Matrix.sub_apply, Matrix.smul_apply, sub_smul,
      smul_assoc, Finset.sum_sub_distrib, Finset.smul_sum]
  -- 1. Apply to `W₁ = ctx.Tᴴ` with `M₁ = Nᴴ`
  have hTadj : ctx.Tᴴ ∈ ctx.G := ctx.hG_adj ctx.T ctx.hT_mem
  have hOp1 : (ctx.ω.matrix * (∑ a : Label B, matterBlock ctx.T q a * Nᴴ * (matterBlock ctx.T p a)ᴴ)).trace = 0 := by
    have hMem : operatorEffect ctx.Tᴴ X_diff (Nᴴ ⊗ₖ (1 : BusMat B)) ∈ operatorKernelSpan ctx :=
      Submodule.subset_span ⟨(⟨ctx.Tᴴ, hTadj⟩, ⟨X_diff, hXker⟩, Nᴴ, 0), by simp⟩
    have hZ := ctx_operatorKernelSpan_trace_zero ctx hMem
    rw [hLinearOp, operatorEffect_single_eval, operatorEffect_single_eval] at hZ
    have hXY0 : ∑ a : Label B, (matterBlock ctx.Tᴴ a y)ᴴ * Nᴴ * matterBlock ctx.Tᴴ a x = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [matterBlock_conjTranspose_eq, matterBlock_conjTranspose_eq]
      have h := hCross0 a 1 Nᴴ; simpa using h
    rw [hXY0, smul_zero, sub_zero, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hZ
    have hZ' := (mul_eq_zero.mp hZ).resolve_left hHyx
    simp_rw [matterBlock_conjTranspose_eq, Matrix.conjTranspose_conjTranspose] at hZ'
    exact hZ'
  -- 2. Apply to `W₂ = sharedTemporalOp ctx.LA ctx.LB * ctx.Tᴴ` with `M₂ = (LA 0 ⊗ LB 0) * Nᴴ * (LA 0 ⊗ LB 0)ᴴ`!
  let D : Gate B := sharedTemporalOp ctx.LA ctx.LB
  let W₂ : Gate B := D * ctx.Tᴴ
  have hW₂ : W₂ ∈ ctx.G := ctx.hG_mul D ctx.hD_mem ctx.Tᴴ hTadj
  have hW₂blk : ∀ a r : Label B,
      matterBlock W₂ a r = (ctx.LA a.1 ⊗ₖ ctx.LB a.1) * (matterBlock ctx.T r a)ᴴ := by
    intro a r
    rw [matterBlock_mul_eq, Finset.sum_eq_single a]
    · rw [matterBlock_sharedTemporalOp_eq, if_pos rfl, matterBlock_conjTranspose_eq]
    · intro t _ hta; rw [matterBlock_sharedTemporalOp_eq, if_neg (Ne.symm hta), Matrix.zero_mul]
    · simp
  let L0 : Matter := ctx.LA 0 ⊗ₖ ctx.LB 0
  let M₂ : Matter := L0 * Nᴴ * L0ᴴ
  have hOp2 : (ctx.ω.matrix * (∑ a : Label B,
      matterBlock ctx.T q a * ((ctx.LA a.1 ⊗ₖ ctx.LB a.1)ᴴ * M₂ * (ctx.LA a.1 ⊗ₖ ctx.LB a.1)) *
      (matterBlock ctx.T p a)ᴴ)).trace = 0 := by
    have hMem : operatorEffect W₂ X_diff (M₂ ⊗ₖ (1 : BusMat B)) ∈ operatorKernelSpan ctx :=
      Submodule.subset_span ⟨(⟨W₂, hW₂⟩, ⟨X_diff, hXker⟩, M₂, 0), by simp⟩
    have hZ := ctx_operatorKernelSpan_trace_zero ctx hMem
    rw [hLinearOp, operatorEffect_single_eval, operatorEffect_single_eval] at hZ
    have hXY0 : ∑ a : Label B, (matterBlock W₂ a y)ᴴ * M₂ * matterBlock W₂ a x = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hW₂blk a y, hW₂blk a x]; exact hCross0 a (ctx.LA a.1 ⊗ₖ ctx.LB a.1) M₂
    rw [hXY0, smul_zero, sub_zero, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hZ
    have hZ' := (mul_eq_zero.mp hZ).resolve_left hHyx
    have hEqSum : (∑ a : Label B, (matterBlock W₂ a q)ᴴ * M₂ * matterBlock W₂ a p) =
        ∑ a : Label B, matterBlock ctx.T q a * ((ctx.LA a.1 ⊗ₖ ctx.LB a.1)ᴴ * M₂ *
          (ctx.LA a.1 ⊗ₖ ctx.LB a.1)) * (matterBlock ctx.T p a)ᴴ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hW₂blk a q, hW₂blk a p, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rwa [hEqSum] at hZ'
  -- Subtract `hOp2` from `hOp1`, simplify `a.1 = 0` (`L0ᴴ * M₂ * L0 = Nᴴ`) and `a.1 = 1` (`L1ᴴ * M₂ * L1 = C * Nᴴ * Cᴴ`), then take star!
  have hDiff : (ctx.ω.matrix * (∑ a ∈ Finset.univ.filter (fun a : Label B => a.1 = 1),
      matterBlock ctx.T q a *
        (Nᴴ - (relativeClockA ctx ⊗ₖ relativeClockB ctx) * Nᴴ * (relativeClockA ctx ⊗ₖ relativeClockB ctx)ᴴ) *
        (matterBlock ctx.T p a)ᴴ)).trace = 0 := by
    have hSub : (ctx.ω.matrix * (∑ a : Label B,
        (matterBlock ctx.T q a * Nᴴ * (matterBlock ctx.T p a)ᴴ -
         matterBlock ctx.T q a * ((ctx.LA a.1 ⊗ₖ ctx.LB a.1)ᴴ * M₂ * (ctx.LA a.1 ⊗ₖ ctx.LB a.1)) *
           (matterBlock ctx.T p a)ᴴ))).trace = 0 := by
      rw [Finset.sum_sub_distrib, Matrix.mul_sub, Matrix.trace_sub, hOp1, hOp2, sub_zero]
    have hA0 : ∀ a : Label B, a.1 = 0 →
        (ctx.LA a.1 ⊗ₖ ctx.LB a.1)ᴴ * M₂ * (ctx.LA a.1 ⊗ₖ ctx.LB a.1) = Nᴴ := by
      intro a ha0; rw [ha0]
      have hL0l : L0ᴴ * L0 = 1 := by
        simp only [L0, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
          (ctx.hLA_unit 0).1, (ctx.hLB_unit 0).1]
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha, hb]
      calc L0ᴴ * (L0 * Nᴴ * L0ᴴ) * L0
          = (L0ᴴ * L0) * Nᴴ * (L0ᴴ * L0) := by simp only [Matrix.mul_assoc]
        _ = Nᴴ := by rw [hL0l, Matrix.one_mul, Matrix.mul_one]
    have hA1 : ∀ a : Label B, a.1 = 1 →
        (ctx.LA a.1 ⊗ₖ ctx.LB a.1)ᴴ * M₂ * (ctx.LA a.1 ⊗ₖ ctx.LB a.1) =
        (relativeClockA ctx ⊗ₖ relativeClockB ctx) * Nᴴ * (relativeClockA ctx ⊗ₖ relativeClockB ctx)ᴴ := by
      intro a ha1; rw [ha1]
      have hC : (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ * L0 = relativeClockA ctx ⊗ₖ relativeClockB ctx := by
        simp only [L0, relativeClockA, relativeClockB, Matrix.conjTranspose_kronecker,
          ← Matrix.mul_kronecker_mul]
      have hCh : L0ᴴ * (ctx.LA 1 ⊗ₖ ctx.LB 1) = (relativeClockA ctx ⊗ₖ relativeClockB ctx)ᴴ := by
        rw [← hC, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ * (L0 * Nᴴ * L0ᴴ) * (ctx.LA 1 ⊗ₖ ctx.LB 1)
          = ((ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ * L0) * Nᴴ * (L0ᴴ * (ctx.LA 1 ⊗ₖ ctx.LB 1)) := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [hC, hCh]
    rw [← Finset.sum_subset (Finset.filter_subset (fun a : Label B => a.1 = 1) Finset.univ)] at hSub
    · have hEqF : (∑ a ∈ Finset.univ.filter (fun a : Label B => a.1 = 1),
          (matterBlock ctx.T q a * Nᴴ * (matterBlock ctx.T p a)ᴴ -
           matterBlock ctx.T q a * ((ctx.LA a.1 ⊗ₖ ctx.LB a.1)ᴴ * M₂ * (ctx.LA a.1 ⊗ₖ ctx.LB a.1)) *
             (matterBlock ctx.T p a)ᴴ)) =
          ∑ a ∈ Finset.univ.filter (fun a : Label B => a.1 = 1),
            matterBlock ctx.T q a *
              (Nᴴ - (relativeClockA ctx ⊗ₖ relativeClockB ctx) * Nᴴ * (relativeClockA ctx ⊗ₖ relativeClockB ctx)ᴴ) *
              (matterBlock ctx.T p a)ᴴ := by
        refine Finset.sum_congr rfl fun a ha => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rw [hA1 a ha, Matrix.mul_sub, Matrix.sub_mul]
      rwa [hEqF] at hSub
    · intro a _ hNot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hNot
      have ha0 : a.1 = 0 := by rcases a with ⟨q1, b1⟩; fin_cases q1 <;> simp_all
      rw [hA0 a ha0, sub_self]
  have hStar := congrArg star hDiff
  rw [star_zero, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, ctx.ω.positive.1.eq,
    Matrix.conjTranspose_sum, Matrix.trace_mul_comm] at hStar
  have hSumSt : (∑ a ∈ Finset.univ.filter (fun a : Label B => a.1 = 1),
      (matterBlock ctx.T q a *
        (Nᴴ - (relativeClockA ctx ⊗ₖ relativeClockB ctx) * Nᴴ * (relativeClockA ctx ⊗ₖ relativeClockB ctx)ᴴ) *
        (matterBlock ctx.T p a)ᴴ)ᴴ) =
      ∑ a ∈ Finset.univ.filter (fun a : Label B => a.1 = 1),
        matterBlock ctx.T p a *
          (N - (relativeClockA ctx ⊗ₖ relativeClockB ctx) * N * (relativeClockA ctx ⊗ₖ relativeClockB ctx)ᴴ) *
          (matterBlock ctx.T q a)ᴴ := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rwa [hSumSt] at hStar

end UniversalHCompareAndAdjointT

/-! ## Section 2: Complete `Ker_T` Skew-Hermitian Edge Probe `X_skew` Laws (ALL `r_op ∈ {1, 2, 3, 4}`, ALL Clocks, ALL `H`!) -/

section CompleteKerSkewEdgeClosures

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- The universal skew-edge kernel probe `X_skew(H, x, y) := H x y • E_{x, y} - H y x • E_{y, x}`. -/
def skewEdgeProbe (H : BusMat B) (x y : Label B) : BusMat B :=
  H x y • Matrix.single x y (1 : ℂ) - H y x • Matrix.single y x (1 : ℂ)

/-- **UNIVERSAL SKEW-EDGE KERNEL MEMBERSHIP (ALL `r_op`, ALL Graphs `H`, EVERY `x ≠ y`!):** -/
theorem skewEdge_mem_kernel
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {x y : Label B} (hxy : x ≠ y) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (skewEdgeProbe H x y) := by
  rw [hk]
  refine ⟨fun i => ?_, ?_⟩
  · simp only [skewEdgeProbe, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    by_cases h1 : x = i ∧ y = i
    · exact (hxy (h1.1.trans h1.2.symm)).elim
    · by_cases h2 : y = i ∧ x = i
      · exact (hxy (h2.2.trans h2.1.symm)).elim
      · simp [h1, h2]
  · have hTrS : ∀ u v : Label B, (H * Matrix.single u v (1 : ℂ)).trace = H v u := fun u v => by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [Finset.sum_eq_single v]
      · rw [Finset.sum_eq_single u]
        · simp
        · intro k _ hku; simp [Ne.symm hku]
        · simp
      · intro i _ hiv; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hiv]
      · simp
    rw [skewEdgeProbe, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, hTrS x y, hTrS y x, smul_eq_mul, smul_eq_mul]
    ring

/-- **ALL-RANK SKEW-EDGE `pairKraus` INCLUSION (`A`):** For EVERY `localLiftA g ∈ ctx.G`, EVERY `x ≠ y`,
and EVERY `Z : QMat`, `H x y • pairKraus g y x Z - H y x • pairKraus g x y Z ∈ fullSliceASpan ctx`! -/
theorem skewEdge_pairKraus_diff_mem_fullSliceA
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x y : Label B} (hxy : x ≠ y) (Z : QMat) :
    H x y • pairKraus g y x Z - H y x • pairKraus g x y Z ∈ fullSliceASpan ctx := by
  have hX := skewEdge_mem_kernel ctx H hk hxy
  intro E
  have hMem : operatorEffect (localLiftA g) (skewEdgeProbe H x y) ((Z ⊗ₖ E) ⊗ₖ (1 : BusMat B)) ∈
      operatorKernelSpan ctx :=
    Submodule.subset_span ⟨(⟨localLiftA g, hg⟩, ⟨skewEdgeProbe H x y, hX⟩, Z ⊗ₖ E, 0), by simp⟩
  have hSplit : operatorEffect (localLiftA g) (skewEdgeProbe H x y) ((Z ⊗ₖ E) ⊗ₖ (1 : BusMat B)) =
      H x y • operatorEffect (localLiftA g) (Matrix.single x y (1 : ℂ)) ((Z ⊗ₖ E) ⊗ₖ (1 : BusMat B)) -
      H y x • operatorEffect (localLiftA g) (Matrix.single y x (1 : ℂ)) ((Z ⊗ₖ E) ⊗ₖ (1 : BusMat B)) := by
    simp only [operatorEffect, skewEdgeProbe, Matrix.sub_apply, Matrix.smul_apply, sub_smul,
      smul_assoc, Finset.sum_sub_distrib, Finset.smul_sum]
  have hSingle : ∀ u v : Label B,
      operatorEffect (localLiftA g) (Matrix.single u v (1 : ℂ)) ((Z ⊗ₖ E) ⊗ₖ (1 : BusMat B)) =
      pairKraus g v u Z ⊗ₖ E := fun u v => by
    rw [operatorEffect_single_eval]
    calc ∑ p : Label B, (matterBlock (localLiftA g) p v)ᴴ * (Z ⊗ₖ E) * matterBlock (localLiftA g) p u
        = ∑ p : Label B, ((siteBlock g p v)ᴴ * Z * siteBlock g p u) ⊗ₖ E := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [matterBlock_localLiftA_eq, matterBlock_localLiftA_eq, Matrix.conjTranspose_kronecker,
              Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
              Matrix.one_mul, Matrix.mul_one]
      _ = pairKraus g v u Z ⊗ₖ E := by
            ext ⟨a1, b1⟩ ⟨a2, b2⟩
            simp only [pairKraus, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [hSplit, hSingle x y, hSingle y x] at hMem
  have hEq : H x y • (pairKraus g y x Z ⊗ₖ E) - H y x • (pairKraus g x y Z ⊗ₖ E) =
      (H x y • pairKraus g y x Z - H y x • pairKraus g x y Z) ⊗ₖ E := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]; ring
  rwa [hEq] at hMem

/-- **ALL-RANK SKEW-EDGE `pairKraus` INCLUSION (`B`, Exact Site-B Mirror):** -/
theorem skewEdge_pairKraus_diff_mem_fullSliceB
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {x y : Label B} (hxy : x ≠ y) (Z : QMat) :
    H x y • pairKraus g y x Z - H y x • pairKraus g x y Z ∈ fullSliceBSpan ctx := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  rw [fullSliceBSpan_eq_fullSliceASpan_swap]
  exact skewEdge_pairKraus_diff_mem_fullSliceA ctx.swap H hkSw
    ((localLiftA_mem_G_swap_iff ctx g).mpr hg) hxy Z

/-- **`r_op = 4` SKEW-EDGE `pairKraus` SYMMETRY LAW (`A`, ALL Clocks, ALL Graphs `H`!):**
At `r_op = 4`, EVERY `localLiftA g ∈ ctx.G` MUST satisfy `H x y • pairKraus g y x Z = H y x • pairKraus g x y Z`
for every `x ≠ y` and `Z : QMat`! (Directly excludes skew violations like `B1C`, `B1D`, and Round 10's 16/32 failing words.) -/
theorem skewEdge_pairKraus_eq_of_r4_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x y : Label B} (hxy : x ≠ y) (Z : QMat) :
    H x y • pairKraus g y x Z = H y x • pairKraus g x y Z := by
  by_contra hNe
  exact ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceA ctx hFull
    (skewEdge_pairKraus_diff_mem_fullSliceA ctx H hk hg hxy Z) (sub_ne_zero.mpr hNe)

/-- **`r_op = 4` SKEW-EDGE `pairKraus` SYMMETRY LAW (`B`, Exact Site-B Mirror):** -/
theorem skewEdge_pairKraus_eq_of_r4_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {x y : Label B} (hxy : x ≠ y) (Z : QMat) :
    H x y • pairKraus g y x Z = H y x • pairKraus g x y Z := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact skewEdge_pairKraus_eq_of_r4_A ctx.swap H hkSw
    (by rw [operatorSchmidtRank_swap_eq, hFull]) ((localLiftA_mem_G_swap_iff ctx g).mpr hg) hxy Z

/-- **ALL-RANK, ALL-CLOCK MIXED-ISOLATED-COLUMN SKEW PHASE LOCK (`A`, ALL `r_op ∈ {1, 2, 3, 4}`, ALL `H`!):**
For ANY `localLiftA g ∈ ctx.G` with a factored mixed column `k₀` supported on `{x, y}` (`g_{x, k₀} = u x • U`,
`g_{y, k₀} = u y • U`, `U * Uᴴ = 1`), `ctx.hAnn.2` on `W = localLiftA gᴴ` at row `k₀` with `X_skew(H, x, y)`
locks the relative phase: `H x y * u y * star (u x) = H y x * u x * star (u y)`! -/
theorem mixed_isolated_col_skew_phase_lock_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x y : Label B} (hxy : x ≠ y) (k₀ : Label B)
    (u : Label B → ℂ) (U : QMat) (hUr : U * Uᴴ = 1)
    (hColX : siteBlock g x k₀ = u x • U) (hColY : siteBlock g y k₀ = u y • U) :
    H x y * u y * star (u x) = H y x * u x * star (u y) := by
  have hX := skewEdge_mem_kernel ctx H hk hxy
  have hgAdj : (localLiftA g)ᴴ ∈ ctx.G := ctx.hG_adj _ hg
  have hPop := (ctx.hAnn _ hgAdj _ hX).2 k₀
  have hTrS : ∀ a b : Label B,
      (compressedEffect ctx.ω.matrix (localLiftA g)ᴴ k₀ * Matrix.single a b (1 : ℂ)).trace =
      compressedEffect ctx.ω.matrix (localLiftA g)ᴴ k₀ b a := fun a b => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hka; simp [Ne.symm hka]
      · simp
    · intro i _ hib; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hib]
    · simp
  rw [skewEdgeProbe, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, hTrS x y, hTrS y x, smul_eq_mul, smul_eq_mul] at hPop
  have hEntry : ∀ a b : Label B,
      compressedEffect ctx.ω.matrix (localLiftA g)ᴴ k₀ a b =
      (ctx.ω.matrix * ((siteBlock g a k₀ * (siteBlock g b k₀)ᴴ) ⊗ₖ (1 : QMat))).trace := fun a b => by
    rw [compressedEffect_entry_eq_trace_matterBlock, matterBlock_conjTranspose_eq,
      matterBlock_conjTranspose_eq, Matrix.conjTranspose_conjTranspose,
      matterBlock_localLiftA_eq, matterBlock_localLiftA_eq, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hEntry y x, hEntry x y, hColX, hColY] at hPop
  have hEval : ∀ c₁ c₂ : ℂ,
      (ctx.ω.matrix * (((c₁ • U) * (c₂ • U)ᴴ) ⊗ₖ (1 : QMat))).trace = c₁ * star c₂ := fun c₁ c₂ => by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hUr,
      Matrix.smul_kronecker]
    have hOneK : (1 : QMat) ⊗ₖ (1 : QMat) = (1 : Matter) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha, hb]
    rw [hOneK, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, ctx.ω.trace_one, smul_eq_mul, mul_one]
  rw [hEval (u y) (u x), hEval (u x) (u y)] at hPop
  linear_combination hPop

/-- **ALL-RANK, ALL-CLOCK MIXED-ISOLATED-COLUMN SKEW PHASE LOCK (`B`, Exact Site-B Mirror):** -/
theorem mixed_isolated_col_skew_phase_lock_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {x y : Label B} (hxy : x ≠ y) (k₀ : Label B)
    (u : Label B → ℂ) (U : QMat) (hUr : U * Uᴴ = 1)
    (hColX : siteBlock g x k₀ = u x • U) (hColY : siteBlock g y k₀ = u y • U) :
    H x y * u y * star (u x) = H y x * u x * star (u y) := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact mixed_isolated_col_skew_phase_lock_A ctx.swap H hkSw
    ((localLiftA_mem_G_swap_iff ctx g).mpr hg) hxy k₀ u U hUr hColX hColY

/-- **ALL-RANK, ALL-CLOCK SKEW CLOCK IMAGINARY-PART ANNIHILATOR (`A`, ALL `r_op ∈ {1, 2, 3, 4}`, ALL `H`!):**
Applying `ctx.hAnn.2` to `W = (localLiftA g)ᴴ * D` at row `k₀` on `X_skew(H, x, y)` (`x.1 = 0, y.1 = 1`)
forces `(ctx.ω.matrix * (relativeClockA ctx ⊗ₖ relativeClockB ctx - (relativeClockA ctx)ᴴ ⊗ₖ (relativeClockB ctx)ᴴ)).trace = 0`! -/
theorem mixed_isolated_col_skew_clock_imag_zero_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1) (hHxy : H x y ≠ 0) (k₀ : Label B)
    (u : Label B → ℂ) (U : QMat) (hUr : U * Uᴴ = 1) (hux : u x ≠ 0) (huy : u y ≠ 0)
    (hColX : siteBlock g x k₀ = u x • U) (hColY : siteBlock g y k₀ = u y • U) :
    (ctx.ω.matrix * (relativeClockA ctx ⊗ₖ relativeClockB ctx -
      (relativeClockA ctx)ᴴ ⊗ₖ (relativeClockB ctx)ᴴ)).trace = 0 := by
  have hxy : x ≠ y := fun h => by have := congrArg Prod.fst h; rw [hx, hy] at this; exact zero_ne_one this
  have hPhase := mixed_isolated_col_skew_phase_lock_A ctx H hk hg hxy k₀ u U hUr hColX hColY
  have hX := skewEdge_mem_kernel ctx H hk hxy
  let W : Gate B := (localLiftA g)ᴴ * sharedTemporalOp ctx.LA ctx.LB
  have hWmem : W ∈ ctx.G := ctx.hG_mul _ (ctx.hG_adj _ hg) _ ctx.hD_mem
  have hPop := (ctx.hAnn W hWmem _ hX).2 k₀
  have hTrS : ∀ a b : Label B,
      (compressedEffect ctx.ω.matrix W k₀ * Matrix.single a b (1 : ℂ)).trace =
      compressedEffect ctx.ω.matrix W k₀ b a := fun a b => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hka; simp [Ne.symm hka]
      · simp
    · intro i _ hib; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hib]
    · simp
  rw [skewEdgeProbe, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, hTrS x y, hTrS y x, smul_eq_mul, smul_eq_mul] at hPop
  have hWblk : ∀ q : Label B,
      matterBlock W k₀ q = ((siteBlock g q k₀)ᴴ * ctx.LA q.1) ⊗ₖ ctx.LB q.1 := by
    intro q
    rw [matterBlock_mul_eq, Finset.sum_eq_single q]
    · rw [matterBlock_conjTranspose_eq, matterBlock_localLiftA_eq, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, matterBlock_sharedTemporalOp_eq, if_pos rfl,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    · intro t _ htq; rw [matterBlock_sharedTemporalOp_eq, if_neg htq, Matrix.mul_zero]
    · simp
  have hYX : compressedEffect ctx.ω.matrix W k₀ y x =
      (u y * star (u x)) * (ctx.ω.matrix * (relativeClockA ctx ⊗ₖ relativeClockB ctx)).trace := by
    rw [compressedEffect_entry_eq_trace_matterBlock, hWblk y, hWblk x, hy, hx, hColY, hColX,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, star_star, Matrix.smul_kronecker]
    have hA : (ctx.LA 1)ᴴ * U * (Uᴴ * ctx.LA 0) = relativeClockA ctx := by
      simp only [relativeClockA, Matrix.mul_assoc]; rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul]
    rw [hA, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; rfl
  have hXY : compressedEffect ctx.ω.matrix W k₀ x y =
      (u x * star (u y)) * (ctx.ω.matrix * ((relativeClockA ctx)ᴴ ⊗ₖ (relativeClockB ctx)ᴴ)).trace := by
    rw [compressedEffect_entry_eq_trace_matterBlock, hWblk x, hWblk y, hx, hy, hColX, hColY,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, star_star, Matrix.smul_kronecker]
    have hA : (ctx.LA 0)ᴴ * U * (Uᴴ * ctx.LA 1) = (relativeClockA ctx)ᴴ := by
      simp only [relativeClockA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul]
    have hB : (ctx.LB 0)ᴴ * ctx.LB 1 = (relativeClockB ctx)ᴴ := by
      simp only [relativeClockB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [hA, hB, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [hYX, hXY] at hPop
  have hcNe : H x y * u y * star (u x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hHxy huy) (star_ne_zero.mpr hux)
  rw [Matrix.mul_sub, Matrix.trace_sub]
  have hFact : (H x y * u y * star (u x)) *
      ((ctx.ω.matrix * (relativeClockA ctx ⊗ₖ relativeClockB ctx)).trace -
       (ctx.ω.matrix * ((relativeClockA ctx)ᴴ ⊗ₖ (relativeClockB ctx)ᴴ)).trace) = 0 := by
    linear_combination hPop - (ctx.ω.matrix * ((relativeClockA ctx)ᴴ ⊗ₖ (relativeClockB ctx)ᴴ)).trace * hPhase
  exact (mul_eq_zero.mp hFact).resolve_left hcNe

/-- **ALL-RANK, ALL-CLOCK SKEW CLOCK IMAGINARY-PART ANNIHILATOR (`B`, Exact Site-B Mirror):** -/
theorem mixed_isolated_col_skew_clock_imag_zero_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1) (hHxy : H x y ≠ 0) (k₀ : Label B)
    (u : Label B → ℂ) (U : QMat) (hUr : U * Uᴴ = 1) (hux : u x ≠ 0) (huy : u y ≠ 0)
    (hColX : siteBlock g x k₀ = u x • U) (hColY : siteBlock g y k₀ = u y • U) :
    (ctx.ω.matrix * (relativeClockA ctx ⊗ₖ relativeClockB ctx -
      (relativeClockA ctx)ᴴ ⊗ₖ (relativeClockB ctx)ᴴ)).trace = 0 := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  have h := mixed_isolated_col_skew_clock_imag_zero_A ctx.swap H hkSw
    ((localLiftA_mem_G_swap_iff ctx g).mpr hg) hx hy hHxy k₀ u U hUr hux huy hColX hColY
  rw [Matrix.mul_sub, Matrix.trace_sub] at h ⊢
  rw [trace_swap_kronecker ctx.ω.matrix (relativeClockB ctx) (relativeClockA ctx),
    trace_swap_kronecker ctx.ω.matrix (relativeClockB ctx)ᴴ (relativeClockA ctx)ᴴ]
  exact h

/-- **ALL-RANK, ALL-CLOCK PRESERVING OPPOSITE-SITE SKEW-EDGE ANNIHILATOR (`A`, `U` Cancels Completely!):**
For ANY factored mixed column `k₀` of `g_A` on `{x, y}` and ANY opposite-site gate `g_B` (no `{x, y}`-preserving
premise needed on other columns; only `siteBlock g_A p k₀ = 0` for `p ∉ {x, y}`!), applying `ctx.hAnn.2`
to `W = (localLiftA g_A)ᴴ * localLiftB g_B` at row `k₀` on `X_skew(H, x, y)` cancels `U * Uᴴ = 1` completely
and yields the exact Site-B-only trace identity:
`(ctx.ω.matrix * ((1 : QMat) ⊗ₖ (H x y • (v_yᴴ * v_x) - H y x • (v_xᴴ * v_y)))).trace = 0`, where
`v_x := star (u x) • g_{B, x, x} + star (u y) • g_{B, y, x}`,
`v_y := star (u x) • g_{B, x, y} + star (u y) • g_{B, y, y}`! -/
theorem mixed_isolated_col_preserving_oppSite_skew_zero_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g_A g_B : SiteGate B} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x y : Label B} (hxy : x ≠ y) (k₀ : Label B)
    (u : Label B → ℂ) (U : QMat) (hUr : U * Uᴴ = 1)
    (hColX : siteBlock g_A x k₀ = u x • U) (hColY : siteBlock g_A y k₀ = u y • U)
    (hSupp : ∀ p : Label B, p ≠ x → p ≠ y → siteBlock g_A p k₀ = 0) :
    let v_x : QMat := star (u x) • siteBlock g_B x x + star (u y) • siteBlock g_B y x
    let v_y : QMat := star (u x) • siteBlock g_B x y + star (u y) • siteBlock g_B y y
    (ctx.ω.matrix * ((1 : QMat) ⊗ₖ (H x y • (v_yᴴ * v_x) - H y x • (v_xᴴ * v_y)))).trace = 0 := by
  intro v_x v_y
  have hX := skewEdge_mem_kernel ctx H hk hxy
  let W : Gate B := (localLiftA g_A)ᴴ * localLiftB g_B
  have hWmem : W ∈ ctx.G := ctx.hG_mul _ (ctx.hG_adj _ hgA) _ hgB
  have hPop := (ctx.hAnn W hWmem _ hX).2 k₀
  have hTrS : ∀ a b : Label B,
      (compressedEffect ctx.ω.matrix W k₀ * Matrix.single a b (1 : ℂ)).trace =
      compressedEffect ctx.ω.matrix W k₀ b a := fun a b => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hka; simp [Ne.symm hka]
      · simp
    · intro i _ hib; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hib]
    · simp
  rw [skewEdgeProbe, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, hTrS x y, hTrS y x, smul_eq_mul, smul_eq_mul] at hPop
  have hWblk : ∀ q : Label B,
      matterBlock W k₀ q = Uᴴ ⊗ₖ (star (u x) • siteBlock g_B x q + star (u y) • siteBlock g_B y q) := by
    intro q
    rw [matterBlock_mul_eq, ← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Label B)))]
    · rw [Finset.sum_pair hxy, matterBlock_conjTranspose_eq, matterBlock_conjTranspose_eq,
        matterBlock_localLiftA_eq, matterBlock_localLiftA_eq, matterBlock_localLiftB_eq,
        matterBlock_localLiftB_eq, hColX, hColY, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
        Matrix.smul_kronecker, Matrix.smul_kronecker]
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]; ring
    · intro r _ hrNot
      have hrx : r ≠ x := fun h => hrNot (by simp [h])
      have hry : r ≠ y := fun h => hrNot (by simp [h])
      rw [matterBlock_conjTranspose_eq, matterBlock_localLiftA_eq, hSupp r hrx hry]
      have h0 : ((0 : QMat) ⊗ₖ (1 : QMat))ᴴ = 0 := by ext ⟨_, _⟩ ⟨_, _⟩; simp
      rw [h0, Matrix.zero_mul]
  have hPair : ∀ a b : Label B,
      (matterBlock W k₀ a)ᴴ * matterBlock W k₀ b =
      (1 : QMat) ⊗ₖ ((star (u x) • siteBlock g_B x a + star (u y) • siteBlock g_B y a)ᴴ *
        (star (u x) • siteBlock g_B x b + star (u y) • siteBlock g_B y b)) := fun a b => by
    rw [hWblk a, hWblk b, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_kronecker_mul, hUr]
  rw [compressedEffect_entry_eq_trace_matterBlock, compressedEffect_entry_eq_trace_matterBlock,
    hPair y x, hPair x y] at hPop
  have hDist : (1 : QMat) ⊗ₖ (H x y • (v_yᴴ * v_x) - H y x • (v_xᴴ * v_y)) =
      H x y • ((1 : QMat) ⊗ₖ (v_yᴴ * v_x)) - H y x • ((1 : QMat) ⊗ₖ (v_xᴴ * v_y)) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]; ring
  rw [hDist, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  exact hPop

/-- **ALL-RANK, ALL-CLOCK PRESERVING OPPOSITE-SITE SKEW-EDGE ANNIHILATOR (`B`, Exact Site-B Mirror):** -/
theorem mixed_isolated_col_preserving_oppSite_skew_zero_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g_A g_B : SiteGate B} (hgA : localLiftA g_A ∈ ctx.G) (hgB : localLiftB g_B ∈ ctx.G)
    {x y : Label B} (hxy : x ≠ y) (k₀ : Label B)
    (u : Label B → ℂ) (U : QMat) (hUr : U * Uᴴ = 1)
    (hColX : siteBlock g_B x k₀ = u x • U) (hColY : siteBlock g_B y k₀ = u y • U)
    (hSupp : ∀ p : Label B, p ≠ x → p ≠ y → siteBlock g_B p k₀ = 0) :
    let v_x : QMat := star (u x) • siteBlock g_A x x + star (u y) • siteBlock g_A y x
    let v_y : QMat := star (u x) • siteBlock g_A x y + star (u y) • siteBlock g_A y y
    (ctx.ω.matrix * ((H x y • (v_yᴴ * v_x) - H y x • (v_xᴴ * v_y)) ⊗ₖ (1 : QMat))).trace = 0 := by
  intro v_x v_y
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  have h := mixed_isolated_col_preserving_oppSite_skew_zero_A ctx.swap H hkSw
    ((localLiftA_mem_G_swap_iff ctx g_B).mpr hgB)
    ((localLiftB_mem_G_swap_iff ctx g_A).mpr hgA)
    hxy k₀ u U hUr hColX hColY hSupp
  rw [trace_swap_kronecker ctx.ω.matrix (1 : QMat) (H x y • (v_yᴴ * v_x) - H y x • (v_xᴴ * v_y))]
  exact h

/-- **`r_op = 4` SKEW-EDGE CLOCK-CONJUGATE OPERATOR-KERNEL LAW (`A`, ALL Clocks, ALL Graphs `H`!):**
From `W = localLiftA g * D` on `X_skew(H, x, y)` (`x.1 = 0, y.1 = 1`), setting
`A₁ := (ctx.LA 1)ᴴ * (H x y • pairKraus g y x Z) * ctx.LA 0`, proves for EVERY `E₁ : QMat`:
`A₁ ⊗ₖ E₁ - ((relativeClockA ctx)ᴴ * A₁ * (relativeClockA ctx)ᴴ) ⊗ₖ ((relativeClockB ctx)ᴴ * E₁ * (relativeClockB ctx)ᴴ) ∈ operatorKernelSpan ctx`! -/
theorem skewEdge_clock_conj_mem_opKer_r4_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1) (Z E₁ : QMat) :
    let A₁ : QMat := (ctx.LA 1)ᴴ * (H x y • pairKraus g y x Z) * ctx.LA 0
    A₁ ⊗ₖ E₁ -
      ((relativeClockA ctx)ᴴ * A₁ * (relativeClockA ctx)ᴴ) ⊗ₖ
        ((relativeClockB ctx)ᴴ * E₁ * (relativeClockB ctx)ᴴ) ∈ operatorKernelSpan ctx := by
  intro A₁
  have hxy : x ≠ y := fun h => by have := congrArg Prod.fst h; rw [hx, hy] at this; exact zero_ne_one this
  have hSym := skewEdge_pairKraus_eq_of_r4_A ctx H hk hFull hg hxy Z
  have hX := skewEdge_mem_kernel ctx H hk hxy
  let W : Gate B := localLiftA g * sharedTemporalOp ctx.LA ctx.LB
  have hWmem : W ∈ ctx.G := ctx.hG_mul _ hg _ ctx.hD_mem
  let E : QMat := ctx.LB 1 * E₁ * (ctx.LB 0)ᴴ
  have hMem : operatorEffect W (skewEdgeProbe H x y) ((Z ⊗ₖ E) ⊗ₖ (1 : BusMat B)) ∈
      operatorKernelSpan ctx :=
    Submodule.subset_span ⟨(⟨W, hWmem⟩, ⟨skewEdgeProbe H x y, hX⟩, Z ⊗ₖ E, 0), by simp⟩
  have hWblk : ∀ p q : Label B,
      matterBlock W p q = (siteBlock g p q * ctx.LA q.1) ⊗ₖ ctx.LB q.1 := by
    intro p q
    rw [matterBlock_mul_eq, Finset.sum_eq_single q]
    · rw [matterBlock_localLiftA_eq, matterBlock_sharedTemporalOp_eq, if_pos rfl,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    · intro t _ htq; rw [matterBlock_sharedTemporalOp_eq, if_neg htq, Matrix.mul_zero]
    · simp
  have hSplit : operatorEffect W (skewEdgeProbe H x y) ((Z ⊗ₖ E) ⊗ₖ (1 : BusMat B)) =
      H x y • operatorEffect W (Matrix.single x y (1 : ℂ)) ((Z ⊗ₖ E) ⊗ₖ (1 : BusMat B)) -
      H y x • operatorEffect W (Matrix.single y x (1 : ℂ)) ((Z ⊗ₖ E) ⊗ₖ (1 : BusMat B)) := by
    simp only [operatorEffect, skewEdgeProbe, Matrix.sub_apply, Matrix.smul_apply, sub_smul,
      smul_assoc, Finset.sum_sub_distrib, Finset.smul_sum]
  have hSingle : ∀ u v : Label B,
      operatorEffect W (Matrix.single u v (1 : ℂ)) ((Z ⊗ₖ E) ⊗ₖ (1 : BusMat B)) =
      ((ctx.LA v.1)ᴴ * pairKraus g v u Z * ctx.LA u.1) ⊗ₖ ((ctx.LB v.1)ᴴ * E * ctx.LB u.1) := fun u v => by
    rw [operatorEffect_single_eval]
    calc ∑ p : Label B, (matterBlock W p v)ᴴ * (Z ⊗ₖ E) * matterBlock W p u
        = ∑ p : Label B, ((ctx.LA v.1)ᴴ * ((siteBlock g p v)ᴴ * Z * siteBlock g p u) * ctx.LA u.1) ⊗ₖ
            ((ctx.LB v.1)ᴴ * E * ctx.LB u.1) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [hWblk p v, hWblk p u, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_mul,
              ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
            congr 1; simp only [Matrix.mul_assoc]
      _ = _ := by
            ext ⟨a1, b1⟩ ⟨a2, b2⟩
            simp only [pairKraus, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.mul_sum,
              Finset.sum_mul]
  have hEB1 : (ctx.LB 1)ᴴ * E * ctx.LB 0 = E₁ := by
    simp only [E, Matrix.mul_assoc]
    rw [(ctx.hLB_unit 0).1, Matrix.mul_one, ← Matrix.mul_assoc, (ctx.hLB_unit 1).1, Matrix.one_mul]
  have hEB2 : (ctx.LB 0)ᴴ * E * ctx.LB 1 = (relativeClockB ctx)ᴴ * E₁ * (relativeClockB ctx)ᴴ := by
    simp only [E, relativeClockB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hA2 : (ctx.LA 0)ᴴ * (H y x • pairKraus g x y Z) * ctx.LA 1 =
      (relativeClockA ctx)ᴴ * A₁ * (relativeClockA ctx)ᴴ := by
    rw [← hSym]
    simp only [A₁, relativeClockA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ctx.LA 1) (ctx.LA 1)ᴴ, (ctx.hLA_unit 1).2, Matrix.one_mul,
      ← Matrix.mul_assoc (ctx.LA 0) (ctx.LA 0)ᴴ, (ctx.hLA_unit 0).2, Matrix.one_mul]
  rw [hSplit, hSingle x y, hSingle y x, hx, hy, hEB1, hEB2] at hMem
  have hEq : H x y • (((ctx.LA 1)ᴴ * pairKraus g y x Z * ctx.LA 0) ⊗ₖ E₁) -
      H y x • (((ctx.LA 0)ᴴ * pairKraus g x y Z * ctx.LA 1) ⊗ₖ ((relativeClockB ctx)ᴴ * E₁ * (relativeClockB ctx)ᴴ)) =
      A₁ ⊗ₖ E₁ - ((relativeClockA ctx)ᴴ * A₁ * (relativeClockA ctx)ᴴ) ⊗ₖ
        ((relativeClockB ctx)ᴴ * E₁ * (relativeClockB ctx)ᴴ) := by
    rw [← Matrix.smul_kronecker, ← Matrix.smul_kronecker, ← hA2]
    congr 1
    · congr 1; simp only [A₁, Matrix.mul_smul, Matrix.smul_mul]
    · congr 1; simp only [Matrix.mul_smul, Matrix.smul_mul]
  rwa [hEq] at hMem

/-- **`r_op = 4` SKEW-EDGE CLOCK-CONJUGATE OPERATOR-KERNEL LAW (`B`, Exact Site-B Mirror):** -/
theorem skewEdge_clock_conj_mem_opKer_r4_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1) (Z E₁ : QMat) :
    let B₁ : QMat := (ctx.LB 1)ᴴ * (H x y • pairKraus g y x Z) * ctx.LB 0
    E₁ ⊗ₖ B₁ -
      ((relativeClockA ctx)ᴴ * E₁ * (relativeClockA ctx)ᴴ) ⊗ₖ
        ((relativeClockB ctx)ᴴ * B₁ * (relativeClockB ctx)ᴴ) ∈ operatorKernelSpan ctx := by
  intro B₁
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  have h := skewEdge_clock_conj_mem_opKer_r4_A ctx.swap H hkSw
    (by rw [operatorSchmidtRank_swap_eq, hFull]) ((localLiftA_mem_G_swap_iff ctx g).mpr hg) hx hy Z E₁
  have hSw := swapPathMatrix_mem_operatorKernelSpan_swap ctx.swap h
  rw [qctx_swap_swap] at hSw
  change swapPathMatrix
      (B₁ ⊗ₖ E₁ - ((relativeClockB ctx)ᴴ * B₁ * (relativeClockB ctx)ᴴ) ⊗ₖ
        ((relativeClockA ctx)ᴴ * E₁ * (relativeClockA ctx)ᴴ)) ∈ operatorKernelSpan ctx at hSw
  have hSwEq : swapPathMatrix
      (B₁ ⊗ₖ E₁ - ((relativeClockB ctx)ᴴ * B₁ * (relativeClockB ctx)ᴴ) ⊗ₖ
        ((relativeClockA ctx)ᴴ * E₁ * (relativeClockA ctx)ᴴ)) =
      E₁ ⊗ₖ B₁ - ((relativeClockA ctx)ᴴ * E₁ * (relativeClockA ctx)ᴴ) ⊗ₖ
        ((relativeClockB ctx)ᴴ * B₁ * (relativeClockB ctx)ᴴ) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [swapPathMatrix, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply,
      Equiv.prodComm_apply, Prod.swap]
    ring
  rwa [hSwEq] at hSw

/-- **MULTI-EDGE / SINGLE-EDGE `r_op = 4` SKEW-CLOCK NON-RESONANT CLOSURE (`A`, ZERO Opposite-Site Gate, ZERO Mixed Isolated Col!):**
On ANY graph `H` (single-edge OR multi-edge!) at `r_op = 4`, if `relativeClockA ctx` has eigenvalues `±i`
(`α 0^2 = -1, α 1 = star (α 0)`), `relativeClockB ctx` is non-resonant (`β 0^2 ≠ -1, β 1 = star (β 0)`),
and ANY single letter `localLiftA g ∈ ctx.G` produces a nonzero diagonal `A₁` in the `U_A`-eigenbasis on
ANY cross-order edge `(x, y)`, then `A₁ ∈ fullSliceASpan ctx` → **`False`**! -/
theorem skewEdge_clock_diag_false_of_i_clock_nonres_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1) (Z : QMat)
    (U_A U_B : QMat) (α β : Qubit → ℂ)
    (hUAl : U_Aᴴ * U_A = 1) (hUAr : U_A * U_Aᴴ = 1)
    (hUBl : U_Bᴴ * U_B = 1) (hUBr : U_B * U_Bᴴ = 1)
    (hCA : U_Aᴴ * relativeClockA ctx * U_A = Matrix.diagonal α)
    (hCB : U_Bᴴ * relativeClockB ctx * U_B = Matrix.diagonal β)
    (hα0sq : α 0 * α 0 = -1) (hα1 : α 1 = star (α 0))
    (hβ0sq : β 0 * β 0 ≠ -1) (hβ1 : β 1 = star (β 0))
    (hβ0u : β 0 * star (β 0) = 1)
    (hA1_ne : (ctx.LA 1)ᴴ * (H x y • pairKraus g y x Z) * ctx.LA 0 ≠ 0)
    (hA1_01 : (U_Aᴴ * ((ctx.LA 1)ᴴ * (H x y • pairKraus g y x Z) * ctx.LA 0) * U_A) 0 1 = 0)
    (hA1_10 : (U_Aᴴ * ((ctx.LA 1)ᴴ * (H x y • pairKraus g y x Z) * ctx.LA 0) * U_A) 1 0 = 0) :
    False := by
  let _ := hUAl
  let A₁ : QMat := (ctx.LA 1)ᴴ * (H x y • pairKraus g y x Z) * ctx.LA 0
  have hCA_eq : (relativeClockA ctx)ᴴ = U_A * (Matrix.diagonal α)ᴴ * U_Aᴴ := by
    have h1 : relativeClockA ctx = U_A * Matrix.diagonal α * U_Aᴴ := by
      calc relativeClockA ctx = (U_A * U_Aᴴ) * relativeClockA ctx * (U_A * U_Aᴴ) := by
              rw [hUAr, Matrix.one_mul, Matrix.mul_one]
        _ = U_A * (U_Aᴴ * relativeClockA ctx * U_A) * U_Aᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hCA]
    rw [h1, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hCB_eq : (relativeClockB ctx)ᴴ = U_B * (Matrix.diagonal β)ᴴ * U_Bᴴ := by
    have h1 : relativeClockB ctx = U_B * Matrix.diagonal β * U_Bᴴ := by
      calc relativeClockB ctx = (U_B * U_Bᴴ) * relativeClockB ctx * (U_B * U_Bᴴ) := by
              rw [hUBr, Matrix.one_mul, Matrix.mul_one]
        _ = U_B * (U_Bᴴ * relativeClockB ctx * U_B) * U_Bᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hCB]
    rw [h1, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  -- `C_Aᴴ * A₁ * C_Aᴴ = -A₁` since `star (α 0)^2 = star (α 1)^2 = -1` and `A₁` is diagonal in `U_A`-basis!
  have hα0st : star (α 0) * star (α 0) = -1 := by
    have := congrArg star hα0sq; simpa [star_mul'] using this
  have hA1_eig : (relativeClockA ctx)ᴴ * A₁ * (relativeClockA ctx)ᴴ = -A₁ := by
    have hD : (Matrix.diagonal α)ᴴ * (U_Aᴴ * A₁ * U_A) * (Matrix.diagonal α)ᴴ = -(U_Aᴴ * A₁ * U_A) := by
      ext i j
      have hMul : ((Matrix.diagonal α)ᴴ * (U_Aᴴ * A₁ * U_A) * (Matrix.diagonal α)ᴴ) i j =
          star (α i) * (U_Aᴴ * A₁ * U_A) i j * star (α j) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hki; simp [hki]
          · simp
        · intro k _ hkj; simp [Ne.symm hkj]
        · simp
      rw [hMul, Matrix.neg_apply]
      fin_cases i <;> fin_cases j
      · change star (α 0) * (U_Aᴴ * A₁ * U_A) 0 0 * star (α 0) = -(U_Aᴴ * A₁ * U_A) 0 0
        calc star (α 0) * (U_Aᴴ * A₁ * U_A) 0 0 * star (α 0)
            = (star (α 0) * star (α 0)) * (U_Aᴴ * A₁ * U_A) 0 0 := by ring
          _ = -(U_Aᴴ * A₁ * U_A) 0 0 := by rw [hα0st]; ring
      · change star (α 0) * (U_Aᴴ * A₁ * U_A) 0 1 * star (α 1) = -(U_Aᴴ * A₁ * U_A) 0 1
        rw [hA1_01]; ring
      · change star (α 1) * (U_Aᴴ * A₁ * U_A) 1 0 * star (α 0) = -(U_Aᴴ * A₁ * U_A) 1 0
        rw [hA1_10]; ring
      · change star (α 1) * (U_Aᴴ * A₁ * U_A) 1 1 * star (α 1) = -(U_Aᴴ * A₁ * U_A) 1 1
        rw [hα1, star_star]
        calc α 0 * (U_Aᴴ * A₁ * U_A) 1 1 * α 0 = (α 0 * α 0) * (U_Aᴴ * A₁ * U_A) 1 1 := by ring
          _ = -(U_Aᴴ * A₁ * U_A) 1 1 := by rw [hα0sq]; ring
    calc (relativeClockA ctx)ᴴ * A₁ * (relativeClockA ctx)ᴴ
        = U_A * ((Matrix.diagonal α)ᴴ * (U_Aᴴ * A₁ * U_A) * (Matrix.diagonal α)ᴴ) * U_Aᴴ := by
            rw [hCA_eq]; simp only [Matrix.mul_assoc]
      _ = U_A * (-(U_Aᴴ * A₁ * U_A)) * U_Aᴴ := by rw [hD]
      _ = -((U_A * U_Aᴴ) * A₁ * (U_A * U_Aᴴ)) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -A₁ := by rw [hUAr, Matrix.one_mul, Matrix.mul_one]
  -- On every basis matrix `eigenUnit U_B c d`, `C_Bᴴ * E_{cd} * C_Bᴴ = (star (β c) * star (β d)) • E_{cd}`,
  -- and `1 + star (β c) * star (β d) ≠ 0` for all 4 `(c, d)`!
  have hEigB : ∀ c d : Qubit,
      (relativeClockB ctx)ᴴ * eigenUnit U_B c d * (relativeClockB ctx)ᴴ =
      (star (β c) * star (β d)) • eigenUnit U_B c d := by
    intro c d
    have hMid : (Matrix.diagonal β)ᴴ * Matrix.single c d (1 : ℂ) * (Matrix.diagonal β)ᴴ =
        (star (β c) * star (β d)) • Matrix.single c d (1 : ℂ) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single i]
        · by_cases hi : c = i <;> by_cases hj : d = j
          · subst hi; subst hj; simp
          · simp [hj]
          · simp [hi]
          · simp [hi]
        · intro k _ hki; simp [hki]
        · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · simp
    calc (relativeClockB ctx)ᴴ * eigenUnit U_B c d * (relativeClockB ctx)ᴴ
        = U_B * ((Matrix.diagonal β)ᴴ * (U_Bᴴ * U_B) * Matrix.single c d 1 * (U_Bᴴ * U_B) *
            (Matrix.diagonal β)ᴴ) * U_Bᴴ := by
            rw [hCB_eq]; simp only [eigenUnit, Matrix.mul_assoc]
      _ = U_B * ((Matrix.diagonal β)ᴴ * Matrix.single c d 1 * (Matrix.diagonal β)ᴴ) * U_Bᴴ := by
            rw [hUBl, Matrix.mul_one, Matrix.mul_one]
      _ = (star (β c) * star (β d)) • eigenUnit U_B c d := by
            rw [hMid, Matrix.mul_smul, Matrix.smul_mul]; rfl
  have hNz : ∀ c d : Qubit, 1 + star (β c) * star (β d) ≠ 0 := by
    intro c d h0
    have hEq : star (β c) * star (β d) = -1 := eq_neg_of_add_eq_zero_right h0
    fin_cases c <;> fin_cases d
    · change star (β 0) * star (β 0) = -1 at hEq
      have := congrArg star hEq; simp [star_mul'] at this; exact hβ0sq this
    · change star (β 0) * star (β 1) = -1 at hEq
      rw [hβ1, star_star, mul_comm, hβ0u] at hEq; norm_num at hEq
    · change star (β 1) * star (β 0) = -1 at hEq
      rw [hβ1, star_star, hβ0u] at hEq; norm_num at hEq
    · change star (β 1) * star (β 1) = -1 at hEq
      rw [hβ1, star_star] at hEq; exact hβ0sq hEq
  have hBasis : ∀ c d : Qubit, A₁ ⊗ₖ eigenUnit U_B c d ∈ operatorKernelSpan ctx := by
    intro c d
    have hM := skewEdge_clock_conj_mem_opKer_r4_A ctx H hk hFull hg hx hy Z (eigenUnit U_B c d)
    change A₁ ⊗ₖ eigenUnit U_B c d - ((relativeClockA ctx)ᴴ * A₁ * (relativeClockA ctx)ᴴ) ⊗ₖ
      ((relativeClockB ctx)ᴴ * eigenUnit U_B c d * (relativeClockB ctx)ᴴ) ∈ operatorKernelSpan ctx at hM
    rw [hA1_eig, hEigB c d] at hM
    have hSimp : A₁ ⊗ₖ eigenUnit U_B c d - (-A₁) ⊗ₖ ((star (β c) * star (β d)) • eigenUnit U_B c d) =
        (1 + star (β c) * star (β d)) • (A₁ ⊗ₖ eigenUnit U_B c d) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
      ring
    rw [hSimp] at hM
    have hSc := (operatorKernelSpan ctx).smul_mem (1 + star (β c) * star (β d))⁻¹ hM
    rwa [smul_smul, inv_mul_cancel₀ (hNz c d), one_smul] at hSc
  have hInSlice : A₁ ∈ fullSliceASpan ctx := by
    intro E
    rw [qmat_expand_eigenUnit hUBr E]
    have hDist : A₁ ⊗ₖ (∑ c : Qubit, ∑ d : Qubit, (U_Bᴴ * E * U_B) c d • eigenUnit U_B c d) =
        ∑ c : Qubit, ∑ d : Qubit, (U_Bᴴ * E * U_B) c d • (A₁ ⊗ₖ eigenUnit U_B c d) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    rw [hDist]
    exact (operatorKernelSpan ctx).sum_mem fun c _ =>
      (operatorKernelSpan ctx).sum_mem fun d _ =>
        (operatorKernelSpan ctx).smul_mem _ (hBasis c d)
  exact ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceA ctx hFull hInSlice hA1_ne

/-- **MULTI-EDGE / SINGLE-EDGE `r_op = 4` SKEW-CLOCK NON-RESONANT CLOSURE (`B`, Exact Site-B Mirror):** -/
theorem skewEdge_clock_diag_false_of_i_clock_nonres_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1) (Z : QMat)
    (U_A U_B : QMat) (α β : Qubit → ℂ)
    (hUAl : U_Aᴴ * U_A = 1) (hUAr : U_A * U_Aᴴ = 1)
    (hUBl : U_Bᴴ * U_B = 1) (hUBr : U_B * U_Bᴴ = 1)
    (hCA : U_Aᴴ * relativeClockA ctx * U_A = Matrix.diagonal α)
    (hCB : U_Bᴴ * relativeClockB ctx * U_B = Matrix.diagonal β)
    (hβ0sq : β 0 * β 0 = -1) (hβ1 : β 1 = star (β 0))
    (hα0sq : α 0 * α 0 ≠ -1) (hα1 : α 1 = star (α 0))
    (hα0u : α 0 * star (α 0) = 1)
    (hB1_ne : (ctx.LB 1)ᴴ * (H x y • pairKraus g y x Z) * ctx.LB 0 ≠ 0)
    (hB1_01 : (U_Bᴴ * ((ctx.LB 1)ᴴ * (H x y • pairKraus g y x Z) * ctx.LB 0) * U_B) 0 1 = 0)
    (hB1_10 : (U_Bᴴ * ((ctx.LB 1)ᴴ * (H x y • pairKraus g y x Z) * ctx.LB 0) * U_B) 1 0 = 0) :
    False := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact skewEdge_clock_diag_false_of_i_clock_nonres_A ctx.swap H hkSw
    (by rw [operatorSchmidtRank_swap_eq, hFull]) ((localLiftA_mem_G_swap_iff ctx g).mpr hg) hx hy Z
    U_B U_A β α hUBl hUBr hUAl hUAr hCB hCA hβ0sq hβ1 hα0sq hα1 hα0u hB1_ne hB1_01 hB1_10

end CompleteKerSkewEdgeClosures

/-! ## Section 3: Single-Edge `r_op = 4` `g²` Squared-Gate Collapse & Sandwich Identities (ALL Clocks, ZERO Opposite-Site Gate!) -/

section ResonantSingleEdgeSquaredCollapse

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **ALL-CLOCK SINGLE-EDGE `r_op = 4` `g²` SINGLETON-ISOLATED-ROW EXCLUSION (`A`, ZERO Opposite-Site Gate!):**
On ANY single-edge graph `H` (`{x, y}`) at `r_op = 4` across ALL clocks (resonant & non-resonant, balanced &
unbalanced!): if `localLiftA g ∈ ctx.G` has a mixed isolated column `k₀ ∉ {x, y}` AND ANY isolated row
`p ∉ {x, y}` touches ONLY ONE of `{x, y}` (`(g_{p, x} ≠ 0 ∧ g_{p, y} = 0) ∨ (g_{p, y} ≠ 0 ∧ g_{p, x} = 0)`),
then **`g² = g * g` (`localLiftA (g * g) ∈ ctx.G`) forces `False` unconditionally**! -/
theorem singleEdge_r4_mixed_col_false_of_singleton_isolated_row_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {x y : Label B} (hxy : x ≠ y)
    (hSingle : ∀ a b : Label B, H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hFull : operatorSchmidtRank ctx = 4)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {k₀ : Label B} (hk0x : k₀ ≠ x) (hk0y : k₀ ≠ y)
    (hxk : siteBlock g x k₀ ≠ 0) (hyk : siteBlock g y k₀ ≠ 0)
    {p : Label B} (hpx : p ≠ x) (hpy : p ≠ y)
    (hSingRow : (siteBlock g p x ≠ 0 ∧ siteBlock g p y = 0) ∨
                (siteBlock g p y ≠ 0 ∧ siteBlock g p x = 0)) :
    False := by
  have hBotA : siteASubgroupSpan ctx = ⊥ := by
    have hLe := siteASubgroupSpan_finrank_add_opSchmidtRank_le_four ctx
    rw [hFull] at hLe; exact Submodule.finrank_eq_zero.mp (by omega)
  have hgU := siteGate_unitary_of_localLiftA_mem_G ctx hg
  have hIsoOut : ∀ r : Label B, r ≠ k₀ → H k₀ r = 0 := fun r _ => by
    by_contra hNe; rcases hSingle k₀ r hNe with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
  obtain ⟨u, U, hUl, hUr, hColEq⟩ := multiEdge_siteASubgroupSpan_eq_bot_isolated_colFactored
    ctx H hk hBotA hg k₀ hIsoOut
  have hux : u x ≠ 0 := fun h0 => hxk (by rw [hColEq x, h0, zero_smul])
  have huy : u y ≠ 0 := fun h0 => hyk (by rw [hColEq y, h0, zero_smul])
  have hCliqueG := (isolatedRow_and_isolatedCol_clique_of_siteASubgroupSpan_eq_bot
    ctx H hk hBotA hg).2 k₀ hIsoOut
  have hSupp : ∀ r : Label B, r ≠ x → r ≠ y → siteBlock g r k₀ = 0 := fun r hrx hry => by
    have hHrx : H r x = 0 := by
      by_contra hNe; rcases hSingle r x hNe with ⟨_, hEq⟩ | ⟨hEq, _⟩
      · exact hxy hEq
      · exact hry hEq
    exact (hCliqueG x r (Ne.symm hrx) hHrx).resolve_left hxk
  -- `g² := g * g` has `localLiftA (g * g) = localLiftA g * localLiftA g ∈ ctx.G`!
  have hg2 : localLiftA (g * g) ∈ ctx.G := by
    have hMulLift : localLiftA (g * g) = localLiftA g * localLiftA g := by
      unfold localLiftA
      rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [hMulLift]; exact ctx.hG_mul _ hg _ hg
  have hG2Col : ∀ q : Label B,
      siteBlock (g * g) q k₀ = (u x • siteBlock g q x + u y • siteBlock g q y) * U := by
    intro q
    rw [siteBlock_mul_eq, ← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Label B)))]
    · rw [Finset.sum_pair hxy, hColEq x, hColEq y, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
    · intro r _ hrNot
      have hrx : r ≠ x := fun h => hrNot (by simp [h])
      have hry : r ≠ y := fun h => hrNot (by simp [h])
      rw [hSupp r hrx hry, Matrix.mul_zero]
  have hCliqueG2 := (isolatedRow_and_isolatedCol_clique_of_siteASubgroupSpan_eq_bot
    ctx H hk hBotA hg2).2 k₀ hIsoOut
  have hG2_p_ne : siteBlock (g * g) p k₀ ≠ 0 := by
    rw [hG2Col p]
    intro h0
    have hM0 : u x • siteBlock g p x + u y • siteBlock g p y = 0 := by
      calc u x • siteBlock g p x + u y • siteBlock g p y
          = ((u x • siteBlock g p x + u y • siteBlock g p y) * U) * Uᴴ := by
              rw [Matrix.mul_assoc, hUr, Matrix.mul_one]
        _ = 0 := by rw [h0, Matrix.zero_mul]
    rcases hSingRow with ⟨hpx_ne, hpy_eq⟩ | ⟨hpy_ne, hpx_eq⟩
    · rw [hpy_eq, smul_zero, add_zero] at hM0
      exact hpx_ne ((smul_eq_zero.mp hM0).resolve_left hux)
    · rw [hpx_eq, smul_zero, zero_add] at hM0
      exact hpy_ne ((smul_eq_zero.mp hM0).resolve_left huy)
  -- Since `p ∉ {x, y}`, EVERY `q ≠ p` has `H q p = 0`, so `(g²)_{q, k₀} = 0`!
  have hLinRel : ∀ q : Label B, q ≠ p → u x • siteBlock g q x + u y • siteBlock g q y = 0 := by
    intro q hqp
    have hHqp : H q p = 0 := by
      by_contra hNe; rcases hSingle q p hNe with ⟨_, hEq⟩ | ⟨_, hEq⟩
      · exact hpy hEq
      · exact hpx hEq
    have hG2_q0 : siteBlock (g * g) q k₀ = 0 := (hCliqueG2 p q (Ne.symm hqp) hHqp).resolve_left hG2_p_ne
    rw [hG2Col q] at hG2_q0
    calc u x • siteBlock g q x + u y • siteBlock g q y
        = ((u x • siteBlock g q x + u y • siteBlock g q y) * U) * Uᴴ := by
            rw [Matrix.mul_assoc, hUr, Matrix.mul_one]
      _ = 0 := by rw [hG2_q0, Matrix.zero_mul]
  -- Now orthogonality of columns `x` and `y` (`∑_q g_{q, y}ᴴ * g_{q, x} = 0`) kills whichever column was 0 at row `p`!
  rcases hSingRow with ⟨_, hpy_eq⟩ | ⟨_, hpx_eq⟩
  · -- `g_{p, y} = 0`, and `g_{q, x} = -(u y / u x) • g_{q, y}` for `q ≠ p` ⇒ `∑_{q ≠ p} g_{q, y}ᴴ * g_{q, y} = 0` ⇒ col `y` is 0!
    have hOrth : ∑ q ∈ Finset.univ.erase p, (siteBlock g q y)ᴴ * siteBlock g q x = 0 := by
      have hAll := siteBlock_mul_eq gᴴ g y x
      rw [hgU.1] at hAll
      have hZero : siteBlock (1 : SiteGate B) y x = 0 := by ext a b; simp [siteBlock, Ne.symm hxy]
      rw [hZero] at hAll
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at hAll
      simp_rw [siteBlock_conjTranspose] at hAll
      rw [hpy_eq, Matrix.conjTranspose_zero, Matrix.zero_mul, zero_add] at hAll
      exact hAll.symm
    have hSub : ∑ q ∈ Finset.univ.erase p, (siteBlock g q y)ᴴ * siteBlock g q x =
        (-(u y / u x)) • ∑ q ∈ Finset.univ.erase p, (siteBlock g q y)ᴴ * siteBlock g q y := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
      have hEqX : siteBlock g q x = (-(u y / u x)) • siteBlock g q y := by
        have hNeg := eq_neg_of_add_eq_zero_left (hLinRel q hqp)
        have hSc := congrArg (fun M => (u x)⁻¹ • M) hNeg
        simp only [smul_smul, inv_mul_cancel₀ hux, one_smul, smul_neg] at hSc
        rw [hSc, ← neg_smul, div_eq_inv_mul]
      rw [hEqX, Matrix.mul_smul]
    rw [hSub] at hOrth
    have hSum0 : ∑ q ∈ Finset.univ.erase p, (siteBlock g q y)ᴴ * siteBlock g q y = 0 :=
      (smul_eq_zero.mp hOrth).resolve_left (neg_ne_zero.mpr (div_ne_zero huy hux))
    have hColY1 : ∑ q : Label B, (siteBlock g q y)ᴴ * siteBlock g q y = 1 := by
      have hAll := siteBlock_mul_eq gᴴ g y y
      rw [hgU.1] at hAll
      have hOne : siteBlock (1 : SiteGate B) y y = 1 := by ext a b; simp [siteBlock, Matrix.one_apply]
      rw [hOne] at hAll; simp_rw [siteBlock_conjTranspose] at hAll; exact hAll.symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), hpy_eq, Matrix.conjTranspose_zero,
      Matrix.zero_mul, zero_add, hSum0] at hColY1
    exact zero_ne_one (congrFun (congrFun hColY1 0) 0)
  · -- Symmetric: `g_{p, x} = 0`, and `g_{q, y} = -(u x / u y) • g_{q, x}` for `q ≠ p` ⇒ col `x` is 0!
    have hOrth : ∑ q ∈ Finset.univ.erase p, (siteBlock g q x)ᴴ * siteBlock g q y = 0 := by
      have hAll := siteBlock_mul_eq gᴴ g x y
      rw [hgU.1] at hAll
      have hZero : siteBlock (1 : SiteGate B) x y = 0 := by ext a b; simp [siteBlock, hxy]
      rw [hZero] at hAll
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at hAll
      simp_rw [siteBlock_conjTranspose] at hAll
      rw [hpx_eq, Matrix.conjTranspose_zero, Matrix.zero_mul, zero_add] at hAll
      exact hAll.symm
    have hSub : ∑ q ∈ Finset.univ.erase p, (siteBlock g q x)ᴴ * siteBlock g q y =
        (-(u x / u y)) • ∑ q ∈ Finset.univ.erase p, (siteBlock g q x)ᴴ * siteBlock g q x := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
      have hEqY : siteBlock g q y = (-(u x / u y)) • siteBlock g q x := by
        have hNeg := eq_neg_of_add_eq_zero_right (hLinRel q hqp)
        have hSc := congrArg (fun M => (u y)⁻¹ • M) hNeg
        simp only [smul_smul, inv_mul_cancel₀ huy, one_smul, smul_neg] at hSc
        rw [hSc, ← neg_smul, div_eq_inv_mul]
      rw [hEqY, Matrix.mul_smul]
    rw [hSub] at hOrth
    have hSum0 : ∑ q ∈ Finset.univ.erase p, (siteBlock g q x)ᴴ * siteBlock g q x = 0 :=
      (smul_eq_zero.mp hOrth).resolve_left (neg_ne_zero.mpr (div_ne_zero hux huy))
    have hColX1 : ∑ q : Label B, (siteBlock g q x)ᴴ * siteBlock g q x = 1 := by
      have hAll := siteBlock_mul_eq gᴴ g x x
      rw [hgU.1] at hAll
      have hOne : siteBlock (1 : SiteGate B) x x = 1 := by ext a b; simp [siteBlock, Matrix.one_apply]
      rw [hOne] at hAll; simp_rw [siteBlock_conjTranspose] at hAll; exact hAll.symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), hpx_eq, Matrix.conjTranspose_zero,
      Matrix.zero_mul, zero_add, hSum0] at hColX1
    exact zero_ne_one (congrFun (congrFun hColX1 0) 0)

/-- **ALL-CLOCK SINGLE-EDGE `r_op = 4` `g²` SINGLETON-ISOLATED-ROW EXCLUSION (`B`, Exact Site-B Mirror):** -/
theorem singleEdge_r4_mixed_col_false_of_singleton_isolated_row_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {x y : Label B} (hxy : x ≠ y)
    (hSingle : ∀ a b : Label B, H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hFull : operatorSchmidtRank ctx = 4)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {k₀ : Label B} (hk0x : k₀ ≠ x) (hk0y : k₀ ≠ y)
    (hxk : siteBlock g x k₀ ≠ 0) (hyk : siteBlock g y k₀ ≠ 0)
    {p : Label B} (hpx : p ≠ x) (hpy : p ≠ y)
    (hSingRow : (siteBlock g p x ≠ 0 ∧ siteBlock g p y = 0) ∨
                (siteBlock g p y ≠ 0 ∧ siteBlock g p x = 0)) :
    False := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact singleEdge_r4_mixed_col_false_of_singleton_isolated_row_A ctx.swap H hkSw hxy hSingle
    (by rw [operatorSchmidtRank_swap_eq, hFull]) ((localLiftA_mem_G_swap_iff ctx g).mpr hg)
    hk0x hk0y hxk hyk hpx hpy hSingRow

/-- **ALL-CLOCK SINGLE-EDGE `r_op = 4` MIXED-ISOLATED-ROW EXISTENCE (`A`, ZERO Opposite-Site Gate!):**
Every surviving `localLiftA g ∈ ctx.G` with a mixed isolated column `k₀ ∉ {x, y}` on single-edge `H` at
`r_op = 4` MUST possess a mixed isolated row `p₀ ∉ {x, y}` (`g_{p₀,x} ≠ 0 ∧ g_{p₀,y} ≠ 0`, supported ONLY
on `{x, y}`)! (Eliminates both `{x, y}`-closed columns by unitarity and singleton isolated rows by `g²`.) -/
theorem singleEdge_r4_mixed_col_exists_mixed_isolated_row_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {x y : Label B} (hxy : x ≠ y)
    (hSingle : ∀ a b : Label B, H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hFull : operatorSchmidtRank ctx = 4)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {k₀ : Label B} (hk0x : k₀ ≠ x) (hk0y : k₀ ≠ y)
    (hxk : siteBlock g x k₀ ≠ 0) (hyk : siteBlock g y k₀ ≠ 0) :
    ∃ p₀ : Label B, p₀ ≠ x ∧ p₀ ≠ y ∧
      siteBlock g p₀ x ≠ 0 ∧ siteBlock g p₀ y ≠ 0 ∧
      (∀ q : Label B, q ≠ x → q ≠ y → siteBlock g p₀ q = 0) := by
  have hBotA : siteASubgroupSpan ctx = ⊥ := by
    have hLe := siteASubgroupSpan_finrank_add_opSchmidtRank_le_four ctx
    rw [hFull] at hLe; exact Submodule.finrank_eq_zero.mp (by omega)
  have hgU := siteGate_unitary_of_localLiftA_mem_G ctx hg
  -- First, SOME `p₀ ∉ {x, y}` must have `g_{p₀, x} ≠ 0 ∨ g_{p₀, y} ≠ 0` (else the 2×2 block on `{x,y}` is unitary, forcing `g_{x, k₀} = 0`!).
  have hEx : ∃ p₀ : Label B, p₀ ≠ x ∧ p₀ ≠ y ∧ (siteBlock g p₀ x ≠ 0 ∨ siteBlock g p₀ y ≠ 0) := by
    by_contra hAll0
    push_neg at hAll0
    -- Compute `Tr(g_{x,x}ᴴ g_{x,x} + g_{y,x}ᴴ g_{y,x}) + Tr(g_{x,y}ᴴ g_{x,y} + g_{y,y}ᴴ g_{y,y}) = 2 + 2 = 4`
    -- while `Tr(g_{x,x} g_{x,x}ᴴ + g_{x,y} g_{x,y}ᴴ) + Tr(g_{y,x} g_{y,x}ᴴ + g_{y,y} g_{y,y}ᴴ) ≤ 4 - Tr(g_{x,k₀} g_{x,k₀}ᴴ) - Tr(g_{y,k₀} g_{y,k₀}ᴴ) < 4`!
    have hColNorm : ∀ c : Label B, c = x ∨ c = y →
        ((siteBlock g x c)ᴴ * siteBlock g x c + (siteBlock g y c)ᴴ * siteBlock g y c).trace = 2 := by
      intro c hc
      have hSum1 : ∑ r : Label B, (siteBlock g r c)ᴴ * siteBlock g r c = 1 := by
        have h := siteBlock_mul_eq gᴴ g c c
        rw [hgU.1] at h
        have hOne : siteBlock (1 : SiteGate B) c c = 1 := by ext a b; simp [siteBlock, Matrix.one_apply]
        rw [hOne] at h; simp_rw [siteBlock_conjTranspose] at h; exact h.symm
      rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Label B)))] at hSum1
      · rw [Finset.sum_pair hxy] at hSum1
        rw [hSum1]; simp [Matrix.trace, Matrix.diag]
      · intro r _ hrNot
        have hrx : r ≠ x := fun h => hrNot (by simp [h])
        have hry : r ≠ y := fun h => hrNot (by simp [h])
        rcases hc with rfl | rfl
        · rw [(hAll0 r hrx hry).1, Matrix.mul_zero]
        · rw [(hAll0 r hrx hry).2, Matrix.mul_zero]
    have hRowNorm : ∀ r : Label B,
        (∑ c : Label B, siteBlock g r c * (siteBlock g r c)ᴴ).trace = 2 := by
      intro r
      have hSum1 : ∑ c : Label B, siteBlock g r c * (siteBlock g r c)ᴴ = 1 := by
        have h := siteBlock_mul_eq g gᴴ r r
        rw [hgU.2] at h
        have hOne : siteBlock (1 : SiteGate B) r r = 1 := by ext a b; simp [siteBlock, Matrix.one_apply]
        rw [hOne] at h; simp_rw [siteBlock_conjTranspose] at h; exact h.symm
      rw [hSum1]; simp [Matrix.trace, Matrix.diag]
    have hFrob : ∀ M : QMat, (Mᴴ * M).trace = (M * Mᴴ).trace := fun M => Matrix.trace_mul_comm _ _
    have hSumEq : ((siteBlock g x x * (siteBlock g x x)ᴴ).trace + (siteBlock g x y * (siteBlock g x y)ᴴ).trace) +
        ((siteBlock g y x * (siteBlock g y x)ᴴ).trace + (siteBlock g y y * (siteBlock g y y)ᴴ).trace) = 4 := by
      have h1 := hColNorm x (Or.inl rfl)
      have h2 := hColNorm y (Or.inr rfl)
      rw [Matrix.trace_add, hFrob, hFrob] at h1 h2
      linear_combination h1 + h2
    -- Also `∑_{c ∉ {x,y}} Tr(g_{x,c} g_{x,c}ᴴ) + ∑_{c ∉ {x,y}} Tr(g_{y,c} g_{y,c}ᴴ) = 0`, contradicting `hxk`!
    have hSplitRow : ∀ r : Label B,
        (siteBlock g r x * (siteBlock g r x)ᴴ).trace + (siteBlock g r y * (siteBlock g r y)ᴴ).trace +
        ∑ c ∈ Finset.univ \ ({x, y} : Finset (Label B)), (siteBlock g r c * (siteBlock g r c)ᴴ).trace = 2 := by
      intro r
      have h := hRowNorm r
      have hDisj : Disjoint ({x, y} : Finset (Label B)) (Finset.univ \ ({x, y} : Finset (Label B))) :=
        Finset.disjoint_sdiff
      rw [Matrix.trace_sum, ← Finset.union_sdiff_of_subset (Finset.subset_univ ({x, y} : Finset (Label B))),
        Finset.sum_union hDisj, Finset.sum_pair hxy] at h
      exact h
    have hRem0 : (∑ c ∈ Finset.univ \ ({x, y} : Finset (Label B)), (siteBlock g x c * (siteBlock g x c)ᴴ).trace) +
        (∑ c ∈ Finset.univ \ ({x, y} : Finset (Label B)), (siteBlock g y c * (siteBlock g y c)ᴴ).trace) = 0 := by
      linear_combination hSplitRow x + hSplitRow y - hSumEq
    have hRe0 := congrArg Complex.re hRem0
    rw [Complex.add_re, Complex.re_sum, Complex.re_sum, Complex.zero_re] at hRe0
    have hTermRe : ∀ M : QMat, ((M * Mᴴ).trace).re = ∑ a : Qubit, ∑ b : Qubit, Complex.normSq (M a b) := fun M => by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    simp_rw [hTermRe] at hRe0
    have hNonneg1 : 0 ≤ ∑ c ∈ Finset.univ \ ({x, y} : Finset (Label B)),
        ∑ a : Qubit, ∑ b : Qubit, Complex.normSq (siteBlock g x c a b) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hNonneg2 : 0 ≤ ∑ c ∈ Finset.univ \ ({x, y} : Finset (Label B)),
        ∑ a : Qubit, ∑ b : Qubit, Complex.normSq (siteBlock g y c a b) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hXSum0 : ∑ c ∈ Finset.univ \ ({x, y} : Finset (Label B)),
        ∑ a : Qubit, ∑ b : Qubit, Complex.normSq (siteBlock g x c a b) = 0 := by linarith
    have hk0Mem : k₀ ∈ Finset.univ \ ({x, y} : Finset (Label B)) := by simp [hk0x, hk0y]
    have hk0Sum0 : ∑ a : Qubit, ∑ b : Qubit, Complex.normSq (siteBlock g x k₀ a b) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _).mp hXSum0 k₀ hk0Mem
    apply hxk
    ext a b
    have ha0 : ∑ b' : Qubit, Complex.normSq (siteBlock g x k₀ a b') = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _).mp hk0Sum0 a (Finset.mem_univ a)
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp ha0 b (Finset.mem_univ b))
  obtain ⟨p₀, hp0x, hp0y, hp0Or⟩ := hEx
  have hp0_both : siteBlock g p₀ x ≠ 0 ∧ siteBlock g p₀ y ≠ 0 := by
    by_cases h1 : siteBlock g p₀ x = 0
    · exact (singleEdge_r4_mixed_col_false_of_singleton_isolated_row_A ctx H hk hxy hSingle hFull hg
        hk0x hk0y hxk hyk hp0x hp0y (Or.inr ⟨hp0Or.resolve_left (not_not.mpr h1), h1⟩)).elim
    · by_cases h2 : siteBlock g p₀ y = 0
      · exact (singleEdge_r4_mixed_col_false_of_singleton_isolated_row_A ctx H hk hxy hSingle hFull hg
          hk0x hk0y hxk hyk hp0x hp0y (Or.inl ⟨h1, h2⟩)).elim
      · exact ⟨h1, h2⟩
  have hIsoOut : ∀ r : Label B, r ≠ p₀ → H p₀ r = 0 := fun r _ => by
    by_contra hNe; rcases hSingle p₀ r hNe with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
  have hCliqueRow := (isolatedRow_and_isolatedCol_clique_of_siteASubgroupSpan_eq_bot
    ctx H hk hBotA hg).1 p₀ hIsoOut
  refine ⟨p₀, hp0x, hp0y, hp0_both.1, hp0_both.2, fun q hqx hqy => ?_⟩
  have hHqx : H q x = 0 := by
    by_contra hNe; rcases hSingle q x hNe with ⟨_, hEq⟩ | ⟨hEq, _⟩
    · exact hxy hEq
    · exact hqy hEq
  exact (hCliqueRow x q (Ne.symm hqx) hHqx).resolve_left hp0_both.1

/-- **ALL-CLOCK SINGLE-EDGE `r_op = 4` MIXED-ISOLATED-ROW EXISTENCE (`B`, Exact Site-B Mirror):** -/
theorem singleEdge_r4_mixed_col_exists_mixed_isolated_row_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {x y : Label B} (hxy : x ≠ y)
    (hSingle : ∀ a b : Label B, H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hFull : operatorSchmidtRank ctx = 4)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {k₀ : Label B} (hk0x : k₀ ≠ x) (hk0y : k₀ ≠ y)
    (hxk : siteBlock g x k₀ ≠ 0) (hyk : siteBlock g y k₀ ≠ 0) :
    ∃ p₀ : Label B, p₀ ≠ x ∧ p₀ ≠ y ∧
      siteBlock g p₀ x ≠ 0 ∧ siteBlock g p₀ y ≠ 0 ∧
      (∀ q : Label B, q ≠ x → q ≠ y → siteBlock g p₀ q = 0) := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact singleEdge_r4_mixed_col_exists_mixed_isolated_row_A ctx.swap H hkSw hxy hSingle
    (by rw [operatorSchmidtRank_swap_eq, hFull]) ((localLiftA_mem_G_swap_iff ctx g).mpr hg)
    hk0x hk0y hxk hyk

/-- **ALL-RANK, ALL-CLOCK DIRECT & ADJOINT POPULATION ORTHOGONALITY (`A`):**
1. Direct row-`x` population (`W = localLiftA g`, `X = E_{k₀, r}`): `(ω * (((g_{x, r})ᴴ * U) ⊗ₖ 1)).trace = 0`!
2. Adjoint row-`x` population (`W = (localLiftA g)ᴴ`, `X = E_{p₀, x}`): `(ω * ((g_{x, x} * (g_{p₀, x})ᴴ) ⊗ₖ 1)).trace = 0`!
(Directly closes `g_sub2A(U0)` for ALL `U0 ∈ {I2, Z2, X2, Y2, H_ROT, S2}`!) -/
theorem mixed_isolated_col_direct_and_adj_pop_zero_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x k₀ r p₀ : Label B}
    (hrk : r ≠ k₀) (hHrk : H r k₀ = 0)
    (u : Label B → ℂ) (U : QMat) (hux : u x ≠ 0) (hColX : siteBlock g x k₀ = u x • U)
    (hp0x : p₀ ≠ x) (hHxp0 : H x p₀ = 0) :
    (ctx.ω.matrix * (((siteBlock g x r)ᴴ * U) ⊗ₖ (1 : QMat))).trace = 0 ∧
    (ctx.ω.matrix * ((siteBlock g x x * (siteBlock g p₀ x)ᴴ) ⊗ₖ (1 : QMat))).trace = 0 := by
  constructor
  · have hX := (single_nonEdge_mem_kernel_and_sectorPure ctx H hk (Ne.symm hrk) hHrk).1
    have hPop := (ctx.hAnn _ hg _ hX).2 x
    rw [compressedEffect_trace_single_eq, matterBlock_localLiftA_eq, matterBlock_localLiftA_eq,
      hColX, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_smul, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul] at hPop
    exact (mul_eq_zero.mp hPop).resolve_left hux
  · have hX := (single_nonEdge_mem_kernel_and_sectorPure ctx H hk hp0x hHxp0).1
    have hPop := (ctx.hAnn _ (ctx.hG_adj _ hg) _ hX).2 x
    rw [compressedEffect_trace_single_eq, matterBlock_conjTranspose_eq, matterBlock_conjTranspose_eq,
      Matrix.conjTranspose_conjTranspose, matterBlock_localLiftA_eq, matterBlock_localLiftA_eq,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one] at hPop
    exact hPop

/-- **ALL-RANK, ALL-CLOCK DIRECT & ADJOINT POPULATION ORTHOGONALITY (`B`, Exact Site-B Mirror):** -/
theorem mixed_isolated_col_direct_and_adj_pop_zero_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {x k₀ r p₀ : Label B}
    (hrk : r ≠ k₀) (hHrk : H r k₀ = 0)
    (u : Label B → ℂ) (U : QMat) (hux : u x ≠ 0) (hColX : siteBlock g x k₀ = u x • U)
    (hp0x : p₀ ≠ x) (hHxp0 : H x p₀ = 0) :
    (ctx.ω.matrix * ((1 : QMat) ⊗ₖ ((siteBlock g x r)ᴴ * U))).trace = 0 ∧
    (ctx.ω.matrix * ((1 : QMat) ⊗ₖ (siteBlock g x x * (siteBlock g p₀ x)ᴴ))).trace = 0 := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  have h := mixed_isolated_col_direct_and_adj_pop_zero_A ctx.swap H hkSw
    ((localLiftA_mem_G_swap_iff ctx g).mpr hg) hrk hHrk u U hux hColX hp0x hHxp0
  exact ⟨by rw [trace_swap_kronecker]; exact h.1, by rw [trace_swap_kronecker]; exact h.2⟩

/-- **ALL-RANK, ALL-CLOCK `gᴴ * D * g` CLOCK-SANDWICH POPULATION ANNIHILATOR (`A`):**
Applying `ctx.hAnn.2` to `W = (localLiftA g)ᴴ * D * localLiftA g` at row `k₀` on `E_{k₀, r} ∈ Ker_T`
cancels `U * Uᴴ = 1` completely and yields the exact balance/clock sandwich identity:
`(ω * (((g_{x,r})ᴴ ⊗ 1) * ((‖u x‖² - ‖u y‖²) • 1 + ‖u y‖² • (C_Aᴴ ⊗ C_Bᴴ) - ‖u x‖² • (C_A ⊗ C_B)) * (U ⊗ 1))).trace = 0`! -/
theorem mixed_isolated_col_clock_sandwich_pop_zero_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1)
    (k₀ : Label B)
    (u : Label B → ℂ) (U : QMat) (hUr : U * Uᴴ = 1)
    (hux : u x ≠ 0) (huy : u y ≠ 0)
    (hColX : siteBlock g x k₀ = u x • U) (hColY : siteBlock g y k₀ = u y • U)
    (hSupp : ∀ p : Label B, p ≠ x → p ≠ y → siteBlock g p k₀ = 0)
    {r : Label B} (hrk : r ≠ k₀) (hHrk : H r k₀ = 0) :
    (ctx.ω.matrix * ((((siteBlock g x r)ᴴ ⊗ₖ (1 : QMat)) *
      (((Complex.normSq (u x) - Complex.normSq (u y) : ℝ) : ℂ) • (1 : Matter) +
       ((Complex.normSq (u y) : ℝ) : ℂ) • ((relativeClockA ctx)ᴴ ⊗ₖ (relativeClockB ctx)ᴴ) -
       ((Complex.normSq (u x) : ℝ) : ℂ) • (relativeClockA ctx ⊗ₖ relativeClockB ctx)) *
      (U ⊗ₖ (1 : QMat))))).trace = 0 := by
  have hxy : x ≠ y := fun h => by have := congrArg Prod.fst h; rw [hx, hy] at this; exact zero_ne_one this
  have hgU := siteGate_unitary_of_localLiftA_mem_G ctx hg
  -- Column orthogonality `g_{y, r} = -(star (u x) / star (u y)) • g_{x, r}`
  have hElimY : siteBlock g y r = (-(star (u x) / star (u y))) • siteBlock g x r := by
    have hOrth : (siteBlock g x r)ᴴ * siteBlock g x k₀ + (siteBlock g y r)ᴴ * siteBlock g y k₀ = 0 := by
      have hSum := siteBlock_mul_eq gᴴ g r k₀
      rw [hgU.1] at hSum
      have hZero : siteBlock (1 : SiteGate B) r k₀ = 0 := by ext a b; simp [siteBlock, hrk]
      rw [hZero] at hSum
      rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Label B)))] at hSum
      · rw [Finset.sum_pair hxy, siteBlock_conjTranspose, siteBlock_conjTranspose] at hSum; exact hSum.symm
      · intro q _ hqNot
        have hqx : q ≠ x := fun h => hqNot (by simp [h])
        have hqy : q ≠ y := fun h => hqNot (by simp [h])
        rw [hSupp q hqx hqy, Matrix.mul_zero]
    rw [hColX, hColY, Matrix.mul_smul, Matrix.mul_smul] at hOrth
    have hEq0 : u x • (siteBlock g x r)ᴴ + u y • (siteBlock g y r)ᴴ = 0 := by
      have hMulU : (u x • (siteBlock g x r)ᴴ + u y • (siteBlock g y r)ᴴ) * U = 0 := by
        simpa [Matrix.add_mul, Matrix.smul_mul] using hOrth
      calc u x • (siteBlock g x r)ᴴ + u y • (siteBlock g y r)ᴴ
          = ((u x • (siteBlock g x r)ᴴ + u y • (siteBlock g y r)ᴴ) * U) * Uᴴ := by
              rw [Matrix.mul_assoc, hUr, Matrix.mul_one]
        _ = 0 := by rw [hMulU, Matrix.zero_mul]
    have hNeg := eq_neg_of_add_eq_zero_right hEq0
    have hSc := congrArg (fun M => (u y)⁻¹ • M) hNeg
    simp only [smul_smul, inv_mul_cancel₀ huy, one_smul, smul_neg] at hSc
    rw [← neg_smul] at hSc
    have hDag := congrArg Matrix.conjTranspose hSc
    rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose, star_neg, star_mul', star_inv₀] at hDag
    rw [hDag, div_eq_mul_inv, mul_comm]
  let D : Gate B := sharedTemporalOp ctx.LA ctx.LB
  let W : Gate B := (localLiftA g)ᴴ * D * localLiftA g
  have hWmem : W ∈ ctx.G := ctx.hG_mul _ (ctx.hG_mul _ (ctx.hG_adj _ hg) _ ctx.hD_mem) _ hg
  have hX := (single_nonEdge_mem_kernel_and_sectorPure ctx H hk (Ne.symm hrk) hHrk).1
  have hPop := (ctx.hAnn W hWmem _ hX).2 k₀
  rw [compressedEffect_trace_single_eq] at hPop
  have hWblk : ∀ q : Label B,
      matterBlock W k₀ q =
      ((star (u x) • (Uᴴ * ctx.LA 0 * siteBlock g x q)) ⊗ₖ ctx.LB 0) +
      ((star (u y) • (Uᴴ * ctx.LA 1 * siteBlock g y q)) ⊗ₖ ctx.LB 1) := by
    intro q
    have hDW : ∀ t : Label B,
        matterBlock ((localLiftA g)ᴴ * D) k₀ t = ((siteBlock g t k₀)ᴴ * ctx.LA t.1) ⊗ₖ ctx.LB t.1 := by
      intro t
      rw [matterBlock_mul_eq, Finset.sum_eq_single t]
      · rw [matterBlock_conjTranspose_eq, matterBlock_localLiftA_eq, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one, matterBlock_sharedTemporalOp_eq, if_pos rfl,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      · intro s _ hst; rw [matterBlock_sharedTemporalOp_eq, if_neg hst, Matrix.mul_zero]
      · simp
    rw [matterBlock_mul_eq, ← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Label B)))]
    · rw [Finset.sum_pair hxy, hDW x, hDW y, hx, hy, hColX, hColY, matterBlock_localLiftA_eq,
        matterBlock_localLiftA_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul]
    · intro t _ htNot
      have htx : t ≠ x := fun h => htNot (by simp [h])
      have hty : t ≠ y := fun h => htNot (by simp [h])
      rw [hDW t, hSupp t htx hty, Matrix.conjTranspose_zero, Matrix.zero_mul]
      have h0 : (0 : QMat) ⊗ₖ ctx.LB t.1 = 0 := by ext ⟨_, _⟩ ⟨_, _⟩; simp
      rw [h0, Matrix.zero_mul]
  have hWk0 : matterBlock W k₀ k₀ =
      ((Complex.normSq (u x) : ℝ) : ℂ) • ((Uᴴ * ctx.LA 0 * U) ⊗ₖ ctx.LB 0) +
      ((Complex.normSq (u y) : ℝ) : ℂ) • ((Uᴴ * ctx.LA 1 * U) ⊗ₖ ctx.LB 1) := by
    rw [hWblk k₀, hColX, hColY, Matrix.mul_smul, Matrix.mul_smul, smul_smul, smul_smul,
      Matrix.smul_kronecker, Matrix.smul_kronecker]
    have hNx : star (u x) * u x = ((Complex.normSq (u x) : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    have hNy : star (u y) * u y = ((Complex.normSq (u y) : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [hNx, hNy]
  have hWr : matterBlock W k₀ r =
      star (u x) • (((Uᴴ * ctx.LA 0 * siteBlock g x r) ⊗ₖ ctx.LB 0) -
        ((Uᴴ * ctx.LA 1 * siteBlock g x r) ⊗ₖ ctx.LB 1)) := by
    rw [hWblk r, hElimY, Matrix.mul_smul, smul_smul, Matrix.smul_kronecker, Matrix.smul_kronecker]
    have hCoeff : star (u y) * -(star (u x) / star (u y)) = -star (u x) := by
      have hs : star (u y) ≠ 0 := star_ne_zero.mpr huy
      field_simp [hs]
    rw [hCoeff, neg_smul, ← sub_eq_add_neg, ← smul_sub]
  -- Multiply `(matterBlock W k₀ r)ᴴ * matterBlock W k₀ k₀`!
  have hProd : (matterBlock W k₀ r)ᴴ * matterBlock W k₀ k₀ =
      u x • (((siteBlock g x r)ᴴ ⊗ₖ (1 : QMat)) *
        (((Complex.normSq (u x) - Complex.normSq (u y) : ℝ) : ℂ) • (1 : Matter) +
         ((Complex.normSq (u y) : ℝ) : ℂ) • ((relativeClockA ctx)ᴴ ⊗ₖ (relativeClockB ctx)ᴴ) -
         ((Complex.normSq (u x) : ℝ) : ℂ) • (relativeClockA ctx ⊗ₖ relativeClockB ctx)) *
        (U ⊗ₖ (1 : QMat))) := by
    rw [hWr, hWk0, Matrix.conjTranspose_smul, star_star, Matrix.smul_mul]
    congr 1
    have h00 : ((Uᴴ * ctx.LA 0 * siteBlock g x r) ⊗ₖ ctx.LB 0)ᴴ * ((Uᴴ * ctx.LA 0 * U) ⊗ₖ ctx.LB 0) =
        ((siteBlock g x r)ᴴ * U) ⊗ₖ (1 : QMat) := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, (ctx.hLB_unit 0).1]
      congr 1
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul, ← Matrix.mul_assoc (ctx.LA 0)ᴴ (ctx.LA 0),
        (ctx.hLA_unit 0).1, Matrix.one_mul]
    have h11 : ((Uᴴ * ctx.LA 1 * siteBlock g x r) ⊗ₖ ctx.LB 1)ᴴ * ((Uᴴ * ctx.LA 1 * U) ⊗ₖ ctx.LB 1) =
        ((siteBlock g x r)ᴴ * U) ⊗ₖ (1 : QMat) := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, (ctx.hLB_unit 1).1]
      congr 1
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul, ← Matrix.mul_assoc (ctx.LA 1)ᴴ (ctx.LA 1),
        (ctx.hLA_unit 1).1, Matrix.one_mul]
    have h01 : ((Uᴴ * ctx.LA 0 * siteBlock g x r) ⊗ₖ ctx.LB 0)ᴴ * ((Uᴴ * ctx.LA 1 * U) ⊗ₖ ctx.LB 1) =
        ((siteBlock g x r)ᴴ * (relativeClockA ctx)ᴴ * U) ⊗ₖ (relativeClockB ctx)ᴴ := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
      congr 1
      · simp only [relativeClockA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul]
      · simp only [relativeClockB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have h10 : ((Uᴴ * ctx.LA 1 * siteBlock g x r) ⊗ₖ ctx.LB 1)ᴴ * ((Uᴴ * ctx.LA 0 * U) ⊗ₖ ctx.LB 0) =
        ((siteBlock g x r)ᴴ * relativeClockA ctx * U) ⊗ₖ relativeClockB ctx := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
      congr 1
      simp only [relativeClockA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul]
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, h00, h01, h10, h11]
    have hOneK : (1 : Matter) = (1 : QMat) ⊗ₖ (1 : QMat) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha, hb]
    rw [hOneK]
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub]
    ring
  rw [hProd, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hPop
  exact (mul_eq_zero.mp hPop).resolve_left hux

/-- **ALL-RANK, ALL-CLOCK `gᴴ * D * g` CLOCK-SANDWICH POPULATION ANNIHILATOR (`B`, Exact Site-B Mirror):** -/
theorem mixed_isolated_col_clock_sandwich_pop_zero_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1)
    (k₀ : Label B)
    (u : Label B → ℂ) (U : QMat) (hUr : U * Uᴴ = 1)
    (hux : u x ≠ 0) (huy : u y ≠ 0)
    (hColX : siteBlock g x k₀ = u x • U) (hColY : siteBlock g y k₀ = u y • U)
    (hSupp : ∀ p : Label B, p ≠ x → p ≠ y → siteBlock g p k₀ = 0)
    {r : Label B} (hrk : r ≠ k₀) (hHrk : H r k₀ = 0) :
    (ctx.ω.matrix * ((((1 : QMat) ⊗ₖ (siteBlock g x r)ᴴ) *
      (((Complex.normSq (u x) - Complex.normSq (u y) : ℝ) : ℂ) • (1 : Matter) +
       ((Complex.normSq (u y) : ℝ) : ℂ) • ((relativeClockA ctx)ᴴ ⊗ₖ (relativeClockB ctx)ᴴ) -
       ((Complex.normSq (u x) : ℝ) : ℂ) • (relativeClockA ctx ⊗ₖ relativeClockB ctx)) *
      ((1 : QMat) ⊗ₖ U)))).trace = 0 := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  have h := mixed_isolated_col_clock_sandwich_pop_zero_A ctx.swap H hkSw
    ((localLiftA_mem_G_swap_iff ctx g).mpr hg) hx hy k₀ u U hUr hux huy hColX hColY hSupp hrk hHrk
  -- Rewrite trace of swapped product cleanly!
  have hOneK : (1 : Matter) = (1 : QMat) ⊗ₖ (1 : QMat) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha, hb]
  rw [hOneK] at h ⊢
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul] at h ⊢
  rw [trace_swap_kronecker ctx.ω.matrix ((siteBlock g x r)ᴴ * U) (1 : QMat),
    trace_swap_kronecker ctx.ω.matrix ((siteBlock g x r)ᴴ * (relativeClockB ctx)ᴴ * U) (relativeClockA ctx)ᴴ,
    trace_swap_kronecker ctx.ω.matrix ((siteBlock g x r)ᴴ * relativeClockB ctx * U) (relativeClockA ctx)]
  exact h

/-- **ALL-RANK, ALL-CLOCK `g * D * g` SKEW-SANDWICH ANNIHILATOR (`A`, Kills `g_diff` with `-5/8 i`!):**
Applying `ctx.hAnn.2` to `W = localLiftA g * D * localLiftA g` at a mixed isolated row `p₀` (supported on `{x, y}`)
on `X_skew(H, x, y)` yields the exact depth-3 clock-sandwich identity:
let `W_x := (siteBlock g p₀ x * ctx.LA 0 * siteBlock g x x) ⊗ₖ ctx.LB 0 + (siteBlock g p₀ y * ctx.LA 1 * siteBlock g y x) ⊗ₖ ctx.LB 1`,
`W_y := (siteBlock g p₀ x * ctx.LA 0 * siteBlock g x y) ⊗ₖ ctx.LB 0 + (siteBlock g p₀ y * ctx.LA 1 * siteBlock g y y) ⊗ₖ ctx.LB 1`;
then `(ctx.ω.matrix * (H x y • (W_yᴴ * W_x) - H y x • (W_xᴴ * W_y))).trace = 0`! -/
theorem mixed_isolated_col_and_row_skew_sandwich_zero_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1)
    {p₀ : Label B} (hRowSupp : ∀ q : Label B, q ≠ x → q ≠ y → siteBlock g p₀ q = 0) :
    let W_x : Matter := (siteBlock g p₀ x * ctx.LA 0 * siteBlock g x x) ⊗ₖ ctx.LB 0 +
      (siteBlock g p₀ y * ctx.LA 1 * siteBlock g y x) ⊗ₖ ctx.LB 1
    let W_y : Matter := (siteBlock g p₀ x * ctx.LA 0 * siteBlock g x y) ⊗ₖ ctx.LB 0 +
      (siteBlock g p₀ y * ctx.LA 1 * siteBlock g y y) ⊗ₖ ctx.LB 1
    (ctx.ω.matrix * (H x y • (W_yᴴ * W_x) - H y x • (W_xᴴ * W_y))).trace = 0 := by
  intro W_x W_y
  have hxy : x ≠ y := fun h => by have := congrArg Prod.fst h; rw [hx, hy] at this; exact zero_ne_one this
  let D : Gate B := sharedTemporalOp ctx.LA ctx.LB
  let W : Gate B := localLiftA g * D * localLiftA g
  have hWmem : W ∈ ctx.G := ctx.hG_mul _ (ctx.hG_mul _ hg _ ctx.hD_mem) _ hg
  have hX := skewEdge_mem_kernel ctx H hk hxy
  have hPop := (ctx.hAnn W hWmem _ hX).2 p₀
  have hTrS : ∀ a b : Label B,
      (compressedEffect ctx.ω.matrix W p₀ * Matrix.single a b (1 : ℂ)).trace =
      compressedEffect ctx.ω.matrix W p₀ b a := fun a b => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hka; simp [Ne.symm hka]
      · simp
    · intro i _ hib; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hib]
    · simp
  rw [skewEdgeProbe, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, hTrS x y, hTrS y x, smul_eq_mul, smul_eq_mul] at hPop
  have hWblk : ∀ q : Label B,
      matterBlock W p₀ q =
      (siteBlock g p₀ x * ctx.LA 0 * siteBlock g x q) ⊗ₖ ctx.LB 0 +
      (siteBlock g p₀ y * ctx.LA 1 * siteBlock g y q) ⊗ₖ ctx.LB 1 := by
    intro q
    have hGD : ∀ t : Label B,
        matterBlock (localLiftA g * D) p₀ t = (siteBlock g p₀ t * ctx.LA t.1) ⊗ₖ ctx.LB t.1 := by
      intro t
      rw [matterBlock_mul_eq, Finset.sum_eq_single t]
      · rw [matterBlock_localLiftA_eq, matterBlock_sharedTemporalOp_eq, if_pos rfl,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      · intro s _ hst; rw [matterBlock_sharedTemporalOp_eq, if_neg hst, Matrix.mul_zero]
      · simp
    rw [matterBlock_mul_eq, ← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Label B)))]
    · rw [Finset.sum_pair hxy, hGD x, hGD y, hx, hy, matterBlock_localLiftA_eq,
        matterBlock_localLiftA_eq, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.mul_one]
    · intro t _ htNot
      have htx : t ≠ x := fun h => htNot (by simp [h])
      have hty : t ≠ y := fun h => htNot (by simp [h])
      rw [hGD t, hRowSupp t htx hty, Matrix.zero_mul]
      have h0 : (0 : QMat) ⊗ₖ ctx.LB t.1 = 0 := by ext ⟨_, _⟩ ⟨_, _⟩; simp
      rw [h0, Matrix.zero_mul]
  rw [compressedEffect_entry_eq_trace_matterBlock, compressedEffect_entry_eq_trace_matterBlock,
    hWblk x, hWblk y] at hPop
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  exact hPop

/-- **ALL-RANK, ALL-CLOCK `g * D * g` SKEW-SANDWICH ANNIHILATOR (`B`, Exact Site-B Mirror):** -/
theorem mixed_isolated_col_and_row_skew_sandwich_zero_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1)
    {p₀ : Label B} (hRowSupp : ∀ q : Label B, q ≠ x → q ≠ y → siteBlock g p₀ q = 0) :
    let W_x : Matter := ctx.LA 0 ⊗ₖ (siteBlock g p₀ x * ctx.LB 0 * siteBlock g x x) +
      ctx.LA 1 ⊗ₖ (siteBlock g p₀ y * ctx.LB 1 * siteBlock g y x)
    let W_y : Matter := ctx.LA 0 ⊗ₖ (siteBlock g p₀ x * ctx.LB 0 * siteBlock g x y) +
      ctx.LA 1 ⊗ₖ (siteBlock g p₀ y * ctx.LB 1 * siteBlock g y y)
    (ctx.ω.matrix * (H x y • (W_yᴴ * W_x) - H y x • (W_xᴴ * W_y))).trace = 0 := by
  intro W_x W_y
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  have h := mixed_isolated_col_and_row_skew_sandwich_zero_A ctx.swap H hkSw
    ((localLiftA_mem_G_swap_iff ctx g).mpr hg) hx hy hRowSupp
  have hTrSw : ∀ M : Matter, (ctx.ω.matrix * M).trace =
      (ctx.swap.ω.matrix * swapPathMatrix M).trace := fun M => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun a₂ _ => ?_
    rfl
  rw [hTrSw]
  have hSwEq : swapPathMatrix (H x y • (W_yᴴ * W_x) - H y x • (W_xᴴ * W_y)) =
      H x y • ((swapPathMatrix W_y)ᴴ * swapPathMatrix W_x) -
      H y x • ((swapPathMatrix W_x)ᴴ * swapPathMatrix W_y) := by
    have hMul : ∀ A C : Matter, swapPathMatrix (A * C) = swapPathMatrix A * swapPathMatrix C := fun A C => by
      ext ⟨b1, a1⟩ ⟨b2, a2⟩
      simp only [swapPathMatrix, Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Equiv.prodComm_apply, Prod.swap]
      rw [Finset.sum_comm]
    have hDag : ∀ A : Matter, swapPathMatrix Aᴴ = (swapPathMatrix A)ᴴ := fun A => by
      ext ⟨b1, a1⟩ ⟨b2, a2⟩; simp [swapPathMatrix, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
    have hSub : ∀ A C : Matter, swapPathMatrix (A - C) = swapPathMatrix A - swapPathMatrix C := fun A C => by
      ext ⟨_, _⟩ ⟨_, _⟩; rfl
    have hSm : ∀ (c : ℂ) (A : Matter), swapPathMatrix (c • A) = c • swapPathMatrix A := fun c A => by
      ext ⟨_, _⟩ ⟨_, _⟩; rfl
    rw [hSub, hSm, hSm, hMul, hMul, hDag, hDag]
  have hSwWx : swapPathMatrix W_x =
      (siteBlock g p₀ x * ctx.LB 0 * siteBlock g x x) ⊗ₖ ctx.LA 0 +
      (siteBlock g p₀ y * ctx.LB 1 * siteBlock g y x) ⊗ₖ ctx.LA 1 := by
    ext ⟨b1, a1⟩ ⟨b2, a2⟩
    simp only [W_x, swapPathMatrix, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.kroneckerMap_apply, Equiv.prodComm_apply, Prod.swap]; ring
  have hSwWy : swapPathMatrix W_y =
      (siteBlock g p₀ x * ctx.LB 0 * siteBlock g x y) ⊗ₖ ctx.LA 0 +
      (siteBlock g p₀ y * ctx.LB 1 * siteBlock g y y) ⊗ₖ ctx.LA 1 := by
    ext ⟨b1, a1⟩ ⟨b2, a2⟩
    simp only [W_y, swapPathMatrix, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.kroneckerMap_apply, Equiv.prodComm_apply, Prod.swap]; ring
  rw [hSwEq, hSwWx, hSwWy]; exact h

end ResonantSingleEdgeSquaredCollapse

/-! ## Section 4: Multi-Edge `r_op = 4` Equal-Weight Automorphism Closure (General Injective-to-Surjective Law!) -/

section MultiEdgeEqualWeightAutClosure

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **ARBITRARY MULTI-EDGE `r_op = 4` GENERAL AUTOMORPHISM CLOSURE (`A`, COVERS EQUAL-WEIGHT AUTOMORPHISMS!):**
Generalizes Module #188's `multiEdge_r4_false_of_word_entangling_and_monomial_aut_weight_mismatch_A` from
`‖c₁‖² ≠ ‖c₂‖²` to **ALL** edge weights (INCLUDING equal weights `‖c₁‖² = ‖c₂‖²`!) whenever the linear map
`E ↦ c₁ • E - c₂ • (Q_L * E * Q_R)` has trivial kernel on `QMat`! -/
theorem multiEdge_r4_false_of_word_entangling_and_monomial_aut_injective_diff_A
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
    (hInjDiff : ∀ E : QMat,
      (H v₂ u₂ * H (π v₁) (π u₁)) • E =
        (H v₁ u₁ * H (π v₂) (π u₂)) •
          (((siteBlock g_B (π v₂) v₂)ᴴ * siteBlock g_B (π v₁) v₁) * E *
            ((siteBlock g_B (π u₁) u₁)ᴴ * siteBlock g_B (π u₂) u₂)) → E = 0)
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
    · have hTrSingle : ∀ a b : Label B, (H * Matrix.single a b (1 : ℂ)).trace = H b a := fun a b => by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro k _ hka; simp [Ne.symm hka]
          · simp
        · intro i _ hib; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hib]
        · simp
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_smul, hTrSingle u₁ v₁, hTrSingle u₂ v₂, smul_eq_mul, smul_eq_mul]; ring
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
  have hProp := multiEdge_edge_diff_pairKraus_proportional_A ctx H hk hBotA hgA hπ1 hπ2 Z
  have hOpLin : ∀ E : QMat,
      (H (π v₁) (π u₁) • (H v₂ u₂ • (pairKraus g_A (π v₁) (π u₁) Z ⊗ₖ (V1ᴴ * E * U1)) -
        H v₁ u₁ • (pairKraus g_A (π v₂) (π u₂) Z ⊗ₖ (V2ᴴ * E * U2)))) ∈ operatorKernelSpan ctx := by
    intro E
    have hMem : operatorEffect W X_diff ((Z ⊗ₖ E) ⊗ₖ (1 : BusMat B)) ∈ operatorKernelSpan ctx :=
      Submodule.subset_span ⟨(⟨W, hWmem⟩, ⟨X_diff, hXker⟩, Z ⊗ₖ E, 0), by simp⟩
    have hSingle : ∀ a b : Label B,
        operatorEffect W (Matrix.single a b (1 : ℂ)) ((Z ⊗ₖ E) ⊗ₖ (1 : BusMat B)) =
          pairKraus g_A (π b) (π a) Z ⊗ₖ ((siteBlock g_B (π b) b)ᴴ * E * siteBlock g_B (π a) a) := fun a b => by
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
    rw [hSplit, hSingle u₁ v₁, hSingle u₂ v₂] at hMem
    exact (operatorKernelSpan ctx).smul_mem _ hMem
  let c₁ : ℂ := H v₂ u₂ * H (π v₁) (π u₁)
  let c₂ : ℂ := H v₁ u₁ * H (π v₂) (π u₂)
  let Q_L : QMat := V2ᴴ * V1
  let Q_R : QMat := U1ᴴ * U2
  let linMap : QMat →ₗ[ℂ] QMat :=
    { toFun := fun E => c₁ • E - c₂ • (Q_L * E * Q_R)
      map_add' := fun E₁ E₂ => by simp only [Matrix.mul_add, Matrix.add_mul, smul_add]; abel
      map_smul' := fun a E => by
        simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_comm a] }
  have hSurj : Function.Surjective linMap := by
    refine LinearMap.injective_iff_surjective.mp ?_
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro E hE
    rw [LinearMap.mem_ker] at hE
    exact hInjDiff E (sub_eq_zero.mp hE)
  have hInSlice : pairKraus g_A (π v₁) (π u₁) Z ∈ fullSliceASpan ctx := by
    intro E_target
    obtain ⟨E, hE⟩ := hSurj E_target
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
    change c₁ • E - c₂ • (Q_L * E * Q_R) = E_target at hE
    rw [hFact, hE] at hM
    exact hM
  exact ctx_false_of_fullOpSchmidtRank_nonzero_fullSliceA ctx hFull hInSlice hEnt

/-- **ARBITRARY MULTI-EDGE `r_op = 4` GENERAL AUTOMORPHISM CLOSURE (`B`, Exact Site-B Mirror):** -/
theorem multiEdge_r4_false_of_word_entangling_and_monomial_aut_injective_diff_B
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
    (hInjDiff : ∀ E : QMat,
      (H v₂ u₂ * H (π v₁) (π u₁)) • E =
        (H v₁ u₁ * H (π v₂) (π u₂)) •
          (((siteBlock g_A (π v₂) v₂)ᴴ * siteBlock g_A (π v₁) v₁) * E *
            ((siteBlock g_A (π u₁) u₁)ᴴ * siteBlock g_A (π u₂) u₂)) → E = 0)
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
  exact multiEdge_r4_false_of_word_entangling_and_monomial_aut_injective_diff_A ctx.swap H hkSw
    (by rw [operatorSchmidtRank_swap_eq, hFull]) (word.map swapLetter) hMemSw
    (List.mem_map.mpr ⟨.siteB g_B, hInB, rfl⟩) (List.mem_map.mpr ⟨.siteA g_A, hInA, rfl⟩)
    π hMonA h1 h2 hInjDiff hEnt

end MultiEdgeEqualWeightAutClosure

/-! ## Section 5: Standalone Chart-Level `11/1000` Consumer Returns (ZERO `hBranch`, ZERO `hNe`) -/

section StandaloneConsumerReturns

/-- **STANDALONE CONSUMER RETURN (Universal Bipartite Cross-Order `hCompare` + `Tᴴ` Proportional Active Rows → `11/1000`, ALL `r_op ∈ {1,2,3,4}`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_bipartite_hCompare_proportional_rows
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label (Fin rest) → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hBip : ∀ a b : Label (Fin rest), a.1 = b.1 → H a b = 0)
    {x y : Label (Fin rest)} (hxy : x ≠ y) (hHyx : H y x ≠ 0)
    (hProp : ∀ p₀ p₁ : Label (Fin rest), p₀ ≠ p₁ → p₀.1 = p₁.1 →
      compressedEffect ctx.ω.matrix ctx.T p₀ y x ≠ 0 →
      compressedEffect ctx.ω.matrix ctx.T p₁ y x ≠ 0 →
      ∃ (a : Label (Fin rest)) (c₀ c₁ : ℂ) (U : Matter),
        c₀ ≠ 0 ∧ c₁ ≠ 0 ∧ U * Uᴴ = 1 ∧
        matterBlock ctx.T p₀ a = c₀ • U ∧ matterBlock ctx.T p₁ a = c₁ • U) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (bipartite_cross_order_false_of_hCompare_proportional_active_rows
    ctx H hk K f hCompare hBip hxy hHyx hProp).elim

/-- **STANDALONE CONSUMER RETURN (`r_op = 4` Skew-Edge `pairKraus` Violation A → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_skewEdge_pairKraus_ne_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g : SiteGate (Fin rest)} (hg : localLiftA g ∈ ctx.G)
    {x y : Label (Fin rest)} (hxy : x ≠ y) (Z : QMat)
    (hSkewNe : H x y • pairKraus g y x Z ≠ H y x • pairKraus g x y Z) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (hSkewNe (skewEdge_pairKraus_eq_of_r4_A ctx H hk hFull hg hxy Z)).elim

/-- **STANDALONE CONSUMER RETURN (`r_op = 4` Skew-Edge `pairKraus` Violation B → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_skewEdge_pairKraus_ne_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g : SiteGate (Fin rest)} (hg : localLiftB g ∈ ctx.G)
    {x y : Label (Fin rest)} (hxy : x ≠ y) (Z : QMat)
    (hSkewNe : H x y • pairKraus g y x Z ≠ H y x • pairKraus g x y Z) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (hSkewNe (skewEdge_pairKraus_eq_of_r4_B ctx H hk hFull hg hxy Z)).elim

/-- **STANDALONE CONSUMER RETURN (All-Rank Mixed-Col Skew Phase-Lock Violation A → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_mixed_col_skew_phase_ne_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate (Fin rest)} (hg : localLiftA g ∈ ctx.G)
    {x y : Label (Fin rest)} (hxy : x ≠ y) (k₀ : Label (Fin rest))
    (u : Label (Fin rest) → ℂ) (U : QMat) (hUr : U * Uᴴ = 1)
    (hColX : siteBlock g x k₀ = u x • U) (hColY : siteBlock g y k₀ = u y • U)
    (hPhaseNe : H x y * u y * star (u x) ≠ H y x * u x * star (u y)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (hPhaseNe (mixed_isolated_col_skew_phase_lock_A ctx H hk hg hxy k₀ u U hUr hColX hColY)).elim

/-- **STANDALONE CONSUMER RETURN (All-Rank Mixed-Col Skew Phase-Lock Violation B → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_mixed_col_skew_phase_ne_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate (Fin rest)} (hg : localLiftB g ∈ ctx.G)
    {x y : Label (Fin rest)} (hxy : x ≠ y) (k₀ : Label (Fin rest))
    (u : Label (Fin rest) → ℂ) (U : QMat) (hUr : U * Uᴴ = 1)
    (hColX : siteBlock g x k₀ = u x • U) (hColY : siteBlock g y k₀ = u y • U)
    (hPhaseNe : H x y * u y * star (u x) ≠ H y x * u x * star (u y)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (hPhaseNe (mixed_isolated_col_skew_phase_lock_B ctx H hk hg hxy k₀ u U hUr hColX hColY)).elim

/-- **STANDALONE CONSUMER RETURN (`r_op = 4` Skew-Clock Non-Resonant Diagonal Closure A → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_skewEdge_clock_nonres_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g : SiteGate (Fin rest)} (hg : localLiftA g ∈ ctx.G)
    {x y : Label (Fin rest)} (hx : x.1 = 0) (hy : y.1 = 1) (Z : QMat)
    (U_A U_B : QMat) (α β : Qubit → ℂ)
    (hUAl : U_Aᴴ * U_A = 1) (hUAr : U_A * U_Aᴴ = 1)
    (hUBl : U_Bᴴ * U_B = 1) (hUBr : U_B * U_Bᴴ = 1)
    (hCA : U_Aᴴ * relativeClockA ctx * U_A = Matrix.diagonal α)
    (hCB : U_Bᴴ * relativeClockB ctx * U_B = Matrix.diagonal β)
    (hα0sq : α 0 * α 0 = -1) (hα1 : α 1 = star (α 0))
    (hβ0sq : β 0 * β 0 ≠ -1) (hβ1 : β 1 = star (β 0))
    (hβ0u : β 0 * star (β 0) = 1)
    (hA1_ne : (ctx.LA 1)ᴴ * (H x y • pairKraus g y x Z) * ctx.LA 0 ≠ 0)
    (hA1_01 : (U_Aᴴ * ((ctx.LA 1)ᴴ * (H x y • pairKraus g y x Z) * ctx.LA 0) * U_A) 0 1 = 0)
    (hA1_10 : (U_Aᴴ * ((ctx.LA 1)ᴴ * (H x y • pairKraus g y x Z) * ctx.LA 0) * U_A) 1 0 = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (skewEdge_clock_diag_false_of_i_clock_nonres_A ctx H hk hFull hg hx hy Z
    U_A U_B α β hUAl hUAr hUBl hUBr hCA hCB hα0sq hα1 hβ0sq hβ1 hβ0u hA1_ne hA1_01 hA1_10).elim

/-- **STANDALONE CONSUMER RETURN (`r_op = 4` Skew-Clock Non-Resonant Diagonal Closure B → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_skewEdge_clock_nonres_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : operatorSchmidtRank ctx = 4)
    {g : SiteGate (Fin rest)} (hg : localLiftB g ∈ ctx.G)
    {x y : Label (Fin rest)} (hx : x.1 = 0) (hy : y.1 = 1) (Z : QMat)
    (U_A U_B : QMat) (α β : Qubit → ℂ)
    (hUAl : U_Aᴴ * U_A = 1) (hUAr : U_A * U_Aᴴ = 1)
    (hUBl : U_Bᴴ * U_B = 1) (hUBr : U_B * U_Bᴴ = 1)
    (hCA : U_Aᴴ * relativeClockA ctx * U_A = Matrix.diagonal α)
    (hCB : U_Bᴴ * relativeClockB ctx * U_B = Matrix.diagonal β)
    (hβ0sq : β 0 * β 0 = -1) (hβ1 : β 1 = star (β 0))
    (hα0sq : α 0 * α 0 ≠ -1) (hα1 : α 1 = star (α 0))
    (hα0u : α 0 * star (α 0) = 1)
    (hB1_ne : (ctx.LB 1)ᴴ * (H x y • pairKraus g y x Z) * ctx.LB 0 ≠ 0)
    (hB1_01 : (U_Bᴴ * ((ctx.LB 1)ᴴ * (H x y • pairKraus g y x Z) * ctx.LB 0) * U_B) 0 1 = 0)
    (hB1_10 : (U_Bᴴ * ((ctx.LB 1)ᴴ * (H x y • pairKraus g y x Z) * ctx.LB 0) * U_B) 1 0 = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (skewEdge_clock_diag_false_of_i_clock_nonres_B ctx H hk hFull hg hx hy Z
    U_A U_B α β hUAl hUAr hUBl hUBr hCA hCB hβ0sq hβ1 hα0sq hα1 hα0u hB1_ne hB1_01 hB1_10).elim

/-- **STANDALONE CONSUMER RETURN (All-Clock Single-Edge `r_op = 4` `g²` Singleton-Isolated-Row Closure A → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_singleEdge_r4_singleton_row_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {x y : Label (Fin rest)} (hxy : x ≠ y)
    (hSingle : ∀ a b : Label (Fin rest), H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hFull : operatorSchmidtRank ctx = 4)
    {g : SiteGate (Fin rest)} (hg : localLiftA g ∈ ctx.G)
    {k₀ : Label (Fin rest)} (hk0x : k₀ ≠ x) (hk0y : k₀ ≠ y)
    (hxk : siteBlock g x k₀ ≠ 0) (hyk : siteBlock g y k₀ ≠ 0)
    {p : Label (Fin rest)} (hpx : p ≠ x) (hpy : p ≠ y)
    (hSingRow : (siteBlock g p x ≠ 0 ∧ siteBlock g p y = 0) ∨
                (siteBlock g p y ≠ 0 ∧ siteBlock g p x = 0)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (singleEdge_r4_mixed_col_false_of_singleton_isolated_row_A ctx H hk hxy hSingle hFull hg
    hk0x hk0y hxk hyk hpx hpy hSingRow).elim

/-- **STANDALONE CONSUMER RETURN (All-Clock Single-Edge `r_op = 4` `g²` Singleton-Isolated-Row Closure B → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_singleEdge_r4_singleton_row_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {x y : Label (Fin rest)} (hxy : x ≠ y)
    (hSingle : ∀ a b : Label (Fin rest), H a b ≠ 0 → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hFull : operatorSchmidtRank ctx = 4)
    {g : SiteGate (Fin rest)} (hg : localLiftB g ∈ ctx.G)
    {k₀ : Label (Fin rest)} (hk0x : k₀ ≠ x) (hk0y : k₀ ≠ y)
    (hxk : siteBlock g x k₀ ≠ 0) (hyk : siteBlock g y k₀ ≠ 0)
    {p : Label (Fin rest)} (hpx : p ≠ x) (hpy : p ≠ y)
    (hSingRow : (siteBlock g p x ≠ 0 ∧ siteBlock g p y = 0) ∨
                (siteBlock g p y ≠ 0 ∧ siteBlock g p x = 0)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (singleEdge_r4_mixed_col_false_of_singleton_isolated_row_B ctx H hk hxy hSingle hFull hg
    hk0x hk0y hxk hyk hpx hpy hSingRow).elim

/-- **STANDALONE CONSUMER RETURN (Multi-Edge `r_op = 4` General Equal-Weight Automorphism Word A → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_multiEdge_r4_word_aut_injective_A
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
    (hInjDiff : ∀ E : QMat,
      (H v₂ u₂ * H (π v₁) (π u₁)) • E =
        (H v₁ u₁ * H (π v₂) (π u₂)) •
          (((siteBlock g_B (π v₂) v₂)ᴴ * siteBlock g_B (π v₁) v₁) * E *
            ((siteBlock g_B (π u₁) u₁)ᴴ * siteBlock g_B (π u₂) u₂)) → E = 0)
    {Z : QMat} (hEnt : pairKraus g_A (π v₁) (π u₁) Z ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (multiEdge_r4_false_of_word_entangling_and_monomial_aut_injective_diff_A ctx H hk hFull word hMem
    hInA hInB π hMonB h1 h2 hInjDiff hEnt).elim

/-- **STANDALONE CONSUMER RETURN (Multi-Edge `r_op = 4` General Equal-Weight Automorphism Word B → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_multiEdge_r4_word_aut_injective_B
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
    (hInjDiff : ∀ E : QMat,
      (H v₂ u₂ * H (π v₁) (π u₁)) • E =
        (H v₁ u₁ * H (π v₂) (π u₂)) •
          (((siteBlock g_A (π v₂) v₂)ᴴ * siteBlock g_A (π v₁) v₁) * E *
            ((siteBlock g_A (π u₁) u₁)ᴴ * siteBlock g_A (π u₂) u₂)) → E = 0)
    {Z : QMat} (hEnt : pairKraus g_B (π v₁) (π u₁) Z ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (multiEdge_r4_false_of_word_entangling_and_monomial_aut_injective_diff_B ctx H hk hFull word hMem
    hInA hInB π hMonA h1 h2 hInjDiff hEnt).elim

end StandaloneConsumerReturns

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIPreservingAndLowRankClose