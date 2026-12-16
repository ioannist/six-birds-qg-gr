import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIPreservingAndLowRankClose

/-!
# Native Strict-B2 `r = 2` Cross-Order IG/GI: `hCompare + hOpp` Eigen-Block Law, `4×4` Bus Partial-Trace Annihilator, Clocked Adjoint-Sector Commutant & Mixed-Col Proportional-Block Exclusion (Module #193)

Thin strictly additive child module importing frozen Module #192
(`HeadlineShadowGQuantumB2NativeR2IGGIPreservingAndLowRankClose.lean`) under
`ROUTE-IGGI-A-SIGNED-CLOCK-CAPTURE` (`WAVE-20261202J-IGGI-A-HCOMPARE-ADJOINT-AND-WORD-CLOSE-NEON`, Round 12).

Zero `hBranch` wrappers, zero per-witness `hNe` hypotheses, zero `HasFactoredColumn` assumptions,
and zero standalone `D_A`/`D_B` gates. All theorems use ONLY standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]`.

## New Uniform Obstructions & Closures

1. **Section 1 (`UniversalHCompareEigenBlockAndForcedKernel` — ALL `r_op ∈ {1, 2, 3, 4}`, ALL `K` incl. Non-Scalar `K`, ALL Clocks, ZERO `word`!):**
   - `hCompare_block_eigen_K_omega`: left-multiplying literal `hCompare` by `ctx.T` yields the exact
     `(p, a)` eigen-block law `T_{p,a} * (K * ω) = (s(p) * f a) • (T_{p,a} * ω)`.
   - `hCompare_compressedEffect_zero_of_f_ne` & `hCompare_single_mem_kernel_of_f_ne`: whenever `f a ≠ f b`,
     `compressedEffect ω T p b a = 0` for all `p` and `Matrix.single a b 1 ∈ Ker_T` (ZERO `H`/`hk` needed!).
   - `hCompare_hOpp_same_bus_mem_kernel` & `hCompare_hOpp_same_bus_H_eq_zero`: from `hOpp : ∀ b, f (0, b) = -f (1, b)`,
     EVERY same-bus pair `E_{(0,b),(1,b)}, E_{(1,b),(0,b)}` lies in `Ker_T` unconditionally and `H (1,b) (0,b) = H (0,b) (1,b) = 0`.
   - `hCompare_hOpp_edge_same_f`: every `H`-edge satisfies `f x = f y`.
   - `hCompare_hOpp_subsingleton_bus_false`: **UNCONDITIONAL `|B| = 1` (`Subsingleton B`) CLOSURE** across ALL `r_op`, ALL `K`, ALL clocks, ALL words!
   - `hCompare_scalarK_false_of_cross_order_col_active`: under `K * ω = c • ω`, NO column of `ctx.T` can act
     nontrivially on `ω` into both order `0` and order `1` (ZERO `ω`-invertibility needed!).

2. **Section 2 (`BusPartialTraceAndClockedAdjointSector` — Drops Proportional-Active-Row Hypothesis across ALL `r_op ∈ {1, 2, 3, 4}`!):**
   - `busPartialTrace` & `ctx_hAnn_busPartialTrace_eq_zero`: dualizes `ctx.hAnn.1` via matrix units `E_{j,i}` into
     the exact `4×4` matrix partial-trace identity `∑_{p,r,s} X_{s,r} • (W_{p,s} * ω * W_{p,r}ᴴ) = 0` for all `W ∈ ctx.G, X ∈ Ker_T`.
   - `adjSectorSum` & `ctx_T_adj_sectorSum_eq_zero_and_clock_commutant`: combining `W = ctx.Tᴴ` and `W = D * ctx.Tᴴ`
     proves BOTH `adjSectorSum 0 + adjSectorSum 1 = 0` AND `[adjSectorSum c, C_A ⊗ C_B] = 0` (`c ∈ {0, 1}`).
   - `bipartite_cross_order_false_of_hCompare_adj_pop_sum_or_clock_comm_ne_zero`: replaces Module #192's
     proportional-active-row hypothesis by the strictly broader 3-way disjunction (`popNZ ∨ adjSumNZ ∨ clockCommNZ`).
   - `ctx_T_sq_same_bus_partialTrace_eq_zero` & `ctx_T_sq_same_bus_false_of_partialTrace_ne_zero`: applies `W = ctx.T * ctx.T ∈ ctx.G`
     to the automatic `hOpp` probes `E_{(0,b),(1,b)}` (ZERO `H`/`hk`/`hBip` needed!).
   - `fwdSkewSectorSum` & `ctx_T_fwdSkewSectorSum_eq_zero_and_clock_commutant`: exact `4×4` matrix partial-trace
     and clock-commutant law for `W = ctx.T` and `W = D * ctx.T` on `X_skew(H, x, y)`.

3. **Section 3 (`TwoBusNonProportionalUnitaryCollapse`):**
   - `twoBus_unique_same_f_per_order`: on `B = Fin 2` with `hOpp` and any cross-order edge `(x, y)`, `x` and `y`
     are automatically the unique labels of their respective orders sharing `f x = f y`.
   - `twoCol_scalarK_invertible_omega_adjSectorSum_eq_single` &
     `twoBus_scalarK_invertible_omega_false_of_nonprop_mismatch_or_noncomm`: collapses `adjSectorSum 0` and
     `adjSectorSum 1` to single terms `T_{p₁,x}ᴴ ω T_{p₀,x}` and `T_{p₁,y}ᴴ ω T_{p₀,y}`, closing arbitrary
     non-proportional unitary pairs violating sum cancellation or `C_A ⊗ C_B` commutation.

4. **Section 4 (`ResonantSingleEdgeProportionalBlockExclusion` — Closes `g_diff` & ALL `g_sub2A(U0)` across ALL `r_op`, ALL Clocks!):**
   - `mixed_isolated_col_false_of_prop_row_block_A/B`: eliminates any mixed-isolated-column gate with a proportional
     non-edge block `g_{x, r} = α • U` (`α ≠ 0`, `r ≠ k₀`, `H r k₀ = 0`) across ALL `r_op ∈ {1,2,3,4}` and ALL clocks.
   - `mixed_isolated_col_false_of_prop_adj_row_block_A/B`: exact adjoint twin eliminating `g_{x,x} = α • V, g_{p₀,x} = β • V`.

5. **Section 5 (`StandaloneConsumerReturns`):**
   - 10 standalone `11/1000` consumer returns wired directly to `ctx_reached_comparison_matter_sign_all_bus`
     (ZERO `hBranch`, ZERO manual `(K, f, hCompare)` boilerplate where discharged natively).
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIHCompareAdjointClose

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
open HeadlineShadowGQuantumB2NativeR2IGGIWordExtractClose
open HeadlineShadowGQuantumB2NativeR2IGGIPreservingAndLowRankClose

open private matterBlock from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private inQuantumShadowKernel_swap_iff from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private localLiftA_mem_G_swap_iff localLiftB_mem_G_swap_iff from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIUniformExit
open private matterBlock_mul_eq from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIWordClosure

private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)

/-! ## Local Block & Trace Helpers -/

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
/-- Non-degeneracy of the Hilbert–Schmidt trace pairing on `CMatrix n n`:
if `(A * M).trace = 0` for every `M`, then `A = 0`. -/
private theorem eq_zero_of_trace_mul_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : CMatrix n n} (hTr : ∀ M : CMatrix n n, (A * M).trace = 0) : A = 0 := by
  ext i j
  have h := hTr (Matrix.single j i (1 : ℂ))
  have hEval : (A * Matrix.single j i (1 : ℂ)).trace = A i j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · simp
    · intro r _ hri; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hri]
    · simp
  rw [hEval] at h
  exact h

omit [Nonempty B] in
private theorem trace_mul_single_eq (M : BusMat B) (a b : Label B) :
    (M * Matrix.single a b (1 : ℂ)).trace = M b a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka; simp [Ne.symm hka]
    · simp
  · intro i _ hib; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hib]
  · simp

omit [Fintype B] [Nonempty B] in
private theorem matterBlock_outputOrderSign_eq (p q : Label B) :
    matterBlock (outputOrderSign (M := Label B) Prod.fst) p q =
      if p = q then (if p.1 = 0 then (1 : ℂ) else -1) • (1 : Matter) else 0 := by
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    ext r s
    by_cases hrs : r = s
    · subst hrs; simp [matterBlock, Matrix.submatrix_apply, outputOrderSign]
    · simp [matterBlock, Matrix.submatrix_apply, outputOrderSign, hrs]
  · simp only [hpq, ↓reduceIte]
    ext r s
    have hne : (r, p) ≠ (s, q) := fun h => hpq (congrArg Prod.snd h)
    simp [matterBlock, Matrix.submatrix_apply, outputOrderSign, Matrix.diagonal_apply_ne _ hne]

omit [Fintype B] [Nonempty B] in
private theorem matterBlock_kronecker_diag (A : Matter) (f : Label B → ℂ) (p q : Label B) :
    matterBlock (A ⊗ₖ Matrix.diagonal f) p q = if p = q then f p • A else 0 := by
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    ext r s; simp [matterBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, mul_comm]
  · simp only [hpq, ↓reduceIte]
    ext r s; simp [matterBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hpq]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem kronecker_one_one : ((1 : QMat) ⊗ₖ (1 : QMat) : Matter) = 1 := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha, hb]

end LocalHelpers

/-! ## Section 1: Universal `hCompare + hOpp` Eigen-Block Law & Forced `Ker_T` Probes (ALL `r_op ∈ {1,2,3,4}`, ALL `K`!) -/

section UniversalHCompareEigenBlockAndForcedKernel

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **UNIVERSAL `hCompare` EIGEN-BLOCK LAW (ALL `r_op ∈ {1,2,3,4}`, ALL `K` incl. Non-Scalar `K`, ALL Clocks, ZERO `word`!):**
Left-multiplying literal `hCompare : reachedOrderReflection ctx * (ω ⊗ 1) = (K * ω) ⊗ diag(f)` by `ctx.T`
yields for EVERY `p, a : Label B`:
`matterBlock ctx.T p a * (K * ctx.ω.matrix) = ((if p.1 = 0 then 1 else -1) * f a) • (matterBlock ctx.T p a * ctx.ω.matrix)`. -/
theorem hCompare_block_eigen_K_omega
    (ctx : QuantumContext B) (K : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (p a : Label B) :
    matterBlock ctx.T p a * (K * ctx.ω.matrix) =
      ((if p.1 = 0 then (1 : ℂ) else -1) * f a) • (matterBlock ctx.T p a * ctx.ω.matrix) := by
  have hTU := ctx.hG_unit ctx.T ctx.hT_mem
  have hMul : outputOrderSign (M := Label B) Prod.fst * ctx.T * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      ctx.T * ((K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) := by
    have hL := congrArg (fun M => ctx.T * M) hCompare
    dsimp only at hL
    have hSimp : ctx.T * (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) =
        outputOrderSign (M := Label B) Prod.fst * ctx.T * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) := by
      simp only [reachedOrderReflection, ← Matrix.mul_assoc]
      rw [hTU.2, Matrix.one_mul]
    rw [← hSimp]; exact hL
  have hBlk := congrArg (fun M => matterBlock M p a) hMul
  dsimp only at hBlk
  have hLHS : matterBlock (outputOrderSign (M := Label B) Prod.fst * ctx.T *
      (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) p a =
      (if p.1 = 0 then (1 : ℂ) else -1) • (matterBlock ctx.T p a * ctx.ω.matrix) := by
    rw [matterBlock_mul_eq, Finset.sum_eq_single a]
    · have hKa : matterBlock (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) a a = ctx.ω.matrix := by
        ext r s; simp [matterBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
      rw [hKa, matterBlock_mul_eq, Finset.sum_eq_single p]
      · rw [matterBlock_outputOrderSign_eq, if_pos rfl, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
      · intro q _ hqp; rw [matterBlock_outputOrderSign_eq, if_neg (Ne.symm hqp), Matrix.zero_mul]
      · simp
    · intro q _ hqa
      have hKq : matterBlock (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) q a = 0 := by
        ext r s; simp [matterBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hqa]
      rw [hKq, Matrix.mul_zero]
    · simp
  have hRHS : matterBlock (ctx.T * ((K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)) p a =
      f a • (matterBlock ctx.T p a * (K * ctx.ω.matrix)) := by
    rw [matterBlock_mul_eq, Finset.sum_eq_single a]
    · rw [matterBlock_kronecker_diag, if_pos rfl, Matrix.mul_smul]
    · intro q _ hqa; rw [matterBlock_kronecker_diag, if_neg hqa, Matrix.mul_zero]
    · simp
  rw [hLHS, hRHS] at hBlk
  have hfaSq : f a * f a = 1 := by rcases hf a with h | h <;> rw [h] <;> norm_num
  have hSc := congrArg (fun M => f a • M) hBlk.symm
  dsimp only at hSc
  rw [smul_smul, hfaSq, one_smul, smul_smul, mul_comm (f a)] at hSc
  exact hSc

/-- **UNIVERSAL `f a ≠ f b` EFFECT VANISHING (ALL `r_op ∈ {1,2,3,4}`, ALL `K`, ALL Clocks, ZERO `word`!):**
Whenever `f a ≠ f b`, `compressedEffect ctx.ω.matrix ctx.T p b a = 0` for EVERY `p : Label B`! -/
theorem hCompare_compressedEffect_zero_of_f_ne
    (ctx : QuantumContext B) (K : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    {a b : Label B} (hfab : f a ≠ f b) (p : Label B) :
    compressedEffect ctx.ω.matrix ctx.T p b a = 0 := by
  let sp : ℂ := if p.1 = 0 then (1 : ℂ) else -1
  have hEa := hCompare_block_eigen_K_omega ctx K f hf hCompare p a
  have hEb := hCompare_block_eigen_K_omega ctx K f hf hCompare p b
  have hfbStar : star (f b) = f b := by rcases hf b with h | h <;> rw [h] <;> simp
  have hspStar : star sp = sp := by
    dsimp only [sp]; split_ifs <;> simp
  have hEbDag : K * ctx.ω.matrix * (matterBlock ctx.T p b)ᴴ =
      (sp * f b) • (ctx.ω.matrix * (matterBlock ctx.T p b)ᴴ) := by
    have hD := congrArg Matrix.conjTranspose hEb
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hK.eq, ctx.ω.positive.1.eq,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, ctx.ω.positive.1.eq,
      star_mul', hfbStar, hspStar] at hD
    have hCw : ctx.ω.matrix * K = K * ctx.ω.matrix := hComm.symm.eq
    rw [hCw] at hD
    exact hD
  have hEq : (sp * f a) * compressedEffect ctx.ω.matrix ctx.T p b a =
      (sp * f b) * compressedEffect ctx.ω.matrix ctx.T p b a := by
    have hTrEq : compressedEffect ctx.ω.matrix ctx.T p b a =
        (matterBlock ctx.T p a * ctx.ω.matrix * (matterBlock ctx.T p b)ᴴ).trace := by
      rw [compressedEffect_entry_eq_trace_matterBlock, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc]
    rw [hTrEq]
    calc (sp * f a) * (matterBlock ctx.T p a * ctx.ω.matrix * (matterBlock ctx.T p b)ᴴ).trace
        = (((sp * f a) • (matterBlock ctx.T p a * ctx.ω.matrix)) * (matterBlock ctx.T p b)ᴴ).trace := by
            rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      _ = ((matterBlock ctx.T p a * (K * ctx.ω.matrix)) * (matterBlock ctx.T p b)ᴴ).trace := by
            rw [← hEa]
      _ = (matterBlock ctx.T p a * (K * ctx.ω.matrix * (matterBlock ctx.T p b)ᴴ)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (matterBlock ctx.T p a * ((sp * f b) • (ctx.ω.matrix * (matterBlock ctx.T p b)ᴴ))).trace := by
            rw [hEbDag]
      _ = (sp * f b) * (matterBlock ctx.T p a * ctx.ω.matrix * (matterBlock ctx.T p b)ᴴ).trace := by
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
  have hDiff : (sp * (f a - f b)) * compressedEffect ctx.ω.matrix ctx.T p b a = 0 := by
    linear_combination hEq
  have hspNe : sp ≠ 0 := by dsimp only [sp]; split_ifs <;> norm_num
  exact (mul_eq_zero.mp hDiff).resolve_left (mul_ne_zero hspNe (sub_ne_zero.mpr hfab))

/-- **UNIVERSAL `f a ≠ f b` KERNEL MEMBERSHIP (ZERO `H`, ZERO `hk`, ALL `r_op`, ALL `K`!):**
Whenever `f a ≠ f b`, `Matrix.single a b 1` lies unconditionally in `InQuantumShadowKernel ctx.ω.matrix ctx.T`! -/
theorem hCompare_single_mem_kernel_of_f_ne
    (ctx : QuantumContext B) (K : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    {a b : Label B} (hfab : f a ≠ f b) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single a b (1 : ℂ)) := by
  have hab : a ≠ b := fun h => hfab (congrArg f h)
  refine ⟨fun p => ?_, fun c => ?_⟩
  · rw [trace_mul_single_eq]
    exact hCompare_compressedEffect_zero_of_f_ne ctx K f hf hK hComm hCompare hfab p
  · rw [trace_orderProj_mul]
    refine Finset.sum_eq_zero fun s _ => ?_
    simp only [Matrix.single_apply]
    split_ifs with h
    · exact (hab (h.1.trans h.2.symm)).elim
    · rfl

/-- **UNIVERSAL `f a ≠ f b` MISSING-EDGE LAW (`H b a = 0`, ALL `r_op`, ALL `K`!):** -/
theorem hCompare_H_eq_zero_of_f_ne
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    {a b : Label B} (hfab : f a ≠ f b) :
    H b a = 0 := by
  have hMem := hCompare_single_mem_kernel_of_f_ne ctx K f hf hK hComm hCompare hfab
  have hTr := ((hk _).mp hMem).2
  rwa [trace_mul_single_eq] at hTr

/-- **AUTOMATIC `hOpp` SAME-BUS KERNEL PROBES (ZERO `H`, ZERO `hk`, ALL `r_op`, ALL `K`!):**
From `hOpp : ∀ b, f (0, b) = -f (1, b)`, for EVERY `b : B`, BOTH `E_{(0, b), (1, b)}` and
`E_{(1, b), (0, b)}` lie unconditionally in `InQuantumShadowKernel ctx.ω.matrix ctx.T`! -/
theorem hCompare_hOpp_same_bus_mem_kernel
    (ctx : QuantumContext B) (K : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (b : B) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single ((0 : Qubit), b) ((1 : Qubit), b) (1 : ℂ)) ∧
    InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single ((1 : Qubit), b) ((0 : Qubit), b) (1 : ℂ)) := by
  have hNe : f (0, b) ≠ f (1, b) := by
    rw [hOpp b]
    rcases hf (1, b) with h | h <;> rw [h] <;> norm_num
  exact ⟨hCompare_single_mem_kernel_of_f_ne ctx K f hf hK hComm hCompare hNe,
         hCompare_single_mem_kernel_of_f_ne ctx K f hf hK hComm hCompare hNe.symm⟩

/-- **AUTOMATIC `hOpp` SAME-BUS MISSING EDGES (`H (1, b) (0, b) = 0 ∧ H (0, b) (1, b) = 0`, ALL `r_op`, ALL `K`!):** -/
theorem hCompare_hOpp_same_bus_H_eq_zero
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (b : B) :
    H ((1 : Qubit), b) ((0 : Qubit), b) = 0 ∧ H ((0 : Qubit), b) ((1 : Qubit), b) = 0 := by
  have hMem := hCompare_hOpp_same_bus_mem_kernel ctx K f hf hOpp hK hComm hCompare b
  exact ⟨by simpa [trace_mul_single_eq] using ((hk _).mp hMem.1).2,
         by simpa [trace_mul_single_eq] using ((hk _).mp hMem.2).2⟩

/-- **EVERY `H`-EDGE MUST PRESERVE `f` (`H y x ≠ 0 → f x = f y`, ALL `r_op`, ALL `K`!):** -/
theorem hCompare_hOpp_edge_same_f
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    {x y : Label B} (hHyx : H y x ≠ 0) :
    f x = f y := by
  by_contra hNe
  exact hHyx (hCompare_H_eq_zero_of_f_ne ctx H hk K f hf hK hComm hCompare hNe)

/-- **UNCONDITIONAL `|B| = 1` (`Subsingleton B`) CLOSURE (ALL `r_op ∈ {1,2,3,4}`, ALL `K`, ALL Clocks, ALL Words!):**
On ANY 1-element auxiliary bus (`Subsingleton B`), NO cross-order edge `(x, y)` (`x.1 ≠ y.1, H y x ≠ 0`)
can exist under literal `hCompare + hOpp`! -/
theorem hCompare_hOpp_subsingleton_bus_false
    [Subsingleton B]
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    {x y : Label B} (hCross : x.1 ≠ y.1) (hHyx : H y x ≠ 0) :
    False := by
  rcases x with ⟨qx, bx⟩
  rcases y with ⟨qy, by_⟩
  have hSub : bx = by_ := Subsingleton.elim bx by_
  subst hSub
  have hSame := hCompare_hOpp_same_bus_H_eq_zero ctx H hk K f hf hOpp hK hComm hCompare bx
  fin_cases qx <;> fin_cases qy
  · exact hCross rfl
  · exact hHyx hSame.1
  · exact hHyx hSame.2
  · exact hCross rfl

/-- **SCALAR-`K` CROSS-ORDER ACTIVE COLUMN EXCLUSION (ALL `r_op ∈ {1,2,3,4}`, ALL Clocks, ZERO `ω`-Invertibility!):**
If `K * ω = c • ω` and ANY column `k` of `ctx.T` satisfies BOTH `T_{x, k} * ω ≠ 0` (`x.1 = 0`) and
`T_{y, k} * ω ≠ 0` (`y.1 = 1`), then **`False`**! (In particular, NO single-letter `T = localLift[AB] g`
with a cross-order mixed column such as `g_diff` or `g_sub2A(U0)` can satisfy literal `hCompare` with scalar `K`!) -/
theorem hCompare_scalarK_false_of_cross_order_col_active
    (ctx : QuantumContext B) (K : Matter) (c : ℂ) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hKsc : K * ctx.ω.matrix = c • ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    {k x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1)
    (hAx : matterBlock ctx.T x k * ctx.ω.matrix ≠ 0)
    (hAy : matterBlock ctx.T y k * ctx.ω.matrix ≠ 0) :
    False := by
  have hEx := hCompare_block_eigen_K_omega ctx K f hf hCompare x k
  have hEy := hCompare_block_eigen_K_omega ctx K f hf hCompare y k
  rw [hKsc, Matrix.mul_smul, hx, if_pos rfl, one_mul] at hEx
  rw [hKsc, Matrix.mul_smul, hy, if_neg one_ne_zero, neg_one_mul] at hEy
  have hSubX : (c - f k) • (matterBlock ctx.T x k * ctx.ω.matrix) = 0 := by
    rw [sub_smul, hEx, sub_self]
  have hSubY : (c - (-f k)) • (matterBlock ctx.T y k * ctx.ω.matrix) = 0 := by
    rw [sub_smul, hEy, sub_self]
  have hc1 : c = f k := sub_eq_zero.mp ((smul_eq_zero.mp hSubX).resolve_right hAx)
  have hc2 : c = -f k := sub_eq_zero.mp ((smul_eq_zero.mp hSubY).resolve_right hAy)
  have hfkEq : f k = -f k := hc1.symm.trans hc2
  rcases hf k with h | h <;> rw [h] at hfkEq <;> norm_num at hfkEq

end UniversalHCompareEigenBlockAndForcedKernel

/-! ## Section 2: Exact `4×4` Matrix Bus Partial-Trace Annihilator & Clocked Adjoint-Sector Commutant (ALL `r_op ∈ {1,2,3,4}`!) -/

section BusPartialTraceAndClockedAdjointSector

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- The exact `4×4` matter-space partial trace over the bus `Tr_Bus(W * (ω ⊗ X) * Wᴴ)`:
`busPartialTrace ω W X := ∑ p, ∑ r, ∑ s, X r s • (W_{p, r} * ω * W_{p, s}ᴴ)`. -/
def busPartialTrace (ω : Matter) (W : Gate B) (X : BusMat B) : Matter :=
  ∑ p : Label B, ∑ r : Label B, ∑ s : Label B,
    X r s • (matterBlock W p r * ω * (matterBlock W p s)ᴴ)

/-- **EXACT `4×4` MATRIX PARTIAL-TRACE ANNIHILATOR (`ctx.hAnn.1 ↔ Tr_Bus(W (ω ⊗ X) Wᴴ) = 0`, ALL `r_op`, ALL `K`!):**
For EVERY `W ∈ ctx.G` and EVERY `X ∈ Ker_T`, `busPartialTrace ctx.ω.matrix W X = 0` as a `4×4` matrix! -/
theorem ctx_hAnn_busPartialTrace_eq_zero
    (ctx : QuantumContext B) {W : Gate B} (hW : W ∈ ctx.G)
    {X : BusMat B} (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    busPartialTrace ctx.ω.matrix W X = 0 := by
  refine eq_zero_of_trace_mul_eq_zero fun M => ?_
  have hMem : operatorEffect W X (M ⊗ₖ (1 : BusMat B)) ∈ operatorKernelSpan ctx :=
    Submodule.subset_span ⟨(⟨W, hW⟩, ⟨X, hX⟩, M, 0), by simp⟩
  have hZero := ctx_operatorKernelSpan_trace_zero ctx hMem
  have hEq : (busPartialTrace ctx.ω.matrix W X * M).trace =
      (ctx.ω.matrix * operatorEffect W X (M ⊗ₖ (1 : BusMat B))).trace := by
    have hOp : operatorEffect W X (M ⊗ₖ (1 : BusMat B)) =
        ∑ r : Label B, ∑ s : Label B,
          X r s • ∑ p : Label B, (matterBlock W p s)ᴴ * M * matterBlock W p r := by
      simp only [operatorEffect]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      congr 1
      rw [matterBlock_mul_eq]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [matterBlock_mul_eq, Finset.sum_eq_single p]
      · have hMp : matterBlock (M ⊗ₖ (1 : BusMat B)) p p = M := by
          ext a b; simp [matterBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
        rw [hMp, matterBlock_conjTranspose_eq]
      · intro q _ hqp
        have hMq : matterBlock (M ⊗ₖ (1 : BusMat B)) q p = 0 := by
          ext a b; simp [matterBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hqp]
        rw [hMq, Matrix.mul_zero]
      · simp
    rw [hOp, busPartialTrace, Matrix.sum_mul, Matrix.trace_sum]
    simp_rw [Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul]
    rw [Matrix.mul_sum, Matrix.trace_sum]
    simp_rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.mul_sum, Matrix.trace_sum]
    -- Reorder sums `(p, r, s)` to `(r, s, p)` and apply trace cyclicity!
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    calc (matterBlock W p r * ctx.ω.matrix * (matterBlock W p s)ᴴ * M).trace
        = (matterBlock W p r * (ctx.ω.matrix * (matterBlock W p s)ᴴ * M)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((ctx.ω.matrix * (matterBlock W p s)ᴴ * M) * matterBlock W p r).trace :=
            Matrix.trace_mul_comm _ _
      _ = (ctx.ω.matrix * ((matterBlock W p s)ᴴ * M * matterBlock W p r)).trace := by
            simp only [Matrix.mul_assoc]
  rw [hEq]; exact hZero

/-- Exact single-unit specialization of `ctx_hAnn_busPartialTrace_eq_zero`:
for `W ∈ ctx.G` and `Matrix.single a b 1 ∈ Ker_T`,
`∑ p, matterBlock W p a * ctx.ω.matrix * (matterBlock W p b)ᴴ = 0`! -/
theorem ctx_hAnn_single_busPartialTrace_eq_zero
    (ctx : QuantumContext B) {W : Gate B} (hW : W ∈ ctx.G)
    {a b : Label B} (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single a b (1 : ℂ))) :
    ∑ p : Label B, matterBlock W p a * ctx.ω.matrix * (matterBlock W p b)ᴴ = 0 := by
  have h := ctx_hAnn_busPartialTrace_eq_zero ctx hW hX
  have hEval : busPartialTrace ctx.ω.matrix W (Matrix.single a b (1 : ℂ)) =
      ∑ p : Label B, matterBlock W p a * ctx.ω.matrix * (matterBlock W p b)ᴴ := by
    simp only [busPartialTrace]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro s _ hsb; simp [Ne.symm hsb]
      · simp
    · intro r _ hra
      exact Finset.sum_eq_zero fun s _ => by simp [Ne.symm hra]
    · simp
  rwa [hEval] at h

/-- Order-sector adjoint sum for rows `(p₀, p₁)` and order sector `c : Qubit`:
`adjSectorSum ctx p₀ p₁ c := ∑_{a.1 = c} (matterBlock ctx.T p₁ a)ᴴ * ctx.ω.matrix * matterBlock ctx.T p₀ a`. -/
def adjSectorSum (ctx : QuantumContext B) (p₀ p₁ : Label B) (c : Qubit) : Matter :=
  ∑ a ∈ Finset.univ.filter (fun a : Label B => a.1 = c),
    (matterBlock ctx.T p₁ a)ᴴ * ctx.ω.matrix * matterBlock ctx.T p₀ a

/-- **UNIVERSAL ADJOINT MATRIX ANNIHILATOR & CLOCK-COMMUTANT LAW (ALL `r_op ∈ {1,2,3,4}`, ALL `K`, ALL Clocks, ZERO `word`!):**
For ANY `p₀, p₁ : Label B` with `Matrix.single p₀ p₁ 1 ∈ Ker_T`, applying `ctx_hAnn_single_busPartialTrace_eq_zero`
to BOTH `W = ctx.Tᴴ` and `W = D * ctx.Tᴴ` proves:
1. `adjSectorSum ctx p₀ p₁ 0 + adjSectorSum ctx p₀ p₁ 1 = 0`,
2. `adjSectorSum ctx p₀ p₁ 0 * (relativeClockA ctx ⊗ₖ relativeClockB ctx) = (relativeClockA ctx ⊗ₖ relativeClockB ctx) * adjSectorSum ctx p₀ p₁ 0`,
3. `adjSectorSum ctx p₀ p₁ 1 * (relativeClockA ctx ⊗ₖ relativeClockB ctx) = (relativeClockA ctx ⊗ₖ relativeClockB ctx) * adjSectorSum ctx p₀ p₁ 1`! -/
theorem ctx_T_adj_sectorSum_eq_zero_and_clock_commutant
    (ctx : QuantumContext B) {p₀ p₁ : Label B}
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single p₁ p₀ (1 : ℂ))) :
    adjSectorSum ctx p₀ p₁ 0 + adjSectorSum ctx p₀ p₁ 1 = 0 ∧
    adjSectorSum ctx p₀ p₁ 0 * (relativeClockA ctx ⊗ₖ relativeClockB ctx) =
      (relativeClockA ctx ⊗ₖ relativeClockB ctx) * adjSectorSum ctx p₀ p₁ 0 ∧
    adjSectorSum ctx p₀ p₁ 1 * (relativeClockA ctx ⊗ₖ relativeClockB ctx) =
      (relativeClockA ctx ⊗ₖ relativeClockB ctx) * adjSectorSum ctx p₀ p₁ 1 := by
  have hTadj : ctx.Tᴴ ∈ ctx.G := ctx.hG_adj ctx.T ctx.hT_mem
  have hDisj : Disjoint (Finset.univ.filter (fun a : Label B => a.1 = 0))
      (Finset.univ.filter (fun a : Label B => a.1 = 1)) := by
    rw [Finset.disjoint_left]; intro a h0 h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    rw [h0] at h1; exact zero_ne_one h1
  have hCov : Finset.univ.filter (fun a : Label B => a.1 = 0) ∪
      Finset.univ.filter (fun a : Label B => a.1 = 1) = (Finset.univ : Finset (Label B)) := by
    ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases a with ⟨q, b⟩; fin_cases q <;> simp
  -- 1. From `W = ctx.Tᴴ`: `S_0 + S_1 = 0`!
  have hSum0 : adjSectorSum ctx p₀ p₁ 0 + adjSectorSum ctx p₀ p₁ 1 = 0 := by
    have h := ctx_hAnn_single_busPartialTrace_eq_zero ctx hTadj hX
    simp_rw [matterBlock_conjTranspose_eq, Matrix.conjTranspose_conjTranspose] at h
    unfold adjSectorSum
    rw [← Finset.sum_union hDisj, hCov]
    exact h
  -- 2. From `W = D * ctx.Tᴴ`: `L₀ S_0 L₀ᴴ + L₁ S_1 L₁ᴴ = 0`!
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
  have hDsum := ctx_hAnn_single_busPartialTrace_eq_zero ctx hW₂ hX
  rw [← hCov, Finset.sum_union hDisj] at hDsum
  let L0 : Matter := ctx.LA 0 ⊗ₖ ctx.LB 0
  let L1 : Matter := ctx.LA 1 ⊗ₖ ctx.LB 1
  have hPart0 : (∑ a ∈ Finset.univ.filter (fun a : Label B => a.1 = 0),
      matterBlock W₂ a p₁ * ctx.ω.matrix * (matterBlock W₂ a p₀)ᴴ) =
      L0 * adjSectorSum ctx p₀ p₁ 0 * L0ᴴ := by
    unfold adjSectorSum
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [hW₂blk a p₁, hW₂blk a p₀, ha, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [L0, Matrix.mul_assoc]
  have hPart1 : (∑ a ∈ Finset.univ.filter (fun a : Label B => a.1 = 1),
      matterBlock W₂ a p₁ * ctx.ω.matrix * (matterBlock W₂ a p₀)ᴴ) =
      L1 * adjSectorSum ctx p₀ p₁ 1 * L1ᴴ := by
    unfold adjSectorSum
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [hW₂blk a p₁, hW₂blk a p₀, ha, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [L1, Matrix.mul_assoc]
  rw [hPart0, hPart1] at hDsum
  -- Conjugate `L0 S_0 L0ᴴ + L1 S_1 L1ᴴ = 0` by `L1ᴴ` on left and `L1` on right: `C S_0 Cᴴ + S_1 = 0`!
  let C : Matter := relativeClockA ctx ⊗ₖ relativeClockB ctx
  have hL1l : L1ᴴ * L1 = 1 := by
    simp only [L1, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      (ctx.hLA_unit 1).1, (ctx.hLB_unit 1).1, kronecker_one_one]
  have hCeq : L1ᴴ * L0 = C := by
    simp only [L1, L0, C, relativeClockA, relativeClockB, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul]
  have hChEq : L0ᴴ * L1 = Cᴴ := by
    rw [← hCeq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hCl : Cᴴ * C = 1 := by
    have hL0l : L0ᴴ * L0 = 1 := by
      simp only [L0, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        (ctx.hLA_unit 0).1, (ctx.hLB_unit 0).1, kronecker_one_one]
    have hL1r : L1 * L1ᴴ = 1 := by
      simp only [L1, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        (ctx.hLA_unit 1).2, (ctx.hLB_unit 1).2, kronecker_one_one]
    rw [← hChEq, ← hCeq]
    calc L0ᴴ * L1 * (L1ᴴ * L0) = L0ᴴ * (L1 * L1ᴴ) * L0 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hL1r, Matrix.mul_one, hL0l]
  have hConj0 : C * adjSectorSum ctx p₀ p₁ 0 * Cᴴ + adjSectorSum ctx p₀ p₁ 1 = 0 := by
    have h := congrArg (fun M => L1ᴴ * M * L1) hDsum
    dsimp only at h
    rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul] at h
    have h1 : L1ᴴ * (L0 * adjSectorSum ctx p₀ p₁ 0 * L0ᴴ) * L1 = C * adjSectorSum ctx p₀ p₁ 0 * Cᴴ := by
      calc L1ᴴ * (L0 * adjSectorSum ctx p₀ p₁ 0 * L0ᴴ) * L1
          = (L1ᴴ * L0) * adjSectorSum ctx p₀ p₁ 0 * (L0ᴴ * L1) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hCeq, hChEq]
    have h2 : L1ᴴ * (L1 * adjSectorSum ctx p₀ p₁ 1 * L1ᴴ) * L1 = adjSectorSum ctx p₀ p₁ 1 := by
      calc L1ᴴ * (L1 * adjSectorSum ctx p₀ p₁ 1 * L1ᴴ) * L1
          = (L1ᴴ * L1) * adjSectorSum ctx p₀ p₁ 1 * (L1ᴴ * L1) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hL1l, Matrix.one_mul, Matrix.mul_one]
    rwa [h1, h2] at h
  have hS1eq : adjSectorSum ctx p₀ p₁ 1 = -adjSectorSum ctx p₀ p₁ 0 :=
    eq_neg_of_add_eq_zero_right hSum0
  have hComm0 : adjSectorSum ctx p₀ p₁ 0 * C = C * adjSectorSum ctx p₀ p₁ 0 := by
    rw [hS1eq, ← sub_eq_add_neg, sub_eq_zero] at hConj0
    calc adjSectorSum ctx p₀ p₁ 0 * C
        = (C * adjSectorSum ctx p₀ p₁ 0 * Cᴴ) * C := by rw [hConj0]
      _ = C * adjSectorSum ctx p₀ p₁ 0 * (Cᴴ * C) := by simp only [Matrix.mul_assoc]
      _ = C * adjSectorSum ctx p₀ p₁ 0 := by rw [hCl, Matrix.mul_one]
  have hComm1 : adjSectorSum ctx p₀ p₁ 1 * C = C * adjSectorSum ctx p₀ p₁ 1 := by
    rw [hS1eq, Matrix.neg_mul, Matrix.mul_neg, hComm0]
  exact ⟨hSum0, hComm0, hComm1⟩

/-- **UNIVERSAL BIPARTITE CROSS-ORDER `hCompare` + ADJOINT 3-WAY CLOSURE (DROPS Proportional-Active-Row Hypothesis across ALL `r_op ∈ {1,2,3,4}`, ALL `K`, ALL Clocks!):**
On ANY bipartite cross-order graph `H` (`∀ a b, a.1 = b.1 → H a b = 0`), if every forced same-order
active-row pair `(p₀, p₁)` violates EITHER:
1. adjoint population vanishing `∃ a, Tr(ω * T_{p₀,a} * T_{p₁,a}ᴴ) ≠ 0` (`W = Tᴴ`, `hAnn.2`), OR
2. adjoint `4×4` matrix vanishing `adjSectorSum ctx p₀ p₁ 0 + adjSectorSum ctx p₀ p₁ 1 ≠ 0` (`W = Tᴴ`, `hAnn.1`), OR
3. clocked adjoint-sector commutation `adjSectorSum ctx p₀ p₁ 0 * (C_A ⊗ C_B) ≠ (C_A ⊗ C_B) * adjSectorSum ctx p₀ p₁ 0` (`W = D * Tᴴ`, `hAnn.1`),
then **`False`**! -/
theorem bipartite_cross_order_false_of_hCompare_adj_pop_sum_or_clock_comm_ne_zero
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hBip : ∀ a b : Label B, a.1 = b.1 → H a b = 0)
    {x y : Label B} (hxy : x ≠ y) (hHyx : H y x ≠ 0)
    (hFail : ∀ p₀ p₁ : Label B, p₀ ≠ p₁ → p₀.1 = p₁.1 →
      compressedEffect ctx.ω.matrix ctx.T p₀ y x ≠ 0 →
      compressedEffect ctx.ω.matrix ctx.T p₁ y x ≠ 0 →
      (∃ a : Label B, (ctx.ω.matrix * (matterBlock ctx.T p₀ a * (matterBlock ctx.T p₁ a)ᴴ)).trace ≠ 0) ∨
      adjSectorSum ctx p₀ p₁ 0 + adjSectorSum ctx p₀ p₁ 1 ≠ 0 ∨
      adjSectorSum ctx p₀ p₁ 0 * (relativeClockA ctx ⊗ₖ relativeClockB ctx) ≠
        (relativeClockA ctx ⊗ₖ relativeClockB ctx) * adjSectorSum ctx p₀ p₁ 0) :
    False := by
  obtain ⟨p₀, p₁, hne, hord, hp0, hp1, _, _, _, _⟩ :=
    exists_sameOrder_pair_compressedEffect_ne_zero_of_hCompare ctx H hk K f hCompare hxy hHyx
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single p₁ p₀ (1 : ℂ)) :=
    (single_nonEdge_mem_kernel_and_sectorPure ctx H hk (Ne.symm hne) (hBip p₀ p₁ hord)).1
  have hAdj := ctx_T_adj_sectorSum_eq_zero_and_clock_commutant ctx hX
  rcases hFail p₀ p₁ hne hord hp0 hp1 with ⟨a, haNe⟩ | hSumNe | hCommNe
  · exact haNe ((ctx_T_adj_pop_and_matter_zero_of_missing_edge ctx H hk hne (hBip p₁ p₀ hord.symm)).1 a)
  · exact hSumNe hAdj.1
  · exact hCommNe hAdj.2.1

/-- **UNIVERSAL `T * T` SAME-BUS `hOpp` PARTIAL-TRACE ANNIHILATOR (ZERO `H`, ZERO `hk`, ZERO `hBip`, ALL `r_op`, ALL `K`!):**
Since `ctx.T * ctx.T ∈ ctx.G` and `E_{(0,b),(1,b)}, E_{(1,b),(0,b)} ∈ Ker_T` unconditionally from `hCompare + hOpp`:
for EVERY `b : B`, BOTH `(T * T)` same-bus `4×4` partial traces vanish identically! -/
theorem ctx_T_sq_same_bus_partialTrace_eq_zero
    (ctx : QuantumContext B) (K : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (b : B) :
    (∑ p : Label B, matterBlock (ctx.T * ctx.T) p ((1 : Qubit), b) * ctx.ω.matrix *
        (matterBlock (ctx.T * ctx.T) p ((0 : Qubit), b))ᴴ = 0) ∧
    (∑ p : Label B, matterBlock (ctx.T * ctx.T) p ((0 : Qubit), b) * ctx.ω.matrix *
        (matterBlock (ctx.T * ctx.T) p ((1 : Qubit), b))ᴴ = 0) := by
  have hT2 : ctx.T * ctx.T ∈ ctx.G := ctx.hG_mul ctx.T ctx.hT_mem ctx.T ctx.hT_mem
  have hKer := hCompare_hOpp_same_bus_mem_kernel ctx K f hf hOpp hK hComm hCompare b
  exact ⟨ctx_hAnn_single_busPartialTrace_eq_zero ctx hT2 hKer.2,
         ctx_hAnn_single_busPartialTrace_eq_zero ctx hT2 hKer.1⟩

/-- **DIRECT-`False` CONTRAPOSITIVE FOR `T * T` SAME-BUS `hOpp` ANNIHILATOR (CLOSES `R12_1D, R12_1E, R12_2B`!):** -/
theorem ctx_T_sq_same_bus_false_of_partialTrace_ne_zero
    (ctx : QuantumContext B) (K : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (b : B)
    (hNe : (∑ p : Label B, matterBlock (ctx.T * ctx.T) p ((1 : Qubit), b) * ctx.ω.matrix *
        (matterBlock (ctx.T * ctx.T) p ((0 : Qubit), b))ᴴ ≠ 0) ∨
      (∑ p : Label B, matterBlock (ctx.T * ctx.T) p ((0 : Qubit), b) * ctx.ω.matrix *
        (matterBlock (ctx.T * ctx.T) p ((1 : Qubit), b))ᴴ ≠ 0)) :
    False := by
  have hZ := ctx_T_sq_same_bus_partialTrace_eq_zero ctx K f hf hOpp hK hComm hCompare b
  rcases hNe with h1 | h2
  · exact h1 hZ.1
  · exact h2 hZ.2

/-- Forward order-sector skew partial-trace sum for `W = ctx.T` on `X_skew(H, x, y)`:
`fwdSkewSectorSum ctx H x y c := ∑_{p.1 = c} (H x y • (T_{p,x} ω T_{p,y}ᴴ) - H y x • (T_{p,y} ω T_{p,x}ᴴ))`. -/
def fwdSkewSectorSum (ctx : QuantumContext B) (H : BusMat B) (x y : Label B) (c : Qubit) : Matter :=
  ∑ p ∈ Finset.univ.filter (fun p : Label B => p.1 = c),
    (H x y • (matterBlock ctx.T p x * ctx.ω.matrix * (matterBlock ctx.T p y)ᴴ) -
     H y x • (matterBlock ctx.T p y * ctx.ω.matrix * (matterBlock ctx.T p x)ᴴ))

/-- **UNIVERSAL FORWARD SKEW-EDGE `4×4` MATRIX ANNIHILATOR & CLOCK COMMUTANT (ALL `r_op`, ALL `K`, ALL `H`!):**
Applying `ctx_hAnn_busPartialTrace_eq_zero` to `W = ctx.T` and `W = D * ctx.T` on `X_skew(H, x, y) ∈ Ker_T`
proves `fwdSkewSectorSum 0 + fwdSkewSectorSum 1 = 0` AND `[fwdSkewSectorSum c, C_A ⊗ C_B] = 0` (`c ∈ {0, 1}`)! -/
theorem ctx_T_fwdSkewSectorSum_eq_zero_and_clock_commutant
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {x y : Label B} (hxy : x ≠ y) :
    fwdSkewSectorSum ctx H x y 0 + fwdSkewSectorSum ctx H x y 1 = 0 ∧
    fwdSkewSectorSum ctx H x y 0 * (relativeClockA ctx ⊗ₖ relativeClockB ctx) =
      (relativeClockA ctx ⊗ₖ relativeClockB ctx) * fwdSkewSectorSum ctx H x y 0 ∧
    fwdSkewSectorSum ctx H x y 1 * (relativeClockA ctx ⊗ₖ relativeClockB ctx) =
      (relativeClockA ctx ⊗ₖ relativeClockB ctx) * fwdSkewSectorSum ctx H x y 1 := by
  have hX := skewEdge_mem_kernel ctx H hk hxy
  have hDisj : Disjoint (Finset.univ.filter (fun p : Label B => p.1 = 0))
      (Finset.univ.filter (fun p : Label B => p.1 = 1)) := by
    rw [Finset.disjoint_left]; intro p h0 h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    rw [h0] at h1; exact zero_ne_one h1
  have hCov : Finset.univ.filter (fun p : Label B => p.1 = 0) ∪
      Finset.univ.filter (fun p : Label B => p.1 = 1) = (Finset.univ : Finset (Label B)) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases p with ⟨q, b⟩; fin_cases q <;> simp
  have hSkewEval : ∀ W : Gate B,
      busPartialTrace ctx.ω.matrix W (skewEdgeProbe H x y) =
      ∑ p : Label B,
        (H x y • (matterBlock W p x * ctx.ω.matrix * (matterBlock W p y)ᴴ) -
         H y x • (matterBlock W p y * ctx.ω.matrix * (matterBlock W p x)ᴴ)) := by
    intro W
    simp only [busPartialTrace]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hSing : ∀ u v : Label B,
        (∑ r : Label B, ∑ s : Label B,
          Matrix.single u v (1 : ℂ) r s • (matterBlock W p r * ctx.ω.matrix * (matterBlock W p s)ᴴ)) =
        matterBlock W p u * ctx.ω.matrix * (matterBlock W p v)ᴴ := fun u v => by
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro s _ hsv; simp [Ne.symm hsv]
        · simp
      · intro r _ hru; exact Finset.sum_eq_zero fun s _ => by simp [Ne.symm hru]
      · simp
    simp only [skewEdgeProbe, Matrix.sub_apply, Matrix.smul_apply, sub_smul, smul_assoc,
      Finset.sum_sub_distrib]
    have hSub : (∑ r : Label B,
          (∑ s : Label B, H x y • Matrix.single x y (1 : ℂ) r s •
              (matterBlock W p r * ctx.ω.matrix * (matterBlock W p s)ᴴ)) -
           ∑ r : Label B,
          (∑ s : Label B, H y x • Matrix.single y x (1 : ℂ) r s •
              (matterBlock W p r * ctx.ω.matrix * (matterBlock W p s)ᴴ))) =
        H x y • (∑ r : Label B, ∑ s : Label B, Matrix.single x y (1 : ℂ) r s •
            (matterBlock W p r * ctx.ω.matrix * (matterBlock W p s)ᴴ)) -
        H y x • (∑ r : Label B, ∑ s : Label B, Matrix.single y x (1 : ℂ) r s •
            (matterBlock W p r * ctx.ω.matrix * (matterBlock W p s)ᴴ)) := by
      rw [Finset.smul_sum, Finset.smul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun r _ => by rw [Finset.smul_sum]
    rw [hSub, hSing x y, hSing y x]
  have hSum0 : fwdSkewSectorSum ctx H x y 0 + fwdSkewSectorSum ctx H x y 1 = 0 := by
    have h := ctx_hAnn_busPartialTrace_eq_zero ctx ctx.hT_mem hX
    rw [hSkewEval ctx.T] at h
    unfold fwdSkewSectorSum
    rw [← Finset.sum_union hDisj, hCov]
    exact h
  let D : Gate B := sharedTemporalOp ctx.LA ctx.LB
  let W₂ : Gate B := D * ctx.T
  have hW₂ : W₂ ∈ ctx.G := ctx.hG_mul D ctx.hD_mem ctx.T ctx.hT_mem
  have hW₂blk : ∀ p a : Label B,
      matterBlock W₂ p a = (ctx.LA p.1 ⊗ₖ ctx.LB p.1) * matterBlock ctx.T p a := by
    intro p a
    rw [matterBlock_mul_eq, Finset.sum_eq_single p]
    · rw [matterBlock_sharedTemporalOp_eq, if_pos rfl]
    · intro t _ htp; rw [matterBlock_sharedTemporalOp_eq, if_neg (Ne.symm htp), Matrix.zero_mul]
    · simp
  have hDsum := ctx_hAnn_busPartialTrace_eq_zero ctx hW₂ hX
  rw [hSkewEval W₂, ← hCov, Finset.sum_union hDisj] at hDsum
  let L0 : Matter := ctx.LA 0 ⊗ₖ ctx.LB 0
  let L1 : Matter := ctx.LA 1 ⊗ₖ ctx.LB 1
  have hPart0 : (∑ p ∈ Finset.univ.filter (fun p : Label B => p.1 = 0),
      (H x y • (matterBlock W₂ p x * ctx.ω.matrix * (matterBlock W₂ p y)ᴴ) -
       H y x • (matterBlock W₂ p y * ctx.ω.matrix * (matterBlock W₂ p x)ᴴ))) =
      L0 * fwdSkewSectorSum ctx H x y 0 * L0ᴴ := by
    unfold fwdSkewSectorSum
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hW₂blk p y, hW₂blk p x, hp, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [L0, Matrix.mul_assoc]
  have hPart1 : (∑ p ∈ Finset.univ.filter (fun p : Label B => p.1 = 1),
      (H x y • (matterBlock W₂ p x * ctx.ω.matrix * (matterBlock W₂ p y)ᴴ) -
       H y x • (matterBlock W₂ p y * ctx.ω.matrix * (matterBlock W₂ p x)ᴴ))) =
      L1 * fwdSkewSectorSum ctx H x y 1 * L1ᴴ := by
    unfold fwdSkewSectorSum
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hW₂blk p y, hW₂blk p x, hp, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [L1, Matrix.mul_assoc]
  rw [hPart0, hPart1] at hDsum
  let C : Matter := relativeClockA ctx ⊗ₖ relativeClockB ctx
  have hL1l : L1ᴴ * L1 = 1 := by
    simp only [L1, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      (ctx.hLA_unit 1).1, (ctx.hLB_unit 1).1, kronecker_one_one]
  have hCeq : L1ᴴ * L0 = C := by
    simp only [L1, L0, C, relativeClockA, relativeClockB, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul]
  have hChEq : L0ᴴ * L1 = Cᴴ := by
    rw [← hCeq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hCl : Cᴴ * C = 1 := by
    have hL0l : L0ᴴ * L0 = 1 := by
      simp only [L0, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        (ctx.hLA_unit 0).1, (ctx.hLB_unit 0).1, kronecker_one_one]
    have hL1r : L1 * L1ᴴ = 1 := by
      simp only [L1, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        (ctx.hLA_unit 1).2, (ctx.hLB_unit 1).2, kronecker_one_one]
    rw [← hChEq, ← hCeq]
    calc L0ᴴ * L1 * (L1ᴴ * L0) = L0ᴴ * (L1 * L1ᴴ) * L0 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hL1r, Matrix.mul_one, hL0l]
  have hConj0 : C * fwdSkewSectorSum ctx H x y 0 * Cᴴ + fwdSkewSectorSum ctx H x y 1 = 0 := by
    have h := congrArg (fun M => L1ᴴ * M * L1) hDsum
    dsimp only at h
    rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul] at h
    have h1 : L1ᴴ * (L0 * fwdSkewSectorSum ctx H x y 0 * L0ᴴ) * L1 = C * fwdSkewSectorSum ctx H x y 0 * Cᴴ := by
      calc L1ᴴ * (L0 * fwdSkewSectorSum ctx H x y 0 * L0ᴴ) * L1
          = (L1ᴴ * L0) * fwdSkewSectorSum ctx H x y 0 * (L0ᴴ * L1) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hCeq, hChEq]
    have h2 : L1ᴴ * (L1 * fwdSkewSectorSum ctx H x y 1 * L1ᴴ) * L1 = fwdSkewSectorSum ctx H x y 1 := by
      calc L1ᴴ * (L1 * fwdSkewSectorSum ctx H x y 1 * L1ᴴ) * L1
          = (L1ᴴ * L1) * fwdSkewSectorSum ctx H x y 1 * (L1ᴴ * L1) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hL1l, Matrix.one_mul, Matrix.mul_one]
    rwa [h1, h2] at h
  have hS1eq : fwdSkewSectorSum ctx H x y 1 = -fwdSkewSectorSum ctx H x y 0 :=
    eq_neg_of_add_eq_zero_right hSum0
  have hComm0 : fwdSkewSectorSum ctx H x y 0 * C = C * fwdSkewSectorSum ctx H x y 0 := by
    rw [hS1eq, ← sub_eq_add_neg, sub_eq_zero] at hConj0
    calc fwdSkewSectorSum ctx H x y 0 * C
        = (C * fwdSkewSectorSum ctx H x y 0 * Cᴴ) * C := by rw [hConj0]
      _ = C * fwdSkewSectorSum ctx H x y 0 * (Cᴴ * C) := by simp only [Matrix.mul_assoc]
      _ = C * fwdSkewSectorSum ctx H x y 0 := by rw [hCl, Matrix.mul_one]
  have hComm1 : fwdSkewSectorSum ctx H x y 1 * C = C * fwdSkewSectorSum ctx H x y 1 := by
    rw [hS1eq, Matrix.neg_mul, Matrix.mul_neg, hComm0]
  exact ⟨hSum0, hComm0, hComm1⟩

end BusPartialTraceAndClockedAdjointSector

/-! ## Section 3: Two-Bus (`B = Fin 2`) Single-Term Adjoint Collapse & Non-Proportional Unitary Exclusion -/

section TwoBusNonProportionalUnitaryCollapse

/-- **AUTOMATIC `B = Fin 2` UNIQUE SAME-`f` LABEL PER ORDER:**
On `B = Fin 2`, from `hf`, `hOpp`, and ANY cross-order edge `(x, y)` (`x.1 = 0, y.1 = 1, H y x ≠ 0`):
`x` is AUTOMATICALLY the unique order-`0` label with `f a = f x`, and `y` is AUTOMATICALLY the unique
order-`1` label with `f a = f y`! -/
theorem twoBus_unique_same_f_per_order
    (ctx : QuantumContext (Fin 2)) (H : BusMat (Fin 2))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label (Fin 2) → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : Fin 2, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin 2))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    {x y : Label (Fin 2)} (hx : x.1 = 0) (hy : y.1 = 1) (hHyx : H y x ≠ 0) :
    (∀ a : Label (Fin 2), a.1 = 0 → f a = f x → a = x) ∧
    (∀ a : Label (Fin 2), a.1 = 1 → f a = f y → a = y) := by
  have hfxEq : f x = f y := hCompare_hOpp_edge_same_f ctx H hk K f hf hK hComm hCompare hHyx
  rcases x with ⟨qx, bx⟩
  rcases y with ⟨qy, by_⟩
  dsimp only at hx hy
  subst hx; subst hy
  have hbxNe : bx ≠ by_ := by
    intro hEq; subst hEq
    have hNe : f (0, bx) ≠ f (1, bx) := by
      rw [hOpp bx]; rcases hf (1, bx) with h | h <;> rw [h] <;> norm_num
    exact hNe hfxEq
  constructor
  · intro ⟨qa, ba⟩ ha0 hfa
    dsimp only at ha0; subst ha0
    by_contra hne
    have hbaNe : ba ≠ bx := fun h => hne (by subst h; rfl)
    have hbaEq : ba = by_ := by fin_cases bx <;> fin_cases by_ <;> fin_cases ba <;> simp_all
    subst hbaEq
    rw [hOpp ba] at hfa
    rw [← hfxEq] at hfa
    rcases hf (0, bx) with h | h <;> rw [h] at hfa <;> norm_num at hfa
  · intro ⟨qa, ba⟩ ha1 hfa
    dsimp only at ha1; subst ha1
    by_contra hne
    have hbaNe : ba ≠ by_ := fun h => hne (by subst h; rfl)
    have hbaEq : ba = bx := by fin_cases bx <;> fin_cases by_ <;> fin_cases ba <;> simp_all
    subst hbaEq
    have hOpp' : f (1, ba) = -f (0, ba) := by rw [hOpp ba, neg_neg]
    rw [hOpp', hfxEq] at hfa
    rcases hf (1, by_) with h | h <;> rw [h] at hfa <;> norm_num at hfa

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **SINGLE-TERM ADJOINT ORDER-SECTOR COLLAPSE (ALL `r_op ∈ {1,2,3,4}`, ALL Clocks!):**
When `K * ω = c • ω` (`c ∈ {±1}`), `ω` is invertible (`ω * ωinv = 1`), `p₀, p₁` share order `s(p₀) = c * f x`,
and `x` (order 0) and `y` (order 1) are the unique columns of their orders with `f a = f x = f y`, then:
`adjSectorSum ctx p₀ p₁ 0 = (matterBlock ctx.T p₁ x)ᴴ * ctx.ω.matrix * matterBlock ctx.T p₀ x` AND
`adjSectorSum ctx p₀ p₁ 1 = (matterBlock ctx.T p₁ y)ᴴ * ctx.ω.matrix * matterBlock ctx.T p₀ y`! -/
theorem twoCol_scalarK_invertible_omega_adjSectorSum_eq_single
    (ctx : QuantumContext B) (K : Matter) (c : ℂ) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hKsc : K * ctx.ω.matrix = c • ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ωinv : Matter) (hωinv : ctx.ω.matrix * ωinv = 1)
    {x y : Label B} (hx : x.1 = 0) (hy : y.1 = 1) (hfxy : f x = f y)
    (hUniq0 : ∀ a : Label B, a.1 = 0 → f a = f x → a = x)
    (hUniq1 : ∀ a : Label B, a.1 = 1 → f a = f y → a = y)
    {p₀ p₁ : Label B} (hOrdEq : p₀.1 = p₁.1)
    (hSp : (if p₀.1 = 0 then (1 : ℂ) else -1) * f x = c) :
    adjSectorSum ctx p₀ p₁ 0 =
      (matterBlock ctx.T p₁ x)ᴴ * ctx.ω.matrix * matterBlock ctx.T p₀ x ∧
    adjSectorSum ctx p₀ p₁ 1 =
      (matterBlock ctx.T p₁ y)ᴴ * ctx.ω.matrix * matterBlock ctx.T p₀ y := by
  have hZeroOther : ∀ a : Label B, f a ≠ f x → matterBlock ctx.T p₀ a = 0 := by
    intro a hfaNe
    have hE := hCompare_block_eigen_K_omega ctx K f hf hCompare p₀ a
    rw [hKsc, Matrix.mul_smul] at hE
    have hDiff : (c - (if p₀.1 = 0 then (1 : ℂ) else -1) * f a) • (matterBlock ctx.T p₀ a * ctx.ω.matrix) = 0 := by
      rw [sub_smul, hE, sub_self]
    have hCoeffNe : c - (if p₀.1 = 0 then (1 : ℂ) else -1) * f a ≠ 0 := by
      rw [← hSp, ← mul_sub]
      refine mul_ne_zero ?_ (sub_ne_zero.mpr (Ne.symm hfaNe))
      split_ifs <;> norm_num
    have hProd0 : matterBlock ctx.T p₀ a * ctx.ω.matrix = 0 :=
      (smul_eq_zero.mp hDiff).resolve_left hCoeffNe
    calc matterBlock ctx.T p₀ a = (matterBlock ctx.T p₀ a * ctx.ω.matrix) * ωinv := by
            rw [Matrix.mul_assoc, hωinv, Matrix.mul_one]
      _ = 0 := by rw [hProd0, Matrix.zero_mul]
  let _ := hOrdEq
  constructor
  · unfold adjSectorSum
    rw [Finset.sum_eq_single x]
    · intro a ha hax
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have hfaNe : f a ≠ f x := fun h => hax (hUniq0 a ha h)
      rw [hZeroOther a hfaNe, Matrix.mul_zero]
    · intro hxNot; exact (hxNot (by simp [hx])).elim
  · unfold adjSectorSum
    rw [Finset.sum_eq_single y]
    · intro a ha hay
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have hfaNe : f a ≠ f x := fun h => hay (hUniq1 a ha (h.trans hfxy))
      rw [hZeroOther a hfaNe, Matrix.mul_zero]
    · intro hyNot; exact (hyNot (by simp [hy])).elim

/-- **`B = Fin 2` NON-PROPORTIONAL ACTIVE-ROW CLOSURE (SCALAR `K`, INVERTIBLE `ω`, ALL `r_op`, ALL Clocks!):**
On `B = Fin 2` with `K * ω = c • ω` and invertible `ω`, automatically extracts a forced same-order
active-row pair `(p₀, p₁)` whose single-term adjoint matrices `T_{p₁,x}ᴴ ω T_{p₀,x}` and `T_{p₁,y}ᴴ ω T_{p₀,y}`
MUST sum to `0` AND commute with `C_A ⊗ C_B`! Any mismatch or non-commutation immediately gives **`False`**! -/
theorem twoBus_scalarK_invertible_omega_false_of_nonprop_mismatch_or_noncomm
    (ctx : QuantumContext (Fin 2)) (H : BusMat (Fin 2))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (c : ℂ) (f : Label (Fin 2) → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : Fin 2, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hKsc : K * ctx.ω.matrix = c • ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin 2))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ωinv : Matter) (hωinv : ctx.ω.matrix * ωinv = 1)
    (hBip : ∀ a b : Label (Fin 2), a.1 = b.1 → H a b = 0)
    {x y : Label (Fin 2)} (hx : x.1 = 0) (hy : y.1 = 1) (hHyx : H y x ≠ 0)
    (hFail : ∀ p₀ p₁ : Label (Fin 2), p₀ ≠ p₁ → p₀.1 = p₁.1 →
      compressedEffect ctx.ω.matrix ctx.T p₀ y x ≠ 0 →
      compressedEffect ctx.ω.matrix ctx.T p₁ y x ≠ 0 →
      (matterBlock ctx.T p₁ x)ᴴ * ctx.ω.matrix * matterBlock ctx.T p₀ x +
        (matterBlock ctx.T p₁ y)ᴴ * ctx.ω.matrix * matterBlock ctx.T p₀ y ≠ 0 ∨
      ((matterBlock ctx.T p₁ x)ᴴ * ctx.ω.matrix * matterBlock ctx.T p₀ x) *
          (relativeClockA ctx ⊗ₖ relativeClockB ctx) ≠
        (relativeClockA ctx ⊗ₖ relativeClockB ctx) *
          ((matterBlock ctx.T p₁ x)ᴴ * ctx.ω.matrix * matterBlock ctx.T p₀ x)) :
    False := by
  have hxy : x ≠ y := fun h => by have := congrArg Prod.fst h; rw [hx, hy] at this; exact zero_ne_one this
  have hUniq := twoBus_unique_same_f_per_order ctx H hk K f hf hOpp hK hComm hCompare hx hy hHyx
  have hfxy : f x = f y := hCompare_hOpp_edge_same_f ctx H hk K f hf hK hComm hCompare hHyx
  obtain ⟨p₀, p₁, hne, hord, hp0, hp1, hT0x, _, _, _⟩ :=
    exists_sameOrder_pair_compressedEffect_ne_zero_of_hCompare ctx H hk K f hCompare hxy hHyx
  have hSp : (if p₀.1 = 0 then (1 : ℂ) else -1) * f x = c := by
    have hE := hCompare_block_eigen_K_omega ctx K f hf hCompare p₀ x
    rw [hKsc, Matrix.mul_smul] at hE
    have hSub : (c - (if p₀.1 = 0 then (1 : ℂ) else -1) * f x) • (matterBlock ctx.T p₀ x * ctx.ω.matrix) = 0 := by
      rw [sub_smul, hE, sub_self]
    have hProdNe : matterBlock ctx.T p₀ x * ctx.ω.matrix ≠ 0 := by
      intro h0; apply hT0x
      calc matterBlock ctx.T p₀ x = (matterBlock ctx.T p₀ x * ctx.ω.matrix) * ωinv := by
              rw [Matrix.mul_assoc, hωinv, Matrix.mul_one]
        _ = 0 := by rw [h0, Matrix.zero_mul]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hSub).resolve_right hProdNe)).symm
  have hSing := twoCol_scalarK_invertible_omega_adjSectorSum_eq_single ctx K c f hf hKsc hCompare
    ωinv hωinv hx hy hfxy hUniq.1 hUniq.2 hord hSp
  have hX := (single_nonEdge_mem_kernel_and_sectorPure ctx H hk (Ne.symm hne) (hBip p₀ p₁ hord)).1
  have hAdj := ctx_T_adj_sectorSum_eq_zero_and_clock_commutant ctx hX
  rw [hSing.1, hSing.2] at hAdj
  rcases hFail p₀ p₁ hne hord hp0 hp1 with hSumNe | hCommNe
  · exact hSumNe hAdj.1
  · exact hCommNe hAdj.2.1

end TwoBusNonProportionalUnitaryCollapse

/-! ## Section 4: Resonant Single-Edge Mixed-Col Proportional-Block Exclusion (`g_diff` & ALL `g_sub2A(U0)`, ALL `r_op`, ALL Clocks!) -/

section ResonantSingleEdgeProportionalBlockExclusion

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **ALL-RANK, ALL-CLOCK MIXED-ISOLATED-COLUMN PROPORTIONAL-BLOCK EXCLUSION (`A`, Kills `g_diff` & ALL `g_sub2A(U0)`!):**
For ANY `localLiftA g ∈ ctx.G` with a factored mixed-column block `g_{x, k₀} = u_x • U` (`Uᴴ * U = 1`, `u_x ≠ 0`),
NO column `r ≠ k₀` with `H r k₀ = 0` (including `r = x` and `r = y` on single-edge `H`!) can have a nonzero
proportional block `g_{x, r} = α • U` (`α ≠ 0`)! Holds for **ALL `r_op ∈ {1, 2, 3, 4}`**, **ALL clocks
(including resonant `C_A² = C_B² = -I`)**, and **ZERO opposite-site gate**! -/
theorem mixed_isolated_col_false_of_prop_row_block_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x k₀ r : Label B} (hrk : r ≠ k₀) (hHrk : H r k₀ = 0)
    (u : Label B → ℂ) (U : QMat) (hUl : Uᴴ * U = 1) (hux : u x ≠ 0)
    (hColX : siteBlock g x k₀ = u x • U)
    (α : ℂ) (hα : α ≠ 0) (hRowR : siteBlock g x r = α • U) :
    False := by
  have hX := (single_nonEdge_mem_kernel_and_sectorPure ctx H hk (Ne.symm hrk) hHrk).1
  have hPop := (ctx.hAnn _ hg _ hX).2 x
  have hTrEq : (compressedEffect ctx.ω.matrix (localLiftA g) x * Matrix.single k₀ r (1 : ℂ)).trace =
      compressedEffect ctx.ω.matrix (localLiftA g) x r k₀ := trace_mul_single_eq _ k₀ r
  rw [hTrEq, compressedEffect_entry_eq_trace_matterBlock] at hPop
  have hBlkL : ∀ p q : Label B, matterBlock (localLiftA g) p q = siteBlock g p q ⊗ₖ (1 : QMat) := by
    intro p q
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    by_cases hb : b1 = b2
    · subst hb; simp [matterBlock, localLiftA, agLayout, siteBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    · simp [matterBlock, localLiftA, agLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hb]
  rw [hBlkL x r, hBlkL x k₀, hRowR, hColX, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hUl, Matrix.smul_kronecker, kronecker_one_one, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_smul, ctx.ω.trace_one, smul_eq_mul, mul_one] at hPop
  exact mul_ne_zero (star_ne_zero.mpr hα) hux hPop

/-- **ALL-RANK, ALL-CLOCK MIXED-ISOLATED-COLUMN PROPORTIONAL-BLOCK EXCLUSION (`B`, Exact Site-B Mirror):** -/
theorem mixed_isolated_col_false_of_prop_row_block_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {x k₀ r : Label B} (hrk : r ≠ k₀) (hHrk : H r k₀ = 0)
    (u : Label B → ℂ) (U : QMat) (hUl : Uᴴ * U = 1) (hux : u x ≠ 0)
    (hColX : siteBlock g x k₀ = u x • U)
    (α : ℂ) (hα : α ≠ 0) (hRowR : siteBlock g x r = α • U) :
    False := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact mixed_isolated_col_false_of_prop_row_block_A ctx.swap H hkSw
    ((localLiftA_mem_G_swap_iff ctx g).mpr hg) hrk hHrk u U hUl hux hColX α hα hRowR

/-- **ALL-RANK, ALL-CLOCK ADJOINT ROW-BLOCK PROPORTIONALITY EXCLUSION (`A`):**
For ANY `localLiftA g ∈ ctx.G` and ANY `p₀ ≠ x` with `H x p₀ = 0`, NO unitary `V` (`V * Vᴴ = 1`)
with `α, β ≠ 0` can satisfy `g_{x, x} = α • V` and `g_{p₀, x} = β • V`! -/
theorem mixed_isolated_col_false_of_prop_adj_row_block_A
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G)
    {x p₀ : Label B} (hp0x : p₀ ≠ x) (hHxp0 : H x p₀ = 0)
    (V : QMat) (hVr : V * Vᴴ = 1) (α β : ℂ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hXX : siteBlock g x x = α • V) (hP0X : siteBlock g p₀ x = β • V) :
    False := by
  have hX := (single_nonEdge_mem_kernel_and_sectorPure ctx H hk hp0x hHxp0).1
  have hPop := (ctx.hAnn _ (ctx.hG_adj _ hg) _ hX).2 x
  have hTrEq : (compressedEffect ctx.ω.matrix (localLiftA g)ᴴ x * Matrix.single p₀ x (1 : ℂ)).trace =
      compressedEffect ctx.ω.matrix (localLiftA g)ᴴ x x p₀ := trace_mul_single_eq _ p₀ x
  rw [hTrEq, compressedEffect_entry_eq_trace_matterBlock, matterBlock_conjTranspose_eq,
    matterBlock_conjTranspose_eq, Matrix.conjTranspose_conjTranspose] at hPop
  have hBlkL : ∀ p q : Label B, matterBlock (localLiftA g) p q = siteBlock g p q ⊗ₖ (1 : QMat) := by
    intro p q
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    by_cases hb : b1 = b2
    · subst hb; simp [matterBlock, localLiftA, agLayout, siteBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    · simp [matterBlock, localLiftA, agLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hb]
  rw [hBlkL x x, hBlkL p₀ x, hXX, hP0X, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hVr, Matrix.smul_kronecker, kronecker_one_one, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_smul, ctx.ω.trace_one, smul_eq_mul, mul_one] at hPop
  exact mul_ne_zero hα (star_ne_zero.mpr hβ) hPop

/-- **ALL-RANK, ALL-CLOCK ADJOINT ROW-BLOCK PROPORTIONALITY EXCLUSION (`B`, Exact Site-B Mirror):** -/
theorem mixed_isolated_col_false_of_prop_adj_row_block_B
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate B} (hg : localLiftB g ∈ ctx.G)
    {x p₀ : Label B} (hp0x : p₀ ≠ x) (hHxp0 : H x p₀ = 0)
    (V : QMat) (hVr : V * Vᴴ = 1) (α β : ℂ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hXX : siteBlock g x x = α • V) (hP0X : siteBlock g p₀ x = β • V) :
    False := by
  have hkSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  exact mixed_isolated_col_false_of_prop_adj_row_block_A ctx.swap H hkSw
    ((localLiftA_mem_G_swap_iff ctx g).mpr hg) hp0x hHxp0 V hVr α β hα hβ hXX hP0X

end ResonantSingleEdgeProportionalBlockExclusion

/-! ## Section 5: Standalone Chart-Level `11/1000` Consumer Returns (Wired Directly to `ctx_reached_comparison_matter_sign_all_bus`, ZERO `hBranch`!) -/

section StandaloneConsumerReturns

/-- **STANDALONE CONSUMER RETURN (UNCONDITIONAL `|B| = 1` CLOSURE → `11/1000`, ALL `r_op`, ALL `K`, ALL Clocks, ALL Words!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_subsingleton_bus
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)] [Subsingleton (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {x y : Label (Fin rest)} (hCross : x.1 ≠ y.1) (hHyx : H y x ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨K, f, hf, hOpp, hK, hComm, _, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  exact (hCompare_hOpp_subsingleton_bus_false ctx H hk K f hf hOpp hK hComm hCompare hCross hHyx).elim

/-- **STANDALONE CONSUMER RETURN (Universal Bipartite Cross-Order 3-Way Adjoint Closure → `11/1000`, DROPS Proportional-Active-Row Hypothesis across ALL `r_op ∈ {1,2,3,4}`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_bipartite_adj_pop_sum_or_clock_comm_ne_zero
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hBip : ∀ a b : Label (Fin rest), a.1 = b.1 → H a b = 0)
    {x y : Label (Fin rest)} (hxy : x ≠ y) (hHyx : H y x ≠ 0)
    (hFail : ∀ p₀ p₁ : Label (Fin rest), p₀ ≠ p₁ → p₀.1 = p₁.1 →
      compressedEffect ctx.ω.matrix ctx.T p₀ y x ≠ 0 →
      compressedEffect ctx.ω.matrix ctx.T p₁ y x ≠ 0 →
      (∃ a : Label (Fin rest), (ctx.ω.matrix * (matterBlock ctx.T p₀ a * (matterBlock ctx.T p₁ a)ᴴ)).trace ≠ 0) ∨
      adjSectorSum ctx p₀ p₁ 0 + adjSectorSum ctx p₀ p₁ 1 ≠ 0 ∨
      adjSectorSum ctx p₀ p₁ 0 * (relativeClockA ctx ⊗ₖ relativeClockB ctx) ≠
        (relativeClockA ctx ⊗ₖ relativeClockB ctx) * adjSectorSum ctx p₀ p₁ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨K, f, _, _, _, _, _, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  exact (bipartite_cross_order_false_of_hCompare_adj_pop_sum_or_clock_comm_ne_zero
    ctx H hk K f hCompare hBip hxy hHyx hFail).elim

/-- **STANDALONE CONSUMER RETURN (Universal `T * T` Same-Bus `hOpp` Partial-Trace Closure → `11/1000`, ZERO `H`, ZERO `hk`, ZERO `hBip`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_T_sq_same_bus_partialTrace_ne_zero
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (b : Fin rest)
    (hNe : (∑ p : Label (Fin rest), matterBlock (ctx.T * ctx.T) p ((1 : Qubit), b) * ctx.ω.matrix *
        (matterBlock (ctx.T * ctx.T) p ((0 : Qubit), b))ᴴ ≠ 0) ∨
      (∑ p : Label (Fin rest), matterBlock (ctx.T * ctx.T) p ((0 : Qubit), b) * ctx.ω.matrix *
        (matterBlock (ctx.T * ctx.T) p ((1 : Qubit), b))ᴴ ≠ 0)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨K, f, hf, hOpp, hK, hComm, _, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  exact (ctx_T_sq_same_bus_false_of_partialTrace_ne_zero ctx K f hf hOpp hK hComm hCompare b hNe).elim

/-- **STANDALONE CONSUMER RETURN (Forward `X_skew` `4×4` Matrix Annihilator & Clock Commutant → `11/1000`, ALL `r_op`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_fwd_skew_sum_or_clock_comm_ne_zero
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {x y : Label (Fin rest)} (hxy : x ≠ y)
    (hFail : fwdSkewSectorSum ctx H x y 0 + fwdSkewSectorSum ctx H x y 1 ≠ 0 ∨
      fwdSkewSectorSum ctx H x y 0 * (relativeClockA ctx ⊗ₖ relativeClockB ctx) ≠
        (relativeClockA ctx ⊗ₖ relativeClockB ctx) * fwdSkewSectorSum ctx H x y 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have h := ctx_T_fwdSkewSectorSum_eq_zero_and_clock_commutant ctx H hk hxy
  rcases hFail with h1 | h2
  · exact (h1 h.1).elim
  · exact (h2 h.2.1).elim

/-- **STANDALONE CONSUMER RETURN (Scalar-`K` Cross-Order Active Column Exclusion → `11/1000`, ALL `r_op`, ALL Clocks!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_scalarK_cross_order_col_active
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (K : Matter) (c : ℂ) (f : Label (Fin rest) → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hKsc : K * ctx.ω.matrix = c • ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    {k x y : Label (Fin rest)} (hx : x.1 = 0) (hy : y.1 = 1)
    (hAx : matterBlock ctx.T x k * ctx.ω.matrix ≠ 0)
    (hAy : matterBlock ctx.T y k * ctx.ω.matrix ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (hCompare_scalarK_false_of_cross_order_col_active ctx K c f hf hKsc hCompare hx hy hAx hAy).elim

/-- **STANDALONE CONSUMER RETURN (`B = Fin 2` Scalar-`K` Single-Term Non-Proportional Closure → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_twoBus_scalarK_nonprop_mismatch_or_noncomm
    (m : ConcreteSemantics.Model)
    (ctx : QuantumContext (Fin 2)) (H : BusMat (Fin 2))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (c : ℂ) (f : Label (Fin 2) → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : Fin 2, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hKsc : K * ctx.ω.matrix = c • ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin 2))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ωinv : Matter) (hωinv : ctx.ω.matrix * ωinv = 1)
    (hBip : ∀ a b : Label (Fin 2), a.1 = b.1 → H a b = 0)
    {x y : Label (Fin 2)} (hx : x.1 = 0) (hy : y.1 = 1) (hHyx : H y x ≠ 0)
    (hFail : ∀ p₀ p₁ : Label (Fin 2), p₀ ≠ p₁ → p₀.1 = p₁.1 →
      compressedEffect ctx.ω.matrix ctx.T p₀ y x ≠ 0 →
      compressedEffect ctx.ω.matrix ctx.T p₁ y x ≠ 0 →
      (matterBlock ctx.T p₁ x)ᴴ * ctx.ω.matrix * matterBlock ctx.T p₀ x +
        (matterBlock ctx.T p₁ y)ᴴ * ctx.ω.matrix * matterBlock ctx.T p₀ y ≠ 0 ∨
      ((matterBlock ctx.T p₁ x)ᴴ * ctx.ω.matrix * matterBlock ctx.T p₀ x) *
          (relativeClockA ctx ⊗ₖ relativeClockB ctx) ≠
        (relativeClockA ctx ⊗ₖ relativeClockB ctx) *
          ((matterBlock ctx.T p₁ x)ᴴ * ctx.ω.matrix * matterBlock ctx.T p₀ x)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (twoBus_scalarK_invertible_omega_false_of_nonprop_mismatch_or_noncomm ctx H hk K c f hf hOpp
    hK hComm hKsc hCompare ωinv hωinv hBip hx hy hHyx hFail).elim

/-- **STANDALONE CONSUMER RETURN (Mixed-Col Proportional-Block Exclusion A → `11/1000`, Kills `g_diff` & ALL `g_sub2A(U0)`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_mixed_col_prop_block_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate (Fin rest)} (hg : localLiftA g ∈ ctx.G)
    {x k₀ r : Label (Fin rest)} (hrk : r ≠ k₀) (hHrk : H r k₀ = 0)
    (u : Label (Fin rest) → ℂ) (U : QMat) (hUl : Uᴴ * U = 1) (hux : u x ≠ 0)
    (hColX : siteBlock g x k₀ = u x • U)
    (α : ℂ) (hα : α ≠ 0) (hRowR : siteBlock g x r = α • U) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (mixed_isolated_col_false_of_prop_row_block_A ctx H hk hg hrk hHrk u U hUl hux hColX α hα hRowR).elim

/-- **STANDALONE CONSUMER RETURN (Mixed-Col Proportional-Block Exclusion B → `11/1000`, Kills `g_diff` & ALL `g_sub2A(U0)`!):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_mixed_col_prop_block_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate (Fin rest)} (hg : localLiftB g ∈ ctx.G)
    {x k₀ r : Label (Fin rest)} (hrk : r ≠ k₀) (hHrk : H r k₀ = 0)
    (u : Label (Fin rest) → ℂ) (U : QMat) (hUl : Uᴴ * U = 1) (hux : u x ≠ 0)
    (hColX : siteBlock g x k₀ = u x • U)
    (α : ℂ) (hα : α ≠ 0) (hRowR : siteBlock g x r = α • U) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (mixed_isolated_col_false_of_prop_row_block_B ctx H hk hg hrk hHrk u U hUl hux hColX α hα hRowR).elim

/-- **STANDALONE CONSUMER RETURN (Mixed-Col Adjoint Row-Block Proportionality Exclusion A → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_mixed_col_prop_adj_row_block_A
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate (Fin rest)} (hg : localLiftA g ∈ ctx.G)
    {x p₀ : Label (Fin rest)} (hp0x : p₀ ≠ x) (hHxp0 : H x p₀ = 0)
    (V : QMat) (hVr : V * Vᴴ = 1) (α β : ℂ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hXX : siteBlock g x x = α • V) (hP0X : siteBlock g p₀ x = β • V) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (mixed_isolated_col_false_of_prop_adj_row_block_A ctx H hk hg hp0x hHxp0 V hVr α β hα hβ hXX hP0X).elim

/-- **STANDALONE CONSUMER RETURN (Mixed-Col Adjoint Row-Block Proportionality Exclusion B → `11/1000`):** -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_mixed_col_prop_adj_row_block_B
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {g : SiteGate (Fin rest)} (hg : localLiftB g ∈ ctx.G)
    {x p₀ : Label (Fin rest)} (hp0x : p₀ ≠ x) (hHxp0 : H x p₀ = 0)
    (V : QMat) (hVr : V * Vᴴ = 1) (α β : ℂ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hXX : siteBlock g x x = α • V) (hP0X : siteBlock g p₀ x = β • V) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (mixed_isolated_col_false_of_prop_adj_row_block_B ctx H hk hg hp0x hHxp0 V hVr α β hα hβ hXX hP0X).elim

end StandaloneConsumerReturns

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIHCompareAdjointClose
