import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGISignedClockCapture

/-! # Universal 2-Site `D^n * W - W` Signed Clock-Orbit Capture, `PosDef`/Burnside Exits & Reached-Comparison Opposite-Sign Bridge for `V2.V.ROWS.Q.2.IGGI_A`

**Wave:** `WAVE-20261201G-IGGI-A-UNIFORM-HBRANCH-NEON` (Round 2)
**Leaf:** `V2.V.ROWS.Q.2.IGGI_A` (`w = 8.0`)
**Route:** `ROUTE-IGGI-A-SIGNED-CLOCK-CAPTURE`

## Architecture & Scope (100% Pure `{wordLetters, D, 1, mul, adj}` — ZERO Standalone `D_A` / `D_B`!)

1. **Section 1 — Universal `PosDef`, Population-Effect, and Burnside Non-Commuting Pair Exits:**
   - `ctx_false_of_posDef_in_operatorKernelSpan`: ANY positive-definite matrix `A : Matter` in
     `operatorKernelSpan ctx` contradicts `ctx_operatorKernelSpan_trace_zero` for EVERY density
     `ctx.ω` (faithful OR singular!).
   - `popEffect W X r` (`∑ i j, X i j • (matterBlock W r j)ᴴ * matterBlock W r i`),
     `popEffect_mem_operatorKernelSpan`, and `ctx_false_of_missing_edge_block_proportional_unit`
     (directly closing depth-1 silent resonant `AdvF_fixed_f` via `W = ctx.T ^ 2`, where a SINGLE
     missing-edge block `(T²_{r, j})ᴴ * T²_{r, i} = (36/125) • 1` is `PosDef`!).
   - `ctx_false_of_noncommuting_commutators_in_operatorKernelSpan_A/B`: if `im(ad_{K₁ ⊗ 1})` and
     `im(ad_{K₂ ⊗ 1})` lie in `operatorKernelSpan ctx` with `K₁ * K₂ ≠ K₂ * K₁` (or Site-B mirror),
     then `False` via qubit Burnside (`ctx_false_of_noncommuting_commutant_pair_A/B`).

2. **Section 2 — Universal 2-Site `D^n * W - W` Full-Matter Order-Split Kraus Law:**
   - `sharedTemporalOp_pow_mem_G` (`D^n ∈ ctx.G`) and `word_pow_mem_G` (`W^n ∈ ctx.G`) directly
     from `ctx.hD_mem`, `ctx.hG_one`, `ctx.hG_mul` (ZERO standalone `D_A` or `D_B`!).
   - `fullOrderKrausMap W X c : Matter →ₗ[ℂ] Matter` and `fullClockTwistPowMap ctx n : Matter →ₗ[ℂ] Matter`.
   - `fullOrderKrausMap_zero_clockTwistPow_mem_operatorKernelSpan`: for EVERY admitted word
     `W ∈ ctx.G` (1-site OR arbitrary 2-site interleaved `B-A-B` words!), EVERY `n : ℕ`, EVERY
     `X ∈ ker_T`, and EVERY `N : Matter`:
     1. `fullOrderKrausMap W X 0 N + fullOrderKrausMap W X 1 N ∈ operatorKernelSpan ctx`,
     2. `fullOrderKrausMap W X 0 (fullClockTwistPowMap ctx n N) ∈ operatorKernelSpan ctx`.
   - `ctx_false_of_two_site_signed_clock_orbit_capture`: returns `False` from any finite family of
     admitted 2-site words, temporal powers `n`, and kernel probes hitting a `PosDef` matrix,
     4-dim eigenbasis slice, Burnside pair, or marked-edge populations.

3. **Section 3 — Unconditional Resonant/General Clock-Commutant Slice Law & `gᴴ` Companion:**
   - `orderKrausMap_zero_commutant_mem_operatorKernelSpan`: proves unconditionally for EVERY clock
     (even involutive resonant `ζ_A = ζ_B = -1` and commuting arms!) and EVERY `Z : QMat` commuting
     with `relativeClockA ctx` (in particular `Z = 1` and `Z = relativeClockA ctx`) that
     `orderKrausMap g X 0 Z ⊗ₖ eigenUnit U 1 0 ∈ operatorKernelSpan ctx`, plus Site-A mirror and
     `localLiftA gᴴ` companion (`D * g` alongside `D * gᴴ`).

4. **Section 4 — Reached-Comparison Opposite-Sign Bus-Size & Order-Projected Orthogonality Bridge (`S6`):**
   - `ctx_reached_comparison_order_offdiag_mul_omega_zero`: for EVERY `i ≠ j` and `c ∈ {0, 1}`,
     `(∑ p, if p.1 = c then (matterBlock ctx.T p j)ᴴ * matterBlock ctx.T p i else 0) * ctx.ω.matrix = 0`.
   - `ctx_strict_b2_cross_edge_bus_ne`: proves unconditionally on EVERY extracted `.quantum`
     strict-B2 cross-order `IGGI_A` model (`H x y ≠ 0`, `x.1 = 0`, `y.1 = 1`) that `x.2 ≠ y.2`,
     `2 ≤ rest` (unconditionally eliminating `rest = 1`!), and `(K * ctx.ω.matrix).trace ≠ 0`.

5. **Section 5 — Unified Round-2 Core Export & Consumer Returns into Module #133 (`11/1000`):**
   - `HasUniformSignedOrbitCaptureOrMarkedEdge` strictly extends Module #151's
     `HasSignedClockCaptureOrMarkedEdge`, returning `False` via
     `iggi_cross_signed_clock_uniform_capture` and discharging
     `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` through Module #133
     while keeping the remaining arbitrary-word uniform covering obligation explicitly visible.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGISignedClockUniform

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

open private matterBlock temporal_pow_block from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private inQuantumShadowKernel_swap_iff from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close

private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)

/-! ## Section 1: Universal `PosDef`, Population-Effect, and Burnside Non-Commuting Pair Exits -/

section PosDefPopAndBurnsideExits

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **UNIVERSAL `PosDef` EXCLUSION (`ctx_false_of_posDef_in_operatorKernelSpan`):**
If ANY positive-definite `A : Matter` lies in `operatorKernelSpan ctx`, then **`False`** for
EVERY density matrix `ctx.ω` (faithful OR singular, arbitrary finite nonempty bus `B`)!
Strictly generalizes `ctx_operatorKernelSpan_excludes_one`. -/
theorem ctx_false_of_posDef_in_operatorKernelSpan (ctx : QuantumContext B)
    (A : Matter) (hPos : A.PosDef) (hMem : A ∈ operatorKernelSpan ctx) :
    False := by
  have hTr0 : (ctx.ω.matrix * A).trace = 0 := ctx_operatorKernelSpan_trace_zero ctx hMem
  have hωH : ctx.ω.matrix.IsHermitian := ctx.ω.positive.isHermitian
  let U : Matter := (hωH.eigenvectorUnitary : Matter)
  have hUl : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hωH.eigenvectorUnitary.2)
  have hUr : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hωH.eigenvectorUnitary.2)
  have hSpec : ctx.ω.matrix = U * Matrix.diagonal (fun i : Path => (hωH.eigenvalues i : ℂ)) * Uᴴ := by
    have h := hωH.spectral_theorem
    simpa [U, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using h
  have hTrEq : (ctx.ω.matrix * A).trace =
      ∑ i : Path, (hωH.eigenvalues i : ℂ) * (Uᴴ * A * U) i i := by
    calc (ctx.ω.matrix * A).trace
        = (U * Matrix.diagonal (fun i : Path => (hωH.eigenvalues i : ℂ)) * Uᴴ * A).trace := by
            conv_lhs => rw [hSpec]
      _ = (U * (Matrix.diagonal (fun i : Path => (hωH.eigenvalues i : ℂ)) * Uᴴ * A)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((Matrix.diagonal (fun i : Path => (hωH.eigenvalues i : ℂ)) * Uᴴ * A) * U).trace :=
            Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal (fun i : Path => (hωH.eigenvalues i : ℂ)) * (Uᴴ * A * U)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ∑ i : Path, (hωH.eigenvalues i : ℂ) * (Uᴴ * A * U) i i := by
            simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  have hReEq : ((ctx.ω.matrix * A).trace).re =
      ∑ i : Path, hωH.eigenvalues i * ((Uᴴ * A * U) i i).re := by
    rw [hTrEq, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.mul_re]
  have hDiagPos : ∀ i : Path, 0 < ((Uᴴ * A * U) i i).re := by
    intro i
    let v : Path → ℂ := fun j => U j i
    have hvNe : v ≠ 0 := by
      intro hv0
      have h1 : (Uᴴ * U) i i = 1 := by rw [hUl]; simp
      have h2 : (Uᴴ * U) i i = 0 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        exact Finset.sum_eq_zero fun j _ => by
          have hj : U j i = 0 := congrFun hv0 j
          simp [hj]
      exact one_ne_zero (h1.symm.trans h2)
    have hQuadEq : (Uᴴ * A * U) i i = star v ⬝ᵥ A.mulVec v := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
        Pi.star_apply, v, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hQuadEq]
    exact hPos.re_dotProduct_pos hvNe
  have hEigNonneg : ∀ i : Path, 0 ≤ hωH.eigenvalues i := fun i =>
    ctx.ω.positive.eigenvalues_nonneg i
  have hSumEig : ∑ i : Path, hωH.eigenvalues i = 1 := by
    have hTr1 : ctx.ω.matrix.trace = 1 := ctx.ω.trace_one
    have hTrDiag : ctx.ω.matrix.trace = ∑ i : Path, (hωH.eigenvalues i : ℂ) := by
      calc ctx.ω.matrix.trace
          = (U * Matrix.diagonal (fun i : Path => (hωH.eigenvalues i : ℂ)) * Uᴴ).trace := by
              conv_lhs => rw [hSpec]
        _ = (U * (Matrix.diagonal (fun i : Path => (hωH.eigenvalues i : ℂ)) * Uᴴ)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i : Path => (hωH.eigenvalues i : ℂ)) * Uᴴ * U).trace :=
              Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal (fun i : Path => (hωH.eigenvalues i : ℂ)) * (Uᴴ * U)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i : Path => (hωH.eigenvalues i : ℂ))).trace := by
              rw [hUl, Matrix.mul_one]
        _ = ∑ i : Path, (hωH.eigenvalues i : ℂ) := by simp [Matrix.trace]
    have hRe := congrArg Complex.re (hTrDiag.symm.trans hTr1)
    simpa [Complex.re_sum] using hRe
  have hExPos : ∃ i₀ : Path, 0 < hωH.eigenvalues i₀ := by
    by_contra hAllLe
    push_neg at hAllLe
    have hAll0 : ∀ i : Path, hωH.eigenvalues i = 0 := fun i =>
      le_antisymm (hAllLe i) (hEigNonneg i)
    have hSum0 : ∑ i : Path, hωH.eigenvalues i = 0 :=
      Finset.sum_eq_zero fun i _ => hAll0 i
    linarith
  obtain ⟨i₀, hi₀⟩ := hExPos
  have hTermNonneg : ∀ i : Path, 0 ≤ hωH.eigenvalues i * ((Uᴴ * A * U) i i).re := fun i =>
    mul_nonneg (hEigNonneg i) (le_of_lt (hDiagPos i))
  have hTermPos : 0 < hωH.eigenvalues i₀ * ((Uᴴ * A * U) i₀ i₀).re :=
    mul_pos hi₀ (hDiagPos i₀)
  have hSumPos : 0 < ∑ i : Path, hωH.eigenvalues i * ((Uᴴ * A * U) i i).re :=
    Finset.sum_pos' (fun i _ => hTermNonneg i) ⟨i₀, Finset.mem_univ i₀, hTermPos⟩
  have hRe0 : ((ctx.ω.matrix * A).trace).re = 0 := by rw [hTr0, Complex.zero_re]
  linarith

omit [Nonempty B] in
/-- Single-output population readout matrix `popEffect W X r := ∑ i j, X i j • (W_{r, j})ᴴ * W_{r, i}`
for any gate `W : Gate B`, probe `X : BusMat B`, and output mediator label `r : Label B`. -/
def popEffect (W : Gate B) (X : BusMat B) (r : Label B) : Matter :=
  ∑ i : Label B, ∑ j : Label B, X i j • ((matterBlock W r j)ᴴ * matterBlock W r i)

omit [Nonempty B] in
/-- Exact identity linking `popEffect W X r` to `operatorEffect W X (1 ⊗ diag(δ_r))`. -/
theorem popEffect_eq_operatorEffect (W : Gate B) (X : BusMat B) (r : Label B) :
    popEffect W X r =
      operatorEffect W X ((1 : Matter) ⊗ₖ Matrix.diagonal (fun p : Label B => if p = r then (1 : ℂ) else 0)) := by
  simp only [popEffect, operatorEffect]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ext x y
  change ((matterBlock W r j)ᴴ * matterBlock W r i) x y =
    (Wᴴ * ((1 : Matter) ⊗ₖ Matrix.diagonal (fun p : Label B => if p = r then (1 : ℂ) else 0)) * W) (x, j) (y, i)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, matterBlock]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_comm]
  symm
  rw [Finset.sum_eq_single r]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_mul, Finset.sum_eq_single q]
    · rw [Finset.sum_mul, Finset.sum_eq_single r]
      · simp [Matrix.kroneckerMap_apply]
      · intro p' _ hp'; simp [Matrix.kroneckerMap_apply, hp']
      · simp
    · intro q' _ hq'
      rw [Finset.sum_eq_zero, zero_mul]
      intro p' _
      simp [Matrix.kroneckerMap_apply, hq']
    · simp
  · intro p _ hp
    exact Finset.sum_eq_zero fun q _ => by
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_mul]
      refine Finset.sum_eq_zero fun q' _ => ?_
      rw [Finset.sum_eq_zero, zero_mul]
      intro p' _
      by_cases hpp : p' = p
      · subst hpp; simp [Matrix.kroneckerMap_apply, hp]
      · simp [Matrix.kroneckerMap_apply, hpp]
  · simp

/-- **UNCONDITIONAL POPULATION-EFFECT MEMBERSHIP (`popEffect_mem_operatorKernelSpan`):**
For EVERY admitted word `W ∈ ctx.G`, EVERY kernel probe `X ∈ ker_T`, and EVERY output label `r`,
`popEffect W X r ∈ operatorKernelSpan ctx`. -/
theorem popEffect_mem_operatorKernelSpan (ctx : QuantumContext B)
    (W : Gate B) (hW : W ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (r : Label B) :
    popEffect W X r ∈ operatorKernelSpan ctx := by
  rw [popEffect_eq_operatorEffect]
  let f : Label B → ℂ := fun p => if p = r then 1 else 0
  have hObs : (1 : Matter) ⊗ₖ Matrix.diagonal f =
      ((0 : Matter) ⊗ₖ (1 : BusMat B)) + ((1 : Matter) ⊗ₖ Matrix.diagonal f) := by
    simp
  rw [hObs]
  exact Submodule.subset_span ⟨(⟨W, hW⟩, ⟨X, hX⟩, 0, f), rfl⟩

/-- **SINGLE MISSING-EDGE POPULATION BLOCK PROPORTIONAL-UNIT / `PosDef` EXIT:**
Directly discharges depth-1 silent resonant instances such as `AdvF_fixed_f` (where `W = ctx.T ^ 2`
satisfies `(matterBlock (ctx.T ^ 2) 0 2)ᴴ * matterBlock (ctx.T ^ 2) 0 0 = (36/125) • 1` at missing
edge `H 2 0 = 0`, placing `(1 : Matter)` directly into `operatorKernelSpan ctx`)! -/
theorem ctx_false_of_missing_edge_block_proportional_unit (ctx : QuantumContext B)
    (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ k, X k k = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (hW : W ∈ ctx.G)
    (i j r : Label B) (hij : i ≠ j) (hMiss : H j i = 0)
    (c : ℂ) (hc : c ≠ 0)
    (hProp : (matterBlock W r j)ᴴ * matterBlock W r i = c • (1 : Matter)) :
    False := by
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit i j) := by
    refine (hk _).mpr ⟨fun k => ?_, by rwa [trace_mul_matUnit]⟩
    simp [matUnit, show ¬ (k = i ∧ k = j) from fun e => hij (e.1.symm.trans e.2)]
  have hPopMem : popEffect W (matUnit i j) r ∈ operatorKernelSpan ctx :=
    popEffect_mem_operatorKernelSpan ctx W hW (matUnit i j) hX r
  have hPopEq : popEffect W (matUnit i j) r = (matterBlock W r j)ᴴ * matterBlock W r i := by
    rw [popEffect, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [matUnit]
      · intro k _ hkj; simp [matUnit, hkj]
      · simp
    · intro k _ hki
      exact Finset.sum_eq_zero fun l _ => by simp [matUnit, hki]
    · simp
  rw [hPopEq, hProp] at hPopMem
  have hOne : (1 : Matter) ∈ operatorKernelSpan ctx := by
    have hScaled := (operatorKernelSpan ctx).smul_mem c⁻¹ hPopMem
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hScaled
  exact ctx_operatorKernelSpan_excludes_one ctx hOne

/-- Trace-duality bridge: if `∀ M : Matter, (K ⊗ 1) * M - M * (K ⊗ 1) ∈ operatorKernelSpan ctx`,
then `K ∈ siteACommutant ctx.ω.matrix` (for arbitrary-rank faithful or singular `ω`!). -/
theorem mem_siteACommutant_of_commutators_in_operatorKernelSpan (ctx : QuantumContext B)
    (K : QMat)
    (hCommSpan : ∀ M : Matter, (K ⊗ₖ (1 : QMat)) * M - M * (K ⊗ₖ (1 : QMat)) ∈ operatorKernelSpan ctx) :
    K ∈ siteACommutant ctx.ω.matrix := by
  change (K ⊗ₖ (1 : QMat)) * ctx.ω.matrix = ctx.ω.matrix * (K ⊗ₖ (1 : QMat))
  symm
  apply sub_eq_zero.mp
  ext p q
  have hTr0 := ctx_operatorKernelSpan_trace_zero ctx (hCommSpan (Matrix.single q p (1 : ℂ)))
  have hSwap : ((ctx.ω.matrix * (K ⊗ₖ (1 : QMat)) - (K ⊗ₖ (1 : QMat)) * ctx.ω.matrix) *
      Matrix.single q p (1 : ℂ)).trace =
      (ctx.ω.matrix * ((K ⊗ₖ (1 : QMat)) * Matrix.single q p (1 : ℂ) -
        Matrix.single q p (1 : ℂ) * (K ⊗ₖ (1 : QMat)))).trace := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
    congr 1
    · simp only [Matrix.mul_assoc]
    · calc ((K ⊗ₖ (1 : QMat)) * ctx.ω.matrix * Matrix.single q p (1 : ℂ)).trace
          = ((K ⊗ₖ (1 : QMat)) * (ctx.ω.matrix * Matrix.single q p (1 : ℂ))).trace := by
              simp only [Matrix.mul_assoc]
        _ = (ctx.ω.matrix * Matrix.single q p (1 : ℂ) * (K ⊗ₖ (1 : QMat))).trace :=
              Matrix.trace_mul_comm _ _
        _ = (ctx.ω.matrix * (Matrix.single q p (1 : ℂ) * (K ⊗ₖ (1 : QMat)))).trace := by
              simp only [Matrix.mul_assoc]
  rw [← hSwap, Matrix.trace_mul_single] at hTr0
  simpa using hTr0

/-- Site-B mirror of `mem_siteACommutant_of_commutators_in_operatorKernelSpan`. -/
theorem mem_siteBCommutant_of_commutators_in_operatorKernelSpan (ctx : QuantumContext B)
    (K : QMat)
    (hCommSpan : ∀ M : Matter, ((1 : QMat) ⊗ₖ K) * M - M * ((1 : QMat) ⊗ₖ K) ∈ operatorKernelSpan ctx) :
    K ∈ siteBCommutant ctx.ω.matrix := by
  change ((1 : QMat) ⊗ₖ K) * ctx.ω.matrix = ctx.ω.matrix * ((1 : QMat) ⊗ₖ K)
  symm
  apply sub_eq_zero.mp
  ext p q
  have hTr0 := ctx_operatorKernelSpan_trace_zero ctx (hCommSpan (Matrix.single q p (1 : ℂ)))
  have hSwap : ((ctx.ω.matrix * ((1 : QMat) ⊗ₖ K) - ((1 : QMat) ⊗ₖ K) * ctx.ω.matrix) *
      Matrix.single q p (1 : ℂ)).trace =
      (ctx.ω.matrix * (((1 : QMat) ⊗ₖ K) * Matrix.single q p (1 : ℂ) -
        Matrix.single q p (1 : ℂ) * ((1 : QMat) ⊗ₖ K))).trace := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
    congr 1
    · simp only [Matrix.mul_assoc]
    · calc (((1 : QMat) ⊗ₖ K) * ctx.ω.matrix * Matrix.single q p (1 : ℂ)).trace
          = (((1 : QMat) ⊗ₖ K) * (ctx.ω.matrix * Matrix.single q p (1 : ℂ))).trace := by
              simp only [Matrix.mul_assoc]
        _ = (ctx.ω.matrix * Matrix.single q p (1 : ℂ) * ((1 : QMat) ⊗ₖ K)).trace :=
              Matrix.trace_mul_comm _ _
        _ = (ctx.ω.matrix * (Matrix.single q p (1 : ℂ) * ((1 : QMat) ⊗ₖ K))).trace := by
              simp only [Matrix.mul_assoc]
  rw [← hSwap, Matrix.trace_mul_single] at hTr0
  simpa using hTr0

/-- **BURNSIDE NON-COMMUTING COMMUTATOR-PAIR EXIT IN `operatorKernelSpan ctx` (Site A):**
If `im(ad_{K₁ ⊗ 1})` AND `im(ad_{K₂ ⊗ 1})` both lie in `operatorKernelSpan ctx` for ANY two
non-commuting `K₁, K₂ : QMat` (`K₁ * K₂ ≠ K₂ * K₁`), then **`False`** (even without capturing
`relativeClockA ctx` directly)! -/
theorem ctx_false_of_noncommuting_commutators_in_operatorKernelSpan_A (ctx : QuantumContext B)
    (K₁ K₂ : QMat) (hNC : K₁ * K₂ ≠ K₂ * K₁)
    (h1 : ∀ M : Matter, (K₁ ⊗ₖ (1 : QMat)) * M - M * (K₁ ⊗ₖ (1 : QMat)) ∈ operatorKernelSpan ctx)
    (h2 : ∀ M : Matter, (K₂ ⊗ₖ (1 : QMat)) * M - M * (K₂ ⊗ₖ (1 : QMat)) ∈ operatorKernelSpan ctx) :
    False :=
  ctx_false_of_noncommuting_commutant_pair_A ctx K₁ K₂
    (mem_siteACommutant_of_commutators_in_operatorKernelSpan ctx K₁ h1)
    (mem_siteACommutant_of_commutators_in_operatorKernelSpan ctx K₂ h2)
    hNC

/-- **BURNSIDE NON-COMMUTING COMMUTATOR-PAIR EXIT IN `operatorKernelSpan ctx` (Site B Mirror):** -/
theorem ctx_false_of_noncommuting_commutators_in_operatorKernelSpan_B (ctx : QuantumContext B)
    (K₁ K₂ : QMat) (hNC : K₁ * K₂ ≠ K₂ * K₁)
    (h1 : ∀ M : Matter, ((1 : QMat) ⊗ₖ K₁) * M - M * ((1 : QMat) ⊗ₖ K₁) ∈ operatorKernelSpan ctx)
    (h2 : ∀ M : Matter, ((1 : QMat) ⊗ₖ K₂) * M - M * ((1 : QMat) ⊗ₖ K₂) ∈ operatorKernelSpan ctx) :
    False :=
  ctx_false_of_noncommuting_commutant_pair_B ctx K₁ K₂
    (mem_siteBCommutant_of_commutators_in_operatorKernelSpan ctx K₁ h1)
    (mem_siteBCommutant_of_commutators_in_operatorKernelSpan ctx K₂ h2)
    hNC

end PosDefPopAndBurnsideExits

/-! ## Section 2: Universal 2-Site `D^n * W - W` Full-Matter Order-Split Kraus Law (ZERO `D_A`/`D_B`!) -/

section UniversalTwoSiteClockOrbitLaw

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Every power `W ^ n` of an admitted word `W ∈ ctx.G` lies in `ctx.G`. -/
theorem word_pow_mem_G (ctx : QuantumContext B) {W : Gate B} (hW : W ∈ ctx.G) (n : ℕ) :
    W ^ n ∈ ctx.G := by
  induction n with
  | zero => simpa only [pow_zero] using ctx.hG_one
  | succ k ih =>
      rw [pow_succ]
      exact ctx.hG_mul _ ih _ hW

/-- Every temporal power `D ^ n = (sharedTemporalOp ctx.LA ctx.LB) ^ n` lies in `ctx.G`
directly from `ctx.hD_mem`, `ctx.hG_one`, `ctx.hG_mul` (ZERO standalone `D_A` or `D_B`!). -/
theorem sharedTemporalOp_pow_mem_G (ctx : QuantumContext B) (n : ℕ) :
    sharedTemporalOp ctx.LA ctx.LB ^ n ∈ ctx.G :=
  word_pow_mem_G ctx ctx.hD_mem n

/-- Relative `n`-th power clock on Site A: `R_A^{(n)} := ((LA 1)^n)ᴴ * (LA 0)^n`. -/
def relativeClockPowA (ctx : QuantumContext B) (n : ℕ) : QMat :=
  ((ctx.LA 1) ^ n)ᴴ * (ctx.LA 0) ^ n

/-- Relative `n`-th power clock on Site B: `R_B^{(n)} := ((LB 1)^n)ᴴ * (LB 0)^n`. -/
def relativeClockPowB (ctx : QuantumContext B) (n : ℕ) : QMat :=
  ((ctx.LB 1) ^ n)ᴴ * (ctx.LB 0) ^ n

private theorem unitary_pow {U : QMat} (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (n : ℕ) :
    (U ^ n)ᴴ * U ^ n = 1 ∧ U ^ n * (U ^ n)ᴴ = 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
      constructor
      · calc (U ^ (k + 1))ᴴ * U ^ (k + 1)
            = Uᴴ * ((U ^ k)ᴴ * U ^ k) * U := by
                rw [pow_succ, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [ih.1, Matrix.mul_one, hUl]
      · calc U ^ (k + 1) * (U ^ (k + 1))ᴴ
            = U ^ k * (U * Uᴴ) * (U ^ k)ᴴ := by
                rw [pow_succ, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hUr, Matrix.mul_one, ih.2]

omit [Nonempty B] in
/-- Full-matter order-`c` (`c = 0` or `c = 1`) Kraus superoperator for ANY 1-site or 2-site word `W : Gate B`:
`fullOrderKrausMap W X c N := ∑ i j, X i j • ∑_{p : p.1 = c} (matterBlock W p j)ᴴ * N * matterBlock W p i`. -/
def fullOrderKrausMap (W : Gate B) (X : BusMat B) (c : Qubit) : Matter →ₗ[ℂ] Matter where
  toFun N :=
    ∑ i : Label B, ∑ j : Label B, X i j •
      ∑ p : Label B, if p.1 = c then (matterBlock W p j)ᴴ * N * matterBlock W p i else 0
  map_add' N₁ N₂ := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [Matrix.mul_add, Matrix.add_mul]
    · simp
  map_smul' z N := by
    simp only [RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp

/-- Full-matter `n`-th clock-power twist superoperator on `M₄(ℂ)`:
`fullClockTwistPowMap ctx n N := (R_A^{(n)} ⊗ R_B^{(n)})ᴴ * N * (R_A^{(n)} ⊗ R_B^{(n)}) - N`. -/
def fullClockTwistPowMap (ctx : QuantumContext B) (n : ℕ) : Matter →ₗ[ℂ] Matter where
  toFun N :=
    (relativeClockPowA ctx n ⊗ₖ relativeClockPowB ctx n)ᴴ * N *
      (relativeClockPowA ctx n ⊗ₖ relativeClockPowB ctx n) - N
  map_add' N₁ N₂ := by
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' z N := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply]

omit [Nonempty B] in
/-- Exact block formula for `operatorEffect W X (M ⊗ 1)` in terms of `matterBlock W p j` and `matterBlock W p i`. -/
theorem operatorEffect_matter_eq_fullOrderKraus_add (W : Gate B) (X : BusMat B) (M : Matter) :
    operatorEffect W X (M ⊗ₖ (1 : BusMat B)) =
      fullOrderKrausMap W X 0 M + fullOrderKrausMap W X 1 M := by
  have hSum : operatorEffect W X (M ⊗ₖ (1 : BusMat B)) =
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
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_comm, Finset.sum_mul,
        Finset.sum_eq_single p]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
      · intro p' _ hp'
        rw [Finset.sum_eq_zero, zero_mul]
        intro r _
        simp [Matrix.kroneckerMap_apply, hp']
      · simp
    · refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Matrix.conjTranspose_apply, matterBlock, Matrix.submatrix_apply, Finset.sum_mul]
  rw [hSum]
  simp only [fullOrderKrausMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have h01 : p.1 = 0 ∨ p.1 = 1 := by generalize p.1 = q; fin_cases q <;> simp
  rcases h01 with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Exact `matterBlock` of `D^n * W` on `(p, i)`: `((LA p.1 ⊗ LB p.1) ^ n) * matterBlock W p i`. -/
theorem matterBlock_sharedTemporalOp_pow_mul (ctx : QuantumContext B) (n : ℕ)
    (W : Gate B) (p i : Label B) :
    matterBlock (sharedTemporalOp ctx.LA ctx.LB ^ n * W) p i =
      ((ctx.LA p.1 ^ n) ⊗ₖ (ctx.LB p.1 ^ n)) * matterBlock W p i := by
  rw [matterBlock_mul, Finset.sum_eq_single p]
  · rw [temporal_pow_block, if_pos rfl]
    congr 1
    induction n with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, pow_succ, pow_succ, ih, ← Matrix.mul_kronecker_mul]
  · intro m _ hmp
    rw [temporal_pow_block, if_neg hmp.symm, Matrix.zero_mul]
  · simp

/-- **EXACT UNIVERSAL 2-SITE `D^n * W - W` ALGEBRAIC IDENTITY:**
For EVERY `W : Gate B`, EVERY `n : ℕ`, EVERY `X : BusMat B`, and EVERY `N : Matter`:
`operatorEffect (D^n * W) X (((L_1^n * N * (L_1^n)ᴴ)) ⊗ 1) - operatorEffect W X (N ⊗ 1)`
`= fullOrderKrausMap W X 0 (fullClockTwistPowMap ctx n N)`! -/
theorem operatorEffect_D_pow_mul_sub_eq_fullOrderKraus (ctx : QuantumContext B) (n : ℕ)
    (W : Gate B) (X : BusMat B) (N : Matter) :
    operatorEffect (sharedTemporalOp ctx.LA ctx.LB ^ n * W) X
        ((((ctx.LA 1 ^ n) ⊗ₖ (ctx.LB 1 ^ n)) * N * ((ctx.LA 1 ^ n) ⊗ₖ (ctx.LB 1 ^ n))ᴴ) ⊗ₖ (1 : BusMat B)) -
      operatorEffect W X (N ⊗ₖ (1 : BusMat B)) =
      fullOrderKrausMap W X 0 (fullClockTwistPowMap ctx n N) := by
  let L1n : Matter := (ctx.LA 1 ^ n) ⊗ₖ (ctx.LB 1 ^ n)
  let L0n : Matter := (ctx.LA 0 ^ n) ⊗ₖ (ctx.LB 0 ^ n)
  let Rn : Matter := relativeClockPowA ctx n ⊗ₖ relativeClockPowB ctx n
  have hA1 := unitary_pow (ctx.hLA_unit 1).1 (ctx.hLA_unit 1).2 n
  have hB1 := unitary_pow (ctx.hLB_unit 1).1 (ctx.hLB_unit 1).2 n
  have hL1l : L1nᴴ * L1n = 1 := by
    simp only [L1n, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA1.1, hB1.1,
      Matrix.one_kronecker_one]
  have hOrd1 : L1nᴴ * (L1n * N * L1nᴴ) * L1n = N := by
    calc L1nᴴ * (L1n * N * L1nᴴ) * L1n
        = (L1nᴴ * L1n) * N * (L1nᴴ * L1n) := by simp only [Matrix.mul_assoc]
      _ = N := by rw [hL1l, Matrix.one_mul, Matrix.mul_one]
  have hOrd0 : L0nᴴ * (L1n * N * L1nᴴ) * L0n = Rnᴴ * N * Rn := by
    have hProd : L1nᴴ * L0n = Rn := by
      simp only [L1n, L0n, Rn, relativeClockPowA, relativeClockPowB, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul]
    have hProdAdj : L0nᴴ * L1n = Rnᴴ := by
      rw [← hProd, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc L0nᴴ * (L1n * N * L1nᴴ) * L0n
        = (L0nᴴ * L1n) * N * (L1nᴴ * L0n) := by simp only [Matrix.mul_assoc]
      _ = Rnᴴ * N * Rn := by rw [hProd, hProdAdj]
  rw [operatorEffect_matter_eq_fullOrderKraus_add, operatorEffect_matter_eq_fullOrderKraus_add]
  have hTerm0 : fullOrderKrausMap (sharedTemporalOp ctx.LA ctx.LB ^ n * W) X 0 (L1n * N * L1nᴴ) =
      fullOrderKrausMap W X 0 (Rnᴴ * N * Rn) := by
    simp only [fullOrderKrausMap, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp
    · rw [matterBlock_sharedTemporalOp_pow_mul, matterBlock_sharedTemporalOp_pow_mul, hp]
      change (L0n * matterBlock W p j)ᴴ * (L1n * N * L1nᴴ) * (L0n * matterBlock W p i) = _
      calc (L0n * matterBlock W p j)ᴴ * (L1n * N * L1nᴴ) * (L0n * matterBlock W p i)
          = (matterBlock W p j)ᴴ * (L0nᴴ * (L1n * N * L1nᴴ) * L0n) * matterBlock W p i := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = (matterBlock W p j)ᴴ * (Rnᴴ * N * Rn) * matterBlock W p i := by rw [hOrd0]
    · rfl
  have hTerm1 : fullOrderKrausMap (sharedTemporalOp ctx.LA ctx.LB ^ n * W) X 1 (L1n * N * L1nᴴ) =
      fullOrderKrausMap W X 1 N := by
    simp only [fullOrderKrausMap, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp
    · rw [matterBlock_sharedTemporalOp_pow_mul, matterBlock_sharedTemporalOp_pow_mul, hp]
      change (L1n * matterBlock W p j)ᴴ * (L1n * N * L1nᴴ) * (L1n * matterBlock W p i) = _
      calc (L1n * matterBlock W p j)ᴴ * (L1n * N * L1nᴴ) * (L1n * matterBlock W p i)
          = (matterBlock W p j)ᴴ * (L1nᴴ * (L1n * N * L1nᴴ) * L1n) * matterBlock W p i := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = (matterBlock W p j)ᴴ * N * matterBlock W p i := by rw [hOrd1]
    · rfl
  change fullOrderKrausMap (sharedTemporalOp ctx.LA ctx.LB ^ n * W) X 0 (L1n * N * L1nᴴ) +
      fullOrderKrausMap (sharedTemporalOp ctx.LA ctx.LB ^ n * W) X 1 (L1n * N * L1nᴴ) -
      (fullOrderKrausMap W X 0 N + fullOrderKrausMap W X 1 N) = _
  rw [hTerm0, hTerm1, add_sub_add_right_eq_sub, ← map_sub]
  rfl

/-- **UNCONDITIONAL 2-SITE `D^n * W - W` ORDER-SPLIT KRAUS MEMBERSHIP THEOREM (ZERO `D_A`/`D_B`!):**
For EVERY admitted word `W ∈ ctx.G` (arbitrary 1-site or 2-site interleaved `B-A-B` word,
`T`, `Tᴴ`, `T^k`, prefixes, etc.), EVERY `n : ℕ`, EVERY `X ∈ ker_T`, and EVERY `N : Matter`:
1. `fullOrderKrausMap W X 0 N + fullOrderKrausMap W X 1 N ∈ operatorKernelSpan ctx`,
2. `fullOrderKrausMap W X 0 (fullClockTwistPowMap ctx n N) ∈ operatorKernelSpan ctx`! -/
theorem fullOrderKrausMap_zero_clockTwistPow_mem_operatorKernelSpan (ctx : QuantumContext B)
    (W : Gate B) (hW : W ∈ ctx.G) (n : ℕ)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (N : Matter) :
    (fullOrderKrausMap W X 0 N + fullOrderKrausMap W X 1 N ∈ operatorKernelSpan ctx) ∧
    (fullOrderKrausMap W X 0 (fullClockTwistPowMap ctx n N) ∈ operatorKernelSpan ctx) := by
  have h1 : fullOrderKrausMap W X 0 N + fullOrderKrausMap W X 1 N ∈ operatorKernelSpan ctx := by
    rw [← operatorEffect_matter_eq_fullOrderKraus_add]
    have hObs : N ⊗ₖ (1 : BusMat B) =
        (N ⊗ₖ (1 : BusMat B)) + ((1 : Matter) ⊗ₖ Matrix.diagonal (fun _ => 0)) := by simp
    rw [hObs]
    exact Submodule.subset_span ⟨(⟨W, hW⟩, ⟨X, hX⟩, N, fun _ => 0), rfl⟩
  have h2 : fullOrderKrausMap W X 0 (fullClockTwistPowMap ctx n N) ∈ operatorKernelSpan ctx := by
    rw [← operatorEffect_D_pow_mul_sub_eq_fullOrderKraus ctx n W X N]
    let M : Matter := ((ctx.LA 1 ^ n) ⊗ₖ (ctx.LB 1 ^ n)) * N * ((ctx.LA 1 ^ n) ⊗ₖ (ctx.LB 1 ^ n))ᴴ
    have hDnW : sharedTemporalOp ctx.LA ctx.LB ^ n * W ∈ ctx.G :=
      ctx.hG_mul _ (sharedTemporalOp_pow_mem_G ctx n) _ hW
    have hMemDnW : operatorEffect (sharedTemporalOp ctx.LA ctx.LB ^ n * W) X (M ⊗ₖ (1 : BusMat B)) ∈
        operatorKernelSpan ctx := by
      have hObs : M ⊗ₖ (1 : BusMat B) =
          (M ⊗ₖ (1 : BusMat B)) + ((1 : Matter) ⊗ₖ Matrix.diagonal (fun _ => 0)) := by simp
      rw [hObs]
      exact Submodule.subset_span ⟨(⟨sharedTemporalOp ctx.LA ctx.LB ^ n * W, hDnW⟩, ⟨X, hX⟩, M, fun _ => 0), rfl⟩
    have hMemW : operatorEffect W X (N ⊗ₖ (1 : BusMat B)) ∈ operatorKernelSpan ctx := by
      rw [operatorEffect_matter_eq_fullOrderKraus_add]
      exact h1
    exact (operatorKernelSpan ctx).sub_mem hMemDnW hMemW
  exact ⟨h1, h2⟩

/-- Combined 2-site `D^n * W - W` + `W` orbit subspace spanned inside `operatorKernelSpan ctx`
by any finite family of admitted words `W`, temporal powers `n`, and kernel probes `X`. -/
def twoSiteClockOrbitSpan {ι : Type*} (ctx : QuantumContext B)
    (W : ι → Gate B) (n : ι → ℕ) (X : ι → BusMat B) : Submodule ℂ Matter :=
  ⨆ i : ι,
    LinearMap.range ((fullOrderKrausMap (W i) (X i) 0).comp (fullClockTwistPowMap ctx (n i))) ⊔
    LinearMap.range (fullOrderKrausMap (W i) (X i) 0 + fullOrderKrausMap (W i) (X i) 1)

theorem twoSiteClockOrbitSpan_le_operatorKernelSpan {ι : Type*} (ctx : QuantumContext B)
    (W : ι → Gate B) (hW : ∀ i, W i ∈ ctx.G)
    (n : ι → ℕ)
    (X : ι → BusMat B) (hX : ∀ i, InQuantumShadowKernel ctx.ω.matrix ctx.T (X i)) :
    twoSiteClockOrbitSpan ctx W n X ≤ operatorKernelSpan ctx := by
  refine iSup_le fun i => sup_le ?_ ?_
  · rintro _ ⟨N, rfl⟩
    exact (fullOrderKrausMap_zero_clockTwistPow_mem_operatorKernelSpan ctx (W i) (hW i) (n i) (X i) (hX i) N).2
  · rintro _ ⟨N, rfl⟩
    exact (fullOrderKrausMap_zero_clockTwistPow_mem_operatorKernelSpan ctx (W i) (hW i) (n i) (X i) (hX i) N).1

/-- **UNIVERSAL 2-SITE `D^n * W - W` SIGNED CLOCK-ORBIT CAPTURE EXIT (`→ False`):**
If ANY finite family of admitted 2-site words `W : Fin k → Gate B`, clock powers `n : Fin k → ℕ`,
and kernel probes `X : Fin k → BusMat B` spans ANY of:
1. a positive-definite matrix `A.PosDef`,
2. a 4-dim Site-B eigenbasis slice `M₂(ℂ) ⊗ E_B(1, 0)`,
3. a 4-dim Site-A eigenbasis slice `F_A(1, 0) ⊗ M₂(ℂ)`,
4. two non-commuting Site-A or Site-B commutator images (Burnside exit),
then **`False`** unconditionally for EVERY finite nonempty `B` and arbitrary-rank `ω`! -/
theorem ctx_false_of_two_site_signed_clock_orbit_capture {ι : Type*} (ctx : QuantumContext B)
    (W : ι → Gate B) (hW : ∀ i, W i ∈ ctx.G)
    (n : ι → ℕ)
    (X : ι → BusMat B) (hX : ∀ i, InQuantumShadowKernel ctx.ω.matrix ctx.T (X i))
    (hHit :
      (∃ A : Matter, A.PosDef ∧ A ∈ twoSiteClockOrbitSpan ctx W n X) ∨
      (∃ (U : QMat) (lam : Qubit → ℂ),
        Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Uᴴ * relativeClockB ctx * U = Matrix.diagonal lam ∧ lam 0 ≠ lam 1 ∧
        ∀ A : QMat, A ⊗ₖ eigenUnit U 1 0 ∈ twoSiteClockOrbitSpan ctx W n X) ∨
      (∃ (U : QMat) (lam : Qubit → ℂ),
        Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Uᴴ * relativeClockA ctx * U = Matrix.diagonal lam ∧ lam 0 ≠ lam 1 ∧
        ∀ A : QMat, eigenUnit U 1 0 ⊗ₖ A ∈ twoSiteClockOrbitSpan ctx W n X) ∨
      (∃ K₁ K₂ : QMat, K₁ * K₂ ≠ K₂ * K₁ ∧
        (∀ M : Matter, (K₁ ⊗ₖ (1 : QMat)) * M - M * (K₁ ⊗ₖ (1 : QMat)) ∈ twoSiteClockOrbitSpan ctx W n X) ∧
        (∀ M : Matter, (K₂ ⊗ₖ (1 : QMat)) * M - M * (K₂ ⊗ₖ (1 : QMat)) ∈ twoSiteClockOrbitSpan ctx W n X)) ∨
      (∃ K₁ K₂ : QMat, K₁ * K₂ ≠ K₂ * K₁ ∧
        (∀ M : Matter, ((1 : QMat) ⊗ₖ K₁) * M - M * ((1 : QMat) ⊗ₖ K₁) ∈ twoSiteClockOrbitSpan ctx W n X) ∧
        (∀ M : Matter, ((1 : QMat) ⊗ₖ K₂) * M - M * ((1 : QMat) ⊗ₖ K₂) ∈ twoSiteClockOrbitSpan ctx W n X))) :
    False := by
  have hLe := twoSiteClockOrbitSpan_le_operatorKernelSpan ctx W hW n X hX
  rcases hHit with
    ⟨A, hPos, hA⟩ |
    ⟨U, lam, hUl, hUr, hDiag, hlam, hSlice⟩ |
    ⟨U, lam, hUl, hUr, hDiag, hlam, hSlice⟩ |
    ⟨K₁, K₂, hNC, h1, h2⟩ |
    ⟨K₁, K₂, hNC, h1, h2⟩
  · exact ctx_false_of_posDef_in_operatorKernelSpan ctx A hPos (hLe hA)
  · exact ctx_false_of_eigenSlice_in_operatorKernelSpan_B ctx U lam hUl hUr hDiag hlam
      (fun A => hLe (hSlice A))
  · exact ctx_false_of_eigenSlice_in_operatorKernelSpan_A ctx U lam hUl hUr hDiag hlam
      (fun A => hLe (hSlice A))
  · exact ctx_false_of_noncommuting_commutators_in_operatorKernelSpan_A ctx K₁ K₂ hNC
      (fun M => hLe (h1 M)) (fun M => hLe (h2 M))
  · exact ctx_false_of_noncommuting_commutators_in_operatorKernelSpan_B ctx K₁ K₂ hNC
      (fun M => hLe (h1 M)) (fun M => hLe (h2 M))

end UniversalTwoSiteClockOrbitLaw

/-! ## Section 3: Unconditional Resonant/General Clock-Commutant Slice Law & `gᴴ` Companion -/

section UnconditionalClockCommutantSlice

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- For ANY unitary diagonalization `Uᴴ * R_B * U = diag(lam)` with `lam 0 ≠ lam 1`,
the relative eigenvalue ratio `star (lam 1) * lam 0` is NEVER equal to `1`. -/
theorem clock_eigen_ratio_ne_one_B (ctx : QuantumContext B)
    (U : QMat) (lam : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hDiag : Uᴴ * relativeClockB ctx * U = Matrix.diagonal lam)
    (hlam : lam 0 ≠ lam 1) :
    star (lam 1) * lam 0 ≠ 1 := by
  have hRU := relativeClockB_unitary ctx
  have hDiagUnit : (Matrix.diagonal lam)ᴴ * Matrix.diagonal lam = 1 := by
    rw [← hDiag]
    calc (Uᴴ * relativeClockB ctx * U)ᴴ * (Uᴴ * relativeClockB ctx * U)
        = Uᴴ * (relativeClockB ctx)ᴴ * (U * Uᴴ) * relativeClockB ctx * U := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Uᴴ * ((relativeClockB ctx)ᴴ * relativeClockB ctx) * U := by
            rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRU.1, Matrix.mul_one, hUl]
  have hNorm1 : star (lam 1) * lam 1 = 1 := by
    have h := congrFun (congrFun hDiagUnit 1) 1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
  intro hEq
  apply hlam
  calc lam 0 = 1 * lam 0 := (one_mul _).symm
    _ = (lam 1 * star (lam 1)) * lam 0 := by rw [mul_comm (lam 1), hNorm1]
    _ = lam 1 * (star (lam 1) * lam 0) := by ring
    _ = lam 1 := by rw [hEq, mul_one]

/-- **UNCONDITIONAL RESONANT/GENERAL CLOCK-COMMUTANT SLICE LAW (Site A gate → Site B slice):**
For EVERY clock (including involutive resonant `ζ_A = ζ_B = -1` and commuting arms!) and EVERY
`Z : QMat` commuting with `relativeClockA ctx` (in particular `Z = 1` and `Z = relativeClockA ctx`),
`orderKrausMap g X 0 Z ⊗ₖ eigenUnit U 1 0 ∈ operatorKernelSpan ctx`! -/
theorem orderKrausMap_zero_commutant_mem_operatorKernelSpan (ctx : QuantumContext B)
    (U : QMat) (lam : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hDiag : Uᴴ * relativeClockB ctx * U = Matrix.diagonal lam)
    (hlam : lam 0 ≠ lam 1)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (Z : QMat) (hCommZ : Z * relativeClockA ctx = relativeClockA ctx * Z) :
    orderKrausMap g X 0 Z ⊗ₖ eigenUnit U 1 0 ∈ operatorKernelSpan ctx := by
  have hTw := (orderKrausMap_zero_clockTwist_mem_operatorKernelSpan ctx U lam hUl hUr hDiag
    g hg X hX Z 1 0).2.2
  have hRU := relativeClockA_unitary ctx
  have hConjZ : (relativeClockA ctx)ᴴ * Z * relativeClockA ctx = Z := by
    calc (relativeClockA ctx)ᴴ * Z * relativeClockA ctx
        = (relativeClockA ctx)ᴴ * (Z * relativeClockA ctx) := by simp only [Matrix.mul_assoc]
      _ = (relativeClockA ctx)ᴴ * (relativeClockA ctx * Z) := by rw [hCommZ]
      _ = ((relativeClockA ctx)ᴴ * relativeClockA ctx) * Z := by simp only [Matrix.mul_assoc]
      _ = Z := by rw [hRU.1, Matrix.one_mul]
  have hTwEq : clockTwistMapA ctx (star (lam 1) * lam 0) Z =
      (star (lam 1) * lam 0 - 1) • Z := by
    simp only [clockTwistMapA, LinearMap.coe_mk, AddHom.coe_mk, hConjZ, sub_smul, one_smul]
  rw [hTwEq, map_smul, Matrix.smul_kronecker] at hTw
  have hNe : star (lam 1) * lam 0 - 1 ≠ 0 :=
    sub_ne_zero.mpr (clock_eigen_ratio_ne_one_B ctx U lam hUl hUr hDiag hlam)
  have hScaled := (operatorKernelSpan ctx).smul_mem (star (lam 1) * lam 0 - 1)⁻¹ hTw
  rwa [smul_smul, inv_mul_cancel₀ hNe, one_smul] at hScaled

/-- **ADJOINT COMPANION (`gᴴ` → includes `D * g` and `g` alongside `D * gᴴ` and `gᴴ`):**
If `localLiftA g ∈ ctx.G`, then `localLiftA (gᴴ) ∈ ctx.G`, so `orderKrausMap gᴴ X 0`
inherits ALL signed-clock Kraus laws (`D * g`, `g`, `S1`, `S2`, and clock-commutant slices)! -/
theorem localLiftA_adj_mem_G (ctx : QuantumContext B) (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) :
    localLiftA gᴴ ∈ ctx.G := by
  have hEq : localLiftA gᴴ = (localLiftA g)ᴴ := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    by_cases hb : b1 = b2
    · subst hb
      simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.conjTranspose_apply]
    · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.conjTranspose_apply, hb, Ne.symm hb]
  rw [hEq]
  exact ctx.hG_adj _ hg

/-- Site-B mirror of `localLiftA_adj_mem_G`. -/
theorem localLiftB_adj_mem_G (ctx : QuantumContext B) (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) :
    localLiftB gᴴ ∈ ctx.G := by
  have hEq : localLiftB gᴴ = (localLiftB g)ᴴ := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    by_cases ha : a1 = a2
    · subst ha
      simp [HeadlineShadowGQFTExclusion.localLiftB_apply, Matrix.conjTranspose_apply]
    · simp [HeadlineShadowGQFTExclusion.localLiftB_apply, Matrix.conjTranspose_apply, ha, Ne.symm ha]
  rw [hEq]
  exact ctx.hG_adj _ hg

end UnconditionalClockCommutantSlice

/-! ## Section 4: Reached-Comparison Opposite-Sign Bus-Size & Order-Projected Orthogonality Bridge (`S6`) -/

section ReachedComparisonOppositeSignBridge

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **ORDER-PROJECTED OFF-DIAGONAL BLOCK ORTHOGONALITY (`ctx_reached_comparison_order_offdiag_mul_omega_zero`):**
From `reachedOrderReflection ctx * (ω ⊗ 1) = (K ω) ⊗ diag(f)` and unitarity `Tᴴ * T = 1`, for EVERY
distinct pair `i ≠ j` (including the marked cross-order edge `(x, y)`!) and BOTH order sectors `c ∈ {0, 1}`:
`(∑ p : Label B, if p.1 = c then (matterBlock ctx.T p j)ᴴ * matterBlock ctx.T p i else 0) * ctx.ω.matrix = 0`! -/
theorem ctx_reached_comparison_order_offdiag_mul_omega_zero (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    {i j : Label B} (hij : i ≠ j) (c : Qubit) :
    (∑ p : Label B, if p.1 = c then (matterBlock ctx.T p j)ᴴ * matterBlock ctx.T p i else 0) *
      ctx.ω.matrix = 0 := by
  have hBlockZ : matterBlock (reachedOrderReflection ctx) j i * ctx.ω.matrix = 0 := by
    have hMat := congrArg (fun M => matterBlock M j i) hCompare
    dsimp only at hMat
    have hL : matterBlock (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) j i =
        matterBlock (reachedOrderReflection ctx) j i * ctx.ω.matrix := by
      rw [matterBlock_mul, Finset.sum_eq_single i]
      · congr 1
        ext x y
        simp [matterBlock, Matrix.kroneckerMap_apply]
      · intro k _ hki
        have h0 : matterBlock (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) k i = 0 := by
          ext x y; simp [matterBlock, Matrix.kroneckerMap_apply, hki]
        rw [h0, Matrix.mul_zero]
      · simp
    have hR : matterBlock ((K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) j i = 0 := by
      ext x y
      simp [matterBlock, Matrix.kroneckerMap_apply, hij.symm]
    rw [hL, hR] at hMat
    exact hMat
  have hSumZ : matterBlock (reachedOrderReflection ctx) j i =
      (∑ p : Label B, if p.1 = 0 then (matterBlock ctx.T p j)ᴴ * matterBlock ctx.T p i else 0) -
      (∑ p : Label B, if p.1 = 1 then (matterBlock ctx.T p j)ᴴ * matterBlock ctx.T p i else 0) := by
    ext x y
    change (ctx.Tᴴ * outputOrderSign (M := Label B) Prod.fst * ctx.T) (x, j) (y, i) = _
    simp only [outputOrderSign]
    rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_comm]
    simp only [Matrix.sub_apply, Matrix.sum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Matrix.mul_diagonal]
    have hRow : (∑ q : Path, (ctx.Tᴴ (x, j) (q, p) * (if p.1 = 0 then (1 : ℂ) else -1)) *
          ctx.T (q, p) (y, i)) =
        (if p.1 = 0 then (1 : ℂ) else -1) *
          ((matterBlock ctx.T p j)ᴴ * matterBlock ctx.T p i) x y := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [Matrix.conjTranspose_apply, matterBlock]
    rw [hRow]
    have h01 : p.1 = 0 ∨ p.1 = 1 := by generalize p.1 = q; fin_cases q <;> simp
    rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1]
  have hSumOne :
      (∑ p : Label B, if p.1 = 0 then (matterBlock ctx.T p j)ᴴ * matterBlock ctx.T p i else 0) +
      (∑ p : Label B, if p.1 = 1 then (matterBlock ctx.T p j)ᴴ * matterBlock ctx.T p i else 0) = 0 := by
    have hUnit : matterBlock (ctx.Tᴴ * ctx.T) j i = 0 := by
      rw [(ctx.hG_unit ctx.T ctx.hT_mem).1]
      ext x y
      simp [matterBlock, hij.symm]
    have hEq : matterBlock (ctx.Tᴴ * ctx.T) j i =
        (∑ p : Label B, if p.1 = 0 then (matterBlock ctx.T p j)ᴴ * matterBlock ctx.T p i else 0) +
        (∑ p : Label B, if p.1 = 1 then (matterBlock ctx.T p j)ᴴ * matterBlock ctx.T p i else 0) := by
      ext x y
      change (ctx.Tᴴ * ctx.T) (x, j) (y, i) = _
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply]
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h01 : p.1 = 0 ∨ p.1 = 1 := by generalize p.1 = q; fin_cases q <;> simp
      rcases h01 with h0 | h1
      · simp [h0, Matrix.mul_apply, Matrix.conjTranspose_apply, matterBlock]
      · simp [h1, Matrix.mul_apply, Matrix.conjTranspose_apply, matterBlock]
    rw [← hEq]
    exact hUnit
  let S0 : Matter := ∑ p : Label B, if p.1 = 0 then (matterBlock ctx.T p j)ᴴ * matterBlock ctx.T p i else 0
  let S1 : Matter := ∑ p : Label B, if p.1 = 1 then (matterBlock ctx.T p j)ᴴ * matterBlock ctx.T p i else 0
  have hAdd : (S0 + S1) * ctx.ω.matrix = 0 := by rw [hSumOne, Matrix.zero_mul]
  have hSub : (S0 - S1) * ctx.ω.matrix = 0 := by
    change (S0 - S1) * ctx.ω.matrix = 0
    rw [← hSumZ]
    exact hBlockZ
  rw [Matrix.add_mul] at hAdd
  rw [Matrix.sub_mul] at hSub
  have h01 : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  rcases h01 with rfl | rfl
  · change S0 * ctx.ω.matrix = 0
    have h2 : (2 : ℂ) • (S0 * ctx.ω.matrix) = 0 := by
      calc (2 : ℂ) • (S0 * ctx.ω.matrix)
          = (S0 * ctx.ω.matrix + S1 * ctx.ω.matrix) + (S0 * ctx.ω.matrix - S1 * ctx.ω.matrix) := by
              ext a b; simp; ring
        _ = 0 := by rw [hAdd, hSub, add_zero]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  · change S1 * ctx.ω.matrix = 0
    have h2 : (2 : ℂ) • (S1 * ctx.ω.matrix) = 0 := by
      calc (2 : ℂ) • (S1 * ctx.ω.matrix)
          = (S0 * ctx.ω.matrix + S1 * ctx.ω.matrix) - (S0 * ctx.ω.matrix - S1 * ctx.ω.matrix) := by
              ext a b; simp; ring
        _ = 0 := by rw [hAdd, hSub, sub_zero]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Every strict-B2 context (`H ≠ 0`, `∀ i, H i i = 0`, `ker_T = {diag=0, Tr(HX)=0}`)
is strictly non-B1 (`¬ IsDiagonalB1 ctx`). -/
theorem ctx_strict_b2_not_isDiagonalB1 (ctx : QuantumContext B)
    (H : BusMat B) (_hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ¬ IsDiagonalB1 ctx := by
  intro hDiag
  apply hn
  ext i j
  by_cases hij : i = j
  · subst hij; exact hd i
  · have hKer := hDiag j i (Ne.symm hij)
    have hTr0 := ((hk (matUnit j i)).mp hKer).2
    rwa [trace_mul_matUnit] at hTr0

/-- **UNCONDITIONAL REACHED-COMPARISON OPPOSITE-SIGN BUS-SIZE & BIAS BRIDGE (`S6`):**
On EVERY extracted `.quantum` strict-B2 cross-order `IGGI_A` model (`H x y ≠ 0`, `x.1 = 0`, `y.1 = 1`),
`ctx_reached_comparison_matter_sign_all_bus` (`∀ b, f (0, b) = -f (1, b)`) forces UNCONDITIONALLY:
1. `x.2 ≠ y.2`,
2. **`2 ≤ rest`** (unconditionally eliminating `rest = 1` for EVERY cross-order `IGGI_A` chart!),
3. `∃ K f, (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b, f (0, b) = -f (1, b)) ∧ (K * ctx.ω.matrix).trace ≠ 0 ∧ ...`! -/
theorem ctx_strict_b2_cross_edge_bus_ne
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
    (x y : Label (Fin rest)) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0) :
    x.2 ≠ y.2 ∧ 2 ≤ rest ∧
      ∃ (K : Matter) (f : Qubit × Fin rest → ℂ),
        (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b, f (0, b) = -f (1, b)) ∧
        K.IsHermitian ∧ Commute K ctx.ω.matrix ∧ K * K * ctx.ω.matrix = ctx.ω.matrix ∧
        (K * ctx.ω.matrix).trace ≠ 0 ∧
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f := by
  obtain ⟨K, f, hf, hOpp, hKh, hKcomm, hKsq, hCmp⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  let Ktilde := involutionExt K hKh
  have hKth : Ktilde.IsHermitian := involutionExt_isHermitian K hKh
  have hKtsq : Ktilde * Ktilde = 1 := involutionExt_sq K hKh
  have hKtcomm : Commute Ktilde ctx.ω.matrix :=
    involutionExt_commute K hKh ctx.ω.matrix ctx.ω.positive.isHermitian hKcomm hKsq
  have hCmp' : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f := by
    rw [involutionExt_mul_eq K hKh ctx.ω.matrix hKsq]
    exact hCmp
  have hFxy : f x = f y := by
    by_contra hNe
    exact he (ctx_strict_H_zero_across_sign_sectors ctx H hH hk f hf Ktilde hKth hKtsq hKtcomm
      hCmp' x y hNe)
  have hBusNe : x.2 ≠ y.2 := by
    intro hEq
    have hxEq : x = (0, x.2) := Prod.ext hx rfl
    have hyEq : y = (1, x.2) := Prod.ext hy hEq.symm
    rw [hxEq, hyEq, hOpp x.2] at hFxy
    rcases hf (1, x.2) with h1 | hm1
    · rw [h1] at hFxy; norm_num at hFxy
    · rw [hm1] at hFxy; norm_num at hFxy
  have hRestGe2 : 2 ≤ rest := by
    by_contra hLt
    have hLe1 : rest ≤ 1 := by omega
    have hEq : x.2 = y.2 := Fin.ext (by omega)
    exact hBusNe hEq
  have hBiasNe : (K * ctx.ω.matrix).trace ≠ 0 := by
    intro h0
    exact ctx_strict_b2_not_isDiagonalB1 ctx H hH hd hn hk
      (ctx_zero_weighted_comparison_bias_isDiagonalB1 ctx (K * ctx.ω.matrix) f hCmp h0)
  exact ⟨hBusNe, hRestGe2, K, f, hf, hOpp, hKh, hKcomm, hKsq, hBiasNe, hCmp⟩

end ReachedComparisonOppositeSignBridge

/-! ## Section 5: Unified Round-2 Core Export & Consumer Returns into Module #133 (`11/1000`) -/

section UniformCoreExportAndConsumerReturn

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **Uniform Round-2 Signed Orbit-Capture Predicate (`HasUniformSignedOrbitCaptureOrMarkedEdge`):**
Strictly extends Module #151's `HasSignedClockCaptureOrMarkedEdge` using ONLY `ctx.G`'s guaranteed
pure generators (`wordLetters, D, 1, mul, adj`, ZERO standalone `D_A`/`D_B`!):
- **Arm 0:** All Round-1 signed clock-capture / marked-edge / `S1` / `S2` / `S3` exits,
- **Arm 1 (`PosDef`):** Any positive-definite matrix `A.PosDef` in `operatorKernelSpan ctx`,
- **Arm 2 (Missing-Edge Scalar-Pop / `T^k`):** Any admitted `W ∈ ctx.G` (e.g., `ctx.T ^ 2` on `AdvF_fixed_f`),
  missing edge `H j i = 0`, and output `r` with `(matterBlock W r j)ᴴ * matterBlock W r i = c • 1` (`c ≠ 0`),
- **Arm 3 (Burnside Non-Commuting Pair):** Site-A or Site-B non-commuting commutator images in `operatorKernelSpan ctx`,
- **Arm 4 (Universal 2-Site `D^n * W - W` Orbit Capture):** Any finite family of admitted 2-site words `W`,
  temporal powers `n`, and kernel probes `X` whose `twoSiteClockOrbitSpan` hits a `PosDef` matrix,
  4-dim eigenbasis slice (`B` or `A`), or Burnside non-commuting pair (`A` or `B`). -/
def HasUniformSignedOrbitCaptureOrMarkedEdge (ctx : QuantumContext B)
    (H : BusMat B) (x y : Label B) (wordLetters : List (LocalLetter B)) : Prop :=
  HasSignedClockCaptureOrMarkedEdge ctx x y wordLetters ∨
  (∃ A : Matter, A.PosDef ∧ A ∈ operatorKernelSpan ctx) ∨
  (∃ (W : Gate B) (i j r : Label B) (c : ℂ),
    W ∈ ctx.G ∧ i ≠ j ∧ H j i = 0 ∧ c ≠ 0 ∧
    (matterBlock W r j)ᴴ * matterBlock W r i = c • (1 : Matter)) ∨
  (∃ K₁ K₂ : QMat, K₁ * K₂ ≠ K₂ * K₁ ∧
    (∀ M : Matter, (K₁ ⊗ₖ (1 : QMat)) * M - M * (K₁ ⊗ₖ (1 : QMat)) ∈ operatorKernelSpan ctx) ∧
    (∀ M : Matter, (K₂ ⊗ₖ (1 : QMat)) * M - M * (K₂ ⊗ₖ (1 : QMat)) ∈ operatorKernelSpan ctx)) ∨
  (∃ K₁ K₂ : QMat, K₁ * K₂ ≠ K₂ * K₁ ∧
    (∀ M : Matter, ((1 : QMat) ⊗ₖ K₁) * M - M * ((1 : QMat) ⊗ₖ K₁) ∈ operatorKernelSpan ctx) ∧
    (∀ M : Matter, ((1 : QMat) ⊗ₖ K₂) * M - M * ((1 : QMat) ⊗ₖ K₂) ∈ operatorKernelSpan ctx)) ∨
  (∃ (k : ℕ) (W : Fin k → Gate B) (n : Fin k → ℕ) (X : Fin k → BusMat B),
    (∀ i, W i ∈ ctx.G) ∧
    (∀ i, InQuantumShadowKernel ctx.ω.matrix ctx.T (X i)) ∧
    ((∃ A : Matter, A.PosDef ∧ A ∈ twoSiteClockOrbitSpan ctx W n X) ∨
     (∃ (U : QMat) (lam : Qubit → ℂ),
       Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Uᴴ * relativeClockB ctx * U = Matrix.diagonal lam ∧ lam 0 ≠ lam 1 ∧
       ∀ A : QMat, A ⊗ₖ eigenUnit U 1 0 ∈ twoSiteClockOrbitSpan ctx W n X) ∨
     (∃ (U : QMat) (lam : Qubit → ℂ),
       Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Uᴴ * relativeClockA ctx * U = Matrix.diagonal lam ∧ lam 0 ≠ lam 1 ∧
       ∀ A : QMat, eigenUnit U 1 0 ⊗ₖ A ∈ twoSiteClockOrbitSpan ctx W n X) ∨
     (∃ K₁ K₂ : QMat, K₁ * K₂ ≠ K₂ * K₁ ∧
       (∀ M : Matter, (K₁ ⊗ₖ (1 : QMat)) * M - M * (K₁ ⊗ₖ (1 : QMat)) ∈ twoSiteClockOrbitSpan ctx W n X) ∧
       (∀ M : Matter, (K₂ ⊗ₖ (1 : QMat)) * M - M * (K₂ ⊗ₖ (1 : QMat)) ∈ twoSiteClockOrbitSpan ctx W n X)) ∨
     (∃ K₁ K₂ : QMat, K₁ * K₂ ≠ K₂ * K₁ ∧
       (∀ M : Matter, ((1 : QMat) ⊗ₖ K₁) * M - M * ((1 : QMat) ⊗ₖ K₁) ∈ twoSiteClockOrbitSpan ctx W n X) ∧
       (∀ M : Matter, ((1 : QMat) ⊗ₖ K₂) * M - M * ((1 : QMat) ⊗ₖ K₂) ∈ twoSiteClockOrbitSpan ctx W n X))))

/-- **CORE ROUND-2 EXPORT (`iggi_cross_signed_clock_uniform_capture`):**
Directly discharges **`False`** on ANY strict-B2 cross-order `QuantumContext B` (arbitrary finite
nonempty `B`, singular OR faithful `ω`, IG or GI) satisfying
`HasUniformSignedOrbitCaptureOrMarkedEdge ctx H x y wordLetters`. -/
theorem iggi_cross_signed_clock_uniform_capture (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (wordLetters : List (LocalLetter B)) (hTWord : localCircuit wordLetters = ctx.T)
    (hCap : HasUniformSignedOrbitCaptureOrMarkedEdge ctx H x y wordLetters) :
    False := by
  rcases hCap with
    hR1 |
    ⟨A, hPos, hA⟩ |
    ⟨W, i, j, r, c, hW, hij, hMiss, hc, hProp⟩ |
    ⟨K₁, K₂, hNC, h1, h2⟩ |
    ⟨K₁, K₂, hNC, h1, h2⟩ |
    ⟨_, W, n, X, hW, hX, hHit⟩
  · exact iggi_cross_signed_clock_capture ctx H hH hd hn hk x y hx hy he wordLetters hTWord hR1
  · exact ctx_false_of_posDef_in_operatorKernelSpan ctx A hPos hA
  · exact ctx_false_of_missing_edge_block_proportional_unit ctx H hk W hW i j r hij hMiss c hc hProp
  · exact ctx_false_of_noncommuting_commutators_in_operatorKernelSpan_A ctx K₁ K₂ hNC h1 h2
  · exact ctx_false_of_noncommuting_commutators_in_operatorKernelSpan_B ctx K₁ K₂ hNC h1 h2
  · exact ctx_false_of_two_site_signed_clock_orbit_capture ctx W hW n X hX hHit

/-- **DIRECT CHART-LEVEL CONSUMER RETURN TO MODULE #133 (`11/1000`):**
Upgrades `DoubleFaceSpectral.lean:quantum_strict_b2_r2_iggi_cross_not_gie_of_doubleFace_primal_or_spectral`
on the exact same extracted chart so that EITHER `HasUniformSignedOrbitCaptureOrMarkedEdge` (returning
`False` directly) OR the checked double-face primal/spectral exit discharges
`¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`. -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_signed_clock_uniform_or_doubleFace_spectral
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (wordLetters : List (LocalLetter (Fin rest))) (hTWord : localCircuit wordLetters = ctx.T)
    (H : BusMat (Fin rest)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label (Fin rest)) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hCaptureOrSpectral :
      HasUniformSignedOrbitCaptureOrMarkedEdge ctx H x y wordLetters ∨
      (∀ (f : Qubit × Fin rest → ℂ) (Ktilde : Matter),
        (∀ i, f i = 1 ∨ f i = -1) →
        Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
          (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        (∀ i j : Qubit × Fin rest, f i ≠ f j → H i j = 0) →
        ∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
        ∀ s : ℂ, (s = 1 ∨ s = -1) →
          (∀ P R : Matter,
            P.IsHermitian → P * P = P → P * ctx.ω.matrix * P = ctx.ω.matrix →
            R.IsHermitian → R * R = R →
            R * Classification.partialTranspose ctx.ω.matrix * R =
              Classification.partialTranspose ctx.ω.matrix →
            ∀ z : Label (Fin rest) → ℂ,
              (∀ i : Label (Fin rest), f i ≠ s → z i = 0) →
              (∑ i : Label (Fin rest), star (z i) * z i = 1) →
              ∀ σ : Matter, σ.PosSemidef → (Classification.partialTranspose σ).PosSemidef →
                P * σ * P = σ →
                R * Classification.partialTranspose σ * R = Classification.partialTranspose σ →
                (∀ F ∈ fullPrepAnnihilator ctx f Ktilde, (F * σ).trace.re = 0) →
                0 ≤ (shiftedPTPullback ctx v z * σ).trace.re) ∨
          ((∀ i : {i : Label (Fin rest) // f i = s}, 0 ≤ shiftedPencilDiag ctx v i.1) ∧
           (∀ i j : {i : Label (Fin rest) // f i = s},
             shiftedPencilDiag ctx v i.1 = 0 →
             (shiftedPencilBeta ctx H v : ℂ) * H i.1 j.1 = 0) ∧
           (∀ k : {i : Label (Fin rest) // f i = s},
             0 ≤ 1 + shiftedPencilBeta ctx H v *
               (congruenceNormalizedH_isHermitian
                 (fun i : {i : Label (Fin rest) // f i = s} => shiftedPencilDiag ctx v i.1)
                 (hH.submatrix Subtype.val)).eigenvalues k)))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  rcases hCaptureOrSpectral with hCap | hSpec
  · exact (iggi_cross_signed_clock_uniform_capture ctx H hH hd hn hk x y hx hy he wordLetters
      hTWord hCap).elim
  · exact quantum_strict_b2_r2_iggi_cross_not_gie_of_doubleFace_primal_or_spectral
      kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut hSpec

/-- **SAME-LAYOUT UNIFIED ROUND-2 MASTER (`V2.V.ROWS.Q.2.IGGI_A`):**
Extracts the `.quantum` model ONCE via `quantum_model_to_context_full_alphabet_with_order`
(`DoubleFaceSpectral.lean:104`), automatically supplies the unconditional reached-comparison
opposite-sign invariants (`2 ≤ rest`, `x.2 ≠ y.2`, `Tr(K ω) ≠ 0`, and order-projected off-diagonal
orthogonality `P_c(T; i, j) * ω = 0`) to the branch obligation, and discharges
`¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` across ALL proved exits
(`HasUniformSignedOrbitCaptureOrMarkedEdge`, Module #138 `U1/U2/U3`, and Module #133 `Exit CS`)
while keeping the exact remaining uniform arbitrary-word obligation explicitly visible (zero FS1 hiding!). -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_signed_clock_uniform_master
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ {rest : ℕ} (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ (H : BusMat (Fin rest)),
          H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
          (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
            (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
          ∃ (x y : Label (Fin rest)), x.1 = 0 ∧ y.1 = 1 ∧ H x y ≠ 0 ∧
          (x.2 ≠ y.2 → 2 ≤ rest →
           (HasUniformSignedOrbitCaptureOrMarkedEdge ctx H x y wordLetters ∨
            (HasRowFactoredBob ctx.T ∨ HasRowFactoredAlice ctx.T) ∨
            ((∀ a b, matterClockSliceSubspace ctx a b = ⊤) ∧
             7 ≤ Module.finrank ℂ (crossRectangleImage ctx) ∧
             ∃ wordA wordB : List (LocalLetter (Fin rest)),
               wordLetters = wordA ++ wordB ∧
               (∀ l ∈ wordA, ∃ g, l = LocalLetter.siteA g) ∧
               (∀ l ∈ wordB, ∃ g, l = LocalLetter.siteB g)) ∨
            ((∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤) ∧
             7 ≤ Module.finrank ℂ (crossRectangleImage ctx.swap) ∧
             ∃ wordB wordA : List (LocalLetter (Fin rest)),
               wordLetters = wordB ++ wordA ∧
               (∀ l ∈ wordB, ∃ g, l = LocalLetter.siteB g) ∧
               (∀ l ∈ wordA, ∃ g, l = LocalLetter.siteA g)) ∨
            (∀ g, LocalLetter.siteB g ∈ wordLetters → IsBusFactoredSiteLetter g) ∨
            (∀ g, LocalLetter.siteA g ∈ wordLetters → IsBusFactoredSiteLetter g) ∨
            (∀ (f : Qubit × Fin rest → ℂ) (Ktilde : Matter),
              (∀ i, f i = 1 ∨ f i = -1) →
              Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
              reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
                (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
              (∀ i j : Qubit × Fin rest, f i ≠ f j → H i j = 0) →
              ∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
              ∀ s : ℂ, (s = 1 ∨ s = -1) →
                HasContractiveFactorization ctx f s v)))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, hOrder, ctx, _, wordLetters, temporalLetters,
    hω, _, _, _, _, hWordMem, hTempMem, hTWord, hDWord, hT, hOutEq⟩ :=
    quantum_model_to_context_full_alphabet_with_order kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨H, hH, hd, hn, hk, x, y, hx, hy, he, hCaseFn⟩ :=
    hBranch hrest e hOrder ctx wordLetters temporalLetters hω hWordMem hTempMem hTWord hDWord hT
  have ⟨hBusNe, hRestGe2, _⟩ :=
    ctx_strict_b2_cross_edge_bus_ne kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk x y hx hy he
  let ρ : Density (Qubit × Fin rest) := m.point.mediator.reindex e
  have hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix := hOutEq.symm
  rcases hCaseFn hBusNe hRestGe2 with hCap | hU1 | hU2A | hU2B | hU3A | hU3B | hContr
  · exact (iggi_cross_signed_clock_uniform_capture ctx H hH hd hn hk x y hx hy he wordLetters
      hTWord hCap).elim
  · exact quantum_strict_b2_r2_iggi_cross_not_gie_of_hasRowFactoredBob_or_Alice
      kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut hU1
  · obtain ⟨hFullA, hrA, wordA, wordB, hSplit, hOnlyA, hOnlyB⟩ := hU2A
    have hMemB : ∀ l ∈ wordB, l.toMatrix ∈ ctx.G := fun l hl =>
      hWordMem l (hSplit ▸ List.mem_append_right wordA hl)
    have hTApp : ctx.T = localCircuit (wordA ++ wordB) := by rw [← hSplit, hTWord]
    exact quantum_strict_b2_r2_iggi_cross_not_gie_of_IG_separated_word
      kappa m hB hG hBg e hOrder ctx hω hT wordA wordB hOnlyA hOnlyB hMemB hTApp
      H hH hd hn hk hFullA hrA x y hx hy he ρ hOut
  · obtain ⟨hFullB, hrB, wordB, wordA, hSplit, hOnlyB, hOnlyA⟩ := hU2B
    have hMemA : ∀ l ∈ wordA, l.toMatrix ∈ ctx.G := fun l hl =>
      hWordMem l (hSplit ▸ List.mem_append_right wordB hl)
    have hTApp : ctx.T = localCircuit (wordB ++ wordA) := by rw [← hSplit, hTWord]
    exact quantum_strict_b2_r2_iggi_cross_not_gie_of_GI_separated_word
      kappa m hB hG hBg e hOrder ctx hω hT wordB wordA hOnlyB hOnlyA hMemA hTApp
      H hH hd hn hk hFullB hrB x y hx hy he ρ hOut
  · exact quantum_strict_b2_r2_iggi_cross_not_gie_of_busFactored_siteB_interleaved
      kappa m hB hG hBg e hOrder ctx hω hT wordLetters hTWord.symm hU3A H hH hd hn hk ρ hOut
  · exact quantum_strict_b2_r2_iggi_cross_not_gie_of_busFactored_siteA_interleaved
      kappa m hB hG hBg e hOrder ctx hω hT wordLetters hTWord.symm hU3B H hH hd hn hk ρ hOut
  · exact quantum_strict_b2_r2_iggi_cross_not_gie_of_contractive_factorization
      kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut hContr

end UniformCoreExportAndConsumerReturn

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGISignedClockUniform
