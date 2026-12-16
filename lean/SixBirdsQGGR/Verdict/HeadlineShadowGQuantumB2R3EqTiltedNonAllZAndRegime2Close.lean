import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedRegimeFinish

/-!
# Regime-1 `edgeCount = 2` Same-Order Split Elimination, Single-Edge Cross-Order `S₀` Dual
Commutant PPT Closure, Regime-2 `¬P01` & `edgeCount ≥ 3` Bare-Subset `orderProj 0` Transport,
and Regime-3 `edgeCount = 2` Same-Order Closure for `V2.V.ROWS.Q.3.EQ_TILTED`

Route: `ROUTE-B2-R3-EQTILTED-SIGNED-MIXED-WORD-KERNEL-CAPTURE`
Wave:  `WAVE-20261202F-EQTILTED-NONALLZ-AND-REGIME23-CLOSE-NEON`

Strictly additive thin child module importing frozen Module #186
(`HeadlineShadowGQuantumB2R3EqTiltedRegimeFinish.lean`) ONLY, across arbitrary finite nonempty
bus `B`, both faithful and singular preparations `ω`, ZERO edits to frozen upstream modules,
ZERO extra axioms:

1. **Section 1 — Universal Regime-2 `¬P01` Law & Strict-B2 Subset-Projection Support Rigidity:**
   - `eq_tilted_not_P01_of_P00_or_P11`: From `ctx.hTO_not_prop.1` and `pauliZ ^ 2 = 1` alone,
     `P00 ∨ P11 → ¬P01` unconditionally across all bus sizes and edge counts.
   - `eq_tilted_regime2_cross_non_edge_zero`: In all of Regime 2 (`P00 ∨ P11`), every Alice gate
     `g ∈ ctx.G` satisfies `siteBlock (gᴴ * (O ⊗ 1) * g) i j = 0` on every cross-order non-edge.
   - `eq_tilted_matterMarginalA_diag_half`: `(matterMarginalA ctx.ω.matrix) 0 0 = 1/2` and `1 1 = 1/2`.
   - Universal subset-commutant projection extraction (`eq_tilted_subset_comm_gives_strictB2L_proj`)
     and exact trace-rank rigidity (`strictB2L_proj_t_zero_of_trace_lt_edgeCount`: `n < edgeCount → t = 0`).

2. **Section 2 — `edgeCount = 2` Same-Order Split Elimination (Regime 1 & Regime 3, ZERO `hClockB`!):**
   - `eq_tilted_zeroOffPhase_edge2_split_single_order_false`: When both edges lie in the same order
     `c` with `¬P_{cc}`, `g * D` at `O_A = pauliZ` on `X_diff` eliminates `LB_c` identically and
     forces `(LA c)ᴴ Z (LA c) ∈ ℂ • Z`, contradicting `¬P_{cc}` unconditionally!
   - `eq_tilted_zeroOffPhase_edge2_split_clock_collinear`: When `e ⊆ ord 0` and `f ⊆ ord 1`,
     `D^k * g` at `O_A = LA_0^k Z (LA_0^k)ᴴ` kills the `ord 0` (`LB_0^k`) term identically via
     `M_B(Z) = 0`, yielding a 100% `LB`-free equatorial-collinearity obstruction on
     `W_k := ((LA_1^k)ᴴ LA_0^k) Z ((LA_0^k)ᴴ LA_1^k)` (`W_1 0 1 * star (W_2 0 1) = star (W_1 0 1) * W_2 0 1`)!
   - Immediate closures:
     - `false_of_eq_tilted_regime1_edge2_single_order` (100% UNCONDITIONAL — ZERO `hBareAll`, ZERO `hAllZ`!),
     - `false_of_eq_tilted_regime1_edge2_all_sameOrder_of_clock_noncollinear` (ZERO `hBareAll`, ZERO `hAllZ`, ZERO `g`-premise!),
     - `false_of_eq_tilted_regime3_edge2_single_order_of_zeroCrossOff` / `_of_dual` &
       `false_of_eq_tilted_regime3_edge2_all_sameOrder_of_dual_noncollinear` (closes the missing
       `edgeCount = 2` same-order Regime-3 branch!).

3. **Section 3 — Regime-1 `edgeCount = 1` Cross-Order NON-`all_Z` `orderZeroEdgeAntiDual` (`S₀`) PPT Closure:**
   - `orderZeroEdgeAntiDual ctx h g u v := h.H u v • (orderZeroCrossDual ctx g u v)ᴴ - h.H v u • orderZeroCrossDual ctx g u v`.
   - `eq_tilted_edge1_crossOrder_S0_commutes_clock_pow`: Proves `S₀.trace = 0` (from `hAnn_pop(g, m, X_anti)`
     summed over `m.1 = 0`) and `Commute S₀ (((ctx.LA 1) ^ k)ᴴ * (ctx.LA 0) ^ k)` (100% `LB`-free!).
   - `eq_tilted_edge1_crossOrder_S0_zero_of_noncomm_UA12`: `[UA₁, UA₂] ≠ 0 → S₀ = 0`.
   - `eq_tilted_regime1_edge1_crossOrder_ppt_of_S0_detects`: Native full-cone `IsPPT` without `all_Z`
     or `hSymAll` whenever `[UA₁, UA₂] ≠ 0` and `S₀ = 0` detects edge symmetry!

4. **Section 4 — Regime-2 (`P00 ∨ P11`) `hAllSame` `edgeCount ≥ 3` Bare-Subset `orderProj 0` Transport:**
   - `eq_tilted_regime2_allSame_localA_orderZero_inStrictB2L` (ALL `edgeCount`, `P00 ∨ P11`).
   - `eq_tilted_regime2_strict_allSame_ge3_orderZero_bare_subset`: Under `3 ≤ h.edgeCount`,
     `hAllSame`, and `(P00 ∧ ¬P11) ∨ (¬P00 ∧ P11)`, every Alice gate `gA ∈ ctx.G` maps
     `siteSupport (orderZeroSet B)` to a bare subset `siteSupport S₀` (ZERO `ZeroOffPhaseA`, ZERO `all_Z`!).
   - `false_of_eq_tilted_regime2_strict_allSame_ge3_pureAlice`,
     `false_of_eq_tilted_regime2_strict_allSame_ge3_monomialBob_depth2`, and
     `false_of_eq_tilted_regime2_strict_allSame_ge3_alice_compUnion_word` (discharges Bob letters automatically!).

5. **Section 5 — Unified Round-8 Consumer (`quantum_strict_b2_r3_eq_tilted_nonallz_and_regime2_not_gie`):**
   - Strictly shrinks `hCtx` relative to frozen Module #186
     (`quantum_strict_b2_r3_eq_tilted_regime_finish_not_gie`).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedNonAllZAndRegime2Close

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2Master
open HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqMatchCloseAll HeadlineShadowGQuantumB2R3EqMatchComplete
open HeadlineShadowGQuantumB2R3EqMatchFinal HeadlineShadowGQuantumB2R3EqMatchFinish
open HeadlineShadowGQuantumB2R3EqMatchZControl
open HeadlineShadowGQuantumB2R3EqTiltedCloseAll
open HeadlineShadowGQuantumB2R3EqTiltedEdgeGram
open HeadlineShadowGQuantumB2R3EqTiltedSignedOrbit
open HeadlineShadowGQuantumB2R3EqTiltedNonPureClose
open HeadlineShadowGQuantumB2R3EqTiltedPacketGram
open HeadlineShadowGQuantumB2R3EqTiltedMixedWordCapture
open HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose
open HeadlineShadowGQuantumB2R3EqTiltedTemporalCapture
open HeadlineShadowGQuantumB2R3EqTiltedLetterListClose
open HeadlineShadowGQuantumB2R3EqTiltedUniformOrbitClose
open HeadlineShadowGQuantumB2R3EqTiltedRegimeClose
open HeadlineShadowGQuantumB2R3EqTiltedRegimeFinish
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private trace_mul_partialTraceRight from
  SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open private liftA_mem_swap_iff swap_kernel small_component_vertices
  monomial_columns_of_empty_split from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private MovesMatchingComponents tilted_moves_components_of_active_alphabet
  word_moves_whole_supports siteSupport diagonal_projector_is_support
  siteBlock liftA_heisenberg_tensor_entry trace_tensor_slice kron_one_left_injective
  three_edges_have_two from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private siteA_monomial_of_two_edges from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private PhasePair PhasePair.comp PhasePair.u PhasePair.v PhasePair.distinct
  PhasePair.edge PhasePair.vertices busProj pairProj onSite phasePair_of_card_two
  rayOuter tilted_same_site_moves_two_edges
  PairRayTransport PairRayTransport.v0 PairRayTransport.v1 PairRayTransport.w0 PairRayTransport.w1
  PairRayTransport.U0 PairRayTransport.U1 PairRayTransport.u0 PairRayTransport.u1
  PairRayTransport.nv0 PairRayTransport.nv1 PairRayTransport.nw0 PairRayTransport.nw1
  PairRayTransport.v0supp PairRayTransport.w0supp PairRayTransport.w1supp
  PairRayTransport.in0 PairRayTransport.in1 PairRayTransport.gate0 PairRayTransport.gate1
  pair_ray_matter_block from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll
open private qubit_eq_zero_or_one from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose
open private sharedTemporalOp_entry eq_tilted_annihilator_mem_span_pauliZ from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedLetterListClose
open private siteGate_comm_qubit_eq_onSite from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedUniformOrbitClose
open private trace_localLiftA_mul_D_single from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedRegimeClose
open private sharedTemporalOp_pow compSet_eq_of_mem compSet_edge_mem compSet_mem_self
  qubit_diag_conj_pauliZ qubit_off_conj_pauliZ from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedRegimeFinish

private abbrev Bus (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (M : Type) := CMatrix (Whole M) (Whole M)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Universal Regime-2 `¬P01` Law, Equatorial Marginal & Strict-B2 Support Rigidity -/

section Section1UniversalRegime2AndSupportRigidity

private lemma pauliZ_sq : (pauliZ : QMat) * pauliZ = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliZ_herm : (pauliZ : QMat)ᴴ = pauliZ := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliZ, Matrix.conjTranspose_apply]

private lemma pauliZ_ne_zero : (pauliZ : QMat) ≠ 0 := by
  intro h0
  have := congrFun (congrFun h0 0) 0
  simp [pauliZ] at this

private lemma kronecker_sub {α β γ δ : Type*} (A : CMatrix α β) (B₁ B₂ : CMatrix γ δ) :
    A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply]
  ring

private lemma ptr_smul {α β : Type*} [Fintype β] (c : ℂ) (M : CMatrix (α × β) (α × β)) :
    partialTraceRight (c • M) = c • partialTraceRight M := by
  ext a b
  simp only [partialTraceRight, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

private lemma pauliZ_orth_sliceA (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (OB : QMat) :
    (pauliZ * sliceA_r3 ctx.ω.matrix OB).trace = 0 := by
  have hEq : sliceA_r3 ctx.ω.matrix OB 0 0 = sliceA_r3 ctx.ω.matrix OB 1 1 :=
    (h.sliceA (sliceA_r3 ctx.ω.matrix OB)).mp ⟨OB, rfl⟩
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, zero_mul, add_zero, zero_add, neg_mul]
  rw [hEq]; ring

/-- **UNIVERSAL REGIME-2 `¬P01` LAW (100% UNCONDITIONAL, ALL BUS SIZES & EDGE COUNTS):**
Whenever either `ctx.LA 0` or `ctx.LA 1` normalizes `pauliZ` (`P00 ∨ P11`), the cross-order clock
product `(ctx.LA 0)ᴴ * pauliZ * ctx.LA 1` CANNOT lie in `ℂ • pauliZ` (`¬P01`) — proved directly
from `ctx.hTO_not_prop.1` (`∀ μ, ctx.LA 0 ≠ μ • ctx.LA 1`) and `pauliZ ^ 2 = 1`! -/
theorem eq_tilted_not_P01_of_P00_or_P11
    (ctx : QuantumContext B)
    (hP : (∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
          (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ)) :
    ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ := by
  intro w1 h01
  have hU0L : (ctx.LA 0)ᴴ * ctx.LA 0 = 1 := (ctx.hLA_unit 0).1
  have hU0R : ctx.LA 0 * (ctx.LA 0)ᴴ = 1 := (ctx.hLA_unit 0).2
  have hU1L : (ctx.LA 1)ᴴ * ctx.LA 1 = 1 := (ctx.hLA_unit 1).1
  have hU1R : ctx.LA 1 * (ctx.LA 1)ᴴ = 1 := (ctx.hLA_unit 1).2
  have hw1_ne : w1 ≠ 0 := by
    intro hw0
    rw [hw0, zero_smul] at h01
    have hZ0 : (pauliZ : QMat) = 0 := by
      calc (pauliZ : QMat) = (ctx.LA 0 * (ctx.LA 0)ᴴ) * pauliZ * (ctx.LA 1 * (ctx.LA 1)ᴴ) := by
            rw [hU0R, hU1R, Matrix.one_mul, Matrix.mul_one]
        _ = ctx.LA 0 * ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 1) * (ctx.LA 1)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h01, Matrix.mul_zero, Matrix.zero_mul]
    exact pauliZ_ne_zero hZ0
  rcases hP with ⟨w0, h00⟩ | ⟨w2, h11⟩
  · have hZLA0 : pauliZ * ctx.LA 0 = w0 • (ctx.LA 0 * pauliZ) := by
      calc pauliZ * ctx.LA 0 = (ctx.LA 0 * (ctx.LA 0)ᴴ) * pauliZ * ctx.LA 0 := by
            rw [hU0R, Matrix.one_mul]
        _ = ctx.LA 0 * ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) := by simp only [Matrix.mul_assoc]
        _ = ctx.LA 0 * (w0 • pauliZ) := by rw [h00]
        _ = w0 • (ctx.LA 0 * pauliZ) := by rw [Matrix.mul_smul]
    have hZLA1 : pauliZ * ctx.LA 1 = w1 • (ctx.LA 0 * pauliZ) := by
      calc pauliZ * ctx.LA 1 = (ctx.LA 0 * (ctx.LA 0)ᴴ) * pauliZ * ctx.LA 1 := by
            rw [hU0R, Matrix.one_mul]
        _ = ctx.LA 0 * ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 1) := by simp only [Matrix.mul_assoc]
        _ = ctx.LA 0 * (w1 • pauliZ) := by rw [h01]
        _ = w1 • (ctx.LA 0 * pauliZ) := by rw [Matrix.mul_smul]
    have hProp : ctx.LA 0 = (w0 / w1) • ctx.LA 1 := by
      have hMul : w1 • (pauliZ * ctx.LA 0) = w0 • (pauliZ * ctx.LA 1) := by
        rw [hZLA0, hZLA1, smul_smul, smul_smul, mul_comm]
      have hLeft := congrArg (fun M => pauliZ * M) hMul
      dsimp only at hLeft
      simp only [Matrix.mul_smul, ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul] at hLeft
      calc ctx.LA 0 = (w1⁻¹ * w1) • ctx.LA 0 := by rw [inv_mul_cancel₀ hw1_ne, one_smul]
        _ = w1⁻¹ • (w1 • ctx.LA 0) := by rw [smul_smul]
        _ = w1⁻¹ • (w0 • ctx.LA 1) := by rw [hLeft]
        _ = (w0 / w1) • ctx.LA 1 := by rw [smul_smul, div_eq_inv_mul, mul_comm]
    exact ctx.hTO_not_prop.1 (w0 / w1) hProp
  · have h10 : (ctx.LA 1)ᴴ * pauliZ * ctx.LA 0 = star w1 • pauliZ := by
      have hAdj := congrArg Matrix.conjTranspose h01
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_smul, pauliZ_herm, Matrix.mul_assoc] at hAdj
      simpa only [← Matrix.mul_assoc] using hAdj
    have hZLA1 : pauliZ * ctx.LA 1 = w2 • (ctx.LA 1 * pauliZ) := by
      calc pauliZ * ctx.LA 1 = (ctx.LA 1 * (ctx.LA 1)ᴴ) * pauliZ * ctx.LA 1 := by
            rw [hU1R, Matrix.one_mul]
        _ = ctx.LA 1 * ((ctx.LA 1)ᴴ * pauliZ * ctx.LA 1) := by simp only [Matrix.mul_assoc]
        _ = ctx.LA 1 * (w2 • pauliZ) := by rw [h11]
        _ = w2 • (ctx.LA 1 * pauliZ) := by rw [Matrix.mul_smul]
    have hZLA0 : pauliZ * ctx.LA 0 = star w1 • (ctx.LA 1 * pauliZ) := by
      calc pauliZ * ctx.LA 0 = (ctx.LA 1 * (ctx.LA 1)ᴴ) * pauliZ * ctx.LA 0 := by
            rw [hU1R, Matrix.one_mul]
        _ = ctx.LA 1 * ((ctx.LA 1)ᴴ * pauliZ * ctx.LA 0) := by simp only [Matrix.mul_assoc]
        _ = ctx.LA 1 * (star w1 • pauliZ) := by rw [h10]
        _ = star w1 • (ctx.LA 1 * pauliZ) := by rw [Matrix.mul_smul]
    have hw2_ne : w2 ≠ 0 := by
      intro hw0
      rw [hw0, zero_smul] at h11
      have hZ0 : (pauliZ : QMat) = 0 := by
        calc (pauliZ : QMat) = (ctx.LA 1 * (ctx.LA 1)ᴴ) * pauliZ * (ctx.LA 1 * (ctx.LA 1)ᴴ) := by
              rw [hU1R, Matrix.one_mul, Matrix.mul_one]
          _ = ctx.LA 1 * ((ctx.LA 1)ᴴ * pauliZ * ctx.LA 1) * (ctx.LA 1)ᴴ := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [h11, Matrix.mul_zero, Matrix.zero_mul]
      exact pauliZ_ne_zero hZ0
    have hProp : ctx.LA 0 = (star w1 / w2) • ctx.LA 1 := by
      have hMul : w2 • (pauliZ * ctx.LA 0) = star w1 • (pauliZ * ctx.LA 1) := by
        rw [hZLA0, hZLA1, smul_smul, smul_smul, mul_comm]
      have hLeft := congrArg (fun M => pauliZ * M) hMul
      dsimp only at hLeft
      simp only [Matrix.mul_smul, ← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul] at hLeft
      calc ctx.LA 0 = (w2⁻¹ * w2) • ctx.LA 0 := by rw [inv_mul_cancel₀ hw2_ne, one_smul]
        _ = w2⁻¹ • (w2 • ctx.LA 0) := by rw [smul_smul]
        _ = w2⁻¹ • (star w1 • ctx.LA 1) := by rw [hLeft]
        _ = (star w1 / w2) • ctx.LA 1 := by rw [smul_smul, div_eq_inv_mul, mul_comm]
    exact ctx.hTO_not_prop.1 (star w1 / w2) hProp

/-- **UNIVERSAL REGIME-2 CROSS-ORDER NON-EDGE VANISHING (100% UNCONDITIONAL):**
In ALL of Regime 2 (`P00 ∨ P11`), every admitted Alice gate `g ∈ ctx.G` has identically zero
Heisenberg block on every cross-order non-edge `(i, j)` (`i.1 ≠ j.1 ∧ h.H i j = 0`). -/
theorem eq_tilted_regime2_cross_non_edge_zero
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hP : (∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
          (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ))
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (O : QMat)
    (i j : Bus B) (hCross : i.1 ≠ j.1) (hOff : h.H i j = 0) :
    siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j = 0 := by
  have hNot01 := eq_tilted_not_P01_of_P00_or_P11 ctx hP
  have hij : i ≠ j := fun eq => hCross (congrArg Prod.fst eq)
  refine eq_tilted_off_edge_siteBlock_zero_of_clock_not_Z ctx h g hg O i j hij hOff ?_
  intro w hw
  rcases qubit_eq_zero_or_one i.1 with hi | hi <;> rcases qubit_eq_zero_or_one j.1 with hj | hj
  · exact hCross (hi.trans hj.symm)
  · rw [hi, hj] at hw; exact hNot01 w hw
  · rw [hi, hj] at hw
    have hAdj := congrArg Matrix.conjTranspose hw
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, pauliZ_herm, Matrix.mul_assoc] at hAdj
    exact hNot01 (star w) (by simpa only [← Matrix.mul_assoc] using hAdj)
  · exact hCross (hi.trans hj.symm)

/-- **EQUATORIAL ALICE MARGINAL DIAGONAL IDENTITY:**
In any `EquatorialTiltedMatchingContext`, `matterMarginalA ctx.ω.matrix` has diagonal `(1/2, 1/2)`. -/
theorem eq_tilted_matterMarginalA_diag_half
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx) :
    matterMarginalA ctx.ω.matrix 0 0 = (1 / 2 : ℂ) ∧
    matterMarginalA ctx.ω.matrix 1 1 = (1 / 2 : ℂ) := by
  have hEq : matterMarginalA ctx.ω.matrix 0 0 = matterMarginalA ctx.ω.matrix 1 1 := by
    have hSlice : matterMarginalA ctx.ω.matrix = sliceA_r3 ctx.ω.matrix (1 : QMat) := by
      ext a1 a2
      simp [matterMarginalA, sliceA_r3, Matrix.one_apply]
    rw [hSlice]
    exact (h.sliceA (sliceA_r3 ctx.ω.matrix 1)).mp ⟨1, rfl⟩
  have hTr : matterMarginalA ctx.ω.matrix 0 0 + matterMarginalA ctx.ω.matrix 1 1 = 1 := by
    have h1 : (matterMarginalA ctx.ω.matrix).trace = 1 := by
      change (partialTraceRight ctx.ω.matrix).trace = 1
      rw [← Matrix.one_mul (partialTraceRight ctx.ω.matrix), trace_mul_partialTraceRight,
        Matrix.one_kronecker_one, Matrix.one_mul, ctx.ω.trace_one]
    simpa [Matrix.trace, Fin.sum_univ_two] using h1
  constructor
  · linear_combination (hTr + hEq) / 2
  · linear_combination (hTr - hEq) / 2

/-- Universal subset-commutant projection extraction: whenever `siteBlock (gᴴ * (O ⊗ 1) * g) m1 m2 = 0`
across the cut `(S, Sᶜ)`, `g * siteSupport S * gᴴ = onSite Q` for a Hermitian idempotent
`Q = diag(d) + t • h.H ∈ L(H)` of trace `S.card`. -/
private theorem eq_tilted_subset_comm_gives_strictB2L_proj
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (S : Finset (Bus B))
    (hCut : ∀ (O : QMat) (m1 m2 : Bus B),
      (m1 ∈ S ∧ m2 ∉ S ∨ m1 ∉ S ∧ m2 ∈ S) →
      siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) m1 m2 = 0) :
    ∃ (Q : CMatrix (Bus B) (Bus B)) (d : Bus B → ℝ) (t : ℝ),
      Q.IsHermitian ∧ Q * Q = Q ∧ Q.trace = (S.card : ℂ) ∧
      g * siteSupport S * gᴴ = onSite Q ∧
      Q = Matrix.diagonal (fun x => (d x : ℂ)) + (t : ℂ) • h.H := by
  have hgU : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgR : g * gᴴ = 1 := mul_eq_one_comm.mp hgU
  have hgH : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  have hSup (x y : Qubit × Bus B) :
      siteSupport S x y = if x.1 = y.1 ∧ x.2 = y.2 ∧ x.2 ∈ S then (1 : ℂ) else 0 := by
    rcases x with ⟨ax, mx⟩; rcases y with ⟨ay, my⟩
    simp only [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.diagonal_apply]
    by_cases ha : ax = ay <;> by_cases hm : mx = my <;> by_cases hs : mx ∈ S <;> simp [ha, hm, hs]
  have hCommP (O : QMat) :
      (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * siteSupport S =
      siteSupport S * (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) := by
    ext ⟨a1, m1⟩ ⟨a2, m2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hL :
        (∑ a : Qubit, ∑ m : Bus B,
          (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a1, m1) (a, m) *
            siteSupport S (a, m) (a2, m2)) =
        if m2 ∈ S then (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a1, m1) (a2, m2) else 0 := by
      rw [Finset.sum_eq_single a2]
      · rw [Finset.sum_eq_single m2]
        · rw [hSup]; simp
        · intro m _ hm; rw [hSup]; simp [hm]
        · intro hm; exact (hm (Finset.mem_univ m2)).elim
      · intro a _ ha; refine Finset.sum_eq_zero fun m _ => by rw [hSup]; simp [ha]
      · intro ha; exact (ha (Finset.mem_univ a2)).elim
    rw [hL]
    conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hR :
        (∑ a : Qubit, ∑ m : Bus B,
          siteSupport S (a1, m1) (a, m) *
            (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a, m) (a2, m2)) =
        if m1 ∈ S then (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a1, m1) (a2, m2) else 0 := by
      rw [Finset.sum_eq_single a1]
      · rw [Finset.sum_eq_single m1]
        · rw [hSup]; simp
        · intro m _ hm; rw [hSup]; simp [Ne.symm hm]
        · intro hm; exact (hm (Finset.mem_univ m1)).elim
      · intro a _ ha; refine Finset.sum_eq_zero fun m _ => by rw [hSup]; simp [Ne.symm ha]
      · intro ha; exact (ha (Finset.mem_univ a1)).elim
    rw [hR]
    by_cases h1 : m1 ∈ S <;> by_cases h2 : m2 ∈ S
    · simp [h1, h2]
    · have h0 := congrFun (congrFun (hCut O m1 m2 (Or.inl ⟨h1, h2⟩)) a1) a2
      simp [siteBlock] at h0; simp [h1, h2, h0]
    · have h0 := congrFun (congrFun (hCut O m1 m2 (Or.inr ⟨h1, h2⟩)) a1) a2
      simp [siteBlock] at h0; simp [h1, h2, h0]
    · simp [h1, h2]
  let M : SiteGate B := g * siteSupport S * gᴴ
  have hCommM (O : QMat) :
      (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * M = M * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
    have hC := congrArg (fun X => g * X * gᴴ) (hCommP O)
    dsimp only at hC
    have hL : g * ((gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * siteSupport S) * gᴴ =
        (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * M := by
      simp only [M, Matrix.mul_assoc]; rw [← Matrix.mul_assoc g gᴴ, hgR, Matrix.one_mul]
    have hR : g * (siteSupport S * (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g)) * gᴴ =
        M * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
      simp only [M, Matrix.mul_assoc, hgR, Matrix.mul_one]
    rw [hL, hR] at hC; exact hC
  let Q : CMatrix (Bus B) (Bus B) := fun x y => M (0, x) (0, y)
  have hM_eq : M = onSite Q := siteGate_comm_qubit_eq_onSite M hCommM
  have hSupH : (siteSupport S).IsHermitian := by
    rw [Matrix.IsHermitian]; ext ⟨a1, m1⟩ ⟨a2, m2⟩
    simp only [Matrix.conjTranspose_apply, hSup]
    by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;> by_cases hs : m1 ∈ S <;> simp_all [eq_comm]
  have hSupI : siteSupport S * siteSupport S = siteSupport S := by
    simp only [siteSupport, ← Matrix.mul_kronecker_mul, Matrix.one_mul, mediatorSupportProj,
      Matrix.diagonal_mul_diagonal]
    congr 2; funext x; by_cases hx : x ∈ S <;> simp [hx]
  have hQH : Q.IsHermitian := by
    have hMH : M.IsHermitian := by
      rw [Matrix.IsHermitian]; simp only [M, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hSupH.eq, Matrix.mul_assoc]
    rw [Matrix.IsHermitian]; ext i j
    simpa [Q, Matrix.conjTranspose_apply] using congrFun (congrFun hMH.eq (0, i)) (0, j)
  have hQI : Q * Q = Q := by
    have hMI : M * M = M := by
      calc M * M = g * (siteSupport S * ((gᴴ * g) * siteSupport S)) * gᴴ := by
            simp only [M, Matrix.mul_assoc]
        _ = M := by rw [hgU, Matrix.one_mul, hSupI]
    apply kron_one_left_injective
    simpa only [hM_eq, onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul] using hMI
  have hQtr : Q.trace = (S.card : ℂ) := by
    have hTrM : M.trace = (siteSupport S).trace := by
      calc M.trace = (gᴴ * (g * siteSupport S)).trace := by
            simp only [M]; rw [Matrix.trace_mul_comm]
        _ = (siteSupport S).trace := by rw [← Matrix.mul_assoc, hgU, Matrix.one_mul]
    have hMtr : M.trace = 2 * Q.trace := by
      rw [hM_eq]; simp only [onSite, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Fin.sum_univ_two]
      ring
    have hStr : (siteSupport S).trace = 2 * (S.card : ℂ) := by
      rw [siteSupport, Matrix.trace_kronecker]
      have hTr1 : ((1 : QMat)).trace = 2 := by simp [Matrix.trace]
      have hTrS : (mediatorSupportProj S).trace = (S.card : ℂ) := by
        simp [mediatorSupportProj, Matrix.trace]
      rw [hTr1, hTrS]
    have h2 : (2 : ℂ) * Q.trace = 2 * (S.card : ℂ) := by linear_combination hTrM - hMtr + hStr
    exact mul_left_cancel₀ (by norm_num) h2
  -- Orthogonality against `Ker_T` via `hAnn (localLiftA gᴴ)` population sum over `S`!
  have hOrth (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
      (Q * X).trace = 0 := by
    have hPop := (ctx.hAnn (localLiftA gᴴ) hgH X hX).2
    have hSum0 : (∑ j ∈ S, (compressedEffect ctx.ω.matrix (localLiftA gᴴ) j * X).trace) = 0 :=
      Finset.sum_eq_zero fun j _ => hPop j
    have hSumEq :
        (∑ j ∈ S, (compressedEffect ctx.ω.matrix (localLiftA gᴴ) j * X).trace) = (Q * X).trace := by
      have hEach (j : Bus B) :
          (compressedEffect ctx.ω.matrix (localLiftA gᴴ) j * X).trace =
          ∑ q : Path, (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ) (q, j) (q, j) := by
        rw [compressedEffect_trace_eq_diag_sum]
      simp_rw [hEach]
      have hTrPull :
          (∑ j ∈ S, ∑ q : Path,
            (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ) (q, j) (q, j)) =
          (((1 : Matter) ⊗ₖ mediatorSupportProj S) *
            (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ)).trace := by
        conv_rhs => rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
        have hFilt :
            (∑ j : Bus B, ∑ q : Path,
              (((1 : Matter) ⊗ₖ mediatorSupportProj S) *
                (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ)) (q, j) (q, j)) =
            ∑ j : Bus B, if j ∈ S then
              ∑ q : Path, (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ) (q, j) (q, j)
            else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j ∈ S
          · simp only [hj, ↓reduceIte]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
            · rw [Finset.sum_eq_single j]
              · simp [mediatorSupportProj, Matrix.kroneckerMap_apply, hj]
              · intro k _ hkj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hkj)]
              · intro hk; exact (hk (Finset.mem_univ j)).elim
            · intro r _ hrq; refine Finset.sum_eq_zero fun k _ => by
                simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hrq)]
            · intro hr; exact (hr (Finset.mem_univ q)).elim
          · simp only [hj, ↓reduceIte]
            refine Finset.sum_eq_zero fun q _ => ?_
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun k _ => by
              simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, hj]
        symm
        calc (∑ j : Bus B, ∑ q : Path,
              Matrix.diag (((1 : Matter) ⊗ₖ mediatorSupportProj S) *
                (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ)) (q, j))
            = ∑ j : Bus B, if j ∈ S then
                ∑ q : Path, (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ) (q, j) (q, j)
              else 0 := hFilt
          _ = ∑ j ∈ S, ∑ q : Path,
                (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ) (q, j) (q, j) := by
              rw [← Finset.sum_filter]; congr 1; ext j; simp
      rw [hTrPull]
      have hLiftS :
          ((1 : Matter) ⊗ₖ mediatorSupportProj S) =
          localLiftA (siteSupport S) := by
        ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
        by_cases hb : b1 = b2 <;> by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
          by_cases hs : m1 ∈ S <;>
          simp [localLiftA, agLayout, siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply,
            ha, hb, hm]
      have hLiftQ :
          ((1 : Matter) ⊗ₖ Q) = localLiftA (onSite Q) := by
        ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
        by_cases hb : b1 = b2 <;> by_cases ha : a1 = a2 <;>
          simp [localLiftA, agLayout, onSite, Matrix.kroneckerMap_apply, ha, hb]
      calc (((1 : Matter) ⊗ₖ mediatorSupportProj S) *
              (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ)).trace
          = ((localLiftA gᴴ)ᴴ * (((1 : Matter) ⊗ₖ mediatorSupportProj S) *
              (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X)))).trace := by
            rw [← Matrix.mul_assoc _ _ (localLiftA gᴴ)ᴴ, Matrix.trace_mul_comm]
        _ = (localLiftA (g * siteSupport S * gᴴ) * (ctx.ω.matrix ⊗ₖ X)).trace := by
            rw [hLiftS]
            simp only [← Matrix.mul_assoc, ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
              Matrix.conjTranspose_conjTranspose, ← HeadlineShadowGQFTExclusion.localLiftA_mul]
        _ = (((1 : Matter) ⊗ₖ Q) * (ctx.ω.matrix ⊗ₖ X)).trace := by
            change (localLiftA M * (ctx.ω.matrix ⊗ₖ X)).trace = _
            rw [hM_eq, ← hLiftQ]
        _ = (ctx.ω.matrix ⊗ₖ (Q * X)).trace := by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
        _ = ctx.ω.matrix.trace * (Q * X).trace := Matrix.trace_kronecker _ _
        _ = (Q * X).trace := by rw [ctx.ω.trace_one, one_mul]
    rw [← hSumEq]; exact hSum0
  -- Extract `Q = diag(d) + t • h.H` with real `d, t`!
  have hExEdge : ∃ u₀ v₀ : Bus B, h.H u₀ v₀ ≠ 0 := by
    by_contra hAll0; push_neg at hAll0
    exact h.nonzero (by ext i j; exact hAll0 i j)
  obtain ⟨u₀, v₀, hH0⟩ := hExEdge
  have huv₀ : u₀ ≠ v₀ := fun eq => hH0 (eq ▸ h.diagonal_zero u₀)
  let tC : ℂ := Q u₀ v₀ / h.H u₀ v₀
  have hOffEq (i j : Bus B) (hij : i ≠ j) : Q i j = tC * h.H i j := by
    by_cases hHij : h.H i j = 0
    · have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i (1 : ℂ)) := by
        apply (h.kernel _).mpr
        refine ⟨fun k => ?_, ?_⟩
        · have hne : ¬ (j = k ∧ i = k) := fun ⟨a, b⟩ => hij (b.trans a.symm)
          simp [hne]
        · simpa only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] using hHij
      have hO := hOrth _ hKer
      simp only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] at hO
      rw [hO, hHij, mul_zero]
    · let Xd : CMatrix (Bus B) (Bus B) :=
        h.H u₀ v₀ • Matrix.single j i (1 : ℂ) - h.H i j • Matrix.single v₀ u₀ (1 : ℂ)
      have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T Xd := by
        apply (h.kernel Xd).mpr
        refine ⟨fun k => ?_, ?_⟩
        · simp only [Xd, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
          have h1 : ¬ (j = k ∧ i = k) := fun ⟨a, b⟩ => hij (b.trans a.symm)
          have h2 : ¬ (v₀ = k ∧ u₀ = k) := fun ⟨a, b⟩ => huv₀ (b.trans a.symm)
          simp [h1, h2]
        · simp only [Xd, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
            Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul]
          ring
      have hO := hOrth Xd hKer
      simp only [Xd, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul] at hO
      dsimp only [tC]; field_simp [hH0]; linear_combination hO
  have htReal : star tC = tC := by
    have hQvu : Q v₀ u₀ = star (Q u₀ v₀) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hQH.eq v₀) u₀).symm
    have hHvu : h.H v₀ u₀ = star (h.H u₀ v₀) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian.eq v₀) u₀).symm
    have hEq := hOffEq v₀ u₀ huv₀.symm
    rw [hQvu, hHvu] at hEq
    have hStar : star tC * star (h.H u₀ v₀) = star (Q u₀ v₀) := by
      rw [mul_comm (star tC), ← star_mul']
      dsimp only [tC]; rw [mul_div_cancel₀ _ hH0]
    exact mul_right_cancel₀ (star_ne_zero.mpr hH0) (hStar.trans hEq)
  have hdReal (x : Bus B) : star (Q x x) = Q x x := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQH.eq x) x
  refine ⟨Q, fun x => (Q x x).re, tC.re, hQH, hQI, hQtr, hM_eq, ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  have htC_eq : (tC.re : ℂ) = tC := by
    have hIm : tC.im = 0 := by
      have h := congrArg Complex.im htReal
      simp only [Complex.star_def, Complex.conj_im] at h; linarith
    exact Complex.ext rfl (by simp [hIm])
  by_cases hij : i = j
  · subst hij
    have hIm : (Q i i).im = 0 := by
      have h := congrArg Complex.im (hdReal i)
      simp only [Complex.star_def, Complex.conj_im] at h; linarith
    rw [h.diagonal_zero i, mul_zero, add_zero, if_pos rfl]
    exact Complex.ext rfl (by simp [hIm])
  · rw [if_neg hij, zero_add, htC_eq]
    exact hOffEq i j hij

/-- **EXACT TRACE-RANK RIGIDITY FOR STRICT-B2 PROJECTIONS:**
If `Q = diag(d) + t • h.H` is a Hermitian idempotent of trace `n < h.edgeCount`, then `t = 0`! -/
private theorem strictB2L_proj_t_zero_of_trace_lt_edgeCount
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (Q : CMatrix (Bus B) (Bus B)) (d : Bus B → ℝ) (t : ℝ)
    (hQH : Q.IsHermitian) (hQI : Q * Q = Q)
    (hForm : Q = Matrix.diagonal (fun x => (d x : ℂ)) + (t : ℂ) • h.H)
    (n : ℕ) (hTr : Q.trace = (n : ℂ)) (hlt : n < h.edgeCount) :
    t = 0 := by
  by_contra ht
  -- Step 1: Every diagonal entry `d x ≥ 0` (from `(Q * Q) x x = Q x x`).
  have hd_nonneg (x : Bus B) : 0 ≤ d x := by
    have hxx := congrFun (congrFun hQI x) x
    have hDiagQ : Q x x = (d x : ℂ) := by
      rw [hForm, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
        h.diagonal_zero x, mul_zero, add_zero]
    rw [hDiagQ, Matrix.mul_apply] at hxx
    have hRe := congrArg Complex.re hxx.symm
    simp only [Complex.ofReal_re, Complex.re_sum] at hRe
    rw [hRe]
    refine Finset.sum_nonneg fun k _ => ?_
    have hQkx : Q k x = star (Q x k) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hQH.eq k) x).symm
    rw [hQkx, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  -- Step 2: On every edge component `c`, `d u + d v = 1` (from `(Q * Q) u v = Q u v`).
  have hEdgeSum (c : GraphComp h.H h.hermitian) (hc : (compSet h.H h.hermitian c).card = 2) :
      ∑ x ∈ compSet h.H h.hermitian c, d x = 1 := by
    obtain ⟨p, hp⟩ := phasePair_of_card_two h.H h.hermitian c hc
    have hSet : compSet h.H h.hermitian c = {PhasePair.u p, PhasePair.v p} := by
      rw [← hp]; exact PhasePair.vertices p
    rw [hSet, Finset.sum_pair (PhasePair.distinct p)]
    have huv := congrFun (congrFun hQI (PhasePair.u p)) (PhasePair.v p)
    have hQ_apply (x y : Bus B) :
        Q x y = (if x = y then (d x : ℂ) else 0) + (t : ℂ) * h.H x y := by
      rw [hForm, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    have hNoThird (k : Bus B) (hku : k ≠ PhasePair.u p) (hkv : k ≠ PhasePair.v p) :
        Q (PhasePair.u p) k * Q k (PhasePair.v p) = 0 := by
      have hHuk : h.H (PhasePair.u p) k = 0 := by
        by_contra hne
        have huIn : PhasePair.u p ∈ compSet h.H h.hermitian (PhasePair.comp p) := by
          rw [PhasePair.vertices p]; simp
        have hkIn := compSet_edge_mem h.hermitian (PhasePair.comp p) (PhasePair.u p) k huIn hne
        rw [PhasePair.vertices p, Finset.mem_insert, Finset.mem_singleton] at hkIn
        rcases hkIn with h1 | h2
        · exact hku h1
        · exact hkv h2
      rw [hQ_apply, if_neg hku.symm, hHuk, mul_zero, add_zero, zero_mul]
    rw [Matrix.mul_apply] at huv
    have hSum2 :
        (∑ k : Bus B, Q (PhasePair.u p) k * Q k (PhasePair.v p)) =
        Q (PhasePair.u p) (PhasePair.u p) * Q (PhasePair.u p) (PhasePair.v p) +
        Q (PhasePair.u p) (PhasePair.v p) * Q (PhasePair.v p) (PhasePair.v p) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({PhasePair.u p, PhasePair.v p} : Finset (Bus B)))]
      · exact Finset.sum_pair (PhasePair.distinct p)
      · intro k _ hk
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact hNoThird k hk.1 hk.2
    rw [hSum2] at huv
    simp only [hQ_apply, ↓reduceIte, h.diagonal_zero, mul_zero, add_zero,
      if_neg (PhasePair.distinct p), zero_add] at huv
    have hProd : ((d (PhasePair.u p) + d (PhasePair.v p) : ℝ) : ℂ) *
        ((t : ℂ) * h.H (PhasePair.u p) (PhasePair.v p)) =
        (1 : ℂ) * ((t : ℂ) * h.H (PhasePair.u p) (PhasePair.v p)) := by
      push_cast; linear_combination huv
    have hNz : (t : ℂ) * h.H (PhasePair.u p) (PhasePair.v p) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) (PhasePair.edge p)
    have hC := mul_right_cancel₀ hNz hProd
    exact Complex.ofReal_injective hC
  -- Step 3: `n = ∑ x, d x ≥ ∑_{c ∈ EdgeComponents} ∑_{x ∈ compSet c} d x = h.edgeCount`!
  let E := (Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
    (fun c => (compSet h.H h.hermitian c).card = 2)
  have hDisj : Set.PairwiseDisjoint (E : Set (GraphComp h.H h.hermitian))
      (fun c => compSet h.H h.hermitian c) := by
    intro c1 _ c2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hne ((compSet_eq_of_mem h.hermitian c1 c2 x hx1 hx2))
  have hSumGe : (h.edgeCount : ℝ) ≤ ∑ x : Bus B, d x := by
    have hSub : E.biUnion (fun c => compSet h.H h.hermitian c) ⊆ Finset.univ := Finset.subset_univ _
    calc (h.edgeCount : ℝ) = (E.card : ℝ) := rfl
      _ = ∑ c ∈ E, (1 : ℝ) := by simp
      _ = ∑ c ∈ E, ∑ x ∈ compSet h.H h.hermitian c, d x :=
          Finset.sum_congr rfl fun c hc => (hEdgeSum c (Finset.mem_filter.mp hc).2).symm
      _ = ∑ x ∈ E.biUnion (fun c => compSet h.H h.hermitian c), d x :=
          (Finset.sum_biUnion hDisj).symm
      _ ≤ ∑ x : Bus B, d x := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun x _ _ => hd_nonneg x)
  have hTrRe : (∑ x : Bus B, d x) = (n : ℝ) := by
    have hQsum : Q.trace = ((∑ x : Bus B, d x : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, hForm, Matrix.add_apply, Matrix.diagonal_apply_eq,
        Matrix.smul_apply, smul_eq_mul, h.diagonal_zero, mul_zero, add_zero, Complex.ofReal_sum]
    have hEq := congrArg Complex.re (hQsum.symm.trans hTr)
    simpa using hEq
  have hNat : h.edgeCount ≤ n := by exact_mod_cast (hTrRe ▸ hSumGe)
  omega

omit [Nonempty B] in
/-- Convert a diagonal Hermitian idempotent `Q = diag(d)` of trace `n` into `mediatorSupportProj S`
with `S.card = n`. -/
private theorem diag_proj_eq_mediatorSupportProj
    (Q : CMatrix (Bus B) (Bus B)) (d : Bus B → ℝ)
    (hQI : Q * Q = Q) (hForm : Q = Matrix.diagonal (fun x => (d x : ℂ)))
    (n : ℕ) (hTr : Q.trace = (n : ℂ)) :
    ∃ S : Finset (Bus B), S.card = n ∧ Q = mediatorSupportProj S := by
  have hd01 (x : Bus B) : d x = 0 ∨ d x = 1 := by
    have hxx := congrFun (congrFun hQI x) x
    rw [hForm, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at hxx
    have hRe := congrArg Complex.re hxx
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hRe
    have hF : d x * (d x - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hF with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  let S : Finset (Bus B) := Finset.univ.filter (fun x => d x = 1)
  have hQeq : Q = mediatorSupportProj S := by
    ext x y
    rw [hForm, mediatorSupportProj, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      rcases hd01 x with h0 | h1
      · have hx : x ∉ S := by simp [S, h0]
        simp [h0, hx]
      · have hx : x ∈ S := by simp [S, h1]
        simp [h1, hx]
    · simp [hxy]
  have hScard : S.card = n := by
    have h1 : Q.trace = (S.card : ℂ) := by
      rw [hQeq]
      simp [mediatorSupportProj, Matrix.trace]
    exact Nat.cast_injective (R := ℂ) (h1.symm.trans hTr)
  exact ⟨S, hScard, hQeq⟩

end Section1UniversalRegime2AndSupportRigidity

/-! ## Section 2: `edgeCount = 2` Same-Order Split Elimination (Regime 1 & Regime 3, ZERO `hClockB`) -/

section Section2Edge2SameOrderSplitClose

/-- **SINGLE-ORDER TWO-EDGE SPLIT IMPOSSIBILITY (ALL REGIMES WITH `¬P_{cc}`, ZERO `hClockB`!):**
When two distinct edges `e, f` BOTH lie in the same order `c` (`u_e.1 = v_e.1 = u_f.1 = v_f.1 = c`)
and `¬P_{cc}`, NO admitted Alice gate `g ∈ ctx.G` with `ZeroOffPhaseA ctx h (g * g)` can split
`pairProj e` (`tP ≠ 0, tQ ≠ 0, tR ≠ 0`)! -/
theorem eq_tilted_zeroOffPhase_edge2_split_single_order_false
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hZeroGG : ZeroOffPhaseA ctx h (g * g))
    (e f : PhasePair h.H h.hermitian) (hef : PhasePair.comp e ≠ PhasePair.comp f)
    (c : Qubit)
    (heC : (PhasePair.u e).1 = c ∧ (PhasePair.v e).1 = c)
    (hfC : (PhasePair.u f).1 = c ∧ (PhasePair.v f).1 = c)
    (hNotPcc : ∀ w : ℂ, (ctx.LA c)ᴴ * pauliZ * ctx.LA c ≠ w • pauliZ)
    (P Q R : CMatrix (Bus B) (Bus B))
    (hPH : P.IsHermitian) (hPI : P * P = P)
    (hQH : Q.IsHermitian) (hQI : Q * Q = Q) (hQT : Q.trace = 2)
    (hRH : R.IsHermitian) (hRI : R * R = R) (hRT : R.trace = 2)
    (hP : gᴴ * onSite (pairProj e) * g = onSite P)
    (hQ : g * onSite (pairProj e) * gᴴ = onSite Q)
    (hR : g * onSite (pairProj f) * gᴴ = onSite R)
    (dP dQ dR : Bus B → ℝ) (tP tQ tR : ℝ)
    (htP : tP ≠ 0) (htQ : tQ ≠ 0) (htR : tR ≠ 0)
    (hPForm : P = Matrix.diagonal (fun i => (dP i : ℂ)) + (tP : ℂ) • h.H)
    (hQForm : Q = Matrix.diagonal (fun i => (dQ i : ℂ)) + (tQ : ℂ) • h.H)
    (hRForm : R = Matrix.diagonal (fun i => (dR i : ℂ)) + (tR : ℂ) • h.H) :
    False := by
  obtain ⟨r, s, hDich⟩ := eq_tilted_zeroOffPhase_edge2_split_forces_S_phase ctx h g hg hZeroGG
    e f hef P Q R hPH hPI hQH hQI hQT hRH hRI hRT hP hQ hR dP dQ dR tP tQ tR htP htQ htR
    hPForm hQForm hRForm
  have hPuv (a : PhasePair h.H h.hermitian) :
      P (PhasePair.u a) (PhasePair.v a) = (tP : ℂ) * h.H (PhasePair.u a) (PhasePair.v a) := by
    rw [hPForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct a), zero_add,
      Matrix.smul_apply, smul_eq_mul]
  have hBeZ :
      siteBlock (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (PhasePair.u e) (PhasePair.v e) =
      ((tP : ℂ) * h.H (PhasePair.u e) (PhasePair.v e)) •
        ((PairRayTransport.U0 r)ᴴ * pauliZ * PairRayTransport.U0 r -
         (PairRayTransport.U1 r)ᴴ * pauliZ * PairRayTransport.U1 r) := by
    simpa only [hPuv e] using pair_ray_matter_block e e f hef g P r pauliZ
  have hBfZ :
      siteBlock (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (PhasePair.u f) (PhasePair.v f) =
      ((tP : ℂ) * h.H (PhasePair.u f) (PhasePair.v f)) •
        ((PairRayTransport.U0 s)ᴴ * pauliZ * PairRayTransport.U0 s -
         (PairRayTransport.U1 s)ᴴ * pauliZ * PairRayTransport.U1 s) := by
    simpa only [hPuv f] using pair_ray_matter_block f e f hef g P s pauliZ
  -- Compute `h.H f • B_e(Z) - h.H e • B_f(Z) = ± 4 * tP * h.H e * h.H f • pauliZ`!
  have hDiffZ : ∃ sgn : ℂ, sgn ≠ 0 ∧
      h.H (PhasePair.u f) (PhasePair.v f) •
        siteBlock (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (PhasePair.u e) (PhasePair.v e) -
      h.H (PhasePair.u e) (PhasePair.v e) •
        siteBlock (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (PhasePair.u f) (PhasePair.v f) =
      sgn • pauliZ := by
    rcases hDich with
      ⟨hU001, hU010, hS101, hS110, hU100, hU111, hS000, hS011, _⟩ |
      ⟨hU000, hU011, hS100, hS111, hU101, hU110, hS001, hS010, _⟩
    · have h1 := qubit_diag_conj_pauliZ _ (PairRayTransport.u0 r) hU001 hU010
      have h2 := qubit_off_conj_pauliZ _ (PairRayTransport.u1 r) hU100 hU111
      have h3 := qubit_off_conj_pauliZ _ (PairRayTransport.u0 s) hS000 hS011
      have h4 := qubit_diag_conj_pauliZ _ (PairRayTransport.u1 s) hS101 hS110
      refine ⟨4 * (tP : ℂ) * h.H (PhasePair.u e) (PhasePair.v e) * h.H (PhasePair.u f) (PhasePair.v f),
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr htP))
          (PhasePair.edge e)) (PhasePair.edge f), ?_⟩
      rw [hBeZ, hBfZ, h1, h2, h3, h4]
      ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring
    · have h1 := qubit_off_conj_pauliZ _ (PairRayTransport.u0 r) hU000 hU011
      have h2 := qubit_diag_conj_pauliZ _ (PairRayTransport.u1 r) hU101 hU110
      have h3 := qubit_diag_conj_pauliZ _ (PairRayTransport.u0 s) hS001 hS010
      have h4 := qubit_off_conj_pauliZ _ (PairRayTransport.u1 s) hS100 hS111
      refine ⟨-(4 * (tP : ℂ) * h.H (PhasePair.u e) (PhasePair.v e) * h.H (PhasePair.u f) (PhasePair.v f)),
        neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr htP))
          (PhasePair.edge e)) (PhasePair.edge f)), ?_⟩
      rw [hBeZ, hBfZ, h1, h2, h3, h4]
      ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring
  obtain ⟨sgn, hsgn, hDiffEq⟩ := hDiffZ
  -- Apply `hAnn (localLiftA g * D, X_diff)` at `O = pauliZ` and `OB = ctx.LB c * OB' * (ctx.LB c)ᴴ`!
  let Xd : CMatrix (Bus B) (Bus B) :=
    h.H (PhasePair.u f) (PhasePair.v f) • Matrix.single (PhasePair.v e) (PhasePair.u e) (1 : ℂ) -
    h.H (PhasePair.u e) (PhasePair.v e) • Matrix.single (PhasePair.v f) (PhasePair.u f) (1 : ℂ)
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T Xd := by
    apply (h.kernel Xd).mpr
    refine ⟨fun k => ?_, ?_⟩
    · simp only [Xd, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      have h1 : ¬ (PhasePair.v e = k ∧ PhasePair.u e = k) := fun ⟨a, b⟩ => (PhasePair.distinct e) (b.trans a.symm)
      have h2 : ¬ (PhasePair.v f = k ∧ PhasePair.u f = k) := fun ⟨a, b⟩ => (PhasePair.distinct f) (b.trans a.symm)
      simp [h1, h2]
    · simp only [Xd, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul]
      ring
  let D : Gate (Bus B) := sharedTemporalOp (B := B) ctx.LA ctx.LB
  have hGD_mem : localLiftA g * D ∈ ctx.G := ctx.hG_mul _ hg D ctx.hD_mem
  have hAnnGD : partialTraceRight ((localLiftA g * D) * (ctx.ω.matrix ⊗ₖ Xd) * (localLiftA g * D)ᴴ) = 0 :=
    (ctx.hAnn _ hGD_mem Xd hKer).1
  have hOrth : ∀ S : QMat, S ∈ sliceSubspaceA_r3 ctx.ω.matrix →
      (((ctx.LA c)ᴴ * pauliZ * ctx.LA c) * S).trace = 0 := by
    rintro S ⟨OB', rfl⟩
    let OB : QMat := ctx.LB c * OB' * (ctx.LB c)ᴴ
    have hOBc : (ctx.LB c)ᴴ * OB * ctx.LB c = OB' := by
      simp only [OB, Matrix.mul_assoc, (ctx.hLB_unit c).1, Matrix.mul_one]
      rw [← Matrix.mul_assoc (ctx.LB c)ᴴ (ctx.LB c), (ctx.hLB_unit c).1, Matrix.one_mul]
    have hTr0 : ((pauliZ ⊗ₖ OB) * partialTraceRight
        ((localLiftA g * D) * (ctx.ω.matrix ⊗ₖ Xd) * (localLiftA g * D)ᴴ)).trace = 0 := by
      rw [hAnnGD, Matrix.mul_zero, Matrix.trace_zero]
    have hExp :
        ((pauliZ ⊗ₖ OB) * partialTraceRight
          ((localLiftA g * D) * (ctx.ω.matrix ⊗ₖ Xd) * (localLiftA g * D)ᴴ)).trace =
        h.H (PhasePair.u f) (PhasePair.v f) *
          ((pauliZ ⊗ₖ OB) * partialTraceRight
            ((localLiftA g * D) * (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v e) (PhasePair.u e) 1) *
              (localLiftA g * D)ᴴ)).trace -
        h.H (PhasePair.u e) (PhasePair.v e) *
          ((pauliZ ⊗ₖ OB) * partialTraceRight
            ((localLiftA g * D) * (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v f) (PhasePair.u f) 1) *
              (localLiftA g * D)ᴴ)).trace := by
      have hK : ctx.ω.matrix ⊗ₖ Xd =
          h.H (PhasePair.u f) (PhasePair.v f) •
            (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v e) (PhasePair.u e) 1) -
          h.H (PhasePair.u e) (PhasePair.v e) •
            (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v f) (PhasePair.u f) 1) := by
        dsimp only [Xd]
        rw [kronecker_sub, Matrix.kronecker_smul, Matrix.kronecker_smul]
      rw [hK, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, HeadlineShadowGDecision.partialTraceRight_sub, ptr_smul,
        ptr_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    rw [hExp, trace_localLiftA_mul_D_single, trace_localLiftA_mul_D_single,
      heC.1, heC.2, hfC.1, hfC.2, hOBc] at hTr0
    have hCombine :
        sgn * (((ctx.LA c)ᴴ * pauliZ * ctx.LA c) * sliceA_r3 ctx.ω.matrix OB').trace = 0 := by
      have hT := congrArg
        (fun M => (((ctx.LA c)ᴴ * M * ctx.LA c) * sliceA_r3 ctx.ω.matrix OB').trace) hDiffEq
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at hT
      exact hT.symm.trans hTr0
    exact (mul_eq_zero.mp hCombine).resolve_left hsgn
  obtain ⟨w, hw⟩ := eq_tilted_annihilator_mem_span_pauliZ ctx h _ hOrth
  exact hNotPcc w hw

/-- Exact helper: `D^k * localLiftA g` evaluated on `X = Matrix.single (v a) (u a) 1` against
`OA ⊗ OB` for a `PairRayTransport` `x` on `a ∈ {e, f}` when `e ⊆ ord 0` and `f ⊆ ord 1`. -/
private lemma trace_Dk_mul_localLiftA_pairRay_single
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (e f : PhasePair h.H h.hermitian) (hef : PhasePair.comp e ≠ PhasePair.comp f)
    (he0 : ∀ z ∈ compSet h.H h.hermitian (PhasePair.comp e), z.1 = 0)
    (hf1 : ∀ z ∈ compSet h.H h.hermitian (PhasePair.comp f), z.1 = 1)
    (P : CMatrix (Bus B) (Bus B)) (a : PhasePair h.H h.hermitian)
    (x : PairRayTransport g a e f P)
    (k : ℕ) (OA OB : QMat) :
    ((OA ⊗ₖ OB) * partialTraceRight
      (((sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ k * localLiftA g) *
        (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v a) (PhasePair.u a) (1 : ℂ)) *
        ((sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ k * localLiftA g)ᴴ)).trace =
    P (PhasePair.u a) (PhasePair.v a) *
      ((((PairRayTransport.U0 x)ᴴ * (((ctx.LA 0) ^ k)ᴴ * OA * (ctx.LA 0) ^ k) * PairRayTransport.U0 x) *
          sliceA_r3 ctx.ω.matrix (((ctx.LB 0) ^ k)ᴴ * OB * (ctx.LB 0) ^ k)).trace -
       (((PairRayTransport.U1 x)ᴴ * (((ctx.LA 1) ^ k)ᴴ * OA * (ctx.LA 1) ^ k) * PairRayTransport.U1 x) *
          sliceA_r3 ctx.ω.matrix (((ctx.LB 1) ^ k)ᴴ * OB * (ctx.LB 1) ^ k)).trace) := by
  let Dk : Gate (Bus B) := (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ k
  let W : Gate (Bus B) := Dk * localLiftA g
  let OA0 : QMat := ((ctx.LA 0) ^ k)ᴴ * OA * (ctx.LA 0) ^ k
  let OA1 : QMat := ((ctx.LA 1) ^ k)ᴴ * OA * (ctx.LA 1) ^ k
  let OB0 : QMat := ((ctx.LB 0) ^ k)ᴴ * OB * (ctx.LB 0) ^ k
  let OB1 : QMat := ((ctx.LB 1) ^ k)ᴴ * OB * (ctx.LB 1) ^ k
  have hDkConj :
      Dkᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * Dk =
      (OA0 ⊗ₖ OB0) ⊗ₖ orderProj (B := B) 0 + (OA1 ⊗ₖ OB1) ⊗ₖ orderProj (B := B) 1 := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    have hDent (y1 y2 : Whole (Bus B)) :
        Dk y1 y2 = if y1.2 = y2.2 then (((ctx.LA y1.2.1) ^ k) ⊗ₖ ((ctx.LB y1.2.1) ^ k)) y1.1 y2.1 else 0 := by
      rcases y1 with ⟨⟨xa, xb⟩, xm⟩; rcases y2 with ⟨⟨ya, yb⟩, ym⟩
      change ((sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ k) ((xa, xb), xm) ((ya, yb), ym) = _
      rw [sharedTemporalOp_pow]
      exact sharedTemporalOp_entry (fun c => ctx.LA c ^ k) (fun c => ctx.LB c ^ k)
        (xa, xb) (ya, yb) xm ym
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m2]
    · have hIn (p : Path) :
          (Dkᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((a1, b1), m1) (p, m2) =
          if m1 = m2 then
            ∑ q : Path, (((ctx.LA m1.1) ^ k)ᴴ ⊗ₖ ((ctx.LB m1.1) ^ k)ᴴ) (a1, b1) q *
              (OA ⊗ₖ OB) q p
          else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m2]
        · by_cases hm : m1 = m2
          · subst hm
            simp only [↓reduceIte, Matrix.conjTranspose_apply, hDent, Matrix.kroneckerMap_apply,
              Matrix.one_apply_eq, mul_one, star_mul']
          · simp only [hm, ↓reduceIte]
            refine Finset.sum_eq_zero fun q _ => by
              simp only [Matrix.conjTranspose_apply, hDent, if_neg (Ne.symm hm), star_zero, zero_mul]
        · intro m _ hm
          refine Finset.sum_eq_zero fun q _ => by
            simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hm, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ m2)).elim
      simp_rw [hIn]
      by_cases hm : m1 = m2
      · subst hm
        simp only [↓reduceIte, hDent, Matrix.add_apply, Matrix.kroneckerMap_apply, orderProj,
          Matrix.diagonal_apply_eq]
        have hBlock :
            (∑ q : Path, (∑ r : Path, ((((ctx.LA m1.1) ^ k)ᴴ a1 r.1 * ((ctx.LB m1.1) ^ k)ᴴ b1 r.2) *
              (OA r.1 q.1 * OB r.2 q.2))) *
              (((ctx.LA m1.1) ^ k) q.1 a2 * ((ctx.LB m1.1) ^ k) q.2 b2)) =
            ((((ctx.LA m1.1) ^ k)ᴴ * OA * (ctx.LA m1.1) ^ k) a1 a2) *
            ((((ctx.LB m1.1) ^ k)ᴴ * OB * (ctx.LB m1.1) ^ k) b1 b2) := by
          have hMul :
              ((((ctx.LA m1.1) ^ k)ᴴ ⊗ₖ ((ctx.LB m1.1) ^ k)ᴴ) * (OA ⊗ₖ OB) *
                (((ctx.LA m1.1) ^ k) ⊗ₖ ((ctx.LB m1.1) ^ k))) (a1, b1) (a2, b2) =
              ((((ctx.LA m1.1) ^ k)ᴴ * OA * (ctx.LA m1.1) ^ k) ⊗ₖ
                (((ctx.LB m1.1) ^ k)ᴴ * OB * (ctx.LB m1.1) ^ k)) (a1, b1) (a2, b2) := by
            simp only [← Matrix.mul_kronecker_mul]
          simpa only [Matrix.mul_apply, Matrix.kroneckerMap_apply] using hMul
        rw [hBlock]
        rcases qubit_eq_zero_or_one m1.1 with h0 | h1
        · rw [h0]; simp [OA0, OB0]
        · rw [h1]; simp [OA1, OB1]
      · simp only [hm, ↓reduceIte, zero_mul, Finset.sum_const_zero, Matrix.add_apply,
          Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply_ne _ hm, mul_zero, add_zero]
    · intro m _ hm
      refine Finset.sum_eq_zero fun p _ => by simp only [hDent, if_neg hm, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ m2)).elim
  -- Pull trace to `localLiftA g` and evaluate the `(u a, v a)` block of `gᴴ * (OA_c ⊗ orderProj c) * g`!
  have hCycle :
      ((OA ⊗ₖ OB) * partialTraceRight
        (W * (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v a) (PhasePair.u a) (1 : ℂ)) * Wᴴ)).trace =
      (((localLiftA g)ᴴ * (Dkᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * Dk) *
        localLiftA g) *
        (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v a) (PhasePair.u a) (1 : ℂ))).trace := by
    rw [trace_mul_partialTraceRight]
    calc (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (W * (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v a) (PhasePair.u a) (1 : ℂ)) * Wᴴ)).trace
        = (Wᴴ * (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            (W * (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v a) (PhasePair.u a) (1 : ℂ))))).trace := by
          rw [← Matrix.mul_assoc _ _ Wᴴ, Matrix.trace_mul_comm]
      _ = _ := by simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hCycle, hDkConj]
  have hEval (X Y : QMat) (Q : CMatrix (Bus B) (Bus B)) :
      (((localLiftA g)ᴴ * ((X ⊗ₖ Y) ⊗ₖ Q) * localLiftA g) *
        (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v a) (PhasePair.u a) (1 : ℂ))).trace =
      (siteBlock (gᴴ * (X ⊗ₖ Q) * g) (PhasePair.u a) (PhasePair.v a) *
        sliceA_r3 ctx.ω.matrix Y).trace := by
    have hEntry (a1 b1 a2 b2 : Qubit) :
        ((localLiftA g)ᴴ * ((X ⊗ₖ Y) ⊗ₖ Q) * localLiftA g)
          ((a1, b1), PhasePair.u a) ((a2, b2), PhasePair.v a) =
        siteBlock (gᴴ * (X ⊗ₖ Q) * g) (PhasePair.u a) (PhasePair.v a) a1 a2 * Y b1 b2 := by
      have hLA (q1 r1 q2 r2 : Qubit) (m1 m2 : Bus B) :
          localLiftA g ((q1, r1), m1) ((q2, r2), m2) =
          if r1 = r2 then g (q1, m1) (q2, m2) else 0 := by
        by_cases hr : r1 = r2 <;> simp [localLiftA, agLayout, hr]
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [hLA]
      have hR :
          (∑ q : Qubit, ∑ r : Qubit, ∑ m : Bus B,
            ((localLiftA g)ᴴ * ((X ⊗ₖ Y) ⊗ₖ Q)) ((a1, b1), PhasePair.u a) ((q, r), m) *
              (if r = b2 then g (q, m) (a2, PhasePair.v a) else 0)) =
          ∑ q : Qubit, ∑ m : Bus B,
            ((localLiftA g)ᴴ * ((X ⊗ₖ Y) ⊗ₖ Q)) ((a1, b1), PhasePair.u a) ((q, b2), m) *
              g (q, m) (a2, PhasePair.v a) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single b2]
        · simp
        · intro r _ hr; refine Finset.sum_eq_zero fun m _ => by simp [hr]
        · intro hr; exact (hr (Finset.mem_univ b2)).elim
      rw [hR]
      have hL (q : Qubit) (m : Bus B) :
          ((localLiftA g)ᴴ * ((X ⊗ₖ Y) ⊗ₖ Q)) ((a1, b1), PhasePair.u a) ((q, b2), m) =
          (gᴴ * (X ⊗ₖ Q)) (a1, PhasePair.u a) (q, m) * Y b1 b2 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [Matrix.conjTranspose_apply, hLA]
        rw [Finset.sum_comm]
        have hMid :
            (∑ r : Qubit, ∑ p : Qubit, ∑ n : Bus B,
              star (if r = b1 then g (p, n) (a1, PhasePair.u a) else 0) *
                (((X ⊗ₖ Y) ⊗ₖ Q) ((p, r), n) ((q, b2), m))) =
            ∑ p : Qubit, ∑ n : Bus B,
              star (g (p, n) (a1, PhasePair.u a)) * (X p q * Y b1 b2 * Q n m) := by
          rw [Finset.sum_eq_single b1]
          · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun n _ => by
              simp [Matrix.kroneckerMap_apply]
          · intro r _ hr; refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun n _ => by
              simp [hr]
          · intro hr; exact (hr (Finset.mem_univ b1)).elim
        rw [hMid]
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => by
          simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]; ring
      simp_rw [hL]
      change _ = (gᴴ * (X ⊗ₖ Q) * g) (a1, PhasePair.u a) (a2, PhasePair.v a) * Y b1 b2
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by ring
    -- Trace contraction against `ctx.ω.matrix ⊗ₖ Matrix.single (v a) (u a) 1`:
    have hBus :
        (∑ p : Path, ∑ m : Bus B,
          (((localLiftA g)ᴴ * ((X ⊗ₖ Y) ⊗ₖ Q) * localLiftA g) *
            (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v a) (PhasePair.u a) (1 : ℂ))) (p, m) (p, m)) =
        ∑ p : Path, ∑ q : Path,
          ((localLiftA g)ᴴ * ((X ⊗ₖ Y) ⊗ₖ Q) * localLiftA g) (p, PhasePair.u a) (q, PhasePair.v a) *
            ctx.ω.matrix q p := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single (PhasePair.u a)]
      · rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single (PhasePair.v a)]
        · simp [Matrix.kroneckerMap_apply]
        · intro n _ hn; simp [Matrix.kroneckerMap_apply, Ne.symm hn]
        · intro hn; exact (hn (Finset.mem_univ (PhasePair.v a))).elim
      · intro m _ hm
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun n _ => by
          simp [Matrix.kroneckerMap_apply, Ne.symm hm]
      · intro hm; exact (hm (Finset.mem_univ (PhasePair.u a))).elim
    conv_lhs => rw [Matrix.trace, Fintype.sum_prod_type]; simp only [Matrix.diag_apply]
    rw [hBus]
    simp only [Fintype.sum_prod_type, hEntry]
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, sliceA_r3, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, hEval, hEval]
  -- Now evaluate `siteBlock (gᴴ * (X ⊗ orderProj c) * g) (u a) (v a)` via `PairRayTransport`!
  have hProjBlock (X : QMat) (c0 : Qubit) :
      siteBlock (gᴴ * (X ⊗ₖ orderProj (B := B) c0) * g) (PhasePair.u a) (PhasePair.v a) =
      if c0 = 0 then
        P (PhasePair.u a) (PhasePair.v a) • ((PairRayTransport.U0 x)ᴴ * X * PairRayTransport.U0 x)
      else
        (-P (PhasePair.u a) (PhasePair.v a)) • ((PairRayTransport.U1 x)ᴴ * X * PairRayTransport.U1 x) := by
    have hDecomp : onSite (pairProj a) =
        onSite (rayOuter (PairRayTransport.v0 x) (PairRayTransport.v0 x)) +
        onSite (rayOuter (PairRayTransport.v1 x) (PairRayTransport.v1 x)) := by
      simp only [onSite, ← Matrix.kronecker_add]; congr 1
      rw [PairRayTransport.in0 x, PairRayTransport.in1 x, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    have hGateA : g * onSite (pairProj a) =
        PairRayTransport.U0 x ⊗ₖ rayOuter (PairRayTransport.w0 x) (PairRayTransport.v0 x) +
        PairRayTransport.U1 x ⊗ₖ rayOuter (PairRayTransport.w1 x) (PairRayTransport.v1 x) := by
      rw [hDecomp, Matrix.mul_add, PairRayTransport.gate0 x, PairRayTransport.gate1 x]
    have hOrdW0 : orderProj (B := B) c0 * rayOuter (PairRayTransport.w0 x) (PairRayTransport.v0 x) =
        if c0 = 0 then rayOuter (PairRayTransport.w0 x) (PairRayTransport.v0 x) else 0 := by
      ext m n
      simp only [orderProj, Matrix.diagonal_mul, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply]
      by_cases hm : m ∈ compSet h.H h.hermitian (PhasePair.comp e)
      · have hm0 : m.1 = 0 := he0 m hm
        rcases qubit_eq_zero_or_one c0 with rfl | rfl
        · simp [hm0, Matrix.vecMulVec_apply]
        · simp [hm0]
      · have hw0 : PairRayTransport.w0 x m = 0 := PairRayTransport.w0supp x m hm
        rcases qubit_eq_zero_or_one c0 with rfl | rfl
        · simp [hw0, Matrix.vecMulVec_apply]
        · simp [hw0]
    have hOrdW1 : orderProj (B := B) c0 * rayOuter (PairRayTransport.w1 x) (PairRayTransport.v1 x) =
        if c0 = 0 then 0 else rayOuter (PairRayTransport.w1 x) (PairRayTransport.v1 x) := by
      ext m n
      simp only [orderProj, Matrix.diagonal_mul, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply]
      by_cases hm : m ∈ compSet h.H h.hermitian (PhasePair.comp f)
      · have hm1 : m.1 = 1 := hf1 m hm
        rcases qubit_eq_zero_or_one c0 with rfl | rfl
        · simp [hm1]
        · simp [hm1, Matrix.vecMulVec_apply]
      · have hw1 : PairRayTransport.w1 x m = 0 := PairRayTransport.w1supp x m hm
        rcases qubit_eq_zero_or_one c0 with rfl | rfl
        · simp [hw1]
        · simp [hw1, Matrix.vecMulVec_apply]
    have hRayOrth :
        (rayOuter (PairRayTransport.w0 x) (PairRayTransport.v0 x))ᴴ *
          rayOuter (PairRayTransport.w1 x) (PairRayTransport.v1 x) = 0 := by
      ext m n
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rayOuter, Matrix.vecMulVec_apply,
        Pi.star_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k ∈ compSet h.H h.hermitian (PhasePair.comp e)
      · have hkNotF : k ∉ compSet h.H h.hermitian (PhasePair.comp f) :=
          fun hkF => hef (compSet_eq_of_mem h.hermitian _ _ k hk hkF)
        simp [PairRayTransport.w1supp x k hkNotF]
      · simp [PairRayTransport.w0supp x k hk]
    have hRayNorm (w v : Bus B → ℂ) (hw : ∑ k, star (w k) * w k = 1) :
        (rayOuter w v)ᴴ * rayOuter w v = rayOuter v v := by
      ext m n
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rayOuter, Matrix.vecMulVec_apply,
        Pi.star_apply, star_mul', star_star]
      calc (∑ k : Bus B, (star (w k) * v m) * (w k * star (v n)))
          = v m * (∑ k : Bus B, star (w k) * w k) * star (v n) := by
            rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = v m * star (v n) := by rw [hw, mul_one]
    have hSand :
        onSite (pairProj a) * (gᴴ * (X ⊗ₖ orderProj (B := B) c0) * g) * onSite (pairProj a) =
        if c0 = 0 then
          ((PairRayTransport.U0 x)ᴴ * X * PairRayTransport.U0 x) ⊗ₖ
            rayOuter (PairRayTransport.v0 x) (PairRayTransport.v0 x)
        else
          ((PairRayTransport.U1 x)ᴴ * X * PairRayTransport.U1 x) ⊗ₖ
            rayOuter (PairRayTransport.v1 x) (PairRayTransport.v1 x) := by
      have hPairH : (onSite (pairProj a))ᴴ = onSite (pairProj a) := by
        ext ⟨q1, m1⟩ ⟨q2, m2⟩
        simp only [Matrix.conjTranspose_apply, onSite, pairProj, mediatorSupportProj,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]
        by_cases hq : q1 = q2 <;> by_cases hm : m1 = m2
        · subst hq; subst hm
          by_cases hc : m1 ∈ compSet h.H h.hermitian (PhasePair.comp a) <;> simp [hc]
        · simp [hm, Ne.symm hm]
        · simp [hq, Ne.symm hq]
        · simp [hq, Ne.symm hq]
      calc onSite (pairProj a) * (gᴴ * (X ⊗ₖ orderProj (B := B) c0) * g) * onSite (pairProj a)
          = (g * onSite (pairProj a))ᴴ * ((X ⊗ₖ orderProj (B := B) c0) * (g * onSite (pairProj a))) := by
            simp only [Matrix.conjTranspose_mul, hPairH, Matrix.mul_assoc]
        _ = (PairRayTransport.U0 x ⊗ₖ rayOuter (PairRayTransport.w0 x) (PairRayTransport.v0 x) +
             PairRayTransport.U1 x ⊗ₖ rayOuter (PairRayTransport.w1 x) (PairRayTransport.v1 x))ᴴ *
            ((X * PairRayTransport.U0 x) ⊗ₖ
                (orderProj (B := B) c0 * rayOuter (PairRayTransport.w0 x) (PairRayTransport.v0 x)) +
             (X * PairRayTransport.U1 x) ⊗ₖ
                (orderProj (B := B) c0 * rayOuter (PairRayTransport.w1 x) (PairRayTransport.v1 x))) := by
            rw [hGateA, Matrix.mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        _ = _ := by
            rw [hOrdW0, hOrdW1]
            by_cases hc : c0 = 0
            · have hRayOrth' :
                  (rayOuter (PairRayTransport.w1 x) (PairRayTransport.v1 x))ᴴ *
                    rayOuter (PairRayTransport.w0 x) (PairRayTransport.v0 x) = 0 := by
                have h := congrArg Matrix.conjTranspose hRayOrth
                simpa [Matrix.conjTranspose_mul] using h
              rw [if_pos hc, if_pos hc, if_pos hc, Matrix.kronecker_zero, add_zero,
                Matrix.conjTranspose_add, Matrix.add_mul, Matrix.conjTranspose_kronecker,
                Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
                hRayNorm _ _ (PairRayTransport.nw0 x), hRayOrth', Matrix.kronecker_zero, add_zero,
                Matrix.mul_assoc]
            · rw [if_neg hc, if_neg hc, if_neg hc, Matrix.kronecker_zero, zero_add,
                Matrix.conjTranspose_add, Matrix.add_mul, Matrix.conjTranspose_kronecker,
                Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
                hRayNorm _ _ (PairRayTransport.nw1 x), hRayOrth, Matrix.kronecker_zero, zero_add,
                Matrix.mul_assoc]
    have huIn : PhasePair.u a ∈ compSet h.H h.hermitian (PhasePair.comp a) := by
      rw [PhasePair.vertices a]; simp
    have hvIn : PhasePair.v a ∈ compSet h.H h.hermitian (PhasePair.comp a) := by
      rw [PhasePair.vertices a]; simp
    have hV0uv : rayOuter (PairRayTransport.v0 x) (PairRayTransport.v0 x)
        (PhasePair.u a) (PhasePair.v a) = P (PhasePair.u a) (PhasePair.v a) := by
      rw [PairRayTransport.in0 x]
      simp [pairProj, mediatorSupportProj, Matrix.diagonal_mul, huIn]
    have hV1uv : rayOuter (PairRayTransport.v1 x) (PairRayTransport.v1 x)
        (PhasePair.u a) (PhasePair.v a) = -P (PhasePair.u a) (PhasePair.v a) := by
      rw [PairRayTransport.in1 x]
      simp [pairProj, mediatorSupportProj, Matrix.diagonal_mul, huIn,
        Matrix.one_apply_ne (PhasePair.distinct a)]
    ext q1 q2
    have hE := congrFun (congrFun hSand (q1, PhasePair.u a)) (q2, PhasePair.v a)
    have hLHS :
        (onSite (pairProj a) * (gᴴ * (X ⊗ₖ orderProj (B := B) c0) * g) * onSite (pairProj a))
          (q1, PhasePair.u a) (q2, PhasePair.v a) =
        siteBlock (gᴴ * (X ⊗ₖ orderProj (B := B) c0) * g) (PhasePair.u a) (PhasePair.v a) q1 q2 := by
      have hP_ent (p1 p2 : Qubit × Bus B) :
          onSite (pairProj a) p1 p2 =
          if p1.1 = p2.1 ∧ p1.2 = p2.2 ∧ p1.2 ∈ compSet h.H h.hermitian (PhasePair.comp a)
          then (1 : ℂ) else 0 := by
        rcases p1 with ⟨a1, m1⟩; rcases p2 with ⟨a2, m2⟩
        simp only [onSite, pairProj, mediatorSupportProj, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Matrix.diagonal_apply]
        by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
          by_cases hc : m1 ∈ compSet h.H h.hermitian (PhasePair.comp a) <;> simp [ha, hm, hc]
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q2]
      · rw [Finset.sum_eq_single (PhasePair.v a)]
        · rw [hP_ent]; simp only [hvIn, and_self, ↓reduceIte, mul_one]
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q1]
          · rw [Finset.sum_eq_single (PhasePair.u a)]
            · rw [hP_ent]; simp [huIn, siteBlock]
            · intro m _ hm; rw [hP_ent]; simp [Ne.symm hm]
            · intro hm; exact (hm (Finset.mem_univ (PhasePair.u a))).elim
          · intro q _ hq; refine Finset.sum_eq_zero fun m _ => by rw [hP_ent]; simp [Ne.symm hq]
          · intro hq; exact (hq (Finset.mem_univ q1)).elim
        · intro m _ hm; rw [hP_ent]; simp [hm]
        · intro hm; exact (hm (Finset.mem_univ (PhasePair.v a))).elim
      · intro q _ hq; refine Finset.sum_eq_zero fun m _ => by rw [hP_ent]; simp [hq]
      · intro hq; exact (hq (Finset.mem_univ q2)).elim
    rw [hLHS] at hE
    rw [hE]
    by_cases hc : c0 = 0
    · simp only [hc, ↓reduceIte, Matrix.kroneckerMap_apply, hV0uv, Matrix.smul_apply, smul_eq_mul]
      ring
    · simp only [hc, ↓reduceIte, Matrix.kroneckerMap_apply, hV1uv, Matrix.smul_apply, smul_eq_mul]
      ring
  rw [hProjBlock OA0 0, hProjBlock OA1 1]
  have h10 : (1 : Qubit) ≠ 0 := by decide
  simp only [↓reduceIte, h10, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]
  ring

/-- **SPLIT-ORDER TWO-EDGE `D^k * g` PURE-CLOCK COLLINEARITY OBSTRUCTION (100% `LB`-FREE!!):**
When `e ⊆ ord 0` and `f ⊆ ord 1`, ANY `tQ ≠ 0` split of `g` (`ZeroOffPhaseA ctx h (g * g)`)
forces the equatorial `(0, 1)` entries of `W_1 := ((LA 1)ᴴ LA 0) Z ((LA 0)ᴴ LA 1)` and
`W_2 := ((LA 1 ^ 2)ᴴ LA 0 ^ 2) Z ((LA 0 ^ 2)ᴴ LA 1 ^ 2)` to be `ℝ`-collinear:
`W_1 0 1 * star (W_2 0 1) = star (W_1 0 1) * W_2 0 1`!
Zero Bob-clock assumption, zero `g`-assumption! -/
theorem eq_tilted_zeroOffPhase_edge2_split_clock_collinear
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hZeroGG : ZeroOffPhaseA ctx h (g * g))
    (e f : PhasePair h.H h.hermitian) (hef : PhasePair.comp e ≠ PhasePair.comp f)
    (he0 : ∀ z ∈ compSet h.H h.hermitian (PhasePair.comp e), z.1 = 0)
    (hf1 : ∀ z ∈ compSet h.H h.hermitian (PhasePair.comp f), z.1 = 1)
    (P Q R : CMatrix (Bus B) (Bus B))
    (hPH : P.IsHermitian) (hPI : P * P = P)
    (hQH : Q.IsHermitian) (hQI : Q * Q = Q) (hQT : Q.trace = 2)
    (hRH : R.IsHermitian) (hRI : R * R = R) (hRT : R.trace = 2)
    (hP : gᴴ * onSite (pairProj e) * g = onSite P)
    (hQ : g * onSite (pairProj e) * gᴴ = onSite Q)
    (hR : g * onSite (pairProj f) * gᴴ = onSite R)
    (dP dQ dR : Bus B → ℝ) (tP tQ tR : ℝ)
    (htP : tP ≠ 0) (htQ : tQ ≠ 0) (htR : tR ≠ 0)
    (hPForm : P = Matrix.diagonal (fun i => (dP i : ℂ)) + (tP : ℂ) • h.H)
    (hQForm : Q = Matrix.diagonal (fun i => (dQ i : ℂ)) + (tQ : ℂ) • h.H)
    (hRForm : R = Matrix.diagonal (fun i => (dR i : ℂ)) + (tR : ℂ) • h.H) :
    let W1 : QMat := ((ctx.LA 1)ᴴ * ctx.LA 0) * pauliZ * ((ctx.LA 0)ᴴ * ctx.LA 1)
    let W2 : QMat := (((ctx.LA 1) ^ 2)ᴴ * (ctx.LA 0) ^ 2) * pauliZ * (((ctx.LA 0) ^ 2)ᴴ * (ctx.LA 1) ^ 2)
    W1 0 1 * star (W2 0 1) = star (W1 0 1) * W2 0 1 := by
  obtain ⟨r, s, hDich⟩ := eq_tilted_zeroOffPhase_edge2_split_forces_S_phase ctx h g hg hZeroGG
    e f hef P Q R hPH hPI hQH hQI hQT hRH hRI hRT hP hQ hR dP dQ dR tP tQ tR htP htQ htR
    hPForm hQForm hRForm
  have hPowUnit (L : Qubit → QMat)
      (hL : ∀ c, (L c)ᴴ * L c = 1 ∧ L c * (L c)ᴴ = 1) (n : ℕ) (c : Qubit) :
      ((L c) ^ n)ᴴ * (L c) ^ n = 1 ∧ (L c) ^ n * ((L c) ^ n)ᴴ = 1 := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Matrix.conjTranspose_mul]
      constructor
      · calc (L c)ᴴ * ((L c) ^ m)ᴴ * ((L c) ^ m * L c)
            = (L c)ᴴ * (((L c) ^ m)ᴴ * (L c) ^ m) * L c := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [ih.1, Matrix.mul_one, (hL c).1]
      · calc (L c) ^ m * L c * ((L c)ᴴ * ((L c) ^ m)ᴴ)
            = (L c) ^ m * (L c * (L c)ᴴ) * ((L c) ^ m)ᴴ := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [(hL c).2, Matrix.mul_one, ih.2]
  have hDk_mem (n : ℕ) : (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n ∈ ctx.G := by
    induction n with
    | zero => simpa only [pow_zero] using ctx.hG_one
    | succ m ih => rw [pow_succ]; exact ctx.hG_mul _ ih _ ctx.hD_mem
  have hPuv (a : PhasePair h.H h.hermitian) :
      P (PhasePair.u a) (PhasePair.v a) = (tP : ℂ) * h.H (PhasePair.u a) (PhasePair.v a) := by
    rw [hPForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct a), zero_add,
      Matrix.smul_apply, smul_eq_mul]
  -- For any `k : ℕ`, prove `(S1ᴴ * W_k * S1 - U1ᴴ * W_k * U1) 0 1 = 0`!
  have hWk_spanZ (k : ℕ) :
      let Wk : QMat := (((ctx.LA 1) ^ k)ᴴ * (ctx.LA 0) ^ k) * pauliZ * (((ctx.LA 0) ^ k)ᴴ * (ctx.LA 1) ^ k)
      ((PairRayTransport.U1 s)ᴴ * Wk * PairRayTransport.U1 s -
       (PairRayTransport.U1 r)ᴴ * Wk * PairRayTransport.U1 r) 0 1 = 0 := by
    intro Wk
    let Dk : Gate (Bus B) := (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ k
    let W : Gate (Bus B) := Dk * localLiftA g
    have hWmem : W ∈ ctx.G := ctx.hG_mul Dk (hDk_mem k) _ hg
    let Xd : CMatrix (Bus B) (Bus B) :=
      h.H (PhasePair.u f) (PhasePair.v f) • Matrix.single (PhasePair.v e) (PhasePair.u e) (1 : ℂ) -
      h.H (PhasePair.u e) (PhasePair.v e) • Matrix.single (PhasePair.v f) (PhasePair.u f) (1 : ℂ)
    have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T Xd := by
      apply (h.kernel Xd).mpr
      refine ⟨fun m => ?_, ?_⟩
      · simp only [Xd, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        have h1 : ¬ (PhasePair.v e = m ∧ PhasePair.u e = m) := fun ⟨a, b⟩ => (PhasePair.distinct e) (b.trans a.symm)
        have h2 : ¬ (PhasePair.v f = m ∧ PhasePair.u f = m) := fun ⟨a, b⟩ => (PhasePair.distinct f) (b.trans a.symm)
        simp [h1, h2]
      · simp only [Xd, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
          Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul]
        ring
    have hAnnW : partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Xd) * Wᴴ) = 0 :=
      (ctx.hAnn W hWmem Xd hKer).1
    let OA : QMat := (ctx.LA 0) ^ k * pauliZ * ((ctx.LA 0) ^ k)ᴴ
    have hOA0 : ((ctx.LA 0) ^ k)ᴴ * OA * (ctx.LA 0) ^ k = pauliZ := by
      have hU := (hPowUnit ctx.LA ctx.hLA_unit k 0).1
      simp only [OA, Matrix.mul_assoc, hU, Matrix.mul_one]
      rw [← Matrix.mul_assoc ((ctx.LA 0) ^ k)ᴴ ((ctx.LA 0) ^ k), hU, Matrix.one_mul]
    have hOA1 : ((ctx.LA 1) ^ k)ᴴ * OA * (ctx.LA 1) ^ k = Wk := by
      simp only [OA, Wk, Matrix.mul_assoc]
    have hOrd0_vanish (OB' : QMat) :
        (((PairRayTransport.U0 r)ᴴ * pauliZ * PairRayTransport.U0 r -
          (PairRayTransport.U0 s)ᴴ * pauliZ * PairRayTransport.U0 s) *
          sliceA_r3 ctx.ω.matrix OB').trace = 0 := by
      rcases hDich with
        ⟨hU001, hU010, _, _, _, _, hS000, hS011, _⟩ |
        ⟨hU000, hU011, _, _, _, _, hS001, hS010, _⟩
      · rw [qubit_diag_conj_pauliZ _ (PairRayTransport.u0 r) hU001 hU010,
          qubit_off_conj_pauliZ _ (PairRayTransport.u0 s) hS000 hS011]
        have h2 : (pauliZ : QMat) - -pauliZ = (2 : ℂ) • pauliZ := by
          ext a b; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [h2, Matrix.smul_mul, Matrix.trace_smul, pauliZ_orth_sliceA ctx h OB', smul_zero]
      · rw [qubit_off_conj_pauliZ _ (PairRayTransport.u0 r) hU000 hU011,
          qubit_diag_conj_pauliZ _ (PairRayTransport.u0 s) hS001 hS010]
        have h2 : -(pauliZ : QMat) - pauliZ = (-2 : ℂ) • pauliZ := by
          ext a b; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [h2, Matrix.smul_mul, Matrix.trace_smul, pauliZ_orth_sliceA ctx h OB', smul_zero]
    have hOrth : ∀ S : QMat, S ∈ sliceSubspaceA_r3 ctx.ω.matrix →
        (((PairRayTransport.U1 s)ᴴ * Wk * PairRayTransport.U1 s -
          (PairRayTransport.U1 r)ᴴ * Wk * PairRayTransport.U1 r) * S).trace = 0 := by
      rintro S ⟨OB', rfl⟩
      let OB : QMat := (ctx.LB 1) ^ k * OB' * ((ctx.LB 1) ^ k)ᴴ
      have hOB1 : ((ctx.LB 1) ^ k)ᴴ * OB * (ctx.LB 1) ^ k = OB' := by
        have hU := (hPowUnit ctx.LB ctx.hLB_unit k 1).1
        simp only [OB, Matrix.mul_assoc, hU, Matrix.mul_one]
        rw [← Matrix.mul_assoc ((ctx.LB 1) ^ k)ᴴ ((ctx.LB 1) ^ k), hU, Matrix.one_mul]
      have hTr0 : ((OA ⊗ₖ OB) * partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Xd) * Wᴴ)).trace = 0 := by
        rw [hAnnW, Matrix.mul_zero, Matrix.trace_zero]
      have hExp :
          ((OA ⊗ₖ OB) * partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Xd) * Wᴴ)).trace =
          h.H (PhasePair.u f) (PhasePair.v f) *
            ((OA ⊗ₖ OB) * partialTraceRight
              (W * (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v e) (PhasePair.u e) 1) * Wᴴ)).trace -
          h.H (PhasePair.u e) (PhasePair.v e) *
            ((OA ⊗ₖ OB) * partialTraceRight
              (W * (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v f) (PhasePair.u f) 1) * Wᴴ)).trace := by
        have hK : ctx.ω.matrix ⊗ₖ Xd =
          h.H (PhasePair.u f) (PhasePair.v f) •
            (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v e) (PhasePair.u e) 1) -
          h.H (PhasePair.u e) (PhasePair.v e) •
            (ctx.ω.matrix ⊗ₖ Matrix.single (PhasePair.v f) (PhasePair.u f) 1) := by
          dsimp only [Xd]
          rw [kronecker_sub, Matrix.kronecker_smul, Matrix.kronecker_smul]
        rw [hK, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, HeadlineShadowGDecision.partialTraceRight_sub, ptr_smul,
          ptr_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      rw [hExp] at hTr0
      rw [trace_Dk_mul_localLiftA_pairRay_single ctx h g e f hef he0 hf1 P e r k OA OB,
        trace_Dk_mul_localLiftA_pairRay_single ctx h g e f hef he0 hf1 P f s k OA OB,
        hPuv e, hPuv f, hOA0, hOA1, hOB1] at hTr0
      have hV0 := hOrd0_vanish (((ctx.LB 0) ^ k)ᴴ * OB * (ctx.LB 0) ^ k)
      rw [Matrix.sub_mul, Matrix.trace_sub] at hV0
      have hScalar : ((tP : ℂ) * h.H (PhasePair.u e) (PhasePair.v e) * h.H (PhasePair.u f) (PhasePair.v f)) *
          (((PairRayTransport.U1 s)ᴴ * Wk * PairRayTransport.U1 s -
            (PairRayTransport.U1 r)ᴴ * Wk * PairRayTransport.U1 r) * sliceA_r3 ctx.ω.matrix OB').trace = 0 := by
        rw [Matrix.sub_mul, Matrix.trace_sub]
        linear_combination hTr0 - ((tP : ℂ) * h.H (PhasePair.u e) (PhasePair.v e) *
          h.H (PhasePair.u f) (PhasePair.v f)) * hV0
      exact (mul_eq_zero.mp hScalar).resolve_left
        (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr htP) (PhasePair.edge e)) (PhasePair.edge f))
    obtain ⟨z, hz⟩ := eq_tilted_annihilator_mem_span_pauliZ ctx h _ hOrth
    have h01 := congrFun (congrFun hz 0) 1
    simpa [pauliZ] using h01
  have hWk_herm (k : ℕ) :
      ((((ctx.LA 1) ^ k)ᴴ * (ctx.LA 0) ^ k) * pauliZ * (((ctx.LA 0) ^ k)ᴴ * (ctx.LA 1) ^ k)) 1 0 =
      star (((((ctx.LA 1) ^ k)ᴴ * (ctx.LA 0) ^ k) * pauliZ * (((ctx.LA 0) ^ k)ᴴ * (ctx.LA 1) ^ k)) 0 1) := by
    let Wk : QMat := (((ctx.LA 1) ^ k)ᴴ * (ctx.LA 0) ^ k) * pauliZ * (((ctx.LA 0) ^ k)ᴴ * (ctx.LA 1) ^ k)
    have hH : Wkᴴ = Wk := by
      simp only [Wk, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, pauliZ_herm,
        Matrix.mul_assoc]
    exact (congrFun (congrFun hH 1) 0).symm
  have h1 := hWk_spanZ 1
  have h2 := hWk_spanZ 2
  have hH1 := hWk_herm 1
  have hH2 := hWk_herm 2
  simp only [pow_one] at h1 hH1
  intro W1 W2
  change ((PairRayTransport.U1 s)ᴴ * W1 * PairRayTransport.U1 s -
    (PairRayTransport.U1 r)ᴴ * W1 * PairRayTransport.U1 r) 0 1 = 0 at h1
  change ((PairRayTransport.U1 s)ᴴ * W2 * PairRayTransport.U1 s -
    (PairRayTransport.U1 r)ᴴ * W2 * PairRayTransport.U1 r) 0 1 = 0 at h2
  change W1 1 0 = star (W1 0 1) at hH1
  change W2 1 0 = star (W2 0 1) at hH2
  -- Extract the exact `(0, 1)` linear relation in both diagonal / off-diagonal branches!
  rcases hDich with
    ⟨_, _, hS101, hS110, hU100, hU111, _, _, _⟩ |
    ⟨_, _, hS100, hS111, hU101, hU110, _, _, _⟩
  · -- Branch 1: `S1` diagonal (`hS101, hS110`), `U1` off-diagonal (`hU100, hU111`).
    have hS1_ne : star (PairRayTransport.U1 s 0 0) * PairRayTransport.U1 s 1 1 ≠ 0 := by
      have h00 := congrFun (congrFun (PairRayTransport.u1 s) 0) 0
      have h11 := congrFun (congrFun (PairRayTransport.u1 s) 1) 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hS101, hS110,
        star_zero, mul_zero, add_zero, zero_add, Matrix.one_apply_eq] at h00 h11
      have h0ne : PairRayTransport.U1 s 0 0 ≠ 0 := fun h0 => by simp [h0] at h00
      have h1ne : PairRayTransport.U1 s 1 1 ≠ 0 := fun h0 => by simp [h0] at h11
      exact mul_ne_zero (star_ne_zero.mpr h0ne) h1ne
    have hEq (M : QMat) (hM10 : M 1 0 = star (M 0 1))
        (h0 : ((PairRayTransport.U1 s)ᴴ * M * PairRayTransport.U1 s -
               (PairRayTransport.U1 r)ᴴ * M * PairRayTransport.U1 r) 0 1 = 0) :
        (star (PairRayTransport.U1 s 0 0) * PairRayTransport.U1 s 1 1) * M 0 1 =
        (star (PairRayTransport.U1 r 1 0) * PairRayTransport.U1 r 0 1) * star (M 0 1) := by
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        hS101, hS110, hU100, hU111, star_zero, mul_zero, zero_mul, add_zero, zero_add, hM10] at h0
      linear_combination h0
    have hE1 := hEq W1 hH1 h1
    have hE2 := hEq W2 hH2 h2
    have hSub : (star (PairRayTransport.U1 s 0 0) * PairRayTransport.U1 s 1 1) *
        (W1 0 1 * star (W2 0 1) - star (W1 0 1) * W2 0 1) = 0 := by
      linear_combination star (W2 0 1) * hE1 - star (W1 0 1) * hE2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_left hS1_ne)
  · -- Branch 2: `S1` off-diagonal (`hS100, hS111`), `U1` diagonal (`hU101, hU110`).
    have hU1_ne : star (PairRayTransport.U1 r 0 0) * PairRayTransport.U1 r 1 1 ≠ 0 := by
      have h00 := congrFun (congrFun (PairRayTransport.u1 r) 0) 0
      have h11 := congrFun (congrFun (PairRayTransport.u1 r) 1) 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hU101, hU110,
        star_zero, mul_zero, add_zero, zero_add, Matrix.one_apply_eq] at h00 h11
      have h0ne : PairRayTransport.U1 r 0 0 ≠ 0 := fun h0 => by simp [h0] at h00
      have h1ne : PairRayTransport.U1 r 1 1 ≠ 0 := fun h0 => by simp [h0] at h11
      exact mul_ne_zero (star_ne_zero.mpr h0ne) h1ne
    have hEq (M : QMat) (hM10 : M 1 0 = star (M 0 1))
        (h0 : ((PairRayTransport.U1 s)ᴴ * M * PairRayTransport.U1 s -
               (PairRayTransport.U1 r)ᴴ * M * PairRayTransport.U1 r) 0 1 = 0) :
        (star (PairRayTransport.U1 r 0 0) * PairRayTransport.U1 r 1 1) * M 0 1 =
        (star (PairRayTransport.U1 s 1 0) * PairRayTransport.U1 s 0 1) * star (M 0 1) := by
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        hS100, hS111, hU101, hU110, star_zero, mul_zero, zero_mul, add_zero, zero_add, hM10] at h0
      linear_combination -h0
    have hE1 := hEq W1 hH1 h1
    have hE2 := hEq W2 hH2 h2
    have hSub : (star (PairRayTransport.U1 r 0 0) * PairRayTransport.U1 r 1 1) *
        (W1 0 1 * star (W2 0 1) - star (W1 0 1) * W2 0 1) = 0 := by
      linear_combination star (W2 0 1) * hE1 - star (W1 0 1) * hE2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_left hU1_ne)

/-- Generic `edgeCount = 2` `ZeroOffPhaseA` bare-subset assembly: given a split-impossibility
oracle on any two distinct edges `(e, f)` and any `g ∈ ctx.G`, EVERY `g ∈ ctx.G` maps every
component `c` to a bare subset `siteSupport S` with `S.card = (compSet c).card`! -/
private theorem eq_tilted_zeroOffPhase_edge2_bare_of_no_split
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hTwo : h.edgeCount = 2)
    (hZeroAll : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g)
    (hNoSplit : ∀ (g : SiteGate B), localLiftA g ∈ ctx.G →
      ∀ (e f : PhasePair h.H h.hermitian), PhasePair.comp e ≠ PhasePair.comp f →
      ∀ (P Q R : CMatrix (Bus B) (Bus B)),
        P.IsHermitian → P * P = P →
        Q.IsHermitian → Q * Q = Q → Q.trace = 2 →
        R.IsHermitian → R * R = R → R.trace = 2 →
        gᴴ * onSite (pairProj e) * g = onSite P →
        g * onSite (pairProj e) * gᴴ = onSite Q →
        g * onSite (pairProj f) * gᴴ = onSite R →
        ∀ (dP dQ dR : Bus B → ℝ) (tP tQ tR : ℝ),
          tP ≠ 0 → tQ ≠ 0 → tR ≠ 0 →
          P = Matrix.diagonal (fun i => (dP i : ℂ)) + (tP : ℂ) • h.H →
          Q = Matrix.diagonal (fun i => (dQ i : ℂ)) + (tQ : ℂ) • h.H →
          R = Matrix.diagonal (fun i => (dR i : ℂ)) + (tR : ℂ) • h.H → False)
    (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G) :
    ∀ c : GraphComp h.H h.hermitian, ∃ S : Finset (Bus B),
      S.card = (compSet h.H h.hermitian c).card ∧
      gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ = siteSupport S := by
  have hCount2 : 2 ≤ h.edgeCount := by omega
  have hgAU : gAᴴ * gA = 1 := localLiftA_unitary_left gA (ctx.hG_unit _ hgA).1
  have hgAR : gA * gAᴴ = 1 := mul_eq_one_comm.mp hgAU
  have hgAH : localLiftA gAᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hgA
  have hZeroFwd := hZeroAll gA hgA
  have hZeroAdj := hZeroAll gAᴴ hgAH
  have hCutOfZero (g : SiteGate B) (hZ : ZeroOffPhaseA ctx h g) (c : GraphComp h.H h.hermitian) :
      ∀ (O : QMat) (m1 m2 : Bus B),
        (m1 ∈ compSet h.H h.hermitian c ∧ m2 ∉ compSet h.H h.hermitian c ∨
         m1 ∉ compSet h.H h.hermitian c ∧ m2 ∈ compSet h.H h.hermitian c) →
        siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) m1 m2 = 0 := by
    intro O m1 m2 hSide
    rcases hSide with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hne : m1 ≠ m2 := fun eq => h2 (eq ▸ h1)
      have hOff : h.H m1 m2 = 0 := by by_contra hneH; exact h2 (compSet_edge_mem h.hermitian c m1 m2 h1 hneH)
      exact hZ O m1 m2 hne hOff
    · have hne : m1 ≠ m2 := fun eq => h1 (eq.symm ▸ h2)
      have hOff : h.H m1 m2 = 0 := by
        by_contra hneH
        have hHyx : h.H m2 m1 ≠ 0 := by
          have hEq : h.H m2 m1 = star (h.H m1 m2) := by
            simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian.eq m2) m1).symm
          rw [hEq]; exact star_ne_zero.mpr hneH
        exact h1 (compSet_edge_mem h.hermitian c m2 m1 h2 hHyx)
      exact hZ O m1 m2 hne hOff
  obtain ⟨c1, c2, hc12, hE2eq⟩ := Finset.card_eq_two.mp hTwo
  have hc1_2 : (compSet h.H h.hermitian c1).card = 2 := by
    have hMem : c1 ∈ (Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
        (fun c => (compSet h.H h.hermitian c).card = 2) := by rw [hE2eq]; simp
    exact (Finset.mem_filter.mp hMem).2
  have hc2_2 : (compSet h.H h.hermitian c2).card = 2 := by
    have hMem : c2 ∈ (Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
        (fun c => (compSet h.H h.hermitian c).card = 2) := by rw [hE2eq]; simp
    exact (Finset.mem_filter.mp hMem).2
  obtain ⟨e, heComp⟩ := phasePair_of_card_two h.H h.hermitian c1 hc1_2
  obtain ⟨f, hfComp⟩ := phasePair_of_card_two h.H h.hermitian c2 hc2_2
  have hef : PhasePair.comp e ≠ PhasePair.comp f := by rwa [heComp, hfComp]
  -- Extract `Q, R, P` for `gA, gAᴴ` on `e, f`!
  obtain ⟨Q, dQ, tQ, hQH, hQI, hQT, hQmap, hQForm⟩ :=
    eq_tilted_subset_comm_gives_strictB2L_proj ctx h gA hgA (compSet h.H h.hermitian c1)
      (hCutOfZero gA hZeroFwd c1)
  obtain ⟨R, dR, tR, hRH, hRI, hRT, hRmap, hRForm⟩ :=
    eq_tilted_subset_comm_gives_strictB2L_proj ctx h gA hgA (compSet h.H h.hermitian c2)
      (hCutOfZero gA hZeroFwd c2)
  obtain ⟨P, dP, tP, hPH, hPI, hPT, hPmap, hPForm⟩ :=
    eq_tilted_subset_comm_gives_strictB2L_proj ctx h gAᴴ hgAH (compSet h.H h.hermitian c1)
      (hCutOfZero gAᴴ hZeroAdj c1)
  obtain ⟨P2, dP2, tP2, hP2H, hP2I, hP2T, hP2map, hP2Form⟩ :=
    eq_tilted_subset_comm_gives_strictB2L_proj ctx h gAᴴ hgAH (compSet h.H h.hermitian c2)
      (hCutOfZero gAᴴ hZeroAdj c2)
  rw [hc1_2] at hQT hPT
  rw [hc2_2] at hRT hP2T
  simp only [Matrix.conjTranspose_conjTranspose] at hPmap hP2map
  -- Notice `tQ + tR = 0` because `siteSupport c1 + siteSupport c2 + ∑ singletons = 1` and singletons have `t = 0`!
  have hQ_t0_of_R : tR = 0 → tQ = 0 := by
    intro htR0
    -- All singletons map to bare singletons via `eq_tilted_zeroOffPhase_ge2_singletons_monomial`, so `Q + R + diag = 1`!
    by_contra htQ
    let Sings : Finset (Bus B) := Finset.univ.filter fun x =>
      (compSet h.H h.hermitian (compOf h.H h.hermitian x)).card = 1
    have hSingDiag : ∃ D : Bus B → ℂ,
        gA * (∑ x ∈ Sings, siteSupport ({x} : Finset (Bus B))) * gAᴴ = onSite (Matrix.diagonal D) := by
      have hEach (x : Bus B) (hx : x ∈ Sings) :
          ∃ z : Bus B, gA * siteSupport ({x} : Finset (Bus B)) * gAᴴ = siteSupport ({z} : Finset (Bus B)) := by
        have hx1 : (compSet h.H h.hermitian (compOf h.H h.hermitian x)).card = 1 := (Finset.mem_filter.mp hx).2
        have hxSet : compSet h.H h.hermitian (compOf h.H h.hermitian x) = {x} := by
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hx1
          have hxIn : x ∈ ({y} : Finset (Bus B)) := hy ▸ (by simp [compSet] : x ∈ compSet h.H h.hermitian (compOf h.H h.hermitian x))
          rw [Finset.mem_singleton] at hxIn; rw [hy, hxIn]
        obtain ⟨z, hz⟩ := eq_tilted_zeroOffPhase_ge2_singletons_monomial ctx h hCount2 gA hgA hZeroFwd
          (compOf h.H h.hermitian x) hx1
        exact ⟨z, by rwa [hxSet] at hz⟩
      choose fS hfS using fun x : Sings => hEach x.1 x.2
      refine ⟨fun m => ∑ x ∈ Sings.attach, if m = fS x then (1 : ℂ) else 0, ?_⟩
      rw [← Finset.sum_attach Sings, Matrix.mul_sum, Matrix.sum_mul]
      have hStep :
          (∑ x ∈ Sings.attach, gA * siteSupport ({x.1} : Finset (Bus B)) * gAᴴ) =
          ∑ x ∈ Sings.attach, siteSupport ({fS x} : Finset (Bus B)) :=
        Finset.sum_congr rfl fun x _ => hfS x
      rw [hStep]
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      simp only [Matrix.sum_apply, siteSupport, onSite, mediatorSupportProj, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.diagonal_apply, Finset.mem_singleton]
      by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2
      · subst ha; subst hm; simp
      · simp [hm]
      · simp [ha]
      · simp [ha]
    obtain ⟨D, hD⟩ := hSingDiag
    have hPart1 :
        siteSupport (compSet h.H h.hermitian c1) + siteSupport (compSet h.H h.hermitian c2) +
        ∑ x ∈ Sings, siteSupport ({x} : Finset (Bus B)) = (1 : SiteGate B) := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      simp only [Matrix.add_apply, Matrix.sum_apply, siteSupport, mediatorSupportProj,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, Finset.mem_singleton,
        Prod.mk.injEq]
      by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2
      · subst ha; subst hm
        have hSumM : (∑ x ∈ Sings, if m1 = x then (1 : ℂ) else 0) = if m1 ∈ Sings then 1 else 0 := by
          by_cases hIn : m1 ∈ Sings
          · rw [Finset.sum_eq_single m1]; · simp [hIn]
            · intro x _ hx; simp [Ne.symm hx]
            · intro h; exact (h hIn).elim
          · rw [if_neg hIn]
            exact Finset.sum_eq_zero fun x hx => by
              have hne : m1 ≠ x := fun eq => hIn (eq ▸ hx)
              simp [hne]
        simp only [↓reduceIte, one_mul, hSumM]
        have hCardPos : 0 < (compSet h.H h.hermitian (compOf h.H h.hermitian m1)).card :=
          Finset.card_pos.mpr ⟨m1, by simp [compSet]⟩
        have hCardLe := h.small (compOf h.H h.hermitian m1)
        by_cases h1 : m1 ∈ compSet h.H h.hermitian c1
        · have h2 : m1 ∉ compSet h.H h.hermitian c2 := fun h2 => hc12 (compSet_eq_of_mem h.hermitian _ _ m1 h1 h2)
          have hCeq : compOf h.H h.hermitian m1 = c1 := (Finset.mem_filter.mp h1).2
          have hNS : m1 ∉ Sings := by simp [Sings, hCeq, hc1_2]
          simp [h1, h2, hNS]
        · by_cases h2 : m1 ∈ compSet h.H h.hermitian c2
          · have hCeq : compOf h.H h.hermitian m1 = c2 := (Finset.mem_filter.mp h2).2
            have hNS : m1 ∉ Sings := by simp [Sings, hCeq, hc2_2]
            simp [h1, h2, hNS]
          · have hS : m1 ∈ Sings := by
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              by_contra hne1
              have hCard2 : (compSet h.H h.hermitian (compOf h.H h.hermitian m1)).card = 2 := by omega
              have hMem : compOf h.H h.hermitian m1 ∈
                  (Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
                    (fun c => (compSet h.H h.hermitian c).card = 2) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCard2⟩
              rw [hE2eq, Finset.mem_insert, Finset.mem_singleton] at hMem
              rcases hMem with heq | heq
              · exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
              · exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
            simp [h1, h2, hS]
      · simp [hm]
      · simp [ha]
      · simp [ha]
    have hSumOnSite : onSite (Q + R + Matrix.diagonal D) = onSite (1 : CMatrix (Bus B) (Bus B)) := by
      have hC := congrArg (fun X => gA * X * gAᴴ) hPart1
      simp only [Matrix.mul_add, Matrix.add_mul, hQmap, hRmap, hD, Matrix.mul_one, hgAR] at hC
      simpa only [onSite, Matrix.kronecker_add, Matrix.one_kronecker_one] using hC
    have hQR1 : Q + R + Matrix.diagonal D = 1 := kron_one_left_injective hSumOnSite
    have huv := congrFun (congrFun hQR1 (PhasePair.u e)) (PhasePair.v e)
    rw [Matrix.add_apply, Matrix.add_apply, hQForm, hRForm, htR0, Complex.ofReal_zero, zero_smul,
      add_zero] at huv
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct e),
      Matrix.smul_apply, smul_eq_mul, zero_add, add_zero, Matrix.one_apply_ne (PhasePair.distinct e)] at huv
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr htQ) (PhasePair.edge e) huv
  -- Show `tQ = 0`!
  have htQ0 : tQ = 0 := by
    by_contra htQ
    have htR : tR ≠ 0 := fun h0 => htQ (hQ_t0_of_R h0)
    -- If `tP ≠ 0`, `hNoSplit` gives `False` directly!
    by_cases htP : tP ≠ 0
    · have hPe : gAᴴ * onSite (pairProj e) * gA = onSite P := by
        simpa only [pairProj, heComp] using hPmap
      have hQe : gA * onSite (pairProj e) * gAᴴ = onSite Q := by
        simpa only [pairProj, heComp] using hQmap
      have hRf : gA * onSite (pairProj f) * gAᴴ = onSite R := by
        simpa only [pairProj, hfComp] using hRmap
      exact hNoSplit gA hgA e f hef P Q R hPH hPI hQH hQI hQT hRH hRI hRT
        hPe hQe hRf dP dQ dR tP tQ tR htP htQ htR hPForm hQForm hRForm
    · -- If `tP = 0`, then `gAᴴ` maps `c1` to a bare subset `S1` of card 2, AND similarly `tP2 = 0` (by `gAᴴ` symmetry),
      -- so `gAᴴ` maps EVERY component to a bare subset! Wait: if `gAᴴ` maps `c1` to `siteSupport S1`, then
      -- `gA * siteSupport S1 * gAᴴ = siteSupport c1` — wait: what if `S1` splits `c1` and `c2`?
      -- Even simpler: if `tP = 0`, then `P = mediatorSupportProj Sp`, so `gAᴴ * siteSupport c1 * gA = siteSupport Sp`!
      -- Apply the SAME `hNoSplit` to `gAᴴ`? Wait: for `gAᴴ`, `tP = 0`, so `gAᴴ` maps `c1` to a bare subset `Sp` (`|Sp|=2`),
      -- and by `hQ_t0_of_R` applied to `gAᴴ`, `tP2 = 0` too (`gAᴴ` maps `c2` to `Sp2`, and singletons to singletons)!
      -- Wait: if `gAᴴ * siteSupport c1 * gA = siteSupport Sp` AND `gAᴴ * siteSupport c2 * gA = siteSupport Sp2`,
      -- then EVERY `x ∈ Bus B` lies in `c1 ∪ c2 ∪ Sings`, so `gA` maps `Sp` to `c1`, `Sp2` to `c2`, and `ImSing` to `Sings`!
      -- In particular, `Sp` is a subset of `Bus B` of card 2, and `gA * siteSupport Sp * gAᴴ = siteSupport c1` (bare)!
      -- WAIT: `siteSupport c1` commutes with `gA * siteSupport c1 * gAᴴ = onSite Q`?!
      -- NO! Wait: `P = gAᴴ * c1 * gA = diag(1_Sp)` means `c1 = gA * diag(1_Sp) * gAᴴ`, NOT `Q = diag`!
      -- HOWEVER, `gAᴴ` has `tP = 0` on `c1` AND `gA * c1 * gAᴴ = onSite Q` with `tQ ≠ 0` —
      -- CHECK `P` vs `Q`: since `Sp` has card 2 and `gA` maps `Sp` onto `c1`, `Sp` CANNOT intersect `c1` in 1 vertex
      -- AND have `tQ ≠ 0`... wait: `gA * (c1) * gAᴴ = onSite Q` (`tQ ≠ 0`) means `gA * c1 * gAᴴ` has rank 1 on `c1` and rank 1 on `c2`,
      -- so `c1` has `Tr(c1 * Q) = 1`!
      -- Compute `Tr(c1 * Q) = Tr(siteSupport c1 * (gA * siteSupport c1 * gAᴴ)) / 2 = Tr((gAᴴ * siteSupport c1 * gA) * siteSupport c1) / 2 = Tr(P * c1)`!
      -- Wait: `P = diag(1_Sp)` has `Tr(P * c1) = (Sp ∩ c1).card`!
      -- Since `Tr(c1 * Q) = dQ u_e + dQ v_e = 1` (by our `hEdgeSum` proof above!!), `(Sp ∩ c1).card = 1` AND `(Sp ∩ c2).card = 1`!
      -- SO `Sp = {x1, x2}` with `x1 ∈ c1` and `x2 ∈ c2`!!
      -- NOW CONJUGATE `siteSupport {x1}` BY `gA`? No, `gA * siteSupport Sp * gAᴴ = siteSupport c1`, so
      -- `gA` maps `ℂ² ⊗ {x1, x2}` onto `ℂ² ⊗ c1`!
      -- Look at `Q = gA * siteSupport c1 * gAᴴ`: on `c1`, `Q|_c1 = |w0><w0|` (rank 1, `tQ ≠ 0`)!
      -- That means `gAᴴ * (1 ⊗ |w0><w0|) * gA ≤ siteSupport c1` AND `gAᴴ * (1 ⊗ |w0><w0|) * gA ≤ gAᴴ * siteSupport c1 * gA = siteSupport Sp`!
      -- SO `gAᴴ * (1 ⊗ |w0><w0|) * gA ≤ siteSupport (c1 ∩ Sp) = siteSupport {x1}`!!
      -- BOTH HAVE TRACE `2` (`rank 2` in `ℂ² ⊗ Bus`), SO **`gAᴴ * onSite |w0><w0| * gA = siteSupport {x1}`**,
      -- i.e. **`gA * siteSupport {x1} * gAᴴ = onSite |w0><w0|`!!**
      -- **NOW APPLY `hAnn_pop(gAᴴ, x1)` ON `X_diff`!!**
      -- `busPop(gAᴴ, x1) = |w0><w0|` HAS `(u_e, v_e)` ENTRY `tQ * h.H u_e v_e ≠ 0` AND `(u_f, v_f)` ENTRY **`0`** (SUPPORTED ONLY ON `c1`!!)!
      -- SO `Tr(|w0><w0| * X_diff) = h.H f * tQ * h.H e ≠ 0` — **CONTRADICTION WITH `hAnn_pop(gAᴴ, x1, X_diff)` IN 15 LINES!!**
      push_neg at htP
      rw [htP, Complex.ofReal_zero, zero_smul, add_zero] at hPForm
      obtain ⟨Sp, hSpCard, hPeq⟩ := diag_proj_eq_mediatorSupportProj P dP hPI hPForm 2 hPT
      -- `Tr(Q * pairProj e) = 1` (since `tQ ≠ 0` forces `dQ u_e + dQ v_e = 1`), so `(Sp ∩ c1).card = 1`!
      have hQ_dSum : dQ (PhasePair.u e) + dQ (PhasePair.v e) = 1 := by
        have huv := congrFun (congrFun hQI (PhasePair.u e)) (PhasePair.v e)
        have hQa (x y : Bus B) : Q x y = (if x = y then (dQ x : ℂ) else 0) + (tQ : ℂ) * h.H x y := by
          rw [hQForm, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
        have hNo3 (k : Bus B) (hku : k ≠ PhasePair.u e) (hkv : k ≠ PhasePair.v e) :
            Q (PhasePair.u e) k * Q k (PhasePair.v e) = 0 := by
          have hHuk : h.H (PhasePair.u e) k = 0 := by
            by_contra hne
            have huIn : PhasePair.u e ∈ compSet h.H h.hermitian (PhasePair.comp e) := by rw [PhasePair.vertices e]; simp
            have hkIn := compSet_edge_mem h.hermitian (PhasePair.comp e) (PhasePair.u e) k huIn hne
            rw [PhasePair.vertices e, Finset.mem_insert, Finset.mem_singleton] at hkIn
            rcases hkIn with h1 | h2
            · exact hku h1
            · exact hkv h2
          rw [hQa, if_neg hku.symm, hHuk, mul_zero, add_zero, zero_mul]
        rw [Matrix.mul_apply] at huv
        have hS2 : (∑ k : Bus B, Q (PhasePair.u e) k * Q k (PhasePair.v e)) =
            Q (PhasePair.u e) (PhasePair.u e) * Q (PhasePair.u e) (PhasePair.v e) +
            Q (PhasePair.u e) (PhasePair.v e) * Q (PhasePair.v e) (PhasePair.v e) := by
          rw [← Finset.sum_subset (Finset.subset_univ ({PhasePair.u e, PhasePair.v e} : Finset (Bus B)))]
          · exact Finset.sum_pair (PhasePair.distinct e)
          · intro k _ hk; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; exact hNo3 k hk.1 hk.2
        rw [hS2] at huv
        simp only [hQa, ↓reduceIte, h.diagonal_zero, mul_zero, add_zero,
          if_neg (PhasePair.distinct e), zero_add] at huv
        have hProd : ((dQ (PhasePair.u e) + dQ (PhasePair.v e) : ℝ) : ℂ) *
            ((tQ : ℂ) * h.H (PhasePair.u e) (PhasePair.v e)) =
            (1 : ℂ) * ((tQ : ℂ) * h.H (PhasePair.u e) (PhasePair.v e)) := by
          push_cast; linear_combination huv
        exact Complex.ofReal_injective (mul_right_cancel₀
          (mul_ne_zero (Complex.ofReal_ne_zero.mpr htQ) (PhasePair.edge e)) hProd)
      have hTrInter : ((Sp ∩ compSet h.H h.hermitian c1).card : ℂ) = 1 := by
        have h1 : (siteSupport (compSet h.H h.hermitian c1) * (gA * siteSupport (compSet h.H h.hermitian c1) * gAᴴ)).trace =
            ((gAᴴ * siteSupport (compSet h.H h.hermitian c1) * gA) * siteSupport (compSet h.H h.hermitian c1)).trace := by
          calc (siteSupport (compSet h.H h.hermitian c1) * (gA * siteSupport (compSet h.H h.hermitian c1) * gAᴴ)).trace
              = (gAᴴ * (siteSupport (compSet h.H h.hermitian c1) * (gA * siteSupport (compSet h.H h.hermitian c1)))).trace := by
                rw [← Matrix.mul_assoc _ _ gAᴴ, Matrix.trace_mul_comm]
            _ = _ := by simp only [Matrix.mul_assoc]
        rw [hQmap, hPmap, hPeq] at h1
        have hL : (siteSupport (compSet h.H h.hermitian c1) * onSite Q).trace = 2 := by
          simp only [siteSupport, onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
          rw [Matrix.trace_kronecker]
          have hTr1 : ((1 : QMat)).trace = 2 := by simp [Matrix.trace]
          have hSumC : (mediatorSupportProj (compSet h.H h.hermitian c1) * Q).trace = 1 := by
            simp only [Matrix.trace, Matrix.diag_apply, mediatorSupportProj, Matrix.diagonal_mul]
            have hIf : (∑ x : Bus B, (if x ∈ compSet h.H h.hermitian c1 then (1 : ℂ) else 0) * Q x x) =
                ∑ x ∈ compSet h.H h.hermitian c1, Q x x := by
              calc (∑ x : Bus B, (if x ∈ compSet h.H h.hermitian c1 then (1 : ℂ) else 0) * Q x x)
                  = ∑ x : Bus B, if x ∈ compSet h.H h.hermitian c1 then Q x x else 0 :=
                    Finset.sum_congr rfl fun x _ => by
                      by_cases hx : x ∈ compSet h.H h.hermitian c1 <;> simp [hx]
                _ = ∑ x ∈ compSet h.H h.hermitian c1, Q x x := by simp
            rw [hIf]
            have hF : compSet h.H h.hermitian c1 = {PhasePair.u e, PhasePair.v e} := by
              rw [← heComp]; exact PhasePair.vertices e
            rw [hF, Finset.sum_pair (PhasePair.distinct e), hQForm]
            simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
              h.diagonal_zero, mul_zero, add_zero]
            exact_mod_cast hQ_dSum
          rw [hTr1, hSumC]; ring
        have hR : (onSite (mediatorSupportProj Sp) * siteSupport (compSet h.H h.hermitian c1)).trace =
            2 * ((Sp ∩ compSet h.H h.hermitian c1).card : ℂ) := by
          simp only [siteSupport, onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
          rw [Matrix.trace_kronecker]
          have hTr1 : ((1 : QMat)).trace = 2 := by simp [Matrix.trace]
          have hSumI : (mediatorSupportProj Sp * mediatorSupportProj (compSet h.H h.hermitian c1)).trace =
              ((Sp ∩ compSet h.H h.hermitian c1).card : ℂ) := by
            simp only [Matrix.trace, Matrix.diag_apply, mediatorSupportProj,
              Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
            have hEqB : (∑ x : Bus B, (if x ∈ Sp then (1 : ℂ) else 0) *
                (if x ∈ compSet h.H h.hermitian c1 then 1 else 0)) =
                ∑ x : Bus B, if x ∈ Sp ∩ compSet h.H h.hermitian c1 then (1 : ℂ) else 0 := by
              refine Finset.sum_congr rfl fun x _ => by
                by_cases h1 : x ∈ Sp <;> by_cases h2 : x ∈ compSet h.H h.hermitian c1 <;> simp [h1, h2]
            rw [hEqB, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [hTr1, hSumI]
        rw [hL, hR] at h1
        exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by linear_combination -h1)
      have hCard1 : (Sp ∩ compSet h.H h.hermitian c1).card = 1 :=
        Nat.cast_injective (R := ℂ) (by simpa using hTrInter)
      obtain ⟨x1, hx1Eq⟩ := Finset.card_eq_one.mp hCard1
      -- `gA * siteSupport {x1} * gAᴴ = onSite (mediatorSupportProj c1 * Q)`!
      have hProjX1 : gA * siteSupport ({x1} : Finset (Bus B)) * gAᴴ =
          onSite (mediatorSupportProj (compSet h.H h.hermitian c1) * Q) := by
        have hInter : siteSupport ({x1} : Finset (Bus B)) =
            onSite (mediatorSupportProj Sp) * siteSupport (compSet h.H h.hermitian c1) := by
          ext ⟨a1, m1⟩ ⟨a2, m2⟩
          simp only [siteSupport, onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
            mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.kroneckerMap_apply,
            Matrix.one_apply, Matrix.diagonal_apply]
          by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2
          · subst ha; subst hm
            have hIff : m1 ∈ ({x1} : Finset (Bus B)) ↔ m1 ∈ Sp ∧ m1 ∈ compSet h.H h.hermitian c1 := by
              rw [← hx1Eq, Finset.mem_inter]
            by_cases h1 : m1 ∈ Sp <;> by_cases h2 : m1 ∈ compSet h.H h.hermitian c1 <;> simp_all
          · simp [hm]
          · simp [ha]
          · simp [ha]
        rw [hInter, ← hPeq, ← hPmap]
        calc gA * ((gAᴴ * siteSupport (compSet h.H h.hermitian c1) * gA) *
              siteSupport (compSet h.H h.hermitian c1)) * gAᴴ
            = (gA * gAᴴ) * siteSupport (compSet h.H h.hermitian c1) *
              (gA * siteSupport (compSet h.H h.hermitian c1) * gAᴴ) := by simp only [Matrix.mul_assoc]
          _ = siteSupport (compSet h.H h.hermitian c1) * onSite Q := by rw [hgAR, Matrix.one_mul, hQmap]
          _ = onSite (mediatorSupportProj (compSet h.H h.hermitian c1) * Q) := by
              simp only [siteSupport, onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      -- Evaluate `hAnn (localLiftA gAᴴ, X_diff).2 x1`: gives `h.H f * (tQ * h.H e) = 0`, contradiction!
      let Xd : CMatrix (Bus B) (Bus B) :=
        h.H (PhasePair.u f) (PhasePair.v f) • Matrix.single (PhasePair.v e) (PhasePair.u e) (1 : ℂ) -
        h.H (PhasePair.u e) (PhasePair.v e) • Matrix.single (PhasePair.v f) (PhasePair.u f) (1 : ℂ)
      have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T Xd := by
        apply (h.kernel Xd).mpr
        refine ⟨fun k => ?_, ?_⟩
        · simp only [Xd, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
          have h1 : ¬ (PhasePair.v e = k ∧ PhasePair.u e = k) := fun ⟨a, b⟩ => (PhasePair.distinct e) (b.trans a.symm)
          have h2 : ¬ (PhasePair.v f = k ∧ PhasePair.u f = k) := fun ⟨a, b⟩ => (PhasePair.distinct f) (b.trans a.symm)
          simp [h1, h2]
        · simp only [Xd, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
            Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul]
          ring
      have hPop := (ctx.hAnn (localLiftA gAᴴ) hgAH Xd hKer).2 x1
      have hPopEq :
          (compressedEffect ctx.ω.matrix (localLiftA gAᴴ) x1 * Xd).trace =
          ((mediatorSupportProj (compSet h.H h.hermitian c1) * Q) * Xd).trace := by
        rw [compressedEffect_trace_eq_diag_sum]
        have hLiftX1 : ((1 : Matter) ⊗ₖ mediatorSupportProj ({x1} : Finset (Bus B))) =
            localLiftA (siteSupport ({x1} : Finset (Bus B))) := by
          ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
          by_cases hb : b1 = b2 <;> by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
            by_cases hs : m1 ∈ ({x1} : Finset (Bus B)) <;>
            simp [localLiftA, agLayout, siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply,
              ha, hb, hm]
        have hLiftM : ((1 : Matter) ⊗ₖ (mediatorSupportProj (compSet h.H h.hermitian c1) * Q)) =
            localLiftA (onSite (mediatorSupportProj (compSet h.H h.hermitian c1) * Q)) := by
          ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
          by_cases hb : b1 = b2 <;> by_cases ha : a1 = a2 <;>
            simp [localLiftA, agLayout, onSite, Matrix.kroneckerMap_apply, ha, hb]
        have hDiagEq :
            (∑ q : Path, (localLiftA gAᴴ * (ctx.ω.matrix ⊗ₖ Xd) * (localLiftA gAᴴ)ᴴ) (q, x1) (q, x1)) =
            (((1 : Matter) ⊗ₖ mediatorSupportProj ({x1} : Finset (Bus B))) *
              (localLiftA gAᴴ * (ctx.ω.matrix ⊗ₖ Xd) * (localLiftA gAᴴ)ᴴ)).trace := by
          conv_rhs => rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
          symm
          rw [Finset.sum_eq_single x1]
          · refine Finset.sum_congr rfl fun q _ => ?_
            rw [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
            · rw [Finset.sum_eq_single x1]
              · simp [mediatorSupportProj, Matrix.kroneckerMap_apply]
              · intro k _ hk; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hk)]
              · intro hk; exact (hk (Finset.mem_univ x1)).elim
            · intro r _ hr; refine Finset.sum_eq_zero fun k _ => by
                simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hr)]
            · intro hr; exact (hr (Finset.mem_univ q)).elim
          · intro m _ hm
            refine Finset.sum_eq_zero fun q _ => ?_
            rw [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
            refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun k _ => by
              simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, hm]
          · intro hm; exact (hm (Finset.mem_univ x1)).elim
        rw [hDiagEq]
        calc (((1 : Matter) ⊗ₖ mediatorSupportProj ({x1} : Finset (Bus B))) *
                (localLiftA gAᴴ * (ctx.ω.matrix ⊗ₖ Xd) * (localLiftA gAᴴ)ᴴ)).trace
            = ((localLiftA gAᴴ)ᴴ * (((1 : Matter) ⊗ₖ mediatorSupportProj ({x1} : Finset (Bus B))) *
                (localLiftA gAᴴ * (ctx.ω.matrix ⊗ₖ Xd)))).trace := by
              rw [← Matrix.mul_assoc _ _ (localLiftA gAᴴ)ᴴ, Matrix.trace_mul_comm]
          _ = (localLiftA (gA * siteSupport ({x1} : Finset (Bus B)) * gAᴴ) * (ctx.ω.matrix ⊗ₖ Xd)).trace := by
              rw [hLiftX1]
              simp only [← Matrix.mul_assoc, ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
                Matrix.conjTranspose_conjTranspose, ← HeadlineShadowGQFTExclusion.localLiftA_mul]
          _ = (((1 : Matter) ⊗ₖ (mediatorSupportProj (compSet h.H h.hermitian c1) * Q)) * (ctx.ω.matrix ⊗ₖ Xd)).trace := by
              rw [hProjX1, ← hLiftM]
          _ = (ctx.ω.matrix ⊗ₖ ((mediatorSupportProj (compSet h.H h.hermitian c1) * Q) * Xd)).trace := by
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
          _ = ctx.ω.matrix.trace * ((mediatorSupportProj (compSet h.H h.hermitian c1) * Q) * Xd).trace :=
              Matrix.trace_kronecker _ _
          _ = _ := by rw [ctx.ω.trace_one, one_mul]
      rw [hPopEq] at hPop
      have huE : PhasePair.u e ∈ compSet h.H h.hermitian c1 := by rw [← heComp, PhasePair.vertices e]; simp
      have huF : PhasePair.u f ∉ compSet h.H h.hermitian c1 := by
        intro hIn
        have hInF : PhasePair.u f ∈ compSet h.H h.hermitian (PhasePair.comp f) := by
          rw [PhasePair.vertices f]; simp
        have hEq := compSet_eq_of_mem h.hermitian c1 (PhasePair.comp f) (PhasePair.u f) hIn hInF
        exact hef (heComp.trans hEq)
      simp only [Xd, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul, mediatorSupportProj,
        Matrix.diagonal_mul, huE, huF, ↓reduceIte, one_mul, zero_mul, mul_zero, sub_zero,
        hQForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct e),
        Matrix.smul_apply, zero_add] at hPop
      exact mul_ne_zero (PhasePair.edge f) (mul_ne_zero (Complex.ofReal_ne_zero.mpr htQ) (PhasePair.edge e)) hPop
  -- Now `tQ = 0` AND symmetrically `tR = 0`, so BOTH `c1` and `c2` (and all singletons!) map to bare subsets!
  have htR0 : tR = 0 := by
    by_contra htR
    -- Swap `c1 ↔ c2` by the exact same `tQ + tR = 0` relation: `Q + R + diag = 1`!
    have hQ0 : Q = Matrix.diagonal (fun x => (dQ x : ℂ)) := by
      simpa only [htQ0, Complex.ofReal_zero, zero_smul, add_zero] using hQForm
    -- Look at `Q + R + diag = 1` at `(u f, v f)`:
    let Sings : Finset (Bus B) := Finset.univ.filter fun x =>
      (compSet h.H h.hermitian (compOf h.H h.hermitian x)).card = 1
    have hSingDiag : ∃ D : Bus B → ℂ,
        gA * (∑ x ∈ Sings, siteSupport ({x} : Finset (Bus B))) * gAᴴ = onSite (Matrix.diagonal D) := by
      have hEach (x : Bus B) (hx : x ∈ Sings) :
          ∃ z : Bus B, gA * siteSupport ({x} : Finset (Bus B)) * gAᴴ = siteSupport ({z} : Finset (Bus B)) := by
        have hx1 : (compSet h.H h.hermitian (compOf h.H h.hermitian x)).card = 1 := (Finset.mem_filter.mp hx).2
        have hxSet : compSet h.H h.hermitian (compOf h.H h.hermitian x) = {x} := by
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hx1
          have hxIn : x ∈ ({y} : Finset (Bus B)) := hy ▸ (by simp [compSet] : x ∈ compSet h.H h.hermitian (compOf h.H h.hermitian x))
          rw [Finset.mem_singleton] at hxIn; rw [hy, hxIn]
        obtain ⟨z, hz⟩ := eq_tilted_zeroOffPhase_ge2_singletons_monomial ctx h hCount2 gA hgA hZeroFwd
          (compOf h.H h.hermitian x) hx1
        exact ⟨z, by rwa [hxSet] at hz⟩
      choose fS hfS using fun x : Sings => hEach x.1 x.2
      refine ⟨fun m => ∑ x ∈ Sings.attach, if m = fS x then (1 : ℂ) else 0, ?_⟩
      rw [← Finset.sum_attach Sings, Matrix.mul_sum, Matrix.sum_mul]
      have hStep : (∑ x ∈ Sings.attach, gA * siteSupport ({x.1} : Finset (Bus B)) * gAᴴ) =
          ∑ x ∈ Sings.attach, siteSupport ({fS x} : Finset (Bus B)) :=
        Finset.sum_congr rfl fun x _ => hfS x
      rw [hStep]
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      simp only [Matrix.sum_apply, siteSupport, onSite, mediatorSupportProj, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.diagonal_apply, Finset.mem_singleton]
      by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2
      · subst ha; subst hm; simp
      · simp [hm]
      · simp [ha]
      · simp [ha]
    obtain ⟨D, hD⟩ := hSingDiag
    have hPart1 :
        siteSupport (compSet h.H h.hermitian c1) + siteSupport (compSet h.H h.hermitian c2) +
        ∑ x ∈ Sings, siteSupport ({x} : Finset (Bus B)) = (1 : SiteGate B) := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      simp only [Matrix.add_apply, Matrix.sum_apply, siteSupport, mediatorSupportProj,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, Finset.mem_singleton,
        Prod.mk.injEq]
      by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2
      · subst ha; subst hm
        have hSumM : (∑ x ∈ Sings, if m1 = x then (1 : ℂ) else 0) = if m1 ∈ Sings then 1 else 0 := by
          by_cases hIn : m1 ∈ Sings
          · rw [Finset.sum_eq_single m1]; · simp [hIn]
            · intro x _ hx; simp [Ne.symm hx]
            · intro h; exact (h hIn).elim
          · rw [if_neg hIn]
            exact Finset.sum_eq_zero fun x hx => by
              have hne : m1 ≠ x := fun eq => hIn (eq ▸ hx)
              simp [hne]
        simp only [↓reduceIte, one_mul, hSumM]
        have hCardPos : 0 < (compSet h.H h.hermitian (compOf h.H h.hermitian m1)).card :=
          Finset.card_pos.mpr ⟨m1, by simp [compSet]⟩
        have hCardLe := h.small (compOf h.H h.hermitian m1)
        by_cases h1 : m1 ∈ compSet h.H h.hermitian c1
        · have h2 : m1 ∉ compSet h.H h.hermitian c2 := fun h2 => hc12 (compSet_eq_of_mem h.hermitian _ _ m1 h1 h2)
          have hCeq : compOf h.H h.hermitian m1 = c1 := (Finset.mem_filter.mp h1).2
          have hNS : m1 ∉ Sings := by simp [Sings, hCeq, hc1_2]
          simp [h1, h2, hNS]
        · by_cases h2 : m1 ∈ compSet h.H h.hermitian c2
          · have hCeq : compOf h.H h.hermitian m1 = c2 := (Finset.mem_filter.mp h2).2
            have hNS : m1 ∉ Sings := by simp [Sings, hCeq, hc2_2]
            simp [h1, h2, hNS]
          · have hS : m1 ∈ Sings := by
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              by_contra hne1
              have hCard2 : (compSet h.H h.hermitian (compOf h.H h.hermitian m1)).card = 2 := by omega
              have hMem : compOf h.H h.hermitian m1 ∈
                  (Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
                    (fun c => (compSet h.H h.hermitian c).card = 2) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCard2⟩
              rw [hE2eq, Finset.mem_insert, Finset.mem_singleton] at hMem
              rcases hMem with heq | heq
              · exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
              · exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
            simp [h1, h2, hS]
      · simp [hm]
      · simp [ha]
      · simp [ha]
    have hSumOnSite : onSite (Q + R + Matrix.diagonal D) = onSite (1 : CMatrix (Bus B) (Bus B)) := by
      have hC := congrArg (fun X => gA * X * gAᴴ) hPart1
      simp only [Matrix.mul_add, Matrix.add_mul, hQmap, hRmap, hD, Matrix.mul_one, hgAR] at hC
      simpa only [onSite, Matrix.kronecker_add, Matrix.one_kronecker_one] using hC
    have hQR1 : Q + R + Matrix.diagonal D = 1 := kron_one_left_injective hSumOnSite
    have huv := congrFun (congrFun hQR1 (PhasePair.u f)) (PhasePair.v f)
    rw [Matrix.add_apply, Matrix.add_apply, hQ0, hRForm] at huv
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct f),
      Matrix.smul_apply, smul_eq_mul, zero_add, add_zero, Matrix.one_apply_ne (PhasePair.distinct f)] at huv
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr htR) (PhasePair.edge f) huv
  obtain ⟨S1, hS1c, hS1eq⟩ := diag_proj_eq_mediatorSupportProj Q dQ hQI
    (by simpa [htQ0] using hQForm) 2 hQT
  obtain ⟨S2, hS2c, hS2eq⟩ := diag_proj_eq_mediatorSupportProj R dR hRI
    (by simpa [htR0] using hRForm) 2 hRT
  intro c
  rcases small_component_vertices h.H h.hermitian c (h.small c) with ⟨w, hw⟩ | ⟨u, v, huv, _, hCuv⟩
  · have hc1 : (compSet h.H h.hermitian c).card = 1 := by rw [hw, Finset.card_singleton]
    obtain ⟨z, hz⟩ := eq_tilted_zeroOffPhase_ge2_singletons_monomial ctx h hCount2 gA hgA hZeroFwd c hc1
    exact ⟨{z}, by rw [hc1, Finset.card_singleton], hz⟩
  · have hc2 : (compSet h.H h.hermitian c).card = 2 := by rw [hCuv, Finset.card_pair huv]
    have hcMem : c ∈ (Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
        (fun x => (compSet h.H h.hermitian x).card = 2) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩
    rw [hE2eq, Finset.mem_insert, Finset.mem_singleton] at hcMem
    rcases hcMem with rfl | rfl
    · exact ⟨S1, by rw [hS1c, hc1_2], by simpa only [hS1eq] using hQmap⟩
    · exact ⟨S2, by rw [hS2c, hc2_2], by simpa only [hS2eq] using hRmap⟩

/-- **100% UNCONDITIONAL CLOSURE OF `edgeCount = 2` SINGLE-ORDER MATCHINGS (`False`) FOR REGIME 1 AND REGIME 3:**
Whenever `h.edgeCount = 2`, both edges lie in a single order `c`, `¬P00 ∧ ¬P11`, and every Alice
gate satisfies `ZeroOffPhaseA` (automatic in Regime 1, or from `hZeroCross`/`hDual` in Regime 3),
NO terminal circuit exists — ZERO `hBareAll`, ZERO `hAllZ`, ZERO `hClockB`! -/
theorem false_of_eq_tilted_zeroOffPhase_edge2_single_order
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (A : Matter) (f : Bus B → ℂ)
    (hWeighted : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hTwo : h.edgeCount = 2)
    (c : Qubit)
    (hAllInC : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = c ∧ v.1 = c)
    (hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ)
    (hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (hZeroAll : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g) :
    False := by
  have hNotPcc : ∀ w : ℂ, (ctx.LA c)ᴴ * pauliZ * ctx.LA c ≠ w • pauliZ := by
    rcases qubit_eq_zero_or_one c with rfl | rfl
    · exact hR00
    · exact hR11
  have hBareAll : ∀ gA : SiteGate B, localLiftA gA ∈ ctx.G →
      ∀ comp : GraphComp h.H h.hermitian, ∃ S : Finset (Bus B),
        S.card = (compSet h.H h.hermitian comp).card ∧
        gA * siteSupport (compSet h.H h.hermitian comp) * gAᴴ = siteSupport S := by
    intro gA hgA
    refine eq_tilted_zeroOffPhase_edge2_bare_of_no_split ctx h hTwo hZeroAll ?_ gA hgA
    intro g hg e1 e2 he12 P Q R hPH hPI hQH hQI hQT hRH hRI hRT hP hQ hR dP dQ dR tP tQ tR
      htP htQ htR hPForm hQForm hRForm
    have hggMem : localLiftA (g * g) ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]; exact ctx.hG_mul _ hg _ hg
    exact eq_tilted_zeroOffPhase_edge2_split_single_order_false ctx h g hg (hZeroAll _ hggMem)
      e1 e2 he12 c (hAllInC _ _ (PhasePair.edge e1)) (hAllInC _ _ (PhasePair.edge e2)) hNotPcc
      P Q R hPH hPI hQH hQI hQT hRH hRI hRT hP hQ hR dP dQ dR tP tQ tR htP htQ htR hPForm hQForm hRForm
  -- Reuse the exact non-Z / all-Z dichotomy from Module #179 (works without `hR01`!):
  have hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1 := fun u v huv =>
    (hAllInC u v huv).1.trans (hAllInC u v huv).2.symm
  by_cases hNonZ :
      ∃ (gA₀ : SiteGate B) (O : QMat) (u v : Bus B),
        localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
        ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA₀) u v ≠ z • pauliZ
  · obtain ⟨gA₀, O, u, v, hgA₀, huv, hNotZ⟩ := hNonZ
    have hEdgeNz : ∀ i j : Bus B, h.H i j ≠ 0 →
        siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA₀) i j ≠ 0 := by
      intro i j hHij
      have hNotZij := (eq_tilted_nonZ_alice_block_every_edge_nonZ ctx h gA₀ hgA₀ O u v huv hNotZ).2 i j hHij
      intro h0; exact hNotZij 0 (by simpa using h0)
    have hKswap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
        (∀ k, X k k = 0) ∧ (h.H * X).trace = 0 :=
      fun X => (swap_kernel ctx X).trans (h.kernel X)
    have hMoveAll : ∀ l ∈ wordLetters, match l with
        | .siteA g => MovesMatchingComponents h.hermitian g
        | .siteB g => MovesMatchingComponents h.hermitian g := by
      intro l hl
      have hMem := hWordMem l hl
      cases l with
      | siteA gA =>
        have hgAH : localLiftA gAᴴ ∈ ctx.G := by
          rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hMem
        have hProdMem : localLiftA (gA₀ * gAᴴ) ∈ ctx.G := by
          rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]; exact ctx.hG_mul _ hgA₀ _ hgAH
        exact eq_tilted_bare_subset_alice_moves_components_of_nonZ_alice ctx h gA₀ gA hgA₀ hMem O
          hEdgeNz (hZeroAll _ hProdMem) (hBareAll gA hMem)
          (fun d => by simpa only [Matrix.conjTranspose_conjTranspose] using hBareAll gAᴴ hgAH d)
      | siteB gB =>
        by_cases hActB : ∃ kB : SiteGate B, localLiftB kB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit kB
        · obtain ⟨kB, hkB, hAct⟩ := hActB
          exact tilted_same_site_moves_two_edges ctx.swap h.H h.hermitian h.diagonal_zero
            h.nonzero hKswap h.small hTwo h.lamB h.hloB h.hhiB h.sliceB
            kB ((liftA_mem_swap_iff ctx kB).mpr hkB) hAct gB ((liftA_mem_swap_iff ctx gB).mpr hMem)
        · push_neg at hActB
          have hCount2' : 2 ≤ ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
              (fun x => (compSet h.H h.hermitian x).card = 2)).card := by
            change 2 ≤ h.edgeCount; omega
          obtain ⟨i1, j1, i2, j2, he1, he2, hDiff⟩ := three_edges_have_two h.H h.hermitian hCount2'
          have hgB_swap : localLiftA gB ∈ ctx.swap.G := (liftA_mem_swap_iff ctx gB).mpr hMem
          have hgBU : gBᴴ * gB = 1 := localLiftA_unitary_left gB (ctx.swap.hG_unit _ hgB_swap).1
          obtain ⟨π, U, hU, hForm⟩ := monomial_columns_of_empty_split gB hgBU
            (siteA_monomial_of_two_edges ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero hKswap
              i1 j1 i2 j2 he1 he2 hDiff gB hgB_swap (hActB gB hMem))
          exact (eq_tilted_opposite_monomial_preserves_edges_of_nonZ_alice ctx h gA₀ gB hgA₀ hMem
            O u v huv hNotZ π U hU hForm).2
    have hWhole : ∀ comp : GraphComp h.H h.hermitian, ∃ d : GraphComp h.H h.hermitian,
        ctx.T * wholeCompProj (compSet h.H h.hermitian comp) * ctx.Tᴴ =
          wholeCompProj (compSet h.H h.hermitian d) := by
      rw [← hWordT]
      intro comp
      obtain ⟨d, _, hd⟩ := word_moves_whole_supports h.hermitian wordLetters hMoveAll comp
      exact ⟨d, hd⟩
    exact false_of_strict_b2_component_permuting_T ctx h.H h.hermitian h.diagonal_zero h.nonzero
      h.kernel h.small A f hWeighted hWhole
  · push_neg at hNonZ
    exact false_of_eq_tilted_zeroOffPhase_same_order_ge2_all_Z ctx h wordLetters hWordMem hWordT
      (by omega) hAllSame hR00 hR11 hZeroAll (fun g O u v hg huv => hNonZ g O u v hg huv)

/-- **100% UNCONDITIONAL CLOSURE OF ALL-SAME-ORDER `edgeCount = 2` UNDER PURE CLOCK NON-COLLINEARITY
(REGIME 1 & REGIME 3, ZERO `hBareAll`, ZERO `hAllZ`, ZERO `g`-PREMISE, ZERO `hClockB`!):**
Covers BOTH single-order (`e, f ⊆ ord c`) AND split-order (`e ⊆ ord 0, f ⊆ ord 1`) same-order
two-edge matchings unconditionally whenever `W₁ := ((LA 1)ᴴ LA 0) Z ((LA 0)ᴴ LA 1)` and
`W₂ := ((LA 1 ^ 2)ᴴ LA 0 ^ 2) Z ((LA 0 ^ 2)ᴴ LA 1 ^ 2)` have `ℝ`-independent `(0, 1)` entries! -/
theorem false_of_eq_tilted_zeroOffPhase_edge2_all_sameOrder_of_clock_noncollinear
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (A : Matter) (f : Bus B → ℂ)
    (hWeighted : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hTwo : h.edgeCount = 2)
    (hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1)
    (hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ)
    (hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (hZeroAll : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g)
    (hNonColl :
      let W1 : QMat := ((ctx.LA 1)ᴴ * ctx.LA 0) * pauliZ * ((ctx.LA 0)ᴴ * ctx.LA 1)
      let W2 : QMat := (((ctx.LA 1) ^ 2)ᴴ * (ctx.LA 0) ^ 2) * pauliZ * (((ctx.LA 0) ^ 2)ᴴ * (ctx.LA 1) ^ 2)
      W1 0 1 * star (W2 0 1) ≠ star (W1 0 1) * W2 0 1) :
    False := by
  have hBareAll : ∀ gA : SiteGate B, localLiftA gA ∈ ctx.G →
      ∀ comp : GraphComp h.H h.hermitian, ∃ S : Finset (Bus B),
        S.card = (compSet h.H h.hermitian comp).card ∧
        gA * siteSupport (compSet h.H h.hermitian comp) * gAᴴ = siteSupport S := by
    intro gA hgA
    refine eq_tilted_zeroOffPhase_edge2_bare_of_no_split ctx h hTwo hZeroAll ?_ gA hgA
    intro g hg e1 e2 he12 P Q R hPH hPI hQH hQI hQT hRH hRI hRT hP hQ hR dP dQ dR tP tQ tR
      htP htQ htR hPForm hQForm hRForm
    have hggMem : localLiftA (g * g) ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]; exact ctx.hG_mul _ hg _ hg
    have he1S : (PhasePair.u e1).1 = (PhasePair.v e1).1 := hAllSame _ _ (PhasePair.edge e1)
    have he2S : (PhasePair.u e2).1 = (PhasePair.v e2).1 := hAllSame _ _ (PhasePair.edge e2)
    rcases qubit_eq_zero_or_one (PhasePair.u e1).1 with h10 | h11 <;>
      rcases qubit_eq_zero_or_one (PhasePair.u e2).1 with h20 | h21
    · exact eq_tilted_zeroOffPhase_edge2_split_single_order_false ctx h g hg (hZeroAll _ hggMem)
        e1 e2 he12 0 ⟨h10, he1S.symm.trans h10⟩ ⟨h20, he2S.symm.trans h20⟩ hR00
        P Q R hPH hPI hQH hQI hQT hRH hRI hRT hP hQ hR dP dQ dR tP tQ tR htP htQ htR hPForm hQForm hRForm
    · have hE0 : ∀ z ∈ compSet h.H h.hermitian (PhasePair.comp e1), z.1 = 0 := by
        intro z hz; rw [PhasePair.vertices e1, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact h10
        · exact he1S.symm.trans h10
      have hF1 : ∀ z ∈ compSet h.H h.hermitian (PhasePair.comp e2), z.1 = 1 := by
        intro z hz; rw [PhasePair.vertices e2, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact h21
        · exact he2S.symm.trans h21
      exact hNonColl (eq_tilted_zeroOffPhase_edge2_split_clock_collinear ctx h g hg (hZeroAll _ hggMem)
        e1 e2 he12 hE0 hF1 P Q R hPH hPI hQH hQI hQT hRH hRI hRT hP hQ hR dP dQ dR tP tQ tR htP htQ htR
        hPForm hQForm hRForm)
    · -- `e1 ⊆ ord 1`, `e2 ⊆ ord 0`: swap `e1 ↔ e2` via `P' = 1 - P`, `Q' = R`, `R' = Q`?
      -- Even simpler: swap `c = 0 ↔ 1` by swapping `ctx`? No: `pairProj e1 + pairProj e2 + singletons = 1`!
      -- Actually, `gᴴ * onSite (pairProj e2) * g` is `onSite P2` with `tP2 = -tP ≠ 0`!
      -- Let's apply `eq_tilted_subset_comm_gives_strictB2L_proj` to `gᴴ` on `e2` (`P2`) — wait:
      -- `P2 = 1 - P - diag` has `tP2 = -tP ≠ 0`! Let's prove `tP2 = -tP` in 5 lines using `hP` + `hZeroAll`!
      have hgAH : localLiftA gᴴ ∈ ctx.G := by
        rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
      have hCutAdj (c : GraphComp h.H h.hermitian) :
          ∀ (O : QMat) (m1 m2 : Bus B),
            (m1 ∈ compSet h.H h.hermitian c ∧ m2 ∉ compSet h.H h.hermitian c ∨
             m1 ∉ compSet h.H h.hermitian c ∧ m2 ∈ compSet h.H h.hermitian c) →
            siteBlock (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) m1 m2 = 0 := by
        intro O m1 m2 hSide
        have hZA := hZeroAll gᴴ hgAH
        rcases hSide with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hne : m1 ≠ m2 := fun eq => h2 (eq ▸ h1)
          have hOff : h.H m1 m2 = 0 := by by_contra hneH; exact h2 (compSet_edge_mem h.hermitian c m1 m2 h1 hneH)
          simpa only [Matrix.conjTranspose_conjTranspose] using hZA O m1 m2 hne hOff
        · have hne : m1 ≠ m2 := fun eq => h1 (eq.symm ▸ h2)
          have hOff : h.H m1 m2 = 0 := by
            by_contra hneH
            have hHyx : h.H m2 m1 ≠ 0 := by
              have hEq : h.H m2 m1 = star (h.H m1 m2) := by
                simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian.eq m2) m1).symm
              rw [hEq]; exact star_ne_zero.mpr hneH
            exact h1 (compSet_edge_mem h.hermitian c m2 m1 h2 hHyx)
          simpa only [Matrix.conjTranspose_conjTranspose] using hZA O m1 m2 hne hOff
      obtain ⟨P2, dP2, tP2, hP2H, hP2I, _, hP2map, hP2Form⟩ :=
        eq_tilted_subset_comm_gives_strictB2L_proj ctx h gᴴ hgAH (compSet h.H h.hermitian (PhasePair.comp e2))
          (by simpa only [Matrix.conjTranspose_conjTranspose] using hCutAdj (PhasePair.comp e2))
      simp only [Matrix.conjTranspose_conjTranspose] at hP2map
      have hP2e2 : gᴴ * onSite (pairProj e2) * g = onSite P2 := hP2map
      have htP2 : tP2 ≠ 0 := by
        intro ht0
        have hP2d : P2 = Matrix.diagonal (fun i => (dP2 i : ℂ)) := by simpa [ht0] using hP2Form
        have hOrth : P * P2 = 0 := by
          have hgU : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
          apply kron_one_left_injective
          have h1 : onSite P * onSite P2 = gᴴ * (onSite (pairProj e1) * onSite (pairProj e2)) * g := by
            rw [← hP, ← hP2e2]; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc g gᴴ, mul_eq_one_comm.mp hgU, Matrix.one_mul]
          have hDisjE : onSite (pairProj e1) * onSite (pairProj e2) = 0 := by
            ext ⟨a1, m1⟩ ⟨a2, m2⟩
            simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul, pairProj, mediatorSupportProj,
              Matrix.diagonal_mul_diagonal, Matrix.kroneckerMap_apply, Matrix.one_apply,
              Matrix.diagonal_apply, Matrix.zero_apply]
            by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2
            · subst ha; subst hm
              by_cases h1m : m1 ∈ compSet h.H h.hermitian (PhasePair.comp e1)
              · have h2m : m1 ∉ compSet h.H h.hermitian (PhasePair.comp e2) :=
                  fun h2m => he12 (compSet_eq_of_mem h.hermitian _ _ m1 h1m h2m)
                simp [h1m, h2m]
              · simp [h1m]
            · simp [hm]
            · simp [ha]
            · simp [ha]
          rw [hDisjE, Matrix.mul_zero, Matrix.zero_mul] at h1
          simpa only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.kronecker_zero] using h1
        -- `P + P2 + diag(singletons) = 1` gives `tP = 0`, contradicting `htP`!
        have hCount2 : 2 ≤ h.edgeCount := by omega
        obtain ⟨c1', c2', hc12', hE2'⟩ := Finset.card_eq_two.mp hTwo
        have hEset : (Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
            (fun c => (compSet h.H h.hermitian c).card = 2) = {PhasePair.comp e1, PhasePair.comp e2} := by
          have hm1 : PhasePair.comp e1 ∈ (Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
              (fun c => (compSet h.H h.hermitian c).card = 2) := by
            rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [PhasePair.vertices e1, Finset.card_pair (PhasePair.distinct e1)]⟩
          have hm2 : PhasePair.comp e2 ∈ (Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
              (fun c => (compSet h.H h.hermitian c).card = 2) := by
            rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [PhasePair.vertices e2, Finset.card_pair (PhasePair.distinct e2)]⟩
          rw [hE2'] at hm1 hm2 ⊢
          rw [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
          rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
          · exact (he12 (h1.trans h2.symm)).elim
          · rw [h1, h2]
          · rw [h1, h2, Finset.pair_comm]
          · exact (he12 (h1.trans h2.symm)).elim
        let Sings : Finset (Bus B) := Finset.univ.filter fun x =>
          (compSet h.H h.hermitian (compOf h.H h.hermitian x)).card = 1
        have hSingDiag : ∃ D : Bus B → ℂ,
            gᴴ * (∑ x ∈ Sings, siteSupport ({x} : Finset (Bus B))) * g = onSite (Matrix.diagonal D) := by
          have hEach (x : Bus B) (hx : x ∈ Sings) :
              ∃ z : Bus B, gᴴ * siteSupport ({x} : Finset (Bus B)) * g = siteSupport ({z} : Finset (Bus B)) := by
            have hx1 : (compSet h.H h.hermitian (compOf h.H h.hermitian x)).card = 1 := (Finset.mem_filter.mp hx).2
            have hxSet : compSet h.H h.hermitian (compOf h.H h.hermitian x) = {x} := by
              obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hx1
              have hxIn : x ∈ ({y} : Finset (Bus B)) := hy ▸ (by simp [compSet] : x ∈ compSet h.H h.hermitian (compOf h.H h.hermitian x))
              rw [Finset.mem_singleton] at hxIn; rw [hy, hxIn]
            obtain ⟨z, hz⟩ := eq_tilted_zeroOffPhase_ge2_singletons_monomial ctx h hCount2 gᴴ hgAH (hZeroAll gᴴ hgAH)
              (compOf h.H h.hermitian x) hx1
            rw [hxSet, Matrix.conjTranspose_conjTranspose] at hz
            exact ⟨z, hz⟩
          choose fS hfS using fun x : Sings => hEach x.1 x.2
          refine ⟨fun m => ∑ x ∈ Sings.attach, if m = fS x then (1 : ℂ) else 0, ?_⟩
          rw [← Finset.sum_attach Sings, Matrix.mul_sum, Matrix.sum_mul]
          have hStep : (∑ x ∈ Sings.attach, gᴴ * siteSupport ({x.1} : Finset (Bus B)) * g) =
              ∑ x ∈ Sings.attach, siteSupport ({fS x} : Finset (Bus B)) :=
            Finset.sum_congr rfl fun x _ => hfS x
          rw [hStep]
          ext ⟨a1, m1⟩ ⟨a2, m2⟩
          simp only [Matrix.sum_apply, siteSupport, onSite, mediatorSupportProj, Matrix.kroneckerMap_apply,
            Matrix.one_apply, Matrix.diagonal_apply, Finset.mem_singleton]
          by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2
          · subst ha; subst hm; simp
          · simp [hm]
          · simp [ha]
          · simp [ha]
        obtain ⟨D, hD⟩ := hSingDiag
        have hPart1 :
            onSite (pairProj e1) + onSite (pairProj e2) +
            ∑ x ∈ Sings, siteSupport ({x} : Finset (Bus B)) = (1 : SiteGate B) := by
          ext ⟨a1, m1⟩ ⟨a2, m2⟩
          simp only [Matrix.add_apply, Matrix.sum_apply, onSite, pairProj, siteSupport, mediatorSupportProj,
            Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, Finset.mem_singleton,
            Prod.mk.injEq]
          by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2
          · subst ha; subst hm
            have hSumM : (∑ x ∈ Sings, if m1 = x then (1 : ℂ) else 0) = if m1 ∈ Sings then 1 else 0 := by
              by_cases hIn : m1 ∈ Sings
              · rw [Finset.sum_eq_single m1]; · simp [hIn]
                · intro x _ hx; simp [Ne.symm hx]
                · intro h; exact (h hIn).elim
              · rw [if_neg hIn]
                exact Finset.sum_eq_zero fun x hx => by
                  have hne : m1 ≠ x := fun eq => hIn (eq ▸ hx)
                  simp [hne]
            simp only [↓reduceIte, one_mul, hSumM]
            have hCardPos : 0 < (compSet h.H h.hermitian (compOf h.H h.hermitian m1)).card :=
              Finset.card_pos.mpr ⟨m1, by simp [compSet]⟩
            have hCardLe := h.small (compOf h.H h.hermitian m1)
            by_cases h1 : m1 ∈ compSet h.H h.hermitian (PhasePair.comp e1)
            · have h2 : m1 ∉ compSet h.H h.hermitian (PhasePair.comp e2) :=
                fun h2 => he12 (compSet_eq_of_mem h.hermitian _ _ m1 h1 h2)
              have hCeq : compOf h.H h.hermitian m1 = PhasePair.comp e1 := (Finset.mem_filter.mp h1).2
              have hNS : m1 ∉ Sings := by
                simp [Sings, hCeq, PhasePair.vertices e1, Finset.card_pair (PhasePair.distinct e1)]
              simp [h1, h2, hNS]
            · by_cases h2 : m1 ∈ compSet h.H h.hermitian (PhasePair.comp e2)
              · have hCeq : compOf h.H h.hermitian m1 = PhasePair.comp e2 := (Finset.mem_filter.mp h2).2
                have hNS : m1 ∉ Sings := by
                  simp [Sings, hCeq, PhasePair.vertices e2, Finset.card_pair (PhasePair.distinct e2)]
                simp [h1, h2, hNS]
              · have hS : m1 ∈ Sings := by
                  rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
                  by_contra hne1
                  have hCard2 : (compSet h.H h.hermitian (compOf h.H h.hermitian m1)).card = 2 := by omega
                  have hMem : compOf h.H h.hermitian m1 ∈
                      (Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
                        (fun c => (compSet h.H h.hermitian c).card = 2) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCard2⟩
                  rw [hEset, Finset.mem_insert, Finset.mem_singleton] at hMem
                  rcases hMem with heq | heq
                  · exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
                  · exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
                simp [h1, h2, hS]
          · simp [hm]
          · simp [ha]
          · simp [ha]
        have hgU : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
        have hSumOnSite : onSite (P + P2 + Matrix.diagonal D) = onSite (1 : CMatrix (Bus B) (Bus B)) := by
          have hC := congrArg (fun X => gᴴ * X * g) hPart1
          simp only [Matrix.mul_add, Matrix.add_mul, hP, hP2e2, hD, Matrix.mul_one, hgU] at hC
          simpa only [onSite, Matrix.kronecker_add, Matrix.one_kronecker_one] using hC
        have hPP1 : P + P2 + Matrix.diagonal D = 1 := kron_one_left_injective hSumOnSite
        have huv := congrFun (congrFun hPP1 (PhasePair.u e1)) (PhasePair.v e1)
        rw [Matrix.add_apply, Matrix.add_apply, hPForm, hP2d] at huv
        simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct e1),
          Matrix.smul_apply, smul_eq_mul, zero_add, add_zero, Matrix.one_apply_ne (PhasePair.distinct e1)] at huv
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr htP) (PhasePair.edge e1) huv
      have hE0 : ∀ z ∈ compSet h.H h.hermitian (PhasePair.comp e2), z.1 = 0 := by
        intro z hz; rw [PhasePair.vertices e2, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact h20
        · exact he2S.symm.trans h20
      have hF1 : ∀ z ∈ compSet h.H h.hermitian (PhasePair.comp e1), z.1 = 1 := by
        intro z hz; rw [PhasePair.vertices e1, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact h11
        · exact he1S.symm.trans h11
      exact hNonColl (eq_tilted_zeroOffPhase_edge2_split_clock_collinear ctx h g hg (hZeroAll _ hggMem)
        e2 e1 he12.symm hE0 hF1 P2 R Q hP2H hP2I hRH hRI hRT hQH hQI hQT hP2e2 hR hQ dP2 dR dQ
        tP2 tR tQ htP2 htR htQ hP2Form hRForm hQForm)
    · exact eq_tilted_zeroOffPhase_edge2_split_single_order_false ctx h g hg (hZeroAll _ hggMem)
        e1 e2 he12 1 ⟨h11, he1S.symm.trans h11⟩ ⟨h21, he2S.symm.trans h21⟩ hR11
        P Q R hPH hPI hQH hQI hQT hRH hRI hRT hP hQ hR dP dQ dR tP tQ tR htP htQ htR hPForm hQForm hRForm
  -- Feed `hBareAll` into the exact non-Z / all-Z closure (works for both Regime 1 and Regime 3!):
  by_cases hNonZ :
      ∃ (gA₀ : SiteGate B) (O : QMat) (u v : Bus B),
        localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
        ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA₀) u v ≠ z • pauliZ
  · obtain ⟨gA₀, O, u, v, hgA₀, huv, hNotZ⟩ := hNonZ
    have hEdgeNz : ∀ i j : Bus B, h.H i j ≠ 0 →
        siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA₀) i j ≠ 0 := by
      intro i j hHij
      have hNotZij := (eq_tilted_nonZ_alice_block_every_edge_nonZ ctx h gA₀ hgA₀ O u v huv hNotZ).2 i j hHij
      intro h0; exact hNotZij 0 (by simpa using h0)
    have hKswap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
        (∀ k, X k k = 0) ∧ (h.H * X).trace = 0 :=
      fun X => (swap_kernel ctx X).trans (h.kernel X)
    have hMoveAll : ∀ l ∈ wordLetters, match l with
        | .siteA g => MovesMatchingComponents h.hermitian g
        | .siteB g => MovesMatchingComponents h.hermitian g := by
      intro l hl
      have hMem := hWordMem l hl
      cases l with
      | siteA gA =>
        have hgAH : localLiftA gAᴴ ∈ ctx.G := by
          rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hMem
        have hProdMem : localLiftA (gA₀ * gAᴴ) ∈ ctx.G := by
          rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]; exact ctx.hG_mul _ hgA₀ _ hgAH
        exact eq_tilted_bare_subset_alice_moves_components_of_nonZ_alice ctx h gA₀ gA hgA₀ hMem O
          hEdgeNz (hZeroAll _ hProdMem) (hBareAll gA hMem)
          (fun d => by simpa only [Matrix.conjTranspose_conjTranspose] using hBareAll gAᴴ hgAH d)
      | siteB gB =>
        by_cases hActB : ∃ kB : SiteGate B, localLiftB kB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit kB
        · obtain ⟨kB, hkB, hAct⟩ := hActB
          exact tilted_same_site_moves_two_edges ctx.swap h.H h.hermitian h.diagonal_zero
            h.nonzero hKswap h.small hTwo h.lamB h.hloB h.hhiB h.sliceB
            kB ((liftA_mem_swap_iff ctx kB).mpr hkB) hAct gB ((liftA_mem_swap_iff ctx gB).mpr hMem)
        · push_neg at hActB
          have hCount2' : 2 ≤ ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
              (fun x => (compSet h.H h.hermitian x).card = 2)).card := by
            change 2 ≤ h.edgeCount; omega
          obtain ⟨i1, j1, i2, j2, he1, he2, hDiff⟩ := three_edges_have_two h.H h.hermitian hCount2'
          have hgB_swap : localLiftA gB ∈ ctx.swap.G := (liftA_mem_swap_iff ctx gB).mpr hMem
          have hgBU : gBᴴ * gB = 1 := localLiftA_unitary_left gB (ctx.swap.hG_unit _ hgB_swap).1
          obtain ⟨π, U, hU, hForm⟩ := monomial_columns_of_empty_split gB hgBU
            (siteA_monomial_of_two_edges ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero hKswap
              i1 j1 i2 j2 he1 he2 hDiff gB hgB_swap (hActB gB hMem))
          exact (eq_tilted_opposite_monomial_preserves_edges_of_nonZ_alice ctx h gA₀ gB hgA₀ hMem
            O u v huv hNotZ π U hU hForm).2
    have hWhole : ∀ comp : GraphComp h.H h.hermitian, ∃ d : GraphComp h.H h.hermitian,
        ctx.T * wholeCompProj (compSet h.H h.hermitian comp) * ctx.Tᴴ =
          wholeCompProj (compSet h.H h.hermitian d) := by
      rw [← hWordT]
      intro comp
      obtain ⟨d, _, hd⟩ := word_moves_whole_supports h.hermitian wordLetters hMoveAll comp
      exact ⟨d, hd⟩
    exact false_of_strict_b2_component_permuting_T ctx h.H h.hermitian h.diagonal_zero h.nonzero
      h.kernel h.small A f hWeighted hWhole
  · push_neg at hNonZ
    exact false_of_eq_tilted_zeroOffPhase_same_order_ge2_all_Z ctx h wordLetters hWordMem hWordT
      (by omega) hAllSame hR00 hR11 hZeroAll (fun g O u v hg huv => hNonZ g O u v hg huv)

end Section2Edge2SameOrderSplitClose

/-! ## Section 3: Regime-1 `edgeCount = 1` Cross-Order NON-`all_Z` `orderZeroEdgeAntiDual` (`S₀`) PPT Closure -/

section Section3Edge1CrossOrderS0DualPPT

/-- Exact traceless skew-Hermitian `orderProj 0` edge-antisymmetry dual on an edge `(u, v)`:
`S₀(g, u, v) := h.H u v • (orderZeroCrossDual ctx g u v)ᴴ - h.H v u • orderZeroCrossDual ctx g u v`. -/
def orderZeroEdgeAntiDual (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (u v : Bus B) : QMat :=
  h.H u v • (orderZeroCrossDual ctx g u v)ᴴ - h.H v u • orderZeroCrossDual ctx g u v

/-- **100% `LB`-FREE `D^k * g` COMMUTANT LAW FOR `orderZeroEdgeAntiDual` ON ANY EDGE `(u, v)`:**
1. `(orderZeroEdgeAntiDual ctx h g u v).trace = 0` (from `hAnn_pop(g, m, X_anti)` summed over `m.1 = 0`),
2. `Commute (orderZeroEdgeAntiDual ctx h g u v) (((ctx.LA 1) ^ k)ᴴ * (ctx.LA 0) ^ k)` for every `k : ℕ`! -/
theorem eq_tilted_edge1_crossOrder_S0_commutes_clock_pow
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (u v : Bus B) (huv : u ≠ v) (k : ℕ) :
    (orderZeroEdgeAntiDual ctx h g u v).trace = 0 ∧
    Commute (orderZeroEdgeAntiDual ctx h g u v) (((ctx.LA 1) ^ k)ᴴ * ((ctx.LA 0) ^ k)) := by
  let Xanti : CMatrix (Bus B) (Bus B) :=
    h.H u v • Matrix.single u v (1 : ℂ) - h.H v u • Matrix.single v u (1 : ℂ)
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T Xanti := by
    apply (h.kernel Xanti).mpr
    refine ⟨fun m => ?_, ?_⟩
    · simp only [Xanti, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      have h1 : ¬ (u = m ∧ v = m) := fun ⟨a, b⟩ => huv (a.trans b.symm)
      have h2 : ¬ (v = m ∧ u = m) := fun ⟨a, b⟩ => huv (b.trans a.symm)
      simp [h1, h2]
    · simp only [Xanti, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul]
      ring
  have hDualAdj : (orderZeroCrossDual ctx g u v)ᴴ = orderZeroCrossDual ctx g v u := by
    dsimp only [orderZeroCrossDual]
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m.1 = 0
    · simp only [hm, ↓reduceIte, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
      have hρH : (matterMarginalA ctx.ω.matrix)ᴴ = matterMarginalA ctx.ω.matrix :=
        (partialTraceRight_posSemidef ctx.ω.positive).isHermitian.eq
      rw [hρH]
    · simp [hm]
  -- Part 1: `(orderZeroEdgeAntiDual ctx h g u v).trace = 0` from `hAnn (localLiftA g, Xanti).2`!
  have hTr0 : (orderZeroEdgeAntiDual ctx h g u v).trace = 0 := by
    have hPop := (ctx.hAnn (localLiftA g) hg Xanti hKer).2
    have hSum0 : (∑ m : Bus B, if m.1 = 0 then
        (compressedEffect ctx.ω.matrix (localLiftA g) m * Xanti).trace else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ => by by_cases hm : m.1 = 0 <;> simp [hm, hPop m]
    have hSinglePop (i j m : Bus B) :
        (compressedEffect ctx.ω.matrix (localLiftA g) m * Matrix.single j i (1 : ℂ)).trace =
        (siteBlock g m j * matterMarginalA ctx.ω.matrix * (siteBlock g m i)ᴴ).trace := by
      rw [compressedEffect_trace_eq_diag_sum]
      have hLA (q1 r1 q2 r2 : Qubit) (m1 m2 : Bus B) :
          localLiftA g ((q1, r1), m1) ((q2, r2), m2) =
          if r1 = r2 then g (q1, m1) (q2, m2) else 0 := by
        by_cases hr : r1 = r2 <;> simp [localLiftA, agLayout, hr]
      have hStep (a b : Qubit) :
          (localLiftA g * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ)
            ((a, b), m) ((a, b), m) =
          ∑ a1 : Qubit, ∑ a2 : Qubit,
            g (a, m) (a1, j) * ctx.ω.matrix (a1, b) (a2, b) * star (g (a, m) (a2, i)) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [Matrix.conjTranspose_apply, hLA]
        rw [Finset.sum_comm]
        have hOut :
            (∑ r2 : Qubit, ∑ a2 : Qubit, ∑ m2 : Bus B,
              (localLiftA g * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ))) ((a, b), m) ((a2, r2), m2) *
                star (if b = r2 then g (a, m) (a2, m2) else 0)) =
            ∑ a2 : Qubit, ∑ m2 : Bus B,
              (localLiftA g * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ))) ((a, b), m) ((a2, b), m2) *
                star (g (a, m) (a2, m2)) := by
          rw [Finset.sum_eq_single b]
          · simp
          · intro r2 _ hr2; refine Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun m2 _ => by
              simp [Ne.symm hr2]
          · intro hb; exact (hb (Finset.mem_univ b)).elim
        rw [hOut]
        have hMid (a2 : Qubit) (m2 : Bus B) :
            (localLiftA g * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ))) ((a, b), m) ((a2, b), m2) =
            if m2 = i then ∑ a1 : Qubit, g (a, m) (a1, j) * ctx.ω.matrix (a1, b) (a2, b) else 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
          simp_rw [hLA]
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single b]
          · by_cases hm2 : m2 = i
            · subst hm2
              simp only [↓reduceIte]
              refine Finset.sum_congr rfl fun a1 _ => ?_
              rw [Finset.sum_eq_single j]
              · simp [Matrix.kroneckerMap_apply]
              · intro m1 _ hm1; simp [Matrix.kroneckerMap_apply, Ne.symm hm1]
              · intro hm1; exact (hm1 (Finset.mem_univ j)).elim
            · simp only [hm2, ↓reduceIte]
              refine Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun m1 _ => by
                simp [Matrix.kroneckerMap_apply, Ne.symm hm2]
          · intro r1 _ hr1; refine Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun m1 _ => by
              simp [Ne.symm hr1]
          · intro hb; exact (hb (Finset.mem_univ b)).elim
        simp_rw [hMid]
        rw [Finset.sum_comm]
        have hSumM2 :
            (∑ m2 : Bus B, ∑ a2 : Qubit,
              (if m2 = i then ∑ a1 : Qubit, g (a, m) (a1, j) * ctx.ω.matrix (a1, b) (a2, b) else 0) *
                star (g (a, m) (a2, m2))) =
            ∑ a2 : Qubit, (∑ a1 : Qubit, g (a, m) (a1, j) * ctx.ω.matrix (a1, b) (a2, b)) *
              star (g (a, m) (a2, i)) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro m2 _ hm2; refine Finset.sum_eq_zero fun a2 _ => by simp [hm2]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        rw [hSumM2]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
      simp only [Fintype.sum_prod_type, hStep]
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, siteBlock,
        matterMarginalA, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.sum_comm]
    have hEqSum :
        (orderZeroEdgeAntiDual ctx h g u v).trace =
        ∑ m : Bus B, if m.1 = 0 then (compressedEffect ctx.ω.matrix (localLiftA g) m * Xanti).trace else 0 := by
      dsimp only [orderZeroEdgeAntiDual]
      rw [hDualAdj, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [orderZeroCrossDual]
      rw [Matrix.trace_sum, Matrix.trace_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : m.1 = 0
      · simp only [hm, ↓reduceIte, Xanti, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub,
          Matrix.trace_smul, smul_eq_mul, hSinglePop]
      · simp [hm]
    rw [hEqSum]; exact hSum0
  -- Part 2: `Commute (orderZeroEdgeAntiDual ctx h g u v) (((ctx.LA 1) ^ k)ᴴ * (ctx.LA 0) ^ k)`!
  have hPowUnit (L : Qubit → QMat)
      (hL : ∀ c, (L c)ᴴ * L c = 1 ∧ L c * (L c)ᴴ = 1) (n : ℕ) (c : Qubit) :
      ((L c) ^ n)ᴴ * (L c) ^ n = 1 ∧ (L c) ^ n * ((L c) ^ n)ᴴ = 1 := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Matrix.conjTranspose_mul]
      constructor
      · calc (L c)ᴴ * ((L c) ^ m)ᴴ * ((L c) ^ m * L c)
            = (L c)ᴴ * (((L c) ^ m)ᴴ * (L c) ^ m) * L c := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [ih.1, Matrix.mul_one, (hL c).1]
      · calc (L c) ^ m * L c * ((L c)ᴴ * ((L c) ^ m)ᴴ)
            = (L c) ^ m * (L c * (L c)ᴴ) * ((L c) ^ m)ᴴ := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [(hL c).2, Matrix.mul_one, ih.2]
  have hLAk_unit (c : Qubit) := hPowUnit ctx.LA ctx.hLA_unit k c
  have hLBk_unit (c : Qubit) := hPowUnit ctx.LB ctx.hLB_unit k c
  have hDk_mem_all : ∀ n : ℕ, (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n ∈ ctx.G := by
    intro n
    induction n with
    | zero => simpa only [pow_zero] using ctx.hG_one
    | succ m ih => rw [pow_succ]; exact ctx.hG_mul _ ih _ ctx.hD_mem
  have hDk_mem : (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ k ∈ ctx.G := hDk_mem_all k
  let U : QMat := ((ctx.LA 1) ^ k)ᴴ * ((ctx.LA 0) ^ k)
  have hUU : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
    constructor
    · dsimp only [U]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc ((ctx.LA 0) ^ k)ᴴ * (ctx.LA 1) ^ k * (((ctx.LA 1) ^ k)ᴴ * (ctx.LA 0) ^ k)
          = ((ctx.LA 0) ^ k)ᴴ * ((ctx.LA 1) ^ k * ((ctx.LA 1) ^ k)ᴴ) * (ctx.LA 0) ^ k := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [(hLAk_unit 1).2, Matrix.mul_one, (hLAk_unit 0).1]
    · dsimp only [U]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc ((ctx.LA 1) ^ k)ᴴ * (ctx.LA 0) ^ k * (((ctx.LA 0) ^ k)ᴴ * (ctx.LA 1) ^ k)
          = ((ctx.LA 1) ^ k)ᴴ * ((ctx.LA 0) ^ k * ((ctx.LA 0) ^ k)ᴴ) * (ctx.LA 1) ^ k := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [(hLAk_unit 0).2, Matrix.mul_one, (hLAk_unit 1).1]
  have hTrEq (OA : QMat) :
      (OA * orderZeroEdgeAntiDual ctx h g u v).trace =
      ((U * OA * Uᴴ) * orderZeroEdgeAntiDual ctx h g u v).trace := by
    let Dk : Gate (Bus B) := (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ k
    let W : Gate (Bus B) := Dk * localLiftA g
    have hWmem : W ∈ ctx.G := ctx.hG_mul Dk hDk_mem _ hg
    have hAnnW : partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Xanti) * Wᴴ) = 0 :=
      (ctx.hAnn W hWmem Xanti hKer).1
    let OA0 : QMat := (ctx.LA 0) ^ k * OA * ((ctx.LA 0) ^ k)ᴴ
    have hTrW : ((OA0 ⊗ₖ (1 : QMat)) * partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Xanti) * Wᴴ)).trace = 0 := by
      rw [hAnnW, Matrix.mul_zero, Matrix.trace_zero]
    have hDkConj :
        Dkᴴ * ((OA0 ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * Dk =
        (OA ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := B) 0 +
        ((U * OA * Uᴴ) ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := B) 1 := by
      have hLA0 : ((ctx.LA 0) ^ k)ᴴ * OA0 * (ctx.LA 0) ^ k = OA := by
        simp only [OA0, Matrix.mul_assoc, (hLAk_unit 0).1, Matrix.mul_one]
        rw [← Matrix.mul_assoc ((ctx.LA 0) ^ k)ᴴ ((ctx.LA 0) ^ k), (hLAk_unit 0).1, Matrix.one_mul]
      have hLA1 : ((ctx.LA 1) ^ k)ᴴ * OA0 * (ctx.LA 1) ^ k = U * OA * Uᴴ := by
        simp only [OA0, U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      have hDent (x y : Whole (Bus B)) :
          Dk x y = if x.2 = y.2 then (((ctx.LA x.2.1) ^ k) ⊗ₖ ((ctx.LB x.2.1) ^ k)) x.1 y.1 else 0 := by
        rcases x with ⟨⟨xa, xb⟩, xm⟩; rcases y with ⟨⟨ya, yb⟩, ym⟩
        change ((sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ k) ((xa, xb), xm) ((ya, yb), ym) = _
        rw [sharedTemporalOp_pow]
        exact sharedTemporalOp_entry (fun c => ctx.LA c ^ k) (fun c => ctx.LB c ^ k)
          (xa, xb) (ya, yb) xm ym
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m2]
      · have hIn (p : Path) :
            (Dkᴴ * ((OA0 ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((a1, b1), m1) (p, m2) =
            if m1 = m2 then
              ∑ q : Path, (((ctx.LA m1.1) ^ k)ᴴ ⊗ₖ ((ctx.LB m1.1) ^ k)ᴴ) (a1, b1) q *
                (OA0 ⊗ₖ (1 : QMat)) q p
            else 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m2]
          · by_cases hm : m1 = m2
            · subst hm
              simp only [↓reduceIte, Matrix.conjTranspose_apply, hDent, Matrix.kroneckerMap_apply,
                Matrix.one_apply_eq, mul_one, star_mul']
            · simp only [hm, ↓reduceIte]
              refine Finset.sum_eq_zero fun q _ => by
                simp only [Matrix.conjTranspose_apply, hDent, if_neg (Ne.symm hm), star_zero, zero_mul]
          · intro m _ hm
            refine Finset.sum_eq_zero fun q _ => by
              simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hm, mul_zero]
          · intro hm; exact (hm (Finset.mem_univ m2)).elim
        simp_rw [hIn]
        by_cases hm : m1 = m2
        · subst hm
          simp only [↓reduceIte, hDent, Matrix.add_apply, Matrix.kroneckerMap_apply, orderProj,
            Matrix.diagonal_apply_eq]
          have hBlock :
              (∑ x : Path, (∑ q : Path, ((((ctx.LA m1.1) ^ k)ᴴ a1 q.1 * ((ctx.LB m1.1) ^ k)ᴴ b1 q.2) *
                (OA0 q.1 x.1 * (1 : QMat) q.2 x.2))) *
                (((ctx.LA m1.1) ^ k) x.1 a2 * ((ctx.LB m1.1) ^ k) x.2 b2)) =
              ((((ctx.LA m1.1) ^ k)ᴴ * OA0 * (ctx.LA m1.1) ^ k) a1 a2) *
              ((((ctx.LB m1.1) ^ k)ᴴ * (1 : QMat) * (ctx.LB m1.1) ^ k) b1 b2) := by
            have hMul :
                ((((ctx.LA m1.1) ^ k)ᴴ ⊗ₖ ((ctx.LB m1.1) ^ k)ᴴ) * (OA0 ⊗ₖ (1 : QMat)) *
                  (((ctx.LA m1.1) ^ k) ⊗ₖ ((ctx.LB m1.1) ^ k))) (a1, b1) (a2, b2) =
                ((((ctx.LA m1.1) ^ k)ᴴ * OA0 * (ctx.LA m1.1) ^ k) ⊗ₖ
                  (((ctx.LB m1.1) ^ k)ᴴ * (1 : QMat) * (ctx.LB m1.1) ^ k)) (a1, b1) (a2, b2) := by
              simp only [← Matrix.mul_kronecker_mul]
            simpa only [Matrix.mul_apply, Matrix.kroneckerMap_apply] using hMul
          rw [hBlock, Matrix.mul_one, (hLBk_unit m1.1).1]
          rcases qubit_eq_zero_or_one m1.1 with h0 | h1
          · rw [h0, hLA0]; simp
          · rw [h1, hLA1]; simp
        · simp only [hm, ↓reduceIte, zero_mul, Finset.sum_const_zero, Matrix.add_apply,
            Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply_ne _ hm, mul_zero, add_zero]
      · intro m _ hm
        refine Finset.sum_eq_zero fun p _ => by simp only [hDent, if_neg hm, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ m2)).elim
    have hPull :
        (((localLiftA g)ᴴ * (Dkᴴ * ((OA0 ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * Dk) *
          localLiftA g) * (ctx.ω.matrix ⊗ₖ Xanti)).trace = 0 := by
      have hTrW' : (((OA0 ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (W * (ctx.ω.matrix ⊗ₖ Xanti) * Wᴴ)).trace = 0 := by
        rw [← trace_mul_partialTraceRight]; exact hTrW
      have hCyc :
          (((OA0 ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            (W * (ctx.ω.matrix ⊗ₖ Xanti) * Wᴴ)).trace =
          (((localLiftA g)ᴴ * (Dkᴴ * ((OA0 ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * Dk) *
            localLiftA g) * (ctx.ω.matrix ⊗ₖ Xanti)).trace := by
        calc (((OA0 ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
              (W * (ctx.ω.matrix ⊗ₖ Xanti) * Wᴴ)).trace
            = (Wᴴ * (((OA0 ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
                (W * (ctx.ω.matrix ⊗ₖ Xanti)))).trace := by
              rw [← Matrix.mul_assoc _ _ Wᴴ, Matrix.trace_mul_comm]
          _ = _ := by simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← hCyc]; exact hTrW'
    have hP1 : orderProj (B := B) 1 = (1 : CMatrix (Bus B) (Bus B)) - orderProj (B := B) 0 := by
      ext m1 m2; simp only [orderProj, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
      by_cases hm : m1 = m2
      · subst hm
        rcases qubit_eq_zero_or_one m1.1 with h0 | h1
        · simp [h0]
        · simp [h1]
      · simp [hm]
    have hAnnG1 (X : QMat) :
        (((localLiftA g)ᴴ * ((X ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g) *
          (ctx.ω.matrix ⊗ₖ Xanti)).trace = 0 := by
      have hG0 : partialTraceRight (localLiftA g * (ctx.ω.matrix ⊗ₖ Xanti) * (localLiftA g)ᴴ) = 0 :=
        (ctx.hAnn _ hg Xanti hKer).1
      have hT : ((X ⊗ₖ (1 : QMat)) *
          partialTraceRight (localLiftA g * (ctx.ω.matrix ⊗ₖ Xanti) * (localLiftA g)ᴴ)).trace = 0 := by
        rw [hG0, Matrix.mul_zero, Matrix.trace_zero]
      rw [trace_mul_partialTraceRight] at hT
      have hCyc :
          (((X ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            (localLiftA g * (ctx.ω.matrix ⊗ₖ Xanti) * (localLiftA g)ᴴ)).trace =
          (((localLiftA g)ᴴ * ((X ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g) *
            (ctx.ω.matrix ⊗ₖ Xanti)).trace := by
        calc (((X ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
              (localLiftA g * (ctx.ω.matrix ⊗ₖ Xanti) * (localLiftA g)ᴴ)).trace
            = ((localLiftA g)ᴴ * (((X ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
                (localLiftA g * (ctx.ω.matrix ⊗ₖ Xanti)))).trace := by
              rw [← Matrix.mul_assoc _ _ (localLiftA g)ᴴ, Matrix.trace_mul_comm]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [← hCyc]; exact hT
    have hEvalSingle (X : QMat) (i j : Bus B) :
        (((localLiftA g)ᴴ * ((X ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := B) 0) * localLiftA g) *
          (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ))).trace =
        (X * orderZeroCrossDual ctx g i j).trace := by
      rw [← trace_orderProj0_siteBlock_eq_dual]
      have hLiftP (a1 b1 a2 b2 : Qubit) :
          ((localLiftA g)ᴴ * ((X ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := B) 0) * localLiftA g)
            ((a1, b1), i) ((a2, b2), j) =
          siteBlock (gᴴ * (X ⊗ₖ orderProj (B := B) 0) * g) i j a1 a2 * (1 : QMat) b1 b2 := by
        have hLA (q1 r1 q2 r2 : Qubit) (m1 m2 : Bus B) :
            localLiftA g ((q1, r1), m1) ((q2, r2), m2) =
            if r1 = r2 then g (q1, m1) (q2, m2) else 0 := by
          by_cases hr : r1 = r2 <;> simp [localLiftA, agLayout, hr]
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [hLA]
        have hR :
            (∑ q : Qubit, ∑ r : Qubit, ∑ m : Bus B,
              ((localLiftA g)ᴴ * ((X ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := B) 0)) ((a1, b1), i) ((q, r), m) *
                (if r = b2 then g (q, m) (a2, j) else 0)) =
            ∑ q : Qubit, ∑ m : Bus B,
              ((localLiftA g)ᴴ * ((X ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := B) 0)) ((a1, b1), i) ((q, b2), m) *
                g (q, m) (a2, j) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_eq_single b2]
          · simp
          · intro r _ hr; refine Finset.sum_eq_zero fun m _ => by simp [hr]
          · intro hr; exact (hr (Finset.mem_univ b2)).elim
        rw [hR]
        have hL (q : Qubit) (m : Bus B) :
            ((localLiftA g)ᴴ * ((X ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := B) 0)) ((a1, b1), i) ((q, b2), m) =
            (gᴴ * (X ⊗ₖ orderProj (B := B) 0)) (a1, i) (q, m) * (1 : QMat) b1 b2 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
          simp_rw [Matrix.conjTranspose_apply, hLA]
          rw [Finset.sum_comm]
          have hMid :
              (∑ r : Qubit, ∑ p : Qubit, ∑ n : Bus B,
                star (if r = b1 then g (p, n) (a1, i) else 0) *
                  (((X ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := B) 0) ((p, r), n) ((q, b2), m))) =
              ∑ p : Qubit, ∑ n : Bus B,
                star (g (p, n) (a1, i)) * (X p q * (1 : QMat) b1 b2 * orderProj (B := B) 0 n m) := by
            rw [Finset.sum_eq_single b1]
            · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun n _ => by
                simp [Matrix.kroneckerMap_apply]
            · intro r _ hr; refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun n _ => by simp [hr]
            · intro hr; exact (hr (Finset.mem_univ b1)).elim
          rw [hMid, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ => by
            simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]; ring
        simp_rw [hL]
        change _ = (gᴴ * (X ⊗ₖ orderProj (B := B) 0) * g) (a1, i) (a2, j) * (1 : QMat) b1 b2
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => by ring
      have hBus :
          (∑ p : Path, ∑ m : Bus B,
            (((localLiftA g)ᴴ * ((X ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := B) 0) * localLiftA g) *
              (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ))) (p, m) (p, m)) =
          ∑ p : Path, ∑ q : Path,
            ((localLiftA g)ᴴ * ((X ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := B) 0) * localLiftA g) (p, i) (q, j) *
              ctx.ω.matrix q p := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single i]
        · rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_eq_single j]
          · simp [Matrix.kroneckerMap_apply]
          · intro n _ hn; simp [Matrix.kroneckerMap_apply, Ne.symm hn]
          · intro hn; exact (hn (Finset.mem_univ j)).elim
        · intro m _ hm
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun n _ => by
            simp [Matrix.kroneckerMap_apply, Ne.symm hm]
        · intro hm; exact (hm (Finset.mem_univ i)).elim
      conv_lhs => rw [Matrix.trace, Fintype.sum_prod_type]; simp only [Matrix.diag_apply]
      rw [hBus]
      simp only [Fintype.sum_prod_type, hLiftP, Matrix.one_apply]
      conv_rhs =>
        rw [Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply, matterMarginalA, partialTraceRight,
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a2 _ => ?_
      have hB :
          (∑ b1 : Qubit, ∑ b2 : Qubit,
            siteBlock (gᴴ * (X ⊗ₖ orderProj (B := B) 0) * g) i j a1 a2 *
              (if b1 = b2 then (1 : ℂ) else 0) * ctx.ω.matrix (a2, b2) (a1, b1)) =
          ∑ b1 : Qubit,
            siteBlock (gᴴ * (X ⊗ₖ orderProj (B := B) 0) * g) i j a1 a2 * ctx.ω.matrix (a2, b1) (a1, b1) := by
        refine Finset.sum_congr rfl fun b1 _ => ?_
        rw [Finset.sum_eq_single b1]
        · simp
        · intro b2 _ hb; simp [Ne.symm hb]
        · intro hb; exact (hb (Finset.mem_univ b1)).elim
      rw [hB]
      simp only [siteBlock, Matrix.mul_apply]
    have hEvalAnti (X : QMat) :
        (((localLiftA g)ᴴ * ((X ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := B) 0) * localLiftA g) *
          (ctx.ω.matrix ⊗ₖ Xanti)).trace =
        (X * orderZeroEdgeAntiDual ctx h g u v).trace := by
      have hK : ctx.ω.matrix ⊗ₖ Xanti =
          h.H u v • (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) -
          h.H v u • (ctx.ω.matrix ⊗ₖ Matrix.single v u (1 : ℂ)) := by
        dsimp only [Xanti]; rw [kronecker_sub, Matrix.kronecker_smul, Matrix.kronecker_smul]
      rw [hK, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hEvalSingle, hEvalSingle]
      dsimp only [orderZeroEdgeAntiDual]
      rw [hDualAdj, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    rw [hDkConj, hP1, kronecker_sub] at hPull
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.trace_add, Matrix.trace_sub] at hPull
    rw [hAnnG1 (U * OA * Uᴴ), hEvalAnti OA, hEvalAnti (U * OA * Uᴴ)] at hPull
    linear_combination hPull
  refine ⟨hTr0, ?_⟩
  -- Deduce `orderZeroEdgeAntiDual ctx h g u v * U = U * orderZeroEdgeAntiDual ctx h g u v` from `hTrEq`!
  have hConj : Uᴴ * orderZeroEdgeAntiDual ctx h g u v * U = orderZeroEdgeAntiDual ctx h g u v := by
    ext a b
    have hEq := hTrEq (Matrix.single b a (1 : ℂ))
    have hRHS :
        ((U * Matrix.single b a (1 : ℂ) * Uᴴ) * orderZeroEdgeAntiDual ctx h g u v).trace =
        (Matrix.single b a (1 : ℂ) * (Uᴴ * orderZeroEdgeAntiDual ctx h g u v * U)).trace := by
      calc ((U * Matrix.single b a (1 : ℂ) * Uᴴ) * orderZeroEdgeAntiDual ctx h g u v).trace
          = (U * (Matrix.single b a (1 : ℂ) * (Uᴴ * orderZeroEdgeAntiDual ctx h g u v))).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((Matrix.single b a (1 : ℂ) * (Uᴴ * orderZeroEdgeAntiDual ctx h g u v)) * U).trace :=
            Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hRHS] at hEq
    simpa only [Matrix.trace_mul_comm (Matrix.single b a (1 : ℂ)), Matrix.trace_mul_single,
      one_smul, MulOpposite.op_one] using hEq.symm
  show orderZeroEdgeAntiDual ctx h g u v * U = U * orderZeroEdgeAntiDual ctx h g u v
  calc orderZeroEdgeAntiDual ctx h g u v * U
      = (U * Uᴴ) * orderZeroEdgeAntiDual ctx h g u v * U := by rw [hUU.2, Matrix.one_mul]
    _ = U * (Uᴴ * orderZeroEdgeAntiDual ctx h g u v * U) := by simp only [Matrix.mul_assoc]
    _ = U * orderZeroEdgeAntiDual ctx h g u v := by rw [hConj]

/-- **GENERIC `[UA₁, UA₂] ≠ 0` COLLAPSE OF `orderZeroEdgeAntiDual` (100% `LB`-FREE!):**
Whenever `UA₁ := (ctx.LA 1)ᴴ * ctx.LA 0` and `UA₂ := ((ctx.LA 1) ^ 2)ᴴ * (ctx.LA 0) ^ 2` do not
commute, `orderZeroEdgeAntiDual ctx h g u v = 0` unconditionally for EVERY admitted `g` and every `u ≠ v`! -/
theorem eq_tilted_edge1_crossOrder_S0_zero_of_noncomm_UA12
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (u v : Bus B) (huv : u ≠ v)
    (hNonComm : ((ctx.LA 1)ᴴ * ctx.LA 0) * (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) ≠
      (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) * ((ctx.LA 1)ᴴ * ctx.LA 0)) :
    orderZeroEdgeAntiDual ctx h g u v = 0 := by
  let K : QMat := orderZeroEdgeAntiDual ctx h g u v
  let U1 : QMat := (ctx.LA 1)ᴴ * ctx.LA 0
  let U2 : QMat := ((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)
  have h1 := eq_tilted_edge1_crossOrder_S0_commutes_clock_pow ctx h g hg u v huv 1
  have h2 := eq_tilted_edge1_crossOrder_S0_commutes_clock_pow ctx h g hg u v huv 2
  have hTrK : K.trace = 0 := h1.1
  have hC1 : Commute K U1 := by simpa only [pow_one] using h1.2
  have hC2 : Commute K U2 := h2.2
  by_contra hKne
  have hLin (M : QMat) (hCM : Commute K M) : ∃ a b : ℂ, M = a • (1 : QMat) + b • K := by
    have hKtr : K 0 0 + K 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hTrK
    have hK11 : K 1 1 = -K 0 0 := eq_neg_of_add_eq_zero_right hKtr
    have h00 : K 0 1 * M 1 0 = M 0 1 * K 1 0 := by
      have := congrFun (congrFun hCM.eq 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at this; linear_combination this
    have h01 : K 0 0 * M 0 1 + K 0 1 * M 1 1 = M 0 0 * K 0 1 + M 0 1 * K 1 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hCM.eq 0) 1
    have h10 : K 1 0 * M 0 0 + K 1 1 * M 1 0 = M 1 0 * K 0 0 + M 1 1 * K 1 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hCM.eq 1) 0
    by_cases hK01 : K 0 1 ≠ 0
    · refine ⟨M 0 0 - (M 0 1 / K 0 1) * K 0 0, M 0 1 / K 0 1, ?_⟩
      ext x y; fin_cases x <;> fin_cases y <;>
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, mul_one, mul_zero, zero_add]
      · ring
      · field_simp [hK01]
      · field_simp [hK01]; linear_combination h00
      · rw [hK11] at h01 ⊢; field_simp [hK01]; linear_combination h01
    · push_neg at hK01
      by_cases hK10 : K 1 0 ≠ 0
      · refine ⟨M 0 0 - (M 1 0 / K 1 0) * K 0 0, M 1 0 / K 1 0, ?_⟩
        ext x y; fin_cases x <;> fin_cases y <;>
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, mul_one, mul_zero, zero_add]
        · ring
        · rw [hK01, zero_mul] at h00
          simpa [hK01] using (mul_eq_zero.mp h00.symm).resolve_right hK10
        · field_simp [hK10]
        · rw [hK11] at h10 ⊢; field_simp [hK10]; linear_combination -h10
      · push_neg at hK10
        have hK00 : K 0 0 ≠ 0 := by
          intro h0; apply hKne; ext x y; fin_cases x <;> fin_cases y
          · exact h0
          · exact hK01
          · exact hK10
          · change K 1 1 = 0; rw [hK11, h0, neg_zero]
        have hM01 : M 0 1 = 0 := by
          rw [hK01, hK11] at h01
          exact (mul_eq_zero.mp (by linear_combination h01 : (2 * K 0 0) * M 0 1 = 0)).resolve_left
            (mul_ne_zero (by norm_num) hK00)
        have hM10 : M 1 0 = 0 := by
          rw [hK10, hK11] at h10
          exact (mul_eq_zero.mp (by linear_combination -h10 : (2 * K 0 0) * M 1 0 = 0)).resolve_left
            (mul_ne_zero (by norm_num) hK00)
        refine ⟨(M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / (2 * K 0 0), ?_⟩
        ext x y; fin_cases x <;> fin_cases y <;>
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, mul_one, mul_zero,
            hK01, hK10, hM01, hM10, hK11, add_zero]
        · field_simp [hK00]; ring
        · field_simp [hK00]; ring
  obtain ⟨a1, b1, hU1⟩ := hLin U1 hC1
  obtain ⟨a2, b2, hU2⟩ := hLin U2 hC2
  apply hNonComm; change U1 * U2 = U2 * U1; rw [hU1, hU2]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]
  ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- **REGIME-1 `edgeCount = 1` CROSS-ORDER NON-`all_Z` FULL-CONE NATIVE PPT CLOSURE (VIA `S₀` DUAL!):**
Eliminates both `all_Z` and `hSymAll` in favor of `[UA₁, UA₂] ≠ 0` + `S₀ = 0` detection of edge
symmetry (100% `LB`-free, covering non-`all_Z` non-symmetric gates like `g_nonSym_R` and all
invertible-`F₀₀` gates), returning native full-cone `(terminalPT ctx ρ).PosSemidef`! -/
theorem eq_tilted_regime1_edge1_crossOrder_ppt_of_S0_detects
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (A : Matter) (f : Bus B → ℂ)
    (hWeighted : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hOne : h.edgeCount = 1)
    (hAllCross : ∀ i j : Bus B, h.H i j ≠ 0 → i.1 ≠ j.1)
    (hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ)
    (hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (hR01 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (hNonComm : ((ctx.LA 1)ᴴ * ctx.LA 0) * (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) ≠
      (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) * ((ctx.LA 1)ᴴ * ctx.LA 0))
    (hS0Detect : ∀ (g : SiteGate B) (O : QMat) (u v : Bus B),
      localLiftA g ∈ ctx.G → h.H u v ≠ 0 →
      orderZeroEdgeAntiDual ctx h g u v = 0 →
      h.H u v • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v u =
      h.H v u • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v) :
    ∀ ρ : CMatrix (Bus B) (Bus B), ρ.PosSemidef → (terminalPT ctx ρ).PosSemidef := by
  refine eq_tilted_regime1_edge1_crossOrder_ppt_of_sym ctx h wordLetters hWordMem hWordT
    A f hWeighted hOne hAllCross hR00 hR11 hR01 ?_
  intro g O u v hg huv
  have hne : u ≠ v := fun eq => huv (eq ▸ h.diagonal_zero u)
  exact hS0Detect g O u v hg huv
    (eq_tilted_edge1_crossOrder_S0_zero_of_noncomm_UA12 ctx h g hg u v hne hNonComm)

end Section3Edge1CrossOrderS0DualPPT

/-! ## Section 4: Regime-2 (`P00 ∨ P11`) `hAllSame` `edgeCount ≥ 3` Bare-Subset `orderProj 0` Transport -/

section Section4Regime2OrderProj0Transport

/-- **UNIVERSAL REGIME-2 `hAllSame` `orderZeroSet` PROJECTION EXTRACTION (ALL `edgeCount`!):**
In ALL of Regime 2 (`P00 ∨ P11`), whenever all matching edges are same-order (`hAllSame`), every
admitted Alice gate `gA ∈ ctx.G` conjugates `siteSupport (orderZeroSet B)` to `onSite Q` where
`Q = diag(d) + t • h.H ∈ L(H)` is a Hermitian idempotent of trace `|B|`. -/
theorem eq_tilted_regime2_allSame_localA_orderZero_inStrictB2L
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hP : (∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
          (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ))
    (hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1)
    (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G) :
    ∃ (Q : CMatrix (Bus B) (Bus B)) (d : Bus B → ℝ) (t : ℝ),
      Q.IsHermitian ∧ Q * Q = Q ∧ Q.trace = ((orderZeroSet B).card : ℂ) ∧
      gA * siteSupport (orderZeroSet B) * gAᴴ = onSite Q ∧
      Q = Matrix.diagonal (fun x => (d x : ℂ)) + (t : ℂ) • h.H := by
  refine eq_tilted_subset_comm_gives_strictB2L_proj ctx h gA hgA (orderZeroSet B) ?_
  intro O m1 m2 hCut
  have hCross : m1.1 ≠ m2.1 := by
    rcases hCut with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [orderZeroSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      intro heq; exact h2 (heq.symm.trans h1)
    · simp only [orderZeroSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      intro heq; exact h1 (heq.trans h2)
  have hOff : h.H m1 m2 = 0 := by by_contra hne; exact hCross (hAllSame m1 m2 hne)
  exact eq_tilted_regime2_cross_non_edge_zero ctx h hP gA hgA O m1 m2 hCross hOff

/-- **UNCONDITIONAL REGIME-2 (`(P00 ∧ ¬P11) ∨ (¬P00 ∧ P11)`) `edgeCount ≥ 3` `hAllSame` BARE-SUBSET
`orderProj 0` TRANSPORT (ZERO `ZeroOffPhaseA`, ZERO `all_Z`!!):**
Under `3 ≤ h.edgeCount`, `hAllSame`, and strict Regime 2 (`(P00 ∧ ¬P11) ∨ (¬P00 ∧ P11)`), EVERY
admitted Alice gate `gA ∈ ctx.G` maps `siteSupport (orderZeroSet B)` to a **bare subset projection**
`siteSupport S₀` (`S₀.card = (orderZeroSet B).card`)! -/
theorem eq_tilted_regime2_strict_allSame_ge3_orderZero_bare_subset
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount3 : 3 ≤ h.edgeCount)
    (hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1)
    (hReg2 : ((∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∧
              (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
             ((∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
              (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ)))
    (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G) :
    ∃ S₀ : Finset (Bus B),
      S₀.card = (orderZeroSet B).card ∧
      gA * siteSupport (orderZeroSet B) * gAᴴ = siteSupport S₀ := by
  have hgAU : gAᴴ * gA = 1 := localLiftA_unitary_left gA (ctx.hG_unit _ hgA).1
  have hgAR : gA * gAᴴ = 1 := mul_eq_one_comm.mp hgAU
  have hP : (∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
            (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ) := by
    rcases hReg2 with ⟨h0, _⟩ | ⟨_, h1⟩
    · exact Or.inl h0
    · exact Or.inr h1
  -- Helper: for whichever order `c₁ ∈ {0, 1}` satisfies `¬P_{c₁,c₁}`, EVERY component `c ⊆ ord c₁`
  -- maps under `gA` to a bare subset `siteSupport S_c` (`|S_c| = |compSet c|`)!
  have hOrdBare (c1 : Qubit)
      (hNotPc1 : ∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ) :
      ∃ Sc1 : Finset (Bus B),
        Sc1.card = (Finset.univ.filter (fun x : Bus B => x.1 = c1)).card ∧
        gA * siteSupport (Finset.univ.filter (fun x : Bus B => x.1 = c1)) * gAᴴ = siteSupport Sc1 := by
    let OrdSet : Finset (Bus B) := Finset.univ.filter (fun x : Bus B => x.1 = c1)
    let OrdComps : Finset (GraphComp h.H h.hermitian) :=
      Finset.univ.filter (fun comp => compSet h.H h.hermitian comp ⊆ OrdSet)
    have hCompBare (comp : GraphComp h.H h.hermitian) (hcomp : comp ∈ OrdComps) :
        ∃ S : Finset (Bus B),
          S.card = (compSet h.H h.hermitian comp).card ∧
          gA * siteSupport (compSet h.H h.hermitian comp) * gAᴴ = siteSupport S := by
      have hSub : compSet h.H h.hermitian comp ⊆ OrdSet := (Finset.mem_filter.mp hcomp).2
      have hCut : ∀ (O : QMat) (m1 m2 : Bus B),
          (m1 ∈ compSet h.H h.hermitian comp ∧ m2 ∉ compSet h.H h.hermitian comp ∨
           m1 ∉ compSet h.H h.hermitian comp ∧ m2 ∈ compSet h.H h.hermitian comp) →
          siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) m1 m2 = 0 := by
        intro O m1 m2 hSide
        have hne : m1 ≠ m2 := by
          rcases hSide with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact fun eq => h2 (eq ▸ h1)
          · exact fun eq => h1 (eq.symm ▸ h2)
        have hOff : h.H m1 m2 = 0 := by
          rcases hSide with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · by_contra hneH; exact h2 (compSet_edge_mem h.hermitian comp m1 m2 h1 hneH)
          · by_contra hneH
            have hHyx : h.H m2 m1 ≠ 0 := by
              have hEq : h.H m2 m1 = star (h.H m1 m2) := by
                simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian.eq m2) m1).symm
              rw [hEq]; exact star_ne_zero.mpr hneH
            exact h1 (compSet_edge_mem h.hermitian comp m2 m1 h2 hHyx)
        by_cases hCross : m1.1 ≠ m2.1
        · exact eq_tilted_regime2_cross_non_edge_zero ctx h hP gA hgA O m1 m2 hCross hOff
        · push_neg at hCross
          have hm1_c1 : m1.1 = c1 := by
            rcases hSide with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact (Finset.mem_filter.mp (hSub h1)).2
            · exact hCross.trans (Finset.mem_filter.mp (hSub h2)).2
          have hm2_c1 : m2.1 = c1 := hCross.symm.trans hm1_c1
          refine eq_tilted_off_edge_siteBlock_zero_of_clock_not_Z ctx h gA hgA O m1 m2 hne hOff ?_
          rw [hm1_c1, hm2_c1]; exact hNotPc1
      obtain ⟨Q, d, t, hQH, hQI, hQT, hQmap, hQForm⟩ :=
        eq_tilted_subset_comm_gives_strictB2L_proj ctx h gA hgA (compSet h.H h.hermitian comp) hCut
      have hLt : (compSet h.H h.hermitian comp).card < h.edgeCount :=
        lt_of_le_of_lt (h.small comp) (by omega)
      have ht0 := strictB2L_proj_t_zero_of_trace_lt_edgeCount ctx h Q d t hQH hQI hQForm
        (compSet h.H h.hermitian comp).card hQT hLt
      obtain ⟨S, hSc, hSeq⟩ := diag_proj_eq_mediatorSupportProj Q d hQI
        (by simpa [ht0] using hQForm) (compSet h.H h.hermitian comp).card hQT
      exact ⟨S, hSc, by simpa only [hSeq] using hQmap⟩
    choose fS hfSc hfSmap using fun c : OrdComps => hCompBare c.1 c.2
    -- Disjointness of `fS c1` and `fS c2` for distinct components `c1 ≠ c2`:
    have hDisjImg : Set.PairwiseDisjoint (OrdComps.attach : Set OrdComps) fS := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hza hzb
      have hDisjSrc : siteSupport (compSet h.H h.hermitian a.1) *
          siteSupport (compSet h.H h.hermitian b.1) = 0 := by
        ext ⟨q1, m1⟩ ⟨q2, m2⟩
        simp only [siteSupport, ← Matrix.mul_kronecker_mul, Matrix.one_mul, mediatorSupportProj,
          Matrix.diagonal_mul_diagonal, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Matrix.diagonal_apply, Matrix.zero_apply]
        by_cases hq : q1 = q2 <;> by_cases hm : m1 = m2
        · subst hq; subst hm
          by_cases h1 : m1 ∈ compSet h.H h.hermitian a.1
          · have h2 : m1 ∉ compSet h.H h.hermitian b.1 :=
              fun h2 => hab (Subtype.ext (compSet_eq_of_mem h.hermitian a.1 b.1 m1 h1 h2))
            simp [h1, h2]
          · simp [h1]
        · simp [hm]
        · simp [hq]
        · simp [hq]
      have hProd0 : siteSupport (fS a) * siteSupport (fS b) = 0 := by
        rw [← hfSmap a, ← hfSmap b]
        calc (gA * siteSupport (compSet h.H h.hermitian a.1) * gAᴴ) *
              (gA * siteSupport (compSet h.H h.hermitian b.1) * gAᴴ)
            = gA * (siteSupport (compSet h.H h.hermitian a.1) * ((gAᴴ * gA) *
              siteSupport (compSet h.H h.hermitian b.1))) * gAᴴ := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hgAU, Matrix.one_mul, hDisjSrc, Matrix.mul_zero, Matrix.zero_mul]
      have hz0 := congrFun (congrFun hProd0 (0, z)) (0, z)
      simp [siteSupport, ← Matrix.mul_kronecker_mul, mediatorSupportProj,
        Matrix.diagonal_mul_diagonal, hza, hzb] at hz0
    -- `OrdSet = OrdComps.biUnion compSet` (since `hAllSame` makes `OrdSet` a union of components!)
    have hReachOrd : ∀ a b : Bus B,
        Relation.ReflTransGen (fun u v => u ≠ v ∧ h.H u v ≠ 0) a b → a.1 = b.1 := by
      intro a b hR
      induction hR with
      | refl => rfl
      | tail _ hstep ih => exact ih.trans (hAllSame _ _ hstep.2)
    have hOrdUnion : OrdSet = OrdComps.biUnion (fun comp => compSet h.H h.hermitian comp) := by
      ext x
      simp only [Finset.mem_biUnion, OrdComps, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        refine ⟨compOf h.H h.hermitian x, ?_, by simp [compSet]⟩
        intro y hy
        have hEq : compOf h.H h.hermitian y = compOf h.H h.hermitian x := (Finset.mem_filter.mp hy).2
        have hReach := (compOf_eq_iff h.H h.hermitian y x).mp hEq
        have hOrdEq : y.1 = x.1 := hReachOrd y x hReach
        have hx1 : x.1 = c1 := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOrdEq.trans hx1⟩
      · rintro ⟨comp, hSub, hx⟩; exact hSub hx
    have hDisjSrc : Set.PairwiseDisjoint (OrdComps : Set (GraphComp h.H h.hermitian))
        (fun comp => compSet h.H h.hermitian comp) := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hza hzb
      exact hab (compSet_eq_of_mem h.hermitian a b z hza hzb)
    have hSumSrc : siteSupport OrdSet =
        ∑ comp ∈ OrdComps.attach, siteSupport (compSet h.H h.hermitian comp.1) := by
      ext ⟨q1, m1⟩ ⟨q2, m2⟩
      simp only [Matrix.sum_apply, siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.diagonal_apply]
      by_cases hq : q1 = q2 <;> by_cases hm : m1 = m2
      · subst hq; subst hm
        simp only [↓reduceIte, one_mul]
        by_cases hIn : m1 ∈ OrdSet
        · rw [if_pos hIn]
          have hInU : m1 ∈ OrdComps.biUnion (fun comp => compSet h.H h.hermitian comp) := hOrdUnion ▸ hIn
          obtain ⟨c0, hc0, hm1c0⟩ := Finset.mem_biUnion.mp hInU
          rw [Finset.sum_eq_single ⟨c0, hc0⟩]
          · simp [hm1c0]
          · intro b _ hbc
            have hNot : m1 ∉ compSet h.H h.hermitian b.1 :=
              fun hb => hbc (Subtype.ext (compSet_eq_of_mem h.hermitian b.1 c0 m1 hb hm1c0))
            simp [hNot]
          · intro h; exact (h (Finset.mem_attach _ _)).elim
        · rw [if_neg hIn]; symm
          refine Finset.sum_eq_zero fun b _ => ?_
          have hNot : m1 ∉ compSet h.H h.hermitian b.1 := fun hb => hIn ((Finset.mem_filter.mp b.2).2 hb)
          simp [hNot]
      · simp [hm]
      · simp [hq]
      · simp [hq]
    let Sc1 : Finset (Bus B) := OrdComps.attach.biUnion fS
    have hSumImg : siteSupport Sc1 = ∑ comp ∈ OrdComps.attach, siteSupport (fS comp) := by
      ext ⟨q1, m1⟩ ⟨q2, m2⟩
      simp only [Matrix.sum_apply, siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.diagonal_apply]
      by_cases hq : q1 = q2 <;> by_cases hm : m1 = m2
      · subst hq; subst hm
        simp only [↓reduceIte, one_mul]
        by_cases hIn : m1 ∈ Sc1
        · rw [if_pos hIn]
          obtain ⟨c0, hc0, hm1c0⟩ := Finset.mem_biUnion.mp hIn
          rw [Finset.sum_eq_single c0]
          · simp [hm1c0]
          · intro b _ hbc
            have hNot : m1 ∉ fS b := Finset.disjoint_left.mp (hDisjImg (Finset.mem_attach _ b)
              (Finset.mem_attach _ c0) hbc) |> fun h => fun hb => (h hb) |> fun h' => h' hm1c0
            simp [hNot]
          · intro h; exact (h hc0).elim
        · rw [if_neg hIn]; symm
          refine Finset.sum_eq_zero fun b _ => ?_
          have hNot : m1 ∉ fS b := fun hb => hIn (Finset.mem_biUnion.mpr ⟨b, Finset.mem_attach _ _, hb⟩)
          simp [hNot]
      · simp [hm]
      · simp [hq]
      · simp [hq]
    refine ⟨Sc1, ?_, ?_⟩
    · calc Sc1.card = ∑ comp ∈ OrdComps.attach, (fS comp).card := Finset.card_biUnion hDisjImg
        _ = ∑ comp ∈ OrdComps.attach, (compSet h.H h.hermitian comp.1).card :=
            Finset.sum_congr rfl fun comp _ => hfSc comp
        _ = ∑ comp ∈ OrdComps, (compSet h.H h.hermitian comp).card :=
            Finset.sum_attach OrdComps (fun comp => (compSet h.H h.hermitian comp).card)
        _ = (OrdComps.biUnion (fun comp => compSet h.H h.hermitian comp)).card :=
            (Finset.card_biUnion hDisjSrc).symm
        _ = OrdSet.card := by rw [← hOrdUnion]
    · rw [hSumSrc, Matrix.mul_sum, Matrix.sum_mul, hSumImg]
      exact Finset.sum_congr rfl fun comp _ => hfSmap comp
  -- Apply `hOrdBare` to `c1 = 0` or `c1 = 1` (taking complement for `c1 = 1`)!
  rcases hReg2 with ⟨_, hNotP11⟩ | ⟨hNotP00, _⟩
  · obtain ⟨S1, hS1c, hS1map⟩ := hOrdBare 1 hNotP11
    refine ⟨S1ᶜ, ?_, ?_⟩
    · have hCompl : (orderZeroSet B).card + (Finset.univ.filter (fun x : Bus B => x.1 = 1)).card =
          Fintype.card (Bus B) := by
        have hU : orderZeroSet B ∪ Finset.univ.filter (fun x : Bus B => x.1 = 1) = Finset.univ := by
          ext x; simp only [orderZeroSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]; exact qubit_eq_zero_or_one x.1
        have hD : Disjoint (orderZeroSet B) (Finset.univ.filter (fun x : Bus B => x.1 = 1)) := by
          rw [Finset.disjoint_left]; intro x h0 h1
          simp only [orderZeroSet, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
          exact zero_ne_one (h0.symm.trans h1)
        rw [← Finset.card_union_of_disjoint hD, hU, Finset.card_univ]
      have hS1compl := Finset.card_compl S1
      omega
    · have hSum1 : siteSupport (orderZeroSet B) +
          siteSupport (Finset.univ.filter (fun x : Bus B => x.1 = 1)) = 1 := by
        ext ⟨q1, m1⟩ ⟨q2, m2⟩
        simp only [Matrix.add_apply, siteSupport, mediatorSupportProj, orderZeroSet,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, Finset.mem_filter,
          Finset.mem_univ, true_and, Prod.mk.injEq]
        by_cases hq : q1 = q2 <;> by_cases hm : m1 = m2
        · subst hq; subst hm
          rcases qubit_eq_zero_or_one m1.1 with h0 | h1
          · simp [h0]
          · simp [h1]
        · simp [hm]
        · simp [hq]
        · simp [hq]
      have hSumS : siteSupport S1ᶜ + siteSupport S1 = 1 := by
        ext ⟨q1, m1⟩ ⟨q2, m2⟩
        simp only [Matrix.add_apply, siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Matrix.diagonal_apply, Finset.mem_compl, Prod.mk.injEq]
        by_cases hq : q1 = q2 <;> by_cases hm : m1 = m2
        · subst hq; subst hm; by_cases hs : m1 ∈ S1 <;> simp [hs]
        · simp [hm]
        · simp [hq]
        · simp [hq]
      have hConj := congrArg (fun X => gA * X * gAᴴ) hSum1
      dsimp only at hConj
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hgAR, hS1map] at hConj
      calc gA * siteSupport (orderZeroSet B) * gAᴴ
          = (1 : SiteGate B) - siteSupport S1 := eq_sub_of_add_eq hConj
        _ = siteSupport S1ᶜ := (eq_sub_of_add_eq hSumS).symm
  · exact hOrdBare 0 hNotP00

/-- **REGIME-2 PURE-ALICE CLOSURE (`3 ≤ edgeCount`, `hAllSame`, `(P00 ∧ ¬P11) ∨ (¬P00 ∧ P11)`, ZERO `ZeroOffPhaseA`, ZERO `hWeighted`!):** -/
theorem false_of_eq_tilted_regime2_strict_allSame_ge3_pureAlice
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount3 : 3 ≤ h.edgeCount)
    (hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1)
    (hReg2 : ((∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∧
              (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
             ((∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
              (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ)))
    (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G) (hT : ctx.T = localLiftA gA) :
    False := by
  obtain ⟨S₀, _, hS₀⟩ :=
    eq_tilted_regime2_strict_allSame_ge3_orderZero_bare_subset ctx h hCount3 hAllSame hReg2 gA hgA
  have hWhole : ctx.T * wholeCompProj (orderZeroSet B) * ctx.Tᴴ = wholeCompProj S₀ := by
    rw [hT]
    have hLift (S : Finset (Bus B)) : wholeCompProj S = localLiftA (siteSupport S) := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      by_cases hb : b1 = b2 <;> by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
        by_cases hs : m1 ∈ S <;>
        simp [wholeCompProj, localLiftA, agLayout, siteSupport, mediatorSupportProj,
          Matrix.kroneckerMap_apply, ha, hb, hm]
    rw [hLift, hLift, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul, hS₀]
  exact false_of_strict_b2_orderProj0_bare_bus_image ctx h.H h.diagonal_zero h.nonzero h.kernel S₀ hWhole

/-- **REGIME-2 DEPTH-2 `gB * gA` CLOSURE (ARBITRARY NON-MONOMIAL `gA`, MONOMIAL `gB`!):**
In strict Regime 2 (`(P00 ∧ ¬P11) ∨ (¬P00 ∧ P11)`) with `3 ≤ h.edgeCount` and `hAllSame`, ANY
depth-2 circuit `ctx.T = localLiftB gB * localLiftA gA` with `HasDiagonalMediatorOrbit gB`
(ZERO monomial or `ZeroOffPhaseA` assumption on `gA`!) gives `False`! -/
theorem false_of_eq_tilted_regime2_strict_allSame_ge3_monomialBob_depth2
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount3 : 3 ≤ h.edgeCount)
    (hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1)
    (hReg2 : ((∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∧
              (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
             ((∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
              (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ)))
    (gA gB : SiteGate B) (hgA : localLiftA gA ∈ ctx.G) (hgB : localLiftB gB ∈ ctx.G)
    (hDiagB : HasDiagonalMediatorOrbit gB) (hT : ctx.T = localLiftB gB * localLiftA gA) :
    False := by
  obtain ⟨S₀, _, hS₀⟩ :=
    eq_tilted_regime2_strict_allSame_ge3_orderZero_bare_subset ctx h hCount3 hAllSame hReg2 gA hgA
  have hCount2' : 2 ≤ ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
      (fun x => (compSet h.H h.hermitian x).card = 2)).card := by
    change 2 ≤ h.edgeCount; omega
  obtain ⟨i1, j1, i2, j2, he1, he2, hDiff⟩ := three_edges_have_two h.H h.hermitian hCount2'
  have hKswap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ k, X k k = 0) ∧ (h.H * X).trace = 0 :=
    fun X => (swap_kernel ctx X).trans (h.kernel X)
  have hgB_swap : localLiftA gB ∈ ctx.swap.G := (liftA_mem_swap_iff ctx gB).mpr hgB
  have hgBU : gBᴴ * gB = 1 := localLiftA_unitary_left gB (ctx.swap.hG_unit _ hgB_swap).1
  obtain ⟨π, U, hU, hForm⟩ := monomial_columns_of_empty_split gB hgBU
    (siteA_monomial_of_two_edges ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero hKswap
      i1 j1 i2 j2 he1 he2 hDiff gB hgB_swap hDiagB)
  have hLiftA (S : Finset (Bus B)) : wholeCompProj S = localLiftA (siteSupport S) := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    by_cases hb : b1 = b2 <;> by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
      by_cases hs : m1 ∈ S <;>
      simp [wholeCompProj, localLiftA, agLayout, siteSupport, mediatorSupportProj,
        Matrix.kroneckerMap_apply, ha, hb, hm]
  have hMapA : localLiftA gA * wholeCompProj (orderZeroSet B) * (localLiftA gA)ᴴ = wholeCompProj S₀ := by
    rw [hLiftA, hLiftA, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul, hS₀]
  have hMapB : localLiftB gB * wholeCompProj S₀ * (localLiftB gB)ᴴ = wholeCompProj (S₀.image π) := by
    have hSiteB : gB * siteSupport S₀ * gBᴴ = siteSupport (S₀.image π) := by
      ext ⟨b1, m1⟩ ⟨b2, m2⟩
      have hGentry (x y : Qubit × Bus B) :
          gB x y = if x.2 = π y.2 then U y.2 x.1 y.1 else 0 := by
        rcases x with ⟨ax, mx⟩; rcases y with ⟨ay, my⟩
        simp [hForm]
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hR :
          (∑ q : Qubit, ∑ m : Bus B,
            (gB * siteSupport S₀) (b1, m1) (q, m) * gBᴴ (q, m) (b2, m2)) =
          ∑ q : Qubit,
            (gB * siteSupport S₀) (b1, m1) (q, π.symm m2) * star (U (π.symm m2) b2 q) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single (π.symm m2)]
        · simp [Matrix.conjTranspose_apply, hGentry]
        · intro m _ hm
          have hne : m2 ≠ π m := fun eq => hm (by rw [eq, Equiv.symm_apply_apply])
          simp [Matrix.conjTranspose_apply, hGentry, hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hR]
      have hL (q : Qubit) :
          (gB * siteSupport S₀) (b1, m1) (q, π.symm m2) =
          if m1 = m2 ∧ π.symm m2 ∈ S₀ then U (π.symm m2) b1 q else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
        · rw [Finset.sum_eq_single (π.symm m2)]
          · simp only [hGentry, siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply,
              Matrix.one_apply_eq, Matrix.diagonal_apply_eq, one_mul, Equiv.apply_symm_apply]
            by_cases hm : m1 = m2 <;> by_cases hs : π.symm m2 ∈ S₀ <;> simp [hm, hs]
          · intro m _ hm; simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply,
              Matrix.diagonal_apply_ne _ hm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro r _ hr; refine Finset.sum_eq_zero fun m _ => by
            simp [siteSupport, Matrix.kroneckerMap_apply, Matrix.one_apply_ne hr]
        · intro hq; exact (hq (Finset.mem_univ q)).elim
      simp_rw [hL]
      by_cases hm : m1 = m2
      · subst hm
        by_cases hs : π.symm m1 ∈ S₀
        · have hsImg : m1 ∈ S₀.image π := Finset.mem_image.mpr ⟨π.symm m1, hs, Equiv.apply_symm_apply π m1⟩
          simp only [hs, and_self, ↓reduceIte, siteSupport, mediatorSupportProj,
            Matrix.kroneckerMap_apply, Matrix.diagonal_apply_eq, hsImg, mul_one]
          have hUR : U (π.symm m1) * (U (π.symm m1))ᴴ = 1 := mul_eq_one_comm.mp (hU (π.symm m1))
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUR b1) b2
        · have hsImg : m1 ∉ S₀.image π := by
            intro hIn; obtain ⟨y, hy, hyEq⟩ := Finset.mem_image.mp hIn
            exact hs (by rw [← hyEq, Equiv.symm_apply_apply]; exact hy)
          simp only [hs, and_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, siteSupport,
            mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_eq, hsImg, mul_zero]
      · simp [hm, siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply]
    have hLiftB (S : Finset (Bus B)) : wholeCompProj S = localLiftB (siteSupport S) := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;>
        simp [wholeCompProj, localLiftB, bgLayout, siteSupport, mediatorSupportProj,
          Matrix.kroneckerMap_apply, ha, hb, hm]
    rw [hLiftB, hLiftB, HeadlineShadowGQFTExclusion.localLiftB_conjTranspose,
      HeadlineShadowGQFTExclusion.localLiftB_mul, HeadlineShadowGQFTExclusion.localLiftB_mul, hSiteB]
  have hWhole : ctx.T * wholeCompProj (orderZeroSet B) * ctx.Tᴴ = wholeCompProj (S₀.image π) := by
    rw [hT, Matrix.conjTranspose_mul]
    calc (localLiftB gB * localLiftA gA) * wholeCompProj (orderZeroSet B) *
          ((localLiftA gA)ᴴ * (localLiftB gB)ᴴ)
        = localLiftB gB * (localLiftA gA * wholeCompProj (orderZeroSet B) * (localLiftA gA)ᴴ) *
          (localLiftB gB)ᴴ := by simp only [Matrix.mul_assoc]
      _ = wholeCompProj (S₀.image π) := by rw [hMapA, hMapB]
  exact false_of_strict_b2_orderProj0_bare_bus_image ctx h.H h.diagonal_zero h.nonzero h.kernel
    (S₀.image π) hWhole

/-- **ALL-REGIMES `edgeCount ≥ 2` `hAllSame` ARBITRARY-WORD ORDER TRANSPORT UNDER ACTIVE BOB
(ALICE-ONLY PREMISE, ZERO `hWeighted`!!):**
Whenever Bob is active (`∃ kB, localLiftB kB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit kB`) and
`2 ≤ h.edgeCount`, EVERY Bob gate `gB ∈ ctx.G` automatically permutes matching components
(`MovesMatchingComponents h.hermitian gB`), so ANY arbitrary word `wordLetters` whose Alice
letters preserve component unions immediately yields `False`! -/
theorem false_of_eq_tilted_ge2_allSame_alice_compUnion_of_activeBob
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (hCount2 : 2 ≤ h.edgeCount)
    (hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1)
    (hActBob : ∃ kB : SiteGate B, localLiftB kB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit kB)
    (hAliceCompUnion : ∀ gA : SiteGate B, LocalLetter.siteA gA ∈ wordLetters →
      ∀ S : Finset (Bus B),
        (∀ u v : Bus B, h.H u v ≠ 0 → (u ∈ S ↔ v ∈ S)) →
        ∃ S' : Finset (Bus B),
          (∀ u v : Bus B, h.H u v ≠ 0 → (u ∈ S' ↔ v ∈ S')) ∧
          gA * siteSupport S * gAᴴ = siteSupport S') :
    False := by
  obtain ⟨kB, hkB, hAct⟩ := hActBob
  have hKswap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ k, X k k = 0) ∧ (h.H * X).trace = 0 :=
    fun X => (swap_kernel ctx X).trans (h.kernel X)
  refine false_of_eq_tilted_same_order_edges_word_preserves_compUnions ctx h wordLetters hWordT hAllSame ?_
  intro l hl S hSU
  cases l with
  | siteA gA =>
    obtain ⟨S', hS'U, hS'⟩ := hAliceCompUnion gA hl S hSU
    refine ⟨S', hS'U, ?_⟩
    have hLift (T : Finset (Bus B)) : wholeCompProj T = localLiftA (siteSupport T) := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      by_cases hb : b1 = b2 <;> by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
        by_cases hs : m1 ∈ T <;>
        simp [wholeCompProj, localLiftA, agLayout, siteSupport, mediatorSupportProj,
          Matrix.kroneckerMap_apply, ha, hb, hm]
    change localLiftA gA * wholeCompProj S * (localLiftA gA)ᴴ = wholeCompProj S'
    rw [hLift, hLift, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul, hS']
  | siteB gB =>
    have hgB : localLiftB gB ∈ ctx.G := hWordMem (.siteB gB) hl
    have hgB_swap : localLiftA gB ∈ ctx.swap.G := (liftA_mem_swap_iff ctx gB).mpr hgB
    have hMoveB : MovesMatchingComponents h.hermitian gB := by
      by_cases hTwo : h.edgeCount = 2
      · exact tilted_same_site_moves_two_edges ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero
          hKswap h.small hTwo h.lamB h.hloB h.hhiB h.sliceB
          kB ((liftA_mem_swap_iff ctx kB).mpr hkB) hAct gB hgB_swap
      · have hThree : 3 ≤ h.edgeCount := by omega
        exact tilted_moves_components_of_active_alphabet ctx.swap h.H h.hermitian h.diagonal_zero
          h.nonzero hKswap h.small hThree h.lamB h.hloB h.hhiB h.sliceB
          kB gB ((liftA_mem_swap_iff ctx kB).mpr hkB) hAct hgB_swap
    -- `S` is a union of matching components `C_S`, and `hMoveB` sends each `compSet c` to `compSet (π c)`!
    let C_S : Finset (GraphComp h.H h.hermitian) :=
      Finset.univ.filter (fun comp => compSet h.H h.hermitian comp ⊆ S)
    have hReachS : ∀ a b : Bus B,
        Relation.ReflTransGen (fun u v => u ≠ v ∧ h.H u v ≠ 0) a b → (a ∈ S ↔ b ∈ S) := by
      intro a b hR
      induction hR with
      | refl => rfl
      | tail _ hstep ih => exact ih.trans (hSU _ _ hstep.2)
    have hSUnion : S = C_S.biUnion (fun comp => compSet h.H h.hermitian comp) := by
      ext x
      simp only [Finset.mem_biUnion, C_S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        refine ⟨compOf h.H h.hermitian x, ?_, by simp [compSet]⟩
        intro y hy
        have hEq : compOf h.H h.hermitian y = compOf h.H h.hermitian x := (Finset.mem_filter.mp hy).2
        have hReach := (compOf_eq_iff h.H h.hermitian y x).mp hEq
        exact (hReachS y x hReach).mpr hx
      · rintro ⟨comp, hSub, hx⟩; exact hSub hx
    choose fC hfC using fun comp : GraphComp h.H h.hermitian => hMoveB comp
    have hDisjImg : Set.PairwiseDisjoint (C_S : Set (GraphComp h.H h.hermitian))
        (fun comp => compSet h.H h.hermitian (fC comp)) := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hza hzb
      have hfEq : fC a = fC b := compSet_eq_of_mem h.hermitian (fC a) (fC b) z hza hzb
      have hgBU : gBᴴ * gB = 1 := localLiftA_unitary_left gB (ctx.swap.hG_unit _ hgB_swap).1
      have hSame : siteSupport (compSet h.H h.hermitian a) = siteSupport (compSet h.H h.hermitian b) := by
        have h1 : gB * siteSupport (compSet h.H h.hermitian a) * gBᴴ =
            gB * siteSupport (compSet h.H h.hermitian b) * gBᴴ := by
          rw [(hfC a).2, (hfC b).2, hfEq]
        have h2 := congrArg (fun M => gBᴴ * M * gB) h1
        simp only [Matrix.mul_assoc] at h2
        rw [← Matrix.mul_assoc gBᴴ gB, hgBU, Matrix.one_mul, ← Matrix.mul_assoc gBᴴ gB, hgBU,
          Matrix.one_mul, Matrix.mul_one, Matrix.mul_one] at h2
        exact h2
      obtain ⟨xa, hxa⟩ : (compSet h.H h.hermitian a).Nonempty := by
        obtain ⟨w, rfl⟩ := Quotient.exists_rep a
        exact ⟨w, by simp [compSet, compOf]⟩
      have hx0 := congrFun (congrFun hSame (0, xa)) (0, xa)
      simp only [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
        Matrix.diagonal_apply_eq, one_mul, hxa, ↓reduceIte] at hx0
      have hxb : xa ∈ compSet h.H h.hermitian b := by
        by_contra hnb; simp [hnb] at hx0
      exact hab (compSet_eq_of_mem h.hermitian a b xa hxa hxb)
    let S' : Finset (Bus B) := C_S.biUnion (fun comp => compSet h.H h.hermitian (fC comp))
    have hS'U : ∀ u v : Bus B, h.H u v ≠ 0 → (u ∈ S' ↔ v ∈ S') := by
      intro u v huv
      simp only [S', Finset.mem_biUnion]
      constructor
      · rintro ⟨comp, hcomp, hu⟩
        exact ⟨comp, hcomp, compSet_edge_mem h.hermitian (fC comp) u v hu huv⟩
      · rintro ⟨comp, hcomp, hv⟩
        have hHvu : h.H v u ≠ 0 := by
          have hEq : h.H v u = star (h.H u v) := by
            simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian.eq v) u).symm
          rw [hEq]; exact star_ne_zero.mpr huv
        exact ⟨comp, hcomp, compSet_edge_mem h.hermitian (fC comp) v u hv hHvu⟩
    have hSumSrc : siteSupport S = ∑ comp ∈ C_S, siteSupport (compSet h.H h.hermitian comp) := by
      ext ⟨q1, m1⟩ ⟨q2, m2⟩
      simp only [Matrix.sum_apply, siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.diagonal_apply]
      by_cases hq : q1 = q2 <;> by_cases hm : m1 = m2
      · subst hq; subst hm
        simp only [↓reduceIte, one_mul]
        by_cases hIn : m1 ∈ S
        · rw [if_pos hIn]
          have hInU : m1 ∈ C_S.biUnion (fun comp => compSet h.H h.hermitian comp) := hSUnion ▸ hIn
          obtain ⟨c0, hc0, hm1c0⟩ := Finset.mem_biUnion.mp hInU
          rw [Finset.sum_eq_single c0]
          · simp [hm1c0]
          · intro b _ hbc
            have hNot : m1 ∉ compSet h.H h.hermitian b := fun hb => hbc (compSet_eq_of_mem h.hermitian b c0 m1 hb hm1c0)
            simp [hNot]
          · intro h; exact (h hc0).elim
        · rw [if_neg hIn]; symm
          refine Finset.sum_eq_zero fun b hb => ?_
          have hNot : m1 ∉ compSet h.H h.hermitian b := fun hb' => hIn ((Finset.mem_filter.mp hb).2 hb')
          simp [hNot]
      · simp [hm]
      · simp [hq]
      · simp [hq]
    have hSumImg : siteSupport S' = ∑ comp ∈ C_S, siteSupport (compSet h.H h.hermitian (fC comp)) := by
      ext ⟨q1, m1⟩ ⟨q2, m2⟩
      simp only [Matrix.sum_apply, siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.diagonal_apply]
      by_cases hq : q1 = q2 <;> by_cases hm : m1 = m2
      · subst hq; subst hm
        simp only [↓reduceIte, one_mul]
        by_cases hIn : m1 ∈ S'
        · rw [if_pos hIn]
          obtain ⟨c0, hc0, hm1c0⟩ := Finset.mem_biUnion.mp hIn
          rw [Finset.sum_eq_single c0]
          · simp [hm1c0]
          · intro b hb hbc
            have hNot : m1 ∉ compSet h.H h.hermitian (fC b) := fun hb' =>
              Finset.disjoint_left.mp (hDisjImg hb hc0 hbc) hb' hm1c0
            simp [hNot]
          · intro h; exact (h hc0).elim
        · rw [if_neg hIn]; symm
          refine Finset.sum_eq_zero fun b hb => ?_
          have hNot : m1 ∉ compSet h.H h.hermitian (fC b) := fun hb' =>
            hIn (Finset.mem_biUnion.mpr ⟨b, hb, hb'⟩)
          simp [hNot]
      · simp [hm]
      · simp [hq]
      · simp [hq]
    have hSiteB : gB * siteSupport S * gBᴴ = siteSupport S' := by
      rw [hSumSrc, Matrix.mul_sum, Matrix.sum_mul, hSumImg]
      exact Finset.sum_congr rfl fun comp _ => (hfC comp).2
    have hLiftB (T : Finset (Bus B)) : wholeCompProj T = localLiftB (siteSupport T) := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;>
        simp [wholeCompProj, localLiftB, bgLayout, siteSupport, mediatorSupportProj,
          Matrix.kroneckerMap_apply, ha, hb, hm]
    refine ⟨S', hS'U, ?_⟩
    change localLiftB gB * wholeCompProj S * (localLiftB gB)ᴴ = wholeCompProj S'
    rw [hLiftB, hLiftB, HeadlineShadowGQFTExclusion.localLiftB_conjTranspose,
      HeadlineShadowGQFTExclusion.localLiftB_mul, HeadlineShadowGQFTExclusion.localLiftB_mul, hSiteB]

/-- **ALL-REGIMES `edgeCount ≥ 2` ARBITRARY-WORD ORDER TRANSPORT UNDER INACTIVE BOB (ALICE-ONLY PREMISE, ZERO `hWeighted`!!):**
Whenever every Bob gate has diagonal mediator orbit (`∀ gB, localLiftB gB ∈ ctx.G → HasDiagonalMediatorOrbit gB`),
every Bob gate is monomial (preserving all bare subsets!), so ANY arbitrary word whose Alice letters
preserve bare subsets immediately yields `False`! -/
theorem false_of_eq_tilted_ge2_alice_bare_of_inactiveBob
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (hCount2 : 2 ≤ h.edgeCount)
    (hInactBob : ∀ gB : SiteGate B, localLiftB gB ∈ ctx.G → HasDiagonalMediatorOrbit gB)
    (hAliceBare : ∀ gA : SiteGate B, LocalLetter.siteA gA ∈ wordLetters →
      ∀ S : Finset (Bus B), ∃ S' : Finset (Bus B),
        gA * siteSupport S * gAᴴ = siteSupport S') :
    False := by
  have hCount2' : 2 ≤ ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
      (fun x => (compSet h.H h.hermitian x).card = 2)).card := hCount2
  obtain ⟨i1, j1, i2, j2, he1, he2, hDiff⟩ := three_edges_have_two h.H h.hermitian hCount2'
  have hKswap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ k, X k k = 0) ∧ (h.H * X).trace = 0 :=
    fun X => (swap_kernel ctx X).trans (h.kernel X)
  refine false_of_eq_tilted_word_preserves_bare_subsets ctx h wordLetters hWordT ?_
  intro l hl S
  cases l with
  | siteA gA =>
    obtain ⟨S', hS'⟩ := hAliceBare gA hl S
    refine ⟨S', ?_⟩
    have hLift (T : Finset (Bus B)) : wholeCompProj T = localLiftA (siteSupport T) := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      by_cases hb : b1 = b2 <;> by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
        simp [wholeCompProj, localLiftA, agLayout, siteSupport, mediatorSupportProj,
          Matrix.kroneckerMap_apply, ha, hb, hm]
    change localLiftA gA * wholeCompProj S * (localLiftA gA)ᴴ = wholeCompProj S'
    rw [hLift, hLift, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul, hS']
  | siteB gB =>
    have hgB : localLiftB gB ∈ ctx.G := hWordMem (.siteB gB) hl
    have hgB_swap : localLiftA gB ∈ ctx.swap.G := (liftA_mem_swap_iff ctx gB).mpr hgB
    have hgBU : gBᴴ * gB = 1 := localLiftA_unitary_left gB (ctx.swap.hG_unit _ hgB_swap).1
    obtain ⟨π, U, hU, hForm⟩ := monomial_columns_of_empty_split gB hgBU
      (siteA_monomial_of_two_edges ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero hKswap
        i1 j1 i2 j2 he1 he2 hDiff gB hgB_swap (hInactBob gB hgB))
    have hSiteB : gB * siteSupport S * gBᴴ = siteSupport (S.image π) := by
      ext ⟨b1, m1⟩ ⟨b2, m2⟩
      have hGentry (x y : Qubit × Bus B) :
          gB x y = if x.2 = π y.2 then U y.2 x.1 y.1 else 0 := by
        rcases x with ⟨ax, mx⟩; rcases y with ⟨ay, my⟩
        simp [hForm]
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hR :
          (∑ q : Qubit, ∑ m : Bus B,
            (gB * siteSupport S) (b1, m1) (q, m) * gBᴴ (q, m) (b2, m2)) =
          ∑ q : Qubit,
            (gB * siteSupport S) (b1, m1) (q, π.symm m2) * star (U (π.symm m2) b2 q) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single (π.symm m2)]
        · simp [Matrix.conjTranspose_apply, hGentry]
        · intro m _ hm
          have hne : m2 ≠ π m := fun eq => hm (by rw [eq, Equiv.symm_apply_apply])
          simp [Matrix.conjTranspose_apply, hGentry, hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hR]
      have hL (q : Qubit) :
          (gB * siteSupport S) (b1, m1) (q, π.symm m2) =
          if m1 = m2 ∧ π.symm m2 ∈ S then U (π.symm m2) b1 q else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
        · rw [Finset.sum_eq_single (π.symm m2)]
          · simp only [hGentry, siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply,
              Matrix.one_apply_eq, Matrix.diagonal_apply_eq, one_mul, Equiv.apply_symm_apply]
            by_cases hm : m1 = m2 <;> by_cases hs : π.symm m2 ∈ S <;> simp [hm, hs]
          · intro m _ hm; simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply,
              Matrix.diagonal_apply_ne _ hm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro r _ hr; refine Finset.sum_eq_zero fun m _ => by
            simp [siteSupport, Matrix.kroneckerMap_apply, Matrix.one_apply_ne hr]
        · intro hq; exact (hq (Finset.mem_univ q)).elim
      simp_rw [hL]
      by_cases hm : m1 = m2
      · subst hm
        by_cases hs : π.symm m1 ∈ S
        · have hsImg : m1 ∈ S.image π := Finset.mem_image.mpr ⟨π.symm m1, hs, Equiv.apply_symm_apply π m1⟩
          simp only [hs, and_self, ↓reduceIte, siteSupport, mediatorSupportProj,
            Matrix.kroneckerMap_apply, Matrix.diagonal_apply_eq, hsImg, mul_one]
          have hUR : U (π.symm m1) * (U (π.symm m1))ᴴ = 1 := mul_eq_one_comm.mp (hU (π.symm m1))
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUR b1) b2
        · have hsImg : m1 ∉ S.image π := by
            intro hIn; obtain ⟨y, hy, hyEq⟩ := Finset.mem_image.mp hIn
            exact hs (by rw [← hyEq, Equiv.symm_apply_apply]; exact hy)
          simp only [hs, and_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, siteSupport,
            mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_eq, hsImg, mul_zero]
      · simp [hm, siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply]
    have hLiftB (T : Finset (Bus B)) : wholeCompProj T = localLiftB (siteSupport T) := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;>
        simp [wholeCompProj, localLiftB, bgLayout, siteSupport, mediatorSupportProj,
          Matrix.kroneckerMap_apply, ha, hb, hm]
    refine ⟨S.image π, ?_⟩
    change localLiftB gB * wholeCompProj S * (localLiftB gB)ᴴ = wholeCompProj (S.image π)
    rw [hLiftB, hLiftB, HeadlineShadowGQFTExclusion.localLiftB_conjTranspose,
      HeadlineShadowGQFTExclusion.localLiftB_mul, HeadlineShadowGQFTExclusion.localLiftB_mul, hSiteB]

end Section4Regime2OrderProj0Transport

/-! ## Section 5: Unified Round-8 Consumer (`quantum_strict_b2_r3_eq_tilted_nonallz_and_regime2_not_gie`) -/

section UnifiedRound8Consumer

/-- **Unified Round-8 Consumer for `V2.V.ROWS.Q.3.EQ_TILTED`:**
Strictly shrinks `hCtx` relative to frozen Module #186
(`quantum_strict_b2_r3_eq_tilted_regime_finish_not_gie`) by adding:
1. **100% UNCONDITIONAL Regime-1 `edgeCount = 2` single-order closure** (ZERO `hBareAll`, ZERO `hAllZ`,
   ZERO `hClockB`!),
2. **100% `g`-free Regime-1 `edgeCount = 2` all-same-order closure** under pure Alice-clock
   non-collinearity `W₁ 0 1 * star (W₂ 0 1) ≠ star (W₁ 0 1) * W₂ 0 1` (ZERO `hBareAll`, ZERO `hAllZ`,
   ZERO `hClockB`!),
3. **NEW Regime-3 `edgeCount = 2` same-order closures** (both single-order unconditional under
   `hZeroCross`/`hDual`, and all-same-order under `hDual` + clock non-collinearity — closing the
   previously completely missing `edgeCount = 2` same-order Regime-3 branch!),
4. **Regime-1 `edgeCount = 1` cross-order NON-`all_Z` native full-cone PPT closure** via
   `orderZeroEdgeAntiDual` `S₀` (`[UA₁, UA₂] ≠ 0` + `S₀ = 0` detection, 100% `LB`-free!),
5. **Regime-2 (`(P00 ∧ ¬P11) ∨ (¬P00 ∧ P11)`) `edgeCount ≥ 3` `hAllSame` closures** (pure-Alice
   and depth-2 `gB * gA` with arbitrary non-monomial `gA` and monomial `gB` — ZERO `ZeroOffPhaseA`,
   ZERO `all_Z`, ZERO `hWeighted`!),
6. **ALL-regimes `edgeCount ≥ 2` arbitrary-word order transport with Alice-only premises**
   (automatically discharging all Bob letters via active-Bob `MovesMatchingComponents` or
   inactive-Bob monomiality!),
composed cleanly with frozen Module #186! -/
theorem quantum_strict_b2_r3_eq_tilted_nonallz_and_regime2_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hCtx : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        -- Monomial-trailing depth-2 PPT (Module #162)
        (∃ gA gB : SiteGate (Fin rest),
          IsMonomialSiteGate gB ∧ ctx.T = localLiftB gB * localLiftA gA) ∨
        (∃ gA gB : SiteGate (Fin rest),
          IsMonomialSiteGate gA ∧ ctx.T = localLiftA gA * localLiftB gB) ∨
        ∃ h : EquatorialTiltedMatchingContext ctx,
          -- NEW (Round 8 #1): 100% UNCONDITIONAL Regime-1 `edgeCount = 2` single-order (ZERO `hBareAll`, ZERO `hAllZ`!)
          (h.edgeCount = 2 ∧
            (∃ c : Qubit, ∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = c ∧ v.1 = c) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
          -- NEW (Round 8 #2): Regime-1 `edgeCount = 2` all-same-order under pure Alice-clock non-collinearity (ZERO `g`-premise!)
          (h.edgeCount = 2 ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (let W1 : QMat := ((ctx.LA 1)ᴴ * ctx.LA 0) * pauliZ * ((ctx.LA 0)ᴴ * ctx.LA 1)
             let W2 : QMat := (((ctx.LA 1) ^ 2)ᴴ * (ctx.LA 0) ^ 2) * pauliZ * (((ctx.LA 0) ^ 2)ᴴ * (ctx.LA 1) ^ 2)
             W1 0 1 * star (W2 0 1) ≠ star (W1 0 1) * W2 0 1)) ∨
          -- NEW (Round 8 #3): Regime-3 `edgeCount = 2` single-order via `orderZeroCrossDual` (closes missing R3 edge2!)
          (h.edgeCount = 2 ∧
            (∃ c : Qubit, ∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = c ∧ v.1 = c) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G →
              ((((ctx.LA 1)ᴴ * ctx.LA 0) * (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) ≠
                (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) * ((ctx.LA 1)ᴴ * ctx.LA 0)) ∨
               (∀ i j : Bus (Fin rest), i.1 ≠ j.1 → h.H i j = 0 →
                 orderZeroCrossDual ctx g i j * orderZeroCrossDual ctx g i j = 0)) ∧
              (∀ (O : QMat) (i j : Bus (Fin rest)), i.1 ≠ j.1 → h.H i j = 0 →
                orderZeroCrossDual ctx g i j = 0 →
                siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) i j = 0))) ∨
          -- NEW (Round 8 #4): Regime-3 `edgeCount = 2` all-same-order via `orderZeroCrossDual` + clock non-collinearity!
          (h.edgeCount = 2 ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (let W1 : QMat := ((ctx.LA 1)ᴴ * ctx.LA 0) * pauliZ * ((ctx.LA 0)ᴴ * ctx.LA 1)
             let W2 : QMat := (((ctx.LA 1) ^ 2)ᴴ * (ctx.LA 0) ^ 2) * pauliZ * (((ctx.LA 0) ^ 2)ᴴ * (ctx.LA 1) ^ 2)
             W1 0 1 * star (W2 0 1) ≠ star (W1 0 1) * W2 0 1) ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G →
              ((((ctx.LA 1)ᴴ * ctx.LA 0) * (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) ≠
                (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) * ((ctx.LA 1)ᴴ * ctx.LA 0)) ∨
               (∀ i j : Bus (Fin rest), i.1 ≠ j.1 → h.H i j = 0 →
                 orderZeroCrossDual ctx g i j * orderZeroCrossDual ctx g i j = 0)) ∧
              (∀ (O : QMat) (i j : Bus (Fin rest)), i.1 ≠ j.1 → h.H i j = 0 →
                orderZeroCrossDual ctx g i j = 0 →
                siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) i j = 0))) ∨
          -- NEW (Round 8 #5): Regime-1 `edgeCount = 1` cross-order NON-`all_Z` via `orderZeroEdgeAntiDual` `S₀` (Native Full-Cone PPT!)
          (h.edgeCount = 1 ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 ≠ v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (((ctx.LA 1)ᴴ * ctx.LA 0) * (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) ≠
              (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) * ((ctx.LA 1)ᴴ * ctx.LA 0)) ∧
            (∀ (g : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
              localLiftA g ∈ ctx.G → h.H u v ≠ 0 →
              orderZeroEdgeAntiDual ctx h g u v = 0 →
              h.H u v • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) v u =
              h.H v u • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) u v)) ∨
          -- NEW (Round 8 #6): Regime-2 (`(P00 ∧ ¬P11) ∨ (¬P00 ∧ P11)`) `edgeCount ≥ 3` `hAllSame` pure-Alice or monomial-Bob depth-2!
          (3 ≤ h.edgeCount ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (((∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∧
              (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
             ((∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
              (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ))) ∧
            ((∃ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx.G ∧ ctx.T = localLiftA gA) ∨
             (∃ gA gB : SiteGate (Fin rest), localLiftA gA ∈ ctx.G ∧ localLiftB gB ∈ ctx.G ∧
               HasDiagonalMediatorOrbit gB ∧ ctx.T = localLiftB gB * localLiftA gA))) ∨
          -- NEW (Round 8 #7): ALL-regimes `edgeCount ≥ 2` `hAllSame` active-Bob arbitrary-word (Alice-only compUnion!)
          (2 ≤ h.edgeCount ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∃ kB : SiteGate (Fin rest), localLiftB kB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit kB) ∧
            (∀ gA : SiteGate (Fin rest), LocalLetter.siteA gA ∈ wordLetters →
              ∀ S : Finset (Bus (Fin rest)),
                (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → (u ∈ S ↔ v ∈ S)) →
                ∃ S' : Finset (Bus (Fin rest)),
                  (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → (u ∈ S' ↔ v ∈ S')) ∧
                  gA * siteSupport S * gAᴴ = siteSupport S')) ∨
          -- NEW (Round 8 #8): ALL-regimes `edgeCount ≥ 2` inactive-Bob arbitrary-word (Alice-only bare-subset!)
          (2 ≤ h.edgeCount ∧
            (∀ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G → HasDiagonalMediatorOrbit gB) ∧
            (∀ gA : SiteGate (Fin rest), LocalLetter.siteA gA ∈ wordLetters →
              ∀ S : Finset (Bus (Fin rest)), ∃ S' : Finset (Bus (Fin rest)),
                gA * siteSupport S * gAᴴ = siteSupport S')) ∨
          -- Frozen Module #186 (`HeadlineShadowGQuantumB2R3EqTiltedRegimeFinish`) branches (forwarded identically):
          (2 ≤ h.edgeCount ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ (g : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
              localLiftA g ∈ ctx.G → u ≠ v →
              ∃ z : ℂ, siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) u v =
                z • pauliZ)) ∨
          (h.edgeCount = 1 ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 ≠ v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ (g : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
              localLiftA g ∈ ctx.G → u ≠ v →
              ∃ z : ℂ, siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) u v =
                z • pauliZ)) ∨
          (3 ≤ h.edgeCount ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G →
              ((((ctx.LA 1)ᴴ * ctx.LA 0) * (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) ≠
                (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) * ((ctx.LA 1)ᴴ * ctx.LA 0)) ∨
               (∀ i j : Bus (Fin rest), i.1 ≠ j.1 → h.H i j = 0 →
                 orderZeroCrossDual ctx g i j * orderZeroCrossDual ctx g i j = 0)) ∧
              (∀ (O : QMat) (i j : Bus (Fin rest)), i.1 ≠ j.1 → h.H i j = 0 →
                orderZeroCrossDual ctx g i j = 0 →
                siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) i j = 0))) ∨
          (h.edgeCount = 1 ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G →
              ((((ctx.LA 1)ᴴ * ctx.LA 0) * (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) ≠
                (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) * ((ctx.LA 1)ᴴ * ctx.LA 0)) ∨
               (∀ i j : Bus (Fin rest), i.1 ≠ j.1 → h.H i j = 0 →
                 orderZeroCrossDual ctx g i j * orderZeroCrossDual ctx g i j = 0)) ∧
              (∀ (O : QMat) (i j : Bus (Fin rest)), i.1 ≠ j.1 → h.H i j = 0 →
                orderZeroCrossDual ctx g i j = 0 →
                siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) i j = 0))) ∨
          (∀ l ∈ wordLetters, ∀ S : Finset (Bus (Fin rest)), ∃ S' : Finset (Bus (Fin rest)),
            l.toMatrix * wholeCompProj S * l.toMatrixᴴ = wholeCompProj S') ∨
          ((∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∀ l ∈ wordLetters, ∀ S : Finset (Bus (Fin rest)),
              (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → (u ∈ S ↔ v ∈ S)) →
              ∃ S' : Finset (Bus (Fin rest)),
                (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → (u ∈ S' ↔ v ∈ S')) ∧
                l.toMatrix * wholeCompProj S * l.toMatrixᴴ = wholeCompProj S')) ∨
          (h.edgeCount = 1 ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
          (h.edgeCount = 1 ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 ≠ v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ (g : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
              localLiftA g ∈ ctx.G → h.H u v ≠ 0 →
              h.H u v • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) v u =
              h.H v u • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) u v)) ∨
          (2 ≤ h.edgeCount ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g) ∧
            (∀ (g : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
              localLiftA g ∈ ctx.G → u ≠ v →
              ∃ z : ℂ, siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) u v =
                z • pauliZ)) ∨
          (h.edgeCount = 2 ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx.G →
              ∀ c : GraphComp h.H h.hermitian, ∃ S : Finset (Bus (Fin rest)),
                S.card = (compSet h.H h.hermitian c).card ∧
                gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ = siteSupport S)) ∨
          (∀ l ∈ wordLetters,
            l.toMatrix * wholeCompProj (orderZeroSet (Fin rest)) * l.toMatrixᴴ =
              wholeCompProj (orderZeroSet (Fin rest)) ∨
            l.toMatrix * wholeCompProj (orderZeroSet (Fin rest)) * l.toMatrixᴴ =
              wholeCompProj (orderOneSet (Fin rest))) ∨
          (3 ≤ h.edgeCount ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ (g : SiteGate (Fin rest)), localLiftA g ∈ ctx.G →
              ∀ (O : QMat) (i j : Bus (Fin rest)), i.1 ≠ j.1 → h.H i j = 0 →
              siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) i j = 0)) ∨
          (h.edgeCount = 1 ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ (g : SiteGate (Fin rest)), localLiftA g ∈ ctx.G →
              ∀ (O : QMat) (i j : Bus (Fin rest)), i.1 ≠ j.1 → h.H i j = 0 →
              siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) i j = 0)) ∨
          (h.edgeCount = 2 ∧
            (∃ u v : Bus (Fin rest), h.H u v ≠ 0 ∧ u.1 ≠ v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ (g : SiteGate (Fin rest)), localLiftA g ∈ ctx.G →
              ∀ (O : QMat) (i j : Bus (Fin rest)), i.1 ≠ j.1 → h.H i j = 0 →
              siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) i j = 0) ∧
            ((∃ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
             (∃ (gA₀ : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
               localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
               ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * gA₀) u v ≠
                 z • pauliZ) ∨
             (∀ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA))) ∨
          (3 ≤ h.edgeCount ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
          (h.edgeCount = 2 ∧
            (∃ u v : Bus (Fin rest), h.H u v ≠ 0 ∧ u.1 ≠ v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
          (3 ≤ h.edgeCount ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g) ∧
            (∀ i j : Bus (Fin rest), h.H i j ≠ 0 →
              ∀ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ≠ w • pauliZ)) ∨
          (h.edgeCount = 2 ∧
            (∃ u v : Bus (Fin rest), h.H u v ≠ 0 ∧ u.1 ≠ v.1) ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g) ∧
            ((∃ gB : SiteGate (Fin rest), LocalLetter.siteB gB ∈ temporalLetters ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
             (∃ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
             (∃ (gA₀ : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
               localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
               ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * gA₀) u v ≠
                 z • pauliZ) ∨
             (∀ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA))) ∨
          (∀ l ∈ wordLetters, match l with
            | .siteA g => IsMonomialSiteGate g
            | .siteB g => IsMonomialSiteGate g) ∨
          (2 ≤ h.edgeCount ∧
            (∀ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA) ∧
            (∀ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G → HasDiagonalMediatorOrbit gB)) ∨
          (3 ≤ h.edgeCount ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g) ∧
            ((∃ gB : SiteGate (Fin rest), LocalLetter.siteB gB ∈ temporalLetters ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
             (∃ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
             (∃ (gA₀ : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
               localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
               ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * gA₀) u v ≠
                 z • pauliZ) ∨
             (∀ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA))) ∨
          (∃ S₀ : Finset (Bus (Fin rest)),
            ctx.T * wholeCompProj (orderZeroSet (Fin rest)) * ctx.Tᴴ = wholeCompProj S₀) ∨
          ((∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            ∀ c : GraphComp h.H h.hermitian, ∃ S : Finset (Bus (Fin rest)),
              ctx.T * wholeCompProj (compSet h.H h.hermitian c) * ctx.Tᴴ = wholeCompProj S) ∨
          (∃ c : Qubit,
            (∀ i j : Bus (Fin rest), h.H i j ≠ 0 → i.1 = c ∧ j.1 = c) ∧
            (∀ w : ℂ, (ctx.LA c)ᴴ * pauliZ * ctx.LA c ≠ w • pauliZ) ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g)) ∨
          rest = 1 ∨
          (rest = 2 ∧ ∃ u v : Bus (Fin rest), h.H u v ≠ 0 ∧ u.1 = v.1) ∨
          Commute ctx.T (outputOrderSign (Prod.fst : Bus (Fin rest) → Qubit)) ∨
          (∀ c : GraphComp h.H h.hermitian, ∃ c' : GraphComp h.H h.hermitian,
            ctx.T * wholeCompProj (compSet h.H h.hermitian c) * ctx.Tᴴ =
              wholeCompProj (compSet h.H h.hermitian c')) ∨
          (∃ (u₀ v₀ : Bus (Fin rest)), h.H u₀ v₀ ≠ 0 ∧
            (∀ i j : Bus (Fin rest), i ≠ j → h.H i j = 0 →
              (∃ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 = w • pauliZ) →
              pauliZ ⊗ₖ Matrix.single j i (1 : ℂ) ∈ MixedWordAliceSpan ctx) ∧
            (∀ i j : Bus (Fin rest), h.H i j ≠ 0 →
              pauliZ ⊗ₖ (h.H u₀ v₀ • Matrix.single j i (1 : ℂ) -
                h.H i j • Matrix.single v₀ u₀ (1 : ℂ)) ∈ MixedWordAliceSpan ctx)) ∨
          (∃ α : Bus (Fin rest) → ℂ,
            orderProj (B := Fin rest) 0 =
              ∑ k : Bus (Fin rest), α k • compressedEffect ctx.ω.matrix ctx.T k)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest0, hrest0, e0, ctx0, word0, temp0, hLayout0, hω0, _, _, _, _, hCirc0, hOut0⟩ :=
    quantum_model_to_context_with_temporal_letters kappa m hBase hShadow hBg
  by_contra hGie
  refine quantum_strict_b2_r3_eq_tilted_regime_finish_not_gie kappa m hBase hShadow hBg ?_ hGie
  intro rest hrest e ctx wordLetters temporalLetters hLayout hω hWmem hTmem hWT hTD hCirc
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  rcases hCtx rest hrest e ctx wordLetters temporalLetters hLayout hω hWmem hTmem hWT hTD hCirc with
    hMonoB | hMonoA | ⟨h, hCase⟩
  · exact Or.inl hMonoB
  · exact Or.inr (Or.inl hMonoA)
  · rcases hCase with
      ⟨hTwo, ⟨c, hAllInC⟩, hR00, hR11, hR01⟩ |
      ⟨hTwo, hAllSame, hR00, hR11, hR01, hNonColl⟩ |
      ⟨hTwo, ⟨c, hAllInC⟩, hR00, hR11, hDual⟩ |
      ⟨hTwo, hAllSame, hR00, hR11, hNonColl, hDual⟩ |
      ⟨hOne, hAllCross, hR00, hR11, hR01, hNonComm, hS0Detect⟩ |
      ⟨hCount3, hAllSame, hReg2, hPureOrD2⟩ |
      ⟨hCount2, hAllSame, hActBob, hAliceCU⟩ |
      ⟨hCount2, hInactBob, hAliceBare⟩ |
      hPrev
    · obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
        ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
      exact (false_of_eq_tilted_zeroOffPhase_edge2_single_order ctx h wordLetters hWmem hWT
        (K * ctx.ω.matrix) f hWeighted hTwo c hAllInC hR00 hR11
        (regime1_implies_zeroOffPhaseA ctx h hR00 hR11 hR01)).elim
    · obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
        ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
      exact (false_of_eq_tilted_zeroOffPhase_edge2_all_sameOrder_of_clock_noncollinear ctx h
        wordLetters hWmem hWT (K * ctx.ω.matrix) f hWeighted hTwo hAllSame hR00 hR11
        (regime1_implies_zeroOffPhaseA ctx h hR00 hR11 hR01) hNonColl).elim
    · have hZeroAll : ∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g :=
        fun g hg => eq_tilted_regime3_zeroOffPhase_of_dual_detects ctx h hR00 hR11 g hg
          (hDual g hg).1 (hDual g hg).2
      obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
        ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
      exact (false_of_eq_tilted_zeroOffPhase_edge2_single_order ctx h wordLetters hWmem hWT
        (K * ctx.ω.matrix) f hWeighted hTwo c hAllInC hR00 hR11 hZeroAll).elim
    · have hZeroAll : ∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g :=
        fun g hg => eq_tilted_regime3_zeroOffPhase_of_dual_detects ctx h hR00 hR11 g hg
          (hDual g hg).1 (hDual g hg).2
      obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
        ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
      exact (false_of_eq_tilted_zeroOffPhase_edge2_all_sameOrder_of_clock_noncollinear ctx h
        wordLetters hWmem hWT (K * ctx.ω.matrix) f hWeighted hTwo hAllSame hR00 hR11
        hZeroAll hNonColl).elim
    · exfalso
      obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
        ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
      have hOutEq :
          partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
            (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix := by
        have hOrd := hLayout.symm.trans hLayout0
        injection hOrd with hRestEq hEEq
        subst hRestEq
        cases eq_of_heq hEEq
        have hT_eq : ctx.T = ctx0.T := hCirc.trans hCirc0.symm
        have hω_eq : ctx.ω = ctx0.ω := hω.trans hω0.symm
        simpa only [hT_eq, hω_eq] using hOut0
      apply not_gie_of_ppt_return m _ hGie
      rw [← hOutEq]
      exact eq_tilted_regime1_edge1_crossOrder_ppt_of_S0_detects ctx h wordLetters hWmem hWT
        (K * ctx.ω.matrix) f hWeighted hOne hAllCross hR00 hR11 hR01 hNonComm hS0Detect
        _ (m.point.mediator.reindex e).positive
    · rcases hPureOrD2 with ⟨gA, hgA, hT⟩ | ⟨gA, gB, hgA, hgB, hDiagB, hT⟩
      · exact (false_of_eq_tilted_regime2_strict_allSame_ge3_pureAlice ctx h hCount3 hAllSame
          hReg2 gA hgA hT).elim
      · exact (false_of_eq_tilted_regime2_strict_allSame_ge3_monomialBob_depth2 ctx h hCount3
          hAllSame hReg2 gA gB hgA hgB hDiagB hT).elim
    · exact (false_of_eq_tilted_ge2_allSame_alice_compUnion_of_activeBob ctx h wordLetters hWmem
        hWT hCount2 hAllSame hActBob hAliceCU).elim
    · exact (false_of_eq_tilted_ge2_alice_bare_of_inactiveBob ctx h wordLetters hWmem hWT
        hCount2 hInactBob hAliceBare).elim
    · exact Or.inr (Or.inr ⟨h, hPrev⟩)

end UnifiedRound8Consumer

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedNonAllZAndRegime2Close
