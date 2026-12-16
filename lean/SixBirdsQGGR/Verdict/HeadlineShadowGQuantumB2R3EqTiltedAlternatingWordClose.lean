import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedOrderProjSpanClose

/-!
# Universal Rank-Bound `edgeCount ≥ 17` / `≥ 5` Closures, Arbitrary-Depth Alternating-Word
`orderProj 0` Closures Across Regimes 2 & 4 (Including First-Ever `ZeroOffPhase`-Free Regime-4
Closure), and Exact `D * localLiftA g` Bob-Weighted Intertwining for `V2.V.ROWS.Q.3.EQ_TILTED`

Route: `ROUTE-B2-R3-EQTILTED-SIGNED-MIXED-WORD-KERNEL-CAPTURE`
Wave:  `WAVE-20261202H-EQTILTED-UNIFORM-ALTERNATING-ORDERPROJ0-CLOSE-NEON`

Strictly additive thin child module (#200) importing frozen Module #199
(`HeadlineShadowGQuantumB2R3EqTiltedOrderProjSpanClose.lean`) ONLY, across arbitrary finite
nonempty bus `B`, both faithful and singular preparations `ω`, ZERO edits to frozen upstream
modules, ZERO extra axioms:

1. **Section 1 — Universal Rank-Bound `compressedEffect` Diagonality & Unconditional Closures:**
   - `strictB2L_compressedEffect_diag_of_rank_lt_edgeCount`: For ANY `W ∈ ctx.G`, `x : Bus B`,
     and `k < h.edgeCount`, any `k`-term outer-product factorization of `compressedEffect ω W x`
     forces `compressedEffect ω W x` to be diagonal (`∀ a ≠ b, E a b = 0`) by rank pigeonhole on
     `k + 1` pairwise disjoint matching edges of `h.H`.
   - `false_of_eq_tilted_edgeCount_ge17`: **UNIVERSAL ALL-4-REGIMES, ALL-ARBITRARY-WORDS,
     ALL-GRAPHS CLOSURE** — for EVERY `ctx`, `h` with `17 ≤ h.edgeCount`, `compressedEffect ω T x`
     admits an exact `16`-term (`Path × Path`) factorization, forcing every terminal population to
     be diagonal and contradicting `r3_terminal_has_nondiagonal_population` with ZERO extra
     hypotheses!
   - `IsUniformMonomialBob` & `localCircuit_factor_uniformBob`: Exact list-induction factorization
     of ANY arbitrary-depth alternating word `innerLetters` (arbitrary non-monomial Alice letters
     interleaved with `IsUniformMonomialBob` Bob letters) as
     `localLiftA gA_tot * localLiftB (UB_tot ⊗ₖ 1)`.
   - `false_of_eq_tilted_edgeCount_ge5_arbAlt_uniformBob`: **ALL-4-REGIMES, ALL-GRAPHS
     `5 ≤ h.edgeCount` CLOSURE** for ALL arbitrary-depth alternating words
     `localLiftB gB_L * localCircuit innerLetters` (monomial `gB_L`, `IsUniformMonomialBob`
     interior Bob, arbitrary non-monomial Alice) via exact `4`-term (`Qubit × Qubit`) factorization!

2. **Section 2 — Arbitrary-Depth Alternating Words `gB_L * innerLetters * gB_R` in Regimes 2 & 4:**
   - `eq_tilted_factored_monomialBob_shifted_off_edge_siteBlock_zero` &
     `eq_tilted_factored_monomialBob_subset_comm_gives_strictB2L_proj`: Generalize Module #199's
     shifted-cut law & `strictB2L` projection extraction to ANY factored whole-space gate
     `W₀ = localLiftA gA_tot * localLiftB gB_R' ∈ ctx.G` (WITHOUT requiring `localLiftA gA_tot ∈ ctx.G`!).
   - `false_of_eq_tilted_P00_or_P11_allSame_ge5_arbAlt_BAB`: **FIRST-EVER `ZeroOffPhase`-FREE
     REGIME-4 (`P00 ∧ P11`) CLOSURE** (and Regime-2 closure!) for `5 ≤ h.edgeCount`, `hAllSame`,
     and ALL arbitrary-depth alternating words `gB_L * innerLetters * gB_R` (even with arbitrary
     site-dependent monomial outer Bob `gB_L, gB_R`), using the rank-4 diagonality theorem on `W₀ᴴ`
     to force `t = 0` unconditionally with ZERO `ZeroOffPhaseOnOrder` on either order!
   - `false_of_eq_tilted_regime2_strict_allSame_ge3_arbAlt_BAB` &
     `false_of_eq_tilted_regime2_strict_edges_in_P_order_ge2_arbAlt_BAB`: Lift Module #199's
     single-Alice `B₂ * A * B₁` closures (`3 ≤ edgeCount` `hAllSame` and `2 ≤ edgeCount` `P`-order
     edges) to **ARBITRARY-DEPTH** alternating words `gB_L * innerLetters * gB_R`!
   - `false_of_eq_tilted_regime4_allSame_ge3_oneOrder_arbAlt_BAB` &
     `false_of_eq_tilted_regime4_edges_in_otherOrder_ge2_oneOrder_arbAlt_BAB`: Lift Module #199's
     Regime-4 one-order closures to arbitrary-depth alternating words `gB_L * innerLetters * gB_R`
     using `ZeroOffPhaseOnOrder` on ONLY ONE order (zero off-edge assumption on the other order!).

3. **Section 3 — Exact `D * localLiftA g` Full-`sliceB` Intertwining & Bob-Weighted Regime-3 Closure:**
   - `orderZeroWeightedDual`: Bob-weighted order-zero cross dual using `sliceA_r3 ctx.ω.matrix MB`.
   - `eq_tilted_D_mul_localLiftA_intertwine`: Universal (ALL 4 REGIMES!) exact `D^k * localLiftA g`
     intertwining law on `sliceA_r3 (swapPathMatrix ctx.ω.matrix) (siteBlock (gᴴ * (OA ⊗ₖ orderProj 0) * g) u v)`.
   - `eq_tilted_orderZeroWeightedDual_comm_clock_pow`: For every `MB` commuting with
     `((ctx.LB 1)^k)ᴴ * (ctx.LB 0)^k`, `orderZeroWeightedDual ctx g u v MB` commutes with
     `((ctx.LA 1)^k)ᴴ * (ctx.LA 0)^k`!
   - `eq_tilted_regime3_UA_not_commute_pauliZ`: Proves unconditionally that `(ctx.LA 0)ᴴ * ctx.LA 1`
     never commutes with `pauliZ` in Regime 3 (`¬P00 ∧ P01`).
   - `eq_tilted_regime3_zeroOffPhase_of_weighted_dual_detects`: Strictly weakens Module #194's
     Regime-3 cross-order dual detection by additionally supplying vanishing of the traceless part
     of `orderZeroWeightedDual ctx g i j ((ctx.LB 1)ᴴ * ctx.LB 0)` when `UB₁` and `UB₂` commute.

4. **Section 4 — Unified Round-13 `11/1000` Consumer (`quantum_strict_b2_r3_eq_tilted_alternating_word_not_gie`):**
   - Strictly shrinks `hCtx` relative to frozen Module #199 with clean new uniform disjuncts.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedAlternatingWordClose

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
open HeadlineShadowGQuantumB2R3EqTiltedNonAllZAndRegime2Close
open HeadlineShadowGQuantumB2R3EqTiltedOrderProjSpanClose
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private trace_mul_partialTraceRight from
  SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open private liftA_mem_swap_iff swap_kernel monomial_columns_of_empty_split small_component_vertices from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private siteSupport siteBlock liftA_heisenberg_tensor_entry three_edges_have_two from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private siteA_monomial_of_two_edges from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private onSite from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll
open private qubit_eq_zero_or_one from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose
open private sharedTemporalOp_entry eq_tilted_annihilator_mem_span_pauliZ from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedLetterListClose
open private compSet_eq_of_mem compSet_edge_mem compSet_mem_self from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedRegimeFinish
open private strictB2L_proj_t_zero_of_trace_lt_edgeCount
  diag_proj_eq_mediatorSupportProj from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedNonAllZAndRegime2Close
open private localLiftB_monomial_conj_wholeCompProj localLiftB_monomial_entry
  trace_localLiftA_mul_monomialB_single trace_localLiftA_mul_monomialB_mul_D_single
  bare_image_of_ordSet_comp_bare_shifted from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedOrderProjSpanClose

private abbrev Bus (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (M : Type) := CMatrix (Whole M) (Whole M)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma kron_one_left_injective {X Y : CMatrix (Bus B) (Bus B)}
    (h : ((1 : QMat) ⊗ₖ X) = ((1 : QMat) ⊗ₖ Y)) : X = Y := by
  ext i j
  simpa [Matrix.kroneckerMap_apply] using congrFun (congrFun h (0, i)) (0, j)

omit [Nonempty B] in
private lemma siteGate_comm_qubit_eq_onSite (M : SiteGate B)
    (hComm : ∀ O : QMat, (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * M =
      M * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) :
    M = onSite (fun x y => M (0, x) (0, y)) := by
  ext ⟨a1, m1⟩ ⟨a2, m2⟩
  have hEntry (r c a' b' : Qubit) :
      ((Matrix.single r c (1 : ℂ) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * M) (a', m1) (b', m2) =
        if a' = r then M (c, m1) (b', m2) else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single m1]
      · by_cases h1 : a' = r
        · subst h1; simp [Matrix.kroneckerMap_apply]
        · simp [Matrix.kroneckerMap_apply, h1, Ne.symm h1]
      · intro m' _ hm'; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hm')]
      · intro hm'; exact (hm' (Finset.mem_univ m1)).elim
    · intro a'' _ ha''; refine Finset.sum_eq_zero fun m' _ => by
        simp [Matrix.kroneckerMap_apply, Ne.symm ha'']
    · intro hc; exact (hc (Finset.mem_univ c)).elim
  have hEntryR (r c a' b' : Qubit) :
      (M * (Matrix.single r c (1 : ℂ) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a', m1) (b', m2) =
        if b' = c then M (a', m1) (r, m2) else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single m2]
      · by_cases h1 : b' = c
        · subst h1; simp [Matrix.kroneckerMap_apply]
        · simp [Matrix.kroneckerMap_apply, h1, Ne.symm h1]
      · intro m' _ hm'; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hm']
      · intro hm'; exact (hm' (Finset.mem_univ m2)).elim
    · intro a'' _ ha''; refine Finset.sum_eq_zero fun m' _ => by
        simp [Matrix.kroneckerMap_apply, Ne.symm ha'']
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  by_cases ha : a1 = a2
  · subst ha
    have hEq := congrFun (congrFun (hComm (Matrix.single a1 0 (1 : ℂ))) (a1, m1)) (0, m2)
    rw [hEntry, hEntryR] at hEq
    simpa [onSite, Matrix.kroneckerMap_apply] using hEq.symm
  · have hEq := congrFun (congrFun (hComm (Matrix.single a1 a1 (1 : ℂ))) (a1, m1)) (a2, m2)
    rw [hEntry, hEntryR] at hEq
    simpa [onSite, Matrix.kroneckerMap_apply, ha, Ne.symm ha] using hEq

/-! ## Section 1: Universal Rank-Bound `compressedEffect` Diagonality & Unconditional `17 ≤ edgeCount` / `5 ≤ edgeCount` Closures -/

section Section1UniversalRankBound

/-- Helper: extracting `m` pairwise disjoint matching edges from `m ≤ h.edgeCount`. -/
private lemma disjoint_edges_of_le_edgeCount
    {ctx : QuantumContext B} (h : EquatorialTiltedMatchingContext ctx)
    (m : ℕ) (hm : m ≤ h.edgeCount) :
    ∃ (u v : Fin m → Bus B),
      (∀ r : Fin m, h.H (u r) (v r) ≠ 0) ∧
      (∀ r s : Fin m, r ≠ s → u r ≠ v s ∧ h.H (u r) (v s) = 0) := by
  let S : Finset (GraphComp h.H h.hermitian) :=
    Finset.univ.filter (fun c => (compSet h.H h.hermitian c).card = 2)
  have hScard : m ≤ S.card := hm
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hScard
  let e : Fin m ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  have hEdge (r : Fin m) :
      ∃ a b : Bus B, a ∈ compSet h.H h.hermitian (e r).1 ∧
        b ∈ compSet h.H h.hermitian (e r).1 ∧ h.H a b ≠ 0 := by
    have hMemS : (e r).1 ∈ S := hTsub (e r).2
    have hCard2 : (compSet h.H h.hermitian (e r).1).card = 2 := (Finset.mem_filter.mp hMemS).2
    rcases small_component_vertices h.H h.hermitian (e r).1 (h.small (e r).1) with
      ⟨i, hi⟩ | ⟨a, b, _, hab, hSet⟩
    · rw [hi, Finset.card_singleton] at hCard2; omega
    · refine ⟨a, b, ?_, ?_, hab⟩ <;> simp [hSet]
  choose u v hu hv hHuv using hEdge
  refine ⟨u, v, hHuv, fun r s hrs => ?_⟩
  have hCompNe : (e r).1 ≠ (e s).1 := fun hEq => hrs (e.injective (Subtype.ext hEq))
  refine ⟨?_, ?_⟩
  · intro hEq
    exact hCompNe (compSet_eq_of_mem h.hermitian (e r).1 (e s).1 (u r) (hu r) (hEq ▸ hv s))
  · by_contra hneH
    have hIn : v s ∈ compSet h.H h.hermitian (e r).1 :=
      compSet_edge_mem h.hermitian (e r).1 (u r) (v s) (hu r) hneH
    exact hCompNe (compSet_eq_of_mem h.hermitian (e r).1 (e s).1 (v s) hIn (hv s))

/-- **UNIVERSAL RANK-BOUND `compressedEffect` DIAGONALITY THEOREM:**
For ANY `W ∈ ctx.G`, ANY bus site `x : Bus B`, and ANY `k < h.edgeCount`, if
`compressedEffect ctx.ω.matrix W x` admits a `k`-term outer-product factorization
`∀ a b, E a b = ∑ i : Fin k, U i a * C i b`, then `compressedEffect ctx.ω.matrix W x` is
identically diagonal (`∀ a ≠ b, compressedEffect ctx.ω.matrix W x a b = 0`)! -/
theorem strictB2L_compressedEffect_diag_of_rank_lt_edgeCount
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (W : Gate (Bus B)) (hW : W ∈ ctx.G) (x : Bus B)
    (k : ℕ) (hk : k < h.edgeCount)
    (U C : Fin k → Bus B → ℂ)
    (hFactor : ∀ a b : Bus B,
      compressedEffect ctx.ω.matrix W x a b = ∑ i : Fin k, U i a * C i b) :
    ∀ a b : Bus B, a ≠ b → compressedEffect ctx.ω.matrix W x a b = 0 := by
  let E : CMatrix (Bus B) (Bus B) := compressedEffect ctx.ω.matrix W x
  have hOrth : ∀ X : CMatrix (Bus B) (Bus B),
      (∀ i : Bus B, X i i = 0) → (h.H * X).trace = 0 → (E * X).trace = 0 := by
    intro X hXd hXH
    exact (ctx.hAnn W hW X ((h.kernel X).mpr ⟨hXd, hXH⟩)).2 x
  have hOffZero : ∀ a b : Bus B, a ≠ b → h.H a b = 0 → E a b = 0 := by
    intro a b hab hH0
    have h0 := hOrth (Matrix.single b a (1 : ℂ))
      (fun i => by
        simp only [Matrix.single_apply]
        by_cases h1 : b = i
        · subst h1; simp [hab]
        · simp [h1])
      (by simpa [Matrix.trace_mul_single] using hH0)
    simpa [Matrix.trace_mul_single] using h0
  obtain ⟨u, v, hHuv, hDisj⟩ := disjoint_edges_of_le_edgeCount h (k + 1) (by omega)
  let r0 : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
  have hEdgeScale (a b : Bus B) (hHab : h.H a b ≠ 0) :
      h.H (u r0) (v r0) * E a b = h.H a b * E (u r0) (v r0) := by
    have hab : a ≠ b := fun eq => hHab (eq ▸ h.diagonal_zero a)
    have huv0 : u r0 ≠ v r0 := fun eq => (hHuv r0) (eq ▸ h.diagonal_zero (u r0))
    let X : CMatrix (Bus B) (Bus B) :=
      h.H (u r0) (v r0) • Matrix.single b a (1 : ℂ) - h.H a b • Matrix.single (v r0) (u r0) (1 : ℂ)
    have h0 := hOrth X
      (fun i => by
        simp only [X, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        have h1 : ¬ (b = i ∧ a = i) := fun ⟨p, q⟩ => hab (q.trans p.symm)
        have h2 : ¬ (v r0 = i ∧ u r0 = i) := fun ⟨p, q⟩ => huv0 (q.trans p.symm)
        simp [h1, h2])
      (by
        simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
          Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul]
        ring)
    simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul] at h0
    exact sub_eq_zero.mp h0
  have hBaseZero : E (u r0) (v r0) = 0 := by
    by_contra hE0
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun r s => E (u r) (v s)
    let Umat : Matrix (Fin (k + 1)) (Fin k) ℂ := fun r i => U i (u r)
    let Cmat : Matrix (Fin k) (Fin (k + 1)) ℂ := fun i s => C i (v s)
    have hMfac : M = Umat * Cmat := by
      ext r s
      simp only [M, Umat, Cmat, Matrix.mul_apply, E]
      exact hFactor (u r) (v s)
    have hMdiag (r s : Fin (k + 1)) (hrs : r ≠ s) : M r s = 0 :=
      hOffZero (u r) (v s) (hDisj r s hrs).1 (hDisj r s hrs).2
    have hMdiagNe (r : Fin (k + 1)) : M r r ≠ 0 := by
      intro hMr0
      have hSc := hEdgeScale (u r) (v r) (hHuv r)
      change h.H (u r0) (v r0) * M r r = h.H (u r) (v r) * E (u r0) (v r0) at hSc
      rw [hMr0, mul_zero] at hSc
      exact mul_ne_zero (hHuv r) hE0 hSc.symm
    have hNotInj : ¬ Function.Injective Cmat.mulVecLin := by
      intro hInj
      have hLe := LinearMap.finrank_le_finrank_of_injective hInj
      simp only [Module.finrank_pi, Fintype.card_fin] at hLe
      omega
    have hKerNe : ∃ w : Fin (k + 1) → ℂ, w ≠ 0 ∧ Cmat.mulVec w = 0 := by
      by_contra hAll
      push_neg at hAll
      apply hNotInj
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw
      by_contra hw0
      exact hAll w hw0 hw
    obtain ⟨w, hwNe, hwC⟩ := hKerNe
    have hwM : M.mulVec w = 0 := by
      rw [hMfac, ← Matrix.mulVec_mulVec, hwC, Matrix.mulVec_zero]
    apply hwNe
    funext r
    have hr := congrFun hwM r
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr
    rw [Finset.sum_eq_single r] at hr
    · exact (mul_eq_zero.mp hr).resolve_left (hMdiagNe r)
    · intro s _ hs; rw [hMdiag r s hs.symm, zero_mul]
    · intro hr'; exact (hr' (Finset.mem_univ r)).elim
  intro a b hab
  by_cases hH0 : h.H a b = 0
  · exact hOffZero a b hab hH0
  · have hSc := hEdgeScale a b hH0
    rw [hBaseZero, mul_zero] at hSc
    exact (mul_eq_zero.mp hSc).resolve_left (hHuv r0)

/-- **UNIVERSAL ALL-4-REGIMES, ALL-ARBITRARY-WORDS, ALL-GRAPHS `17 ≤ h.edgeCount` CLOSURE (`False`!):**
Every strict-B2 equatorial-tilted matching context with `17 ≤ h.edgeCount` is unconditionally
impossible — ZERO assumptions on `wordLetters`, `LA`, `LB`, edge orientation, `ZeroOffPhaseA`,
or `all_Z`! -/
theorem false_of_eq_tilted_edgeCount_ge17
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount17 : 17 ≤ h.edgeCount) :
    False := by
  have hCard16 : Fintype.card (Path × Path) = 16 := by decide
  let e16 : Fin 16 ≃ Path × Path := (Fintype.equivFinOfCardEq hCard16).symm
  have hAllDiag : ∀ (x a b : Bus B), a ≠ b → compressedEffect ctx.ω.matrix ctx.T x a b = 0 := by
    intro x
    let U : Fin 16 → Bus B → ℂ := fun i a =>
      star (ctx.T ((e16 i).2, x) ((e16 i).1, a))
    let C : Fin 16 → Bus B → ℂ := fun i b =>
      ∑ p : Path, ctx.ω.matrix p (e16 i).1 * ctx.T ((e16 i).2, x) (p, b)
    refine strictB2L_compressedEffect_diag_of_rank_lt_edgeCount ctx h ctx.T ctx.hT_mem x 16
      (by omega) U C (fun a b => ?_)
    have hEntry (q p : Path) :
        (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single x x (1 : ℂ)) * ctx.T) (q, a) (p, b) =
          ∑ r : Path, star (ctx.T (r, x) (q, a)) * ctx.T (r, x) (p, b) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hMid (r : Path) (m : Bus B) :
          (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single x x (1 : ℂ))) (q, a) (r, m) =
            if m = x then star (ctx.T (r, x) (q, a)) else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single x]
          · by_cases hm : m = x
            · subst hm; simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
            · simp [Matrix.kroneckerMap_apply, Ne.symm hm, hm]
          · intro m' _ hm'; simp [Matrix.kroneckerMap_apply, Ne.symm hm']
          · intro hx'; exact (hx' (Finset.mem_univ x)).elim
        · intro r' _ hr'
          refine Finset.sum_eq_zero fun m' _ => by
            simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hr']
        · intro hr'; exact (hr' (Finset.mem_univ r)).elim
      simp_rw [hMid]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single x]
      · simp
      · intro m _ hm; simp [hm]
      · intro hx'; exact (hx' (Finset.mem_univ x)).elim
    calc compressedEffect ctx.ω.matrix ctx.T x a b
        = ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
            (∑ r : Path, star (ctx.T (r, x) (q, a)) * ctx.T (r, x) (p, b)) := by
          simp only [compressedEffect, hEntry]
      _ = ∑ q : Path, ∑ r : Path,
            star (ctx.T (r, x) (q, a)) * (∑ p : Path, ctx.ω.matrix p q * ctx.T (r, x) (p, b)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          refine Finset.sum_congr rfl fun p _ => by ring
      _ = ∑ qr : Path × Path,
            star (ctx.T (qr.2, x) (qr.1, a)) * (∑ p : Path, ctx.ω.matrix p qr.1 * ctx.T (qr.2, x) (p, b)) := by
          exact (Fintype.sum_prod_type (fun qr : Path × Path =>
            star (ctx.T (qr.2, x) (qr.1, a)) * (∑ p : Path, ctx.ω.matrix p qr.1 * ctx.T (qr.2, x) (p, b)))).symm
      _ = ∑ i : Fin 16, U i a * C i b := by
          symm
          exact Fintype.sum_equiv e16 _ _ (fun i => rfl)
  obtain ⟨m, i, j, hij, hNe⟩ :=
    r3_terminal_has_nondiagonal_population ctx h.H h.diagonal_zero h.nonzero h.kernel
  exact hNe (hAllDiag m i j hij)

/-- Bus-uniform monomial Bob gate: `gB = U ⊗ P_π` (arbitrary `2 × 2` Bob unitary `U` and arbitrary
bus permutation `π : Bus B ≃ Bus B`). -/
def IsUniformMonomialBob (gB : SiteGate B) : Prop :=
  ∃ (π : Bus B ≃ Bus B) (U : QMat), Uᴴ * U = 1 ∧
    ∀ b' j b i, gB (b', j) (b, i) = if j = π i then U b' b else 0

/-- Helper: pure bus permutation lifted onto `A × Bus`. -/
private def siteBusPerm (π : Bus B ≃ Bus B) : SiteGate B :=
  fun x y => if x.1 = y.1 ∧ x.2 = π y.2 then (1 : ℂ) else 0

omit [Nonempty B] in
private lemma siteBusPerm_unitary (π : Bus B ≃ Bus B) :
    (siteBusPerm π)ᴴ * siteBusPerm π = 1 := by
  ext ⟨a1, m1⟩ ⟨a2, m2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a1]
  · rw [Finset.sum_eq_single (π m1)]
    · by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2
      · subst ha hm; simp [siteBusPerm, Matrix.conjTranspose_apply]
      · subst ha
        have hne : π m1 ≠ π m2 := fun h => hm (π.injective h)
        simp [siteBusPerm, Matrix.conjTranspose_apply, hne, hm]
      · simp [siteBusPerm, Matrix.conjTranspose_apply, ha]
      · simp [siteBusPerm, Matrix.conjTranspose_apply, ha]
    · intro m' _ hm'; simp [siteBusPerm, Matrix.conjTranspose_apply, hm']
    · intro hm'; exact (hm' (Finset.mem_univ (π m1))).elim
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun m' _ => by
      simp [siteBusPerm, Matrix.conjTranspose_apply, ha']
  · intro ha'; exact (ha' (Finset.mem_univ a1)).elim

omit [Nonempty B] in
private lemma localLiftB_uniform_eq_mul
    (gB : SiteGate B) (π : Bus B ≃ Bus B) (U : QMat)
    (hForm : ∀ b' j b i, gB (b', j) (b, i) = if j = π i then U b' b else 0) :
    localLiftB gB =
      localLiftA (siteBusPerm π) * localLiftB (U ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hInner (p : Path) :
      (∑ m : Bus B,
        localLiftA (siteBusPerm π) ((a1, b1), m1) (p, m) *
          localLiftB (U ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) (p, m) ((a2, b2), m2)) =
      localLiftA (siteBusPerm π) ((a1, b1), m1) (p, m2) *
        localLiftB (U ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) (p, m2) ((a2, b2), m2) := by
    rw [Finset.sum_eq_single m2]
    · intro m' _ hm'
      simp [localLiftB, bgLayout, Matrix.kroneckerMap_apply, Matrix.one_apply_ne hm']
    · intro hm'; exact (hm' (Finset.mem_univ m2)).elim
  simp_rw [hInner]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a2]
  · rw [Finset.sum_eq_single b1]
    · by_cases ha : a1 = a2 <;> by_cases hm : m1 = π m2 <;>
        simp [localLiftB, localLiftA, agLayout, bgLayout, siteBusPerm, hForm,
          Matrix.kroneckerMap_apply, ha, hm]
    · intro b' _ hb'
      simp [localLiftA, agLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply_ne (Ne.symm hb')]
    · intro hb'; exact (hb' (Finset.mem_univ b1)).elim
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ => by
      simp [localLiftB, bgLayout, ha']
  · intro ha'; exact (ha' (Finset.mem_univ a2)).elim

omit [Nonempty B] in
private lemma localLiftB_const_comm_localLiftA (U : QMat) (gA : SiteGate B) :
    localLiftB (U ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA gA =
    localLiftA gA * localLiftB (U ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  have hL :
      (∑ p : Path, ∑ m : Bus B,
        localLiftB (U ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) ((a1, b1), m1) (p, m) *
          localLiftA gA (p, m) ((a2, b2), m2)) =
      U b1 b2 * gA (a1, m1) (a2, m2) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a1]
    · rw [Finset.sum_eq_single b2]
      · rw [Finset.sum_eq_single m1]
        · simp [localLiftB, localLiftA, agLayout, bgLayout, Matrix.kroneckerMap_apply]
        · intro m _ hm; simp [localLiftB, bgLayout, Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hm)]
        · intro hm; exact (hm (Finset.mem_univ m1)).elim
      · intro b' _ hb'; refine Finset.sum_eq_zero fun m _ => by simp [localLiftA, agLayout, hb']
      · intro hb'; exact (hb' (Finset.mem_univ b2)).elim
    · intro a' _ ha'; refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun m _ => by
        simp [localLiftB, bgLayout, Ne.symm ha']
    · intro ha'; exact (ha' (Finset.mem_univ a1)).elim
  have hR :
      (∑ p : Path, ∑ m : Bus B,
        localLiftA gA ((a1, b1), m1) (p, m) *
          localLiftB (U ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) (p, m) ((a2, b2), m2)) =
      gA (a1, m1) (a2, m2) * U b1 b2 := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a2]
    · rw [Finset.sum_eq_single b1]
      · rw [Finset.sum_eq_single m2]
        · simp [localLiftB, localLiftA, agLayout, bgLayout, Matrix.kroneckerMap_apply]
        · intro m _ hm; simp [localLiftB, bgLayout, Matrix.kroneckerMap_apply, Matrix.one_apply_ne hm]
        · intro hm; exact (hm (Finset.mem_univ m2)).elim
      · intro b' _ hb'; refine Finset.sum_eq_zero fun m _ => by simp [localLiftA, agLayout, Ne.symm hb']
      · intro hb'; exact (hb' (Finset.mem_univ b1)).elim
    · intro a' _ ha'; refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun m _ => by
        simp [localLiftB, bgLayout, ha']
    · intro ha'; exact (ha' (Finset.mem_univ a2)).elim
  conv_lhs => rw [Matrix.mul_apply, Fintype.sum_prod_type, hL]
  conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type, hR]
  ring

/-- **EXACT ARBITRARY-DEPTH ALTERNATING WORD FACTORIZATION:**
Any list `letters : List (LocalLetter B)` of arbitrary depth whose `.siteA` letters are arbitrary
unitary Alice gates and whose `.siteB` letters satisfy `IsUniformMonomialBob` factors identically as
`localCircuit letters = localLiftA gA_tot * localLiftB (UB_tot ⊗ₖ 1)` with unitary `gA_tot` and
`2 × 2` unitary `UB_tot`! -/
theorem localCircuit_factor_uniformBob
    (ctx : QuantumContext B) (letters : List (LocalLetter B))
    (hMem : ∀ l ∈ letters, l.toMatrix ∈ ctx.G)
    (hUnifB : ∀ gB : SiteGate B, LocalLetter.siteB gB ∈ letters → IsUniformMonomialBob gB) :
    ∃ (gA_tot : SiteGate B) (UB_tot : QMat),
      gA_totᴴ * gA_tot = 1 ∧ UB_totᴴ * UB_tot = 1 ∧
      localCircuit letters =
        localLiftA gA_tot * localLiftB (UB_tot ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
  induction letters with
  | nil =>
    refine ⟨1, 1, by simp, by simp, ?_⟩
    have h1 : (1 : QMat) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) = 1 := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha, hm]
    simp [localCircuit, h1, HeadlineShadowGQFTExclusion.localLiftA_one,
      HeadlineShadowGQFTExclusion.localLiftB_one]
  | cons l rest ih =>
    have hMemRest : ∀ x ∈ rest, x.toMatrix ∈ ctx.G := fun x hx => hMem x (List.mem_cons_of_mem l hx)
    have hUnifRest : ∀ gB, LocalLetter.siteB gB ∈ rest → IsUniformMonomialBob gB :=
      fun gB hgB => hUnifB gB (List.mem_cons_of_mem l hgB)
    obtain ⟨gA_r, UB_r, hgA_rU, hUB_rU, hRec⟩ := ih hMemRest hUnifRest
    cases l with
    | siteA gA =>
      have hgAU : gAᴴ * gA = 1 :=
        localLiftA_unitary_left gA (ctx.hG_unit _ (hMem (.siteA gA) (List.mem_cons_self ..))).1
      refine ⟨gA_r * gA, UB_r, ?_, hUB_rU, ?_⟩
      · calc (gA_r * gA)ᴴ * (gA_r * gA)
            = gAᴴ * ((gA_rᴴ * gA_r) * gA) := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hgA_rU, Matrix.one_mul, hgAU]
      · simp only [localCircuit, LocalLetter.toMatrix, hRec]
        calc localLiftA gA_r * localLiftB (UB_r ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA gA
            = localLiftA gA_r * (localLiftB (UB_r ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA gA) := by
              simp only [Matrix.mul_assoc]
          _ = localLiftA gA_r * (localLiftA gA * localLiftB (UB_r ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) := by
              rw [localLiftB_const_comm_localLiftA]
          _ = localLiftA (gA_r * gA) * localLiftB (UB_r ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
              rw [← Matrix.mul_assoc, HeadlineShadowGQFTExclusion.localLiftA_mul]
    | siteB gB =>
      obtain ⟨π, U, hUU, hForm⟩ := hUnifB gB (List.mem_cons_self ..)
      have hPermU : (siteBusPerm π)ᴴ * siteBusPerm π = 1 := siteBusPerm_unitary π
      refine ⟨gA_r * siteBusPerm π, UB_r * U, ?_, ?_, ?_⟩
      · calc (gA_r * siteBusPerm π)ᴴ * (gA_r * siteBusPerm π)
            = (siteBusPerm π)ᴴ * ((gA_rᴴ * gA_r) * siteBusPerm π) := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hgA_rU, Matrix.one_mul, hPermU]
      · calc (UB_r * U)ᴴ * (UB_r * U)
            = Uᴴ * ((UB_rᴴ * UB_r) * U) := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hUB_rU, Matrix.one_mul, hUU]
      · simp only [localCircuit, LocalLetter.toMatrix, hRec]
        rw [localLiftB_uniform_eq_mul gB π U hForm]
        have hKronMul :
            (UB_r ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (U ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
              (UB_r * U) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
        calc localLiftA gA_r * localLiftB (UB_r ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
              (localLiftA (siteBusPerm π) * localLiftB (U ⊗ₖ (1 : CMatrix (Bus B) (Bus B))))
            = localLiftA gA_r * (localLiftB (UB_r ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA (siteBusPerm π)) *
              localLiftB (U ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by simp only [Matrix.mul_assoc]
          _ = localLiftA gA_r * (localLiftA (siteBusPerm π) * localLiftB (UB_r ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) *
              localLiftB (U ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
              rw [localLiftB_const_comm_localLiftA]
          _ = (localLiftA gA_r * localLiftA (siteBusPerm π)) *
              (localLiftB (UB_r ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftB (U ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) := by
              simp only [Matrix.mul_assoc]
          _ = localLiftA (gA_r * siteBusPerm π) * localLiftB ((UB_r * U) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
              rw [HeadlineShadowGQFTExclusion.localLiftA_mul,
                HeadlineShadowGQFTExclusion.localLiftB_mul, hKronMul]

/-- Helper: `compressedEffect` of `W = localLiftB gB_L * localLiftA gA_tot * localLiftB (UB_tot ⊗ₖ 1)`
admits an exact `4`-term (`Qubit × Qubit`) outer-product factorization! -/
private lemma compressedEffect_factor4_of_monomialB_left_factored
    (ctx : QuantumContext B)
    (gA_tot gB_L : SiteGate B) (UB_tot : QMat) (hUB : UB_totᴴ * UB_tot = 1)
    (π : Bus B ≃ Bus B) (U_L : Bus B → QMat)
    (hUL : ∀ i, (U_L i)ᴴ * U_L i = 1)
    (hFormL : ∀ b' j b i, gB_L (b', j) (b, i) = if j = π i then U_L i b' b else 0)
    (W : Gate (Bus B))
    (hW : W = localLiftB gB_L * (localLiftA gA_tot * localLiftB (UB_tot ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))))
    (x : Bus B) :
    ∃ (U C : Fin 4 → Bus B → ℂ),
      ∀ a b : Bus B, compressedEffect ctx.ω.matrix W x a b = ∑ i : Fin 4, U i a * C i b := by
  have hCard4 : Fintype.card (Qubit × Qubit) = 4 := by simp [Qubit, Fintype.card_prod]
  let e4 : Fin 4 ≃ Qubit × Qubit := (Fintype.equivFinOfCardEq hCard4).symm
  let x' : Bus B := π.symm x
  -- Step 1: `gB_Lᴴ * (1 ⊗ E_{xx}) * gB_L = 1 ⊗ E_{x'x'}`!
  have hStepB :
      (localLiftB gB_L)ᴴ * ((1 : Matter) ⊗ₖ Matrix.single x x (1 : ℂ)) * localLiftB gB_L =
        (1 : Matter) ⊗ₖ Matrix.single x' x' (1 : ℂ) := by
    have hULR (i : Bus B) : U_L i * (U_L i)ᴴ = 1 := mul_eq_one_comm.mp (hUL i)
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hMid (p : Path) (m : Bus B) :
        ((localLiftB gB_L)ᴴ * ((1 : Matter) ⊗ₖ Matrix.single x x (1 : ℂ))) ((a1, b1), m1) (p, m) =
          if p.1 = a1 ∧ m = x ∧ m1 = x' then star (U_L x' p.2 b1) else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single x]
        · by_cases h1 : p.1 = a1 <;> by_cases h2 : m = x <;> by_cases h3 : m1 = x'
          · subst h3
            rw [h2]
            simp [Matrix.conjTranspose_apply, localLiftB_monomial_entry gB_L π U_L hFormL,
              Matrix.kroneckerMap_apply, h1, x']
          · rw [h2]
            have hne : x ≠ π m1 := fun hEq => h3 (((Equiv.symm_apply_eq π).mpr hEq).symm)
            simp [Matrix.conjTranspose_apply, localLiftB_monomial_entry gB_L π U_L hFormL,
              Matrix.kroneckerMap_apply, h1, h3, hne]
          · simp [Matrix.kroneckerMap_apply, Ne.symm h2, h2]
          · simp [Matrix.kroneckerMap_apply, Ne.symm h2, h2]
          · simp [Matrix.conjTranspose_apply, localLiftB_monomial_entry gB_L π U_L hFormL,
              Matrix.kroneckerMap_apply, h1]
          · simp [Matrix.conjTranspose_apply, localLiftB_monomial_entry gB_L π U_L hFormL,
              Matrix.kroneckerMap_apply, h1]
          · simp [Matrix.kroneckerMap_apply, Ne.symm h2, h2]
          · simp [Matrix.kroneckerMap_apply, Ne.symm h2, h2]
        · intro m' _ hm'; simp [Matrix.kroneckerMap_apply, Ne.symm hm']
        · intro hx'; exact (hx' (Finset.mem_univ x)).elim
      · intro p' _ hp'; refine Finset.sum_eq_zero fun m' _ => by
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp']
      · intro hp'; exact (hp' (Finset.mem_univ p)).elim
    simp_rw [hMid]
    conv_lhs => rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a1]
    · have hInner (b' : Qubit) :
          (∑ m : Bus B,
            (if a1 = a1 ∧ m = x ∧ m1 = x' then star (U_L x' b' b1) else 0) *
              localLiftB gB_L ((a1, b'), m) ((a2, b2), m2)) =
          if a1 = a2 ∧ m1 = x' ∧ m2 = x' then star (U_L x' b' b1) * U_L x' b' b2 else 0 := by
        rw [Finset.sum_eq_single x]
        · by_cases ha : a1 = a2 <;> by_cases h1 : m1 = x' <;> by_cases h2 : m2 = x'
          · subst ha h1 h2
            simp [localLiftB_monomial_entry gB_L π U_L hFormL, x']
          · have hne : x ≠ π m2 := fun hEq => h2 (((Equiv.symm_apply_eq π).mpr hEq).symm)
            simp [localLiftB_monomial_entry gB_L π U_L hFormL, ha, h1, h2, hne]
          · simp [ha, h1, h2]
          · simp [ha, h1, h2]
          · simp [localLiftB_monomial_entry gB_L π U_L hFormL, ha, h1, h2]
          · simp [localLiftB_monomial_entry gB_L π U_L hFormL, ha, h1, h2]
          · simp [ha, h1, h2]
          · simp [ha, h1, h2]
        · intro m _ hm; simp [hm]
        · intro hx'; exact (hx' (Finset.mem_univ x)).elim
      refine (Finset.sum_congr rfl fun b' _ => hInner b').trans ?_
      by_cases ha : a1 = a2 <;> by_cases h1 : m1 = x' <;> by_cases h2 : m2 = x'
      · subst ha h1 h2
        have hEq := congrFun (congrFun (hUL x') b1) b2
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hEq
        simp only [↓reduceIte, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq,
          true_and, Matrix.single_apply, mul_one]
        exact hEq
      · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha, h1, h2, Ne.symm h2]
      · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha, h1, h2, Ne.symm h1]
      · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha, h1, h2, Ne.symm h1, Ne.symm h2]
      · simp [Matrix.kroneckerMap_apply, ha, h1, h2]
      · simp [Matrix.kroneckerMap_apply, Matrix.single_apply, ha, h1, h2]
      · simp [Matrix.kroneckerMap_apply, Matrix.single_apply, ha, h1, h2]
      · simp [Matrix.kroneckerMap_apply, Matrix.single_apply, ha, h1, h2]
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun m _ => by simp [ha']
    · intro ha'; exact (ha' (Finset.mem_univ a1)).elim
  -- Step 2: `UB_tot ⊗ 1` commutes with `localLiftA` and cancels itself on `I_B`!
  have hStepW :
      Wᴴ * ((1 : Matter) ⊗ₖ Matrix.single x x (1 : ℂ)) * W =
        localLiftA (gA_totᴴ * ((1 : QMat) ⊗ₖ Matrix.single x' x' (1 : ℂ)) * gA_tot) := by
    have hLiftSingle : ((1 : Matter) ⊗ₖ Matrix.single x' x' (1 : ℂ)) =
        localLiftA ((1 : QMat) ⊗ₖ Matrix.single x' x' (1 : ℂ)) := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      by_cases hb : b1 = b2 <;> by_cases ha : a1 = a2 <;> by_cases hm : m1 = x' <;> by_cases hn : m2 = x' <;>
        simp [localLiftA, agLayout, Matrix.kroneckerMap_apply, ha, hb, hm, hn]
    have hUBCancel :
        (localLiftB (UB_tot ⊗ₖ (1 : CMatrix (Bus B) (Bus B))))ᴴ *
          localLiftB (UB_tot ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = 1 := by
      rw [HeadlineShadowGQFTExclusion.localLiftB_conjTranspose,
        HeadlineShadowGQFTExclusion.localLiftB_mul]
      have h1 : (UB_tot ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))ᴴ * (UB_tot ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = 1 := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
          hUB, Matrix.one_mul]
        ext ⟨b1, m1⟩ ⟨b2, m2⟩
        by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;>
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hb, hm]
      rw [h1, HeadlineShadowGQFTExclusion.localLiftB_one]
    let LBc : Gate (Bus B) := localLiftB (UB_tot ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))
    let LA : Gate (Bus B) := localLiftA gA_tot
    let P : Gate (Bus B) := localLiftA ((1 : QMat) ⊗ₖ Matrix.single x' x' (1 : ℂ))
    calc Wᴴ * ((1 : Matter) ⊗ₖ Matrix.single x x (1 : ℂ)) * W
        = LBcᴴ * LAᴴ * ((localLiftB gB_L)ᴴ * ((1 : Matter) ⊗ₖ Matrix.single x x (1 : ℂ)) * localLiftB gB_L) *
            LA * LBc := by simp only [hW, LBc, LA, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = LBcᴴ * (LAᴴ * P * LA) * LBc := by rw [hStepB, hLiftSingle]; simp only [P, Matrix.mul_assoc]
      _ = LBcᴴ * (localLiftA (gA_totᴴ * ((1 : QMat) ⊗ₖ Matrix.single x' x' (1 : ℂ)) * gA_tot) * LBc) := by
          simp only [LA, P, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
            HeadlineShadowGQFTExclusion.localLiftA_mul, Matrix.mul_assoc]
      _ = LBcᴴ * (LBc * localLiftA (gA_totᴴ * ((1 : QMat) ⊗ₖ Matrix.single x' x' (1 : ℂ)) * gA_tot)) := by
          rw [localLiftB_const_comm_localLiftA]
      _ = localLiftA (gA_totᴴ * ((1 : QMat) ⊗ₖ Matrix.single x' x' (1 : ℂ)) * gA_tot) := by
          rw [← Matrix.mul_assoc, hUBCancel, Matrix.one_mul]
  -- Step 3: Exact 4-term outer-product expansion!
  let U4 : Fin 4 → Bus B → ℂ := fun i a => star (gA_tot ((e4 i).2, x') ((e4 i).1, a))
  let C4 : Fin 4 → Bus B → ℂ := fun i b =>
    ∑ pA : Qubit, ∑ pB : Qubit, ctx.ω.matrix (pA, pB) ((e4 i).1, pB) * gA_tot ((e4 i).2, x') (pA, b)
  refine ⟨U4, C4, fun a b => ?_⟩
  have hEntry (qA qB pA pB : Qubit) :
      (localLiftA (gA_totᴴ * ((1 : QMat) ⊗ₖ Matrix.single x' x' (1 : ℂ)) * gA_tot))
        ((qA, qB), a) ((pA, pB), b) =
      if qB = pB then ∑ rA : Qubit, star (gA_tot (rA, x') (qA, a)) * gA_tot (rA, x') (pA, b) else 0 := by
    by_cases hB : qB = pB
    · subst hB
      simp only [localLiftA, agLayout, Matrix.submatrix_apply, Equiv.coe_fn_mk,
        Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, one_mul]
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hMid (rA : Qubit) (m : Bus B) :
          (gA_totᴴ * ((1 : QMat) ⊗ₖ Matrix.single x' x' (1 : ℂ))) (qA, a) (rA, m) =
            if m = x' then star (gA_tot (rA, x') (qA, a)) else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single rA]
        · rw [Finset.sum_eq_single x']
          · by_cases hm : m = x'
            · subst hm; simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
            · simp [Matrix.kroneckerMap_apply, Ne.symm hm, hm]
          · intro m' _ hm'; simp [Matrix.kroneckerMap_apply, Ne.symm hm']
          · intro hx'; exact (hx' (Finset.mem_univ x')).elim
        · intro r' _ hr'; refine Finset.sum_eq_zero fun m' _ => by
            simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hr']
        · intro hr'; exact (hr' (Finset.mem_univ rA)).elim
      simp_rw [hMid]
      refine Finset.sum_congr rfl fun rA _ => ?_
      rw [Finset.sum_eq_single x']
      · simp
      · intro m _ hm; simp [hm]
      · intro hx'; exact (hx' (Finset.mem_univ x')).elim
    · simp [localLiftA, agLayout, hB]
  calc compressedEffect ctx.ω.matrix W x a b
      = ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
          (localLiftA (gA_totᴴ * ((1 : QMat) ⊗ₖ Matrix.single x' x' (1 : ℂ)) * gA_tot)) (q, a) (p, b) := by
        simp only [compressedEffect, hStepW]
    _ = ∑ pA : Qubit, ∑ pB : Qubit, ∑ qA : Qubit, ∑ qB : Qubit, ctx.ω.matrix (pA, pB) (qA, qB) *
          (if qB = pB then ∑ rA : Qubit, star (gA_tot (rA, x') (qA, a)) * gA_tot (rA, x') (pA, b) else 0) := by
        simp only [Fintype.sum_prod_type, hEntry]
    _ = ∑ pA : Qubit, ∑ pB : Qubit, ∑ qA : Qubit,
          ctx.ω.matrix (pA, pB) (qA, pB) *
            (∑ rA : Qubit, star (gA_tot (rA, x') (qA, a)) * gA_tot (rA, x') (pA, b)) := by
        refine Finset.sum_congr rfl fun pA _ => Finset.sum_congr rfl fun pB _ =>
          Finset.sum_congr rfl fun qA _ => ?_
        rw [Finset.sum_eq_single pB]
        · simp
        · intro qB _ hqB; simp [hqB]
        · intro hpB; exact (hpB (Finset.mem_univ pB)).elim
    _ = ∑ qA : Qubit, ∑ rA : Qubit,
          star (gA_tot (rA, x') (qA, a)) *
            (∑ pA : Qubit, ∑ pB : Qubit, ctx.ω.matrix (pA, pB) (qA, pB) * gA_tot (rA, x') (pA, b)) := by
        conv_lhs =>
          arg 2; ext pA; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun qA _ => ?_
        simp_rw [Finset.mul_sum]
        conv_lhs =>
          arg 2; ext pA; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun rA _ => ?_
        refine Finset.sum_congr rfl fun pA _ => ?_
        refine Finset.sum_congr rfl fun pB _ => by ring
    _ = ∑ qr : Qubit × Qubit,
          star (gA_tot (qr.2, x') (qr.1, a)) *
            (∑ pA : Qubit, ∑ pB : Qubit, ctx.ω.matrix (pA, pB) (qr.1, pB) * gA_tot (qr.2, x') (pA, b)) := by
        exact (Fintype.sum_prod_type (fun qr : Qubit × Qubit =>
          star (gA_tot (qr.2, x') (qr.1, a)) *
            (∑ pA : Qubit, ∑ pB : Qubit, ctx.ω.matrix (pA, pB) (qr.1, pB) * gA_tot (qr.2, x') (pA, b)))).symm
    _ = ∑ i : Fin 4, U4 i a * C4 i b := by
        symm
        exact Fintype.sum_equiv e4 _ _ (fun i => rfl)

/-- **ALL-4-REGIMES, ALL-GRAPHS `5 ≤ h.edgeCount` ARBITRARY-DEPTH ALTERNATING WORD CLOSURE (`False`!):**
For ANY `5 ≤ h.edgeCount` — across ALL 4 clock regimes (R1, R2, R3, R4) and ALL edge graphs `h.H`
(same-order, cross-order, or mixed!) — EVERY arbitrary-depth alternating word
`ctx.T = localLiftB gB_L * localCircuit innerLetters` (arbitrary site-dependent monomial outer `gB_L`,
arbitrary non-monomial Alice letters, and `IsUniformMonomialBob` interior Bob letters) closes
unconditionally to `False`! -/
theorem false_of_eq_tilted_edgeCount_ge5_arbAlt_uniformBob
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount5 : 5 ≤ h.edgeCount)
    (gB_L : SiteGate B) (hgBL : localLiftB gB_L ∈ ctx.G) (hDiagL : HasDiagonalMediatorOrbit gB_L)
    (innerLetters : List (LocalLetter B))
    (hInnerMem : ∀ l ∈ innerLetters, l.toMatrix ∈ ctx.G)
    (hInnerUnifB : ∀ gB : SiteGate B, LocalLetter.siteB gB ∈ innerLetters → IsUniformMonomialBob gB)
    (hT : ctx.T = localLiftB gB_L * localCircuit innerLetters) :
    False := by
  have hCount2' : 2 ≤ ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
      (fun x => (compSet h.H h.hermitian x).card = 2)).card := by
    change 2 ≤ h.edgeCount; omega
  obtain ⟨i1, j1, i2, j2, he1, he2, hDiff⟩ := three_edges_have_two h.H h.hermitian hCount2'
  have hKswap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ k, X k k = 0) ∧ (h.H * X).trace = 0 :=
    fun X => (swap_kernel ctx X).trans (h.kernel X)
  have hgBL_swap : localLiftA gB_L ∈ ctx.swap.G := (liftA_mem_swap_iff ctx gB_L).mpr hgBL
  have hgBLU : gB_Lᴴ * gB_L = 1 := localLiftA_unitary_left gB_L (ctx.swap.hG_unit _ hgBL_swap).1
  obtain ⟨πL, UL, hUL, hFormL⟩ := monomial_columns_of_empty_split gB_L hgBLU
    (siteA_monomial_of_two_edges ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero hKswap
      i1 j1 i2 j2 he1 he2 hDiff gB_L hgBL_swap hDiagL)
  obtain ⟨gA_tot, UB_tot, _, hUBU, hFac⟩ :=
    localCircuit_factor_uniformBob ctx innerLetters hInnerMem hInnerUnifB
  have hTf : ctx.T = localLiftB gB_L * (localLiftA gA_tot * localLiftB (UB_tot ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) := by
    rw [hT, hFac]
  have hAllDiag : ∀ (x a b : Bus B), a ≠ b → compressedEffect ctx.ω.matrix ctx.T x a b = 0 := by
    intro x
    obtain ⟨U4, C4, hFac4⟩ :=
      compressedEffect_factor4_of_monomialB_left_factored ctx gA_tot gB_L UB_tot hUBU πL UL hUL hFormL
        ctx.T hTf x
    exact strictB2L_compressedEffect_diag_of_rank_lt_edgeCount ctx h ctx.T ctx.hT_mem x 4
      (by omega) U4 C4 hFac4
  obtain ⟨m, i, j, hij, hNe⟩ :=
    r3_terminal_has_nondiagonal_population ctx h.H h.diagonal_zero h.nonzero h.kernel
  exact hNe (hAllDiag m i j hij)

end Section1UniversalRankBound

/-! ## Section 2: Arbitrary-Depth Alternating Words `gB_L * innerLetters * gB_R` in Regimes 2 & 4 -/

section Section2FactoredAlternatingWords

/-- **FACTORED MONOMIAL-BOB SHIFTED CUT-ZERO LAW (WITHOUT `localLiftA gA_tot ∈ ctx.G`!):**
For ANY unitary `gA_tot` and ANY monomial `(π, U)` Bob gate `gB_R'` whose PRODUCT
`W₀ := localLiftA gA_tot * localLiftB gB_R'` lies in `ctx.G`, evaluating `hAnn` on `W₀` and
`W₀ * D` at `X = E_{π⁻¹ u, π⁻¹ v}` forces `siteBlock (gA_totᴴ * (O ⊗ₖ 1) * gA_tot) u v = 0`
whenever `π⁻¹ u ≠ π⁻¹ v`, `h.H (π⁻¹ u) (π⁻¹ v) = 0`, and `¬P_{(π⁻¹ u).1, (π⁻¹ v).1}`! -/
theorem eq_tilted_factored_monomialBob_shifted_off_edge_siteBlock_zero
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (gA_tot gB_R' : SiteGate B)
    (hW0mem : localLiftA gA_tot * localLiftB gB_R' ∈ ctx.G)
    (π : Bus B ≃ Bus B) (U : Bus B → QMat)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hForm : ∀ b' j b i, gB_R' (b', j) (b, i) = if j = π i then U i b' b else 0)
    (O : QMat) (u v : Bus B)
    (hne : π.symm u ≠ π.symm v)
    (hOff : h.H (π.symm u) (π.symm v) = 0)
    (hNotZ : ∀ w : ℂ, (ctx.LA (π.symm u).1)ᴴ * pauliZ * ctx.LA (π.symm v).1 ≠ w • pauliZ) :
    siteBlock (gA_totᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA_tot) u v = 0 := by
  let u' := π.symm u
  let v' := π.symm v
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single v' u' (1 : ℂ)) := by
    rw [h.kernel]
    refine ⟨fun k => ?_, ?_⟩
    · simp only [Matrix.single_apply]
      by_cases h1 : v' = k
      · subst h1; simp [u', v', hne]
      · simp [h1]
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single u']
      · rw [Finset.sum_eq_single v']
        · simp [u', v', hOff]
        · intro k _ hk; simp [Ne.symm hk]
        · intro hk; exact (hk (Finset.mem_univ v')).elim
      · intro k _ hk; refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hk]
      · intro hk; exact (hk (Finset.mem_univ u')).elim
  have hW2mem : localLiftA gA_tot * localLiftB gB_R' * sharedTemporalOp ctx.LA ctx.LB ∈ ctx.G :=
    ctx.hG_mul _ hW0mem _ ctx.hD_mem
  have hLBuL : (ctx.LB u'.1)ᴴ * ctx.LB u'.1 = 1 := (ctx.hLB_unit u'.1).1
  have hLBvL : (ctx.LB v'.1)ᴴ * ctx.LB v'.1 = 1 := (ctx.hLB_unit v'.1).1
  have hOrth1 : ∀ Y ∈ sliceSubspaceA_r3 ctx.ω.matrix,
      (siteBlock (gA_totᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA_tot) u v * Y).trace = 0 := by
    rintro Y ⟨OB', rfl⟩
    let OB : QMat := U u' * OB' * (U v')ᴴ
    have hOB : (U u')ᴴ * OB * U v' = OB' := by
      simp only [OB, ← Matrix.mul_assoc, hU u', Matrix.one_mul]
      rw [Matrix.mul_assoc, hU v', Matrix.mul_one]
    have hAnn1 := (ctx.hAnn _ hW0mem _ hKer).1
    have hTr0 : ((O ⊗ₖ OB) * partialTraceRight
        ((localLiftA gA_tot * localLiftB gB_R') *
          (ctx.ω.matrix ⊗ₖ Matrix.single v' u' (1 : ℂ)) *
          (localLiftA gA_tot * localLiftB gB_R')ᴴ)).trace = 0 := by
      rw [hAnn1, Matrix.mul_zero, Matrix.trace_zero]
    rw [trace_localLiftA_mul_monomialB_single ctx gA_tot gB_R' π U hForm u' v' O OB,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, hOB] at hTr0
    exact hTr0
  obtain ⟨z, hz⟩ := eq_tilted_annihilator_mem_span_pauliZ ctx h _ hOrth1
  have hOrth2 : ∀ Y ∈ sliceSubspaceA_r3 ctx.ω.matrix,
      (((ctx.LA u'.1)ᴴ *
        siteBlock (gA_totᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA_tot) u v *
        ctx.LA v'.1) * Y).trace = 0 := by
    rintro Y ⟨OB', rfl⟩
    let OB : QMat := U u' * ctx.LB u'.1 * OB' * (ctx.LB v'.1)ᴴ * (U v')ᴴ
    have hOB : (ctx.LB u'.1)ᴴ * (U u')ᴴ * OB * U v' * ctx.LB v'.1 = OB' := by
      calc (ctx.LB u'.1)ᴴ * (U u')ᴴ * (U u' * ctx.LB u'.1 * OB' * (ctx.LB v'.1)ᴴ * (U v')ᴴ) *
            U v' * ctx.LB v'.1
          = ((ctx.LB u'.1)ᴴ * ((U u')ᴴ * U u') * ctx.LB u'.1) * OB' *
            ((ctx.LB v'.1)ᴴ * ((U v')ᴴ * U v') * ctx.LB v'.1) := by simp only [Matrix.mul_assoc]
        _ = ((ctx.LB u'.1)ᴴ * ctx.LB u'.1) * OB' * ((ctx.LB v'.1)ᴴ * ctx.LB v'.1) := by
            rw [hU u', hU v', Matrix.mul_one, Matrix.mul_one]
        _ = OB' := by rw [hLBuL, hLBvL, Matrix.one_mul, Matrix.mul_one]
    have hAnn2 := (ctx.hAnn _ hW2mem _ hKer).1
    have hTr0 : ((O ⊗ₖ OB) * partialTraceRight
        ((localLiftA gA_tot * localLiftB gB_R' * sharedTemporalOp ctx.LA ctx.LB) *
          (ctx.ω.matrix ⊗ₖ Matrix.single v' u' (1 : ℂ)) *
          (localLiftA gA_tot * localLiftB gB_R' * sharedTemporalOp ctx.LA ctx.LB)ᴴ)).trace = 0 := by
      rw [hAnn2, Matrix.mul_zero, Matrix.trace_zero]
    rw [trace_localLiftA_mul_monomialB_mul_D_single ctx gA_tot gB_R' π U hForm u' v' O OB,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, hOB] at hTr0
    exact hTr0
  obtain ⟨w, hw⟩ := eq_tilted_annihilator_mem_span_pauliZ ctx h _ hOrth2
  rw [hz, Matrix.mul_smul, Matrix.smul_mul] at hw
  by_cases hz0 : z = 0
  · rw [hz0, zero_smul] at hz; exact hz
  · exfalso
    have hEq : (ctx.LA u'.1)ᴴ * pauliZ * ctx.LA v'.1 = (z⁻¹ * w) • pauliZ := by
      calc (ctx.LA u'.1)ᴴ * pauliZ * ctx.LA v'.1
          = z⁻¹ • (z • ((ctx.LA u'.1)ᴴ * pauliZ * ctx.LA v'.1)) := by
            rw [smul_smul, inv_mul_cancel₀ hz0, one_smul]
        _ = z⁻¹ • (w • pauliZ) := by rw [hw]
        _ = (z⁻¹ * w) • pauliZ := by rw [smul_smul]
    exact hNotZ (z⁻¹ * w) hEq

/-- **FACTORED `strictB2L` PROJECTION EXTRACTION (USING ONLY `W₀ = localLiftA gA_tot * localLiftB gB_R' ∈ ctx.G`!):**
Given ANY unitary `gA_tot` and ANY monomial `(π, U)` `gB_R'` with `W₀ ∈ ctx.G`, if `gA_tot` is
cut-zero across `S.image π`, then `gA_tot * siteSupport (S.image π) * gA_totᴴ = onSite Q` where
`Q = diag(d) + t • H` is a Hermitian projection in `D_M ⊕ ℝ H` with `Q.trace = S.card` AND
`Q = ∑ x ∈ S, compressedEffect ctx.ω.matrix W₀ᴴ x`! -/
theorem eq_tilted_factored_monomialBob_subset_comm_gives_strictB2L_proj
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (gA_tot gB_R' : SiteGate B) (hgAU : gA_totᴴ * gA_tot = 1)
    (hW0mem : localLiftA gA_tot * localLiftB gB_R' ∈ ctx.G)
    (π : Bus B ≃ Bus B) (U : Bus B → QMat)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hForm : ∀ b' j b i, gB_R' (b', j) (b, i) = if j = π i then U i b' b else 0)
    (S : Finset (Bus B))
    (hCut : ∀ (O : QMat) (m1 m2 : Bus B),
      (m1 ∈ S.image π ∧ m2 ∉ S.image π ∨ m1 ∉ S.image π ∧ m2 ∈ S.image π) →
      siteBlock (gA_totᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA_tot) m1 m2 = 0) :
    ∃ (Q : CMatrix (Bus B) (Bus B)) (d : Bus B → ℝ) (t : ℝ),
      Q.IsHermitian ∧ Q * Q = Q ∧ Q.trace = (S.card : ℂ) ∧
      gA_tot * siteSupport (S.image π) * gA_totᴴ = onSite Q ∧
      Q = Matrix.diagonal (fun x => (d x : ℂ)) + (t : ℂ) • h.H ∧
      Q = ∑ x ∈ S, compressedEffect ctx.ω.matrix (localLiftA gA_tot * localLiftB gB_R')ᴴ x := by
  have hgAR : gA_tot * gA_totᴴ = 1 := mul_eq_one_comm.mp hgAU
  let S' : Finset (Bus B) := S.image π
  have hSup (x y : Qubit × Bus B) :
      siteSupport S' x y = if x.1 = y.1 ∧ x.2 = y.2 ∧ x.2 ∈ S' then (1 : ℂ) else 0 := by
    rcases x with ⟨ax, mx⟩; rcases y with ⟨ay, my⟩
    simp only [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.diagonal_apply]
    by_cases ha : ax = ay <;> by_cases hm : mx = my <;> by_cases hs : mx ∈ S' <;> simp [ha, hm, hs]
  have hCommP (O : QMat) :
      (gA_totᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA_tot) * siteSupport S' =
      siteSupport S' * (gA_totᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA_tot) := by
    ext ⟨a1, m1⟩ ⟨a2, m2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hL :
        (∑ a : Qubit, ∑ m : Bus B,
          (gA_totᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA_tot) (a1, m1) (a, m) *
            siteSupport S' (a, m) (a2, m2)) =
        if m2 ∈ S' then (gA_totᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA_tot) (a1, m1) (a2, m2) else 0 := by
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
          siteSupport S' (a1, m1) (a, m) *
            (gA_totᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA_tot) (a, m) (a2, m2)) =
        if m1 ∈ S' then (gA_totᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA_tot) (a1, m1) (a2, m2) else 0 := by
      rw [Finset.sum_eq_single a1]
      · rw [Finset.sum_eq_single m1]
        · rw [hSup]; simp
        · intro m _ hm; rw [hSup]; simp [Ne.symm hm]
        · intro hm; exact (hm (Finset.mem_univ m1)).elim
      · intro a _ ha; refine Finset.sum_eq_zero fun m _ => by rw [hSup]; simp [Ne.symm ha]
      · intro ha; exact (ha (Finset.mem_univ a1)).elim
    rw [hR]
    by_cases h1 : m1 ∈ S' <;> by_cases h2 : m2 ∈ S'
    · simp [h1, h2]
    · have h0 := congrFun (congrFun (hCut O m1 m2 (Or.inl ⟨h1, h2⟩)) a1) a2
      simp [siteBlock] at h0; simp [h1, h2, h0]
    · have h0 := congrFun (congrFun (hCut O m1 m2 (Or.inr ⟨h1, h2⟩)) a1) a2
      simp [siteBlock] at h0; simp [h1, h2, h0]
    · simp [h1, h2]
  let M : SiteGate B := gA_tot * siteSupport S' * gA_totᴴ
  have hCommM (O : QMat) :
      (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * M = M * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
    have hC := congrArg (fun X => gA_tot * X * gA_totᴴ) (hCommP O)
    dsimp only at hC
    have hL : gA_tot * ((gA_totᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA_tot) * siteSupport S') * gA_totᴴ =
        (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * M := by
      simp only [M, Matrix.mul_assoc]; rw [← Matrix.mul_assoc gA_tot gA_totᴴ, hgAR, Matrix.one_mul]
    have hR : gA_tot * (siteSupport S' * (gA_totᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA_tot)) * gA_totᴴ =
        M * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
      simp only [M, Matrix.mul_assoc, hgAR, Matrix.mul_one]
    rw [hL, hR] at hC; exact hC
  let Q : CMatrix (Bus B) (Bus B) := fun x y => M (0, x) (0, y)
  have hM_eq : M = onSite Q := siteGate_comm_qubit_eq_onSite M hCommM
  have hSupH : (siteSupport S').IsHermitian := by
    rw [Matrix.IsHermitian]; ext ⟨a1, m1⟩ ⟨a2, m2⟩
    simp only [Matrix.conjTranspose_apply, hSup]
    by_cases ha : a1 = a2
    · subst ha
      by_cases hm : m1 = m2
      · subst hm; by_cases hs : m1 ∈ S' <;> simp [hs]
      · simp [hm, Ne.symm hm]
    · simp [ha, Ne.symm ha]
  have hSupI : siteSupport S' * siteSupport S' = siteSupport S' := by
    simp only [siteSupport, ← Matrix.mul_kronecker_mul, Matrix.one_mul, mediatorSupportProj,
      Matrix.diagonal_mul_diagonal]
    congr 2; funext x; by_cases hx : x ∈ S' <;> simp [hx]
  have hQH : Q.IsHermitian := by
    have hMH : M.IsHermitian := by
      rw [Matrix.IsHermitian]; simp only [M, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hSupH.eq, Matrix.mul_assoc]
    rw [Matrix.IsHermitian]; ext i j
    simpa [Q, Matrix.conjTranspose_apply] using congrFun (congrFun hMH.eq (0, i)) (0, j)
  have hQI : Q * Q = Q := by
    have hMI : M * M = M := by
      calc M * M = gA_tot * (siteSupport S' * ((gA_totᴴ * gA_tot) * siteSupport S')) * gA_totᴴ := by
            simp only [M, Matrix.mul_assoc]
        _ = M := by rw [hgAU, Matrix.one_mul, hSupI]
    apply kron_one_left_injective
    simpa only [hM_eq, onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul] using hMI
  have hQtr : Q.trace = (S.card : ℂ) := by
    have hTrM : M.trace = (siteSupport S').trace := by
      calc M.trace = (gA_totᴴ * (gA_tot * siteSupport S')).trace := by
            simp only [M]; rw [Matrix.trace_mul_comm]
        _ = (siteSupport S').trace := by rw [← Matrix.mul_assoc, hgAU, Matrix.one_mul]
    have hMtr : M.trace = 2 * Q.trace := by
      rw [hM_eq]; simp only [onSite, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Fin.sum_univ_two]
      ring
    have hStr : (siteSupport S').trace = 2 * (S'.card : ℂ) := by
      rw [siteSupport, Matrix.trace_kronecker]
      have hTr1 : ((1 : QMat)).trace = 2 := by simp [Matrix.trace]
      have hTrS : (mediatorSupportProj S').trace = (S'.card : ℂ) := by
        simp [mediatorSupportProj, Matrix.trace]
      rw [hTr1, hTrS]
    have hCardEq : S'.card = S.card := Finset.card_image_of_injective S π.injective
    have h2Q : (2 : ℂ) * Q.trace = 2 * (S.card : ℂ) := by
      rw [← hMtr, hTrM, hStr, hCardEq]
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2Q
  -- Step 2: `W₀ * wholeCompProj S * W₀ᴴ = 1 ⊗ Q`, hence `Q = ∑ x ∈ S, compressedEffect ω W₀ᴴ x`!
  let W₀ : Gate (Bus B) := localLiftA gA_tot * localLiftB gB_R'
  have hW0H : W₀ᴴ ∈ ctx.G := ctx.hG_adj _ hW0mem
  have hLiftA (T : Finset (Bus B)) : wholeCompProj T = localLiftA (siteSupport T) := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    by_cases hb : b1 = b2 <;> by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
      simp [wholeCompProj, localLiftA, agLayout, siteSupport, mediatorSupportProj,
        Matrix.kroneckerMap_apply, ha, hb, hm]
  have hLiftOnSite (R : CMatrix (Bus B) (Bus B)) : localLiftA (onSite R) = (1 : Matter) ⊗ₖ R := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    by_cases hb : b1 = b2 <;> by_cases ha : a1 = a2 <;>
      simp [localLiftA, agLayout, onSite, Matrix.kroneckerMap_apply, ha, hb]
  have hW0Proj : W₀ * wholeCompProj S * W₀ᴴ = (1 : Matter) ⊗ₖ Q := by
    have hB := localLiftB_monomial_conj_wholeCompProj gB_R' π U hU hForm S
    calc W₀ * wholeCompProj S * W₀ᴴ
        = localLiftA gA_tot * (localLiftB gB_R' * wholeCompProj S * (localLiftB gB_R')ᴴ) *
            (localLiftA gA_tot)ᴴ := by
          simp only [W₀, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = localLiftA gA_tot * wholeCompProj S' * (localLiftA gA_tot)ᴴ := by rw [hB]
      _ = localLiftA M := by
          rw [hLiftA, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
            HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul]
      _ = (1 : Matter) ⊗ₖ Q := by rw [hM_eq, hLiftOnSite]
  have hQsum : Q = ∑ x ∈ S, compressedEffect ctx.ω.matrix W₀ᴴ x := by
    ext a b
    have hSumProj : wholeCompProj S = ∑ x ∈ S, ((1 : Matter) ⊗ₖ Matrix.single x x (1 : ℂ)) := by
      ext ⟨p1, m1⟩ ⟨p2, m2⟩
      simp only [wholeCompProj, mediatorSupportProj, Matrix.sum_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.diagonal_apply, Matrix.single_apply]
      by_cases hp : p1 = p2 <;> by_cases hm : m1 = m2
      · subst hp hm
        by_cases hs : m1 ∈ S
        · simp only [↓reduceIte, hs, mul_one]
          symm
          rw [Finset.sum_eq_single m1]
          · simp
          · intro x _ hx; simp [hx]
          · intro hm'; exact (hm' hs).elim
        · simp only [↓reduceIte, hs, mul_zero]
          symm
          refine Finset.sum_eq_zero fun x hx => ?_
          have hne : x ≠ m1 := fun eq => hs (eq ▸ hx)
          simp [hne]
      · simp only [hp, hm, ↓reduceIte, mul_zero]
        symm
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases h1 : x = m1
        · subst h1; simp [hm]
        · simp [h1]
      · simp [hp]
      · simp [hp]
    have hEntSum :
        (∑ x ∈ S, compressedEffect ctx.ω.matrix W₀ᴴ x) a b =
        ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q * (W₀ * wholeCompProj S * W₀ᴴ) (q, a) (p, b) := by
      simp only [Matrix.sum_apply, compressedEffect, Matrix.conjTranspose_conjTranspose]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.mul_sum, hSumProj, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    rw [hEntSum, hW0Proj]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    calc Q a b = ctx.ω.matrix.trace * Q a b := by rw [ctx.ω.trace_one, one_mul]
      _ = (∑ p : Path, ctx.ω.matrix p p) * Q a b := rfl
      _ = ∑ p : Path, ctx.ω.matrix p p * Q a b := Finset.sum_mul ..
      _ = ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q * ((if q = p then (1 : ℂ) else 0) * Q a b) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          symm
          rw [Finset.sum_eq_single p]
          · simp
          · intro q _ hq; simp [hq]
          · intro hp; exact (hp (Finset.mem_univ p)).elim
  -- Step 3: `Q` is orthogonal to `Ker_T` because each `compressedEffect ω W₀ᴴ x` is!
  have hQorth : ∀ X : CMatrix (Bus B) (Bus B),
      (∀ i : Bus B, X i i = 0) → (h.H * X).trace = 0 → (Q * X).trace = 0 := by
    intro X hXd hXH
    rw [hQsum, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun x _ => (ctx.hAnn W₀ᴴ hW0H X ((h.kernel X).mpr ⟨hXd, hXH⟩)).2 x
  -- Extract `d : Bus B → ℝ` and `t : ℝ` from `Q.IsHermitian` and `hQorth`!
  obtain ⟨u₀, v₀, hH0⟩ : ∃ u v : Bus B, h.H u v ≠ 0 := by
    by_contra hall; push_neg at hall; exact h.nonzero (Matrix.ext hall)
  have huv₀ : u₀ ≠ v₀ := fun eq => hH0 (eq ▸ h.diagonal_zero u₀)
  let tC : ℂ := Q u₀ v₀ / h.H u₀ v₀
  have hOffEq : ∀ i j : Bus B, i ≠ j → Q i j = tC * h.H i j := by
    intro i j hij
    by_cases hHij : h.H i j = 0
    · rw [hHij, mul_zero]
      have h0 := hQorth (Matrix.single j i (1 : ℂ))
        (fun m => by
          simp only [Matrix.single_apply]
          by_cases h1 : j = m
          · subst h1; simp [hij]
          · simp [h1])
        (by simpa [Matrix.trace_mul_single] using hHij)
      simpa [Matrix.trace_mul_single] using h0
    · let X : CMatrix (Bus B) (Bus B) :=
        h.H u₀ v₀ • Matrix.single j i (1 : ℂ) - h.H i j • Matrix.single v₀ u₀ (1 : ℂ)
      have h0 := hQorth X
        (fun m => by
          simp only [X, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
          have h1 : ¬ (j = m ∧ i = m) := fun ⟨p, q⟩ => hij (q.trans p.symm)
          have h2 : ¬ (v₀ = m ∧ u₀ = m) := fun ⟨p, q⟩ => huv₀ (q.trans p.symm)
          simp [h1, h2])
        (by
          simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
            Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul]
          ring)
      simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul] at h0
      have hEq : h.H u₀ v₀ * Q i j = h.H i j * Q u₀ v₀ := sub_eq_zero.mp h0
      dsimp only [tC]
      field_simp [hH0]
      linear_combination hEq
  have htReal : star tC = tC := by
    have hQvu : Q v₀ u₀ = star (Q u₀ v₀) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hQH.eq v₀) u₀).symm
    have hHvu : h.H v₀ u₀ = star (h.H u₀ v₀) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian.eq v₀) u₀).symm
    have h1 := hOffEq v₀ u₀ huv₀.symm
    rw [hQvu, hHvu] at h1
    have h2 : star tC * star (h.H u₀ v₀) = tC * star (h.H u₀ v₀) := by
      calc star tC * star (h.H u₀ v₀) = star (h.H u₀ v₀ * tC) := by rw [star_mul]
        _ = star (Q u₀ v₀) := by dsimp only [tC]; rw [mul_div_cancel₀ _ hH0]
        _ = tC * star (h.H u₀ v₀) := h1
    exact mul_right_cancel₀ (star_ne_zero.mpr hH0) h2
  have hdReal (x : Bus B) : star (Q x x) = Q x x := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQH.eq x) x
  refine ⟨Q, fun x => (Q x x).re, tC.re, hQH, hQI, hQtr, hM_eq, ?_, hQsum⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    have hIm0 : (Q i i).im = 0 := by
      have h' := congrArg Complex.im (hdReal i)
      simp at h'; linarith
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, h.diagonal_zero i,
      smul_eq_mul, mul_zero, add_zero]
    exact Complex.ext rfl hIm0
  · have hIm0 : tC.im = 0 := by
      have h' := congrArg Complex.im htReal
      simp at h'; linarith
    have htEq : (tC.re : ℂ) = tC := Complex.ext rfl hIm0.symm
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, zero_add,
      smul_eq_mul, htEq]
    exact hOffEq i j hij

omit [Nonempty B] in
/-- Helper: multiplying `(UB_tot ⊗ₖ 1)` on the left of a monomial Bob gate `gB_R` preserves
monomiality with the SAME bus permutation `π_R` and unitaries `fun i => UB_tot * U_R i`. -/
private lemma mul_const_left_monomialB
    (UB_tot : QMat) (hUB : UB_totᴴ * UB_tot = 1)
    (gB_R : SiteGate B) (π_R : Bus B ≃ Bus B) (U_R : Bus B → QMat)
    (hUR : ∀ i, (U_R i)ᴴ * U_R i = 1)
    (hFormR : ∀ b' j b i, gB_R (b', j) (b, i) = if j = π_R i then U_R i b' b else 0) :
    (∀ i, (UB_tot * U_R i)ᴴ * (UB_tot * U_R i) = 1) ∧
    (∀ b' j b i, ((UB_tot ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gB_R) (b', j) (b, i) =
      if j = π_R i then (UB_tot * U_R i) b' b else 0) := by
  refine ⟨fun i => ?_, fun b' j b i => ?_⟩
  · calc (UB_tot * U_R i)ᴴ * (UB_tot * U_R i)
        = (U_R i)ᴴ * ((UB_totᴴ * UB_tot) * U_R i) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hUB, Matrix.one_mul, hUR i]
  · rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hInner (b'' : Qubit) :
        (∑ m : Bus B,
          (UB_tot ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) (b', j) (b'', m) * gB_R (b'', m) (b, i)) =
        UB_tot b' b'' * gB_R (b'', j) (b, i) := by
      rw [Finset.sum_eq_single j]
      · simp [Matrix.kroneckerMap_apply]
      · intro m _ hm; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hm)]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    simp_rw [hInner, hFormR]
    by_cases hj : j = π_R i
    · simp only [hj, ↓reduceIte, Matrix.mul_apply]
    · simp [hj]

/-- Helper: `compressedEffect ω W₀ᴴ x` for `W₀ = localLiftA gA_tot * localLiftB gB_R'` (with
monomial `gB_R'`) admits an exact `4`-term (`Qubit × Qubit`) outer-product factorization! -/
private lemma compressedEffect_adj_factor4_of_factored_monomialB
    (ctx : QuantumContext B)
    (gA_tot gB_R' : SiteGate B)
    (π : Bus B ≃ Bus B) (U : Bus B → QMat)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hForm : ∀ b' j b i, gB_R' (b', j) (b, i) = if j = π i then U i b' b else 0)
    (x : Bus B) :
    ∃ (U4 C4 : Fin 4 → Bus B → ℂ),
      ∀ a b : Bus B,
        compressedEffect ctx.ω.matrix (localLiftA gA_tot * localLiftB gB_R')ᴴ x a b =
          ∑ i : Fin 4, U4 i a * C4 i b := by
  have hCard4 : Fintype.card (Qubit × Qubit) = 4 := by simp [Qubit, Fintype.card_prod]
  let e4 : Fin 4 ≃ Qubit × Qubit := (Fintype.equivFinOfCardEq hCard4).symm
  let W₀ : Gate (Bus B) := localLiftA gA_tot * localLiftB gB_R'
  let y : Bus B := π x
  have hSingleEq : ((1 : Matter) ⊗ₖ Matrix.single x x (1 : ℂ)) = wholeCompProj ({x} : Finset (Bus B)) := by
    ext ⟨p1, m1⟩ ⟨p2, m2⟩
    by_cases hp : p1 = p2
    · subst hp
      by_cases h1 : m1 = x
      · rw [h1]
        by_cases h2 : m2 = x
        · rw [h2]; simp [wholeCompProj, mediatorSupportProj, Matrix.kroneckerMap_apply]
        · simp [wholeCompProj, mediatorSupportProj, Matrix.kroneckerMap_apply, Ne.symm h2]
      · simp [wholeCompProj, mediatorSupportProj, Matrix.kroneckerMap_apply,
          Matrix.diagonal_apply, h1, Ne.symm h1]
    · simp [wholeCompProj, mediatorSupportProj, Matrix.kroneckerMap_apply, hp]
  have hSingleY : wholeCompProj (({x} : Finset (Bus B)).image π) =
      localLiftA ((1 : QMat) ⊗ₖ Matrix.single y y (1 : ℂ)) := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    by_cases hb : b1 = b2
    · subst hb
      by_cases ha : a1 = a2
      · subst ha
        by_cases h1 : m1 = y
        · rw [h1]
          by_cases h2 : m2 = y
          · rw [h2]
            simp [wholeCompProj, localLiftA, agLayout, mediatorSupportProj, Matrix.kroneckerMap_apply, y]
          · simp [wholeCompProj, localLiftA, agLayout, mediatorSupportProj, Matrix.kroneckerMap_apply,
              y, Ne.symm h2]
        · simp [wholeCompProj, localLiftA, agLayout, mediatorSupportProj, Matrix.kroneckerMap_apply,
            Matrix.diagonal_apply, y, h1, Ne.symm h1]
      · simp [wholeCompProj, localLiftA, agLayout, Matrix.kroneckerMap_apply, ha]
    · simp [wholeCompProj, localLiftA, agLayout, Matrix.kroneckerMap_apply, hb]
  have hConj :
      W₀ * ((1 : Matter) ⊗ₖ Matrix.single x x (1 : ℂ)) * W₀ᴴ =
        localLiftA (gA_tot * ((1 : QMat) ⊗ₖ Matrix.single y y (1 : ℂ)) * gA_totᴴ) := by
    have hB := localLiftB_monomial_conj_wholeCompProj gB_R' π U hU hForm ({x} : Finset (Bus B))
    calc W₀ * ((1 : Matter) ⊗ₖ Matrix.single x x (1 : ℂ)) * W₀ᴴ
        = localLiftA gA_tot * (localLiftB gB_R' * wholeCompProj ({x} : Finset (Bus B)) * (localLiftB gB_R')ᴴ) *
            (localLiftA gA_tot)ᴴ := by
          rw [hSingleEq]; simp only [W₀, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = localLiftA gA_tot * localLiftA ((1 : QMat) ⊗ₖ Matrix.single y y (1 : ℂ)) * (localLiftA gA_tot)ᴴ := by
          rw [hB, hSingleY]
      _ = localLiftA (gA_tot * ((1 : QMat) ⊗ₖ Matrix.single y y (1 : ℂ)) * gA_totᴴ) := by
          rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
            HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul]
  let U4 : Fin 4 → Bus B → ℂ := fun i a => gA_tot ((e4 i).1, a) ((e4 i).2, y)
  let C4 : Fin 4 → Bus B → ℂ := fun i b =>
    ∑ pA : Qubit, ∑ pB : Qubit, ctx.ω.matrix (pA, pB) ((e4 i).1, pB) * star (gA_tot (pA, b) ((e4 i).2, y))
  refine ⟨U4, C4, fun a b => ?_⟩
  have hEntry (qA qB pA pB : Qubit) :
      (localLiftA (gA_tot * ((1 : QMat) ⊗ₖ Matrix.single y y (1 : ℂ)) * gA_totᴴ))
        ((qA, qB), a) ((pA, pB), b) =
      if qB = pB then ∑ rA : Qubit, gA_tot (qA, a) (rA, y) * star (gA_tot (pA, b) (rA, y)) else 0 := by
    by_cases hB : qB = pB
    · subst hB
      simp only [localLiftA, agLayout, Matrix.submatrix_apply, Equiv.coe_fn_mk,
        Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, one_mul]
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hMid (rA : Qubit) (m : Bus B) :
          (gA_tot * ((1 : QMat) ⊗ₖ Matrix.single y y (1 : ℂ))) (qA, a) (rA, m) =
            if m = y then gA_tot (qA, a) (rA, y) else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single rA]
        · rw [Finset.sum_eq_single y]
          · by_cases hm : m = y
            · subst hm; simp [Matrix.kroneckerMap_apply]
            · simp [Matrix.kroneckerMap_apply, Ne.symm hm, hm]
          · intro m' _ hm'; simp [Matrix.kroneckerMap_apply, Ne.symm hm']
          · intro hy'; exact (hy' (Finset.mem_univ y)).elim
        · intro r' _ hr'; refine Finset.sum_eq_zero fun m' _ => by
            simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hr']
        · intro hr'; exact (hr' (Finset.mem_univ rA)).elim
      simp_rw [hMid]
      refine Finset.sum_congr rfl fun rA _ => ?_
      rw [Finset.sum_eq_single y]
      · simp [Matrix.conjTranspose_apply]
      · intro m _ hm; simp [hm]
      · intro hy'; exact (hy' (Finset.mem_univ y)).elim
    · simp [localLiftA, agLayout, hB]
  calc compressedEffect ctx.ω.matrix W₀ᴴ x a b
      = ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
          (localLiftA (gA_tot * ((1 : QMat) ⊗ₖ Matrix.single y y (1 : ℂ)) * gA_totᴴ)) (q, a) (p, b) := by
        simp only [compressedEffect, Matrix.conjTranspose_conjTranspose, hConj]
    _ = ∑ pA : Qubit, ∑ pB : Qubit, ∑ qA : Qubit, ∑ qB : Qubit, ctx.ω.matrix (pA, pB) (qA, qB) *
          (if qB = pB then ∑ rA : Qubit, gA_tot (qA, a) (rA, y) * star (gA_tot (pA, b) (rA, y)) else 0) := by
        simp only [Fintype.sum_prod_type, hEntry]
    _ = ∑ pA : Qubit, ∑ pB : Qubit, ∑ qA : Qubit,
          ctx.ω.matrix (pA, pB) (qA, pB) *
            (∑ rA : Qubit, gA_tot (qA, a) (rA, y) * star (gA_tot (pA, b) (rA, y))) := by
        refine Finset.sum_congr rfl fun pA _ => Finset.sum_congr rfl fun pB _ =>
          Finset.sum_congr rfl fun qA _ => ?_
        rw [Finset.sum_eq_single pB]
        · simp
        · intro qB _ hqB; simp [hqB]
        · intro hpB; exact (hpB (Finset.mem_univ pB)).elim
    _ = ∑ qA : Qubit, ∑ rA : Qubit,
          gA_tot (qA, a) (rA, y) *
            (∑ pA : Qubit, ∑ pB : Qubit, ctx.ω.matrix (pA, pB) (qA, pB) * star (gA_tot (pA, b) (rA, y))) := by
        conv_lhs =>
          arg 2; ext pA; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun qA _ => ?_
        simp_rw [Finset.mul_sum]
        conv_lhs =>
          arg 2; ext pA; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun rA _ => ?_
        refine Finset.sum_congr rfl fun pA _ => ?_
        refine Finset.sum_congr rfl fun pB _ => by ring
    _ = ∑ qr : Qubit × Qubit,
          gA_tot (qr.1, a) (qr.2, y) *
            (∑ pA : Qubit, ∑ pB : Qubit, ctx.ω.matrix (pA, pB) (qr.1, pB) * star (gA_tot (pA, b) (qr.2, y))) := by
        exact (Fintype.sum_prod_type (fun qr : Qubit × Qubit =>
          gA_tot (qr.1, a) (qr.2, y) *
            (∑ pA : Qubit, ∑ pB : Qubit, ctx.ω.matrix (pA, pB) (qr.1, pB) * star (gA_tot (pA, b) (qr.2, y))))).symm
    _ = ∑ i : Fin 4, U4 i a * C4 i b := by
        symm
        exact Fintype.sum_equiv e4 _ _ (fun i => rfl)

/-- Helper: given `innerLetters` with `IsUniformMonomialBob` interior Bob and monomial outer Bob
`gB_L, gB_R`, assemble `W₀ = localLiftA gA_tot * localLiftB gB_R' ∈ ctx.G` and `π_L, π_R`. -/
private lemma assemble_arbAlt_BAB
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount2 : 2 ≤ h.edgeCount)
    (gB_L gB_R : SiteGate B)
    (hgBL : localLiftB gB_L ∈ ctx.G) (hgBR : localLiftB gB_R ∈ ctx.G)
    (hDiagL : HasDiagonalMediatorOrbit gB_L) (hDiagR : HasDiagonalMediatorOrbit gB_R)
    (innerLetters : List (LocalLetter B))
    (hInnerMem : ∀ l ∈ innerLetters, l.toMatrix ∈ ctx.G)
    (hInnerUnifB : ∀ gB : SiteGate B, LocalLetter.siteB gB ∈ innerLetters → IsUniformMonomialBob gB)
    (hT : ctx.T = localLiftB gB_L * localCircuit innerLetters * localLiftB gB_R) :
    ∃ (gA_tot gB_R' : SiteGate B) (πL πR : Bus B ≃ Bus B) (UL UR' : Bus B → QMat),
      gA_totᴴ * gA_tot = 1 ∧
      localLiftA gA_tot * localLiftB gB_R' ∈ ctx.G ∧
      (∀ i, (UL i)ᴴ * UL i = 1) ∧
      (∀ b' j b i, gB_L (b', j) (b, i) = if j = πL i then UL i b' b else 0) ∧
      (∀ i, (UR' i)ᴴ * UR' i = 1) ∧
      (∀ b' j b i, gB_R' (b', j) (b, i) = if j = πR i then UR' i b' b else 0) ∧
      ctx.T = localLiftB gB_L * (localLiftA gA_tot * localLiftB gB_R') := by
  have hCount2' : 2 ≤ ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
      (fun x => (compSet h.H h.hermitian x).card = 2)).card := hCount2
  obtain ⟨i1, j1, i2, j2, he1, he2, hDiff⟩ := three_edges_have_two h.H h.hermitian hCount2'
  have hKswap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ k, X k k = 0) ∧ (h.H * X).trace = 0 :=
    fun X => (swap_kernel ctx X).trans (h.kernel X)
  have hgBL_swap : localLiftA gB_L ∈ ctx.swap.G := (liftA_mem_swap_iff ctx gB_L).mpr hgBL
  have hgBR_swap : localLiftA gB_R ∈ ctx.swap.G := (liftA_mem_swap_iff ctx gB_R).mpr hgBR
  have hgBLU : gB_Lᴴ * gB_L = 1 := localLiftA_unitary_left gB_L (ctx.swap.hG_unit _ hgBL_swap).1
  have hgBRU : gB_Rᴴ * gB_R = 1 := localLiftA_unitary_left gB_R (ctx.swap.hG_unit _ hgBR_swap).1
  obtain ⟨πL, UL, hUL, hFormL⟩ := monomial_columns_of_empty_split gB_L hgBLU
    (siteA_monomial_of_two_edges ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero hKswap
      i1 j1 i2 j2 he1 he2 hDiff gB_L hgBL_swap hDiagL)
  obtain ⟨πR, UR, hUR, hFormR⟩ := monomial_columns_of_empty_split gB_R hgBRU
    (siteA_monomial_of_two_edges ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero hKswap
      i1 j1 i2 j2 he1 he2 hDiff gB_R hgBR_swap hDiagR)
  obtain ⟨gA_tot, UB_tot, hgAU, hUBU, hFac⟩ :=
    localCircuit_factor_uniformBob ctx innerLetters hInnerMem hInnerUnifB
  have hInnerInG : localCircuit innerLetters ∈ ctx.G := by
    clear hFac hT hInnerUnifB
    induction innerLetters with
    | nil => exact ctx.hG_one
    | cons l r ih =>
      simp only [localCircuit]
      exact ctx.hG_mul _ (ih fun x hx => hInnerMem x (List.mem_cons_of_mem l hx))
        _ (hInnerMem l (List.mem_cons_self ..))
  let gB_R' : SiteGate B := (UB_tot ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gB_R
  obtain ⟨hUR', hFormR'⟩ := mul_const_left_monomialB UB_tot hUBU gB_R πR UR hUR hFormR
  have hW0eq : localLiftA gA_tot * localLiftB gB_R' = localCircuit innerLetters * localLiftB gB_R := by
    rw [hFac]
    simp only [gB_R', HeadlineShadowGQFTExclusion.localLiftB_mul, Matrix.mul_assoc]
  have hW0mem : localLiftA gA_tot * localLiftB gB_R' ∈ ctx.G := by
    rw [hW0eq]; exact ctx.hG_mul _ hInnerInG _ hgBR
  have hTeq : ctx.T = localLiftB gB_L * (localLiftA gA_tot * localLiftB gB_R') := by
    rw [hW0eq, hT, Matrix.mul_assoc]
  exact ⟨gA_tot, gB_R', πL, πR, UL, fun i => UB_tot * UR i, hgAU, hW0mem, hUL, hFormL, hUR', hFormR', hTeq⟩

/-- **FIRST-EVER `ZeroOffPhase`-FREE REGIME-4 (`P00 ∧ P11`) & REGIME-2 CLOSURE FOR ARBITRARY-DEPTH
ALTERNATING WORDS (`5 ≤ h.edgeCount`, `hAllSame`, `P00 ∨ P11`!):**
With ZERO `ZeroOffPhaseOnOrder` on either order `0` or `1`, automatic `¬P01` puts
`W₀ * wholeCompProj (orderZeroSet B) * W₀ᴴ = 1 ⊗ Q` in `D_M ⊕ ℝ H`, and the rank-4 diagonality
theorem on `W₀ᴴ` forces every `compressedEffect ω W₀ᴴ x` to be diagonal, hence `t = 0` and
`False` via `false_of_strict_b2_orderProj0_bare_bus_image`! -/
theorem false_of_eq_tilted_P00_or_P11_allSame_ge5_arbAlt_BAB
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount5 : 5 ≤ h.edgeCount)
    (hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1)
    (hP : (∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
          (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ))
    (gB_L gB_R : SiteGate B)
    (hgBL : localLiftB gB_L ∈ ctx.G) (hgBR : localLiftB gB_R ∈ ctx.G)
    (hDiagL : HasDiagonalMediatorOrbit gB_L) (hDiagR : HasDiagonalMediatorOrbit gB_R)
    (innerLetters : List (LocalLetter B))
    (hInnerMem : ∀ l ∈ innerLetters, l.toMatrix ∈ ctx.G)
    (hInnerUnifB : ∀ gB : SiteGate B, LocalLetter.siteB gB ∈ innerLetters → IsUniformMonomialBob gB)
    (hT : ctx.T = localLiftB gB_L * localCircuit innerLetters * localLiftB gB_R) :
    False := by
  obtain ⟨gA_tot, gB_R', πL, πR, UL, UR', hgAU, hW0mem, hUL, hFormL, hUR', hFormR', hTeq⟩ :=
    assemble_arbAlt_BAB ctx h (by omega) gB_L gB_R hgBL hgBR hDiagL hDiagR innerLetters hInnerMem hInnerUnifB hT
  have hNotP01 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ :=
    eq_tilted_not_P01_of_P00_or_P11 ctx hP
  have hNotP10 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ := by
    intro w hw
    have hAdj := congrArg Matrix.conjTranspose hw
    have hZ : (pauliZ : QMat)ᴴ = pauliZ := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ, Matrix.conjTranspose_apply]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, hZ, Matrix.mul_assoc] at hAdj
    exact hNotP01 (star w) (by simpa only [Matrix.mul_assoc] using hAdj)
  have hCut : ∀ (O : QMat) (m1 m2 : Bus B),
      (m1 ∈ (orderZeroSet B).image πR ∧ m2 ∉ (orderZeroSet B).image πR ∨
       m1 ∉ (orderZeroSet B).image πR ∧ m2 ∈ (orderZeroSet B).image πR) →
      siteBlock (gA_totᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA_tot) m1 m2 = 0 := by
    intro O m1 m2 hSide
    have hMemIff (m : Bus B) : m ∈ (orderZeroSet B).image πR ↔ (πR.symm m).1 = 0 := by
      constructor
      · intro hm; obtain ⟨y, hy, hyEq⟩ := Finset.mem_image.mp hm
        rw [← hyEq, Equiv.symm_apply_apply]; exact (Finset.mem_filter.mp hy).2
      · intro hm; exact Finset.mem_image.mpr
          ⟨πR.symm m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, Equiv.apply_symm_apply πR m⟩
    have hCross : (πR.symm m1).1 ≠ (πR.symm m2).1 := by
      rcases hSide with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hMemIff] at h1 h2; intro eq; exact h2 (eq.symm.trans h1)
      · rw [hMemIff] at h1 h2; intro eq; exact h1 (eq.trans h2)
    have hne : πR.symm m1 ≠ πR.symm m2 := fun eq => hCross (congrArg Prod.fst eq)
    have hOff : h.H (πR.symm m1) (πR.symm m2) = 0 := by
      by_contra hneH; exact hCross (hAllSame _ _ hneH)
    refine eq_tilted_factored_monomialBob_shifted_off_edge_siteBlock_zero ctx h gA_tot gB_R'
      hW0mem πR UR' hUR' hFormR' O m1 m2 hne hOff ?_
    rcases qubit_eq_zero_or_one (πR.symm m1).1 with h1 | h1 <;>
      rcases qubit_eq_zero_or_one (πR.symm m2).1 with h2 | h2
    · exact (hCross (h1.trans h2.symm)).elim
    · rw [h1, h2]; exact hNotP01
    · rw [h1, h2]; exact hNotP10
    · exact (hCross (h1.trans h2.symm)).elim
  obtain ⟨Q, d, t, _, hQI, hQT, hQmap, hQForm, hQsum⟩ :=
    eq_tilted_factored_monomialBob_subset_comm_gives_strictB2L_proj ctx h gA_tot gB_R' hgAU
      hW0mem πR UR' hUR' hFormR' (orderZeroSet B) hCut
  -- Rank-4 diagonality on `W₀ᴴ` forces EVERY `compressedEffect ω W₀ᴴ x` to be diagonal, hence `t = 0`!
  have ht0 : t = 0 := by
    by_contra htNe
    obtain ⟨u₀, v₀, hH0⟩ : ∃ u v : Bus B, h.H u v ≠ 0 := by
      by_contra hall; push_neg at hall; exact h.nonzero (Matrix.ext hall)
    have huv₀ : u₀ ≠ v₀ := fun eq => hH0 (eq ▸ h.diagonal_zero u₀)
    have hQ0 : Q u₀ v₀ = 0 := by
      rw [hQsum, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      obtain ⟨U4, C4, hFac4⟩ :=
        compressedEffect_adj_factor4_of_factored_monomialB ctx gA_tot gB_R' πR UR' hUR' hFormR' x
      exact strictB2L_compressedEffect_diag_of_rank_lt_edgeCount ctx h
        (localLiftA gA_tot * localLiftB gB_R')ᴴ (ctx.hG_adj _ hW0mem) x 4 (by omega) U4 C4 hFac4
        u₀ v₀ huv₀
    have hEnt := congrFun (congrFun hQForm u₀) v₀
    simp only [hQ0, Matrix.add_apply, Matrix.diagonal_apply_ne _ huv₀, Matrix.smul_apply,
      zero_add, smul_eq_mul] at hEnt
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr htNe) hH0 hEnt.symm
  obtain ⟨S₀, _, hS₀eq⟩ := diag_proj_eq_mediatorSupportProj Q d hQI
    (by simpa [ht0] using hQForm) _ hQT
  have hLiftA (T : Finset (Bus B)) : wholeCompProj T = localLiftA (siteSupport T) := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    by_cases hb : b1 = b2 <;> by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
      simp [wholeCompProj, localLiftA, agLayout, siteSupport, mediatorSupportProj,
        Matrix.kroneckerMap_apply, ha, hb, hm]
  have hMapR := localLiftB_monomial_conj_wholeCompProj gB_R' πR UR' hUR' hFormR' (orderZeroSet B)
  have hMapA : localLiftA gA_tot * wholeCompProj ((orderZeroSet B).image πR) * (localLiftA gA_tot)ᴴ =
      wholeCompProj S₀ := by
    rw [hLiftA, hLiftA, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul,
      hQmap, hS₀eq]
  have hMapL := localLiftB_monomial_conj_wholeCompProj gB_L πL UL hUL hFormL S₀
  have hWhole : ctx.T * wholeCompProj (orderZeroSet B) * ctx.Tᴴ = wholeCompProj (S₀.image πL) := by
    rw [hTeq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc (localLiftB gB_L * (localLiftA gA_tot * localLiftB gB_R')) * wholeCompProj (orderZeroSet B) *
          (((localLiftB gB_R')ᴴ * (localLiftA gA_tot)ᴴ) * (localLiftB gB_L)ᴴ)
        = localLiftB gB_L * (localLiftA gA_tot *
            (localLiftB gB_R' * wholeCompProj (orderZeroSet B) * (localLiftB gB_R')ᴴ) *
            (localLiftA gA_tot)ᴴ) * (localLiftB gB_L)ᴴ := by simp only [Matrix.mul_assoc]
      _ = wholeCompProj (S₀.image πL) := by rw [hMapR, hMapA, hMapL]
  exact false_of_strict_b2_orderProj0_bare_bus_image ctx h.H h.diagonal_zero h.nonzero h.kernel
    (S₀.image πL) hWhole

/-- **STRICT REGIME-2 `3 ≤ h.edgeCount` `hAllSame` ARBITRARY-DEPTH ALTERNATING WORD CLOSURE (`False`!):**
Strictly lifts Module #199's single-Alice `B₂ * A * B₁` closure to ALL arbitrary-depth alternating
words `ctx.T = localLiftB gB_L * localCircuit innerLetters * localLiftB gB_R` (arbitrary depth,
arbitrary non-monomial Alice letters, `IsUniformMonomialBob` interior Bob, arbitrary site-dependent
monomial outer Bob `gB_L, gB_R`; ZERO `ZeroOffPhaseA`, ZERO `all_Z`, ZERO `hWeighted`)! -/
theorem false_of_eq_tilted_regime2_strict_allSame_ge3_arbAlt_BAB
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount3 : 3 ≤ h.edgeCount)
    (hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1)
    (hReg2 : ((∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∧
              (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
             ((∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
              (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ)))
    (gB_L gB_R : SiteGate B)
    (hgBL : localLiftB gB_L ∈ ctx.G) (hgBR : localLiftB gB_R ∈ ctx.G)
    (hDiagL : HasDiagonalMediatorOrbit gB_L) (hDiagR : HasDiagonalMediatorOrbit gB_R)
    (innerLetters : List (LocalLetter B))
    (hInnerMem : ∀ l ∈ innerLetters, l.toMatrix ∈ ctx.G)
    (hInnerUnifB : ∀ gB : SiteGate B, LocalLetter.siteB gB ∈ innerLetters → IsUniformMonomialBob gB)
    (hT : ctx.T = localLiftB gB_L * localCircuit innerLetters * localLiftB gB_R) :
    False := by
  obtain ⟨gA_tot, gB_R', πL, πR, UL, UR', hgAU, hW0mem, hUL, hFormL, hUR', hFormR', hTeq⟩ :=
    assemble_arbAlt_BAB ctx h (by omega) gB_L gB_R hgBL hgBR hDiagL hDiagR innerLetters hInnerMem hInnerUnifB hT
  have hP : (∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
            (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ) := by
    rcases hReg2 with ⟨h0, _⟩ | ⟨_, h1⟩
    · exact Or.inl h0
    · exact Or.inr h1
  have hNotP01 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ :=
    eq_tilted_not_P01_of_P00_or_P11 ctx hP
  have hNotP10 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ := by
    intro w hw
    have hAdj := congrArg Matrix.conjTranspose hw
    have hZ : (pauliZ : QMat)ᴴ = pauliZ := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ, Matrix.conjTranspose_apply]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, hZ, Matrix.mul_assoc] at hAdj
    exact hNotP01 (star w) (by simpa only [Matrix.mul_assoc] using hAdj)
  have hWork (c1 : Qubit) (hNotPc1 : ∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ) :
      ∃ S₀ : Finset (Bus B),
        S₀.card = (orderZeroSet B).card ∧
        gA_tot * siteSupport ((orderZeroSet B).image πR) * gA_totᴴ = siteSupport S₀ := by
    refine bare_image_of_ordSet_comp_bare_shifted h hAllSame gA_tot hgAU πR c1 ?_
    intro comp hSub
    have hCut : ∀ (O : QMat) (m1 m2 : Bus B),
        (m1 ∈ (compSet h.H h.hermitian comp).image πR ∧ m2 ∉ (compSet h.H h.hermitian comp).image πR ∨
         m1 ∉ (compSet h.H h.hermitian comp).image πR ∧ m2 ∈ (compSet h.H h.hermitian comp).image πR) →
        siteBlock (gA_totᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA_tot) m1 m2 = 0 := by
      intro O m1 m2 hSide
      have hMemIff (m : Bus B) :
          m ∈ (compSet h.H h.hermitian comp).image πR ↔ πR.symm m ∈ compSet h.H h.hermitian comp := by
        constructor
        · intro hm; obtain ⟨y, hy, hyEq⟩ := Finset.mem_image.mp hm
          rw [← hyEq, Equiv.symm_apply_apply]; exact hy
        · intro hm; exact Finset.mem_image.mpr ⟨πR.symm m, hm, Equiv.apply_symm_apply πR m⟩
      have hSide' :
          (πR.symm m1 ∈ compSet h.H h.hermitian comp ∧ πR.symm m2 ∉ compSet h.H h.hermitian comp) ∨
          (πR.symm m1 ∉ compSet h.H h.hermitian comp ∧ πR.symm m2 ∈ compSet h.H h.hermitian comp) := by
        simpa only [hMemIff] using hSide
      have hne : πR.symm m1 ≠ πR.symm m2 := by
        rcases hSide' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact fun eq => h2 (eq ▸ h1)
        · exact fun eq => h1 (eq.symm ▸ h2)
      have hOff : h.H (πR.symm m1) (πR.symm m2) = 0 := by
        rcases hSide' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · by_contra hneH; exact h2 (compSet_edge_mem h.hermitian comp _ _ h1 hneH)
        · by_contra hneH
          have hHyx : h.H (πR.symm m2) (πR.symm m1) ≠ 0 := by
            have hEq : h.H (πR.symm m2) (πR.symm m1) = star (h.H (πR.symm m1) (πR.symm m2)) := by
              simpa [Matrix.conjTranspose_apply] using
                (congrFun (congrFun h.hermitian.eq (πR.symm m2)) (πR.symm m1)).symm
            rw [hEq]; exact star_ne_zero.mpr hneH
          exact h1 (compSet_edge_mem h.hermitian comp _ _ h2 hHyx)
      refine eq_tilted_factored_monomialBob_shifted_off_edge_siteBlock_zero ctx h gA_tot gB_R'
        hW0mem πR UR' hUR' hFormR' O m1 m2 hne hOff ?_
      by_cases hCross : (πR.symm m1).1 ≠ (πR.symm m2).1
      · rcases qubit_eq_zero_or_one (πR.symm m1).1 with h1 | h1 <;>
          rcases qubit_eq_zero_or_one (πR.symm m2).1 with h2 | h2
        · exact (hCross (h1.trans h2.symm)).elim
        · rw [h1, h2]; exact hNotP01
        · rw [h1, h2]; exact hNotP10
        · exact (hCross (h1.trans h2.symm)).elim
      · push_neg at hCross
        have hm1_c1 : (πR.symm m1).1 = c1 := by
          rcases hSide' with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact (Finset.mem_filter.mp (hSub h1)).2
          · exact hCross.trans (Finset.mem_filter.mp (hSub h2)).2
        have hm2_c1 : (πR.symm m2).1 = c1 := hCross.symm.trans hm1_c1
        rw [hm1_c1, hm2_c1]; exact hNotPc1
    obtain ⟨Q, d, t, hQH, hQI, hQT, hQmap, hQForm, _⟩ :=
      eq_tilted_factored_monomialBob_subset_comm_gives_strictB2L_proj ctx h gA_tot gB_R' hgAU
        hW0mem πR UR' hUR' hFormR' (compSet h.H h.hermitian comp) hCut
    have hLt : (compSet h.H h.hermitian comp).card < h.edgeCount :=
      lt_of_le_of_lt (h.small comp) (by omega)
    have ht0 := strictB2L_proj_t_zero_of_trace_lt_edgeCount ctx h Q d t hQH hQI hQForm _ hQT hLt
    obtain ⟨S, hSc, hSeq⟩ := diag_proj_eq_mediatorSupportProj Q d hQI
      (by simpa [ht0] using hQForm) _ hQT
    exact ⟨S, hSc, by simpa only [hSeq] using hQmap⟩
  obtain ⟨S₀, _, hS₀map⟩ :
      ∃ S₀ : Finset (Bus B), S₀.card = (orderZeroSet B).card ∧
        gA_tot * siteSupport ((orderZeroSet B).image πR) * gA_totᴴ = siteSupport S₀ := by
    rcases hReg2 with ⟨_, hNot11⟩ | ⟨hNot00, _⟩
    · exact hWork 1 hNot11
    · exact hWork 0 hNot00
  have hLiftA (T : Finset (Bus B)) : wholeCompProj T = localLiftA (siteSupport T) := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    by_cases hb : b1 = b2 <;> by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
      simp [wholeCompProj, localLiftA, agLayout, siteSupport, mediatorSupportProj,
        Matrix.kroneckerMap_apply, ha, hb, hm]
  have hMapR := localLiftB_monomial_conj_wholeCompProj gB_R' πR UR' hUR' hFormR' (orderZeroSet B)
  have hMapA : localLiftA gA_tot * wholeCompProj ((orderZeroSet B).image πR) * (localLiftA gA_tot)ᴴ =
      wholeCompProj S₀ := by
    rw [hLiftA, hLiftA, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul, hS₀map]
  have hMapL := localLiftB_monomial_conj_wholeCompProj gB_L πL UL hUL hFormL S₀
  have hWhole : ctx.T * wholeCompProj (orderZeroSet B) * ctx.Tᴴ = wholeCompProj (S₀.image πL) := by
    rw [hTeq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc (localLiftB gB_L * (localLiftA gA_tot * localLiftB gB_R')) * wholeCompProj (orderZeroSet B) *
          (((localLiftB gB_R')ᴴ * (localLiftA gA_tot)ᴴ) * (localLiftB gB_L)ᴴ)
        = localLiftB gB_L * (localLiftA gA_tot *
            (localLiftB gB_R' * wholeCompProj (orderZeroSet B) * (localLiftB gB_R')ᴴ) *
            (localLiftA gA_tot)ᴴ) * (localLiftB gB_L)ᴴ := by simp only [Matrix.mul_assoc]
      _ = wholeCompProj (S₀.image πL) := by rw [hMapR, hMapA, hMapL]
  exact false_of_strict_b2_orderProj0_bare_bus_image ctx h.H h.diagonal_zero h.nonzero h.kernel
    (S₀.image πL) hWhole

/-- **STRICT REGIME-2 `2 ≤ h.edgeCount` (INCLUDING `edgeCount = 2`!) `P`-ORDER-EDGES ARBITRARY-DEPTH
ALTERNATING WORD CLOSURE (`False`!):**
Strictly lifts Module #199's `edgeCount = 2` `B₂ * A * B₁` closure to ALL arbitrary-depth
alternating words `ctx.T = localLiftB gB_L * localCircuit innerLetters * localLiftB gB_R`! -/
theorem false_of_eq_tilted_regime2_strict_edges_in_P_order_ge2_arbAlt_BAB
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount2 : 2 ≤ h.edgeCount)
    (c0 c1 : Qubit) (hc01 : c0 ≠ c1)
    (hEdgesInC0 : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = c0 ∧ v.1 = c0)
    (hPc0 : ∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ)
    (hNotPc1 : ∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ)
    (gB_L gB_R : SiteGate B)
    (hgBL : localLiftB gB_L ∈ ctx.G) (hgBR : localLiftB gB_R ∈ ctx.G)
    (hDiagL : HasDiagonalMediatorOrbit gB_L) (hDiagR : HasDiagonalMediatorOrbit gB_R)
    (innerLetters : List (LocalLetter B))
    (hInnerMem : ∀ l ∈ innerLetters, l.toMatrix ∈ ctx.G)
    (hInnerUnifB : ∀ gB : SiteGate B, LocalLetter.siteB gB ∈ innerLetters → IsUniformMonomialBob gB)
    (hT : ctx.T = localLiftB gB_L * localCircuit innerLetters * localLiftB gB_R) :
    False := by
  obtain ⟨gA_tot, gB_R', πL, πR, UL, UR', hgAU, hW0mem, hUL, hFormL, hUR', hFormR', hTeq⟩ :=
    assemble_arbAlt_BAB ctx h hCount2 gB_L gB_R hgBL hgBR hDiagL hDiagR innerLetters hInnerMem hInnerUnifB hT
  have hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1 := fun u v huv =>
    (hEdgesInC0 u v huv).1.trans (hEdgesInC0 u v huv).2.symm
  have hP : (∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
            (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ) := by
    rcases qubit_eq_zero_or_one c0 with rfl | rfl
    · exact Or.inl hPc0
    · exact Or.inr hPc0
  have hNotP01 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ :=
    eq_tilted_not_P01_of_P00_or_P11 ctx hP
  have hNotP10 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ := by
    intro w hw
    have hAdj := congrArg Matrix.conjTranspose hw
    have hZ : (pauliZ : QMat)ᴴ = pauliZ := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ, Matrix.conjTranspose_apply]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, hZ, Matrix.mul_assoc] at hAdj
    exact hNotP01 (star w) (by simpa only [Matrix.mul_assoc] using hAdj)
  obtain ⟨S₀, _, hS₀map⟩ :
      ∃ S₀ : Finset (Bus B), S₀.card = (orderZeroSet B).card ∧
        gA_tot * siteSupport ((orderZeroSet B).image πR) * gA_totᴴ = siteSupport S₀ := by
    refine bare_image_of_ordSet_comp_bare_shifted h hAllSame gA_tot hgAU πR c1 ?_
    intro comp hSub
    have hCard1 : (compSet h.H h.hermitian comp).card = 1 := by
      obtain ⟨x, hx⟩ := Quotient.exists_rep comp
      have hxIn : x ∈ compSet h.H h.hermitian comp := by
        rw [← hx]; exact compSet_mem_self h.hermitian x
      have hEqSing : compSet h.H h.hermitian comp = {x} := by
        ext y
        simp only [Finset.mem_singleton]
        constructor
        · intro hy
          have hRel : graphReach h.H x y :=
            Quotient.exact ((Finset.mem_filter.mp hxIn).2.trans (Finset.mem_filter.mp hy).2.symm)
          have hEq : ∀ u v : Bus B, graphReach h.H u v → u.1 = c1 → u = v := by
            intro u v hR hu
            induction hR with
            | refl => rfl
            | tail _ hstep ih =>
              exact (hc01 ((hEdgesInC0 _ _ hstep.2).1.symm.trans (ih ▸ hu))).elim
          exact (hEq x y hRel (Finset.mem_filter.mp (hSub hxIn)).2).symm
        · intro hy; exact hy ▸ hxIn
      rw [hEqSing, Finset.card_singleton]
    have hCut : ∀ (O : QMat) (m1 m2 : Bus B),
        (m1 ∈ (compSet h.H h.hermitian comp).image πR ∧ m2 ∉ (compSet h.H h.hermitian comp).image πR ∨
         m1 ∉ (compSet h.H h.hermitian comp).image πR ∧ m2 ∈ (compSet h.H h.hermitian comp).image πR) →
        siteBlock (gA_totᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA_tot) m1 m2 = 0 := by
      intro O m1 m2 hSide
      have hMemIff (m : Bus B) :
          m ∈ (compSet h.H h.hermitian comp).image πR ↔ πR.symm m ∈ compSet h.H h.hermitian comp := by
        constructor
        · intro hm; obtain ⟨y, hy, hyEq⟩ := Finset.mem_image.mp hm
          rw [← hyEq, Equiv.symm_apply_apply]; exact hy
        · intro hm; exact Finset.mem_image.mpr ⟨πR.symm m, hm, Equiv.apply_symm_apply πR m⟩
      have hSide' :
          (πR.symm m1 ∈ compSet h.H h.hermitian comp ∧ πR.symm m2 ∉ compSet h.H h.hermitian comp) ∨
          (πR.symm m1 ∉ compSet h.H h.hermitian comp ∧ πR.symm m2 ∈ compSet h.H h.hermitian comp) := by
        simpa only [hMemIff] using hSide
      have hne : πR.symm m1 ≠ πR.symm m2 := by
        rcases hSide' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact fun eq => h2 (eq ▸ h1)
        · exact fun eq => h1 (eq.symm ▸ h2)
      have hOff : h.H (πR.symm m1) (πR.symm m2) = 0 := by
        rcases hSide' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · by_contra hneH; exact h2 (compSet_edge_mem h.hermitian comp _ _ h1 hneH)
        · by_contra hneH
          have hHyx : h.H (πR.symm m2) (πR.symm m1) ≠ 0 := by
            have hEq : h.H (πR.symm m2) (πR.symm m1) = star (h.H (πR.symm m1) (πR.symm m2)) := by
              simpa [Matrix.conjTranspose_apply] using
                (congrFun (congrFun h.hermitian.eq (πR.symm m2)) (πR.symm m1)).symm
            rw [hEq]; exact star_ne_zero.mpr hneH
          exact h1 (compSet_edge_mem h.hermitian comp _ _ h2 hHyx)
      refine eq_tilted_factored_monomialBob_shifted_off_edge_siteBlock_zero ctx h gA_tot gB_R'
        hW0mem πR UR' hUR' hFormR' O m1 m2 hne hOff ?_
      by_cases hCross : (πR.symm m1).1 ≠ (πR.symm m2).1
      · rcases qubit_eq_zero_or_one (πR.symm m1).1 with h1 | h1 <;>
          rcases qubit_eq_zero_or_one (πR.symm m2).1 with h2 | h2
        · exact (hCross (h1.trans h2.symm)).elim
        · rw [h1, h2]; exact hNotP01
        · rw [h1, h2]; exact hNotP10
        · exact (hCross (h1.trans h2.symm)).elim
      · push_neg at hCross
        have hm1_c1 : (πR.symm m1).1 = c1 := by
          rcases hSide' with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact (Finset.mem_filter.mp (hSub h1)).2
          · exact hCross.trans (Finset.mem_filter.mp (hSub h2)).2
        have hm2_c1 : (πR.symm m2).1 = c1 := hCross.symm.trans hm1_c1
        rw [hm1_c1, hm2_c1]; exact hNotPc1
    obtain ⟨Q, d, t, hQH, hQI, hQT, hQmap, hQForm, _⟩ :=
      eq_tilted_factored_monomialBob_subset_comm_gives_strictB2L_proj ctx h gA_tot gB_R' hgAU
        hW0mem πR UR' hUR' hFormR' (compSet h.H h.hermitian comp) hCut
    have hLt : (compSet h.H h.hermitian comp).card < h.edgeCount := by omega
    have ht0 := strictB2L_proj_t_zero_of_trace_lt_edgeCount ctx h Q d t hQH hQI hQForm _ hQT hLt
    obtain ⟨S, hSc, hSeq⟩ := diag_proj_eq_mediatorSupportProj Q d hQI
      (by simpa [ht0] using hQForm) _ hQT
    exact ⟨S, hSc, by simpa only [hSeq] using hQmap⟩
  have hLiftA (T : Finset (Bus B)) : wholeCompProj T = localLiftA (siteSupport T) := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    by_cases hb : b1 = b2 <;> by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
      simp [wholeCompProj, localLiftA, agLayout, siteSupport, mediatorSupportProj,
        Matrix.kroneckerMap_apply, ha, hb, hm]
  have hMapR := localLiftB_monomial_conj_wholeCompProj gB_R' πR UR' hUR' hFormR' (orderZeroSet B)
  have hMapA : localLiftA gA_tot * wholeCompProj ((orderZeroSet B).image πR) * (localLiftA gA_tot)ᴴ =
      wholeCompProj S₀ := by
    rw [hLiftA, hLiftA, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul, hS₀map]
  have hMapL := localLiftB_monomial_conj_wholeCompProj gB_L πL UL hUL hFormL S₀
  have hWhole : ctx.T * wholeCompProj (orderZeroSet B) * ctx.Tᴴ = wholeCompProj (S₀.image πL) := by
    rw [hTeq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc (localLiftB gB_L * (localLiftA gA_tot * localLiftB gB_R')) * wholeCompProj (orderZeroSet B) *
          (((localLiftB gB_R')ᴴ * (localLiftA gA_tot)ᴴ) * (localLiftB gB_L)ᴴ)
        = localLiftB gB_L * (localLiftA gA_tot *
            (localLiftB gB_R' * wholeCompProj (orderZeroSet B) * (localLiftB gB_R')ᴴ) *
            (localLiftA gA_tot)ᴴ) * (localLiftB gB_L)ᴴ := by simp only [Matrix.mul_assoc]
      _ = wholeCompProj (S₀.image πL) := by rw [hMapR, hMapA, hMapL]
  exact false_of_strict_b2_orderProj0_bare_bus_image ctx h.H h.diagonal_zero h.nonzero h.kernel
    (S₀.image πL) hWhole

/-- **REGIME-4 (`P00 ∨ P11`) ONE-ORDER ARBITRARY-DEPTH ALTERNATING WORD CLOSURE (`3 ≤ edgeCount`
`hAllSame` OR `2 ≤ edgeCount` `c0`-EDGES, ZERO `ZeroOffPhase` ON THE OTHER ORDER!):**
Upgrades Module #199's pure-Alice / depth-2 `B*A` Regime-4 one-order closures to ALL arbitrary-depth
alternating words `ctx.T = localLiftB gB_L * localCircuit innerLetters` (or with `localLiftB gB_R`
on the right, using `ZeroOffPhaseOnOrder c1` on the factored Alice gate)! -/
theorem false_of_eq_tilted_regime4_oneOrder_arbAlt_uniformBob
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hP : (∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
          (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ))
    (c1 : Qubit)
    (hGeom : (3 ≤ h.edgeCount ∧ ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1) ∨
             (2 ≤ h.edgeCount ∧ ∃ c0 : Qubit, c0 ≠ c1 ∧
               ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = c0 ∧ v.1 = c0))
    (gB_L : SiteGate B) (hgBL : localLiftB gB_L ∈ ctx.G) (hDiagL : HasDiagonalMediatorOrbit gB_L)
    (innerLetters : List (LocalLetter B))
    (hInnerMem : ∀ l ∈ innerLetters, l.toMatrix ∈ ctx.G)
    (hInnerUnifB : ∀ gB : SiteGate B, LocalLetter.siteB gB ∈ innerLetters → IsUniformMonomialBob gB)
    (hT : ctx.T = localLiftB gB_L * localCircuit innerLetters)
    (hZeroC1 : ∀ (gA_tot : SiteGate B) (UB_tot : QMat),
      gA_totᴴ * gA_tot = 1 → UB_totᴴ * UB_tot = 1 →
      localCircuit innerLetters = localLiftA gA_tot * localLiftB (UB_tot ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) →
      ZeroOffPhaseOnOrder ctx h c1 gA_tot) :
    False := by
  have hCount2 : 2 ≤ h.edgeCount := by
    rcases hGeom with ⟨h3, _⟩ | ⟨h2, _⟩ <;> omega
  have hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1 := by
    rcases hGeom with ⟨_, hA⟩ | ⟨_, c0, _, hE⟩
    · exact hA
    · exact fun u v huv => (hE u v huv).1.trans (hE u v huv).2.symm
  have hCount2' : 2 ≤ ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
      (fun x => (compSet h.H h.hermitian x).card = 2)).card := hCount2
  obtain ⟨i1, j1, i2, j2, he1, he2, hDiff⟩ := three_edges_have_two h.H h.hermitian hCount2'
  have hKswap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ k, X k k = 0) ∧ (h.H * X).trace = 0 :=
    fun X => (swap_kernel ctx X).trans (h.kernel X)
  have hgBL_swap : localLiftA gB_L ∈ ctx.swap.G := (liftA_mem_swap_iff ctx gB_L).mpr hgBL
  have hgBLU : gB_Lᴴ * gB_L = 1 := localLiftA_unitary_left gB_L (ctx.swap.hG_unit _ hgBL_swap).1
  obtain ⟨πL, UL, hUL, hFormL⟩ := monomial_columns_of_empty_split gB_L hgBLU
    (siteA_monomial_of_two_edges ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero hKswap
      i1 j1 i2 j2 he1 he2 hDiff gB_L hgBL_swap hDiagL)
  obtain ⟨gA_tot, UB_tot, hgAU, hUBU, hFac⟩ :=
    localCircuit_factor_uniformBob ctx innerLetters hInnerMem hInnerUnifB
  have hZC1 : ZeroOffPhaseOnOrder ctx h c1 gA_tot := hZeroC1 gA_tot UB_tot hgAU hUBU hFac
  have hInnerInG : localCircuit innerLetters ∈ ctx.G := by
    clear hFac hT hInnerUnifB hZeroC1 hZC1
    induction innerLetters with
    | nil => exact ctx.hG_one
    | cons l r ih =>
      simp only [localCircuit]
      exact ctx.hG_mul _ (ih fun x hx => hInnerMem x (List.mem_cons_of_mem l hx))
        _ (hInnerMem l (List.mem_cons_self ..))
  have hW0mem : localLiftA gA_tot * localLiftB (UB_tot ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) ∈ ctx.G := by
    rw [← hFac]; exact hInnerInG
  have hFormId : ∀ b' j b i, (UB_tot ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) (b', j) (b, i) =
      if j = (Equiv.refl (Bus B)) i then UB_tot b' b else 0 := by
    intro b' j b i
    by_cases hji : j = i <;> simp [Matrix.kroneckerMap_apply, hji]
  have hNotP01 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ :=
    eq_tilted_not_P01_of_P00_or_P11 ctx hP
  have hNotP10 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ := by
    intro w hw
    have hAdj := congrArg Matrix.conjTranspose hw
    have hZ : (pauliZ : QMat)ᴴ = pauliZ := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ, Matrix.conjTranspose_apply]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, hZ, Matrix.mul_assoc] at hAdj
    exact hNotP01 (star w) (by simpa only [Matrix.mul_assoc] using hAdj)
  have hImgId (T : Finset (Bus B)) : T.image (Equiv.refl (Bus B)) = T := by ext x; simp
  obtain ⟨S₀, _, hS₀map⟩ :
      ∃ S₀ : Finset (Bus B), S₀.card = (orderZeroSet B).card ∧
        gA_tot * siteSupport (orderZeroSet B) * gA_totᴴ = siteSupport S₀ := by
    have hRes := bare_image_of_ordSet_comp_bare_shifted h hAllSame gA_tot hgAU (Equiv.refl (Bus B)) c1 ?_
    · simpa only [hImgId] using hRes
    · intro comp hSub
      have hCut : ∀ (O : QMat) (m1 m2 : Bus B),
          (m1 ∈ (compSet h.H h.hermitian comp).image (Equiv.refl (Bus B)) ∧
            m2 ∉ (compSet h.H h.hermitian comp).image (Equiv.refl (Bus B)) ∨
           m1 ∉ (compSet h.H h.hermitian comp).image (Equiv.refl (Bus B)) ∧
            m2 ∈ (compSet h.H h.hermitian comp).image (Equiv.refl (Bus B))) →
          siteBlock (gA_totᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA_tot) m1 m2 = 0 := by
        intro O m1 m2 hSide
        rw [hImgId] at hSide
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
        · refine eq_tilted_factored_monomialBob_shifted_off_edge_siteBlock_zero ctx h gA_tot
            (UB_tot ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) hW0mem (Equiv.refl (Bus B)) (fun _ => UB_tot)
            (fun _ => hUBU) hFormId O m1 m2 hne hOff ?_
          rcases qubit_eq_zero_or_one m1.1 with h1 | h1 <;> rcases qubit_eq_zero_or_one m2.1 with h2 | h2
          · exact (hCross (h1.trans h2.symm)).elim
          · simp [h1, h2]; exact hNotP01
          · simp [h1, h2]; exact hNotP10
          · exact (hCross (h1.trans h2.symm)).elim
        · push_neg at hCross
          have hm1_c1 : m1.1 = c1 := by
            rcases hSide with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact (Finset.mem_filter.mp (hSub h1)).2
            · exact hCross.trans (Finset.mem_filter.mp (hSub h2)).2
          exact hZC1 O m1 m2 hm1_c1 (hCross.symm.trans hm1_c1) hne hOff
      obtain ⟨Q, d, t, hQH, hQI, hQT, hQmap, hQForm, _⟩ :=
        eq_tilted_factored_monomialBob_subset_comm_gives_strictB2L_proj ctx h gA_tot
          (UB_tot ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) hgAU hW0mem (Equiv.refl (Bus B)) (fun _ => UB_tot)
          (fun _ => hUBU) hFormId (compSet h.H h.hermitian comp) hCut
      have hLt : (compSet h.H h.hermitian comp).card < h.edgeCount := by
        rcases hGeom with ⟨h3, _⟩ | ⟨h2, c0, hc01, hEdgesInC0⟩
        · exact lt_of_le_of_lt (h.small comp) (by omega)
        · have hCard1 : (compSet h.H h.hermitian comp).card = 1 := by
            obtain ⟨x, hx⟩ := Quotient.exists_rep comp
            have hxIn : x ∈ compSet h.H h.hermitian comp := by
              rw [← hx]; exact compSet_mem_self h.hermitian x
            have hEqSing : compSet h.H h.hermitian comp = {x} := by
              ext y; simp only [Finset.mem_singleton]
              constructor
              · intro hy
                have hRel : graphReach h.H x y :=
                  Quotient.exact ((Finset.mem_filter.mp hxIn).2.trans (Finset.mem_filter.mp hy).2.symm)
                have hEq : ∀ u v : Bus B, graphReach h.H u v → u.1 = c1 → u = v := by
                  intro u v hR hu
                  induction hR with
                  | refl => rfl
                  | tail _ hstep ih =>
                    exact (hc01 ((hEdgesInC0 _ _ hstep.2).1.symm.trans (ih ▸ hu))).elim
                exact (hEq x y hRel (Finset.mem_filter.mp (hSub hxIn)).2).symm
              · intro hy; exact hy ▸ hxIn
            rw [hEqSing, Finset.card_singleton]
          omega
      have ht0 := strictB2L_proj_t_zero_of_trace_lt_edgeCount ctx h Q d t hQH hQI hQForm _ hQT hLt
      obtain ⟨S, hSc, hSeq⟩ := diag_proj_eq_mediatorSupportProj Q d hQI
        (by simpa [ht0] using hQForm) _ hQT
      exact ⟨S, hSc, by simpa only [hSeq] using hQmap⟩
  have hLiftA (T : Finset (Bus B)) : wholeCompProj T = localLiftA (siteSupport T) := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    by_cases hb : b1 = b2 <;> by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
      simp [wholeCompProj, localLiftA, agLayout, siteSupport, mediatorSupportProj,
        Matrix.kroneckerMap_apply, ha, hb, hm]
  have hMapId := localLiftB_monomial_conj_wholeCompProj (UB_tot ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))
    (Equiv.refl (Bus B)) (fun _ => UB_tot) (fun _ => hUBU) hFormId (orderZeroSet B)
  rw [hImgId] at hMapId
  have hMapA : localLiftA gA_tot * wholeCompProj (orderZeroSet B) * (localLiftA gA_tot)ᴴ =
      wholeCompProj S₀ := by
    rw [hLiftA, hLiftA, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul, hS₀map]
  have hMapL := localLiftB_monomial_conj_wholeCompProj gB_L πL UL hUL hFormL S₀
  have hWhole : ctx.T * wholeCompProj (orderZeroSet B) * ctx.Tᴴ = wholeCompProj (S₀.image πL) := by
    rw [hT, hFac, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc (localLiftB gB_L * (localLiftA gA_tot * localLiftB (UB_tot ⊗ₖ (1 : CMatrix (Bus B) (Bus B))))) *
          wholeCompProj (orderZeroSet B) *
          (((localLiftB (UB_tot ⊗ₖ (1 : CMatrix (Bus B) (Bus B))))ᴴ * (localLiftA gA_tot)ᴴ) * (localLiftB gB_L)ᴴ)
        = localLiftB gB_L * (localLiftA gA_tot *
            (localLiftB (UB_tot ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * wholeCompProj (orderZeroSet B) *
              (localLiftB (UB_tot ⊗ₖ (1 : CMatrix (Bus B) (Bus B))))ᴴ) *
            (localLiftA gA_tot)ᴴ) * (localLiftB gB_L)ᴴ := by simp only [Matrix.mul_assoc]
      _ = wholeCompProj (S₀.image πL) := by rw [hMapId, hMapA, hMapL]
  exact false_of_strict_b2_orderProj0_bare_bus_image ctx h.H h.diagonal_zero h.nonzero h.kernel
    (S₀.image πL) hWhole

end Section2FactoredAlternatingWords

/-! ## Section 3: Exact `D^k * localLiftA g` Full-`sliceB` Intertwining & Bob-Weighted Regime-3 Dual Closure -/

section Section3Regime3BobWeightedDual

/-- Bob-weighted order-zero cross dual: generalizes `orderZeroCrossDual` (`MB = 1`) to ANY
Bob matrix `MB : QMat` by weighting against `sliceA_r3 ctx.ω.matrix MB`! -/
def orderZeroWeightedDual (ctx : QuantumContext B) (g : SiteGate B) (i j : Bus B) (MB : QMat) : QMat :=
  ∑ m : Bus B, if m.1 = 0 then
    siteBlock g m j * sliceA_r3 ctx.ω.matrix MB * (siteBlock g m i)ᴴ
  else 0

/-- Exact duality identity for `orderZeroWeightedDual`. -/
private lemma trace_orderProj0_siteBlock_weighted_eq_dual
    (ctx : QuantumContext B) (g : SiteGate B) (i j : Bus B) (OA MB : QMat) :
    (siteBlock (gᴴ * (OA ⊗ₖ orderProj (B := B) 0) * g) i j * sliceA_r3 ctx.ω.matrix MB).trace =
    (OA * orderZeroWeightedDual ctx g i j MB).trace := by
  have hBlock :
      siteBlock (gᴴ * (OA ⊗ₖ orderProj (B := B) 0) * g) i j =
      ∑ m : Bus B, if m.1 = 0 then (siteBlock g m i)ᴴ * OA * siteBlock g m j else 0 := by
    ext a b
    simp only [siteBlock, Matrix.sum_apply]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hMid (a' : Qubit) (m : Bus B) :
        (gᴴ * (OA ⊗ₖ orderProj (B := B) 0)) (a, i) (a', m) =
          if m.1 = 0 then ∑ a'' : Qubit, star (g (a'', m) (a, i)) * OA a'' a' else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      by_cases hm : m.1 = 0
      · simp only [hm, ↓reduceIte]
        refine Finset.sum_congr rfl fun a'' _ => ?_
        rw [Finset.sum_eq_single m]
        · simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, orderProj, hm]
        · intro m' _ hm'; simp [Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply_ne _ hm']
        · intro hm'; exact (hm' (Finset.mem_univ m)).elim
      · simp only [hm, ↓reduceIte]
        refine Finset.sum_eq_zero fun a'' _ => Finset.sum_eq_zero fun m' _ => ?_
        by_cases h1 : m' = m
        · subst h1; simp [Matrix.kroneckerMap_apply, orderProj, hm]
        · simp [Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply_ne _ h1]
    simp_rw [hMid]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m.1 = 0
    · simp only [hm, ↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    · simp [hm]
  rw [hBlock, Matrix.sum_mul, Matrix.trace_sum, orderZeroWeightedDual, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m.1 = 0
  · simp only [hm, ↓reduceIte]
    calc ((siteBlock g m i)ᴴ * OA * siteBlock g m j * sliceA_r3 ctx.ω.matrix MB).trace
        = ((siteBlock g m i)ᴴ * (OA * (siteBlock g m j * sliceA_r3 ctx.ω.matrix MB))).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((OA * (siteBlock g m j * sliceA_r3 ctx.ω.matrix MB)) * (siteBlock g m i)ᴴ).trace :=
          Matrix.trace_mul_comm _ _
      _ = (OA * (siteBlock g m j * sliceA_r3 ctx.ω.matrix MB * (siteBlock g m i)ᴴ)).trace := by
          simp only [Matrix.mul_assoc]
  · simp [hm]

/-- Helper: trace evaluation of `D^k * localLiftA g` on `E_{v, u}` (ALL 4 REGIMES!). -/
private lemma trace_D_pow_mul_localLiftA_single
    (ctx : QuantumContext B) (g : SiteGate B) (k : ℕ) (u v : Bus B) (OA OB : QMat) :
    ((OA ⊗ₖ OB) * partialTraceRight
      (((sharedTemporalOp ctx.LA ctx.LB) ^ k * localLiftA g) *
        (ctx.ω.matrix ⊗ₖ Matrix.single v u (1 : ℂ)) *
        ((sharedTemporalOp ctx.LA ctx.LB) ^ k * localLiftA g)ᴴ)).trace =
    (siteBlock (gᴴ * ((((ctx.LA 0) ^ k)ᴴ * OA * ((ctx.LA 0) ^ k)) ⊗ₖ orderProj (B := B) 0) * g) u v *
      sliceA_r3 ctx.ω.matrix (((ctx.LB 0) ^ k)ᴴ * OB * ((ctx.LB 0) ^ k))).trace +
    (siteBlock (gᴴ * ((((ctx.LA 1) ^ k)ᴴ * OA * ((ctx.LA 1) ^ k)) ⊗ₖ orderProj (B := B) 1) * g) u v *
      sliceA_r3 ctx.ω.matrix (((ctx.LB 1) ^ k)ᴴ * OB * ((ctx.LB 1) ^ k))).trace := by
  let D : Gate (Bus B) := sharedTemporalOp ctx.LA ctx.LB
  have hDpow : D ^ k = sharedTemporalOp (fun c => (ctx.LA c) ^ k) (fun c => (ctx.LB c) ^ k) := by
    induction k with
    | zero =>
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      simp only [pow_zero, sharedTemporalOp_entry, Matrix.one_apply, Prod.mk.injEq]
      by_cases hm : m1 = m2 <;> by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [hm, ha, hb]
    | succ n ih =>
      rw [pow_succ, ih]
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hStep (p : Path) :
          (∑ m : Bus B,
            sharedTemporalOp (fun c => (ctx.LA c) ^ n) (fun c => (ctx.LB c) ^ n) ((a1, b1), m1) (p, m) *
              D (p, m) ((a2, b2), m2)) =
          sharedTemporalOp (fun c => (ctx.LA c) ^ n) (fun c => (ctx.LB c) ^ n) ((a1, b1), m1) (p, m1) *
            D (p, m1) ((a2, b2), m2) := by
        rw [Finset.sum_eq_single m1]
        · intro m' _ hm'; simp [sharedTemporalOp_entry, Ne.symm hm']
        · intro hm'; exact (hm' (Finset.mem_univ m1)).elim
      simp_rw [hStep]
      simp only [Fintype.sum_prod_type, D, sharedTemporalOp_entry]
      by_cases hm : m1 = m2
      · subst hm
        simp only [↓reduceIte, pow_succ, Matrix.kroneckerMap_apply, Matrix.mul_apply,
          Fin.sum_univ_two]
        ring
      · simp [hm]
  let OA0 : QMat := ((ctx.LA 0) ^ k)ᴴ * OA * ((ctx.LA 0) ^ k)
  let OA1 : QMat := ((ctx.LA 1) ^ k)ᴴ * OA * ((ctx.LA 1) ^ k)
  let OB0 : QMat := ((ctx.LB 0) ^ k)ᴴ * OB * ((ctx.LB 0) ^ k)
  let OB1 : QMat := ((ctx.LB 1) ^ k)ᴴ * OB * ((ctx.LB 1) ^ k)
  have hDconj :
      (D ^ k)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (D ^ k) =
        ((OA0 ⊗ₖ OB0) ⊗ₖ orderProj (B := B) 0) + ((OA1 ⊗ₖ OB1) ⊗ₖ orderProj (B := B) 1) := by
    rw [hDpow]
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hMid (p : Path) (m : Bus B) :
        (((sharedTemporalOp (fun c => (ctx.LA c) ^ k) (fun c => (ctx.LB c) ^ k) : Gate (Bus B)))ᴴ *
          ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((a1, b1), m1) (p, m) =
        if m1 = m then
          ∑ a' : Qubit, ∑ b' : Qubit,
            star (((ctx.LA m1.1) ^ k) a' a1) * star (((ctx.LB m1.1) ^ k) b' b1) *
              (OA a' p.1 * OB b' p.2)
        else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      conv_lhs => rw [Fintype.sum_prod_type]
      by_cases hm : m1 = m
      · subst hm
        simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_eq_single m1]
        · simp [Matrix.conjTranspose_apply, sharedTemporalOp_entry, Matrix.kroneckerMap_apply]
        · intro m' _ hm'; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hm']
        · intro hm'; exact (hm' (Finset.mem_univ m1)).elim
      · simp only [hm, ↓reduceIte]
        refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun m' _ => ?_
        by_cases h1 : m' = m
        · subst h1; simp [Matrix.conjTranspose_apply, sharedTemporalOp_entry, Ne.symm hm]
        · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne h1]
    simp_rw [hMid]
    conv_lhs => rw [Fintype.sum_prod_type]
    have hInner (a' b' : Qubit) :
        (∑ m : Bus B,
          (if m1 = m then ∑ a'' : Qubit, ∑ b'' : Qubit,
            star (((ctx.LA m1.1) ^ k) a'' a1) * star (((ctx.LB m1.1) ^ k) b'' b1) * (OA a'' a' * OB b'' b')
          else 0) * sharedTemporalOp (fun c => (ctx.LA c) ^ k) (fun c => (ctx.LB c) ^ k) ((a', b'), m) ((a2, b2), m2)) =
        if m1 = m2 then
          (∑ a'' : Qubit, ∑ b'' : Qubit,
            star (((ctx.LA m1.1) ^ k) a'' a1) * star (((ctx.LB m1.1) ^ k) b'' b1) * (OA a'' a' * OB b'' b')) *
          (((ctx.LA m2.1) ^ k) a' a2 * ((ctx.LB m2.1) ^ k) b' b2)
        else 0 := by
      rw [Finset.sum_eq_single m1]
      · by_cases hm : m1 = m2
        · subst hm; simp [sharedTemporalOp_entry]
        · simp [sharedTemporalOp_entry, hm]
      · intro m _ hm; simp [Ne.symm hm]
      · intro hm; exact (hm (Finset.mem_univ m1)).elim
    simp_rw [hInner]
    by_cases hm : m1 = m2
    · subst hm
      have hProd :
          (∑ a' : Qubit, ∑ b' : Qubit,
            (∑ a'' : Qubit, ∑ b'' : Qubit,
              star (((ctx.LA m1.1) ^ k) a'' a1) * star (((ctx.LB m1.1) ^ k) b'' b1) * (OA a'' a' * OB b'' b')) *
            (((ctx.LA m1.1) ^ k) a' a2 * ((ctx.LB m1.1) ^ k) b' b2)) =
          (((ctx.LA m1.1) ^ k)ᴴ * OA * ((ctx.LA m1.1) ^ k)) a1 a2 *
          (((ctx.LB m1.1) ^ k)ᴴ * OB * ((ctx.LB m1.1) ^ k)) b1 b2 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
        ring
      simp only [↓reduceIte]
      rw [hProd]
      rcases qubit_eq_zero_or_one m1.1 with hc | hc
      · simp [OA0, OA1, OB0, OB1, hc, orderProj, Matrix.kroneckerMap_apply]
      · simp [OA0, OA1, OB0, OB1, hc, orderProj, Matrix.kroneckerMap_apply]
    · simp [hm, orderProj, Matrix.kroneckerMap_apply]
  have hTerm (OAc OBc : QMat) (c : Qubit) :
      (((localLiftA g)ᴴ * ((OAc ⊗ₖ OBc) ⊗ₖ orderProj (B := B) c) * localLiftA g) *
        (ctx.ω.matrix ⊗ₖ Matrix.single v u (1 : ℂ))).trace =
      (siteBlock (gᴴ * (OAc ⊗ₖ orderProj (B := B) c) * g) u v * sliceA_r3 ctx.ω.matrix OBc).trace := by
    have hEntry (a1 b1 a2 b2 : Qubit) :
        ((localLiftA g)ᴴ * ((OAc ⊗ₖ OBc) ⊗ₖ orderProj (B := B) c) * localLiftA g) ((a1, b1), u) ((a2, b2), v) =
          siteBlock (gᴴ * (OAc ⊗ₖ orderProj (B := B) c) * g) u v a1 a2 * OBc b1 b2 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hMid (p : Path) (m : Bus B) :
          ((localLiftA g)ᴴ * ((OAc ⊗ₖ OBc) ⊗ₖ orderProj (B := B) c)) ((a1, b1), u) (p, m) =
            (∑ a' : Qubit, star (g (a', m) (a1, u)) * (if m.1 = c then OAc a' p.1 else 0)) * OBc b1 p.2 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        conv_lhs => rw [Fintype.sum_prod_type]
        have hStepB (a' : Qubit) :
            (∑ b' : Qubit, ∑ m' : Bus B,
              (localLiftA g)ᴴ ((a1, b1), u) ((a', b'), m') *
                ((OAc ⊗ₖ OBc) ⊗ₖ orderProj (B := B) c) ((a', b'), m') (p, m)) =
            ∑ m' : Bus B,
              (localLiftA g)ᴴ ((a1, b1), u) ((a', b1), m') *
                ((OAc ⊗ₖ OBc) ⊗ₖ orderProj (B := B) c) ((a', b1), m') (p, m) := by
          rw [Finset.sum_eq_single b1]
          · intro b' _ hb'; refine Finset.sum_eq_zero fun m' _ => by
              simp [Matrix.conjTranspose_apply, localLiftA, agLayout, Matrix.submatrix_apply,
                Matrix.kroneckerMap_apply, Matrix.one_apply_ne hb']
          · intro hb'; exact (hb' (Finset.mem_univ b1)).elim
        simp_rw [hStepB]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single m]
        · by_cases hm : m.1 = c
          · simp [Matrix.conjTranspose_apply, localLiftA, agLayout, Matrix.kroneckerMap_apply,
              orderProj, hm]; ring
          · simp [Matrix.conjTranspose_apply, localLiftA, agLayout, Matrix.kroneckerMap_apply,
              orderProj, hm]
        · intro m' _ hm'; simp [Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply_ne _ hm']
        · intro hm'; exact (hm' (Finset.mem_univ m)).elim
      simp_rw [hMid]
      conv_lhs => rw [Fintype.sum_prod_type]
      have hStepB2 (a'' : Qubit) :
          (∑ b'' : Qubit, ∑ m : Bus B,
            (∑ a' : Qubit, star (g (a', m) (a1, u)) * (if m.1 = c then OAc a' a'' else 0)) * OBc b1 b'' *
              localLiftA g ((a'', b''), m) ((a2, b2), v)) =
          ∑ m : Bus B,
            (∑ a' : Qubit, star (g (a', m) (a1, u)) * (if m.1 = c then OAc a' a'' else 0)) * OBc b1 b2 *
              localLiftA g ((a'', b2), m) ((a2, b2), v) := by
        rw [Finset.sum_eq_single b2]
        · intro b'' _ hb''; refine Finset.sum_eq_zero fun m _ => by
            simp [localLiftA, agLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
              Matrix.one_apply_ne hb'']
        · intro hb''; exact (hb'' (Finset.mem_univ b2)).elim
      simp_rw [hStepB2]
      rw [siteBlock, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a'' _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hL :
          (gᴴ * (OAc ⊗ₖ orderProj (B := B) c)) (a1, u) (a'', m) =
            ∑ a' : Qubit, star (g (a', m) (a1, u)) * (if m.1 = c then OAc a' a'' else 0) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single m]
        · by_cases hm : m.1 = c <;>
            simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, orderProj, hm]
        · intro m' _ hm'; simp [Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply_ne _ hm']
        · intro hm'; exact (hm' (Finset.mem_univ m)).elim
      simp only [localLiftA, agLayout, Matrix.submatrix_apply, Equiv.coe_fn_mk,
        Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, hL]
      ring
    have hBus :
        (∑ p : Path, ∑ m : Bus B,
          (((localLiftA g)ᴴ * ((OAc ⊗ₖ OBc) ⊗ₖ orderProj (B := B) c) * localLiftA g) *
            (ctx.ω.matrix ⊗ₖ Matrix.single v u (1 : ℂ))) (p, m) (p, m)) =
        ∑ p : Path, ∑ q : Path,
          ((localLiftA g)ᴴ * ((OAc ⊗ₖ OBc) ⊗ₖ orderProj (B := B) c) * localLiftA g) (p, u) (q, v) *
            ctx.ω.matrix q p := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single u]
      · rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single v]
        · simp [Matrix.kroneckerMap_apply]
        · intro n _ hn; simp [Matrix.kroneckerMap_apply, Ne.symm hn]
        · intro hn; exact (hn (Finset.mem_univ v)).elim
      · intro m _ hm
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun n _ => by
          simp [Matrix.kroneckerMap_apply, Ne.symm hm]
      · intro hm; exact (hm (Finset.mem_univ u)).elim
    conv_lhs => rw [Matrix.trace, Fintype.sum_prod_type]; simp only [Matrix.diag_apply]
    rw [hBus]
    let MA : QMat := siteBlock (gᴴ * (OAc ⊗ₖ orderProj (B := B) c) * g) u v
    simp only [Fintype.sum_prod_type, hEntry]
    change (∑ a1 : Qubit, ∑ b1 : Qubit, ∑ a2 : Qubit, ∑ b2 : Qubit,
        MA a1 a2 * OBc b1 b2 * ctx.ω.matrix (a2, b2) (a1, b1)) =
      (MA * sliceA_r3 ctx.ω.matrix OBc).trace
    conv_rhs =>
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, sliceA_r3, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring
  let W : Gate (Bus B) := D ^ k * localLiftA g
  have hCycle :
      ((OA ⊗ₖ OB) * partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single v u (1 : ℂ)) * Wᴴ)).trace =
      ((Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W) *
        (ctx.ω.matrix ⊗ₖ Matrix.single v u (1 : ℂ))).trace := by
    rw [trace_mul_partialTraceRight]
    calc (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (W * (ctx.ω.matrix ⊗ₖ Matrix.single v u (1 : ℂ)) * Wᴴ)).trace
        = (Wᴴ * (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (W * (ctx.ω.matrix ⊗ₖ Matrix.single v u (1 : ℂ))))).trace := by
          rw [← Matrix.mul_assoc (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))), Matrix.trace_mul_comm]
      _ = ((Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W) *
          (ctx.ω.matrix ⊗ₖ Matrix.single v u (1 : ℂ))).trace := by simp only [Matrix.mul_assoc]
  rw [hCycle]
  have hSplit :
      Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W =
      ((localLiftA g)ᴴ * ((OA0 ⊗ₖ OB0) ⊗ₖ orderProj (B := B) 0) * localLiftA g) +
      ((localLiftA g)ᴴ * ((OA1 ⊗ₖ OB1) ⊗ₖ orderProj (B := B) 1) * localLiftA g) := by
    calc Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W
        = (localLiftA g)ᴴ * ((D ^ k)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D ^ k) * localLiftA g := by
          simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (localLiftA g)ᴴ * (((OA0 ⊗ₖ OB0) ⊗ₖ orderProj (B := B) 0) + ((OA1 ⊗ₖ OB1) ⊗ₖ orderProj (B := B) 1)) *
            localLiftA g := by rw [hDconj]
      _ = _ := by rw [Matrix.mul_add, Matrix.add_mul]
  rw [hSplit, Matrix.add_mul, Matrix.trace_add, hTerm OA0 OB0 0, hTerm OA1 OB1 1]

private lemma unitary_pow (U : QMat) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (k : ℕ) :
    (U ^ k)ᴴ * U ^ k = 1 ∧ U ^ k * (U ^ k)ᴴ = 1 := by
  induction k with
  | zero => simp
  | succ n ih =>
    constructor
    · rw [pow_succ, Matrix.conjTranspose_mul]
      calc Uᴴ * (U ^ n)ᴴ * (U ^ n * U)
          = Uᴴ * (((U ^ n)ᴴ * U ^ n) * U) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [ih.1, Matrix.one_mul, hU.1]
    · rw [pow_succ, Matrix.conjTranspose_mul]
      calc U ^ n * U * (Uᴴ * (U ^ n)ᴴ)
          = U ^ n * ((U * Uᴴ) * (U ^ n)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hU.2, Matrix.one_mul, ih.2]

omit [Nonempty B] in
private lemma group_pow_mem {G : Set (Gate (Bus B))}
    (hOne : (1 : Gate (Bus B)) ∈ G)
    (hMul : ∀ X ∈ G, ∀ Y ∈ G, X * Y ∈ G)
    {D : Gate (Bus B)} (hD : D ∈ G) (k : ℕ) : D ^ k ∈ G := by
  induction k with
  | zero => simpa using hOne
  | succ n ih => rw [pow_succ]; exact hMul _ ih _ hD

/-- **UNIVERSAL `D^k * localLiftA g` FULL-`sliceB` INTERTWINING IDENTITY (ALL 4 REGIMES!):**
For ANY `g ∈ ctx.G`, ANY off-edge pair `u ≠ v` (`h.H u v = 0`), ANY `k : ℕ`, and ANY `OA, OB : QMat`:
`(B^{(0)}_{u,v}(g, OA) * sliceA(UB_kᴴ * OB * UB_k)).trace = (B^{(0)}_{u,v}(g, UA_k * OA * UA_kᴴ) * sliceA(OB)).trace`,
where `UA_k := ((ctx.LA 1)^k)ᴴ * (ctx.LA 0)^k` and `UB_k := ((ctx.LB 1)^k)ᴴ * (ctx.LB 0)^k`! -/
theorem eq_tilted_D_pow_mul_localLiftA_intertwine
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (u v : Bus B) (huv : u ≠ v) (hOff : h.H u v = 0)
    (k : ℕ) (OA OB : QMat) :
    (siteBlock (gᴴ * (OA ⊗ₖ orderProj (B := B) 0) * g) u v *
      sliceA_r3 ctx.ω.matrix ((((ctx.LB 1) ^ k)ᴴ * ((ctx.LB 0) ^ k))ᴴ * OB *
        (((ctx.LB 1) ^ k)ᴴ * ((ctx.LB 0) ^ k)))).trace =
    (siteBlock (gᴴ * (((((ctx.LA 1) ^ k)ᴴ * ((ctx.LA 0) ^ k)) * OA *
        (((ctx.LA 1) ^ k)ᴴ * ((ctx.LA 0) ^ k))ᴴ) ⊗ₖ orderProj (B := B) 0) * g) u v *
      sliceA_r3 ctx.ω.matrix OB).trace := by
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single v u (1 : ℂ)) := by
    rw [h.kernel]
    refine ⟨fun m => ?_, ?_⟩
    · simp only [Matrix.single_apply]
      by_cases h1 : v = m
      · subst h1; simp [huv]
      · simp [h1]
    · simpa [Matrix.trace_mul_single] using hOff
  have hDpowMem : (sharedTemporalOp ctx.LA ctx.LB) ^ k ∈ ctx.G :=
    group_pow_mem ctx.hG_one ctx.hG_mul ctx.hD_mem k
  have hLAk (c : Qubit) : ((ctx.LA c) ^ k)ᴴ * (ctx.LA c) ^ k = 1 ∧ (ctx.LA c) ^ k * ((ctx.LA c) ^ k)ᴴ = 1 :=
    unitary_pow (ctx.LA c) (ctx.hLA_unit c) k
  have hLBk (c : Qubit) : ((ctx.LB c) ^ k)ᴴ * (ctx.LB c) ^ k = 1 ∧ (ctx.LB c) ^ k * ((ctx.LB c) ^ k)ᴴ = 1 :=
    unitary_pow (ctx.LB c) (ctx.hLB_unit c) k
  have hSumZero (X Y : QMat) :
      (siteBlock (gᴴ * (X ⊗ₖ orderProj (B := B) 0) * g) u v * sliceA_r3 ctx.ω.matrix Y).trace +
      (siteBlock (gᴴ * (X ⊗ₖ orderProj (B := B) 1) * g) u v * sliceA_r3 ctx.ω.matrix Y).trace = 0 := by
    have hAnn0 := (ctx.hAnn _ hg _ hKer).1
    have h0 := trace_D_pow_mul_localLiftA_single ctx g 0 u v X Y
    simp only [pow_zero, Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one] at h0
    rw [hAnn0, Matrix.mul_zero, Matrix.trace_zero] at h0
    exact h0.symm
  let OA' : QMat := ((ctx.LA 0) ^ k) * OA * ((ctx.LA 0) ^ k)ᴴ
  let OB' : QMat := ((ctx.LB 1) ^ k) * OB * ((ctx.LB 1) ^ k)ᴴ
  have hAnnK := (ctx.hAnn _ (ctx.hG_mul _ hDpowMem _ hg) _ hKer).1
  have hK := trace_D_pow_mul_localLiftA_single ctx g k u v OA' OB'
  rw [hAnnK, Matrix.mul_zero, Matrix.trace_zero] at hK
  have hOA0 : ((ctx.LA 0) ^ k)ᴴ * OA' * ((ctx.LA 0) ^ k) = OA := by
    calc ((ctx.LA 0) ^ k)ᴴ * (((ctx.LA 0) ^ k) * OA * ((ctx.LA 0) ^ k)ᴴ) * ((ctx.LA 0) ^ k)
        = (((ctx.LA 0) ^ k)ᴴ * ((ctx.LA 0) ^ k)) * OA * (((ctx.LA 0) ^ k)ᴴ * ((ctx.LA 0) ^ k)) := by
          simp only [Matrix.mul_assoc]
      _ = OA := by rw [(hLAk 0).1, Matrix.one_mul, Matrix.mul_one]
  have hOB1 : ((ctx.LB 1) ^ k)ᴴ * OB' * ((ctx.LB 1) ^ k) = OB := by
    calc ((ctx.LB 1) ^ k)ᴴ * (((ctx.LB 1) ^ k) * OB * ((ctx.LB 1) ^ k)ᴴ) * ((ctx.LB 1) ^ k)
        = (((ctx.LB 1) ^ k)ᴴ * ((ctx.LB 1) ^ k)) * OB * (((ctx.LB 1) ^ k)ᴴ * ((ctx.LB 1) ^ k)) := by
          simp only [Matrix.mul_assoc]
      _ = OB := by rw [(hLBk 1).1, Matrix.one_mul, Matrix.mul_one]
  have hOA1 : ((ctx.LA 1) ^ k)ᴴ * OA' * ((ctx.LA 1) ^ k) =
      (((ctx.LA 1) ^ k)ᴴ * ((ctx.LA 0) ^ k)) * OA * (((ctx.LA 1) ^ k)ᴴ * ((ctx.LA 0) ^ k))ᴴ := by
    simp only [OA', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hOB0 : ((ctx.LB 0) ^ k)ᴴ * OB' * ((ctx.LB 0) ^ k) =
      (((ctx.LB 1) ^ k)ᴴ * ((ctx.LB 0) ^ k))ᴴ * OB * (((ctx.LB 1) ^ k)ᴴ * ((ctx.LB 0) ^ k)) := by
    simp only [OB', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hOA0, hOB1, hOA1, hOB0] at hK
  have hSz := hSumZero ((((ctx.LA 1) ^ k)ᴴ * ((ctx.LA 0) ^ k)) * OA *
    (((ctx.LA 1) ^ k)ᴴ * ((ctx.LA 0) ^ k))ᴴ) OB
  linear_combination -hK - hSz

/-- **BOB-WEIGHTED ORDER-ZERO CROSS DUAL COMMUTANT LAW (ALL 4 REGIMES!):**
For ANY `g ∈ ctx.G`, ANY off-edge pair `u ≠ v` (`h.H u v = 0`), ANY `k : ℕ`, and ANY Bob matrix
`MB : QMat` commuting with `UB_k := ((ctx.LB 1)^k)ᴴ * (ctx.LB 0)^k`, the Bob-weighted dual
`orderZeroWeightedDual ctx g u v MB` commutes with `UA_k := ((ctx.LA 1)^k)ᴴ * (ctx.LA 0)^k`! -/
theorem eq_tilted_orderZeroWeightedDual_comm_clock_pow
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (u v : Bus B) (huv : u ≠ v) (hOff : h.H u v = 0)
    (k : ℕ) (MB : QMat)
    (hCommB : Commute MB (((ctx.LB 1) ^ k)ᴴ * ((ctx.LB 0) ^ k))) :
    Commute (orderZeroWeightedDual ctx g u v MB) (((ctx.LA 1) ^ k)ᴴ * ((ctx.LA 0) ^ k)) := by
  let UAk : QMat := ((ctx.LA 1) ^ k)ᴴ * ((ctx.LA 0) ^ k)
  let UBk : QMat := ((ctx.LB 1) ^ k)ᴴ * ((ctx.LB 0) ^ k)
  have hLAk (c : Qubit) : ((ctx.LA c) ^ k)ᴴ * (ctx.LA c) ^ k = 1 ∧ (ctx.LA c) ^ k * ((ctx.LA c) ^ k)ᴴ = 1 :=
    unitary_pow (ctx.LA c) (ctx.hLA_unit c) k
  have hLBk (c : Qubit) : ((ctx.LB c) ^ k)ᴴ * (ctx.LB c) ^ k = 1 ∧ (ctx.LB c) ^ k * ((ctx.LB c) ^ k)ᴴ = 1 :=
    unitary_pow (ctx.LB c) (ctx.hLB_unit c) k
  have hUAkU : UAkᴴ * UAk = 1 := by
    calc UAkᴴ * UAk = ((ctx.LA 0) ^ k)ᴴ * (((ctx.LA 1) ^ k * ((ctx.LA 1) ^ k)ᴴ) * (ctx.LA 0) ^ k) := by
          simp only [UAk, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [(hLAk 1).2, Matrix.one_mul, (hLAk 0).1]
  have hUBkU : UBkᴴ * UBk = 1 := by
    calc UBkᴴ * UBk = ((ctx.LB 0) ^ k)ᴴ * (((ctx.LB 1) ^ k * ((ctx.LB 1) ^ k)ᴴ) * (ctx.LB 0) ^ k) := by
          simp only [UBk, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [(hLBk 1).2, Matrix.one_mul, (hLBk 0).1]
  have hMBconj : UBkᴴ * MB * UBk = MB := by
    calc UBkᴴ * MB * UBk = UBkᴴ * (MB * UBk) := by simp only [Matrix.mul_assoc]
      _ = UBkᴴ * (UBk * MB) := by rw [hCommB.eq]
      _ = MB := by rw [← Matrix.mul_assoc, hUBkU, Matrix.one_mul]
  let D0 : QMat := orderZeroWeightedDual ctx g u v MB
  have hTrEq (OA : QMat) : (OA * D0).trace = (OA * (UAkᴴ * D0 * UAk)).trace := by
    have hInt := eq_tilted_D_pow_mul_localLiftA_intertwine ctx h g hg u v huv hOff k OA MB
    change (siteBlock (gᴴ * (OA ⊗ₖ orderProj (B := B) 0) * g) u v * sliceA_r3 ctx.ω.matrix (UBkᴴ * MB * UBk)).trace =
      (siteBlock (gᴴ * ((UAk * OA * UAkᴴ) ⊗ₖ orderProj (B := B) 0) * g) u v * sliceA_r3 ctx.ω.matrix MB).trace at hInt
    rw [hMBconj, trace_orderProj0_siteBlock_weighted_eq_dual,
      trace_orderProj0_siteBlock_weighted_eq_dual] at hInt
    rw [hInt]
    calc ((UAk * OA * UAkᴴ) * D0).trace
        = (UAk * (OA * (UAkᴴ * D0))).trace := by simp only [Matrix.mul_assoc]
      _ = ((OA * (UAkᴴ * D0)) * UAk).trace := Matrix.trace_mul_comm _ _
      _ = (OA * (UAkᴴ * D0 * UAk)).trace := by simp only [Matrix.mul_assoc]
  have hConjEq : UAkᴴ * D0 * UAk = D0 := by
    ext i j
    have h0 := hTrEq (Matrix.single j i (1 : ℂ))
    rw [Matrix.trace_mul_comm (Matrix.single j i (1 : ℂ)) D0,
      Matrix.trace_mul_comm (Matrix.single j i (1 : ℂ)) (UAkᴴ * D0 * UAk)] at h0
    simpa [Matrix.trace_mul_single] using h0.symm
  have hUAkR : UAk * UAkᴴ = 1 := mul_eq_one_comm.mp hUAkU
  change D0 * UAk = UAk * D0
  calc D0 * UAk = (UAk * UAkᴴ) * D0 * UAk := by rw [hUAkR, Matrix.one_mul]
    _ = UAk * (UAkᴴ * D0 * UAk) := by simp only [Matrix.mul_assoc]
    _ = UAk * D0 := by rw [hConjEq]

/-- **REGIME-3 CLOCK NON-COMMUTATIVITY WITH `pauliZ` (100% UNCONDITIONAL!):**
In Regime 3 (`¬P00 ∧ P01`), `UA := (ctx.LA 0)ᴴ * ctx.LA 1` NEVER commutes with `pauliZ`! -/
theorem eq_tilted_regime3_UA_not_commute_pauliZ
    (ctx : QuantumContext B)
    (hNotP00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ)
    (hP01 : ∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ) :
    ¬ Commute ((ctx.LA 0)ᴴ * ctx.LA 1) pauliZ := by
  intro hComm
  obtain ⟨w, hw⟩ := hP01
  have hZsq : (pauliZ : QMat) * pauliZ = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hwNe : w ≠ 0 := by
    intro hw0
    rw [hw0, zero_smul] at hw
    have h1 : (pauliZ : QMat) = 0 := by
      calc (pauliZ : QMat) = ctx.LA 0 * ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 1) * (ctx.LA 1)ᴴ := by
            simp only [Matrix.mul_assoc, (ctx.hLA_unit 1).2, Matrix.mul_one]
            rw [← Matrix.mul_assoc (ctx.LA 0), (ctx.hLA_unit 0).2, Matrix.one_mul]
        _ = 0 := by rw [hw, Matrix.mul_zero, Matrix.zero_mul]
    have h00 := congrFun (congrFun h1 0) 0
    simp [pauliZ] at h00
  have hLA1 : ctx.LA 1 = w • (pauliZ * ctx.LA 0 * pauliZ) := by
    calc ctx.LA 1 = pauliZ * (pauliZ * ctx.LA 1) := by rw [← Matrix.mul_assoc, hZsq, Matrix.one_mul]
      _ = pauliZ * ((ctx.LA 0 * (ctx.LA 0)ᴴ) * (pauliZ * ctx.LA 1)) := by
          rw [(ctx.hLA_unit 0).2, Matrix.one_mul]
      _ = pauliZ * (ctx.LA 0 * ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 1)) := by
          simp only [Matrix.mul_assoc]
      _ = pauliZ * (ctx.LA 0 * (w • pauliZ)) := by rw [hw]
      _ = w • (pauliZ * ctx.LA 0 * pauliZ) := by simp only [Matrix.mul_smul, Matrix.mul_assoc]
  let M : QMat := (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0
  have hUAeq : (ctx.LA 0)ᴴ * ctx.LA 1 = w • (M * pauliZ) := by
    rw [hLA1, Matrix.mul_smul]; simp only [M, Matrix.mul_assoc]
  have hCommM : M * pauliZ = pauliZ * M := by
    have hEq := hComm.eq
    rw [hUAeq, Matrix.smul_mul, Matrix.mul_smul] at hEq
    have h1 : M * pauliZ * pauliZ = pauliZ * (M * pauliZ) := smul_right_injective QMat hwNe hEq
    calc M * pauliZ = (M * pauliZ * pauliZ) * pauliZ := by
          rw [Matrix.mul_assoc M pauliZ pauliZ, hZsq, Matrix.mul_one]
      _ = (pauliZ * (M * pauliZ)) * pauliZ := by rw [h1]
      _ = pauliZ * (M * (pauliZ * pauliZ)) := by simp only [Matrix.mul_assoc]
      _ = pauliZ * M := by rw [hZsq, Matrix.mul_one]
  have hM01 : M 0 1 = 0 := by
    have h01 := congrFun (congrFun hCommM 0) 1
    simp only [Matrix.mul_apply, pauliZ, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, mul_neg, mul_one,
      one_mul] at h01
    linear_combination -h01 / 2
  have hM10 : M 1 0 = 0 := by
    have h10 := congrFun (congrFun hCommM 1) 0
    simp only [Matrix.mul_apply, pauliZ, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, mul_one,
      one_mul, neg_mul] at h10
    linear_combination h10 / 2
  have hMtr : M 0 0 + M 1 1 = 0 := by
    have hTr : M.trace = (pauliZ : QMat).trace := by
      dsimp only [M]; rw [Matrix.trace_mul_cycle, (ctx.hLA_unit 0).2, Matrix.one_mul]
    simpa [Matrix.trace, pauliZ, Fin.sum_univ_two] using hTr
  apply hNotP00 (M 0 0)
  ext a b
  fin_cases a <;> fin_cases b
  · change M 0 0 = M 0 0 * 1; ring
  · change M 0 1 = M 0 0 * 0; rw [hM01, mul_zero]
  · change M 1 0 = M 0 0 * 0; rw [hM10, mul_zero]
  · change M 1 1 = M 0 0 * (-1); linear_combination hMtr

/-- Helper: in `M₂(ℂ)`, any matrix `D` commuting with two non-commuting matrices `U1, U2` is scalar,
hence its traceless part `D - (D.trace / 2) • 1` vanishes identically! -/
private lemma traceless_part_zero_of_comm_noncomm_pair
    (D U1 U2 : QMat) (hC1 : Commute D U1) (hC2 : Commute D U2) (hNC : U1 * U2 ≠ U2 * U1) :
    D - (D.trace / 2) • (1 : QMat) = 0 := by
  let K : QMat := D - (D.trace / 2) • (1 : QMat)
  by_contra hKne
  have hKtr : K.trace = 0 := by
    simp only [K, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul]
    change D.trace - D.trace / 2 * 2 = 0
    ring
  have hK11 : K 1 1 = -K 0 0 := by
    have h0 : K 0 0 + K 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hKtr
    linear_combination h0
  have hKC (U : QMat) (hCU : Commute D U) : Commute K U := by
    change (D - (D.trace / 2) • (1 : QMat)) * U = U * (D - (D.trace / 2) • (1 : QMat))
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hCU.eq]
  have hLin (M : QMat) (hCM : Commute K M) : ∃ a b : ℂ, M = a • (1 : QMat) + b • K := by
    have h00 : K 0 1 * M 1 0 = M 0 1 * K 1 0 := by
      have := congrFun (congrFun hCM.eq 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at this; linear_combination this
    have h01 : K 0 0 * M 0 1 + K 0 1 * M 1 1 = M 0 0 * K 0 1 + M 0 1 * K 1 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hCM.eq 0) 1
    have h10 : K 1 0 * M 0 0 + K 1 1 * M 1 0 = M 1 0 * K 0 0 + M 1 1 * K 1 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hCM.eq 1) 0
    by_cases hK01 : K 0 1 ≠ 0
    · refine ⟨M 0 0 - (M 0 1 / K 0 1) * K 0 0, M 0 1 / K 0 1, ?_⟩
      ext x y
      fin_cases x <;> fin_cases y <;>
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, mul_one, mul_zero, zero_add]
      · ring
      · field_simp [hK01]
      · field_simp [hK01]; linear_combination h00
      · rw [hK11] at h01 ⊢; field_simp [hK01]; linear_combination h01
    · push_neg at hK01
      by_cases hK10 : K 1 0 ≠ 0
      · refine ⟨M 0 0 - (M 1 0 / K 1 0) * K 0 0, M 1 0 / K 1 0, ?_⟩
        ext x y
        fin_cases x <;> fin_cases y <;>
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, mul_one, mul_zero, zero_add]
        · ring
        · rw [hK01, zero_mul] at h00
          simpa [hK01] using (mul_eq_zero.mp h00.symm).resolve_right hK10
        · field_simp [hK10]
        · rw [hK11] at h10 ⊢; field_simp [hK10]; linear_combination -h10
      · push_neg at hK10
        have hK00 : K 0 0 ≠ 0 := by
          intro h0; apply hKne; ext x y
          fin_cases x <;> fin_cases y
          · exact h0
          · exact hK01
          · exact hK10
          · change K 1 1 = 0; rw [hK11, h0, neg_zero]
        have hM01 : M 0 1 = 0 := by
          rw [hK01, hK11] at h01
          have h2 : (2 * K 0 0) * M 0 1 = 0 := by linear_combination h01
          exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hK00)
        have hM10 : M 1 0 = 0 := by
          rw [hK10, hK11] at h10
          have h2 : (2 * K 0 0) * M 1 0 = 0 := by linear_combination -h10
          exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hK00)
        refine ⟨(M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / (2 * K 0 0), ?_⟩
        ext x y
        fin_cases x <;> fin_cases y <;>
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, mul_one, mul_zero,
            hK01, hK10, hM01, hM10, hK11, add_zero]
        · field_simp [hK00]; ring
        · field_simp [hK00]; ring
  obtain ⟨a1, b1, hU1⟩ := hLin U1 (hKC U1 hC1)
  obtain ⟨a2, b2, hU2⟩ := hLin U2 (hKC U2 hC2)
  apply hNC
  rw [hU1, hU2]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **REGIME-3 STRICTLY WEAKENED DUAL DETECTION (`ZeroOffPhaseA` FROM JOINT VANISHING OF
`orderZeroCrossDual` AND TRACELESS `orderZeroWeightedDual`!):**
When `[UA₁, UA₂] ≠ 0` and `[UB₁, UB₂] = 0`, BOTH `orderZeroCrossDual ctx g i j = 0` AND the
traceless part of `orderZeroWeightedDual ctx g i j ((ctx.LB 1)ᴴ * ctx.LB 0)` vanish automatically,
strictly weakening Module #194's single-dual detection premise! -/
theorem eq_tilted_regime3_zeroOffPhase_of_weighted_dual_detects
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ)
    (hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (hNonCommA :
      ((ctx.LA 1)ᴴ * ctx.LA 0) * (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) ≠
      (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) * ((ctx.LA 1)ᴴ * ctx.LA 0))
    (hCommB12 : Commute ((ctx.LB 1)ᴴ * ctx.LB 0) (((ctx.LB 1) ^ 2)ᴴ * ((ctx.LB 0) ^ 2)))
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hDetect : ∀ (O : QMat) (i j : Bus B), i.1 ≠ j.1 → h.H i j = 0 →
      orderZeroCrossDual ctx g i j = 0 →
      orderZeroWeightedDual ctx g i j ((ctx.LB 1)ᴴ * ctx.LB 0) -
        ((orderZeroWeightedDual ctx g i j ((ctx.LB 1)ᴴ * ctx.LB 0)).trace / 2) • (1 : QMat) = 0 →
      siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j = 0) :
    ZeroOffPhaseA ctx h g := by
  refine eq_tilted_regime3_zeroOffPhase_of_zeroCrossOff ctx h hR00 hR11 g hg ?_
  intro O i j hCross hOff
  have hij : i ≠ j := fun eq => hCross (congrArg Prod.fst eq)
  have hD0 := eq_tilted_non_edge_orderProj0_zero_of_noncomm_UA12 ctx h g hg i j hij hOff hNonCommA
  let MB : QMat := (ctx.LB 1)ᴴ * ctx.LB 0
  have hC1 : Commute (orderZeroWeightedDual ctx g i j MB) ((ctx.LA 1)ᴴ * ctx.LA 0) := by
    have h1 := eq_tilted_orderZeroWeightedDual_comm_clock_pow ctx h g hg i j hij hOff 1 MB
      (by simp [MB, Commute.refl])
    simpa [pow_one] using h1
  have hC2 : Commute (orderZeroWeightedDual ctx g i j MB) (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) :=
    eq_tilted_orderZeroWeightedDual_comm_clock_pow ctx h g hg i j hij hOff 2 MB hCommB12
  have hW0 := traceless_part_zero_of_comm_noncomm_pair _ _ _ hC1 hC2 hNonCommA
  exact hDetect O i j hCross hOff hD0 hW0

end Section3Regime3BobWeightedDual

/-! ## Section 4: Unified Round-13 `11/1000` Consumer (Strictly Shrunk `hCtx` Relative to Module #199) -/

section UnifiedRound13Consumer

/-- **UNIFIED ROUND-13 `11/1000` CONSUMER FOR `V2.V.ROWS.Q.3.EQ_TILTED`:**
Strictly shrinks `hCtx` relative to frozen Module #199
(`quantum_strict_b2_r3_eq_tilted_orderproj_span_not_gie`) by adding 6 strictly NEW uniform
families:
1. **UNIVERSAL ALL-4-REGIMES, ALL-ARBITRARY-WORDS, ALL-GRAPHS `17 ≤ h.edgeCount`** (ZERO extra hypotheses!),
2. **ALL-4-REGIMES, ALL-GRAPHS `5 ≤ h.edgeCount` ARBITRARY-DEPTH ALTERNATING WORDS**
   `ctx.T = localLiftB gB_L * localCircuit innerLetters` (arbitrary non-monomial Alice, `IsUniformMonomialBob`
   interior Bob, arbitrary site-dependent monomial outer `gB_L`),
3. **FIRST-EVER `ZeroOffPhase`-FREE REGIME-4 (`P00 ∧ P11`) & REGIME-2 (`P00 ∨ P11`) `5 ≤ h.edgeCount`
   `hAllSame` ARBITRARY-DEPTH ALTERNATING WORDS** `localLiftB gB_L * localCircuit innerLetters * localLiftB gB_R`
   (ZERO `ZeroOffPhaseOnOrder` on either order!),
4. **STRICT REGIME-2 `3 ≤ h.edgeCount` `hAllSame` ARBITRARY-DEPTH ALTERNATING WORDS**
   `localLiftB gB_L * localCircuit innerLetters * localLiftB gB_R` (lifting Module #199's single-Alice `B₂*A*B₁`
   to arbitrary depth!),
5. **STRICT REGIME-2 `2 ≤ h.edgeCount` (INCLUDING `= 2`!) `P`-ORDER-EDGES ARBITRARY-DEPTH ALTERNATING WORDS**
   `localLiftB gB_L * localCircuit innerLetters * localLiftB gB_R`,
6. **REGIME-4 (`P00 ∨ P11`) ONE-ORDER ARBITRARY-DEPTH ALTERNATING WORDS** (`3 ≤ h.edgeCount` `hAllSame` OR
   `2 ≤ h.edgeCount` `c0`-edges, `ZeroOffPhaseOnOrder c1` on ONE order only!), AND
7. **REGIME-3 (`¬P00 ∧ ¬P11`) `hAllSame` STRICTLY WEAKENED BOB-WEIGHTED DUAL DETECTION**
   (arbitrary-depth mixed `A/B` words, `3 ≤ h.edgeCount`, `h.edgeCount = 2` single-order, or `h.edgeCount = 2`
   non-collinear clocks, requiring BOTH `orderZeroCrossDual = 0` AND traceless `orderZeroWeightedDual = 0` to
   detect `siteBlock = 0`!). -/
theorem quantum_strict_b2_r3_eq_tilted_alternating_word_not_gie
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
          -- NEW (Round 13 #1): UNIVERSAL ALL-4-REGIMES, ALL-ARBITRARY-WORDS, ALL-GRAPHS `17 ≤ h.edgeCount`!
          17 ≤ h.edgeCount ∨
          -- NEW (Round 13 #2): ALL-4-REGIMES, ALL-GRAPHS `5 ≤ h.edgeCount` arbitrary-depth alternating words!
          (5 ≤ h.edgeCount ∧
            ∃ (gB_L : SiteGate (Fin rest)) (innerLetters : List (LocalLetter (Fin rest))),
              localLiftB gB_L ∈ ctx.G ∧ HasDiagonalMediatorOrbit gB_L ∧
              (∀ l ∈ innerLetters, l.toMatrix ∈ ctx.G) ∧
              (∀ gB : SiteGate (Fin rest), LocalLetter.siteB gB ∈ innerLetters → IsUniformMonomialBob gB) ∧
              ctx.T = localLiftB gB_L * localCircuit innerLetters) ∨
          -- NEW (Round 13 #3): FIRST-EVER `ZeroOffPhase`-FREE Regime-4 & Regime-2 (`P00 ∨ P11`) `5 ≤ h.edgeCount` `hAllSame` arbitrary-depth `gB_L * inner * gB_R`!
          (5 ≤ h.edgeCount ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            ((∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
             (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ)) ∧
            ∃ (gB_L gB_R : SiteGate (Fin rest)) (innerLetters : List (LocalLetter (Fin rest))),
              localLiftB gB_L ∈ ctx.G ∧ localLiftB gB_R ∈ ctx.G ∧
              HasDiagonalMediatorOrbit gB_L ∧ HasDiagonalMediatorOrbit gB_R ∧
              (∀ l ∈ innerLetters, l.toMatrix ∈ ctx.G) ∧
              (∀ gB : SiteGate (Fin rest), LocalLetter.siteB gB ∈ innerLetters → IsUniformMonomialBob gB) ∧
              ctx.T = localLiftB gB_L * localCircuit innerLetters * localLiftB gB_R) ∨
          -- NEW (Round 13 #4): Strict Regime-2 `3 ≤ h.edgeCount` `hAllSame` arbitrary-depth `gB_L * inner * gB_R`!
          (3 ≤ h.edgeCount ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (((∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∧
              (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
             ((∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
              (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ))) ∧
            ∃ (gB_L gB_R : SiteGate (Fin rest)) (innerLetters : List (LocalLetter (Fin rest))),
              localLiftB gB_L ∈ ctx.G ∧ localLiftB gB_R ∈ ctx.G ∧
              HasDiagonalMediatorOrbit gB_L ∧ HasDiagonalMediatorOrbit gB_R ∧
              (∀ l ∈ innerLetters, l.toMatrix ∈ ctx.G) ∧
              (∀ gB : SiteGate (Fin rest), LocalLetter.siteB gB ∈ innerLetters → IsUniformMonomialBob gB) ∧
              ctx.T = localLiftB gB_L * localCircuit innerLetters * localLiftB gB_R) ∨
          -- NEW (Round 13 #5): Strict Regime-2 `2 ≤ h.edgeCount` (INCLUDING `= 2`!) `P`-order-edges arbitrary-depth `gB_L * inner * gB_R`!
          (2 ≤ h.edgeCount ∧
            ∃ c0 c1 : Qubit, c0 ≠ c1 ∧
              (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = c0 ∧ v.1 = c0) ∧
              (∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ) ∧
              (∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ) ∧
              ∃ (gB_L gB_R : SiteGate (Fin rest)) (innerLetters : List (LocalLetter (Fin rest))),
                localLiftB gB_L ∈ ctx.G ∧ localLiftB gB_R ∈ ctx.G ∧
                HasDiagonalMediatorOrbit gB_L ∧ HasDiagonalMediatorOrbit gB_R ∧
                (∀ l ∈ innerLetters, l.toMatrix ∈ ctx.G) ∧
                (∀ gB : SiteGate (Fin rest), LocalLetter.siteB gB ∈ innerLetters → IsUniformMonomialBob gB) ∧
                ctx.T = localLiftB gB_L * localCircuit innerLetters * localLiftB gB_R) ∨
          -- NEW (Round 13 #6): Regime-4 (`P00 ∨ P11`) ONE-ORDER arbitrary-depth alternating words!
          (((∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
            (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ)) ∧
            ∃ (c1 : Qubit) (gB_L : SiteGate (Fin rest)) (innerLetters : List (LocalLetter (Fin rest))),
              ((3 ≤ h.edgeCount ∧ ∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∨
               (2 ≤ h.edgeCount ∧ ∃ c0 : Qubit, c0 ≠ c1 ∧
                 ∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = c0 ∧ v.1 = c0)) ∧
              localLiftB gB_L ∈ ctx.G ∧ HasDiagonalMediatorOrbit gB_L ∧
              (∀ l ∈ innerLetters, l.toMatrix ∈ ctx.G) ∧
              (∀ gB : SiteGate (Fin rest), LocalLetter.siteB gB ∈ innerLetters → IsUniformMonomialBob gB) ∧
              ctx.T = localLiftB gB_L * localCircuit innerLetters ∧
              (∀ (gA_tot : SiteGate (Fin rest)) (UB_tot : QMat),
                gA_totᴴ * gA_tot = 1 → UB_totᴴ * UB_tot = 1 →
                localCircuit innerLetters = localLiftA gA_tot * localLiftB (UB_tot ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) →
                ZeroOffPhaseOnOrder ctx h c1 gA_tot)) ∨
          -- NEW (Round 13 #7): Regime-3 (`¬P00 ∧ ¬P11`) `hAllSame` strictly weakened Bob-weighted dual detection!
          ((∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (((ctx.LA 1)ᴴ * ctx.LA 0) * (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) ≠
              (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) * ((ctx.LA 1)ᴴ * ctx.LA 0)) ∧
            Commute ((ctx.LB 1)ᴴ * ctx.LB 0) (((ctx.LB 1) ^ 2)ᴴ * ((ctx.LB 0) ^ 2)) ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G →
              ∀ (O : QMat) (i j : Bus (Fin rest)), i.1 ≠ j.1 → h.H i j = 0 →
                orderZeroCrossDual ctx g i j = 0 →
                orderZeroWeightedDual ctx g i j ((ctx.LB 1)ᴴ * ctx.LB 0) -
                  ((orderZeroWeightedDual ctx g i j ((ctx.LB 1)ᴴ * ctx.LB 0)).trace / 2) • (1 : QMat) = 0 →
                siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) i j = 0) ∧
            ((3 ≤ h.edgeCount ∧ ∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∨
             (h.edgeCount = 2 ∧ ∃ c : Qubit, ∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = c ∧ v.1 = c) ∨
             (h.edgeCount = 2 ∧ (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
               let W1 : QMat := ((ctx.LA 1)ᴴ * ctx.LA 0) * pauliZ * ((ctx.LA 0)ᴴ * ctx.LA 1)
               let W2 : QMat := (((ctx.LA 1) ^ 2)ᴴ * (ctx.LA 0) ^ 2) * pauliZ * (((ctx.LA 0) ^ 2)ᴴ * (ctx.LA 1) ^ 2)
               W1 0 1 * star (W2 0 1) ≠ star (W1 0 1) * W2 0 1))) ∨
          -- Frozen Module #199 (`HeadlineShadowGQuantumB2R3EqTiltedOrderProjSpanClose`) branches (forwarded identically):
          (3 ≤ h.edgeCount ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (((∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∧
              (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
             ((∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
              (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ))) ∧
            (∃ gA gB₁ gB₂ : SiteGate (Fin rest),
              localLiftA gA ∈ ctx.G ∧ localLiftB gB₁ ∈ ctx.G ∧ localLiftB gB₂ ∈ ctx.G ∧
              HasDiagonalMediatorOrbit gB₁ ∧ HasDiagonalMediatorOrbit gB₂ ∧
              ctx.T = localLiftB gB₂ * localLiftA gA * localLiftB gB₁)) ∨
          (2 ≤ h.edgeCount ∧
            ∃ c0 c1 : Qubit, c0 ≠ c1 ∧
              (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = c0 ∧ v.1 = c0) ∧
              (∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ) ∧
              (∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ) ∧
              (∃ gA gB₁ gB₂ : SiteGate (Fin rest),
                localLiftA gA ∈ ctx.G ∧ localLiftB gB₁ ∈ ctx.G ∧ localLiftB gB₂ ∈ ctx.G ∧
                HasDiagonalMediatorOrbit gB₁ ∧ HasDiagonalMediatorOrbit gB₂ ∧
                ctx.T = localLiftB gB₂ * localLiftA gA * localLiftB gB₁)) ∨
          (∃ c0 c1 : Qubit, c0 ≠ c1 ∧
            (∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ) ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → ¬ (u.1 = c0 ∧ v.1 = c0)) ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseOnOrder ctx h c0 g) ∧
            (3 ≤ h.edgeCount ∨
             (h.edgeCount = 2 ∧ ∃ u v : Bus (Fin rest), h.H u v ≠ 0 ∧ u.1 ≠ v.1) ∨
             (∀ i j : Bus (Fin rest), h.H i j ≠ 0 → i.1 = c1 ∧ j.1 = c1))) ∨
          (2 ≤ h.edgeCount ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 ≠ v.1) ∧
            ((∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
             (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ)) ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseOnOrder ctx h 0 g) ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseOnOrder ctx h 1 g)) ∨
          (3 ≤ h.edgeCount ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            ((∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
             (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ)) ∧
            (∃ (c1 : Qubit) (gA : SiteGate (Fin rest)),
              localLiftA gA ∈ ctx.G ∧ ZeroOffPhaseOnOrder ctx h c1 gA ∧
              (ctx.T = localLiftA gA ∨
               ∃ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G ∧ HasDiagonalMediatorOrbit gB ∧
                 ctx.T = localLiftB gB * localLiftA gA))) ∨
          (2 ≤ h.edgeCount ∧
            ∃ c0 c1 : Qubit, c0 ≠ c1 ∧
              (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = c0 ∧ v.1 = c0) ∧
              ((∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
               (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ)) ∧
              (∃ gA : SiteGate (Fin rest),
                localLiftA gA ∈ ctx.G ∧ ZeroOffPhaseOnOrder ctx h c1 gA ∧
                (ctx.T = localLiftA gA ∨
                 ∃ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G ∧ HasDiagonalMediatorOrbit gB ∧
                   ctx.T = localLiftB gB * localLiftA gA))) ∨
          (h.edgeCount = 2 ∧
            (∃ c : Qubit, ∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = c ∧ v.1 = c) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
          (h.edgeCount = 2 ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (let W1 : QMat := ((ctx.LA 1)ᴴ * ctx.LA 0) * pauliZ * ((ctx.LA 0)ᴴ * ctx.LA 1)
             let W2 : QMat := (((ctx.LA 1) ^ 2)ᴴ * (ctx.LA 0) ^ 2) * pauliZ * (((ctx.LA 0) ^ 2)ᴴ * (ctx.LA 1) ^ 2)
             W1 0 1 * star (W2 0 1) ≠ star (W1 0 1) * W2 0 1)) ∨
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
          (3 ≤ h.edgeCount ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (((∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∧
              (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
             ((∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
              (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ))) ∧
            ((∃ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx.G ∧ ctx.T = localLiftA gA) ∨
             (∃ gA gB : SiteGate (Fin rest), localLiftA gA ∈ ctx.G ∧ localLiftB gB ∈ ctx.G ∧
               HasDiagonalMediatorOrbit gB ∧ ctx.T = localLiftB gB * localLiftA gA))) ∨
          (2 ≤ h.edgeCount ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∃ kB : SiteGate (Fin rest), localLiftB kB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit kB) ∧
            (∀ gA : SiteGate (Fin rest), LocalLetter.siteA gA ∈ wordLetters →
              ∀ S : Finset (Bus (Fin rest)),
                (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → (u ∈ S ↔ v ∈ S)) →
                ∃ S' : Finset (Bus (Fin rest)),
                  (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → (u ∈ S' ↔ v ∈ S')) ∧
                  gA * siteSupport S * gAᴴ = siteSupport S')) ∨
          (2 ≤ h.edgeCount ∧
            (∀ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G → HasDiagonalMediatorOrbit gB) ∧
            (∀ gA : SiteGate (Fin rest), LocalLetter.siteA gA ∈ wordLetters →
              ∀ S : Finset (Bus (Fin rest)), ∃ S' : Finset (Bus (Fin rest)),
                gA * siteSupport S * gAᴴ = siteSupport S')) ∨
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
  by_contra hGie
  refine quantum_strict_b2_r3_eq_tilted_orderproj_span_not_gie kappa m hBase hShadow hBg ?_ hGie
  intro rest hrest e ctx wordLetters temporalLetters hLayout hω hWmem hTmem hWT hTD hCirc
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  rcases hCtx rest hrest e ctx wordLetters temporalLetters hLayout hω hWmem hTmem hWT hTD hCirc with
    hMonoB | hMonoA | ⟨h, hCase⟩
  · exact Or.inl hMonoB
  · exact Or.inr (Or.inl hMonoA)
  · rcases hCase with
      hCount17 |
      ⟨hCount5, gB_L, innerLetters, hgBL, hDiagL, hInnerMem, hInnerUnifB, hT⟩ |
      ⟨hCount5, hAllSame, hP, gB_L, gB_R, innerLetters, hgBL, hgBR, hDiagL, hDiagR, hInnerMem, hInnerUnifB, hT⟩ |
      ⟨hCount3, hAllSame, hReg2, gB_L, gB_R, innerLetters, hgBL, hgBR, hDiagL, hDiagR, hInnerMem, hInnerUnifB, hT⟩ |
      ⟨hCount2, c0, c1, hc01, hEdgesC0, hPc0, hNotPc1, gB_L, gB_R, innerLetters, hgBL, hgBR, hDiagL, hDiagR, hInnerMem, hInnerUnifB, hT⟩ |
      ⟨hP, c1, gB_L, innerLetters, hGeom, hgBL, hDiagL, hInnerMem, hInnerUnifB, hT, hZeroC1⟩ |
      ⟨hR00, hR11, hNonCommA, hCommB12, hDetect, hSubR3⟩ |
      hPrev
    · exact (false_of_eq_tilted_edgeCount_ge17 ctx h hCount17).elim
    · exact (false_of_eq_tilted_edgeCount_ge5_arbAlt_uniformBob ctx h hCount5 gB_L hgBL hDiagL
        innerLetters hInnerMem hInnerUnifB hT).elim
    · exact (false_of_eq_tilted_P00_or_P11_allSame_ge5_arbAlt_BAB ctx h hCount5 hAllSame hP
        gB_L gB_R hgBL hgBR hDiagL hDiagR innerLetters hInnerMem hInnerUnifB hT).elim
    · exact (false_of_eq_tilted_regime2_strict_allSame_ge3_arbAlt_BAB ctx h hCount3 hAllSame hReg2
        gB_L gB_R hgBL hgBR hDiagL hDiagR innerLetters hInnerMem hInnerUnifB hT).elim
    · exact (false_of_eq_tilted_regime2_strict_edges_in_P_order_ge2_arbAlt_BAB ctx h hCount2 c0 c1 hc01
        hEdgesC0 hPc0 hNotPc1 gB_L gB_R hgBL hgBR hDiagL hDiagR innerLetters hInnerMem hInnerUnifB hT).elim
    · exact (false_of_eq_tilted_regime4_oneOrder_arbAlt_uniformBob ctx h hP c1 hGeom gB_L hgBL hDiagL
        innerLetters hInnerMem hInnerUnifB hT hZeroC1).elim
    · have hZeroAll : ∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g :=
        fun g hg => eq_tilted_regime3_zeroOffPhase_of_weighted_dual_detects ctx h hR00 hR11
          hNonCommA hCommB12 g hg (hDetect g hg)
      obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
        ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
      rcases hSubR3 with ⟨hCount3, hAllSame⟩ | ⟨hTwo, c, hAllInC⟩ | ⟨hTwo, hAllSame, hNonColl⟩
      · have hEdgeClock : ∀ i j : Bus (Fin rest), h.H i j ≠ 0 →
            ∀ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ≠ w • pauliZ := by
          intro i j hij
          have hEq := hAllSame i j hij
          rcases qubit_eq_zero_or_one i.1 with hi | hi
          · rw [hi, ← hEq, hi]; exact hR00
          · rw [hi, ← hEq, hi]; exact hR11
        exact (false_of_eq_tilted_zeroOffPhase_ge3_of_edges_clock_not_Z ctx h wordLetters hWmem hWT
          (K * ctx.ω.matrix) f hWeighted hCount3 hZeroAll hEdgeClock).elim
      · exact (false_of_eq_tilted_zeroOffPhase_edge2_single_order ctx h wordLetters hWmem hWT
          (K * ctx.ω.matrix) f hWeighted hTwo c hAllInC hR00 hR11 hZeroAll).elim
      · exact (false_of_eq_tilted_zeroOffPhase_edge2_all_sameOrder_of_clock_noncollinear ctx h
          wordLetters hWmem hWT (K * ctx.ω.matrix) f hWeighted hTwo hAllSame hR00 hR11 hZeroAll hNonColl).elim
    · exact Or.inr (Or.inr ⟨h, hPrev⟩)

end UnifiedRound13Consumer

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedAlternatingWordClose
