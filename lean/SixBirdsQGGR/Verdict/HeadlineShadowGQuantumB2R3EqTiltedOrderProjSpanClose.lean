import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedNonAllZAndRegime2Close

/-!
# Monomial-Bob Shifted Cut-Zero Law, Regime-2 `B*A*B*` & `edgeCount = 2` `orderProj 0` Closures,
Arbitrary-Depth Mixed-Word Regime-2 Closure Under `P`-Order-Only Off-Edge Vanishing, and First-Ever
Regime-4 (`P00 ∧ P11`) Closures for `V2.V.ROWS.Q.3.EQ_TILTED`

Route: `ROUTE-B2-R3-EQTILTED-SIGNED-MIXED-WORD-KERNEL-CAPTURE`
Wave:  `WAVE-20261202G-EQTILTED-TERMINAL-ORDERPROJ0-SPAN-CLOSE-NEON`

Strictly additive thin child module (#195) importing frozen Module #194
(`HeadlineShadowGQuantumB2R3EqTiltedNonAllZAndRegime2Close.lean`) ONLY, across arbitrary finite
nonempty bus `B`, both faithful and singular preparations `ω`, ZERO edits to frozen upstream
modules, ZERO duplication of parent disjuncts, ZERO extra axioms:

1. **Section 1 — Universal Monomial-Bob Shifted Cut-Zero Law & Regime-2 `B*A*B*` / `A*B` Closure:**
   - `eq_tilted_monomialBob_shifted_off_edge_siteBlock_zero`: For ANY `gA ∈ ctx.G` and ANY
     monomial Bob gate `gB ∈ ctx.G` (permutation `π`), evaluating `hAnn` on `localLiftA gA * localLiftB gB`
     and `localLiftA gA * localLiftB gB * D` at `X = E_{π⁻¹ u, π⁻¹ v}` eliminates `gB` and `LB`
     identically (unitary conjugation on `QMat` is surjective!) and forces
     `siteBlock (gAᴴ * (O ⊗ 1) * gA) u v = 0` whenever `(LA (π⁻¹ u).1)ᴴ Z (LA (π⁻¹ v).1) ∉ ℂ • Z`!
   - `eq_tilted_regime2_strict_allSame_ge3_monomialBob_then_alice_orderZero_bare`: In strict Regime 2
     (`(P00 ∧ ¬P11) ∨ (¬P00 ∧ P11)`), `3 ≤ h.edgeCount`, `hAllSame`, EVERY `localLiftA gA * localLiftB gB`
     (arbitrary non-monomial `gA`, monomial `gB`) maps `wholeCompProj (orderZeroSet B)` to a bare subset
     projection `wholeCompProj S₀`.
   - `false_of_eq_tilted_regime2_strict_allSame_ge3_BAB_monomialBob`: Closes ALL
     `ctx.T = localLiftB gB₂ * localLiftA gA * localLiftB gB₁` (covering depth-2 `A*B`, depth-3 `B₂*A*B₁`,
     and arbitrary-length `B* A* B*` words via group closure!) directly to `False` via
     `false_of_strict_b2_orderProj0_bare_bus_image` (`orderProj 0 ∈ terminalPopSpan`).

2. **Section 2 — NEW Regime-2 `edgeCount = 2` Unconditional `P`-Order-Edges `orderProj 0` Closure:**
   - `eq_tilted_regime2_strict_edges_in_P_order_ge2_monomialBob_then_alice_orderZero_bare`: In strict
     Regime 2 (`P_{c₀,c₀} ∧ ¬P_{c₁,c₁}`), for ALL `2 ≤ h.edgeCount` (INCLUDING `edgeCount = 2`!)
     whenever all matching edges lie in the `P`-order `c₀`, every vertex `x ∈ ord c₁` is isolated
     (`|compSet x| = 1 < 2 ≤ h.edgeCount`), so every `gA ∈ ctx.G` maps every singleton `{x}` and every
     Bob-shifted singleton `{π x}` (`x.1 = c₁`) to a bare singleton — unconditionally closing pure-Alice,
     `B*A`, `A*B`, and `B₂*A*B₁` (`B*A*B*`) with ZERO `ZeroOffPhaseA` and ZERO `all_Z`!
   - `false_of_eq_tilted_regime2_strict_edges_in_P_order_ge2_BAB_monomialBob`.

3. **Section 3 — NEW Arbitrary-Depth Mixed `A/B` Word Regime-2 Closure Under `P`-Order-Only Off-Edge Vanishing:**
   - `ZeroOffPhaseOnOrder ctx h c g`: Off-edge vanishing restricted ONLY to same-order pairs inside `ord c`.
   - `eq_tilted_regime2_zeroOffPhase_of_P_order`: In strict Regime 2 (`P_{c₀,c₀} ∧ ¬P_{c₁,c₁}`),
     `ZeroOffPhaseOnOrder ctx h c₀ g → ZeroOffPhaseA ctx h g` automatically.
   - `false_of_eq_tilted_regime2_ge3_no_P_order_edges_of_zeroOnP` &
     `false_of_eq_tilted_regime2_edge2_no_P_order_edges_of_zeroOnP`: Closes **ALL ARBITRARY-DEPTH
     MIXED `A/B` WORDS** in strict Regime 2 for ALL `2 ≤ h.edgeCount` with zero edges inside `ord c₀`
     (both cross-order and `c₁`-order edges, active OR inactive Bob, ZERO `hBranch`, ZERO `hAllZ`!).

4. **Section 4 — FIRST-EVER Regime-4 (`P00 ∧ P11`) Closures on `EQ_TILTED`:**
   - `eq_tilted_regime4_zeroOffPhase_of_both_orders`: Automatic `¬P01` (`eq_tilted_not_P01_of_P00_or_P11`)
     upgrades `ZeroOffPhaseOnOrder 0 ∧ ZeroOffPhaseOnOrder 1` to full `ZeroOffPhaseA`.
   - `false_of_eq_tilted_regime4_ge2_all_crossOrder_of_zeroOrders`: Closes **ALL ARBITRARY-DEPTH
     MIXED `A/B` WORDS** in Regime 4 (`P00 ∧ P11`) for ALL `2 ≤ h.edgeCount` (both `≥ 3` and `= 2`)
     with all cross-order edges (active OR inactive Bob, ZERO `hBranch`, ZERO `hAllZ`, ZERO `hClockB`!).
   - `false_of_eq_tilted_regime4_allSame_ge3_oneOrder_BAB_monomialBob` &
     `false_of_eq_tilted_regime4_edges_in_otherOrder_ge2_oneOrder_BAB_monomialBob`: In Regime 4
     (`P00 ∧ P11`), `ZeroOffPhaseOnOrder c` on **JUST ONE ORDER `c ∈ {0, 1}`** closes `B* A* B*`
     (`hAllSame` with `3 ≤ h.edgeCount`, or `2 ≤ h.edgeCount` with edges in `1 - c`) via bare
     `orderProj 0` transport!

5. **Section 5 — Unified Round-12 Consumer (`quantum_strict_b2_r3_eq_tilted_orderproj_span_not_gie`):**
   - Strictly additive `11/1000` consumer shrinking `hCtx` relative to frozen Module #194 with
     6 strictly NEW, ZERO-DUPLICATION disjuncts.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedOrderProjSpanClose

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
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private trace_mul_partialTraceRight from
  SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open private liftA_mem_swap_iff swap_kernel monomial_columns_of_empty_split from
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
open private eq_tilted_subset_comm_gives_strictB2L_proj
  strictB2L_proj_t_zero_of_trace_lt_edgeCount diag_proj_eq_mediatorSupportProj from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedNonAllZAndRegime2Close

private abbrev Bus (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (M : Type) := CMatrix (Whole M) (Whole M)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Universal Monomial-Bob Shifted Cut-Zero Law & Regime-2 `B*A*B*` / `A*B` Closure -/

section Section1MonomialBobShiftedCutZero

omit [Nonempty B] in
/-- Helper: conjugation of a bare bus support `wholeCompProj S` by a monomial Bob gate `gB`
with bus permutation `π` yields `wholeCompProj (S.image π)`. -/
private lemma localLiftB_monomial_conj_wholeCompProj
    (gB : SiteGate B) (π : Bus B ≃ Bus B) (U : Bus B → QMat)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hForm : ∀ b' j b i, gB (b', j) (b, i) = if j = π i then U i b' b else 0)
    (S : Finset (Bus B)) :
    localLiftB gB * wholeCompProj S * (localLiftB gB)ᴴ = wholeCompProj (S.image π) := by
  have hSiteB : gB * siteSupport S * gBᴴ = siteSupport (S.image π) := by
    ext ⟨b1, m1⟩ ⟨b2, m2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hInner (b' : Qubit) (m' : Bus B) :
        (gB * siteSupport S) (b1, m1) (b', m') =
          if m1 = π m' ∧ m' ∈ S then U m' b1 b' else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single b']
      · rw [Finset.sum_eq_single m']
        · by_cases hm : m1 = π m' <;> by_cases hs : m' ∈ S <;>
            simp [hForm, siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, hm, hs]
        · intro m'' _ hm''
          simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, hm'']
        · intro hm'; exact (hm' (Finset.mem_univ m')).elim
      · intro b'' _ hb''
        refine Finset.sum_eq_zero fun m'' _ => ?_
        simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, hb'']
      · intro hb'; exact (hb' (Finset.mem_univ b')).elim
    simp_rw [hInner, Matrix.conjTranspose_apply, hForm]
    have hSum :
        (∑ b' : Qubit, ∑ m' : Bus B,
          (if m1 = π m' ∧ m' ∈ S then U m' b1 b' else 0) *
            star (if m2 = π m' then U m' b2 b' else 0)) =
        if m1 = m2 ∧ π.symm m1 ∈ S then
          ∑ b' : Qubit, U (π.symm m1) b1 b' * star (U (π.symm m1) b2 b')
        else 0 := by
      by_cases hm : m1 = m2
      · subst hm
        trans (∑ b' : Qubit,
          (if π.symm m1 ∈ S then U (π.symm m1) b1 b' else 0) * star (U (π.symm m1) b2 b'))
        · refine Finset.sum_congr rfl fun b' _ => ?_
          rw [Finset.sum_eq_single (π.symm m1)]
          · simp [Equiv.apply_symm_apply]
          · intro m' _ hm'
            have hne : m1 ≠ π m' := fun hEq => hm' ((Equiv.symm_apply_eq π).mpr hEq).symm
            simp [hne]
          · intro hm'; exact (hm' (Finset.mem_univ (π.symm m1))).elim
        · by_cases hs : π.symm m1 ∈ S <;> simp [hs]
      · simp only [hm, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun m' _ => ?_
        by_cases h1 : m1 = π m'
        · have h2 : m2 ≠ π m' := fun h2 => hm (h1.trans h2.symm)
          simp [h1, h2]
        · simp [h1]
    rw [hSum]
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
        simp only [hs, and_false, ↓reduceIte, siteSupport,
          mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_eq, hsImg, mul_zero]
    · simp [hm, siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply]
  have hLiftB (T : Finset (Bus B)) : wholeCompProj T = localLiftB (siteSupport T) := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;>
      simp [wholeCompProj, localLiftB, bgLayout, siteSupport, mediatorSupportProj,
        Matrix.kroneckerMap_apply, ha, hb, hm]
  rw [hLiftB, hLiftB, HeadlineShadowGQFTExclusion.localLiftB_conjTranspose,
    HeadlineShadowGQFTExclusion.localLiftB_mul, HeadlineShadowGQFTExclusion.localLiftB_mul, hSiteB]

omit [Fintype B] [Nonempty B] in
/-- Helper: entry formula for `localLiftB gB` when `gB` has monomial columns `(π, U)`. -/
private lemma localLiftB_monomial_entry
    (gB : SiteGate B) (π : Bus B ≃ Bus B) (U : Bus B → QMat)
    (hForm : ∀ b' j b i, gB (b', j) (b, i) = if j = π i then U i b' b else 0)
    (a1 b1 a2 b2 : Qubit) (m1 m2 : Bus B) :
    localLiftB gB ((a1, b1), m1) ((a2, b2), m2) =
      if a1 = a2 ∧ m1 = π m2 then U m2 b1 b2 else 0 := by
  by_cases ha : a1 = a2 <;> by_cases hm : m1 = π m2 <;>
    simp [localLiftB, bgLayout, hForm, ha, hm]

/-- Helper: trace evaluation of `localLiftA gA * localLiftB gB` on `Matrix.single v' u' 1`
when `gB` has monomial columns `(π, U)`. -/
private lemma trace_localLiftA_mul_monomialB_single
    (ctx : QuantumContext B) (gA gB : SiteGate B)
    (π : Bus B ≃ Bus B) (U : Bus B → QMat)
    (hForm : ∀ b' j b i, gB (b', j) (b, i) = if j = π i then U i b' b else 0)
    (u' v' : Bus B) (OA OB : QMat) :
    ((OA ⊗ₖ OB) * partialTraceRight
      ((localLiftA gA * localLiftB gB) *
        (ctx.ω.matrix ⊗ₖ Matrix.single v' u' (1 : ℂ)) *
        (localLiftA gA * localLiftB gB)ᴴ)).trace =
    (siteBlock (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) (π u') (π v') *
      sliceA_r3 ctx.ω.matrix ((U u')ᴴ * OB * U v')).trace := by
  let W : Gate (Bus B) := localLiftA gA * localLiftB gB
  have hCycle :
      ((OA ⊗ₖ OB) * partialTraceRight
        (W * (ctx.ω.matrix ⊗ₖ Matrix.single v' u' (1 : ℂ)) * Wᴴ)).trace =
      ((Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W) *
        (ctx.ω.matrix ⊗ₖ Matrix.single v' u' (1 : ℂ))).trace := by
    rw [trace_mul_partialTraceRight]
    calc (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (W * (ctx.ω.matrix ⊗ₖ Matrix.single v' u' (1 : ℂ)) * Wᴴ)).trace
        = (Wᴴ * (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (W * (ctx.ω.matrix ⊗ₖ Matrix.single v' u' (1 : ℂ))))).trace := by
          rw [← Matrix.mul_assoc (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))),
            Matrix.trace_mul_comm]
      _ = ((Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W) *
          (ctx.ω.matrix ⊗ₖ Matrix.single v' u' (1 : ℂ))).trace := by
          simp only [Matrix.mul_assoc]
  rw [hCycle]
  let M : Gate (Bus B) := (localLiftA gA)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA gA
  have hWM : Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W =
      (localLiftB gB)ᴴ * M * localLiftB gB := by
    simp only [W, M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hWM]
  have hEntry (a1 b1 a2 b2 : Qubit) :
      ((localLiftB gB)ᴴ * M * localLiftB gB) ((a1, b1), u') ((a2, b2), v') =
        siteBlock (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) (π u') (π v') a1 a2 *
          ((U u')ᴴ * OB * U v') b1 b2 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hMid (p : Path) (m : Bus B) :
        ((localLiftB gB)ᴴ * M) ((a1, b1), u') (p, m) =
          ∑ b1' : Qubit, star (U u' b1' b1) * M ((a1, b1'), π u') (p, m) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      conv_lhs => rw [Fintype.sum_prod_type]
      simp only [Matrix.conjTranspose_apply]
      rw [Finset.sum_eq_single a1]
      · refine Finset.sum_congr rfl fun b1' _ => ?_
        rw [Finset.sum_eq_single (π u')]
        · simp [localLiftB_monomial_entry gB π U hForm]
        · intro m' _ hm'; simp [localLiftB_monomial_entry gB π U hForm, hm']
        · intro hm'; exact (hm' (Finset.mem_univ (π u'))).elim
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b1' _ => Finset.sum_eq_zero fun m' _ => ?_
        simp [localLiftB_monomial_entry gB π U hForm, ha']
      · intro ha'; exact (ha' (Finset.mem_univ a1)).elim
    simp_rw [hMid]
    conv_lhs => rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a2]
    · have hInner (b2' : Qubit) :
          (∑ m : Bus B,
            (∑ b1' : Qubit, star (U u' b1' b1) * M ((a1, b1'), π u') ((a2, b2'), m)) *
              localLiftB gB ((a2, b2'), m) ((a2, b2), v')) =
          (∑ b1' : Qubit, star (U u' b1' b1) * M ((a1, b1'), π u') ((a2, b2'), π v')) *
            U v' b2' b2 := by
        rw [Finset.sum_eq_single (π v')]
        · simp [localLiftB_monomial_entry gB π U hForm]
        · intro m _ hm; simp [localLiftB_monomial_entry gB π U hForm, hm]
        · intro hm; exact (hm (Finset.mem_univ (π v'))).elim
      simp_rw [hInner]
      have hMval (b1' b2' : Qubit) :
          M ((a1, b1'), π u') ((a2, b2'), π v') =
            siteBlock (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) (π u') (π v') a1 a2 *
              OB b1' b2' := by
        have hE := congrFun (congrFun (liftA_heisenberg_tensor_entry gA OA OB (π u') (π v')) (a1, b1')) (a2, b2')
        simpa [M, mediatorEntry, Matrix.kroneckerMap_apply] using hE
      simp_rw [hMval]
      let sVal : ℂ := siteBlock (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) (π u') (π v') a1 a2
      change (∑ b2' : Qubit, (∑ b1' : Qubit, star (U u' b1' b1) * (sVal * OB b1' b2')) * U v' b2' b2) =
        sVal * ((U u')ᴴ * OB * U v') b1 b2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b2' _ => Finset.sum_congr rfl fun b1' _ => by ring
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b2' _ => Finset.sum_eq_zero fun m _ => ?_
      simp [localLiftB_monomial_entry gB π U hForm, ha']
    · intro ha'; exact (ha' (Finset.mem_univ a2)).elim
  have hBus :
      (∑ p : Path, ∑ m : Bus B,
        (((localLiftB gB)ᴴ * M * localLiftB gB) *
          (ctx.ω.matrix ⊗ₖ Matrix.single v' u' (1 : ℂ))) (p, m) (p, m)) =
      ∑ p : Path, ∑ q : Path,
        ((localLiftB gB)ᴴ * M * localLiftB gB) (p, u') (q, v') * ctx.ω.matrix q p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single u']
    · rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_eq_single v']
      · simp [Matrix.kroneckerMap_apply]
      · intro n _ hn; simp [Matrix.kroneckerMap_apply, Ne.symm hn]
      · intro hn; exact (hn (Finset.mem_univ v')).elim
    · intro m _ hm
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun n _ => by
        simp [Matrix.kroneckerMap_apply, Ne.symm hm]
    · intro hm; exact (hm (Finset.mem_univ u')).elim
  conv_lhs => rw [Matrix.trace, Fintype.sum_prod_type]; simp only [Matrix.diag_apply]
  rw [hBus]
  let MA : QMat := siteBlock (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) (π u') (π v')
  let MB : QMat := (U u')ᴴ * OB * U v'
  change (∑ p : Path, ∑ q : Path, ((localLiftB gB)ᴴ * M * localLiftB gB) (p, u') (q, v') * ctx.ω.matrix q p) =
    (MA * sliceA_r3 ctx.ω.matrix MB).trace
  simp only [Fintype.sum_prod_type, hEntry]
  change (∑ a1 : Qubit, ∑ b1 : Qubit, ∑ a2 : Qubit, ∑ b2 : Qubit,
      MA a1 a2 * MB b1 b2 * ctx.ω.matrix (a2, b2) (a1, b1)) =
    (MA * sliceA_r3 ctx.ω.matrix MB).trace
  conv_rhs =>
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, sliceA_r3, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a2 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring

/-- Helper: trace evaluation of `localLiftA gA * localLiftB gB * D` on `Matrix.single v' u' 1`
when `gB` has monomial columns `(π, U)`. -/
private lemma trace_localLiftA_mul_monomialB_mul_D_single
    (ctx : QuantumContext B) (gA gB : SiteGate B)
    (π : Bus B ≃ Bus B) (U : Bus B → QMat)
    (hForm : ∀ b' j b i, gB (b', j) (b, i) = if j = π i then U i b' b else 0)
    (u' v' : Bus B) (OA OB : QMat) :
    ((OA ⊗ₖ OB) * partialTraceRight
      ((localLiftA gA * localLiftB gB * sharedTemporalOp ctx.LA ctx.LB) *
        (ctx.ω.matrix ⊗ₖ Matrix.single v' u' (1 : ℂ)) *
        (localLiftA gA * localLiftB gB * sharedTemporalOp ctx.LA ctx.LB)ᴴ)).trace =
    (((ctx.LA u'.1)ᴴ *
      siteBlock (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) (π u') (π v') *
      ctx.LA v'.1) *
      sliceA_r3 ctx.ω.matrix ((ctx.LB u'.1)ᴴ * (U u')ᴴ * OB * U v' * ctx.LB v'.1)).trace := by
  let D : Gate (Bus B) := sharedTemporalOp ctx.LA ctx.LB
  let W0 : Gate (Bus B) := localLiftA gA * localLiftB gB
  let W : Gate (Bus B) := W0 * D
  have hCycle :
      ((OA ⊗ₖ OB) * partialTraceRight
        (W * (ctx.ω.matrix ⊗ₖ Matrix.single v' u' (1 : ℂ)) * Wᴴ)).trace =
      ((Dᴴ * (W0ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W0) * D) *
        (ctx.ω.matrix ⊗ₖ Matrix.single v' u' (1 : ℂ))).trace := by
    rw [trace_mul_partialTraceRight]
    calc (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (W * (ctx.ω.matrix ⊗ₖ Matrix.single v' u' (1 : ℂ)) * Wᴴ)).trace
        = (Wᴴ * (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (W * (ctx.ω.matrix ⊗ₖ Matrix.single v' u' (1 : ℂ))))).trace := by
          rw [← Matrix.mul_assoc (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))),
            Matrix.trace_mul_comm]
      _ = ((Dᴴ * (W0ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W0) * D) *
          (ctx.ω.matrix ⊗ₖ Matrix.single v' u' (1 : ℂ))).trace := by
          simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hCycle]
  let K : Gate (Bus B) := W0ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W0
  let BA : QMat := siteBlock (gAᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) (π u') (π v')
  let BB : QMat := (U u')ᴴ * OB * U v'
  have hKentry (a1 b1 a2 b2 : Qubit) :
      K ((a1, b1), u') ((a2, b2), v') = BA a1 a2 * BB b1 b2 := by
    let M : Gate (Bus B) := (localLiftA gA)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA gA
    have hKM : K = (localLiftB gB)ᴴ * M * localLiftB gB := by
      simp only [K, W0, M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hKM, Matrix.mul_apply, Fintype.sum_prod_type]
    have hMid (p : Path) (m : Bus B) :
        ((localLiftB gB)ᴴ * M) ((a1, b1), u') (p, m) =
          ∑ b1' : Qubit, star (U u' b1' b1) * M ((a1, b1'), π u') (p, m) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      conv_lhs => rw [Fintype.sum_prod_type]
      simp only [Matrix.conjTranspose_apply]
      rw [Finset.sum_eq_single a1]
      · refine Finset.sum_congr rfl fun b1' _ => ?_
        rw [Finset.sum_eq_single (π u')]
        · simp [localLiftB_monomial_entry gB π U hForm]
        · intro m' _ hm'; simp [localLiftB_monomial_entry gB π U hForm, hm']
        · intro hm'; exact (hm' (Finset.mem_univ (π u'))).elim
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b1' _ => Finset.sum_eq_zero fun m' _ => ?_
        simp [localLiftB_monomial_entry gB π U hForm, ha']
      · intro ha'; exact (ha' (Finset.mem_univ a1)).elim
    simp_rw [hMid]
    conv_lhs => rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a2]
    · have hInner (b2' : Qubit) :
          (∑ m : Bus B,
            (∑ b1' : Qubit, star (U u' b1' b1) * M ((a1, b1'), π u') ((a2, b2'), m)) *
              localLiftB gB ((a2, b2'), m) ((a2, b2), v')) =
          (∑ b1' : Qubit, star (U u' b1' b1) * M ((a1, b1'), π u') ((a2, b2'), π v')) *
            U v' b2' b2 := by
        rw [Finset.sum_eq_single (π v')]
        · simp [localLiftB_monomial_entry gB π U hForm]
        · intro m _ hm; simp [localLiftB_monomial_entry gB π U hForm, hm]
        · intro hm; exact (hm (Finset.mem_univ (π v'))).elim
      simp_rw [hInner]
      have hMval (b1' b2' : Qubit) :
          M ((a1, b1'), π u') ((a2, b2'), π v') = BA a1 a2 * OB b1' b2' := by
        have hE := congrFun (congrFun (liftA_heisenberg_tensor_entry gA OA OB (π u') (π v')) (a1, b1')) (a2, b2')
        simpa [M, BA, mediatorEntry, Matrix.kroneckerMap_apply] using hE
      simp_rw [hMval]
      simp only [BB, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b2' _ => Finset.sum_congr rfl fun b1' _ => by ring
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b2' _ => Finset.sum_eq_zero fun m _ => ?_
      simp [localLiftB_monomial_entry gB π U hForm, ha']
    · intro ha'; exact (ha' (Finset.mem_univ a2)).elim
  have hDentry (a1 b1 a2 b2 : Qubit) :
      (Dᴴ * K * D) ((a1, b1), u') ((a2, b2), v') =
        ((ctx.LA u'.1)ᴴ * BA * ctx.LA v'.1) a1 a2 *
          ((ctx.LB u'.1)ᴴ * BB * ctx.LB v'.1) b1 b2 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hMid (p : Path) (m : Bus B) :
        (Dᴴ * K) ((a1, b1), u') (p, m) =
          ∑ a1' : Qubit, ∑ b1' : Qubit,
            star (ctx.LA u'.1 a1' a1) * star (ctx.LB u'.1 b1' b1) * K ((a1', b1'), u') (p, m) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      conv_lhs => rw [Fintype.sum_prod_type]
      simp only [Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun a1' _ => Finset.sum_congr rfl fun b1' _ => ?_
      rw [Finset.sum_eq_single u']
      · simp [D, sharedTemporalOp_entry]
      · intro m' _ hm'; simp [D, sharedTemporalOp_entry, hm']
      · intro hm'; exact (hm' (Finset.mem_univ u')).elim
    simp_rw [hMid]
    conv_lhs => rw [Fintype.sum_prod_type]
    have hR (a2' b2' : Qubit) :
        (∑ m : Bus B,
          (∑ a1' : Qubit, ∑ b1' : Qubit,
            star (ctx.LA u'.1 a1' a1) * star (ctx.LB u'.1 b1' b1) *
              K ((a1', b1'), u') ((a2', b2'), m)) * D ((a2', b2'), m) ((a2, b2), v')) =
        (∑ a1' : Qubit, ∑ b1' : Qubit,
          star (ctx.LA u'.1 a1' a1) * star (ctx.LB u'.1 b1' b1) *
            (BA a1' a2' * BB b1' b2')) * (ctx.LA v'.1 a2' a2 * ctx.LB v'.1 b2' b2) := by
      rw [Finset.sum_eq_single v']
      · simp [D, sharedTemporalOp_entry, hKentry]
      · intro m _ hm; simp [D, sharedTemporalOp_entry, hm]
      · intro hm; exact (hm (Finset.mem_univ v')).elim
    simp_rw [hR]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b2' _ => ?_
    conv_lhs => arg 2; ext a2'; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b1' _ => Finset.sum_congr rfl fun a2' _ =>
      Finset.sum_congr rfl fun a1' _ => by ring
  have hBus :
      (∑ p : Path, ∑ m : Bus B,
        ((Dᴴ * K * D) * (ctx.ω.matrix ⊗ₖ Matrix.single v' u' (1 : ℂ))) (p, m) (p, m)) =
      ∑ p : Path, ∑ q : Path,
        (Dᴴ * K * D) (p, u') (q, v') * ctx.ω.matrix q p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single u']
    · rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_eq_single v']
      · simp [Matrix.kroneckerMap_apply]
      · intro n _ hn; simp [Matrix.kroneckerMap_apply, Ne.symm hn]
      · intro hn; exact (hn (Finset.mem_univ v')).elim
    · intro m _ hm
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun n _ => by
        simp [Matrix.kroneckerMap_apply, Ne.symm hm]
    · intro hm; exact (hm (Finset.mem_univ u')).elim
  conv_lhs => rw [Matrix.trace, Fintype.sum_prod_type]; simp only [Matrix.diag_apply]
  rw [hBus]
  have hBBeq : (ctx.LB u'.1)ᴴ * BB * ctx.LB v'.1 =
      (ctx.LB u'.1)ᴴ * (U u')ᴴ * OB * U v' * ctx.LB v'.1 := by
    simp only [BB, Matrix.mul_assoc]
  rw [← hBBeq]
  let MA : QMat := (ctx.LA u'.1)ᴴ * BA * ctx.LA v'.1
  let MB : QMat := (ctx.LB u'.1)ᴴ * BB * ctx.LB v'.1
  change (∑ p : Path, ∑ q : Path, (Dᴴ * K * D) (p, u') (q, v') * ctx.ω.matrix q p) =
    (MA * sliceA_r3 ctx.ω.matrix MB).trace
  simp only [Fintype.sum_prod_type, hDentry]
  change (∑ a1 : Qubit, ∑ b1 : Qubit, ∑ a2 : Qubit, ∑ b2 : Qubit,
      MA a1 a2 * MB b1 b2 * ctx.ω.matrix (a2, b2) (a1, b1)) =
    (MA * sliceA_r3 ctx.ω.matrix MB).trace
  conv_rhs =>
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, sliceA_r3, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a2 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring

/-- **UNIVERSAL MONOMIAL-BOB SHIFTED CUT-ZERO LAW (ALL 4 REGIMES, 100% `LB`-FREE!):**
For ANY admitted Alice gate `gA ∈ ctx.G` and ANY admitted monomial Bob gate `gB ∈ ctx.G`
(with bus permutation `π` and unitaries `U`), if `u' := π.symm u`, `v' := π.symm v` satisfy
`u' ≠ v'`, `h.H u' v' = 0`, and `(ctx.LA u'.1)ᴴ * pauliZ * ctx.LA v'.1 ∉ ℂ • pauliZ`, then
`siteBlock (gAᴴ * (O ⊗ₖ 1) * gA) u v = 0` for ALL `O : QMat`! -/
theorem eq_tilted_monomialBob_shifted_off_edge_siteBlock_zero
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (gA gB : SiteGate B) (hgA : localLiftA gA ∈ ctx.G) (hgB : localLiftB gB ∈ ctx.G)
    (π : Bus B ≃ Bus B) (U : Bus B → QMat)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hForm : ∀ b' j b i, gB (b', j) (b, i) = if j = π i then U i b' b else 0)
    (O : QMat) (u v : Bus B)
    (hne : π.symm u ≠ π.symm v)
    (hOff : h.H (π.symm u) (π.symm v) = 0)
    (hNotZ : ∀ w : ℂ, (ctx.LA (π.symm u).1)ᴴ * pauliZ * ctx.LA (π.symm v).1 ≠ w • pauliZ) :
    siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) u v = 0 := by
  let u' := π.symm u
  let v' := π.symm v
  have hne' : u' ≠ v' := hne
  have hOff' : h.H u' v' = 0 := hOff
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single v' u' (1 : ℂ)) := by
    rw [h.kernel]
    refine ⟨fun k => ?_, ?_⟩
    · simp only [Matrix.single_apply]
      by_cases h1 : v' = k
      · subst h1; simp [hne']
      · simp [h1]
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single u']
      · rw [Finset.sum_eq_single v']
        · simp [hOff']
        · intro k _ hk; simp [Ne.symm hk]
        · intro hk; exact (hk (Finset.mem_univ v')).elim
      · intro k _ hk
        refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hk]
      · intro hk; exact (hk (Finset.mem_univ u')).elim
  have hW1mem : localLiftA gA * localLiftB gB ∈ ctx.G := ctx.hG_mul _ hgA _ hgB
  have hW2mem : localLiftA gA * localLiftB gB * sharedTemporalOp ctx.LA ctx.LB ∈ ctx.G :=
    ctx.hG_mul _ hW1mem _ ctx.hD_mem
  have hLBuL : (ctx.LB u'.1)ᴴ * ctx.LB u'.1 = 1 := (ctx.hLB_unit u'.1).1
  have hLBvL : (ctx.LB v'.1)ᴴ * ctx.LB v'.1 = 1 := (ctx.hLB_unit v'.1).1
  -- Step 1: `W1 = localLiftA gA * localLiftB gB` forces `B_{u,v}(O) = z • pauliZ`.
  have hOrth1 : ∀ Y ∈ sliceSubspaceA_r3 ctx.ω.matrix,
      (siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) u v * Y).trace = 0 := by
    rintro Y ⟨OB', rfl⟩
    let OB : QMat := U u' * OB' * (U v')ᴴ
    have hOB : (U u')ᴴ * OB * U v' = OB' := by
      simp only [OB, ← Matrix.mul_assoc, hU u', Matrix.one_mul]
      rw [Matrix.mul_assoc, hU v', Matrix.mul_one]
    have hAnn1 := (ctx.hAnn _ hW1mem _ hKer).1
    have hTr0 : ((O ⊗ₖ OB) * partialTraceRight
        ((localLiftA gA * localLiftB gB) *
          (ctx.ω.matrix ⊗ₖ Matrix.single v' u' (1 : ℂ)) *
          (localLiftA gA * localLiftB gB)ᴴ)).trace = 0 := by
      rw [hAnn1, Matrix.mul_zero, Matrix.trace_zero]
    rw [trace_localLiftA_mul_monomialB_single ctx gA gB π U hForm u' v' O OB,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, hOB] at hTr0
    exact hTr0
  obtain ⟨z, hz⟩ := eq_tilted_annihilator_mem_span_pauliZ ctx h _ hOrth1
  -- Step 2: `W2 = localLiftA gA * localLiftB gB * D` forces `z • ((LA u'.1)ᴴ Z (LA v'.1)) ∈ ℂ • Z`.
  have hOrth2 : ∀ Y ∈ sliceSubspaceA_r3 ctx.ω.matrix,
      (((ctx.LA u'.1)ᴴ *
        siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) u v *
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
        ((localLiftA gA * localLiftB gB * sharedTemporalOp ctx.LA ctx.LB) *
          (ctx.ω.matrix ⊗ₖ Matrix.single v' u' (1 : ℂ)) *
          (localLiftA gA * localLiftB gB * sharedTemporalOp ctx.LA ctx.LB)ᴴ)).trace = 0 := by
      rw [hAnn2, Matrix.mul_zero, Matrix.trace_zero]
    rw [trace_localLiftA_mul_monomialB_mul_D_single ctx gA gB π U hForm u' v' O OB,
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

/-- Reusable helper: if `gA ∈ ctx.G` maps every component `c` in `OrdSet` (where `OrdSet = {x | x.1 = c₁}`)
after shifting by a permutation `π` to a bare subset `S_c` of the same cardinality, then
`gA * siteSupport (OrdSet.image π) * gAᴴ = siteSupport S₁` and `gA * siteSupport ((orderZeroSet B).image π) * gAᴴ = siteSupport S₀`! -/
private lemma bare_image_of_ordSet_comp_bare_shifted
    {ctx : QuantumContext B} (h : EquatorialTiltedMatchingContext ctx)
    (hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1)
    (gA : SiteGate B) (hgAU : gAᴴ * gA = 1) (π : Bus B ≃ Bus B) (c1 : Qubit)
    (hCompBare : ∀ comp : GraphComp h.H h.hermitian,
      compSet h.H h.hermitian comp ⊆ Finset.univ.filter (fun x : Bus B => x.1 = c1) →
      ∃ S : Finset (Bus B),
        S.card = (compSet h.H h.hermitian comp).card ∧
        gA * siteSupport ((compSet h.H h.hermitian comp).image π) * gAᴴ = siteSupport S) :
    ∃ S₀ : Finset (Bus B),
      S₀.card = (orderZeroSet B).card ∧
      gA * siteSupport ((orderZeroSet B).image π) * gAᴴ = siteSupport S₀ := by
  have hgAR : gA * gAᴴ = 1 := mul_eq_one_comm.mp hgAU
  let OrdSet : Finset (Bus B) := Finset.univ.filter (fun x : Bus B => x.1 = c1)
  let OrdComps : Finset (GraphComp h.H h.hermitian) :=
    Finset.univ.filter (fun comp => compSet h.H h.hermitian comp ⊆ OrdSet)
  choose fS hfSc hfSmap using fun c : OrdComps => hCompBare c.1 (Finset.mem_filter.mp c.2).2
  have hDisjImg : Set.PairwiseDisjoint (OrdComps.attach : Set OrdComps) fS := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hza hzb
    have hDisjSrc : siteSupport ((compSet h.H h.hermitian a.1).image π) *
        siteSupport ((compSet h.H h.hermitian b.1).image π) = 0 := by
      ext ⟨q1, m1⟩ ⟨q2, m2⟩
      simp only [siteSupport, ← Matrix.mul_kronecker_mul, Matrix.one_mul, mediatorSupportProj,
        Matrix.diagonal_mul_diagonal, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.diagonal_apply, Matrix.zero_apply]
      by_cases hm : m1 = m2
      · subst hm
        by_cases ha : m1 ∈ (compSet h.H h.hermitian a.1).image π
        · have hb : m1 ∉ (compSet h.H h.hermitian b.1).image π := by
            intro hb
            obtain ⟨xa, hxa, hxaEq⟩ := Finset.mem_image.mp ha
            obtain ⟨xb, hxb, hxbEq⟩ := Finset.mem_image.mp hb
            have hEqx : xa = xb := π.injective (hxaEq.trans hxbEq.symm)
            exact hab (Subtype.ext (compSet_eq_of_mem h.hermitian a.1 b.1 xa hxa (hEqx ▸ hxb)))
          simp [ha, hb]
        · simp [ha]
      · simp [hm]
    have hProd0 : siteSupport (fS a) * siteSupport (fS b) = 0 := by
      rw [← hfSmap a, ← hfSmap b]
      calc (gA * siteSupport ((compSet h.H h.hermitian a.1).image π) * gAᴴ) *
            (gA * siteSupport ((compSet h.H h.hermitian b.1).image π) * gAᴴ)
          = gA * siteSupport ((compSet h.H h.hermitian a.1).image π) * (gAᴴ * gA) *
            siteSupport ((compSet h.H h.hermitian b.1).image π) * gAᴴ := by
              simp only [Matrix.mul_assoc]
        _ = gA * (siteSupport ((compSet h.H h.hermitian a.1).image π) *
            siteSupport ((compSet h.H h.hermitian b.1).image π)) * gAᴴ := by
              rw [hgAU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hDisjSrc, Matrix.mul_zero, Matrix.zero_mul]
    have hEnt := congrFun (congrFun hProd0 (0, z)) (0, z)
    simp only [siteSupport, ← Matrix.mul_kronecker_mul, mediatorSupportProj,
      Matrix.diagonal_mul_diagonal, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
      Matrix.diagonal_apply_eq, hza, hzb, ↓reduceIte, mul_one, Matrix.zero_apply] at hEnt
    exact one_ne_zero hEnt
  have hDisjOrig : Set.PairwiseDisjoint (OrdComps.attach : Set OrdComps)
      (fun c => (compSet h.H h.hermitian c.1).image π) := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hza hzb
    obtain ⟨xa, hxa, hxaEq⟩ := Finset.mem_image.mp hza
    obtain ⟨xb, hxb, hxbEq⟩ := Finset.mem_image.mp hzb
    have hEqx : xa = xb := π.injective (hxaEq.trans hxbEq.symm)
    exact hab (Subtype.ext (compSet_eq_of_mem h.hermitian a.1 b.1 xa hxa (hEqx ▸ hxb)))
  have hBiUnion : OrdComps.attach.biUnion (fun c => (compSet h.H h.hermitian c.1).image π) =
      OrdSet.image π := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_image]
    constructor
    · rintro ⟨comp, hcomp, x, hx, rfl⟩
      exact ⟨x, (Finset.mem_filter.mp hcomp).2 hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      let comp : GraphComp h.H h.hermitian := Quotient.mk _ x
      have hxIn : x ∈ compSet h.H h.hermitian comp := compSet_mem_self h.hermitian x
      have hSub : compSet h.H h.hermitian comp ⊆ OrdSet := by
        intro y hy
        simp only [OrdSet, Finset.mem_filter, Finset.mem_univ, true_and]
        have hRel : graphReach h.H x y :=
          Quotient.exact ((Finset.mem_filter.mp hy).2.symm)
        have hOrderEq : ∀ u v : Bus B, graphReach h.H u v → u.1 = v.1 := by
          intro u v hR
          induction hR with
          | refl => rfl
          | tail _ hstep ih => exact ih.trans (hAllSame _ _ hstep.2)
        exact (hOrderEq x y hRel).symm.trans (Finset.mem_filter.mp hx).2
      exact ⟨comp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSub⟩, x, hxIn, rfl⟩
  let Sc1 : Finset (Bus B) := OrdComps.attach.biUnion fS
  have hSiteSum (T : Finset (OrdComps)) (F : OrdComps → Finset (Bus B))
      (hDisj : Set.PairwiseDisjoint (T : Set OrdComps) F) :
      siteSupport (T.biUnion F) = ∑ c ∈ T, siteSupport (F c) := by
    ext ⟨q1, m1⟩ ⟨q2, m2⟩
    simp only [siteSupport, mediatorSupportProj, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.diagonal_apply]
    by_cases hq : q1 = q2 <;> by_cases hm : m1 = m2
    · subst hq hm
      simp only [↓reduceIte, one_mul]
      by_cases hIn : m1 ∈ T.biUnion F
      · obtain ⟨c0, hc0, hm0⟩ := Finset.mem_biUnion.mp hIn
        simp only [hIn, ↓reduceIte]
        rw [Finset.sum_eq_single c0]
        · simp [hm0]
        · intro c hc hne
          have hNot : m1 ∉ F c :=
            Finset.disjoint_left.mp (hDisj hc0 hc hne.symm) hm0
          simp [hNot]
        · intro hc0'; exact (hc0' hc0).elim
      · simp only [hIn, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun c hc => ?_
        have hNot : m1 ∉ F c := fun hm' => hIn (Finset.mem_biUnion.mpr ⟨c, hc, hm'⟩)
        simp [hNot]
    · simp [hq, hm]
    · simp [hq, hm]
    · simp [hq, hm]
  have hMapOrd : gA * siteSupport (OrdSet.image π) * gAᴴ = siteSupport Sc1 := by
    rw [← hBiUnion, hSiteSum OrdComps.attach _ hDisjOrig, hSiteSum OrdComps.attach fS hDisjImg,
      Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun c _ => hfSmap c
  have hCardOrd : Sc1.card = OrdSet.card := by
    calc Sc1.card = ∑ c ∈ OrdComps.attach, (fS c).card := Finset.card_biUnion hDisjImg
      _ = ∑ c ∈ OrdComps.attach, (compSet h.H h.hermitian c.1).card :=
          Finset.sum_congr rfl fun c _ => hfSc c
      _ = ∑ c ∈ OrdComps.attach, ((compSet h.H h.hermitian c.1).image π).card :=
          Finset.sum_congr rfl fun c _ => (Finset.card_image_of_injective _ π.injective).symm
      _ = (OrdSet.image π).card := by rw [← hBiUnion, Finset.card_biUnion hDisjOrig]
      _ = OrdSet.card := Finset.card_image_of_injective _ π.injective
  rcases qubit_eq_zero_or_one c1 with rfl | rfl
  · exact ⟨Sc1, hCardOrd, hMapOrd⟩
  · -- `c1 = 1`: take complement `Finset.univ \ Sc1`!
    let S₀ : Finset (Bus B) := Finset.univ \ Sc1
    have hCompOrd : ((orderZeroSet B).image π) = Finset.univ \ (OrdSet.image π) := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, orderZeroSet,
        OrdSet, Finset.mem_filter]
      constructor
      · rintro ⟨x, hx0, rfl⟩ ⟨y, hy1, hyEq⟩
        have hxy : x = y := π.injective hyEq.symm
        rw [← hxy, hx0] at hy1
        exact (by decide : (0 : Qubit) ≠ 1) hy1
      · intro hNot
        refine ⟨π.symm z, ?_, Equiv.apply_symm_apply π z⟩
        rcases qubit_eq_zero_or_one (π.symm z).1 with h0 | h1
        · exact h0
        · exact (hNot ⟨π.symm z, h1, Equiv.apply_symm_apply π z⟩).elim
    have hSupportComp (T : Finset (Bus B)) :
        siteSupport (Finset.univ \ T) = 1 - siteSupport T := by
      ext ⟨q1, m1⟩ ⟨q2, m2⟩
      simp only [siteSupport, mediatorSupportProj, Matrix.sub_apply, Matrix.one_apply,
        Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      by_cases hq : q1 = q2
      · subst hq
        by_cases hm : m1 = m2
        · subst hm; by_cases ht : m1 ∈ T <;> simp [ht]
        · simp [hm]
      · simp [hq]
    have hMap0 : gA * siteSupport ((orderZeroSet B).image π) * gAᴴ = siteSupport S₀ := by
      rw [hCompOrd, hSupportComp, hSupportComp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        hgAR, hMapOrd]
    have hCard0 : S₀.card = (orderZeroSet B).card := by
      have h1 : S₀.card = Fintype.card (Bus B) - Sc1.card := by
        simp [S₀, Finset.card_sdiff]
      have h2 : ((orderZeroSet B).image π).card = Fintype.card (Bus B) - (OrdSet.image π).card := by
        rw [hCompOrd]; simp [Finset.card_sdiff]
      rw [Finset.card_image_of_injective _ π.injective, Finset.card_image_of_injective _ π.injective] at h2
      omega
    exact ⟨S₀, hCard0, hMap0⟩

/-- **REGIME-2 `edgeCount ≥ 3` `hAllSame` `localLiftA gA * localLiftB gB` BARE-SUBSET `orderProj 0`
TRANSPORT (ARBITRARY NON-MONOMIAL `gA`, MONOMIAL `gB`!):**
In strict Regime 2 (`(P00 ∧ ¬P11) ∨ (¬P00 ∧ P11)`), `3 ≤ h.edgeCount`, `hAllSame`, EVERY product
`localLiftA gA * localLiftB gB` with `HasDiagonalMediatorOrbit gB` maps `wholeCompProj (orderZeroSet B)`
to a bare bus-subset projection `wholeCompProj S₀` — ZERO `ZeroOffPhaseA`, ZERO `all_Z`! -/
theorem eq_tilted_regime2_strict_allSame_ge3_monomialBob_then_alice_orderZero_bare
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount3 : 3 ≤ h.edgeCount)
    (hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1)
    (hReg2 : ((∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∧
              (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
             ((∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
              (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ)))
    (gA gB : SiteGate B) (hgA : localLiftA gA ∈ ctx.G) (hgB : localLiftB gB ∈ ctx.G)
    (hDiagB : HasDiagonalMediatorOrbit gB) :
    ∃ S₀ : Finset (Bus B),
      S₀.card = (orderZeroSet B).card ∧
      (localLiftA gA * localLiftB gB) * wholeCompProj (orderZeroSet B) *
        (localLiftA gA * localLiftB gB)ᴴ = wholeCompProj S₀ := by
  have hgAU : gAᴴ * gA = 1 := localLiftA_unitary_left gA (ctx.hG_unit _ hgA).1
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
  -- Pick the `¬P_{c1, c1}` order `c1`:
  have hWork (c1 : Qubit) (hNotPc1 : ∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ) :
      ∃ S₀ : Finset (Bus B),
        S₀.card = (orderZeroSet B).card ∧
        gA * siteSupport ((orderZeroSet B).image π) * gAᴴ = siteSupport S₀ := by
    refine bare_image_of_ordSet_comp_bare_shifted h hAllSame gA hgAU π c1 ?_
    intro comp hSub
    have hCut : ∀ (O : QMat) (m1 m2 : Bus B),
        (m1 ∈ (compSet h.H h.hermitian comp).image π ∧ m2 ∉ (compSet h.H h.hermitian comp).image π ∨
         m1 ∉ (compSet h.H h.hermitian comp).image π ∧ m2 ∈ (compSet h.H h.hermitian comp).image π) →
        siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) m1 m2 = 0 := by
      intro O m1 m2 hSide
      have hSide' :
          (π.symm m1 ∈ compSet h.H h.hermitian comp ∧ π.symm m2 ∉ compSet h.H h.hermitian comp) ∨
          (π.symm m1 ∉ compSet h.H h.hermitian comp ∧ π.symm m2 ∈ compSet h.H h.hermitian comp) := by
        have hMemIff (m : Bus B) :
            m ∈ (compSet h.H h.hermitian comp).image π ↔ π.symm m ∈ compSet h.H h.hermitian comp := by
          constructor
          · intro hm; obtain ⟨y, hy, hyEq⟩ := Finset.mem_image.mp hm
            rw [← hyEq, Equiv.symm_apply_apply]; exact hy
          · intro hm; exact Finset.mem_image.mpr ⟨π.symm m, hm, Equiv.apply_symm_apply π m⟩
        simpa only [hMemIff] using hSide
      have hne : π.symm m1 ≠ π.symm m2 := by
        rcases hSide' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact fun eq => h2 (eq ▸ h1)
        · exact fun eq => h1 (eq.symm ▸ h2)
      have hOff : h.H (π.symm m1) (π.symm m2) = 0 := by
        rcases hSide' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · by_contra hneH; exact h2 (compSet_edge_mem h.hermitian comp _ _ h1 hneH)
        · by_contra hneH
          have hHyx : h.H (π.symm m2) (π.symm m1) ≠ 0 := by
            have hEq : h.H (π.symm m2) (π.symm m1) = star (h.H (π.symm m1) (π.symm m2)) := by
              simpa [Matrix.conjTranspose_apply] using
                (congrFun (congrFun h.hermitian.eq (π.symm m2)) (π.symm m1)).symm
            rw [hEq]; exact star_ne_zero.mpr hneH
          exact h1 (compSet_edge_mem h.hermitian comp _ _ h2 hHyx)
      refine eq_tilted_monomialBob_shifted_off_edge_siteBlock_zero ctx h gA gB hgA hgB π U hU hForm
        O m1 m2 hne hOff ?_
      by_cases hCross : (π.symm m1).1 ≠ (π.symm m2).1
      · rcases qubit_eq_zero_or_one (π.symm m1).1 with h1 | h1 <;>
          rcases qubit_eq_zero_or_one (π.symm m2).1 with h2 | h2
        · exact (hCross (h1.trans h2.symm)).elim
        · rw [h1, h2]; exact hNotP01
        · rw [h1, h2]; exact hNotP10
        · exact (hCross (h1.trans h2.symm)).elim
      · push_neg at hCross
        have hm1_c1 : (π.symm m1).1 = c1 := by
          rcases hSide' with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact (Finset.mem_filter.mp (hSub h1)).2
          · exact hCross.trans (Finset.mem_filter.mp (hSub h2)).2
        have hm2_c1 : (π.symm m2).1 = c1 := hCross.symm.trans hm1_c1
        rw [hm1_c1, hm2_c1]; exact hNotPc1
    obtain ⟨Q, d, t, hQH, hQI, hQT, hQmap, hQForm⟩ :=
      eq_tilted_subset_comm_gives_strictB2L_proj ctx h gA hgA ((compSet h.H h.hermitian comp).image π) hCut
    have hCardImg : ((compSet h.H h.hermitian comp).image π).card = (compSet h.H h.hermitian comp).card :=
      Finset.card_image_of_injective _ π.injective
    have hLt : ((compSet h.H h.hermitian comp).image π).card < h.edgeCount := by
      rw [hCardImg]; exact lt_of_le_of_lt (h.small comp) (by omega)
    have ht0 := strictB2L_proj_t_zero_of_trace_lt_edgeCount ctx h Q d t hQH hQI hQForm _ hQT hLt
    obtain ⟨S, hSc, hSeq⟩ := diag_proj_eq_mediatorSupportProj Q d hQI
      (by simpa [ht0] using hQForm) _ hQT
    exact ⟨S, hSc.trans hCardImg, by simpa only [hSeq] using hQmap⟩
  obtain ⟨S₀, hS₀c, hS₀map⟩ :
      ∃ S₀ : Finset (Bus B), S₀.card = (orderZeroSet B).card ∧
        gA * siteSupport ((orderZeroSet B).image π) * gAᴴ = siteSupport S₀ := by
    rcases hReg2 with ⟨_, hNot11⟩ | ⟨hNot00, _⟩
    · exact hWork 1 hNot11
    · exact hWork 0 hNot00
  have hMapB := localLiftB_monomial_conj_wholeCompProj gB π U hU hForm (orderZeroSet B)
  have hLiftA (S : Finset (Bus B)) : wholeCompProj S = localLiftA (siteSupport S) := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    by_cases hb : b1 = b2 <;> by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
      simp [wholeCompProj, localLiftA, agLayout, siteSupport, mediatorSupportProj,
        Matrix.kroneckerMap_apply, ha, hb, hm]
  have hMapA : localLiftA gA * wholeCompProj ((orderZeroSet B).image π) * (localLiftA gA)ᴴ =
      wholeCompProj S₀ := by
    rw [hLiftA, hLiftA, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul, hS₀map]
  refine ⟨S₀, hS₀c, ?_⟩
  rw [Matrix.conjTranspose_mul]
  calc (localLiftA gA * localLiftB gB) * wholeCompProj (orderZeroSet B) *
        ((localLiftB gB)ᴴ * (localLiftA gA)ᴴ)
      = localLiftA gA * (localLiftB gB * wholeCompProj (orderZeroSet B) * (localLiftB gB)ᴴ) *
        (localLiftA gA)ᴴ := by simp only [Matrix.mul_assoc]
    _ = wholeCompProj S₀ := by rw [hMapB, hMapA]

/-- **REGIME-2 `edgeCount ≥ 3` `hAllSame` `B₂ * A * B₁` (`B* A* B*`) CLOSURE (ARBITRARY NON-MONOMIAL
`gA`, MONOMIAL `gB₁, gB₂` — ZERO `ZeroOffPhaseA`, ZERO `all_Z`, ZERO `hWeighted`!!):**
Closes depth-2 `A * B` (taking `gB₂ = 1`), depth-2 `B * A` (taking `gB₁ = 1`), depth-3 `B₂ * A * B₁`,
and every arbitrary-length word with one contiguous Alice block bracketed by monomial Bob blocks! -/
theorem false_of_eq_tilted_regime2_strict_allSame_ge3_BAB_monomialBob
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount3 : 3 ≤ h.edgeCount)
    (hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1)
    (hReg2 : ((∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∧
              (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
             ((∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
              (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ)))
    (gA gB₁ gB₂ : SiteGate B)
    (hgA : localLiftA gA ∈ ctx.G) (hgB₁ : localLiftB gB₁ ∈ ctx.G) (hgB₂ : localLiftB gB₂ ∈ ctx.G)
    (hDiagB₁ : HasDiagonalMediatorOrbit gB₁) (hDiagB₂ : HasDiagonalMediatorOrbit gB₂)
    (hT : ctx.T = localLiftB gB₂ * localLiftA gA * localLiftB gB₁) :
    False := by
  obtain ⟨S₀, _, hAB⟩ :=
    eq_tilted_regime2_strict_allSame_ge3_monomialBob_then_alice_orderZero_bare ctx h hCount3
      hAllSame hReg2 gA gB₁ hgA hgB₁ hDiagB₁
  have hCount2' : 2 ≤ ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
      (fun x => (compSet h.H h.hermitian x).card = 2)).card := by
    change 2 ≤ h.edgeCount; omega
  obtain ⟨i1, j1, i2, j2, he1, he2, hDiff⟩ := three_edges_have_two h.H h.hermitian hCount2'
  have hKswap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ k, X k k = 0) ∧ (h.H * X).trace = 0 :=
    fun X => (swap_kernel ctx X).trans (h.kernel X)
  have hgB₂_swap : localLiftA gB₂ ∈ ctx.swap.G := (liftA_mem_swap_iff ctx gB₂).mpr hgB₂
  have hgB₂U : gB₂ᴴ * gB₂ = 1 := localLiftA_unitary_left gB₂ (ctx.swap.hG_unit _ hgB₂_swap).1
  obtain ⟨π₂, U₂, hU₂, hForm₂⟩ := monomial_columns_of_empty_split gB₂ hgB₂U
    (siteA_monomial_of_two_edges ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero hKswap
      i1 j1 i2 j2 he1 he2 hDiff gB₂ hgB₂_swap hDiagB₂)
  have hMapB₂ := localLiftB_monomial_conj_wholeCompProj gB₂ π₂ U₂ hU₂ hForm₂ S₀
  have hWhole : ctx.T * wholeCompProj (orderZeroSet B) * ctx.Tᴴ = wholeCompProj (S₀.image π₂) := by
    rw [hT]
    have hAssoc : localLiftB gB₂ * localLiftA gA * localLiftB gB₁ =
        localLiftB gB₂ * (localLiftA gA * localLiftB gB₁) := by simp only [Matrix.mul_assoc]
    rw [hAssoc, Matrix.conjTranspose_mul]
    calc (localLiftB gB₂ * (localLiftA gA * localLiftB gB₁)) * wholeCompProj (orderZeroSet B) *
          ((localLiftA gA * localLiftB gB₁)ᴴ * (localLiftB gB₂)ᴴ)
        = localLiftB gB₂ *
          ((localLiftA gA * localLiftB gB₁) * wholeCompProj (orderZeroSet B) *
            (localLiftA gA * localLiftB gB₁)ᴴ) * (localLiftB gB₂)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = wholeCompProj (S₀.image π₂) := by rw [hAB, hMapB₂]
  exact false_of_strict_b2_orderProj0_bare_bus_image ctx h.H h.diagonal_zero h.nonzero h.kernel
    (S₀.image π₂) hWhole

end Section1MonomialBobShiftedCutZero

/-! ## Section 2: NEW Regime-2 `edgeCount = 2` Unconditional `P`-Order-Edges `orderProj 0` Closure -/

section Section2Regime2Edge2POrderClose

/-- **UNCONDITIONAL REGIME-2 `2 ≤ h.edgeCount` `P`-ORDER-EDGES `localLiftA gA * localLiftB gB`
BARE-SUBSET `orderProj 0` TRANSPORT (CLOSES `edgeCount = 2`, ZERO `ZeroOffPhaseA`, ZERO `all_Z`!):**
When strict Regime 2 (`P_{c₀,c₀} ∧ ¬P_{c₁,c₁}`) has `2 ≤ h.edgeCount` and all edges lie in `ord c₀`,
every vertex in `ord c₁` is isolated (`|compSet x| = 1 < 2 ≤ h.edgeCount`), so EVERY `gA ∈ ctx.G`
and EVERY monomial `gB ∈ ctx.G` transport `wholeCompProj (orderZeroSet B)` to a bare subset! -/
theorem eq_tilted_regime2_strict_edges_in_P_order_ge2_monomialBob_then_alice_orderZero_bare
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount2 : 2 ≤ h.edgeCount)
    (c0 c1 : Qubit) (hc01 : c0 ≠ c1)
    (hEdgesInC0 : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = c0 ∧ v.1 = c0)
    (hPc0 : ∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ)
    (hNotPc1 : ∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ)
    (gA gB : SiteGate B) (hgA : localLiftA gA ∈ ctx.G) (hgB : localLiftB gB ∈ ctx.G)
    (hDiagB : HasDiagonalMediatorOrbit gB) :
    ∃ S₀ : Finset (Bus B),
      S₀.card = (orderZeroSet B).card ∧
      (localLiftA gA * localLiftB gB) * wholeCompProj (orderZeroSet B) *
        (localLiftA gA * localLiftB gB)ᴴ = wholeCompProj S₀ := by
  have hgAU : gAᴴ * gA = 1 := localLiftA_unitary_left gA (ctx.hG_unit _ hgA).1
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
  have hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1 := fun u v huv =>
    (hEdgesInC0 u v huv).1.trans (hEdgesInC0 u v huv).2.symm
  -- Every component `comp ⊆ ord c1` has cardinality 1 (since all edges lie in `c0 ≠ c1`)!
  have hS₀ : ∃ S₀ : Finset (Bus B),
      S₀.card = (orderZeroSet B).card ∧
      gA * siteSupport ((orderZeroSet B).image π) * gAᴴ = siteSupport S₀ := by
    refine bare_image_of_ordSet_comp_bare_shifted h hAllSame gA hgAU π c1 ?_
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
          have hRel : graphReach h.H x y := by
            have h1 := (Finset.mem_filter.mp hxIn).2
            have h2 := (Finset.mem_filter.mp hy).2
            exact Quotient.exact (h1.trans h2.symm)
          have hEq : ∀ u v : Bus B, graphReach h.H u v → u.1 = c1 → u = v := by
            intro u v hR hu
            induction hR with
            | refl => rfl
            | tail _ hstep ih =>
              have hEq0 := ih
              exact (hc01 ((hEdgesInC0 _ _ hstep.2).1.symm.trans (hEq0 ▸ hu))).elim
          exact (hEq x y hRel (Finset.mem_filter.mp (hSub hxIn)).2).symm
        · intro hy; exact hy ▸ hxIn
      rw [hEqSing, Finset.card_singleton]
    have hCut : ∀ (O : QMat) (m1 m2 : Bus B),
        (m1 ∈ (compSet h.H h.hermitian comp).image π ∧ m2 ∉ (compSet h.H h.hermitian comp).image π ∨
         m1 ∉ (compSet h.H h.hermitian comp).image π ∧ m2 ∈ (compSet h.H h.hermitian comp).image π) →
        siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA) m1 m2 = 0 := by
      intro O m1 m2 hSide
      have hMemIff (m : Bus B) :
          m ∈ (compSet h.H h.hermitian comp).image π ↔ π.symm m ∈ compSet h.H h.hermitian comp := by
        constructor
        · intro hm; obtain ⟨y, hy, hyEq⟩ := Finset.mem_image.mp hm
          rw [← hyEq, Equiv.symm_apply_apply]; exact hy
        · intro hm; exact Finset.mem_image.mpr ⟨π.symm m, hm, Equiv.apply_symm_apply π m⟩
      have hSide' :
          (π.symm m1 ∈ compSet h.H h.hermitian comp ∧ π.symm m2 ∉ compSet h.H h.hermitian comp) ∨
          (π.symm m1 ∉ compSet h.H h.hermitian comp ∧ π.symm m2 ∈ compSet h.H h.hermitian comp) := by
        simpa only [hMemIff] using hSide
      have hne : π.symm m1 ≠ π.symm m2 := by
        rcases hSide' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact fun eq => h2 (eq ▸ h1)
        · exact fun eq => h1 (eq.symm ▸ h2)
      have hOff : h.H (π.symm m1) (π.symm m2) = 0 := by
        rcases hSide' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · by_contra hneH; exact h2 (compSet_edge_mem h.hermitian comp _ _ h1 hneH)
        · by_contra hneH
          have hHyx : h.H (π.symm m2) (π.symm m1) ≠ 0 := by
            have hEq : h.H (π.symm m2) (π.symm m1) = star (h.H (π.symm m1) (π.symm m2)) := by
              simpa [Matrix.conjTranspose_apply] using
                (congrFun (congrFun h.hermitian.eq (π.symm m2)) (π.symm m1)).symm
            rw [hEq]; exact star_ne_zero.mpr hneH
          exact h1 (compSet_edge_mem h.hermitian comp _ _ h2 hHyx)
      refine eq_tilted_monomialBob_shifted_off_edge_siteBlock_zero ctx h gA gB hgA hgB π U hU hForm
        O m1 m2 hne hOff ?_
      by_cases hCross : (π.symm m1).1 ≠ (π.symm m2).1
      · rcases qubit_eq_zero_or_one (π.symm m1).1 with h1 | h1 <;>
          rcases qubit_eq_zero_or_one (π.symm m2).1 with h2 | h2
        · exact (hCross (h1.trans h2.symm)).elim
        · rw [h1, h2]; exact hNotP01
        · rw [h1, h2]; exact hNotP10
        · exact (hCross (h1.trans h2.symm)).elim
      · push_neg at hCross
        have hm1_c1 : (π.symm m1).1 = c1 := by
          rcases hSide' with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact (Finset.mem_filter.mp (hSub h1)).2
          · exact hCross.trans (Finset.mem_filter.mp (hSub h2)).2
        have hm2_c1 : (π.symm m2).1 = c1 := hCross.symm.trans hm1_c1
        rw [hm1_c1, hm2_c1]; exact hNotPc1
    obtain ⟨Q, d, t, hQH, hQI, hQT, hQmap, hQForm⟩ :=
      eq_tilted_subset_comm_gives_strictB2L_proj ctx h gA hgA ((compSet h.H h.hermitian comp).image π) hCut
    have hCardImg : ((compSet h.H h.hermitian comp).image π).card = 1 := by
      rw [Finset.card_image_of_injective _ π.injective, hCard1]
    have hLt : ((compSet h.H h.hermitian comp).image π).card < h.edgeCount := by omega
    have ht0 := strictB2L_proj_t_zero_of_trace_lt_edgeCount ctx h Q d t hQH hQI hQForm _ hQT hLt
    obtain ⟨S, hSc, hSeq⟩ := diag_proj_eq_mediatorSupportProj Q d hQI
      (by simpa [ht0] using hQForm) _ hQT
    exact ⟨S, by rw [hSc, hCardImg, hCard1], by simpa only [hSeq] using hQmap⟩
  obtain ⟨S₀, hS₀c, hS₀map⟩ := hS₀
  have hMapB := localLiftB_monomial_conj_wholeCompProj gB π U hU hForm (orderZeroSet B)
  have hLiftA (S : Finset (Bus B)) : wholeCompProj S = localLiftA (siteSupport S) := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    by_cases hb : b1 = b2 <;> by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
      simp [wholeCompProj, localLiftA, agLayout, siteSupport, mediatorSupportProj,
        Matrix.kroneckerMap_apply, ha, hb, hm]
  have hMapA : localLiftA gA * wholeCompProj ((orderZeroSet B).image π) * (localLiftA gA)ᴴ =
      wholeCompProj S₀ := by
    rw [hLiftA, hLiftA, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul, hS₀map]
  refine ⟨S₀, hS₀c, ?_⟩
  rw [Matrix.conjTranspose_mul]
  calc (localLiftA gA * localLiftB gB) * wholeCompProj (orderZeroSet B) *
        ((localLiftB gB)ᴴ * (localLiftA gA)ᴴ)
      = localLiftA gA * (localLiftB gB * wholeCompProj (orderZeroSet B) * (localLiftB gB)ᴴ) *
        (localLiftA gA)ᴴ := by simp only [Matrix.mul_assoc]
    _ = wholeCompProj S₀ := by rw [hMapB, hMapA]

/-- **UNCONDITIONAL REGIME-2 `2 ≤ h.edgeCount` (INCLUDING `edgeCount = 2`!) `P`-ORDER-EDGES
`B₂ * A * B₁` (`B* A* B*`) CLOSURE (`False`, ZERO `ZeroOffPhaseA`, ZERO `all_Z`, ZERO `hWeighted`!):** -/
theorem false_of_eq_tilted_regime2_strict_edges_in_P_order_ge2_BAB_monomialBob
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount2 : 2 ≤ h.edgeCount)
    (c0 c1 : Qubit) (hc01 : c0 ≠ c1)
    (hEdgesInC0 : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = c0 ∧ v.1 = c0)
    (hPc0 : ∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ)
    (hNotPc1 : ∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ)
    (gA gB₁ gB₂ : SiteGate B)
    (hgA : localLiftA gA ∈ ctx.G) (hgB₁ : localLiftB gB₁ ∈ ctx.G) (hgB₂ : localLiftB gB₂ ∈ ctx.G)
    (hDiagB₁ : HasDiagonalMediatorOrbit gB₁) (hDiagB₂ : HasDiagonalMediatorOrbit gB₂)
    (hT : ctx.T = localLiftB gB₂ * localLiftA gA * localLiftB gB₁) :
    False := by
  obtain ⟨S₀, _, hAB⟩ :=
    eq_tilted_regime2_strict_edges_in_P_order_ge2_monomialBob_then_alice_orderZero_bare ctx h
      hCount2 c0 c1 hc01 hEdgesInC0 hPc0 hNotPc1 gA gB₁ hgA hgB₁ hDiagB₁
  have hCount2' : 2 ≤ ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
      (fun x => (compSet h.H h.hermitian x).card = 2)).card := by
    change 2 ≤ h.edgeCount; omega
  obtain ⟨i1, j1, i2, j2, he1, he2, hDiff⟩ := three_edges_have_two h.H h.hermitian hCount2'
  have hKswap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ k, X k k = 0) ∧ (h.H * X).trace = 0 :=
    fun X => (swap_kernel ctx X).trans (h.kernel X)
  have hgB₂_swap : localLiftA gB₂ ∈ ctx.swap.G := (liftA_mem_swap_iff ctx gB₂).mpr hgB₂
  have hgB₂U : gB₂ᴴ * gB₂ = 1 := localLiftA_unitary_left gB₂ (ctx.swap.hG_unit _ hgB₂_swap).1
  obtain ⟨π₂, U₂, hU₂, hForm₂⟩ := monomial_columns_of_empty_split gB₂ hgB₂U
    (siteA_monomial_of_two_edges ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero hKswap
      i1 j1 i2 j2 he1 he2 hDiff gB₂ hgB₂_swap hDiagB₂)
  have hMapB₂ := localLiftB_monomial_conj_wholeCompProj gB₂ π₂ U₂ hU₂ hForm₂ S₀
  have hWhole : ctx.T * wholeCompProj (orderZeroSet B) * ctx.Tᴴ = wholeCompProj (S₀.image π₂) := by
    rw [hT]
    have hAssoc : localLiftB gB₂ * localLiftA gA * localLiftB gB₁ =
        localLiftB gB₂ * (localLiftA gA * localLiftB gB₁) := by simp only [Matrix.mul_assoc]
    rw [hAssoc, Matrix.conjTranspose_mul]
    calc (localLiftB gB₂ * (localLiftA gA * localLiftB gB₁)) * wholeCompProj (orderZeroSet B) *
          ((localLiftA gA * localLiftB gB₁)ᴴ * (localLiftB gB₂)ᴴ)
        = localLiftB gB₂ *
          ((localLiftA gA * localLiftB gB₁) * wholeCompProj (orderZeroSet B) *
            (localLiftA gA * localLiftB gB₁)ᴴ) * (localLiftB gB₂)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = wholeCompProj (S₀.image π₂) := by rw [hAB, hMapB₂]
  exact false_of_strict_b2_orderProj0_bare_bus_image ctx h.H h.diagonal_zero h.nonzero h.kernel
    (S₀.image π₂) hWhole

end Section2Regime2Edge2POrderClose

/-! ## Section 3: Arbitrary-Depth Mixed `A/B` Word Regime-2 Closure Under `P`-Order-Only Off-Edge Vanishing -/

section Section3Regime2ArbWordZeroOnP

/-- Off-edge vanishing restricted strictly to same-order pairs inside a single order `c : Qubit`. -/
def ZeroOffPhaseOnOrder (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (c : Qubit) (g : SiteGate B) : Prop :=
  ∀ (O : QMat) (i j : Bus B), i.1 = c → j.1 = c → i ≠ j → h.H i j = 0 →
    siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j = 0

/-- In strict Regime 2 (`P_{c₀,c₀} ∧ ¬P_{c₁,c₁}`), off-edge vanishing on the single `P`-order `c₀`
automatically upgrades to full `ZeroOffPhaseA` across all of `Bus B` (cross-order killed by
`eq_tilted_regime2_cross_non_edge_zero`, `c₁`-order killed by `¬P_{c₁,c₁}`). -/
theorem eq_tilted_regime2_zeroOffPhase_of_P_order
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (c0 c1 : Qubit) (hc01 : c0 ≠ c1)
    (hPc0 : ∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ)
    (hNotPc1 : ∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hZeroC0 : ZeroOffPhaseOnOrder ctx h c0 g) :
    ZeroOffPhaseA ctx h g := by
  have hP : (∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
            (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ) := by
    rcases qubit_eq_zero_or_one c0 with rfl | rfl
    · exact Or.inl hPc0
    · exact Or.inr hPc0
  intro O i j hij hOff
  by_cases hCross : i.1 ≠ j.1
  · exact eq_tilted_regime2_cross_non_edge_zero ctx h hP g hg O i j hCross hOff
  · push_neg at hCross
    have hOr : i.1 = c0 ∨ i.1 = c1 := by
      rcases qubit_eq_zero_or_one c0 with rfl | rfl <;>
        rcases qubit_eq_zero_or_one c1 with rfl | rfl
      · exact (hc01 rfl).elim
      · exact qubit_eq_zero_or_one i.1
      · exact (qubit_eq_zero_or_one i.1).symm
      · exact (hc01 rfl).elim
    rcases hOr with hi0 | hi1
    · exact hZeroC0 O i j hi0 (hCross.symm.trans hi0) hij hOff
    · refine eq_tilted_off_edge_siteBlock_zero_of_clock_not_Z ctx h g hg O i j hij hOff ?_
      rw [hi1, ← hCross, hi1]; exact hNotPc1

/-- Helper: `ZeroOffPhaseA` + `hEdgeClock` closes `h.edgeCount = 2` with ≥1 cross-order edge
for ALL arbitrary-depth mixed `A/B` words with ZERO `hBranch` and ZERO `hAllZ`! -/
private theorem false_of_eq_tilted_zeroOffPhase_edge2_exists_crossOrder_of_edgeClock
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (A : Matter) (f : Bus B → ℂ)
    (hWeighted : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hTwo : h.edgeCount = 2)
    (hExCross : ∃ u v : Bus B, h.H u v ≠ 0 ∧ u.1 ≠ v.1)
    (hZeroAll : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g)
    (hEdgeClock : ∀ i j : Bus B, h.H i j ≠ 0 →
      ∀ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ≠ w • pauliZ) :
    False := by
  by_cases hNonZ :
      ∃ (gA₀ : SiteGate B) (O : QMat) (u v : Bus B),
        localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
        ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA₀) u v ≠ z • pauliZ
  · exact false_of_eq_tilted_zeroOffPhase_edge2_exists_crossOrder ctx h wordLetters hWordMem hWordT
      A f hWeighted hTwo hExCross hZeroAll (Or.inr (Or.inl hNonZ))
  · push_neg at hNonZ
    have hBareAll (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G) :
        ∀ c : GraphComp h.H h.hermitian, ∃ S : Finset (Bus B),
          S.card = (compSet h.H h.hermitian c).card ∧
          gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ = siteSupport S := by
      have hgAH : localLiftA gAᴴ ∈ ctx.G := by
        rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hgA
      exact eq_tilted_zeroOffPhase_edge2_exists_crossOrder_maps_bare_subsets ctx h hTwo hExCross
        gA hgA (hZeroAll gA hgA) (hZeroAll gAᴴ hgAH)
    have hAllMonoA : ∀ gA : SiteGate B, localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA :=
      all_Z_block_bare_subset_edge_forces_monomial_of_clock_not_Z ctx h (by omega)
        hBareAll (fun gA hgA O u v huv => hNonZ gA O u v hgA huv) hEdgeClock
    exact false_of_eq_tilted_zeroOffPhase_edge2_exists_crossOrder ctx h wordLetters hWordMem hWordT
      A f hWeighted hTwo hExCross hZeroAll (Or.inr (Or.inr hAllMonoA))

/-- Helper: in strict Regime 2 (`P_{c₀,c₀} ∧ ¬P_{c₁,c₁}`), any edge `(i, j)` not inside `ord c₀ × ord c₀`
automatically satisfies `∀ w, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ≠ w • pauliZ`! -/
private lemma eq_tilted_regime2_edgeClock_of_no_P_order_edges
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (c0 c1 : Qubit) (hc01 : c0 ≠ c1)
    (hPc0 : ∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ)
    (hNotPc1 : ∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ)
    (hNoC0Edges : ∀ u v : Bus B, h.H u v ≠ 0 → ¬ (u.1 = c0 ∧ v.1 = c0)) :
    ∀ i j : Bus B, h.H i j ≠ 0 →
      ∀ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ≠ w • pauliZ := by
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
  intro i j hij
  by_cases hCross : i.1 ≠ j.1
  · rcases qubit_eq_zero_or_one i.1 with hi | hi <;> rcases qubit_eq_zero_or_one j.1 with hj | hj
    · exact (hCross (hi.trans hj.symm)).elim
    · rw [hi, hj]; exact hNotP01
    · rw [hi, hj]; exact hNotP10
    · exact (hCross (hi.trans hj.symm)).elim
  · push_neg at hCross
    have hOr : i.1 = c0 ∨ i.1 = c1 := by
      rcases qubit_eq_zero_or_one c0 with rfl | rfl <;>
        rcases qubit_eq_zero_or_one c1 with rfl | rfl
      · exact (hc01 rfl).elim
      · exact qubit_eq_zero_or_one i.1
      · exact (qubit_eq_zero_or_one i.1).symm
      · exact (hc01 rfl).elim
    rcases hOr with hi0 | hi1
    · exact (hNoC0Edges i j hij ⟨hi0, hCross.symm.trans hi0⟩).elim
    · rw [hi1, ← hCross, hi1]; exact hNotPc1

/-- **ARBITRARY-DEPTH MIXED `A/B` WORD REGIME-2 CLOSURE (`3 ≤ h.edgeCount`, ZERO EDGES IN `ord c₀`,
`ZeroOffPhaseOnOrder c₀` ALONE — ACTIVE OR INACTIVE BOB, CROSS-ORDER OR SAME-ORDER EDGES!!):** -/
theorem false_of_eq_tilted_regime2_ge3_no_P_order_edges_of_zeroOnP
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (A : Matter) (f : Bus B → ℂ)
    (hWeighted : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hCount3 : 3 ≤ h.edgeCount)
    (c0 c1 : Qubit) (hc01 : c0 ≠ c1)
    (hPc0 : ∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ)
    (hNotPc1 : ∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ)
    (hNoC0Edges : ∀ u v : Bus B, h.H u v ≠ 0 → ¬ (u.1 = c0 ∧ v.1 = c0))
    (hZeroOnC0 : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseOnOrder ctx h c0 g) :
    False := by
  have hZeroAll : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g :=
    fun g hg => eq_tilted_regime2_zeroOffPhase_of_P_order ctx h c0 c1 hc01 hPc0 hNotPc1 g hg
      (hZeroOnC0 g hg)
  have hEdgeClock := eq_tilted_regime2_edgeClock_of_no_P_order_edges ctx h c0 c1 hc01 hPc0 hNotPc1
    hNoC0Edges
  exact false_of_eq_tilted_zeroOffPhase_ge3_of_edges_clock_not_Z ctx h wordLetters hWordMem hWordT
    A f hWeighted hCount3 hZeroAll hEdgeClock

/-- **ARBITRARY-DEPTH MIXED `A/B` WORD REGIME-2 CLOSURE (`h.edgeCount = 2`, ≥1 CROSS-ORDER EDGE,
ZERO EDGES IN `ord c₀`, `ZeroOffPhaseOnOrder c₀` ALONE — ZERO `hBranch`, ZERO `hAllZ`!):** -/
theorem false_of_eq_tilted_regime2_edge2_exists_crossOrder_no_P_order_edges_of_zeroOnP
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (A : Matter) (f : Bus B → ℂ)
    (hWeighted : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hTwo : h.edgeCount = 2)
    (hExCross : ∃ u v : Bus B, h.H u v ≠ 0 ∧ u.1 ≠ v.1)
    (c0 c1 : Qubit) (hc01 : c0 ≠ c1)
    (hPc0 : ∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ)
    (hNotPc1 : ∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ)
    (hNoC0Edges : ∀ u v : Bus B, h.H u v ≠ 0 → ¬ (u.1 = c0 ∧ v.1 = c0))
    (hZeroOnC0 : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseOnOrder ctx h c0 g) :
    False := by
  have hZeroAll : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g :=
    fun g hg => eq_tilted_regime2_zeroOffPhase_of_P_order ctx h c0 c1 hc01 hPc0 hNotPc1 g hg
      (hZeroOnC0 g hg)
  have hEdgeClock := eq_tilted_regime2_edgeClock_of_no_P_order_edges ctx h c0 c1 hc01 hPc0 hNotPc1
    hNoC0Edges
  exact false_of_eq_tilted_zeroOffPhase_edge2_exists_crossOrder_of_edgeClock ctx h wordLetters
    hWordMem hWordT A f hWeighted hTwo hExCross hZeroAll hEdgeClock

/-- **ALL `edgeCount ≥ 1` REGIME-2 SINGLE-ORDER `¬P`-SECTOR `IsPureChoiA` CLOSURE UNDER
`ZeroOffPhaseOnOrder c₀` ALONE (CLOSES `edgeCount = 1` AND `edgeCount = 2` IN `ord c₁`!):** -/
theorem eq_tilted_regime2_edges_in_notP_order_isPureChoiA_of_zeroOnP
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (c0 c1 : Qubit) (hc01 : c0 ≠ c1)
    (hPc0 : ∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ)
    (hNotPc1 : ∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ)
    (hEdgesInC1 : ∀ i j : Bus B, h.H i j ≠ 0 → i.1 = c1 ∧ j.1 = c1)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hZeroOnC0 : ZeroOffPhaseOnOrder ctx h c0 g) :
    IsPureChoiA h.H g := by
  have hZero := eq_tilted_regime2_zeroOffPhase_of_P_order ctx h c0 c1 hc01 hPc0 hNotPc1 g hg hZeroOnC0
  exact eq_tilted_zeroOffPhase_single_order_sector_isPureChoiA ctx h c1 hEdgesInC1 hNotPc1 g hg hZero

end Section3Regime2ArbWordZeroOnP

/-! ## Section 4: FIRST-EVER Regime-4 (`P00 ∧ P11`) Closures on `EQ_TILTED` -/

section Section4Regime4FirstEverClose

/-- In Regime 4 (`P00 ∧ P11`), cross-order non-edges vanish automatically via
`eq_tilted_not_P01_of_P00_or_P11`, so `ZeroOffPhaseOnOrder 0 ∧ ZeroOffPhaseOnOrder 1`
upgrades directly to full `ZeroOffPhaseA`. -/
theorem eq_tilted_regime4_zeroOffPhase_of_both_orders
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hP00 : ∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hZero0 : ZeroOffPhaseOnOrder ctx h 0 g)
    (hZero1 : ZeroOffPhaseOnOrder ctx h 1 g) :
    ZeroOffPhaseA ctx h g := by
  intro O i j hij hOff
  by_cases hCross : i.1 ≠ j.1
  · exact eq_tilted_regime2_cross_non_edge_zero ctx h (Or.inl hP00) g hg O i j hCross hOff
  · push_neg at hCross
    rcases qubit_eq_zero_or_one i.1 with hi | hi
    · exact hZero0 O i j hi (hCross.symm.trans hi) hij hOff
    · exact hZero1 O i j hi (hCross.symm.trans hi) hij hOff

/-- **FIRST-EVER REGIME-4 (`P00 ∧ P11`) ARBITRARY-DEPTH MIXED `A/B` WORD CLOSURE FOR ALL
`2 ≤ h.edgeCount` WITH ALL CROSS-ORDER EDGES (`False`, ZERO `hBranch`, ZERO `hAllZ`, ZERO `hClockB`!):**
Since `P00 ∨ P11 → ¬P01` unconditionally (`eq_tilted_not_P01_of_P00_or_P11`), EVERY cross-order
edge automatically satisfies `hEdgeClock`, closing BOTH `edgeCount ≥ 3` AND `edgeCount = 2`! -/
theorem false_of_eq_tilted_regime4_ge2_all_crossOrder_of_zeroOrders
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (A : Matter) (f : Bus B → ℂ)
    (hWeighted : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hCount2 : 2 ≤ h.edgeCount)
    (hAllCross : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 ≠ v.1)
    (hP : (∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
          (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ))
    (hZero0 : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseOnOrder ctx h 0 g)
    (hZero1 : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseOnOrder ctx h 1 g) :
    False := by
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
  have hZeroAll : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g := by
    intro g hg O i j hij hOff
    by_cases hCross : i.1 ≠ j.1
    · exact eq_tilted_regime2_cross_non_edge_zero ctx h hP g hg O i j hCross hOff
    · push_neg at hCross
      rcases qubit_eq_zero_or_one i.1 with hi | hi
      · exact hZero0 g hg O i j hi (hCross.symm.trans hi) hij hOff
      · exact hZero1 g hg O i j hi (hCross.symm.trans hi) hij hOff
  have hEdgeClock : ∀ i j : Bus B, h.H i j ≠ 0 →
      ∀ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ≠ w • pauliZ := by
    intro i j hij
    have hCross := hAllCross i j hij
    rcases qubit_eq_zero_or_one i.1 with hi | hi <;> rcases qubit_eq_zero_or_one j.1 with hj | hj
    · exact (hCross (hi.trans hj.symm)).elim
    · rw [hi, hj]; exact hNotP01
    · rw [hi, hj]; exact hNotP10
    · exact (hCross (hi.trans hj.symm)).elim
  by_cases hCount3 : 3 ≤ h.edgeCount
  · exact false_of_eq_tilted_zeroOffPhase_ge3_of_edges_clock_not_Z ctx h wordLetters hWordMem hWordT
      A f hWeighted hCount3 hZeroAll hEdgeClock
  · have hTwo : h.edgeCount = 2 := by omega
    obtain ⟨u₀, v₀, hH0⟩ : ∃ u v : Bus B, h.H u v ≠ 0 := by
      by_contra hall; push_neg at hall; exact h.nonzero (Matrix.ext hall)
    exact false_of_eq_tilted_zeroOffPhase_edge2_exists_crossOrder_of_edgeClock ctx h wordLetters
      hWordMem hWordT A f hWeighted hTwo ⟨u₀, v₀, hH0, hAllCross u₀ v₀ hH0⟩ hZeroAll hEdgeClock

/-- **REGIME-4 (`P00 ∨ P11`) ONE-ORDER `ZeroOffPhaseOnOrder c` BARE-SUBSET `orderProj 0` TRANSPORT
(`3 ≤ h.edgeCount`, `hAllSame`, ARBITRARY NON-MONOMIAL `gA` ON `1 - c`!):**
Requiring `ZeroOffPhaseOnOrder c` on **ONLY ONE ORDER `c ∈ {0, 1}`** (NOT both!) together with
automatic `¬P01` yields exact bare-subset `orderProj 0` transport for EVERY `gA ∈ ctx.G` (and
therefore every `localLiftB gB * localLiftA gA` with monomial `gB`)! -/
theorem eq_tilted_regime4_allSame_ge3_oneOrder_orderZero_bare
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount3 : 3 ≤ h.edgeCount)
    (hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1)
    (hP : (∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
          (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ))
    (c1 : Qubit) (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G)
    (hZeroC1 : ZeroOffPhaseOnOrder ctx h c1 gA) :
    ∃ S₀ : Finset (Bus B),
      S₀.card = (orderZeroSet B).card ∧
      gA * siteSupport (orderZeroSet B) * gAᴴ = siteSupport S₀ := by
  have hgAU : gAᴴ * gA = 1 := localLiftA_unitary_left gA (ctx.hG_unit _ hgA).1
  have hImgId (T : Finset (Bus B)) : T.image (Equiv.refl (Bus B)) = T := by
    ext x; simp
  have hRes := bare_image_of_ordSet_comp_bare_shifted h hAllSame gA hgAU (Equiv.refl (Bus B)) c1 ?_
  · simpa only [hImgId] using hRes
  · intro comp hSub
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
        exact hZeroC1 O m1 m2 hm1_c1 (hCross.symm.trans hm1_c1) hne hOff
    obtain ⟨Q, d, t, hQH, hQI, hQT, hQmap, hQForm⟩ :=
      eq_tilted_subset_comm_gives_strictB2L_proj ctx h gA hgA (compSet h.H h.hermitian comp) hCut
    have hLt : (compSet h.H h.hermitian comp).card < h.edgeCount :=
      lt_of_le_of_lt (h.small comp) (by omega)
    have ht0 := strictB2L_proj_t_zero_of_trace_lt_edgeCount ctx h Q d t hQH hQI hQForm _ hQT hLt
    obtain ⟨S, hSc, hSeq⟩ := diag_proj_eq_mediatorSupportProj Q d hQI
      (by simpa [ht0] using hQForm) _ hQT
    exact ⟨S, hSc, by rw [hImgId]; simpa only [hSeq, siteSupport, onSite] using hQmap⟩

/-- **REGIME-4 (`P00 ∨ P11`) ONE-ORDER `ZeroOffPhaseOnOrder c1` CLOSURE (`3 ≤ h.edgeCount`,
`hAllSame`, PURE-ALICE OR DEPTH-2 `B * A` WITH MONOMIAL `gB`!):** -/
theorem false_of_eq_tilted_regime4_allSame_ge3_oneOrder_pureOrBA
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount3 : 3 ≤ h.edgeCount)
    (hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1)
    (hP : (∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
          (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ))
    (c1 : Qubit) (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G)
    (hZeroC1 : ZeroOffPhaseOnOrder ctx h c1 gA)
    (hT : ctx.T = localLiftA gA ∨
          ∃ gB : SiteGate B, localLiftB gB ∈ ctx.G ∧ HasDiagonalMediatorOrbit gB ∧
            ctx.T = localLiftB gB * localLiftA gA) :
    False := by
  obtain ⟨S₀, _, hS₀⟩ :=
    eq_tilted_regime4_allSame_ge3_oneOrder_orderZero_bare ctx h hCount3 hAllSame hP c1 gA hgA hZeroC1
  have hLiftA (S : Finset (Bus B)) : wholeCompProj S = localLiftA (siteSupport S) := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    by_cases hb : b1 = b2 <;> by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
      simp [wholeCompProj, localLiftA, agLayout, siteSupport, mediatorSupportProj,
        Matrix.kroneckerMap_apply, ha, hb, hm]
  have hMapA : localLiftA gA * wholeCompProj (orderZeroSet B) * (localLiftA gA)ᴴ = wholeCompProj S₀ := by
    rw [hLiftA, hLiftA, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul, hS₀]
  rcases hT with hPure | ⟨gB, hgB, hDiagB, hBA⟩
  · exact false_of_strict_b2_orderProj0_bare_bus_image ctx h.H h.diagonal_zero h.nonzero h.kernel
      S₀ (hPure ▸ hMapA)
  · have hCount2' : 2 ≤ ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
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
    have hMapB := localLiftB_monomial_conj_wholeCompProj gB π U hU hForm S₀
    have hWhole : ctx.T * wholeCompProj (orderZeroSet B) * ctx.Tᴴ = wholeCompProj (S₀.image π) := by
      rw [hBA, Matrix.conjTranspose_mul]
      calc (localLiftB gB * localLiftA gA) * wholeCompProj (orderZeroSet B) *
            ((localLiftA gA)ᴴ * (localLiftB gB)ᴴ)
          = localLiftB gB * (localLiftA gA * wholeCompProj (orderZeroSet B) * (localLiftA gA)ᴴ) *
            (localLiftB gB)ᴴ := by simp only [Matrix.mul_assoc]
        _ = wholeCompProj (S₀.image π) := by rw [hMapA, hMapB]
    exact false_of_strict_b2_orderProj0_bare_bus_image ctx h.H h.diagonal_zero h.nonzero h.kernel
      (S₀.image π) hWhole

/-- **REGIME-4 (`P00 ∨ P11`) `2 ≤ h.edgeCount` (INCLUDING `edgeCount = 2`!) ONE-ORDER
`ZeroOffPhaseOnOrder c1` CLOSURE WHEN ALL EDGES LIE IN `ord c0` (`c0 ≠ c1`):**
Every `x ∈ ord c1` is isolated (`|compSet x| = 1 < 2 ≤ h.edgeCount`), so pure-Alice and
depth-2 `B * A` (monomial `gB`) close directly via `orderProj 0 ∈ terminalPopSpan`! -/
theorem false_of_eq_tilted_regime4_edges_in_otherOrder_ge2_oneOrder_pureOrBA
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount2 : 2 ≤ h.edgeCount)
    (c0 c1 : Qubit) (hc01 : c0 ≠ c1)
    (hEdgesInC0 : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = c0 ∧ v.1 = c0)
    (hP : (∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
          (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ))
    (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G)
    (hZeroC1 : ZeroOffPhaseOnOrder ctx h c1 gA)
    (hT : ctx.T = localLiftA gA ∨
          ∃ gB : SiteGate B, localLiftB gB ∈ ctx.G ∧ HasDiagonalMediatorOrbit gB ∧
            ctx.T = localLiftB gB * localLiftA gA) :
    False := by
  have hgAU : gAᴴ * gA = 1 := localLiftA_unitary_left gA (ctx.hG_unit _ hgA).1
  have hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1 := fun u v huv =>
    (hEdgesInC0 u v huv).1.trans (hEdgesInC0 u v huv).2.symm
  obtain ⟨S₀, _, hS₀⟩ :
      ∃ S₀ : Finset (Bus B), S₀.card = (orderZeroSet B).card ∧
        gA * siteSupport (orderZeroSet B) * gAᴴ = siteSupport S₀ := by
    have hImgId (T : Finset (Bus B)) : T.image (Equiv.refl (Bus B)) = T := by
      ext x; simp
    have hRes := bare_image_of_ordSet_comp_bare_shifted h hAllSame gA hgAU (Equiv.refl (Bus B)) c1 ?_
    · simpa only [hImgId] using hRes
    · intro comp hSub
      have hCard1 : (compSet h.H h.hermitian comp).card = 1 := by
        obtain ⟨x, hx⟩ := Quotient.exists_rep comp
        have hxIn : x ∈ compSet h.H h.hermitian comp := by
          rw [← hx]; exact compSet_mem_self h.hermitian x
        have hEqSing : compSet h.H h.hermitian comp = {x} := by
          ext y
          simp only [Finset.mem_singleton]
          constructor
          · intro hy
            have hRel : graphReach h.H x y := by
              have h1 := (Finset.mem_filter.mp hxIn).2
              have h2 := (Finset.mem_filter.mp hy).2
              exact Quotient.exact (h1.trans h2.symm)
            have hEq : ∀ u v : Bus B, graphReach h.H u v → u.1 = c1 → u = v := by
              intro u v hR hu
              induction hR with
              | refl => rfl
              | tail _ hstep ih =>
                have hEq0 := ih
                exact (hc01 ((hEdgesInC0 _ _ hstep.2).1.symm.trans (hEq0 ▸ hu))).elim
            exact (hEq x y hRel (Finset.mem_filter.mp (hSub hxIn)).2).symm
          · intro hy; exact hy ▸ hxIn
        rw [hEqSing, Finset.card_singleton]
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
          exact hZeroC1 O m1 m2 hm1_c1 (hCross.symm.trans hm1_c1) hne hOff
      obtain ⟨Q, d, t, hQH, hQI, hQT, hQmap, hQForm⟩ :=
        eq_tilted_subset_comm_gives_strictB2L_proj ctx h gA hgA (compSet h.H h.hermitian comp) hCut
      have hLt : (compSet h.H h.hermitian comp).card < h.edgeCount := by omega
      have ht0 := strictB2L_proj_t_zero_of_trace_lt_edgeCount ctx h Q d t hQH hQI hQForm _ hQT hLt
      obtain ⟨S, hSc, hSeq⟩ := diag_proj_eq_mediatorSupportProj Q d hQI
        (by simpa [ht0] using hQForm) _ hQT
      exact ⟨S, hSc, by rw [hImgId]; simpa only [hSeq, siteSupport, onSite] using hQmap⟩
  have hLiftA (S : Finset (Bus B)) : wholeCompProj S = localLiftA (siteSupport S) := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    by_cases hb : b1 = b2 <;> by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
      simp [wholeCompProj, localLiftA, agLayout, siteSupport, mediatorSupportProj,
        Matrix.kroneckerMap_apply, ha, hb, hm]
  have hMapA : localLiftA gA * wholeCompProj (orderZeroSet B) * (localLiftA gA)ᴴ = wholeCompProj S₀ := by
    rw [hLiftA, hLiftA, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul, hS₀]
  rcases hT with hPure | ⟨gB, hgB, hDiagB, hBA⟩
  · exact false_of_strict_b2_orderProj0_bare_bus_image ctx h.H h.diagonal_zero h.nonzero h.kernel
      S₀ (hPure ▸ hMapA)
  · have hCount2' : 2 ≤ ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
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
    have hMapB := localLiftB_monomial_conj_wholeCompProj gB π U hU hForm S₀
    have hWhole : ctx.T * wholeCompProj (orderZeroSet B) * ctx.Tᴴ = wholeCompProj (S₀.image π) := by
      rw [hBA, Matrix.conjTranspose_mul]
      calc (localLiftB gB * localLiftA gA) * wholeCompProj (orderZeroSet B) *
            ((localLiftA gA)ᴴ * (localLiftB gB)ᴴ)
          = localLiftB gB * (localLiftA gA * wholeCompProj (orderZeroSet B) * (localLiftA gA)ᴴ) *
            (localLiftB gB)ᴴ := by simp only [Matrix.mul_assoc]
        _ = wholeCompProj (S₀.image π) := by rw [hMapA, hMapB]
    exact false_of_strict_b2_orderProj0_bare_bus_image ctx h.H h.diagonal_zero h.nonzero h.kernel
      (S₀.image π) hWhole

end Section4Regime4FirstEverClose

/-! ## Section 5: Unified Round-12 `11/1000` Consumer (Strictly Shrunk `hCtx`, ZERO Duplication!) -/

section UnifiedRound12Consumer

/-- **UNIFIED ROUND-12 `11/1000` CONSUMER FOR `V2.V.ROWS.Q.3.EQ_TILTED`:**
Strictly shrinks `hCtx` relative to frozen Module #194
(`quantum_strict_b2_r3_eq_tilted_nonallz_and_regime2_not_gie`) by adding 6 strictly NEW,
non-duplicating uniform closures:
1. **Regime-2 `edgeCount ≥ 3` `hAllSame` `B₂ * A * B₁` (`B* A* B*` / `A * B`)** (arbitrary non-monomial
   `gA`, monomial `gB₁, gB₂`, ZERO `ZeroOffPhaseA`, ZERO `all_Z`!),
2. **Regime-2 `2 ≤ h.edgeCount` (INCLUDING `edgeCount = 2`!) `P`-order-edges `B₂ * A * B₁`**
   (100% unconditional — ZERO `ZeroOffPhaseA`, ZERO `all_Z`, ZERO `g`-premises!),
3. **Regime-2 ALL `edgeCount ≥ 1` zero-`P`-order-edges arbitrary-depth mixed `A/B` words** under
   `ZeroOffPhaseOnOrder c₀` alone (`3 ≤ edgeCount`, `edgeCount = 2` with cross-order edge, or
   any `edgeCount ≥ 1` with all edges in `ord c₁`!),
4. **FIRST-EVER Regime-4 (`P00 ∨ P11`) `2 ≤ h.edgeCount` all-cross-order arbitrary-depth mixed
   `A/B` words** under `ZeroOffPhaseOnOrder 0 ∧ ZeroOffPhaseOnOrder 1` (ZERO `hBranch`, ZERO `hAllZ`!),
5. **FIRST-EVER Regime-4 (`P00 ∨ P11`) `3 ≤ h.edgeCount` `hAllSame` pure-Alice or `B * A`** under
   `ZeroOffPhaseOnOrder c` on **JUST ONE ORDER `c ∈ {0, 1}`**,
6. **FIRST-EVER Regime-4 (`P00 ∨ P11`) `2 ≤ h.edgeCount` `c₀`-edges pure-Alice or `B * A`** under
   `ZeroOffPhaseOnOrder c₁` on ONLY the opposite order `c₁ ≠ c₀`,
composed cleanly with frozen Module #194! -/
theorem quantum_strict_b2_r3_eq_tilted_orderproj_span_not_gie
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
          -- NEW (Round 12 #1): Regime-2 `edgeCount ≥ 3` `hAllSame` `B₂ * A * B₁` (`A*B` & `B*A*B*`, arbitrary non-monomial `gA`!)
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
          -- NEW (Round 12 #2): Regime-2 `2 ≤ h.edgeCount` (INCLUDING `edgeCount = 2`!) `P`-order-edges `B₂ * A * B₁`!
          (2 ≤ h.edgeCount ∧
            ∃ c0 c1 : Qubit, c0 ≠ c1 ∧
              (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = c0 ∧ v.1 = c0) ∧
              (∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ) ∧
              (∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ) ∧
              (∃ gA gB₁ gB₂ : SiteGate (Fin rest),
                localLiftA gA ∈ ctx.G ∧ localLiftB gB₁ ∈ ctx.G ∧ localLiftB gB₂ ∈ ctx.G ∧
                HasDiagonalMediatorOrbit gB₁ ∧ HasDiagonalMediatorOrbit gB₂ ∧
                ctx.T = localLiftB gB₂ * localLiftA gA * localLiftB gB₁)) ∨
          -- NEW (Round 12 #3): Regime-2 arbitrary-depth mixed `A/B` words (zero `P`-order edges, `ZeroOffPhaseOnOrder c0` alone!)
          (∃ c0 c1 : Qubit, c0 ≠ c1 ∧
            (∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ) ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → ¬ (u.1 = c0 ∧ v.1 = c0)) ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseOnOrder ctx h c0 g) ∧
            (3 ≤ h.edgeCount ∨
             (h.edgeCount = 2 ∧ ∃ u v : Bus (Fin rest), h.H u v ≠ 0 ∧ u.1 ≠ v.1) ∨
             (∀ i j : Bus (Fin rest), h.H i j ≠ 0 → i.1 = c1 ∧ j.1 = c1))) ∨
          -- NEW (Round 12 #4): FIRST-EVER Regime-4 (`P00 ∨ P11`) `2 ≤ h.edgeCount` all-cross-order arbitrary-depth mixed words!
          (2 ≤ h.edgeCount ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 ≠ v.1) ∧
            ((∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
             (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ)) ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseOnOrder ctx h 0 g) ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseOnOrder ctx h 1 g)) ∨
          -- NEW (Round 12 #5): FIRST-EVER Regime-4 (`P00 ∨ P11`) `3 ≤ h.edgeCount` `hAllSame` one-order `ZeroOffPhaseOnOrder c` pure/BA!
          (3 ≤ h.edgeCount ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            ((∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ) ∨
             (∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ)) ∧
            (∃ (c1 : Qubit) (gA : SiteGate (Fin rest)),
              localLiftA gA ∈ ctx.G ∧ ZeroOffPhaseOnOrder ctx h c1 gA ∧
              (ctx.T = localLiftA gA ∨
               ∃ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G ∧ HasDiagonalMediatorOrbit gB ∧
                 ctx.T = localLiftB gB * localLiftA gA))) ∨
          -- NEW (Round 12 #6): FIRST-EVER Regime-4 (`P00 ∨ P11`) `2 ≤ h.edgeCount` `c0`-edges one-order `ZeroOffPhaseOnOrder c1` pure/BA!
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
          -- Frozen Module #194 (`HeadlineShadowGQuantumB2R3EqTiltedNonAllZAndRegime2Close`) branches (forwarded identically):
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
  refine quantum_strict_b2_r3_eq_tilted_nonallz_and_regime2_not_gie kappa m hBase hShadow hBg ?_ hGie
  intro rest hrest e ctx wordLetters temporalLetters hLayout hω hWmem hTmem hWT hTD hCirc
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  rcases hCtx rest hrest e ctx wordLetters temporalLetters hLayout hω hWmem hTmem hWT hTD hCirc with
    hMonoB | hMonoA | ⟨h, hCase⟩
  · exact Or.inl hMonoB
  · exact Or.inr (Or.inl hMonoA)
  · rcases hCase with
      ⟨hCount3, hAllSame, hReg2, gA, gB₁, gB₂, hgA, hgB₁, hgB₂, hDiagB₁, hDiagB₂, hT⟩ |
      ⟨hCount2, c0, c1, hc01, hEdgesC0, hPc0, hNotPc1, gA, gB₁, gB₂, hgA, hgB₁, hgB₂, hDiagB₁, hDiagB₂, hT⟩ |
      ⟨c0, c1, hc01, hPc0, hNotPc1, hNoC0, hZeroC0, hSub3⟩ |
      ⟨hCount2, hAllCross, hP, hZero0, hZero1⟩ |
      ⟨hCount3, hAllSame, hP, c1, gA, hgA, hZeroC1, hT⟩ |
      ⟨hCount2, c0, c1, hc01, hEdgesC0, hP, gA, hgA, hZeroC1, hT⟩ |
      hPrev
    · exact (false_of_eq_tilted_regime2_strict_allSame_ge3_BAB_monomialBob ctx h hCount3 hAllSame
        hReg2 gA gB₁ gB₂ hgA hgB₁ hgB₂ hDiagB₁ hDiagB₂ hT).elim
    · exact (false_of_eq_tilted_regime2_strict_edges_in_P_order_ge2_BAB_monomialBob ctx h hCount2
        c0 c1 hc01 hEdgesC0 hPc0 hNotPc1 gA gB₁ gB₂ hgA hgB₁ hgB₂ hDiagB₁ hDiagB₂ hT).elim
    · rcases hSub3 with hCount3 | ⟨hTwo, hExCross⟩ | hAllInC1
      · obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
          ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
        exact (false_of_eq_tilted_regime2_ge3_no_P_order_edges_of_zeroOnP ctx h wordLetters hWmem
          hWT (K * ctx.ω.matrix) f hWeighted hCount3 c0 c1 hc01 hPc0 hNotPc1 hNoC0 hZeroC0).elim
      · obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
          ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
        exact (false_of_eq_tilted_regime2_edge2_exists_crossOrder_no_P_order_edges_of_zeroOnP ctx h
          wordLetters hWmem hWT (K * ctx.ω.matrix) f hWeighted hTwo hExCross c0 c1 hc01 hPc0
          hNotPc1 hNoC0 hZeroC0).elim
      · -- Forward directly into Module #194's single-order `ZeroOffPhaseA` disjunct via `eq_tilted_regime2_zeroOffPhase_of_P_order`!
        have hZeroAll : ∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g :=
          fun g hg => eq_tilted_regime2_zeroOffPhase_of_P_order ctx h c0 c1 hc01 hPc0 hNotPc1 g hg
            (hZeroC0 g hg)
        exact Or.inr (Or.inr ⟨h,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨c1, hAllInC1, hNotPc1, hZeroAll⟩)))))))))))))))))))))))))))))))⟩)
    · obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
        ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
      exact (false_of_eq_tilted_regime4_ge2_all_crossOrder_of_zeroOrders ctx h wordLetters hWmem hWT
        (K * ctx.ω.matrix) f hWeighted hCount2 hAllCross hP hZero0 hZero1).elim
    · exact (false_of_eq_tilted_regime4_allSame_ge3_oneOrder_pureOrBA ctx h hCount3 hAllSame hP
        c1 gA hgA hZeroC1 hT).elim
    · exact (false_of_eq_tilted_regime4_edges_in_otherOrder_ge2_oneOrder_pureOrBA ctx h hCount2
        c0 c1 hc01 hEdgesC0 hP gA hgA hZeroC1 hT).elim
    · exact Or.inr (Or.inr ⟨h, hPrev⟩)

end UnifiedRound12Consumer

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedOrderProjSpanClose
