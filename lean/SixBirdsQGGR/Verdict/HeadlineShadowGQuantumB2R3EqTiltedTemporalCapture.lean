import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose

/-!
# Unconditional Bare-Bus `orderProj 0`, Monomial-Trailing Depth-2 PPT, Regime-1 `edgeCount ≥ 3`
Active-Bob Component Motion (`False`), and `{1, D}` Same-Order-Sector Phase-Edge Capture
for `V2.V.ROWS.Q.3.EQ_TILTED`

Route: `ROUTE-B2-R3-EQTILTED-SIGNED-MIXED-WORD-KERNEL-CAPTURE`
Wave:  `WAVE-20261202-EQTILTED-TEMPORAL-CAPTURE-NEON`

Strictly additive thin child module on top of frozen Module #157
(`HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose.lean`), across arbitrary finite nonempty bus `B`,
both faithful and singular preparations `ω`, ZERO edits to frozen modules, ZERO extra axioms:

1. **Section 1 — Unconditional Bare-Bus `orderProj 0` Image & Same-Order Bare-Bus Routing (`False`,
   ZERO `PureChoiA`, ZERO Component-Permuting!):**
   - `false_of_strict_b2_orderProj0_bare_bus_image` &
     `quantum_strict_b2_r3_eq_tilted_orderProj0_bare_bus_not_gie`:
     whenever `∃ S₀ : Finset (Bus B), ctx.T * wholeCompProj (orderZeroSet B) * ctx.Tᴴ = wholeCompProj S₀`,
     `orderProj 0 = ∑_{k ∈ S₀} D_k(T) ∈ terminalPopSpan` closes directly to `False`!
   - `false_of_strict_b2_same_order_matching_bare_bus_T` &
     `quantum_strict_b2_r3_eq_tilted_same_order_bare_bus_T_not_gie`:
     for every arbitrary-`|B|` matching whose edges are all same-order (`∀ u v, H u v ≠ 0 → u.1 = v.1`),
     if `ctx.T` maps every matching component `compSet c` to ANY bare bus subset `S_c` (not required
     to be a component of `H`), then `False` unconditionally!

2. **Section 2 — Unconditional Monomial-Trailing Depth-2 PPT Closures (ZERO `PureChoiA`,
   ZERO Component-Permuting, Arbitrary `|B| ≥ 1`, Arbitrary `H`, Arbitrary Separable `ω`!):**
   - `terminalPT_posSemidef_of_monomialB_after_A` &
     `terminalPT_posSemidef_of_monomialA_after_B`:
     whenever `ctx.T = localLiftB gB * localLiftA gA` with arbitrary monomial Bob gate
     `gB = ∑_r V_r ⊗ E_{π(r), r}` (allowing arbitrary bus-dependent Bob unitaries `V_r`, strictly
     beyond tensor-factorized `V ⊗ S`!), or symmetrically `localLiftA gA * localLiftB gB` with
     monomial Alice gate `gA`, `(terminalPT ctx ρ).PosSemidef` for every PSD `ρ ⪰ 0`!
   - `quantum_strict_b2_r3_eq_tilted_monomial_trailing_not_gie`:
     directly closes to literal `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`.

3. **Section 3 — Unconditional Regime-1 (`ZeroOffPhaseA`) + `edgeCount ≥ 3` + Active Bob Closure
   to `False` (ZERO `PureChoiA`, ZERO `T`-Structure Assumption!):**
   - `eq_tilted_zero_off_phase_ge3_maps_components_to_bare_subsets`:
     proves that for `3 ≤ edgeCount(h.H)`, every Regime-1 (`ZeroOffPhaseA`) Alice gate `gA` has
     `λ = 0` in `eq_tilted_zero_off_phase_component_projector` (`Tr(Q) ≥ 3 > 2` contradiction if
     `λ ≠ 0`), hence maps every `siteSupport (compSet c)` to a diagonal bare bus subset `siteSupport S_c`!
   - `r3_opposite_two_column_preserves_active_edge`:
     local 2-column sharpening of `r3_opposite_monomial_preserves_active_edges` (`Le2Master.lean:2107`):
     an active tilted gate `g` (`-1 < lam < 0`) forbids any opposite-site gate `h` with unitary
     monomial columns at just two vertices `i, j` from mapping a phase edge `H x y ≠ 0` back to an
     off-phase pair `H i j = 0`!
   - `eq_tilted_zero_off_phase_ge3_activeBob_moves_components`:
     combines the two lemmas above on `ctx.swap` (`-1 < h.lamB < 0`) + finite Pigeonhole to prove
     EVERY admitted Alice gate `gA` satisfies `MovesMatchingComponents h.H gA` — ZERO `PureChoiA`!
   - `false_of_eq_tilted_zeroOffPhase_ge3_activeBob` &
     `quantum_strict_b2_r3_eq_tilted_zeroOffPhase_ge3_activeBob_not_gie`:
     lifts across literal `wordLetters` (and accepts active Bob from `wordLetters`, `temporalLetters`,
     or any generated Bob word in `ctx.G`) via `word_moves_whole_supports` into Module #157
     `false_of_strict_b2_component_permuting_T` ⇒ `False` and `¬ GIE`!

4. **Section 4 — Unconditional `{1, D}` Same-Order-Sector Phase-Edge Capture & Regime-1
   Single-Order-Sector `PureChoiA` Closure (ZERO Active-Bob, ZERO `PureChoiA`!):**
   - `eq_tilted_clock_captures_same_order_sector_phase_diffs` &
     `eq_tilted_zeroOffPhase_single_order_sector_isPureChoiA` &
     `quantum_strict_b2_r3_eq_tilted_zeroOffPhase_single_order_sector_not_gie`:
     whenever all phase edges lie in one physical order `c` (`∀ i j, H i j ≠ 0 → i.1 = c ∧ j.1 = c`,
     in particular any single same-order edge!) and `(LA c)ᴴ * pauliZ * LA c ∉ ℂ • pauliZ`, `{1, D}`
     alone captures every phase-edge difference in `MixedWordAliceSpan ctx`, proving `IsPureChoiA`
     for every admitted Alice gate under Regime 1 and closing via `quantum_strict_b2_r3_eq_tilted_pureChoiA_not_gie`!

5. **Section 5 — Unified Master Consumer (`quantum_strict_b2_r3_eq_tilted_temporal_capture_not_gie`):**
   - Integrates ALL four new unconditional closures with Module #157 on the exact same extracted
     `QuantumContext (Fin rest)` + `wordLetters` + `temporalLetters`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedTemporalCapture

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2Master
open HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqMatchCloseAll HeadlineShadowGQuantumB2R3EqMatchComplete
open HeadlineShadowGQuantumB2R3EqMatchFinal HeadlineShadowGQuantumB2R3EqMatchFinish
open HeadlineShadowGQuantumB2R3EqTiltedCloseAll
open HeadlineShadowGQuantumB2R3EqTiltedEdgeGram
open HeadlineShadowGQuantumB2R3EqTiltedSignedOrbit
open HeadlineShadowGQuantumB2R3EqTiltedNonPureClose
open HeadlineShadowGQuantumB2R3EqTiltedPacketGram
open HeadlineShadowGQuantumB2R3EqTiltedMixedWordCapture
open HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private sum_compressedEffect_over_set_eq_proj from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose
open private liftA_mem_swap_iff swap_kernel small_component_vertices
  weightedBusEffect trace_weighted_word_observable from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private MovesMatchingComponents tilted_moves_components_of_active_alphabet
  word_moves_whole_supports siteSupport diagonal_projector_is_support
  pureChoi_has_active_edge siteBlock pure_choi_offdiag_traceless
  liftA_heisenberg_tensor_entry trace_tensor_slice normalized_tilted_annihilators
  kron_one_left_injective from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private posSemidef_finset_sum partialTranspose_finset_sum from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCloseAll
open private pauliZ_eq_sliceA_add_conj sliceA_r3_conj_unitary sliceA_eq_partialTraceB_kron from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedMixedWordCapture
open private unique_edge_data edgeCount_pos from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll
open private qubit_eq_zero_or_one from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose

private abbrev Bus (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (M : Type) := CMatrix (Whole M) (Whole M)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Unconditional Bare-Bus `orderProj 0` Image & Same-Order Bare-Bus Routing (`False`) -/

section BareBusOrderProj0

/-- The finite set of all order-`0` mediator vertices `{k : Bus B | k.1 = 0}`. -/
def orderZeroSet (B : Type) [Fintype B] [DecidableEq B] : Finset (Bus B) :=
  Finset.univ.filter (fun k : Bus B => k.1 = 0)

omit [Nonempty B] in
theorem mediatorSupportProj_orderZeroSet :
    mediatorSupportProj (orderZeroSet B) = orderProj (B := B) 0 := by
  ext i j
  simp only [mediatorSupportProj, orderProj, orderZeroSet, Matrix.diagonal_apply,
    Finset.mem_filter, Finset.mem_univ, true_and]

/-- **UNCONDITIONAL BARE-BUS `orderProj 0` IMAGE EXCLUSION (`False`, ZERO `PureChoiA`):**
If `ctx.T` maps the order-`0` subspace `ℂ⁴ ⊗ orderProj 0` onto ANY bare bus subset projector
`wholeCompProj S₀` (`S₀ : Finset (Bus B)` — NO component-permuting assumption!), then
`orderProj 0 = ∑_{k ∈ S₀} D_k(T) ∈ terminalPopSpan`, contradicting strict B2 directly! -/
theorem false_of_strict_b2_orderProj0_bare_bus_image
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B))
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (S₀ : Finset (Bus B))
    (hMap : ctx.T * wholeCompProj (orderZeroSet B) * ctx.Tᴴ = wholeCompProj S₀) :
    False := by
  have hSum := sum_compressedEffect_over_set_eq_proj ctx (orderZeroSet B) S₀ hMap
  rw [mediatorSupportProj_orderZeroSet] at hSum
  refine false_of_orderProj0_in_terminalPopSpan ctx H hDiag hNe hKern
    (fun k => if k ∈ S₀ then (1 : ℂ) else 0) ?_
  rw [← hSum]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ S₀)]
  · refine Finset.sum_congr rfl fun k hk => by simp [hk]
  · intro k _ hk; simp [hk]

omit [Nonempty B] in
private theorem wholeCompProj_mul_eq_inter (S₁ S₂ : Finset (Bus B)) :
    wholeCompProj S₁ * wholeCompProj S₂ = wholeCompProj (S₁ ∩ S₂) := by
  simp only [wholeCompProj, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    mediatorSupportProj, Matrix.diagonal_mul_diagonal]
  congr 2
  funext k
  by_cases h1 : k ∈ S₁ <;> by_cases h2 : k ∈ S₂ <;> simp [h1, h2]

omit [Nonempty B] in
private theorem wholeCompProj_eq_zero_iff (S : Finset (Bus B)) :
    wholeCompProj S = 0 ↔ S = ∅ := by
  constructor
  · intro h
    ext k
    simp only [Finset.notMem_empty, iff_false]
    intro hk
    have h0 := congrFun (congrFun h ((0, 0), k)) ((0, 0), k)
    simp only [wholeCompProj, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
      Matrix.diagonal_apply_eq, hk, ↓reduceIte, one_mul, Matrix.zero_apply] at h0
    exact one_ne_zero h0
  · intro h
    subst h
    ext ⟨p1, m1⟩ ⟨p2, m2⟩
    simp [wholeCompProj, mediatorSupportProj]

omit [Nonempty B] in
private theorem wholeCompProj_biUnion_eq_sum {α : Type*} [DecidableEq α]
    (I : Finset α) (F : α → Finset (Bus B))
    (hDisj : Set.PairwiseDisjoint (I : Set α) F) :
    wholeCompProj (I.biUnion F) = ∑ a ∈ I, wholeCompProj (F a) := by
  ext ⟨p1, m1⟩ ⟨p2, m2⟩
  simp only [wholeCompProj, mediatorSupportProj, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.diagonal_apply]
  by_cases hp : p1 = p2
  · subst hp
    by_cases hm : m1 = m2
    · subst hm
      simp only [↓reduceIte, one_mul]
      by_cases hU : m1 ∈ I.biUnion F
      · obtain ⟨a₀, ha₀I, ha₀F⟩ := Finset.mem_biUnion.mp hU
        rw [if_pos hU, Finset.sum_eq_single a₀]
        · simp [ha₀F]
        · intro a haI haNe
          have hNot : m1 ∉ F a :=
            Finset.disjoint_left.mp (hDisj ha₀I haI haNe.symm) ha₀F
          simp [hNot]
        · intro hm; exact (hm ha₀I).elim
      · rw [if_neg hU]
        refine (Finset.sum_eq_zero fun a haI => ?_).symm
        have hNot : m1 ∉ F a := fun hF => hU (Finset.mem_biUnion.mpr ⟨a, haI, hF⟩)
        simp [hNot]
    · simp [hm]
  · simp [hp]

/-- **UNCONDITIONAL ALL-SAME-ORDER MATCHING BARE-BUS-ROUTING EXCLUSION (`False`, ZERO `PureChoiA`):**
For ANY arbitrary-`|B|` strict-B2 matching whose phase edges are all same-order
(`∀ u v, H u v ≠ 0 → u.1 = v.1`), if `ctx.T` maps EVERY matching component `compSet c` to ANY
bare bus subset `S_c` (`∀ c, ∃ S_c, ctx.T * wholeCompProj (compSet c) * ctx.Tᴴ = wholeCompProj S_c`,
NOT required to be a component of `H`!), then `ctx.T` maps `orderZeroSet B` to a bare bus subset
`⋃_{c ⊆ order 0} S_c` ⇒ `False` unconditionally! -/
theorem false_of_strict_b2_same_order_matching_bare_bus_T
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSameOrd : ∀ u v : Bus B, H u v ≠ 0 → u.1 = v.1)
    (hBare : ∀ c : GraphComp H hH, ∃ S : Finset (Bus B),
      ctx.T * wholeCompProj (compSet H hH c) * ctx.Tᴴ = wholeCompProj S) :
    False := by
  choose S hS using hBare
  have hU := ctx.hG_unit ctx.T ctx.hT_mem
  have hOrdReach : ∀ u v : Bus B, Relation.ReflTransGen (graphAdj H) u v → u.1 = v.1 := by
    intro u v hReach
    induction hReach with
    | refl => rfl
    | tail _ hStep ih => exact ih.trans (hSameOrd _ _ hStep.2)
  have hOrdComp : ∀ (c : GraphComp H hH) (u v : Bus B),
      u ∈ compSet H hH c → v ∈ compSet H hH c → u.1 = v.1 := by
    intro c u v hu hv
    have hEqC : compOf H hH u = compOf H hH v :=
      (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
    exact hOrdReach u v ((compOf_eq_iff H hH u v).mp hEqC)
  let C0 : Finset (GraphComp H hH) :=
    Finset.univ.filter (fun c => ∀ k ∈ compSet H hH c, k.1 = 0)
  have hDisjComp : Set.PairwiseDisjoint (C0 : Set (GraphComp H hH)) (compSet H hH) := by
    intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 : compOf H hH k = c₁ := (Finset.mem_filter.mp hk1).2
    have h2 : compOf H hH k = c₂ := (Finset.mem_filter.mp hk2).2
    exact hne (h1.symm.trans h2)
  have hUnion0 : C0.biUnion (compSet H hH) = orderZeroSet B := by
    ext k
    simp only [Finset.mem_biUnion, C0, Finset.mem_filter, Finset.mem_univ, true_and, orderZeroSet]
    constructor
    · rintro ⟨c, hc, hk⟩; exact hc k hk
    · intro hk0
      refine ⟨compOf H hH k, ?_, by simp [compSet]⟩
      intro v hv
      have hkMem : k ∈ compSet H hH (compOf H hH k) := by simp [compSet]
      exact (hOrdComp (compOf H hH k) v k hv hkMem).trans hk0
  have hDisjS : Set.PairwiseDisjoint (C0 : Set (GraphComp H hH)) S := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint _ _
    have hInter0 : compSet H hH c₁ ∩ compSet H hH c₂ = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (hDisjComp hc₁ hc₂ hne)
    have hProd : wholeCompProj (S c₁) * wholeCompProj (S c₂) = 0 := by
      rw [← hS c₁, ← hS c₂]
      calc
        ctx.T * wholeCompProj (compSet H hH c₁) * ctx.Tᴴ *
            (ctx.T * wholeCompProj (compSet H hH c₂) * ctx.Tᴴ)
            = ctx.T * wholeCompProj (compSet H hH c₁) * (ctx.Tᴴ * ctx.T) *
                wholeCompProj (compSet H hH c₂) * ctx.Tᴴ := by simp only [Matrix.mul_assoc]
        _ = ctx.T * (wholeCompProj (compSet H hH c₁) * wholeCompProj (compSet H hH c₂)) *
              ctx.Tᴴ := by rw [hU.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = ctx.T * wholeCompProj (compSet H hH c₁ ∩ compSet H hH c₂) * ctx.Tᴴ := by
              rw [wholeCompProj_mul_eq_inter]
        _ = 0 := by
              rw [hInter0, (wholeCompProj_eq_zero_iff ∅).mpr rfl, Matrix.mul_zero, Matrix.zero_mul]
    rw [wholeCompProj_mul_eq_inter, wholeCompProj_eq_zero_iff] at hProd
    exact Finset.disjoint_iff_inter_eq_empty.mpr hProd
  have hMap0 :
      ctx.T * wholeCompProj (orderZeroSet B) * ctx.Tᴴ = wholeCompProj (C0.biUnion S) := by
    rw [← hUnion0, wholeCompProj_biUnion_eq_sum C0 (compSet H hH) hDisjComp,
      wholeCompProj_biUnion_eq_sum C0 S hDisjS, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun c _ => hS c
  exact false_of_strict_b2_orderProj0_bare_bus_image ctx H hDiag hNe hKern (C0.biUnion S) hMap0

/-- **UNCONDITIONAL HEADLINE CLOSURE #1 (`orderProj 0` Bare-Bus Image, ZERO `PureChoiA`):** -/
theorem quantum_strict_b2_r3_eq_tilted_orderProj0_bare_bus_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBare : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ (_ : EquatorialTiltedMatchingContext ctx) (S₀ : Finset (Bus (Fin rest))),
          ctx.T * wholeCompProj (orderZeroSet (Fin rest)) * ctx.Tᴴ = wholeCompProj S₀) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, _, _, hLayout, hω, _, _, _, _, hCirc, _⟩ :=
    quantum_model_to_context_with_temporal_letters kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h, S₀, hMap⟩ := hBare rest hrest e ctx hLayout hω hCirc
  exact (false_of_strict_b2_orderProj0_bare_bus_image ctx h.H h.diagonal_zero h.nonzero
    h.kernel S₀ hMap).elim

/-- **UNCONDITIONAL HEADLINE CLOSURE #1b (All-Same-Order Matching + Bare-Bus-Routing `T`,
ZERO `PureChoiA`, ZERO Component-Permuting!):** -/
theorem quantum_strict_b2_r3_eq_tilted_same_order_bare_bus_T_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hSameBare : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ h : EquatorialTiltedMatchingContext ctx,
          (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
          (∀ c : GraphComp h.H h.hermitian, ∃ S : Finset (Bus (Fin rest)),
            ctx.T * wholeCompProj (compSet h.H h.hermitian c) * ctx.Tᴴ = wholeCompProj S)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, _, _, hLayout, hω, _, _, _, _, hCirc, _⟩ :=
    quantum_model_to_context_with_temporal_letters kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h, hSame, hBare⟩ := hSameBare rest hrest e ctx hLayout hω hCirc
  exact (false_of_strict_b2_same_order_matching_bare_bus_T ctx h.H h.hermitian h.diagonal_zero
    h.nonzero h.kernel hSame hBare).elim

end BareBusOrderProj0

/-! ## Section 2: Unconditional Monomial-Trailing Depth-2 PPT Closures (ZERO `PureChoiA`) -/

section MonomialTrailingPPT

/-- A site gate `g` is bus-monomial when there exist a bus permutation `π : Bus B ≃ Bus B` and
arbitrary bus-dependent qubit matrices `V : Bus B → QMat` such that
`g (a, m) (b, r) = if m = π r then V r a b else 0` (strictly more general than `V ⊗ₖ S`). -/
def IsMonomialSiteGate (g : SiteGate B) : Prop :=
  ∃ (π : Bus B ≃ Bus B) (V : Bus B → QMat),
    ∀ (a : Qubit) (m : Bus B) (b : Qubit) (r : Bus B),
      g (a, m) (b, r) = if m = π r then V r a b else 0

omit [Nonempty B] in
private theorem posSemidef_kron_partialTranspose (P Q : QMat) (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) :
    (Classification.partialTranspose (P ⊗ₖ Q)).PosSemidef := by
  have hEq : Classification.partialTranspose (P ⊗ₖ Q) = P ⊗ₖ Qᵀ := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Classification.partialTranspose, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
  rw [hEq]
  exact hP.kronecker hQ.transpose

omit [Nonempty B] in
private theorem partialTraceRight_monomialB_after_A_kron
    (gA gB : SiteGate B) (π : Bus B ≃ Bus B) (V : Bus B → QMat)
    (hMono : ∀ a m b r, gB (a, m) (b, r) = if m = π r then V r a b else 0)
    (A B' : QMat) (ρ : CMatrix (Bus B) (Bus B)) :
    partialTraceRight
      ((localLiftB gB * localLiftA gA) * ((A ⊗ₖ B') ⊗ₖ ρ) *
        (localLiftB gB * localLiftA gA)ᴴ) =
      ∑ r : Bus B,
        (fun a1 a2 => (gA * (A ⊗ₖ ρ) * gAᴴ) (a1, r) (a2, r)) ⊗ₖ (V r * B' * (V r)ᴴ) := by
  have hLiftB (b1 m1 b2 r1 : _) (a1 a2 : Qubit) :
      localLiftB gB ((a1, b1), m1) ((a2, b2), r1) =
        if a1 = a2 then (if m1 = π r1 then V r1 b1 b2 else 0) else 0 := by
    rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply, hMono]
  have hLiftA (a1 b1 r1 a2 b2 s1 : _) :
      localLiftA gA ((a1, b1), r1) ((a2, b2), s1) =
        if b1 = b2 then gA (a1, r1) (a2, s1) else 0 := by
    rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply]
  have hMulBA (a1 b1 m1 a2 b2 s1 : _) :
      (localLiftB gB * localLiftA gA) ((a1, b1), m1) ((a2, b2), s1) =
        V (π.symm m1) b1 b2 * gA (a1, π.symm m1) (a2, s1) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type (f := fun x : Whole (Bus B) => _)]
    have hSumM :
        (∑ x : Path, ∑ r : Bus B,
          localLiftB gB ((a1, b1), m1) (x, r) * localLiftA gA (x, r) ((a2, b2), s1)) =
        ∑ x : Path,
          localLiftB gB ((a1, b1), m1) (x, π.symm m1) *
            localLiftA gA (x, π.symm m1) ((a2, b2), s1) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases x with ⟨xa, xb⟩
      rw [Finset.sum_eq_single (π.symm m1)]
      · intro r _ hr
        have hm : m1 ≠ π r := fun h => hr (by rw [h, Equiv.symm_apply_apply])
        simp [hLiftB, hm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hSumM, Fintype.sum_prod_type (f := fun x : Path => _), Finset.sum_eq_single a1]
    · rw [Finset.sum_eq_single b2]
      · simp [hLiftB, hLiftA]
      · intro b _ hb; simp [hLiftA, hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by simp [hLiftB, Ne.symm ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [partialTraceRight, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hRHS_A :
      (gA * (A ⊗ₖ ρ) * gAᴴ) (a1, r) (a2, r) =
        ∑ x : Qubit × Bus B, ∑ y : Qubit × Bus B,
          gA (a1, r) x * (A x.1 y.1 * ρ x.2 y.2) * star (gA (a2, r) y) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  have hRHS_B :
      (V r * B' * (V r)ᴴ) b1 b2 =
        ∑ b3 : Qubit, ∑ b4 : Qubit, V r b1 b3 * B' b3 b4 * star (V r b2 b4) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  rw [hRHS_A, hRHS_B]
  let BA : Gate (Bus B) := localLiftB gB * localLiftA gA
  change (BA * ((A ⊗ₖ B') ⊗ₖ ρ) * BAᴴ) ((a1, b1), π r) ((a2, b2), π r) = _
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  let eW : Whole (Bus B) ≃ (Qubit × Bus B) × Qubit :=
    { toFun := fun ⟨⟨a, b⟩, s⟩ => ((a, s), b)
      invFun := fun ⟨⟨a, s⟩, b⟩ => ((a, b), s)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  rw [← Equiv.sum_comp eW.symm]
  simp_rw [← Equiv.sum_comp eW.symm]
  rw [Fintype.sum_prod_type (f := fun x : (Qubit × Bus B) × Qubit => _)]
  simp_rw [Fintype.sum_prod_type (f := fun y : (Qubit × Bus B) × Qubit => _)]
  have hBA_entry (a b : Qubit) (x : Qubit × Bus B) (b3 : Qubit) :
      BA ((a, b), π r) ((x.1, b3), x.2) = V r b b3 * gA (a, r) x := by
    simpa [BA, Equiv.symm_apply_apply] using hMulBA a b (π r) x.1 b3 x.2
  simp only [eW, Equiv.coe_fn_symm_mk, Matrix.conjTranspose_apply, hBA_entry,
    Matrix.kroneckerMap_apply, star_mul']
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun b3 _ => Finset.sum_congr rfl fun b4 _ => by ring

/-- **UNCONDITIONAL MONOMIAL-TRAILING BOB DEPTH-2 PPT THEOREM (ZERO `PureChoiA`):**
For ANY finite nonempty bus `B`, ANY separable two-qubit preparation `ω` (faithful or singular!),
ANY arbitrary Alice site gate `gA` (including non-`PureChoiA` Type I & Type II!), and ANY
bus-monomial Bob site gate `gB` (allowing arbitrary bus-dependent Bob unitaries `V_r`), if
`ctx.T = localLiftB gB * localLiftA gA`, then `(terminalPT ctx ρ).PosSemidef` for EVERY PSD `ρ ⪰ 0`! -/
theorem terminalPT_posSemidef_of_monomialB_after_A
    (ctx : QuantumContext B) (gA gB : SiteGate B)
    (hMonoB : IsMonomialSiteGate gB)
    (hT : ctx.T = localLiftB gB * localLiftA gA)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (terminalPT ctx ρ).PosSemidef := by
  obtain ⟨π, V, hForm⟩ := hMonoB
  obtain ⟨ι, hι, A, B', hA, hB', hSep⟩ := isPSDProductSum_of_separable ctx.hSep
  have hKron : ctx.ω.matrix ⊗ₖ ρ = ∑ i : ι, (A i ⊗ₖ B' i) ⊗ₖ ρ := by
    rw [hSep]
    ext ⟨p1, m1⟩ ⟨p2, m2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  have hMat :
      partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) =
        ∑ i : ι, ∑ r : Bus B,
          (fun a1 a2 => (gA * (A i ⊗ₖ ρ) * gAᴴ) (a1, r) (a2, r)) ⊗ₖ (V r * B' i * (V r)ᴴ) := by
    rw [hT, hKron, Matrix.mul_sum, Matrix.sum_mul]
    have hPTsum : ∀ (f : ι → Gate (Bus B)),
        partialTraceRight (∑ i : ι, f i) = ∑ i : ι, partialTraceRight (f i) := by
      intro f; ext p q; simp only [partialTraceRight, Matrix.sum_apply]; exact Finset.sum_comm
    rw [hPTsum]
    exact Finset.sum_congr rfl fun i _ =>
      partialTraceRight_monomialB_after_A_kron gA gB π V hForm (A i) (B' i) ρ
  change (Classification.partialTranspose (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))).PosSemidef
  rw [hMat, partialTranspose_finset_sum]
  refine posSemidef_finset_sum Finset.univ _ fun i _ => ?_
  rw [partialTranspose_finset_sum]
  refine posSemidef_finset_sum Finset.univ _ fun r _ => ?_
  let Pr : QMat := fun a1 a2 => (gA * (A i ⊗ₖ ρ) * gAᴴ) (a1, r) (a2, r)
  have hPr : Pr.PosSemidef := by
    have hBig : (gA * (A i ⊗ₖ ρ) * gAᴴ).PosSemidef :=
      ((hA i).kronecker hρ).mul_mul_conjTranspose_same gA
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hBig ⊢
    refine ⟨?_, fun w => ?_⟩
    · rw [Matrix.IsHermitian]
      ext a1 a2
      simpa [Pr, Matrix.conjTranspose_apply] using congrFun (congrFun hBig.1.eq (a1, r)) (a2, r)
    · let wBig : Qubit × Bus B → ℂ := fun p => if p.2 = r then w p.1 else 0
      have hQuad : star wBig ⬝ᵥ (gA * (A i ⊗ₖ ρ) * gAᴴ).mulVec wBig =
          star w ⬝ᵥ Pr.mulVec w := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, wBig, Pr]
        rw [Fintype.sum_prod_type (f := fun p : Qubit × Bus B => _)]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.sum_eq_single r]
        · simp only [↓reduceIte]
          congr 1
          rw [Fintype.sum_prod_type (f := fun p : Qubit × Bus B => _)]
          refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [Finset.sum_eq_single r]
          · simp
          · intro m _ hm; simp [hm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro m _ hm; simp [hm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [← hQuad]
      exact hBig.2 wBig
  have hQr : (V r * B' i * (V r)ᴴ).PosSemidef := (hB' i).mul_mul_conjTranspose_same (V r)
  exact posSemidef_kron_partialTranspose _ _ hPr hQr

/-- **UNCONDITIONAL MONOMIAL-TRAILING ALICE DEPTH-2 PPT THEOREM (Symmetric via `ctx.swap`,
ZERO `PureChoiA`):** -/
theorem terminalPT_posSemidef_of_monomialA_after_B
    (ctx : QuantumContext B) (gA gB : SiteGate B)
    (hMonoA : IsMonomialSiteGate gA)
    (hT : ctx.T = localLiftA gA * localLiftB gB)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (terminalPT ctx ρ).PosSemidef := by
  have hSwapT : ctx.swap.T = localLiftB gA * localLiftA gB := by
    change swapWholeMatrix ctx.T = _
    rw [hT]
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    simp only [swapWholeMatrix, Matrix.submatrix_apply, Matrix.mul_apply]
    rw [Fintype.sum_prod_type (f := fun x : Whole (Bus B) => _),
      Fintype.sum_prod_type (f := fun x : Whole (Bus B) => _)]
    simp_rw [Fintype.sum_prod_type (f := fun p : Path => _)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b3 _ => Finset.sum_congr rfl fun a3 _ =>
      Finset.sum_congr rfl fun m3 _ => ?_
    change localLiftA gA ((b1, a1), m1) ((a3, b3), m3) *
        localLiftB gB ((a3, b3), m3) ((b2, a2), m2) =
      localLiftB gA ((a1, b1), m1) ((b3, a3), m3) *
        localLiftA gB ((b3, a3), m3) ((a2, b2), m2)
    rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
      HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply,
      HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply,
      HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply]
  have hSwapPT := terminalPT_posSemidef_of_monomialB_after_A ctx.swap gB gA hMonoA hSwapT ρ hρ
  have hPTrel :
      terminalPT ctx ρ =
        Matrix.submatrix (terminalPT ctx.swap ρ)ᵀ Prod.swap Prod.swap := by
    have hMatRel :
        partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) =
          Matrix.submatrix
            (partialTraceRight (ctx.swap.T * (ctx.swap.ω.matrix ⊗ₖ ρ) * ctx.swap.Tᴴ))
            Prod.swap Prod.swap := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [partialTraceRight, Matrix.submatrix_apply, Prod.swap_prod_mk]
      refine Finset.sum_congr rfl fun m _ => ?_
      change (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) ((a1, b1), m) ((a2, b2), m) =
        (swapWholeMatrix ctx.T * (swapPathMatrix ctx.ω.matrix ⊗ₖ ρ) * (swapWholeMatrix ctx.T)ᴴ)
          ((b1, a1), m) ((b2, a2), m)
      have hSub :
          swapWholeMatrix ctx.T * (swapPathMatrix ctx.ω.matrix ⊗ₖ ρ) * (swapWholeMatrix ctx.T)ᴴ =
            swapWholeMatrix (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) := by
        have hK : swapPathMatrix ctx.ω.matrix ⊗ₖ ρ = swapWholeMatrix (ctx.ω.matrix ⊗ₖ ρ) := by
          ext ⟨⟨p1, q1⟩, r1⟩ ⟨⟨p2, q2⟩, r2⟩
          rfl
        have hAdj : (swapWholeMatrix ctx.T)ᴴ = swapWholeMatrix ctx.Tᴴ := by
          ext x y; simp [swapWholeMatrix, Matrix.conjTranspose_apply]
        have hMulS (M₁ M₂ : Gate (Bus B)) :
            swapWholeMatrix M₁ * swapWholeMatrix M₂ = swapWholeMatrix (M₁ * M₂) := by
          let eS : Whole (Bus B) ≃ Whole (Bus B) :=
            Equiv.prodCongr (Equiv.prodComm Qubit Qubit) (Equiv.refl (Bus B))
          change M₁.submatrix eS eS * M₂.submatrix eS eS = (M₁ * M₂).submatrix eS eS
          exact Matrix.submatrix_mul_equiv M₁ M₂ eS eS eS
        rw [hK, hAdj, hMulS, hMulS]
      rw [hSub]
      rfl
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    change (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ)) (a1, b2) (a2, b1) =
      (partialTraceRight (ctx.swap.T * (ctx.swap.ω.matrix ⊗ₖ ρ) * ctx.swap.Tᴴ)) (b2, a1) (b1, a2)
    rw [hMatRel]
    rfl
  rw [hPTrel]
  exact hSwapPT.transpose.submatrix Prod.swap

/-- **UNCONDITIONAL HEADLINE CLOSURE #2 (Monomial-Trailing Depth-2 PPT, ZERO `PureChoiA`):** -/
theorem quantum_strict_b2_r3_eq_tilted_monomial_trailing_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hTrail : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        (∃ gA gB : SiteGate (Fin rest),
          IsMonomialSiteGate gB ∧ ctx.T = localLiftB gB * localLiftA gA) ∨
        (∃ gA gB : SiteGate (Fin rest),
          IsMonomialSiteGate gA ∧ ctx.T = localLiftA gA * localLiftB gB)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, _, _, hLayout, hω, _, _, _, _, hCirc, hOut⟩ :=
    quantum_model_to_context_with_temporal_letters kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  have hPT : (terminalPT ctx (m.point.mediator.reindex e).matrix).PosSemidef := by
    rcases hTrail rest hrest e ctx hLayout hω hCirc with
      ⟨gA, gB, hMonoB, hEq⟩ | ⟨gA, gB, hMonoA, hEq⟩
    · exact terminalPT_posSemidef_of_monomialB_after_A ctx gA gB hMonoB hEq _
        (m.point.mediator.reindex e).positive
    · exact terminalPT_posSemidef_of_monomialA_after_B ctx gA gB hMonoA hEq _
        (m.point.mediator.reindex e).positive
  apply not_gie_of_posSemidef_add_margin m 0 Matrix.PosSemidef.zero
  · rw [add_zero, ← hOut]
    exact hPT
  · norm_num

end MonomialTrailingPPT

/-! ## Section 3: CROWN JEWEL — Unconditional Regime-1 (`ZeroOffPhaseA`) + `edgeCount ≥ 3` + Active Bob Closure (`False`, ZERO `PureChoiA`) -/

section ZeroOffPhaseGe3ActiveBob

/-- Regime 1 of `eq_tilted_localA_off_phase_order_dichotomy`: zero off-phase Alice Heisenberg blocks
(NO `PureChoiA` assumption — phase-edge blocks may carry arbitrary independent `Z_A` components!). -/
def ZeroOffPhaseA (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) : Prop :=
  ∀ (O : QMat) (i j : Bus B), i ≠ j → h.H i j = 0 →
    (fun a b : Qubit =>
      (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a, i) (b, j)) = 0

/-- **LEMMA 3a (`edgeCount ≥ 3` Forces `λ = 0` on Every Regime-1 Component Projector):**
In any `EquatorialTiltedMatchingContext ctx` with `3 ≤ edgeCount(h.H)`, every Regime-1 Alice gate
`g` (`ZeroOffPhaseA ctx h g`) maps EVERY matching component `compSet c` to a diagonal bare bus
subset `siteSupport S` with `S.card = (compSet c).card`! -/
theorem eq_tilted_zero_off_phase_ge3_maps_components_to_bare_subsets
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount : 3 ≤ ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
      (fun c => (compSet h.H h.hermitian c).card = 2)).card)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hZero : ZeroOffPhaseA ctx h g)
    (c : GraphComp h.H h.hermitian) :
    ∃ S : Finset (Bus B),
      S.card = (compSet h.H h.hermitian c).card ∧
      g * siteSupport (compSet h.H h.hermitian c) * gᴴ = siteSupport S := by
  obtain ⟨Q, hQeq, _, hQsq, hQtr, d, lam, hQform⟩ :=
    eq_tilted_zero_off_phase_component_projector ctx h g hg hZero c
  have hLam0 : lam = 0 := by
    by_contra hLamNe
    -- Step 1: On every 2-vertex component `{u, v}`, `d u + d v = 1` from `(Q * Q) u v = Q u v`!
    have hEdgeSum : ∀ c' : GraphComp h.H h.hermitian, (compSet h.H h.hermitian c').card = 2 →
        (∑ k ∈ compSet h.H h.hermitian c', d k) = 1 := by
      intro c' hc'
      rcases small_component_vertices h.H h.hermitian c' (h.small c') with ⟨i, hi⟩ | ⟨u, v, huv, hHuv, hS⟩
      · rw [hi, Finset.card_singleton] at hc'; omega
      · have hQsq_uv := congrFun (congrFun hQsq u) v
        have hMul : (Q * Q) u v = ((d u + d v : ℝ) : ℂ) * ((lam : ℂ) * h.H u v) := by
          rw [Matrix.mul_apply]
          have hOther : ∀ k : Bus B, k ≠ u → k ≠ v → Q u k * Q k v = 0 := by
            intro k hku hkv
            have hkNot : k ∉ compSet h.H h.hermitian c' := by
              rw [hS]; simp [hku, hkv]
            have huMem : u ∈ compSet h.H h.hermitian c' := by rw [hS]; simp
            have hHuk : h.H u k = 0 := by
              by_contra hne
              have hReach : compOf h.H h.hermitian u = compOf h.H h.hermitian k :=
                (compOf_eq_iff h.H h.hermitian u k).mpr (Relation.ReflTransGen.single ⟨hku.symm, hne⟩)
              have hkc : k ∈ compSet h.H h.hermitian c' := by
                have huC : compOf h.H h.hermitian u = c' := (Finset.mem_filter.mp huMem).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hReach.symm.trans huC⟩
              exact hkNot hkc
            have hQuk : Q u k = 0 := by
              rw [hQform, Matrix.add_apply, Matrix.diagonal_apply_ne _ hku.symm, zero_add,
                Matrix.smul_apply, hHuk, smul_zero]
            rw [hQuk, zero_mul]
          rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (Bus B)))
            (fun k _ hk => hOther k (fun h1 => hk (by simp [h1])) (fun h2 => hk (by simp [h2]))),
            Finset.sum_pair huv]
          have hQuu : Q u u = (d u : ℂ) := by
            rw [hQform, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
              h.diagonal_zero u, smul_zero, add_zero]
          have hQvv : Q v v = (d v : ℂ) := by
            rw [hQform, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
              h.diagonal_zero v, smul_zero, add_zero]
          have hQuv : Q u v = (lam : ℂ) * h.H u v := by
            rw [hQform, Matrix.add_apply, Matrix.diagonal_apply_ne _ huv, zero_add,
              Matrix.smul_apply, smul_eq_mul]
          rw [hQuu, hQvv, hQuv]
          push_cast
          ring
        have hQuv : Q u v = (lam : ℂ) * h.H u v := by
          rw [hQform, Matrix.add_apply, Matrix.diagonal_apply_ne _ huv, zero_add,
            Matrix.smul_apply, smul_eq_mul]
        rw [hMul, hQuv] at hQsq_uv
        have hFac : (((d u + d v : ℝ) : ℂ) - 1) * ((lam : ℂ) * h.H u v) = 0 := by
          linear_combination hQsq_uv
        have hNz : (lam : ℂ) * h.H u v ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr hLamNe) hHuv
        have hEqC : ((d u + d v : ℝ) : ℂ) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_right hNz)
        have hEqR : d u + d v = 1 := by exact_mod_cast hEqC
        rw [hS, Finset.sum_pair huv]
        exact hEqR
    -- Step 2: On every singleton component `{w}`, `d w ∈ {0, 1}`, hence `0 ≤ d w`!
    have hSingNN : ∀ c' : GraphComp h.H h.hermitian, (compSet h.H h.hermitian c').card ≠ 2 →
        0 ≤ ∑ k ∈ compSet h.H h.hermitian c', d k := by
      intro c' hc'
      rcases small_component_vertices h.H h.hermitian c' (h.small c') with ⟨w, hw⟩ | ⟨u, v, huv, _, hS⟩
      · rw [hw, Finset.sum_singleton]
        have hQsq_ww := congrFun (congrFun hQsq w) w
        have hOther : ∀ k : Bus B, k ≠ w → Q w k * Q k w = 0 := by
          intro k hkw
          have hHwk : h.H w k = 0 := by
            by_contra hne
            have hReach : compOf h.H h.hermitian w = compOf h.H h.hermitian k :=
              (compOf_eq_iff h.H h.hermitian w k).mpr (Relation.ReflTransGen.single ⟨hkw.symm, hne⟩)
            have hwMem : w ∈ compSet h.H h.hermitian c' := by rw [hw]; simp
            have hkMem : k ∈ compSet h.H h.hermitian c' :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ k, hReach.symm.trans (Finset.mem_filter.mp hwMem).2⟩
            rw [hw, Finset.mem_singleton] at hkMem
            exact hkw hkMem
          have hQwk : Q w k = 0 := by
            rw [hQform, Matrix.add_apply, Matrix.diagonal_apply_ne _ hkw.symm, zero_add,
              Matrix.smul_apply, hHwk, smul_zero]
          rw [hQwk, zero_mul]
        have hQww : Q w w = (d w : ℂ) := by
          rw [hQform, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
            h.diagonal_zero w, smul_zero, add_zero]
        rw [Matrix.mul_apply, Finset.sum_eq_single w (fun k _ hkw => hOther k hkw)
          (fun hm => (hm (Finset.mem_univ w)).elim), hQww] at hQsq_ww
        have hEqR : d w * d w = d w := by exact_mod_cast hQsq_ww
        nlinarith [sq_nonneg (d w)]
      · exfalso; exact hc' (by rw [hS, Finset.card_pair huv])
    -- Step 3: Partition `Bus B` by components ⇒ `Tr(Q) = ∑ d k ≥ edgeCount ≥ 3 > 2 ≥ |compSet c|`!
    have hTrEq : (∑ k : Bus B, d k) = ((compSet h.H h.hermitian c).card : ℝ) := by
      have hTrC : Q.trace = ((∑ k : Bus B, d k : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, hQform, Matrix.add_apply,
          Matrix.diagonal_apply_eq, Matrix.smul_apply, h.diagonal_zero, smul_zero, add_zero,
          Complex.ofReal_sum]
      have hC : ((∑ k : Bus B, d k : ℝ) : ℂ) = ((compSet h.H h.hermitian c).card : ℂ) :=
        hTrC.symm.trans hQtr
      exact_mod_cast hC
    have hPart : (∑ k : Bus B, d k) =
        ∑ c' : GraphComp h.H h.hermitian, ∑ k ∈ compSet h.H h.hermitian c', d k := by
      have hBi : (Finset.univ : Finset (GraphComp h.H h.hermitian)).biUnion (compSet h.H h.hermitian) =
          Finset.univ := by
        ext k
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        exact ⟨compOf h.H h.hermitian k, by simp [compSet]⟩
      have hPD : Set.PairwiseDisjoint
          ((Finset.univ : Finset (GraphComp h.H h.hermitian)) : Set (GraphComp h.H h.hermitian))
          (compSet h.H h.hermitian) := by
        intro c₁ _ c₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        exact hne ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2)
      rw [← hBi, Finset.sum_biUnion hPD]
    let E2 := (Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
      (fun c' => (compSet h.H h.hermitian c').card = 2)
    have hLB : (E2.card : ℝ) ≤ ∑ c' : GraphComp h.H h.hermitian, ∑ k ∈ compSet h.H h.hermitian c', d k := by
      calc
        (E2.card : ℝ) = ∑ c' ∈ E2, (1 : ℝ) := by simp
        _ = ∑ c' ∈ E2, ∑ k ∈ compSet h.H h.hermitian c', d k :=
              Finset.sum_congr rfl fun c' hc' => (hEdgeSum c' (Finset.mem_filter.mp hc').2).symm
        _ ≤ ∑ c' ∈ Finset.univ, ∑ k ∈ compSet h.H h.hermitian c', d k := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E2) ?_
              intro c' _ hc'Not
              have hNe2 : (compSet h.H h.hermitian c').card ≠ 2 := fun h2 =>
                hc'Not (Finset.mem_filter.mpr ⟨Finset.mem_univ c', h2⟩)
              exact hSingNN c' hNe2
    have hSmallR : ((compSet h.H h.hermitian c).card : ℝ) ≤ 2 := by exact_mod_cast h.small c
    have hCountR : (3 : ℝ) ≤ (E2.card : ℝ) := by exact_mod_cast hCount
    linarith
  have hQdiag : Q = Matrix.diagonal (fun k => (d k : ℂ)) := by
    simpa [hLam0] using hQform
  obtain ⟨S, hS_eq, hS_card⟩ := diagonal_projector_is_support d hQdiag hQsq
  have hCardEq : S.card = (compSet h.H h.hermitian c).card := by
    exact_mod_cast hS_card.symm.trans hQtr
  refine ⟨S, hCardEq, ?_⟩
  simpa [siteSupport, hS_eq] using hQeq

omit [Nonempty B] in
private theorem siteSupport_singleton_eq_implies_monomial_column
    (g : SiteGate B) (hgU : gᴴ * g = 1) (u x : Bus B)
    (hMap : g * siteSupport ({u} : Finset (Bus B)) * gᴴ = siteSupport ({x} : Finset (Bus B))) :
    (∀ a m b, g (a, m) (b, u) = if m = x then g (a, x) (b, u) else 0) ∧
    let U : QMat := fun a b => g (a, x) (b, u)
    Uᴴ * U = 1 := by
  have hgR : g * gᴴ = 1 := mul_eq_one_comm.mp hgU
  have hRel : siteSupport ({x} : Finset (Bus B)) * g = g * siteSupport ({u} : Finset (Bus B)) := by
    rw [← hMap, Matrix.mul_assoc, hgU, Matrix.mul_one]
  have hCol : ∀ a m b, g (a, m) (b, u) = if m = x then g (a, x) (b, u) else 0 := by
    intro a m b
    by_cases hm : m = x
    · subst hm; simp
    · rw [if_neg hm]
      have hEntry := congrFun (congrFun hRel (a, m)) (b, u)
      have hL : (siteSupport ({x} : Finset (Bus B)) * g) (a, m) (b, u) = 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun k _ => ?_
        have hZ : siteSupport ({x} : Finset (Bus B)) (a, m) (p, k) = 0 := by
          simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, hm]
        rw [hZ, zero_mul]
      have hR : (g * siteSupport ({u} : Finset (Bus B))) (a, m) (b, u) = g (a, m) (b, u) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single u]
          · simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply]
          · intro k _ hku
            simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply,
              Matrix.diagonal_apply_ne _ hku]
          · intro hm'; exact (hm' (Finset.mem_univ _)).elim
        · intro p _ hpb
          exact Finset.sum_eq_zero fun k _ => by
            simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply,
              Matrix.one_apply_ne hpb]
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      rw [hL, hR] at hEntry
      exact hEntry.symm
  refine ⟨hCol, ?_⟩
  ext b1 b2
  have hUentry := congrFun (congrFun hgU (b1, u)) (b2, u)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
    and_true] at hUentry ⊢
  rw [Fintype.sum_prod_type] at hUentry
  have hCollapse :
      (∑ a : Qubit, ∑ m : Bus B, star (g (a, m) (b1, u)) * g (a, m) (b2, u)) =
        ∑ a : Qubit, star (g (a, x) (b1, u)) * g (a, x) (b2, u) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single x]
    · intro m _ hmx; rw [hCol a m b1, hCol a m b2, if_neg hmx]; simp
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [← hCollapse]
  exact hUentry

/-- **LEMMA 3b (Local Two-Column Active-Edge Preservation — Sharpens `Le2Master.lean:2107`):**
Without requiring `h` to be globally monomial, if `g` is an active tilted gate (`-1 < lam < 0`,
`localLiftA g ∈ ctx.G`, `¬ HasDiagonalMediatorOrbit g`), and opposite-site `h`
(`localLiftB h ∈ ctx.G`) has unitary monomial columns at just TWO vertices `i ↦ x` and `j ↦ y`
with `H x y ≠ 0`, then **`H i j ≠ 0`**! -/
theorem r3_opposite_two_column_preserves_active_edge
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (lam : ℝ) (hlo : -1 < lam) (hhi : lam < 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (g h : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (hAct : ¬ HasDiagonalMediatorOrbit g)
    (i j x y : Bus B) (Ui Uj : QMat)
    (hUi : Uiᴴ * Ui = 1) (hUj : Ujᴴ * Uj = 1)
    (hColI : ∀ a m b, h (a, m) (b, i) = if m = x then Ui a b else 0)
    (hColJ : ∀ a m b, h (a, m) (b, j) = if m = y then Uj a b else 0)
    (he : H x y ≠ 0) : H i j ≠ 0 := by
  have hxy : x ≠ y := fun e => he (e ▸ hDiag x)
  have hij : i ≠ j := by
    intro e
    subst e
    -- If `i = j`, columns `i` and `j` agree, contradicting `x ≠ y` and `Uiᴴ * Ui = 1`
    have hEq := hColI 0 x 0
    have hEq' := hColJ 0 x 0
    have hUi0 : ∃ a b, Ui a b ≠ 0 := by
      by_contra hall; push_neg at hall
      have hZ : Ui = 0 := Matrix.ext hall
      rw [hZ, Matrix.mul_zero] at hUi
      exact zero_ne_one (congrFun (congrFun hUi 0) 0)
    obtain ⟨a, b, hab⟩ := hUi0
    have h1 := hColI a x b
    have h2 := hColJ a x b
    rw [if_pos rfl] at h1
    rw [if_neg hxy] at h2
    exact hab (h1.symm.trans h2)
  have hPC := r3_tilted_isPureChoiA ctx H hH hDiag hNe hKern lam hlo.le hhi hlo.ne' hSlice g hg
  have hL := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  obtain ⟨O, a, b, hnz⟩ := pureChoi_has_active_edge hPC hAct x y hxy he
  let K : QMat := siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) x y
  have hTrK : K.trace = 0 :=
    pure_choi_offdiag_traceless H hH hDiag hNe g hL (mul_eq_one_comm.mp hL) hPC x y hxy O
  intro hz
  apply hnz
  have hZero : K = 0 := by
    apply (normalized_tilted_annihilators ctx.ω.matrix lam hlo hSlice).1 K _ hTrK
    rintro Y ⟨Z, rfl⟩
    let C : QMat := Ui * Z * Ujᴴ
    let W : Gate (Bus B) := localLiftA g * localLiftB h
    let L : Gate (Bus B) := Wᴴ * ((O ⊗ₖ C) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W
    let X : CMatrix (Bus B) (Bus B) := Matrix.single j i (1 : ℂ)
    have hx : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      apply (hKern X).mpr
      refine ⟨fun k => ?_, by simp [X, Matrix.trace_mul_single, hz]⟩
      have hn : ¬ (j = k ∧ i = k) := fun e => hij (e.2.trans e.1.symm)
      simp [X, hn]
    have hAnn := (ctx.hAnn W (ctx.hG_mul _ hg _ hh) X hx).1
    have hW : (weightedBusEffect ctx.ω.matrix L * X).trace = 0 := by
      rw [trace_weighted_word_observable, hAnn, Matrix.mul_zero, Matrix.trace_zero]
    -- Compute `mediatorEntry L i j = K ⊗ₖ Z` using ONLY columns `i ↦ x` and `j ↦ y` of `h`!
    have hEntry : mediatorEntry L i j = K ⊗ₖ Z := by
      let M : Gate (Bus B) :=
        (localLiftA g)ᴴ * ((O ⊗ₖ C) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g
      have hEq : L = (localLiftB h)ᴴ * M * localLiftB h := by
        simp only [L, W, M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      have hM_xy : mediatorEntry M x y = K ⊗ₖ C := by
        simpa [M, K] using liftA_heisenberg_tensor_entry g O C x y
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      change L ((a1, b1), i) ((a2, b2), j) = (K ⊗ₖ Z) (a1, b1) (a2, b2)
      rw [hEq, Matrix.mul_apply, Fintype.sum_prod_type]
      have hOuter :
          (∑ p : Path, ∑ r : Bus B,
            ((localLiftB h)ᴴ * M) ((a1, b1), i) (p, r) * localLiftB h (p, r) ((a2, b2), j)) =
          ∑ p : Path,
            ((localLiftB h)ᴴ * M) ((a1, b1), i) (p, y) * localLiftB h (p, y) ((a2, b2), j) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rcases p with ⟨pa, pb⟩
        rw [Finset.sum_eq_single y]
        · intro r _ hry
          have h0 : localLiftB h ((pa, pb), r) ((a2, b2), j) = 0 := by
            rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply, hColJ, if_neg hry]
            simp
          rw [h0, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hOuter, Fintype.sum_prod_type (f := fun p : Path => _), Finset.sum_eq_single a2]
      · have hInner (b4 : Qubit) :
            ((localLiftB h)ᴴ * M) ((a1, b1), i) ((a2, b4), y) =
              ∑ b3 : Qubit, (Uiᴴ b1 b3) * M ((a1, b3), x) ((a2, b4), y) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type (f := fun p : Whole (Bus B) => _)]
          have hSumX :
              (∑ p : Path, ∑ r : Bus B,
                (localLiftB h)ᴴ ((a1, b1), i) (p, r) * M (p, r) ((a2, b4), y)) =
              ∑ p : Path,
                (localLiftB h)ᴴ ((a1, b1), i) (p, x) * M (p, x) ((a2, b4), y) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rcases p with ⟨pa, pb⟩
            rw [Finset.sum_eq_single x]
            · intro r _ hrx
              have h0 : (localLiftB h)ᴴ ((a1, b1), i) ((pa, pb), r) = 0 := by
                rw [Matrix.conjTranspose_apply, HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply,
                  hColI, if_neg hrx]
                simp
              rw [h0, zero_mul]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          rw [hSumX, Fintype.sum_prod_type (f := fun p : Path => _), Finset.sum_eq_single a1]
          · refine Finset.sum_congr rfl fun b3 _ => ?_
            have hE : (localLiftB h)ᴴ ((a1, b1), i) ((a1, b3), x) = Uiᴴ b1 b3 := by
              rw [Matrix.conjTranspose_apply, HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply,
                hColI]
              simp [Matrix.conjTranspose_apply]
            rw [hE]
          · intro a3 _ ha3
            exact Finset.sum_eq_zero fun b3 _ => by
              have h0 : (localLiftB h)ᴴ ((a1, b1), i) ((a3, b3), x) = 0 := by
                rw [Matrix.conjTranspose_apply, HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply]
                simp [ha3]
              rw [h0, zero_mul]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        simp_rw [hInner]
        have hLiftJ (b4 : Qubit) :
            localLiftB h ((a2, b4), y) ((a2, b2), j) = Uj b4 b2 := by
          rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply, hColJ]
          simp
        simp_rw [hLiftJ]
        have hMentry (b3 b4 : Qubit) : M ((a1, b3), x) ((a2, b4), y) = K a1 a2 * C b3 b4 := by
          simpa [mediatorEntry, Matrix.kroneckerMap_apply] using
            congrFun (congrFun hM_xy (a1, b3)) (a2, b4)
        simp_rw [hMentry]
        have hProd :
            (∑ b4 : Qubit, (∑ b3 : Qubit, Uiᴴ b1 b3 * (K a1 a2 * C b3 b4)) * Uj b4 b2) =
              K a1 a2 * (Uiᴴ * C * Uj) b1 b2 := by
          simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b4 _ => Finset.sum_congr rfl fun b3 _ => by ring
        rw [hProd]
        have hCcancel : Uiᴴ * C * Uj = Z := by
          calc
            Uiᴴ * C * Uj = (Uiᴴ * Ui) * Z * (Ujᴴ * Uj) := by simp only [C, Matrix.mul_assoc]
            _ = Z := by rw [hUi, hUj, Matrix.one_mul, Matrix.mul_one]
        rw [hCcancel]
        rfl
      · intro a4 _ ha4
        exact Finset.sum_eq_zero fun b4 _ => by
          have h0 : localLiftB h ((a4, b4), y) ((a2, b2), j) = 0 := by
            rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply]
            simp [ha4]
          rw [h0, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hTr : weightedBusEffect ctx.ω.matrix L i j = (K * sliceA_r3 ctx.ω.matrix Z).trace := by
      rw [← trace_tensor_slice, ← hEntry]
      rfl
    change (K * sliceA_r3 ctx.ω.matrix Z).trace = 0
    rw [← hTr]
    simpa only [X, Matrix.trace_mul_single, MulOpposite.op_one, one_smul] using hW
  exact congrFun (congrFun hZero a) b

/-- **LEMMA 3c (Regime-1 `edgeCount ≥ 3` + Active Bob Forces `MovesMatchingComponents` on ALL Alice
Gates — ZERO `PureChoiA` Premise!):** -/
theorem eq_tilted_zero_off_phase_ge3_activeBob_moves_components
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount : 3 ≤ ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
      (fun c => (compSet h.H h.hermitian c).card = 2)).card)
    (hRegime1 : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g)
    (gB : SiteGate B) (hgB : localLiftB gB ∈ ctx.G) (hActB : ¬ HasDiagonalMediatorOrbit gB)
    (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G) :
    MovesMatchingComponents h.hermitian gA := by
  have hgA_adj : localLiftA gAᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hgA
  have hgAU : gAᴴ * gA = 1 := localLiftA_unitary_left gA (ctx.hG_unit _ hgA).1
  have hgAR : gA * gAᴴ = 1 := mul_eq_one_comm.mp hgAU
  have hMapF := fun c =>
    eq_tilted_zero_off_phase_ge3_maps_components_to_bare_subsets ctx h hCount gA hgA
      (hRegime1 gA hgA) c
  have hMapB := fun d =>
    eq_tilted_zero_off_phase_ge3_maps_components_to_bare_subsets ctx h hCount gAᴴ hgA_adj
      (hRegime1 gAᴴ hgA_adj) d
  -- First prove every 2-vertex component `c` maps to a 2-vertex component `d`!
  have hTwoEdge : ∀ c : GraphComp h.H h.hermitian, (compSet h.H h.hermitian c).card = 2 →
      ∃ d : GraphComp h.H h.hermitian, (compSet h.H h.hermitian d).card = 2 ∧
        gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ = siteSupport (compSet h.H h.hermitian d) := by
    intro c hc2
    obtain ⟨S, hScard, hSmap⟩ := hMapF c
    have hS2 : S.card = 2 := hScard.trans hc2
    obtain ⟨x, y, hxy, hSxy⟩ := Finset.card_eq_two.mp hS2
    -- Prove `h.H x y ≠ 0` by contradiction using Lemma 3b on `ctx.swap` (`-1 < h.lamB < 0`)!
    have hHxy : h.H x y ≠ 0 := by
      intro hHxy0
      let d₁ := compOf h.H h.hermitian x
      let d₂ := compOf h.H h.hermitian y
      have hd12 : d₁ ≠ d₂ := by
        intro eq
        have hSub : ({x, y} : Finset (Bus B)) ⊆ compSet h.H h.hermitian d₁ := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · simp [d₁, compSet]
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq.symm⟩
        rcases small_component_vertices h.H h.hermitian d₁ (h.small d₁) with ⟨w, hw⟩ | ⟨p, q, _, hHpq, hD1⟩
        · have hLe := Finset.card_le_card hSub
          rw [hw, Finset.card_singleton, Finset.card_pair hxy] at hLe
          omega
        · have hxM : x ∈ ({p, q} : Finset (Bus B)) := hD1 ▸ hSub (by simp)
          have hyM : y ∈ ({p, q} : Finset (Bus B)) := hD1 ▸ hSub (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxM hyM
          rcases hxM with hxEq | hxEq <;> rcases hyM with hyEq | hyEq
          · exact hxy (hxEq.trans hyEq.symm)
          · exact hHpq (by rw [← hxEq, ← hyEq]; exact hHxy0)
          · have hHqp : h.H q p ≠ 0 := by
              have hStar := congrFun (congrFun h.hermitian.eq p) q
              simp only [Matrix.conjTranspose_apply] at hStar
              intro hz
              rw [hz, star_zero] at hStar
              exact hHpq hStar.symm
            exact hHqp (by rw [← hxEq, ← hyEq]; exact hHxy0)
          · exact hxy (hxEq.trans hyEq.symm)
      -- Pull back `d₁` and `d₂` via `gAᴴ`!
      obtain ⟨R₁, _, hR₁⟩ := hMapB d₁
      obtain ⟨R₂, _, hR₂⟩ := hMapB d₂
      have hSiteInter (A₁ A₂ : Finset (Bus B)) :
          siteSupport A₁ * siteSupport A₂ = siteSupport (A₁ ∩ A₂) := by
        simp only [siteSupport, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          mediatorSupportProj, Matrix.diagonal_mul_diagonal]
        congr 2; funext k; by_cases h1 : k ∈ A₁ <;> by_cases h2 : k ∈ A₂ <;> simp [h1, h2]
      have hPush (d : GraphComp h.H h.hermitian) (R : Finset (Bus B))
          (hR : gAᴴ * siteSupport (compSet h.H h.hermitian d) * gAᴴᴴ = siteSupport R) :
          gA * siteSupport (compSet h.H h.hermitian c ∩ R) * gAᴴ =
            siteSupport (S ∩ compSet h.H h.hermitian d) := by
        rw [Matrix.conjTranspose_conjTranspose] at hR
        have hFwd : gA * siteSupport R * gAᴴ = siteSupport (compSet h.H h.hermitian d) := by
          rw [← hR]
          calc
            gA * (gAᴴ * siteSupport (compSet h.H h.hermitian d) * gA) * gAᴴ
                = (gA * gAᴴ) * siteSupport (compSet h.H h.hermitian d) * (gA * gAᴴ) := by
                  simp only [Matrix.mul_assoc]
            _ = siteSupport (compSet h.H h.hermitian d) := by rw [hgAR, Matrix.one_mul, Matrix.mul_one]
        calc
          gA * siteSupport (compSet h.H h.hermitian c ∩ R) * gAᴴ
              = gA * (siteSupport (compSet h.H h.hermitian c) * siteSupport R) * gAᴴ := by
                rw [hSiteInter]
          _ = (gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ) * (gA * siteSupport R * gAᴴ) := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc gAᴴ gA, hgAU, Matrix.one_mul]
          _ = siteSupport S * siteSupport (compSet h.H h.hermitian d) := by rw [hSmap, hFwd]
          _ = siteSupport (S ∩ compSet h.H h.hermitian d) := hSiteInter _ _
      have hS_d1 : S ∩ compSet h.H h.hermitian d₁ = {x} := by
        ext k
        simp only [hSxy, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hkx | hky, hk⟩
          · exact hkx
          · exfalso
            have hy1 : compOf h.H h.hermitian y = d₁ := by
              rw [← hky]; exact (Finset.mem_filter.mp hk).2
            exact hd12 hy1.symm
        · rintro rfl; exact ⟨Or.inl rfl, by simp [d₁, compSet]⟩
      have hS_d2 : S ∩ compSet h.H h.hermitian d₂ = {y} := by
        ext k
        simp only [hSxy, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hkx | hky, hk⟩
          · exfalso
            have hx2 : compOf h.H h.hermitian x = d₂ := by
              rw [← hkx]; exact (Finset.mem_filter.mp hk).2
            exact hd12 hx2
          · exact hky
        · rintro rfl; exact ⟨Or.inr rfl, by simp [d₂, compSet]⟩
      have hPush1 : gA * siteSupport (compSet h.H h.hermitian c ∩ R₁) * gAᴴ = siteSupport {x} := by
        simpa [hS_d1] using hPush d₁ R₁ hR₁
      have hPush2 : gA * siteSupport (compSet h.H h.hermitian c ∩ R₂) * gAᴴ = siteSupport {y} := by
        simpa [hS_d2] using hPush d₂ R₂ hR₂
      have hTrCard (A₁ A₂ : Finset (Bus B))
          (hEq : gA * siteSupport A₁ * gAᴴ = siteSupport A₂) : A₁.card = A₂.card := by
        have hT := congrArg Matrix.trace hEq
        rw [Matrix.trace_mul_cycle, hgAU, Matrix.one_mul] at hT
        have hTrS (A₀ : Finset (Bus B)) : (siteSupport A₀).trace = 2 * (A₀.card : ℂ) := by
          simp only [siteSupport, Matrix.trace_kronecker, mediatorSupportProj, Matrix.trace_diagonal,
            Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have h1 : (1 : QMat).trace = 2 := by simp [Matrix.trace]
          rw [h1]
        rw [hTrS, hTrS] at hT
        have hC : (A₁.card : ℂ) = (A₂.card : ℂ) := mul_left_cancel₀ (by norm_num) hT
        exact_mod_cast hC
      have hC1 : (compSet h.H h.hermitian c ∩ R₁).card = 1 := by
        simpa using hTrCard _ _ hPush1
      have hC2 : (compSet h.H h.hermitian c ∩ R₂).card = 1 := by
        simpa using hTrCard _ _ hPush2
      obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hC1
      obtain ⟨v, hvEq⟩ := Finset.card_eq_one.mp hC2
      rw [huEq] at hPush1
      rw [hvEq] at hPush2
      have huIn : u ∈ compSet h.H h.hermitian c :=
        (Finset.mem_inter.mp (huEq ▸ Finset.mem_singleton_self u)).1
      have hvIn : v ∈ compSet h.H h.hermitian c :=
        (Finset.mem_inter.mp (hvEq ▸ Finset.mem_singleton_self v)).1
      have huv : u ≠ v := by
        intro eq
        subst eq
        have hxyEq : siteSupport ({x} : Finset (Bus B)) = siteSupport ({y} : Finset (Bus B)) :=
          hPush1.symm.trans hPush2
        have hx0 := congrFun (congrFun hxyEq (0, x)) (0, x)
        simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, hxy] at hx0
      have hHuv : h.H u v ≠ 0 := by
        rcases small_component_vertices h.H h.hermitian c (h.small c) with ⟨w, hw⟩ | ⟨p, q, _, hHpq, hCpq⟩
        · rw [hw, Finset.card_singleton] at hc2; omega
        · rw [hCpq, Finset.mem_insert, Finset.mem_singleton] at huIn hvIn
          rcases huIn with huEq | huEq <;> rcases hvIn with hvEq | hvEq
          · exact (huv (huEq.trans hvEq.symm)).elim
          · rw [huEq, hvEq]; exact hHpq
          · rw [huEq, hvEq]
            have hStar := congrFun (congrFun h.hermitian.eq p) q
            simp only [Matrix.conjTranspose_apply] at hStar
            intro hz; rw [hz, star_zero] at hStar; exact hHpq hStar.symm
          · exact (huv (huEq.trans hvEq.symm)).elim
      -- Extract monomial columns of `gAᴴ` at `x ↦ u` and `y ↦ v`!
      have hPullU : gAᴴ * siteSupport ({x} : Finset (Bus B)) * gAᴴᴴ = siteSupport {u} := by
        rw [Matrix.conjTranspose_conjTranspose, ← hPush1]
        simp only [Matrix.mul_assoc, hgAU, Matrix.mul_one]
        rw [← Matrix.mul_assoc gAᴴ gA, hgAU, Matrix.one_mul]
      have hPullV : gAᴴ * siteSupport ({y} : Finset (Bus B)) * gAᴴᴴ = siteSupport {v} := by
        rw [Matrix.conjTranspose_conjTranspose, ← hPush2]
        simp only [Matrix.mul_assoc, hgAU, Matrix.mul_one]
        rw [← Matrix.mul_assoc gAᴴ gA, hgAU, Matrix.one_mul]
      have hgA_adjU : gAᴴᴴ * gAᴴ = 1 := by rwa [Matrix.conjTranspose_conjTranspose]
      obtain ⟨hColX, hUxU⟩ := siteSupport_singleton_eq_implies_monomial_column gAᴴ hgA_adjU x u hPullU
      obtain ⟨hColY, hUyU⟩ := siteSupport_singleton_eq_implies_monomial_column gAᴴ hgA_adjU y v hPullV
      -- Apply Lemma 3b on `ctx.swap` (`-1 < h.lamB < 0`)!
      have hKswap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
          (∀ i, X i i = 0) ∧ (h.H * X).trace = 0 :=
        fun X => (swap_kernel ctx X).trans (h.kernel X)
      have hgB_swap : localLiftA gB ∈ ctx.swap.G := (liftA_mem_swap_iff ctx gB).mpr hgB
      have hgA_adj_swap : localLiftB gAᴴ ∈ ctx.swap.G := by
        have hSwapSwap : ctx.swap.swap = ctx := by cases ctx; rfl
        apply (liftA_mem_swap_iff ctx.swap gAᴴ).mp
        simpa only [hSwapSwap] using hgA_adj
      exact (r3_opposite_two_column_preserves_active_edge ctx.swap h.H h.hermitian
        h.diagonal_zero h.nonzero hKswap h.lamB h.hloB h.hhiB h.sliceB
        gB gAᴴ hgB_swap hgA_adj_swap hActB x y u v
        (fun a b => gAᴴ (a, u) (b, x)) (fun a b => gAᴴ (a, v) (b, y))
        hUxU hUyU hColX hColY hHuv) hHxy0
    -- Since `h.H x y ≠ 0`, `S = {x, y}` is the 2-vertex component `compOf x`!
    let d := compOf h.H h.hermitian x
    have hSd : S = compSet h.H h.hermitian d := by
      have hSub : S ⊆ compSet h.H h.hermitian d := by
        intro k hk
        rw [hSxy, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | hky
        · simp [d, compSet]
        · rw [hky]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ((compOf_eq_iff h.H h.hermitian x y).mpr (Relation.ReflTransGen.single ⟨hxy, hHxy⟩)).symm⟩
      exact Finset.eq_of_subset_of_card_le hSub (by have := h.small d; omega)
    exact ⟨d, by rw [← hSd]; exact hS2, by rw [← hSd]; exact hSmap⟩
  -- Now finish ALL components (2-vertex edges AND singletons by finite Pigeonhole)!
  intro c
  rcases small_component_vertices h.H h.hermitian c (h.small c) with ⟨w, hw⟩ | ⟨u, v, huv, _, hCuv⟩
  · -- Singleton component `{w}`: `S = {z}` cannot lie in any 2-vertex component `d` because
    -- `gA` induces a bijection on the finite set `E2` of 2-vertex components!
    obtain ⟨S, hScard, hSmap⟩ := hMapF c
    have hS1 : S.card = 1 := by rw [hScard, hw, Finset.card_singleton]
    obtain ⟨z, hSz⟩ := Finset.card_eq_one.mp hS1
    let d := compOf h.H h.hermitian z
    have hdCard : (compSet h.H h.hermitian d).card = 1 := by
      by_contra hdNe1
      have hd2 : (compSet h.H h.hermitian d).card = 2 := by
        rcases small_component_vertices h.H h.hermitian d (h.small d) with ⟨q, hq⟩ | ⟨p, q, hpq, _, hDpq⟩
        · exfalso; exact hdNe1 (by rw [hq, Finset.card_singleton])
        · rw [hDpq, Finset.card_pair hpq]
      -- Build injective map `φ : E2 → E2` from `hTwoEdge`; surjectivity on finite `E2` yields `c' ∈ E2` mapping to `d`!
      let E2 := {c' : GraphComp h.H h.hermitian // (compSet h.H h.hermitian c').card = 2}
      choose φ hφCard hφMap using fun (c' : E2) => hTwoEdge c'.1 c'.2
      let ψ : E2 → E2 := fun c' => ⟨φ c', hφCard c'⟩
      have hψInj : Function.Injective ψ := by
        intro c₁ c₂ hEq
        have hEqVal : φ c₁ = φ c₂ := congrArg Subtype.val hEq
        have hMapEq : gA * siteSupport (compSet h.H h.hermitian c₁.1) * gAᴴ =
            gA * siteSupport (compSet h.H h.hermitian c₂.1) * gAᴴ := by
          rw [hφMap c₁, hφMap c₂, hEqVal]
        have hSupEq : siteSupport (compSet h.H h.hermitian c₁.1) =
            siteSupport (compSet h.H h.hermitian c₂.1) := by
          calc
            siteSupport (compSet h.H h.hermitian c₁.1)
                = gAᴴ * (gA * siteSupport (compSet h.H h.hermitian c₁.1) * gAᴴ) * gA := by
                  simp only [Matrix.mul_assoc, hgAU, Matrix.mul_one]
                  rw [← Matrix.mul_assoc gAᴴ gA, hgAU, Matrix.one_mul]
            _ = gAᴴ * (gA * siteSupport (compSet h.H h.hermitian c₂.1) * gAᴴ) * gA := by
                  rw [hMapEq]
            _ = siteSupport (compSet h.H h.hermitian c₂.1) := by
                  simp only [Matrix.mul_assoc, hgAU, Matrix.mul_one]
                  rw [← Matrix.mul_assoc gAᴴ gA, hgAU, Matrix.one_mul]
        apply Subtype.ext
        obtain ⟨k, hk⟩ : ∃ k, k ∈ compSet h.H h.hermitian c₁.1 :=
          Quotient.inductionOn c₁.1 fun v => ⟨v, by simp [compSet, compOf]⟩
        have hk2 : k ∈ compSet h.H h.hermitian c₂.1 := by
          have hE := congrFun (congrFun hSupEq (0, k)) (0, k)
          simp only [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply,
            Matrix.one_apply_eq, Matrix.diagonal_apply_eq, hk, ↓reduceIte, one_mul] at hE
          by_contra hn
          rw [if_neg hn] at hE
          exact one_ne_zero hE
        exact (Finset.mem_filter.mp hk).2.symm.trans (Finset.mem_filter.mp hk2).2
      obtain ⟨c', hc'⟩ := Finite.surjective_of_injective hψInj ⟨d, hd2⟩
      have hc'Val : φ c' = d := congrArg Subtype.val hc'
      have hc'Map : gA * siteSupport (compSet h.H h.hermitian c'.1) * gAᴴ =
          siteSupport (compSet h.H h.hermitian d) := by
        rw [← hc'Val]; exact hφMap c'
      have hNeC : c ≠ c'.1 := by
        intro eq
        have h1 : (compSet h.H h.hermitian c).card = 1 := by rw [hw, Finset.card_singleton]
        rw [eq] at h1
        exact absurd (h1.symm.trans c'.2) (by decide)
      -- Multiply `siteSupport (compSet c)` and `siteSupport (compSet c'.1)` (disjoint ⇒ `0`), conjugate by `gA`:
      have hProd0 : siteSupport (compSet h.H h.hermitian c) *
          siteSupport (compSet h.H h.hermitian c'.1) = 0 := by
        ext ⟨a1, m1⟩ ⟨a2, m2⟩
        simp only [siteSupport, ← Matrix.mul_kronecker_mul, Matrix.one_mul, mediatorSupportProj,
          Matrix.diagonal_mul_diagonal, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
          Matrix.zero_apply]
        by_cases h1 : a1 = a2
        · by_cases h2 : m1 = m2
          · subst h2
            by_cases hm : m1 ∈ compSet h.H h.hermitian c
            · have hm' : m1 ∉ compSet h.H h.hermitian c'.1 := fun h2' =>
                hNeC ((Finset.mem_filter.mp hm).2.symm.trans (Finset.mem_filter.mp h2').2)
              simp [hm, hm']
            · simp [hm]
          · simp [h2]
        · simp [h1]
      have hConj0 : siteSupport S * siteSupport (compSet h.H h.hermitian d) = 0 := by
        rw [← hSmap, ← hc'Map]
        calc
          gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ *
              (gA * siteSupport (compSet h.H h.hermitian c'.1) * gAᴴ)
              = gA * (siteSupport (compSet h.H h.hermitian c) *
                  ((gAᴴ * gA) * siteSupport (compSet h.H h.hermitian c'.1))) * gAᴴ := by
                simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hgAU, Matrix.one_mul, hProd0, Matrix.mul_zero, Matrix.zero_mul]
      have hzEntry := congrFun (congrFun hConj0 (0, z)) (0, z)
      have hzS : z ∈ S := by rw [hSz]; simp
      have hzD : z ∈ compSet h.H h.hermitian d := by simp [d, compSet]
      simp only [siteSupport, ← Matrix.mul_kronecker_mul, mediatorSupportProj,
        Matrix.diagonal_mul_diagonal, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
        Matrix.diagonal_apply_eq, hzS, hzD, ↓reduceIte, mul_one, Matrix.zero_apply] at hzEntry
      exact one_ne_zero hzEntry
    have hSd : S = compSet h.H h.hermitian d := by
      have hSub : S ⊆ compSet h.H h.hermitian d := by
        intro k hk
        rw [hSz, Finset.mem_singleton] at hk
        subst hk
        simp [d, compSet]
      exact Finset.eq_of_subset_of_card_le hSub (by omega)
    exact ⟨d, by rw [hdCard, hw, Finset.card_singleton], by rw [← hSd]; exact hSmap⟩
  · have hc2 : (compSet h.H h.hermitian c).card = 2 := by rw [hCuv, Finset.card_pair huv]
    obtain ⟨d, hd2, hdMap⟩ := hTwoEdge c hc2
    exact ⟨d, hd2.trans hc2.symm, hdMap⟩

/-- **CROWN JEWEL THEOREM (`False` for Regime 1 `ZeroOffPhaseA` + `edgeCount ≥ 3` + Active Bob,
ZERO `PureChoiA` Premise, ZERO `T`-Structure Assumption!):** -/
theorem false_of_eq_tilted_zeroOffPhase_ge3_activeBob
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (A : Matter) (f : Bus B → ℂ)
    (hWeighted : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hCount : 3 ≤ ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
      (fun c => (compSet h.H h.hermitian c).card = 2)).card)
    (hRegime1 : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g)
    (hActB : ∃ gB : SiteGate B, localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB) :
    False := by
  obtain ⟨gB, hgB, hAct⟩ := hActB
  have hKswap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (h.H * X).trace = 0 :=
    fun X => (swap_kernel ctx X).trans (h.kernel X)
  have hLetters : ∀ l ∈ wordLetters, match l with
      | .siteA g => MovesMatchingComponents h.hermitian g
      | .siteB g => MovesMatchingComponents h.hermitian g := by
    intro l hl
    cases l with
    | siteA g =>
      exact eq_tilted_zero_off_phase_ge3_activeBob_moves_components ctx h hCount hRegime1
        gB hgB hAct g (hWordMem _ hl)
    | siteB g =>
      exact tilted_moves_components_of_active_alphabet ctx.swap h.H h.hermitian h.diagonal_zero
        h.nonzero hKswap h.small hCount h.lamB h.hloB h.hhiB h.sliceB
        gB g ((liftA_mem_swap_iff ctx gB).mpr hgB) hAct ((liftA_mem_swap_iff ctx g).mpr (hWordMem _ hl))
  have hPerm : ∀ c : GraphComp h.H h.hermitian, ∃ c' : GraphComp h.H h.hermitian,
      ctx.T * wholeCompProj (compSet h.H h.hermitian c) * ctx.Tᴴ =
        wholeCompProj (compSet h.H h.hermitian c') := by
    intro c
    obtain ⟨d, _, hd⟩ := word_moves_whole_supports h.hermitian wordLetters hLetters c
    rw [hWordT] at hd
    exact ⟨d, hd⟩
  exact false_of_strict_b2_component_permuting_T ctx h.H h.hermitian h.diagonal_zero h.nonzero
    h.kernel h.small A f hWeighted hPerm

/-- **UNCONDITIONAL HEADLINE CLOSURE #3 (Regime 1 `ZeroOffPhaseA` + `edgeCount ≥ 3` + Active Bob,
ZERO `PureChoiA` Premise, ZERO `T`-Structure Assumption — Active Bob may come from `wordLetters`,
`temporalLetters`, or any generated Bob word in `ctx.G`!):** -/
theorem quantum_strict_b2_r3_eq_tilted_zeroOffPhase_ge3_activeBob_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hReg : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ h : EquatorialTiltedMatchingContext ctx,
          3 ≤ ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
            (fun c => (compSet h.H h.hermitian c).card = 2)).card ∧
          (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g) ∧
          (∃ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, wordLetters, _, hLayout, hω, hWmem, _, hWT, _, hCirc, _⟩ :=
    quantum_model_to_context_with_temporal_letters kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h, hCount, hReg1, hActB⟩ := hReg rest hrest e ctx hLayout hω hCirc
  obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
  exact (false_of_eq_tilted_zeroOffPhase_ge3_activeBob ctx h wordLetters hWmem hWT
    (K * ctx.ω.matrix) f hWeighted hCount hReg1 hActB).elim

end ZeroOffPhaseGe3ActiveBob

/-! ## Section 4: Unconditional `{1, D}` Same-Order-Sector Phase-Edge Capture & Regime-1 Closure -/

section SameOrderSectorClockCapture

/-- **UNCONDITIONAL `{1, D}` SAME-ORDER-SECTOR PHASE-EDGE CAPTURE:**
For ANY physical order `c : Qubit` with `(ctx.LA c)ᴴ * pauliZ * ctx.LA c ∉ ℂ • pauliZ`, and ANY
two phase edges `(u₀, v₀)` and `(i, j)` all lying in order `c` (`u₀.1 = c, v₀.1 = c, i.1 = c, j.1 = c`),
the clock `V = D` conjugates BOTH terms of `Y := h.H u₀ v₀ • E_{ji} - h.H i j • E_{v₀ u₀}` by
the EXACT same `(LA c ⊗ LB c)`, so `{1, D}` alone unconditionally captures
`pauliZ ⊗ₖ Y ∈ MixedWordAliceSpan ctx`! -/
theorem eq_tilted_clock_captures_same_order_sector_phase_diffs
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (c : Qubit) (hNotZ : ∀ w : ℂ, (ctx.LA c)ᴴ * pauliZ * ctx.LA c ≠ w • pauliZ)
    (u₀ v₀ i j : Bus B) (hu₀ : u₀.1 = c) (hv₀ : v₀.1 = c) (hi : i.1 = c) (hj : j.1 = c)
    (huv₀ : u₀ ≠ v₀) (hij : i ≠ j) :
    pauliZ ⊗ₖ (h.H u₀ v₀ • Matrix.single j i (1 : ℂ) -
      h.H i j • Matrix.single v₀ u₀ (1 : ℂ)) ∈ MixedWordAliceSpan ctx := by
  let Y : CMatrix (Bus B) (Bus B) :=
    h.H u₀ v₀ • Matrix.single j i (1 : ℂ) - h.H i j • Matrix.single v₀ u₀ (1 : ℂ)
  have hKerY : InQuantumShadowKernel ctx.ω.matrix ctx.T Y := by
    apply (h.kernel Y).mpr
    refine ⟨fun k => ?_, ?_⟩
    · simp only [Y, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      have h1 : ¬ (j = k ∧ i = k) := fun ⟨a, b⟩ => hij (b.trans a.symm)
      have h2 : ¬ (v₀ = k ∧ u₀ = k) := fun ⟨a, b⟩ => huv₀ (b.trans a.symm)
      simp [h1, h2]
    · simp only [Y, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul]
      ring
  obtain ⟨S₁, S₂, hS₁, hS₂, hEq⟩ :=
    pauliZ_eq_sliceA_add_conj ctx h (ctx.LA c) (ctx.LA c) hNotZ
  obtain ⟨QB₀, rfl⟩ := hS₂
  let QB : QMat := ctx.LB c * QB₀ * (ctx.LB c)ᴴ
  have h1 : S₁ ⊗ₖ Y ∈ MixedWordAliceSpan ctx :=
    eq_tilted_identity_row_in_mixedWordAliceSpan ctx S₁ hS₁ Y hKerY
  have hD : (ctx.LA c * sliceA_r3 ctx.ω.matrix QB₀ * (ctx.LA c)ᴴ) ⊗ₖ Y ∈ MixedWordAliceSpan ctx := by
    let D : Gate (Bus B) := sharedTemporalOp (B := B) ctx.LA ctx.LB
    refine Submodule.subset_span ⟨D, ctx.hD_mem, QB, Y, hKerY, ?_⟩
    have hConjD :
        D * (ctx.ω.matrix ⊗ₖ Y) * Dᴴ =
          ((ctx.LA c ⊗ₖ ctx.LB c) * ctx.ω.matrix * (ctx.LA c ⊗ₖ ctx.LB c)ᴴ) ⊗ₖ Y := by
      have hSingle (r s : Bus B) (hr : r.1 = c) (hs : s.1 = c) :
          D * (ctx.ω.matrix ⊗ₖ Matrix.single r s (1 : ℂ)) * Dᴴ =
            ((ctx.LA c ⊗ₖ ctx.LB c) * ctx.ω.matrix * (ctx.LA c ⊗ₖ ctx.LB c)ᴴ) ⊗ₖ
              Matrix.single r s (1 : ℂ) := by
        have hD_mul_l : D * (ctx.ω.matrix ⊗ₖ Matrix.single r s (1 : ℂ)) =
            ((ctx.LA c ⊗ₖ ctx.LB c) * ctx.ω.matrix) ⊗ₖ Matrix.single r s (1 : ℂ) := by
          unfold D sharedTemporalOp
          rw [Matrix.sum_mul, Finset.sum_eq_single c]
          · rw [← Matrix.mul_kronecker_mul]
            congr 1
            ext a b
            simp only [orderProj, Matrix.diagonal_mul, Matrix.single_apply]
            by_cases hab : r = a ∧ s = b
            · rcases hab with ⟨rfl, rfl⟩; simp [hr]
            · simp [hab]
          · intro q _ hqc
            rw [← Matrix.mul_kronecker_mul]
            have h0 : orderProj (B := B) q * Matrix.single r s (1 : ℂ) = 0 := by
              ext a b
              simp only [orderProj, Matrix.diagonal_mul, Matrix.single_apply, Matrix.zero_apply]
              by_cases hab : r = a ∧ s = b
              · rcases hab with ⟨rfl, rfl⟩; simp [hr, Ne.symm hqc]
              · simp [hab]
            rw [h0]
            ext a b; simp [Matrix.kroneckerMap_apply]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hD_mul_l]
        have hD_adj : Dᴴ = ∑ q : Qubit, (ctx.LA q ⊗ₖ ctx.LB q)ᴴ ⊗ₖ orderProj (B := B) q := by
          unfold D sharedTemporalOp
          rw [Matrix.conjTranspose_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Matrix.conjTranspose_kronecker]
          congr 1
          ext a b
          simp only [orderProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
          by_cases hab : b = a
          · subst hab; by_cases hq : b.1 = q <;> simp [hq]
          · simp [hab, Ne.symm hab]
        rw [hD_adj, Matrix.mul_sum, Finset.sum_eq_single c]
        · rw [← Matrix.mul_kronecker_mul]
          congr 1
          ext a b
          simp only [orderProj, Matrix.mul_diagonal, Matrix.single_apply]
          by_cases hab : r = a ∧ s = b
          · rcases hab with ⟨rfl, rfl⟩; simp [hs]
          · simp [hab]
        · intro q _ hqc
          rw [← Matrix.mul_kronecker_mul]
          have h0 : Matrix.single r s (1 : ℂ) * orderProj (B := B) q = 0 := by
            ext a b
            simp only [orderProj, Matrix.mul_diagonal, Matrix.single_apply, Matrix.zero_apply]
            by_cases hab : r = a ∧ s = b
            · rcases hab with ⟨rfl, rfl⟩; simp [hs, Ne.symm hqc]
            · simp [hab]
          rw [h0]
          ext a b; simp [Matrix.kroneckerMap_apply]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hKsub : ctx.ω.matrix ⊗ₖ Y =
          h.H u₀ v₀ • (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) -
          h.H i j • (ctx.ω.matrix ⊗ₖ Matrix.single v₀ u₀ (1 : ℂ)) := by
        ext ⟨p1, m1⟩ ⟨p2, m2⟩
        simp only [Y, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hKsub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, hSingle j i hj hi, hSingle v₀ u₀ hv₀ hu₀]
      ext ⟨p1, m1⟩ ⟨p2, m2⟩
      simp only [Y, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    unfold mixedWordAliceRow
    rw [Matrix.mul_assoc _ D, Matrix.mul_assoc _ (D * _), hConjD, sliceA_eq_partialTraceB_kron,
      sliceA_r3_conj_unitary]
    have hQB : (ctx.LB c)ᴴ * QB * ctx.LB c = QB₀ := by
      simp only [QB, ← Matrix.mul_assoc, (ctx.hLB_unit c).1, Matrix.one_mul]
      rw [Matrix.mul_assoc, (ctx.hLB_unit c).1, Matrix.mul_one]
    rw [hQB]
  have hAdd : S₁ ⊗ₖ Y + (ctx.LA c * sliceA_r3 ctx.ω.matrix QB₀ * (ctx.LA c)ᴴ) ⊗ₖ Y = pauliZ ⊗ₖ Y := by
    rw [← hEq]
    ext ⟨a1, m1⟩ ⟨a2, m2⟩
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, sliceALinear_r3, LinearMap.coe_mk,
      AddHom.coe_mk]
    ring
  rw [← hAdd]
  exact Submodule.add_mem _ h1 hD

/-- **UNCONDITIONAL REGIME-1 SINGLE-ORDER-SECTOR `IsPureChoiA` THEOREM (ZERO Active-Bob):**
If every admitted Alice gate `g` lies in Regime 1 (`ZeroOffPhaseA`), all phase edges of `h.H` lie
in one physical order `c` (`∀ i j, h.H i j ≠ 0 → i.1 = c ∧ j.1 = c`, in particular ANY single
same-order edge!), and `(ctx.LA c)ᴴ * pauliZ * ctx.LA c ∉ ℂ • pauliZ`, then `{1, D}` alone forces
`IsPureChoiA h.H g` for EVERY admitted Alice gate `g`! -/
theorem eq_tilted_zeroOffPhase_single_order_sector_isPureChoiA
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (c : Qubit)
    (hEdgesC : ∀ i j : Bus B, h.H i j ≠ 0 → i.1 = c ∧ j.1 = c)
    (hNotZ : ∀ w : ℂ, (ctx.LA c)ᴴ * pauliZ * ctx.LA c ≠ w • pauliZ)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hZero : ZeroOffPhaseA ctx h g) :
    IsPureChoiA h.H g := by
  obtain ⟨u₀, v₀, hH0⟩ : ∃ u v : Bus B, h.H u v ≠ 0 := by
    by_contra hall; push_neg at hall; exact h.nonzero (Matrix.ext hall)
  have huv₀ : u₀ ≠ v₀ := fun eq => hH0 (eq ▸ h.diagonal_zero u₀)
  obtain ⟨hu₀, hv₀⟩ := hEdgesC u₀ v₀ hH0
  intro OA a1 a2
  obtain ⟨C, hC⟩ := eq_tilted_localA_offDiagonal_phase_mod_Z ctx h g hg OA
  let P : SiteGate B := gᴴ * (OA ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g
  let cZ : ℂ := localAHeisenbergZPart g OA u₀ v₀ / h.H u₀ v₀
  have hZ_off : ∀ i j : Bus B, i ≠ j → localAHeisenbergZPart g OA i j = cZ * h.H i j := by
    intro i j hij
    by_cases hHij : h.H i j = 0
    · have h0 := hZero OA i j hij hHij
      have h00 : P (0, i) (0, j) = 0 := congrFun (congrFun h0 0) 0
      have h11 : P (1, i) (1, j) = 0 := congrFun (congrFun h0 1) 1
      change ((2 : ℂ)⁻¹) * (P (0, i) (0, j) - P (1, i) (1, j)) = cZ * h.H i j
      rw [h00, h11, hHij]; ring
    · obtain ⟨hi, hj⟩ := hEdgesC i j hHij
      let Xc : CMatrix (Bus B) (Bus B) :=
        h.H u₀ v₀ • Matrix.single j i (1 : ℂ) - h.H i j • Matrix.single v₀ u₀ (1 : ℂ)
      have hMem := eq_tilted_clock_captures_same_order_sector_phase_diffs ctx h c hNotZ
        u₀ v₀ i j hu₀ hv₀ hi hj huv₀ hij
      have hOrth := eq_tilted_mixedWordAliceSpan_orth_localA_pullback ctx g hg OA
        (pauliZ ⊗ₖ Xc) hMem
      have hZ_tr : (localAHeisenbergZPart g OA * Xc).trace = 0 := by
        have hEq2 : (P * (pauliZ ⊗ₖ Xc)).trace = (2 : ℂ) * (localAHeisenbergZPart g OA * Xc).trace := by
          have hL : (P * (pauliZ ⊗ₖ Xc)).trace =
              ∑ r : Bus B, ∑ s : Bus B, (P (0, r) (0, s) - P (1, r) (1, s)) * Xc s r := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
            rw [Fintype.sum_prod_type]
            have hIn (a : Qubit) (r : Bus B) :
                (∑ y : Qubit × Bus B, P (a, r) y * (pauliZ ⊗ₖ Xc) y (a, r)) =
                  ∑ b : Qubit, ∑ s : Bus B, P (a, r) (b, s) * (pauliZ b a * Xc s r) := by
              rw [Fintype.sum_prod_type]; rfl
            simp_rw [hIn, Fin.sum_univ_two, pauliZ, Matrix.of_apply, Matrix.cons_val',
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, neg_mul,
              Finset.sum_const_zero, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
          rw [hL]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, localAHeisenbergZPart,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
            change (P (0, r) (0, s) - P (1, r) (1, s)) * Xc s r =
              2 * ((2 : ℂ)⁻¹ * (P (0, r) (0, s) - P (1, r) (1, s)) * Xc s r)
            ring
        rw [hEq2] at hOrth
        exact (mul_eq_zero.mp hOrth).resolve_left (by norm_num)
      simp only [Xc, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul] at hZ_tr
      dsimp only [cZ]
      field_simp [hH0]
      linear_combination hZ_tr
  let cShift : ℂ := cZ - ((2 : ℂ)⁻¹) * (C 0 0 - C 1 1)
  refine ⟨fun i => P (a1, i) (a2, i), C a1 a2 + cShift * pauliZ a1 a2, ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, h.diagonal_zero, mul_zero, add_zero]
    rfl
  · simp only [if_neg hij, zero_add]
    obtain ⟨z, hz⟩ := hC i j hij
    have hz_entry := congrFun (congrFun hz a1) a2
    have hz00 := congrFun (congrFun hz 0) 0
    have hz11 := congrFun (congrFun hz 1) 1
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pauliZ, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hz00 hz11
    have hz_val : z = cShift * h.H i j := by
      have hZg : localAHeisenbergZPart g OA i j = ((2 : ℂ)⁻¹) * (P (0, i) (0, j) - P (1, i) (1, j)) := rfl
      rw [hZ_off i j hij] at hZg
      change P (0, i) (0, j) = h.H i j * C 0 0 + z * 1 at hz00
      change P (1, i) (1, j) = h.H i j * C 1 1 + z * (-1) at hz11
      rw [hz00, hz11] at hZg
      dsimp only [cShift]
      linear_combination -hZg
    change P (a1, i) (a2, j) = (C a1 a2 + cShift * pauliZ a1 a2) * h.H i j
    change P (a1, i) (a2, j) = h.H i j * C a1 a2 + z * pauliZ a1 a2 at hz_entry
    rw [hz_entry, hz_val]
    ring

/-- **UNCONDITIONAL HEADLINE CLOSURE #4 (Regime 1 Single-Order-Sector `{1, D}` Capture,
ZERO Active-Bob, ZERO `PureChoiA` Premise!):** -/
theorem quantum_strict_b2_r3_eq_tilted_zeroOffPhase_single_order_sector_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hSec : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ (h : EquatorialTiltedMatchingContext ctx) (c : Qubit),
          (∀ i j : Bus (Fin rest), h.H i j ≠ 0 → i.1 = c ∧ j.1 = c) ∧
          (∀ w : ℂ, (ctx.LA c)ᴴ * pauliZ * ctx.LA c ≠ w • pauliZ) ∧
          (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r3_eq_tilted_pureChoiA_not_gie kappa m hBase hShadow hBg ?_
  intro rest hrest e ctx hLayout hω hCirc
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h, c, hEdgesC, hNotZ, hReg1⟩ := hSec rest hrest e ctx hLayout hω hCirc
  exact ⟨h, fun g hg =>
    eq_tilted_zeroOffPhase_single_order_sector_isPureChoiA ctx h c hEdgesC hNotZ g hg (hReg1 g hg)⟩

end SameOrderSectorClockCapture

/-! ## Section 5: Unified Round-3 Consumer Integrating All Unconditional Closures with Module #157 -/

section UnifiedConsumer

/-- **Unified Round-3 Consumer for `V2.V.ROWS.Q.3.EQ_TILTED`:**
Integrates ALL four new unconditional closures (bare-bus `orderProj 0` image, all-same-order
bare-bus-routing `T`, monomial-trailing depth-2 PPT, Regime-1 `edgeCount ≥ 3` + active Bob, and
Regime-1 single-order-sector `{1, D}` capture) with Module #157
(`quantum_strict_b2_r3_eq_tilted_orderProj_or_mixedWord_not_gie`) on the exact same extracted
`QuantumContext (Fin rest)` + `wordLetters` + `temporalLetters`. -/
theorem quantum_strict_b2_r3_eq_tilted_temporal_capture_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hCtx : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        (∃ gA gB : SiteGate (Fin rest),
          IsMonomialSiteGate gB ∧ ctx.T = localLiftB gB * localLiftA gA) ∨
        (∃ gA gB : SiteGate (Fin rest),
          IsMonomialSiteGate gA ∧ ctx.T = localLiftA gA * localLiftB gB) ∨
        ∃ h : EquatorialTiltedMatchingContext ctx,
          (∃ S₀ : Finset (Bus (Fin rest)),
            ctx.T * wholeCompProj (orderZeroSet (Fin rest)) * ctx.Tᴴ = wholeCompProj S₀) ∨
          ((∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            ∀ c : GraphComp h.H h.hermitian, ∃ S : Finset (Bus (Fin rest)),
              ctx.T * wholeCompProj (compSet h.H h.hermitian c) * ctx.Tᴴ = wholeCompProj S) ∨
          (3 ≤ ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
              (fun c => (compSet h.H h.hermitian c).card = 2)).card ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g) ∧
            (∃ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB)) ∨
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
  obtain ⟨rest, hrest, e, ctx, wordLetters, _, hLayout, hω, hWmem, _, hWT, _, hCirc, hOut⟩ :=
    quantum_model_to_context_with_temporal_letters kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  have hPureClose : ∀ (h : EquatorialTiltedMatchingContext ctx),
      (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → IsPureChoiA h.H g) →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
    intro h hPureA
    by_cases hCount : 2 ≤ h.edgeCount
    · exact (eq_tilted_pureChoiA_ge2_impossible ctx h hCount hPureA wordLetters hWmem hWT).elim
    · have hPos := edgeCount_pos h
      have hOne : h.edgeCount = 1 := by omega
      obtain ⟨_, u, v, _, _, hOnly⟩ := unique_edge_data h hOne
      by_cases hSame : u.1 = v.1
      · have hAllSame : ∀ i j : Bus (Fin rest), h.H i j ≠ 0 → i.1 = j.1 := by
          intro i j hij
          rcases hOnly i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hSame
          · exact hSame.symm
        exact (eq_tilted_pureChoiA_same_order_one_edge_impossible ctx h hPureA hOne hAllSame
          wordLetters hWmem hWT).elim
      · have hAllCross : ∀ i j : Bus (Fin rest), h.H i j ≠ 0 → i.1 ≠ j.1 := by
          intro i j hij
          rcases hOnly i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hSame
          · exact Ne.symm hSame
        obtain ⟨K, f, _, _, _, _, _, hCompare⟩ :=
          ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
        have hPT := eq_tilted_pureChoiA_cross_order_one_edge_ppt_or_false ctx h hPureA hOne hAllCross
          wordLetters hWmem hWT (K * ctx.ω.matrix) f hCompare _ (m.point.mediator.reindex e).positive
        exact not_gie_of_posSemidef_add_margin m 0 Matrix.PosSemidef.zero
          (by rw [add_zero, ← hOut]; exact hPT) (by norm_num)
  rcases hCtx rest hrest e ctx hLayout hω hCirc with
    ⟨gA, gB, hMonoB, hEq⟩ | ⟨gA, gB, hMonoA, hEq⟩ | ⟨h, hCase⟩
  · have hPT := terminalPT_posSemidef_of_monomialB_after_A ctx gA gB hMonoB hEq _
      (m.point.mediator.reindex e).positive
    exact not_gie_of_posSemidef_add_margin m 0 Matrix.PosSemidef.zero
      (by rw [add_zero, ← hOut]; exact hPT) (by norm_num)
  · have hPT := terminalPT_posSemidef_of_monomialA_after_B ctx gA gB hMonoA hEq _
      (m.point.mediator.reindex e).positive
    exact not_gie_of_posSemidef_add_margin m 0 Matrix.PosSemidef.zero
      (by rw [add_zero, ← hOut]; exact hPT) (by norm_num)
  · rcases hCase with
      ⟨S₀, hMap⟩ | ⟨hSame, hBare⟩ | ⟨hCount, hReg1, hActB⟩ | ⟨c, hEdgesC, hNotZ, hReg1⟩ |
      hOne | ⟨hTwo, u, v, huv, hSameUV⟩ | hCommZ | hPerm | hMix | hPop
    · exact (false_of_strict_b2_orderProj0_bare_bus_image ctx h.H h.diagonal_zero h.nonzero
        h.kernel S₀ hMap).elim
    · exact (false_of_strict_b2_same_order_matching_bare_bus_T ctx h.H h.hermitian h.diagonal_zero
        h.nonzero h.kernel hSame hBare).elim
    · obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
        ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
      exact (false_of_eq_tilted_zeroOffPhase_ge3_activeBob ctx h wordLetters hWmem hWT
        (K * ctx.ω.matrix) f hWeighted hCount hReg1 hActB).elim
    · exact hPureClose h fun g hg =>
        eq_tilted_zeroOffPhase_single_order_sector_isPureChoiA ctx h c hEdgesC hNotZ g hg (hReg1 g hg)
    · obtain ⟨K, f, hf, hOpp, _, _, _, hWeighted⟩ :=
        ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
      have hConst : ∀ b₁ b₂ : Fin rest, f (0, b₁) = f (0, b₂) := fun b₁ b₂ => by
        have : b₁ = b₂ := Fin.ext (by omega)
        rw [this]
      exact (false_of_strict_b2_constant_bus_sign ctx h.H h.diagonal_zero h.nonzero h.kernel
        (K * ctx.ω.matrix) f hf hOpp hConst hWeighted).elim
    · obtain ⟨K, f, hf, hOpp, hK, hComm, hSq, hWeighted⟩ :=
        ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
      have hConj := reachedOrderReflection_conjugates_preparation ctx K f hf hK hComm hSq hWeighted
      have hFuv : f u = f v :=
        strict_phase_reached_sign_constant_on_edges ctx h.H h.kernel f hf hConj u v huv
      have huv_ne : u ≠ v := fun eq => huv (eq ▸ h.diagonal_zero u)
      have hb_ne : u.2 ≠ v.2 := fun hb => huv_ne (Prod.ext hSameUV hb)
      have hF0_eq : f (0, u.2) = f (0, v.2) := by
        rcases u with ⟨uc, ub⟩
        rcases v with ⟨vc, vb⟩
        dsimp only at hSameUV hFuv
        subst hSameUV
        rcases qubit_eq_zero_or_one uc with rfl | rfl
        · exact hFuv
        · have h1 := hOpp ub
          have h2 := hOpp vb
          linear_combination h1 - h2 - hFuv
      have hConst : ∀ b₁ b₂ : Fin rest, f (0, b₁) = f (0, b₂) := by
        intro b₁ b₂
        have hEither : ∀ b : Fin rest, b = u.2 ∨ b = v.2 := by
          intro b
          by_contra hNeither
          push_neg at hNeither
          have h1 : b.val ≠ u.2.val := fun hh => hNeither.1 (Fin.ext hh)
          have h2 : b.val ≠ v.2.val := fun hh => hNeither.2 (Fin.ext hh)
          have h3 : u.2.val ≠ v.2.val := fun hh => hb_ne (Fin.ext hh)
          omega
        rcases hEither b₁ with rfl | rfl <;> rcases hEither b₂ with rfl | rfl
        · rfl
        · exact hF0_eq
        · exact hF0_eq.symm
        · rfl
      exact (false_of_strict_b2_constant_bus_sign ctx h.H h.diagonal_zero h.nonzero h.kernel
        (K * ctx.ω.matrix) f hf hOpp hConst hWeighted).elim
    · exact (false_of_strict_b2_commute_T_Zout ctx h.H h.diagonal_zero h.nonzero h.kernel hCommZ).elim
    · obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
        ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
      exact (false_of_strict_b2_component_permuting_T ctx h.H h.hermitian h.diagonal_zero h.nonzero
        h.kernel h.small (K * ctx.ω.matrix) f hWeighted hPerm).elim
    · exact hPureClose h (eq_tilted_signed_mixed_word_kernel_capture ctx h (Or.inl hMix))
    · exact (false_of_orderProj0_in_terminalPopSpan ctx h.H h.diagonal_zero h.nonzero h.kernel
        hPop.choose hPop.choose_spec).elim

end UnifiedConsumer

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedTemporalCapture
