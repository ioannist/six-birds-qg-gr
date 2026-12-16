import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedMixedWordCapture

/-!
# Unconditional `orderProj 0 ∈ terminalPopSpan` Closures (`|B| = 1`, `|B| = 2` Same-Order Edges,
Order-Commuting `T`, and Arbitrary-`|B|` Component-Permuting `T`), Literal `temporalLetters`
Extraction, and Non-Product-Ray `f`-Opposite `Tᴴ D T` Capture for `V2.V.ROWS.Q.3.EQ_TILTED`

Route: `ROUTE-B2-R3-EQTILTED-SIGNED-MIXED-WORD-KERNEL-CAPTURE`
Wave:  `WAVE-20261201G-EQTILTED-ORDERPROJ0-OR-MIXED-NEON`

Strictly additive thin child module on top of frozen Module #152
(`HeadlineShadowGQuantumB2R3EqTiltedMixedWordCapture.lean`) and frozen
`HeadlineShadowGQuantumB2R3EqTiltedPacketGram.lean`, across arbitrary finite nonempty bus `B`,
both faithful and singular preparations `ω`, ZERO edits to frozen modules, ZERO extra axioms:

1. **Section 1 — Literal Model Extraction Exposing Both `wordLetters` AND `temporalLetters`:**
   - `quantum_model_to_context_with_temporal_letters`: extracts `m.core.order = .shared rest e`,
     `wordLetters = m.core.word.map mkLetter`, `temporalLetters = m.temporalWord.map mkLetter`,
     singleton membership of every letter of BOTH lists in `ctx.G`, `localCircuit wordLetters = ctx.T`,
     and `localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB` — WITHOUT assuming canonical
     clock arms `D_A, D_B` lie in `ctx.G`.

2. **Section 2 — Unconditional Reached-Comparison Contrast & `orderProj 0 ∈ terminalPopSpan`
   Closures (ZERO `PureChoiA` / `hDisj` Hypotheses!):**
   - `terminalPop_orderSign_eq_weighted_diag_f`:
     `∑ k, (if k.1 = 0 then 1 else -1) • D_k(T) = A.trace • Matrix.diagonal f` with `A.trace ≠ 0`.
   - `terminalPop_orderZero_sum_offDiag_zero` & `terminalPop_orderOne_sum_offDiag_zero`:
     for every `i ≠ j`, `∑ k, (if k.1 = 0 then D_k(T) i j else 0) = 0` (and exact `k.1 = 1` version).
   - `false_of_strict_b2_constant_bus_sign`: whenever `∀ b₁ b₂ : B, f (0, b₁) = f (0, b₂)`,
     `orderProj 0 ∈ span_ℂ{D_k(T)}` directly contradicts `false_of_orderProj0_in_terminalPopSpan`!
   - `strict_b2_no_same_bus_phase_edge`: unconditionally `∀ b : B, H (0, b) (1, b) = 0`.
   - **UNCONDITIONAL CLOSURE #1 (`quantum_strict_b2_r3_bus_one_not_gie`):**
     Closes 100% of ALL `|B| = 1` (`m.core.order = .shared 1 e`) strict-B2 models (both `PureChoiA`
     and non-`PureChoiA`, arbitrary `wordLetters`/`temporalLetters`, faithful or singular `ω`)!
   - **UNCONDITIONAL CLOSURE #2 (`quantum_strict_b2_r3_eq_tilted_bus_two_same_order_edge_not_gie`):**
     Closes 100% of ALL `|B| = 2` (`m.core.order = .shared 2 e`) strict-B2 matching models with ANY
     same-order phase edge (`∃ u v, H u v ≠ 0 ∧ u.1 = v.1`), ZERO `PureChoiA` or exit hypotheses!
   - **UNCONDITIONAL CLOSURE #3 (`quantum_strict_b2_r3_eq_tilted_commute_T_Zout_not_gie`):**
     Closes 100% of ALL arbitrary-`|B|` strict-B2 models with `Commute ctx.T (outputOrderSign Prod.fst)`.

3. **Section 3 — UNCONDITIONAL CLOSURE #4: Arbitrary-`|B|`, Arbitrary-`edgeCount ≥ 1`
   Component-Permuting Terminal `T` Exclusion (ZERO `PureChoiA` on ANY Letter!):**
   - `false_of_strict_b2_component_permuting_T` &
     `quantum_strict_b2_r3_eq_tilted_component_permuting_T_not_gie`:
     If `ctx.T` permutes matching components (`∀ c, ∃ c', ctx.T * wholeCompProj (compSet c) * ctx.Tᴴ =
     wholeCompProj (compSet c')`), then `terminalPop_orderZero_sum_offDiag_zero` forbids any 2-vertex
     component from mapping to a cross-order 2-vertex component, finite Pigeonhole forces EVERY
     2-vertex component to be same-order, and `orderProj 0 = ∑_{c ⊆ order 0} ∑_{k ∈ π c} D_k(T)`
     closes `False` immediately via `false_of_orderProj0_in_terminalPopSpan`!

4. **Section 4 — Non-Product-Ray `f`-Opposite `Tᴴ D T` Mixed-Word Capture & Unified Consumer:**
   - `eq_tilted_f_opposite_conj_clock_captures_Z_offPhase`: removes Module #152's exact product-ray
     bus transport hypothesis whenever `reachedOrderReflection ctx * (ω ⊗ 1) = (s • ω) ⊗ diag(f)`
     (`s = ±1`) and `T` commutes with the clock's matter unitaries `(LA c ⊗ LB c) ⊗ 1`: for EVERY
     pair `(i, j)` with `f i = -f j` (including same-order pairs!), `V = Tᴴ * D * T ∈ ctx.G`
     captures `pauliZ ⊗ₖ Matrix.single j i 1 ∈ MixedWordAliceSpan ctx` whenever
     `(LA 0)ᴴ * pauliZ * LA 1 ∉ ℂ • pauliZ`!
   - `quantum_strict_b2_r3_eq_tilted_orderProj_or_mixedWord_not_gie`: unified return combining the
     unconditional `orderProj 0` closures with Module #152 and `quantum_strict_b2_r3_eq_tilted_pureChoiA_not_gie`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2
open HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqMatchCloseAll HeadlineShadowGQuantumB2R3EqMatchComplete
open HeadlineShadowGQuantumB2R3EqMatchFinal HeadlineShadowGQuantumB2R3EqMatchFinish
open HeadlineShadowGQuantumB2R3EqTiltedCloseAll
open HeadlineShadowGQuantumB2R3EqTiltedEdgeGram
open HeadlineShadowGQuantumB2R3EqTiltedSignedOrbit
open HeadlineShadowGQuantumB2R3EqTiltedNonPureClose
open HeadlineShadowGQuantumB2R3EqTiltedPacketGram
open HeadlineShadowGQuantumB2R3EqTiltedMixedWordCapture
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private terminal_population_contrast from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private small_component_vertices from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private pauliZ_eq_sliceA_add_conj sliceA_r3_conj_unitary sliceA_eq_partialTraceB_kron from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedMixedWordCapture

private abbrev Bus (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (M : Type) := CMatrix (Whole M) (Whole M)

/-- Whole-system projector `(1 : Matter) ⊗ₖ mediatorSupportProj S` onto a bus vertex subset `S`. -/
def wholeCompProj {B : Type} [Fintype B] [DecidableEq B] (S : Finset (Bus B)) : Gate (Bus B) :=
  (1 : Matter) ⊗ₖ mediatorSupportProj S

private lemma qubit_eq_zero_or_one (c : Qubit) : c = 0 ∨ c = 1 := by
  fin_cases c <;> simp

/-! ## Section 1: Literal Model Extraction Exposing Both `wordLetters` AND `temporalLetters` -/

section TemporalWordExtraction

/-- Extended literal `.quantum` model extractor exposing `m.core.order = .shared rest e`,
both `wordLetters` (`w_T = m.core.word.map mkLetter`) and `temporalLetters`
(`w_D = m.temporalWord.map mkLetter`), singleton membership of EVERY letter of BOTH lists in
`ctx.G`, `localCircuit wordLetters = ctx.T`, and
`localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB` — WITHOUT assuming canonical
clock arms `D_A, D_B` lie in `ctx.G`. -/
theorem quantum_model_to_context_with_temporal_letters (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum) :
    ∃ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∃ (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e ∧
        ctx.ω = m.point.matter ∧
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) ∧
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) ∧
        localCircuit wordLetters = ctx.T ∧
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB ∧
        ctx.T = reindexedCircuit m e m.core.word ∧
        partialTraceRight
          (ctx.T *
            (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) *
            ctx.Tᴴ) =
          (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix := by
  have hData := headline_shadowG_data kappa m hB hG
  obtain ⟨rest, e, hOrder, hTempCirc⟩ := hData.shared_word
  have hrest : 0 < rest := shared_rest_pos m e
  haveI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  have htempKnown : temporalKnown (OriginalDisjointControl.row kappa) := by
    change (Tri.pos : Tri) ≠ .unknown; decide
  have hZych : ZychPrimitiveLaw m.temporal := (hB.2.1.2.2.2.1 htempKnown).1
  have hTO : temporalCompatible .pos m := hB.2.2.2.2.1
  have hMatterSel : selected m.domain.matter m.point.matter := hB.1.2.1.1
  have hTargetSel : selected m.domain.target ⟨m.point.target, m.point.target_normalized⟩ :=
    hB.1.2.1.2.1
  have hLA_unit : ∀ c, (localBranchA m.temporal c)ᴴ * localBranchA m.temporal c = 1 ∧
      localBranchA m.temporal c * (localBranchA m.temporal c)ᴴ = 1 := by
    intro c
    fin_cases c
    · change (m.temporal.b1.matrix * m.temporal.a1.matrix)ᴴ *
          (m.temporal.b1.matrix * m.temporal.a1.matrix) = 1 ∧ _
      have h1 : (m.temporal.b1.matrix * m.temporal.a1.matrix)ᴴ *
          (m.temporal.b1.matrix * m.temporal.a1.matrix) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc m.temporal.b1.matrixᴴ,
          show m.temporal.b1.matrixᴴ * m.temporal.b1.matrix = 1 from m.temporal.b1.legal,
          Matrix.one_mul,
          show m.temporal.a1.matrixᴴ * m.temporal.a1.matrix = 1 from m.temporal.a1.legal]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
    · change (m.temporal.a1.matrix * m.temporal.b1.matrix)ᴴ *
          (m.temporal.a1.matrix * m.temporal.b1.matrix) = 1 ∧ _
      have h1 : (m.temporal.a1.matrix * m.temporal.b1.matrix)ᴴ *
          (m.temporal.a1.matrix * m.temporal.b1.matrix) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc m.temporal.a1.matrixᴴ,
          show m.temporal.a1.matrixᴴ * m.temporal.a1.matrix = 1 from m.temporal.a1.legal,
          Matrix.one_mul,
          show m.temporal.b1.matrixᴴ * m.temporal.b1.matrix = 1 from m.temporal.b1.legal]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
  have hLB_unit : ∀ c, (localBranchB m.temporal c)ᴴ * localBranchB m.temporal c = 1 ∧
      localBranchB m.temporal c * (localBranchB m.temporal c)ᴴ = 1 := by
    intro c
    fin_cases c
    · change (m.temporal.b2.matrix * m.temporal.a2.matrix)ᴴ *
          (m.temporal.b2.matrix * m.temporal.a2.matrix) = 1 ∧ _
      have h1 : (m.temporal.b2.matrix * m.temporal.a2.matrix)ᴴ *
          (m.temporal.b2.matrix * m.temporal.a2.matrix) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc m.temporal.b2.matrixᴴ,
          show m.temporal.b2.matrixᴴ * m.temporal.b2.matrix = 1 from m.temporal.b2.legal,
          Matrix.one_mul,
          show m.temporal.a2.matrixᴴ * m.temporal.a2.matrix = 1 from m.temporal.a2.legal]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
    · change (m.temporal.a2.matrix * m.temporal.b2.matrix)ᴴ *
          (m.temporal.a2.matrix * m.temporal.b2.matrix) = 1 ∧ _
      have h1 : (m.temporal.a2.matrix * m.temporal.b2.matrix)ᴴ *
          (m.temporal.a2.matrix * m.temporal.b2.matrix) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc m.temporal.a2.matrixᴴ,
          show m.temporal.a2.matrixᴴ * m.temporal.a2.matrix = 1 from m.temporal.a2.legal,
          Matrix.one_mul,
          show m.temporal.b2.matrixᴴ * m.temporal.b2.matrix = 1 from m.temporal.b2.legal]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
  have hD_eq : reindexedCircuit m e m.temporalWord =
      sharedTemporalOp (B := Fin rest) (localBranchA m.temporal) (localBranchB m.temporal) := by
    ext ⟨⟨a1, b1⟩, ⟨c1, s1⟩⟩ ⟨⟨a2, b2⟩, ⟨c2, s2⟩⟩
    simp only [reindexedCircuit, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Prod.map_apply, hTempCirc, sharedLayout, Equiv.trans_apply, Equiv.prodAssoc_symm_apply,
      Equiv.prodComm_apply, Equiv.apply_symm_apply, Prod.swap_prod_mk, Matrix.kroneckerMap_apply,
      hZych.1, ControlledSchur.controlled, Matrix.one_apply, sharedTemporalOp, Matrix.sum_apply,
      orderProj, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single c1]
    · by_cases hc : c1 = c2 <;> by_cases hs : s1 = s2
      · subst hc; subst hs
        simp [orderBranch_eq_kronecker, Matrix.kroneckerMap_apply]
      · subst hc; simp [hs]
      · simp [hc]
      · simp [hc]
    · intro c _ hcc1
      by_cases h1 : (c1, s1) = (c2, s2)
      · simp [Ne.symm hcc1]
      · simp [h1]
    · intro h; exact (h (Finset.mem_univ c1)).elim
  let ctx : QuantumContext (Fin rest) :=
    { ω := m.point.matter
      hSep := hData.matter_separable
      LA := localBranchA m.temporal
      LB := localBranchB m.temporal
      hLA_unit := hLA_unit
      hLB_unit := hLB_unit
      hLA_sim := ⟨m.temporal.a1.matrix, m.temporal.a1.legal, mul_eq_one_comm.mp m.temporal.a1.legal,
        by
          change m.temporal.a1.matrix * m.temporal.b1.matrix =
            m.temporal.a1.matrix * (m.temporal.b1.matrix * m.temporal.a1.matrix) *
              m.temporal.a1.matrixᴴ
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.mp m.temporal.a1.legal,
            Matrix.mul_one]⟩
      hLB_sim := ⟨m.temporal.a2.matrix, m.temporal.a2.legal, mul_eq_one_comm.mp m.temporal.a2.legal,
        by
          change m.temporal.a2.matrix * m.temporal.b2.matrix =
            m.temporal.a2.matrix * (m.temporal.b2.matrix * m.temporal.a2.matrix) *
              m.temporal.a2.matrixᴴ
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.mp m.temporal.a2.legal,
            Matrix.mul_one]⟩
      hTO_not_prop := toPlus_branches_not_proportional m hTO hZych hData.matter_separable
      hTO_not_same_ray_A := fun u τ hτ hω hSame =>
        toPlus_not_same_ray_A m hTO hZych u τ hτ hω hSame
      hTO_not_same_ray_B := fun σ v hσ hω hSame =>
        toPlus_not_same_ray_B m hTO hZych σ v hσ hω hSame
      G := Set.range (signedCircuit m e)
      hG_unit := by rintro _ ⟨s, rfl⟩; exact signedCircuit_unitary m e s
      hG_one := ⟨[], rfl⟩
      hG_mul := by
        rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩
        exact ⟨s₂ ++ s₁, signedCircuit_append m e s₂ s₁⟩
      hG_adj := by
        rintro _ ⟨s, rfl⟩
        exact ⟨s.reverse.map fun p => (p.1, !p.2), signedCircuit_inv m e s⟩
      hD_mem := ⟨m.temporalWord.map fun c => (c, true), by
        rw [signedCircuit_all_true, hD_eq]⟩
      T := reindexedCircuit m e m.core.word
      hT_mem := ⟨m.core.word.map fun c => (c, true), by rw [signedCircuit_all_true]⟩
      hAnn := by
        rintro _ ⟨s, rfl⟩ X hX
        exact quantum_signed_word_annihilation m e hData.direct_none hBg hData.mediator_free
          hOrder hMatterSel hTargetSel hData.dynamics_through_G s X hX }
  let mkLetter : Fin m.core.primitiveCount → LocalLetter (Fin rest) := fun c =>
    let U := (m.core.alphabet.operation c).submatrix
      (Equiv.prodCongr (Equiv.refl Qubit) e.symm)
      (Equiv.prodCongr (Equiv.refl Qubit) e.symm)
    match m.core.alphabet.lab c with
    | .a => .siteA U
    | .b => .siteB U
  have hmkLetter : ∀ c : Fin m.core.primitiveCount,
      (mkLetter c).toMatrix = reindexedCircuit m e [c] := by
    intro c
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    dsimp only [mkLetter]
    simp only [reindexedCircuit, ProcessEmbedding.circuit, Matrix.one_mul,
      ProcessEmbedding.globalOperation]
    cases m.core.alphabet.lab c <;>
      simp [LocalLetter.toMatrix, localLiftA, localLiftB, agLayout, bgLayout,
        Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hCirc_any : ∀ w : List (Fin m.core.primitiveCount),
      localCircuit (w.map mkLetter) = reindexedCircuit m e w := by
    intro w
    induction w with
    | nil => simp only [List.map_nil, localCircuit, reindexedCircuit_nil]
    | cons c u ih =>
      simp only [List.map_cons, localCircuit, ih, hmkLetter c]
      have hsplit : c :: u = [c] ++ u := rfl
      rw [hsplit, reindexedCircuit_append]
  have hMem_any : ∀ (w : List (Fin m.core.primitiveCount)) (l : LocalLetter (Fin rest)),
      l ∈ w.map mkLetter → l.toMatrix ∈ ctx.G := by
    intro w l hl
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hl
    rw [hmkLetter c]
    exact ⟨[(c, true)], by simp [signedCircuit]⟩
  refine ⟨rest, hrest, e, ctx, m.core.word.map mkLetter, m.temporalWord.map mkLetter,
    hOrder, rfl, hMem_any m.core.word, hMem_any m.temporalWord,
    hCirc_any m.core.word, (hCirc_any m.temporalWord).trans hD_eq, rfl, ?_⟩
  change partialTraceRight _ = partialTraceRight ((FrozenCarrier.nativeOutput m.core m.point).matrix)
  unfold FrozenCarrier.nativeOutput FrozenCarrier.directInput
  rw [hData.direct_none]
  let E_eq : Whole (Bus (Fin rest)) ≃ Whole (Fin m.core.mediatorSize) :=
    Equiv.prodCongr (Equiv.refl Path) e.symm
  have hMat : reindexedCircuit m e m.core.word *
      (m.point.matter.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) *
      (reindexedCircuit m e m.core.word)ᴴ =
      (ProcessEmbedding.circuit m.core.alphabet m.core.word *
        (m.point.matter.matrix ⊗ₖ m.point.mediator.matrix) *
        (ProcessEmbedding.circuit m.core.alphabet m.core.word)ᴴ).submatrix E_eq E_eq := by
    have hKr : m.point.matter.matrix ⊗ₖ (m.point.mediator.reindex e).matrix =
        (m.point.matter.matrix ⊗ₖ m.point.mediator.matrix).submatrix E_eq E_eq := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      simp [Density.reindex, E_eq, Matrix.submatrix_apply]
    rw [hKr]
    change (ProcessEmbedding.circuit m.core.alphabet m.core.word).submatrix E_eq E_eq *
        (m.point.matter.matrix ⊗ₖ m.point.mediator.matrix).submatrix E_eq E_eq *
        ((ProcessEmbedding.circuit m.core.alphabet m.core.word).submatrix E_eq E_eq)ᴴ = _
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rw [hMat]
  ext a1 a2
  simp only [partialTraceRight, Matrix.submatrix_apply, E_eq,
    Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
  exact Equiv.sum_comp e.symm (fun m' =>
    (ProcessEmbedding.circuit m.core.alphabet m.core.word *
      (m.point.matter.matrix ⊗ₖ m.point.mediator.matrix) *
      (ProcessEmbedding.circuit m.core.alphabet m.core.word)ᴴ) (a1, m') (a2, m'))

end TemporalWordExtraction

/-! ## Section 2: Unconditional Reached-Comparison Contrast & `orderProj 0 ∈ terminalPopSpan` Closures -/

section ReachedComparisonOrderProj

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- The sum of all compressed terminal population effects equals the identity `1` on `Bus B`. -/
theorem sum_compressedEffect_eq_one (ctx : QuantumContext B) :
    (∑ k : Bus B, compressedEffect ctx.ω.matrix ctx.T k) = (1 : CMatrix (Bus B) (Bus B)) := by
  have hSumProj : (∑ k : Bus B, ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ))) =
      (1 : Gate (Bus B)) := by
    ext ⟨p1, i1⟩ ⟨p2, i2⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply,
      Prod.mk.injEq]
    by_cases hi : i1 = i2
    · subst hi
      rw [Finset.sum_eq_single i1]
      · by_cases hp : p1 = p2 <;> simp [hp]
      · intro k _ hki; simp [hki]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · simp only [hi, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : ¬ (k = i1 ∧ k = i2) := fun ⟨a, b⟩ => hi (a.symm.trans b)
      simp [hne]
  ext i j
  simp only [Matrix.sum_apply, compressedEffect]
  rw [Finset.sum_comm]
  have hSwap :
      (∑ p : Path, ∑ k : Bus B, ∑ q : Path,
        ctx.ω.matrix p q *
          (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * ctx.T) (q, i) (p, j)) =
      ∑ p : Path, ∑ q : Path,
        ctx.ω.matrix p q *
          (ctx.Tᴴ * (∑ k : Bus B, ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ))) * ctx.T)
            (q, i) (p, j) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.mul_sum, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.sum_apply]
  rw [hSwap, hSumProj, Matrix.mul_one, (ctx.hG_unit ctx.T ctx.hT_mem).1]
  have hDiag : ∀ p : Path,
      (∑ q : Path, ctx.ω.matrix p q * (1 : Gate (Bus B)) (q, i) (p, j)) =
        ctx.ω.matrix p p * (1 : CMatrix (Bus B) (Bus B)) i j := by
    intro p
    rw [Finset.sum_eq_single p]
    · simp only [Matrix.one_apply, Prod.mk.injEq, true_and]
    · intro q _ hqp
      simp [hqp]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hDiag, ← Finset.sum_mul]
  have hTr : (∑ p : Path, ctx.ω.matrix p p) = 1 := ctx.ω.trace_one
  rw [hTr, one_mul]

/-- **Exact Alternating Population Contrast:**
Under the literal weighted reached comparison
`reachedOrderReflection ctx * (ω ⊗ 1) = A ⊗ Matrix.diagonal f`,
`∑ k, (if k.1 = 0 then 1 else -1) • compressedEffect ω T k = A.trace • Matrix.diagonal f`. -/
theorem terminalPop_orderSign_eq_weighted_diag_f (ctx : QuantumContext B)
    (A : Matter) (f : Bus B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f) :
    (∑ k : Bus B, (if k.1 = 0 then (1 : ℂ) else -1) • compressedEffect ctx.ω.matrix ctx.T k) =
      A.trace • Matrix.diagonal f := by
  ext i j
  have h := terminal_population_contrast ctx A f hCompare (Matrix.single j i (1 : ℂ))
  have hTrD (k : Bus B) :
      (compressedEffect ctx.ω.matrix ctx.T k * Matrix.single j i (1 : ℂ)).trace =
        compressedEffect ctx.ω.matrix ctx.T k i j := by
    simp only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one]
  have hTrF : (Matrix.diagonal f * Matrix.single j i (1 : ℂ)).trace = Matrix.diagonal f i j := by
    simp only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one]
  simp_rw [hTrD, hTrF] at h
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h

/-- **Unconditional Off-Diagonal Cancellation on Order-0 & Order-1 Output Sums:**
For EVERY `i ≠ j` in `Bus B` (arbitrary `T`, arbitrary `ω`, ZERO `PureChoiA` assumption!):
- `∑ k : Bus B, (if k.1 = 0 then D_k(T) i j else 0) = 0`, and
- `∑ k : Bus B, (if k.1 = 1 then D_k(T) i j else 0) = 0`. -/
theorem terminalPop_orderZero_sum_offDiag_zero (ctx : QuantumContext B)
    (A : Matter) (f : Bus B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    {i j : Bus B} (hij : i ≠ j) :
    (∑ k : Bus B, if k.1 = 0 then compressedEffect ctx.ω.matrix ctx.T k i j else 0) = 0 := by
  have h1 := congrFun (congrFun (sum_compressedEffect_eq_one ctx) i) j
  have h2 := congrFun (congrFun (terminalPop_orderSign_eq_weighted_diag_f ctx A f hCompare) i) j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hij,
    Matrix.diagonal_apply_ne f hij, mul_zero] at h1 h2
  have hAdd :
      (∑ k : Bus B, (1 + (if k.1 = 0 then (1 : ℂ) else -1)) *
        compressedEffect ctx.ω.matrix ctx.T k i j) = 0 := by
    have hEq :
        (∑ k : Bus B, (1 + (if k.1 = 0 then (1 : ℂ) else -1)) *
          compressedEffect ctx.ω.matrix ctx.T k i j) =
        (∑ k : Bus B, compressedEffect ctx.ω.matrix ctx.T k i j) +
        (∑ k : Bus B, (if k.1 = 0 then (1 : ℂ) else -1) *
          compressedEffect ctx.ω.matrix ctx.T k i j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hEq, h1, h2, add_zero]
  have hTwo :
      (∑ k : Bus B, (1 + (if k.1 = 0 then (1 : ℂ) else -1)) *
        compressedEffect ctx.ω.matrix ctx.T k i j) =
      (2 : ℂ) * ∑ k : Bus B, if k.1 = 0 then compressedEffect ctx.ω.matrix ctx.T k i j else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.1 = 0
    · simp only [hk, ↓reduceIte]; ring
    · simp only [hk, ↓reduceIte]; ring
  rw [hTwo] at hAdd
  exact (mul_eq_zero.mp hAdd).resolve_left (by norm_num)

/-- Exact `k.1 = 1` counterpart of `terminalPop_orderZero_sum_offDiag_zero`. -/
theorem terminalPop_orderOne_sum_offDiag_zero (ctx : QuantumContext B)
    (A : Matter) (f : Bus B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    {i j : Bus B} (hij : i ≠ j) :
    (∑ k : Bus B, if k.1 = 1 then compressedEffect ctx.ω.matrix ctx.T k i j else 0) = 0 := by
  have h1 := congrFun (congrFun (sum_compressedEffect_eq_one ctx) i) j
  have h0 := terminalPop_orderZero_sum_offDiag_zero ctx A f hCompare hij
  simp only [Matrix.sum_apply, Matrix.one_apply_ne hij] at h1
  have hSplit :
      (∑ k : Bus B, compressedEffect ctx.ω.matrix ctx.T k i j) =
        (∑ k : Bus B, if k.1 = 0 then compressedEffect ctx.ω.matrix ctx.T k i j else 0) +
        (∑ k : Bus B, if k.1 = 1 then compressedEffect ctx.ω.matrix ctx.T k i j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases k with ⟨c, b⟩
    rcases qubit_eq_zero_or_one c with rfl | rfl <;> simp
  rw [hSplit, h0, zero_add] at h1
  exact h1

/-- In any strict-B2 context (`H` zero-diagonal, `H ≠ 0`, `hKer`), the weighted comparison bias
`A.trace` is nonzero (otherwise `ctx_zero_weighted_comparison_bias_isDiagonalB1` forces B1). -/
theorem strict_b2_weighted_comparison_trace_ne_zero (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (A : Matter) (f : Bus B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f) :
    A.trace ≠ 0 := by
  intro hZero
  have hB1 := ctx_zero_weighted_comparison_bias_isDiagonalB1 ctx A f hCompare hZero
  obtain ⟨k, i, j, hij, he⟩ := r3_terminal_has_nondiagonal_population ctx H hDiag hNe hKer
  exact he ((isDiagonalB1_iff_effects_diag ctx).mp hB1 k i j hij)

/-- **UNCONDITIONAL CONSTANT-BUS-SIGN CONTRADICTION (`orderProj 0 ∈ terminalPopSpan`):**
In ANY strict-B2 `QuantumContext B` (arbitrary finite nonempty `B`, faithful OR singular `ω`,
ZERO `PureChoiA` or slice assumptions!), if the reached comparison sign `f` has constant order-0
value across the bus (`∀ b₁ b₂ : B, f (0, b₁) = f (0, b₂)`), then `orderProj 0 ∈ span_ℂ{D_k(T)}`,
yielding `False` via `false_of_orderProj0_in_terminalPopSpan`! -/
theorem false_of_strict_b2_constant_bus_sign (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (A : Matter) (f : Bus B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hConst : ∀ b₁ b₂ : B, f (0, b₁) = f (0, b₂))
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f) :
    False := by
  let b₀ : B := Classical.choice inferInstance
  let s : ℂ := f (0, b₀)
  have hs_sq : s * s = 1 := by
    rcases hf (0, b₀) with h1 | h1 <;> simp [s, h1]
  have hTrNe : A.trace ≠ 0 :=
    strict_b2_weighted_comparison_trace_ne_zero ctx H hDiag hNe hKer A f hCompare
  have hDiagF : Matrix.diagonal f = s • ((2 : ℂ) • orderProj (B := B) 0 - 1) := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      orderProj, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rcases i with ⟨c, b⟩
      rcases qubit_eq_zero_or_one c with rfl | rfl
      · simp only [↓reduceIte]
        rw [hConst b b₀]
        ring
      · simp only [↓reduceIte, Fin.isValue, one_ne_zero, mul_zero, zero_sub, mul_neg, mul_one]
        have ho := hOpp b
        have hc := hConst b b₀
        change f (1, b) = -f (0, b₀)
        rw [← hc, ho]
        ring
    · simp [hij]
  let α : Bus B → ℂ := fun k =>
    (1 / 2 : ℂ) + (s / (2 * A.trace)) * (if k.1 = 0 then (1 : ℂ) else -1)
  have hSpan : orderProj (B := B) 0 = ∑ k : Bus B, α k • compressedEffect ctx.ω.matrix ctx.T k := by
    have hSum1 := sum_compressedEffect_eq_one ctx
    have hSum2 := terminalPop_orderSign_eq_weighted_diag_f ctx A f hCompare
    rw [hDiagF] at hSum2
    have hRHS :
        (∑ k : Bus B, α k • compressedEffect ctx.ω.matrix ctx.T k) =
          (1 / 2 : ℂ) • (1 : CMatrix (Bus B) (Bus B)) +
          (s / (2 * A.trace)) • (A.trace • (s • ((2 : ℂ) • orderProj (B := B) 0 - 1))) := by
      have hSplit :
          (∑ k : Bus B, α k • compressedEffect ctx.ω.matrix ctx.T k) =
            (1 / 2 : ℂ) • (∑ k : Bus B, compressedEffect ctx.ω.matrix ctx.T k) +
            (s / (2 * A.trace)) •
              (∑ k : Bus B, (if k.1 = 0 then (1 : ℂ) else -1) •
                compressedEffect ctx.ω.matrix ctx.T k) := by
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [α, add_smul, mul_smul]
      rw [hSplit, hSum1, hSum2]
    rw [hRHS]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hCoeff : (s / (2 * A.trace)) * (A.trace * s) = (1 / 2 : ℂ) := by
      field_simp [hTrNe]
      linear_combination hs_sq
    calc
      orderProj (B := B) 0 i j
          = (1 / 2 : ℂ) * (1 : CMatrix (Bus B) (Bus B)) i j +
              (1 / 2 : ℂ) * (2 * orderProj (B := B) 0 i j - (1 : CMatrix (Bus B) (Bus B)) i j) := by
            ring
      _ = (1 / 2 : ℂ) * (1 : CMatrix (Bus B) (Bus B)) i j +
            ((s / (2 * A.trace)) * (A.trace * s)) *
              (2 * orderProj (B := B) 0 i j - (1 : CMatrix (Bus B) (Bus B)) i j) := by
            rw [hCoeff]
      _ = _ := by ring
  exact false_of_orderProj0_in_terminalPopSpan ctx H hDiag hNe hKer α hSpan

/-- **Unconditional No-Same-Bus-Phase-Edge Law:**
In any strict-B2 `QuantumContext B` with reached comparison `(K, f)`, NO phase edge of `H` can
connect `(0, b)` and `(1, b)` for the same bus index `b : B`. -/
theorem strict_b2_no_same_bus_phase_edge (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Bus B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hWeighted : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (b : B) :
    H (0, b) (1, b) = 0 := by
  by_contra hne
  have hConj := reachedOrderReflection_conjugates_preparation ctx K f hf hK hComm hSq hWeighted
  have hEq := strict_phase_reached_sign_constant_on_edges ctx H hKer f hf hConj (0, b) (1, b) hne
  have ho := hOpp b
  rw [hEq] at ho
  rcases hf (1, b) with h1 | h1 <;> rw [h1] at ho <;> norm_num at ho

/-- **UNCONDITIONAL CLOSURE #1 (`|B| = 1`, ALL Strict-B2 Models — ZERO `PureChoiA` / Slice Hypotheses!):**
Any literal `.quantum` strict-B2 model on `|B| = 1` (`m.core.order = .shared 1 e`) is impossible
(`False`), hence satisfies `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`! -/
theorem quantum_strict_b2_r3_bus_one_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBusOne : ∀ (rest : ℕ) (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)),
      m.core.order = .shared rest e → rest = 1)
    (hStrictB2 : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ (H : CMatrix (Bus (Fin rest)) (Bus (Fin rest))),
          (∀ i, H i i = 0) ∧ H ≠ 0 ∧
          (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
            (∀ i, X i i = 0) ∧ (H * X).trace = 0)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, _, _, hLayout, hω, _, _, _, _, hCirc, _⟩ :=
    quantum_model_to_context_with_temporal_letters kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨H, hDiag, hNe, hKer⟩ := hStrictB2 rest hrest e ctx hLayout hω hCirc
  obtain ⟨K, f, hf, hOpp, _, _, _, hWeighted⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
  have hOne : rest = 1 := hBusOne rest e hLayout
  have hConst : ∀ b₁ b₂ : Fin rest, f (0, b₁) = f (0, b₂) := by
    intro b₁ b₂
    have hEq : b₁ = b₂ := Fin.ext (by omega)
    rw [hEq]
  exact (false_of_strict_b2_constant_bus_sign ctx H hDiag hNe hKer
    (K * ctx.ω.matrix) f hf hOpp hConst hWeighted).elim

/-- **UNCONDITIONAL CLOSURE #2 (`|B| = 2` Same-Order Phase Edge — ZERO `PureChoiA` / Exit Hypotheses!):**
Any literal `.quantum` strict-B2 model on `|B| = 2` (`rest = 2`) whose phase matrix `H` has ANY
same-order edge (`∃ u v, H u v ≠ 0 ∧ u.1 = v.1`) forces `f (0, 0) = f (0, 1)` and hence
`orderProj 0 ∈ span_ℂ{D_k(T)}` ⇒ `False`! -/
theorem quantum_strict_b2_r3_eq_tilted_bus_two_same_order_edge_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        rest = 2 ∧
        ∃ h : EquatorialTiltedMatchingContext ctx,
          ∃ u v : Bus (Fin rest), h.H u v ≠ 0 ∧ u.1 = v.1) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, _, _, hLayout, hω, _, _, _, _, hCirc, _⟩ :=
    quantum_model_to_context_with_temporal_letters kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨hTwo, h, u, v, huv, hSame⟩ := hBranch rest hrest e ctx hLayout hω hCirc
  obtain ⟨K, f, hf, hOpp, hK, hComm, hSq, hWeighted⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
  have hConj := reachedOrderReflection_conjugates_preparation ctx K f hf hK hComm hSq hWeighted
  have hFuv : f u = f v :=
    strict_phase_reached_sign_constant_on_edges ctx h.H h.kernel f hf hConj u v huv
  have huv_ne : u ≠ v := fun eq => huv (eq ▸ h.diagonal_zero u)
  have hb_ne : u.2 ≠ v.2 := fun hb => huv_ne (Prod.ext hSame hb)
  have hF0_eq : f (0, u.2) = f (0, v.2) := by
    rcases u with ⟨uc, ub⟩
    rcases v with ⟨vc, vb⟩
    dsimp only at hSame hFuv
    subst hSame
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
      have h1 : b.val ≠ u.2.val := fun h => hNeither.1 (Fin.ext h)
      have h2 : b.val ≠ v.2.val := fun h => hNeither.2 (Fin.ext h)
      have h3 : u.2.val ≠ v.2.val := fun h => hb_ne (Fin.ext h)
      omega
    rcases hEither b₁ with rfl | rfl <;> rcases hEither b₂ with rfl | rfl
    · rfl
    · exact hF0_eq
    · exact hF0_eq.symm
    · rfl
  exact (false_of_strict_b2_constant_bus_sign ctx h.H h.diagonal_zero h.nonzero h.kernel
    (K * ctx.ω.matrix) f hf hOpp hConst hWeighted).elim

/-- **UNCONDITIONAL CLOSURE #3 (Order-Commuting `T` — ZERO `PureChoiA` / Exit Hypotheses!):**
In ANY strict-B2 `QuantumContext B` (arbitrary finite nonempty `B`, faithful OR singular `ω`),
if `Commute ctx.T (outputOrderSign Prod.fst)`, then `reachedOrderReflection ctx = outputOrderSign Prod.fst`,
so `orderProj 0 = ∑_{k.1 = 0} D_k(T) ∈ span_ℂ{D_k(T)}` ⇒ `False`! -/
theorem false_of_strict_b2_commute_T_Zout (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hComm : Commute ctx.T (outputOrderSign (Prod.fst : Bus B → Qubit))) :
    False := by
  let f : Bus B → ℂ := fun i => if i.1 = 0 then (1 : ℂ) else -1
  have hf : ∀ i, f i = 1 ∨ f i = -1 := fun i => by
    by_cases hi : i.1 = 0 <;> simp [f, hi]
  have hOpp : ∀ b : B, f (0, b) = -f (1, b) := fun b => by simp [f]
  have hConst : ∀ b₁ b₂ : B, f (0, b₁) = f (0, b₂) := fun b₁ b₂ => by simp [f]
  have hRefl : reachedOrderReflection ctx = (1 : Matter) ⊗ₖ Matrix.diagonal f := by
    unfold reachedOrderReflection
    rw [Matrix.mul_assoc, ← hComm.eq, ← Matrix.mul_assoc, (ctx.hG_unit ctx.T ctx.hT_mem).1,
      Matrix.one_mul]
    ext ⟨p1, i1⟩ ⟨p2, i2⟩
    simp only [outputOrderSign, Matrix.diagonal_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Prod.mk.injEq, f]
    by_cases hp : p1 = p2 <;> by_cases hi : i1 = i2 <;> simp [hp, hi]
  have hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      ctx.ω.matrix ⊗ₖ Matrix.diagonal f := by
    rw [hRefl, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  exact false_of_strict_b2_constant_bus_sign ctx H hDiag hNe hKer ctx.ω.matrix f hf hOpp
    hConst hCompare

/-- Model-level wrapper for Unconditional Closure #3 (`Commute ctx.T (outputOrderSign Prod.fst)`). -/
theorem quantum_strict_b2_r3_eq_tilted_commute_T_Zout_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ _h : EquatorialTiltedMatchingContext ctx,
          Commute ctx.T (outputOrderSign (Prod.fst : Bus (Fin rest) → Qubit))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, _, _, hLayout, hω, _, _, _, _, hCirc, _⟩ :=
    quantum_model_to_context_with_temporal_letters kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h, hComm⟩ := hBranch rest hrest e ctx hLayout hω hCirc
  exact (false_of_strict_b2_commute_T_Zout ctx h.H h.diagonal_zero h.nonzero h.kernel hComm).elim

end ReachedComparisonOrderProj

/-! ## Section 3: UNCONDITIONAL CLOSURE #4 — Arbitrary-`|B|`, Arbitrary-`edgeCount ≥ 1`
    Component-Permuting Terminal `T` Exclusion (ZERO `PureChoiA` Assumption!) -/

section ComponentPermutingNoGo

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
private theorem wholeCompProj_sum_single (S : Finset (Bus B)) :
    (∑ k ∈ S, ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ))) = wholeCompProj S := by
  ext ⟨p1, i1⟩ ⟨p2, i2⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply,
    wholeCompProj, mediatorSupportProj, Matrix.diagonal_apply]
  by_cases hi : i1 = i2
  · subst hi
    by_cases hS : i1 ∈ S
    · rw [Finset.sum_eq_single i1]
      · by_cases hp : p1 = p2 <;> simp [hp, hS]
      · intro k _ hki; simp [hki]
      · intro hm; exact (hm hS).elim
    · simp only [hS, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hne : k ≠ i1 := fun h => hS (h ▸ hk)
      simp [hne]
  · simp only [hi, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : ¬ (k = i1 ∧ k = i2) := fun ⟨a, b⟩ => hi (a.symm.trans b)
    simp [hne]

private theorem sum_compressedEffect_over_set_eq_proj (ctx : QuantumContext B)
    (S S' : Finset (Bus B))
    (hMap : ctx.T * wholeCompProj S * ctx.Tᴴ = wholeCompProj S') :
    (∑ k ∈ S', compressedEffect ctx.ω.matrix ctx.T k) = mediatorSupportProj S := by
  have hPull : ctx.Tᴴ * wholeCompProj S' * ctx.T = wholeCompProj S := by
    have hU := ctx.hG_unit ctx.T ctx.hT_mem
    calc
      ctx.Tᴴ * wholeCompProj S' * ctx.T
          = ctx.Tᴴ * (ctx.T * wholeCompProj S * ctx.Tᴴ) * ctx.T := by rw [← hMap]
      _ = (ctx.Tᴴ * ctx.T) * wholeCompProj S * (ctx.Tᴴ * ctx.T) := by simp only [Matrix.mul_assoc]
      _ = wholeCompProj S := by rw [hU.1, Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp only [Matrix.sum_apply, compressedEffect]
  rw [Finset.sum_comm]
  have hSwap :
      (∑ p : Path, ∑ k ∈ S', ∑ q : Path,
        ctx.ω.matrix p q *
          (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * ctx.T) (q, i) (p, j)) =
      ∑ p : Path, ∑ q : Path,
        ctx.ω.matrix p q *
          (ctx.Tᴴ * (∑ k ∈ S', ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ))) * ctx.T)
            (q, i) (p, j) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.mul_sum, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.sum_apply]
  rw [hSwap, wholeCompProj_sum_single S', hPull]
  have hDiag : ∀ p : Path,
      (∑ q : Path, ctx.ω.matrix p q * wholeCompProj S (q, i) (p, j)) =
        ctx.ω.matrix p p * mediatorSupportProj S i j := by
    intro p
    rw [Finset.sum_eq_single p]
    · simp [wholeCompProj, Matrix.kroneckerMap_apply]
    · intro q _ hqp
      simp [wholeCompProj, Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqp]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hDiag, ← Finset.sum_mul]
  have hTr : (∑ p : Path, ctx.ω.matrix p p) = 1 := ctx.ω.trace_one
  rw [hTr, one_mul]

private theorem compressedEffect_entry_zero_of_outside_mapped_set (ctx : QuantumContext B)
    (S S' : Finset (Bus B))
    (hMap : ctx.T * wholeCompProj S * ctx.Tᴴ = wholeCompProj S')
    {k i j : Bus B} (hk : k ∉ S') (hi : i ∈ S) (hj : j ∈ S) :
    compressedEffect ctx.ω.matrix ctx.T k i j = 0 := by
  have hU := ctx.hG_unit ctx.T ctx.hT_mem
  have hProjMul : wholeCompProj S' * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) = 0 := by
    ext ⟨p1, m1⟩ ⟨p2, m2⟩
    simp only [wholeCompProj, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.kroneckerMap_apply,
      Matrix.zero_apply]
    have hM : (mediatorSupportProj S' * Matrix.single k k (1 : ℂ)) m1 m2 = 0 := by
      simp only [mediatorSupportProj, Matrix.diagonal_mul, Matrix.single_apply]
      by_cases hm : k = m1 ∧ k = m2
      · rcases hm with ⟨rfl, rfl⟩
        simp [hk]
      · simp [hm]
    rw [hM, mul_zero]
  have hZeroMat : wholeCompProj S * (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * ctx.T) *
      wholeCompProj S = 0 := by
    have hL : wholeCompProj S * ctx.Tᴴ = ctx.Tᴴ * wholeCompProj S' := by
      calc
        wholeCompProj S * ctx.Tᴴ
            = (ctx.Tᴴ * ctx.T) * wholeCompProj S * ctx.Tᴴ := by
              rw [hU.1, Matrix.one_mul]
        _ = ctx.Tᴴ * (ctx.T * wholeCompProj S * ctx.Tᴴ) := by simp only [Matrix.mul_assoc]
        _ = ctx.Tᴴ * wholeCompProj S' := by rw [hMap]
    calc
      wholeCompProj S * (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * ctx.T) *
          wholeCompProj S
          = (wholeCompProj S * ctx.Tᴴ) * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) *
              ctx.T * wholeCompProj S := by simp only [Matrix.mul_assoc]
      _ = ctx.Tᴴ * (wholeCompProj S' * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ))) *
            ctx.T * wholeCompProj S := by rw [hL]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hProjMul, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  have hEntry (q p : Path) :
      (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * ctx.T) (q, i) (p, j) = 0 := by
    have h0 := congrFun (congrFun hZeroMat (q, i)) (p, j)
    have hLHS :
        (wholeCompProj S * (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * ctx.T) *
          wholeCompProj S) (q, i) (p, j) =
        (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * ctx.T) (q, i) (p, j) := by
      have hW_entry (x y : Whole (Bus B)) :
          wholeCompProj S x y = if x = y then (if x.2 ∈ S then (1 : ℂ) else 0) else 0 := by
        rcases x with ⟨px, mx⟩; rcases y with ⟨py, my⟩
        simp only [wholeCompProj, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Matrix.diagonal_apply, Prod.mk.injEq]
        by_cases hp : px = py <;> by_cases hm : mx = my <;> simp [hp, hm]
      rw [Matrix.mul_apply, Finset.sum_eq_single (p, j)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (q, i)]
        · rw [hW_entry, hW_entry]; simp [hi, hj]
        · intro x _ hx; rw [hW_entry, if_neg (Ne.symm hx), zero_mul]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro x _ hx; rw [hW_entry, if_neg hx, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hLHS, Matrix.zero_apply] at h0
    exact h0
  simp only [compressedEffect]
  exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by rw [hEntry q p, mul_zero]

omit [Nonempty B] in
private theorem wholeCompProj_trace (S : Finset (Bus B)) :
    (wholeCompProj S).trace = ((4 * S.card : ℕ) : ℂ) := by
  rw [wholeCompProj, Matrix.trace_kronecker]
  have h1 : (1 : Matter).trace = (4 : ℂ) := by
    simp only [Matrix.trace_one, Fintype.card_prod, Fintype.card_fin]
    norm_num
  have h2 : (mediatorSupportProj S).trace = (S.card : ℂ) := by
    simp only [mediatorSupportProj, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq,
      Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [h1, h2]
  push_cast
  ring

omit [Nonempty B] in
private theorem compSet_eq_of_wholeCompProj_eq {H : CMatrix (Bus B) (Bus B)} {hH : H.IsHermitian}
    {c₁ c₂ : GraphComp H hH}
    (hEq : wholeCompProj (compSet H hH c₁) = wholeCompProj (compSet H hH c₂)) :
    c₁ = c₂ := by
  obtain ⟨x, hx⟩ : ∃ x : Bus B, x ∈ compSet H hH c₁ := by
    refine Quotient.inductionOn c₁ fun v => ⟨v, ?_⟩
    simp [compSet, compOf]
  have hEnt := congrFun (congrFun hEq ((0, 0), x)) ((0, 0), x)
  simp only [wholeCompProj, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
    Matrix.diagonal_apply_eq, one_mul, hx, ↓reduceIte] at hEnt
  have hx2 : x ∈ compSet H hH c₂ := by
    by_contra hnot
    simp [hnot] at hEnt
  have hc1 : compOf H hH x = c₁ := (Finset.mem_filter.mp hx).2
  have hc2 : compOf H hH x = c₂ := (Finset.mem_filter.mp hx2).2
  exact hc1.symm.trans hc2

private theorem strict_b2_all_effects_diag_of_edge_zero (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {u v : Bus B} (huv : H u v ≠ 0)
    (hZero : ∀ k : Bus B, compressedEffect ctx.ω.matrix ctx.T k u v = 0) :
    ∀ (k a b : Bus B), a ≠ b → compressedEffect ctx.ω.matrix ctx.T k a b = 0 := by
  intro k a b hab
  let X : CMatrix (Bus B) (Bus B) :=
    H u v • Matrix.single b a (1 : ℂ) - H a b • Matrix.single v u (1 : ℂ)
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    apply (hKer X).mpr
    refine ⟨fun i => ?_, ?_⟩
    · have hne1 : ¬ (b = i ∧ a = i) := fun ⟨h1, h2⟩ => hab (h2.trans h1.symm)
      have huv_ne : u ≠ v := fun eq => huv (eq ▸ hDiag u)
      have hne2 : ¬ (v = i ∧ u = i) := fun ⟨h1, h2⟩ => huv_ne (h2.trans h1.symm)
      simp [X, hne1, hne2]
    · simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_mul_single, one_smul, MulOpposite.op_one, smul_eq_mul]
      ring
  have hAnn := hX.1 k
  simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_mul_single, one_smul, MulOpposite.op_one, smul_eq_mul, hZero k, mul_zero,
    sub_zero] at hAnn
  exact (mul_eq_zero.mp hAnn).resolve_left huv

/-- **UNCONDITIONAL CLOSURE #4 (Core Context Level — Arbitrary `|B|`, Arbitrary `edgeCount ≥ 1`,
ZERO `PureChoiA` Assumption!):**
In ANY strict-B2 matching `QuantumContext B` (faithful OR singular `ω`), if the terminal unitary
`ctx.T` permutes the matching components of `H`
(`∀ c, ∃ c', ctx.T * wholeCompProj (compSet c) * ctx.Tᴴ = wholeCompProj (compSet c')`),
then `orderProj 0 ∈ span_ℂ{D_k(T)}`, yielding `False` via `false_of_orderProj0_in_terminalPopSpan`! -/
theorem false_of_strict_b2_component_permuting_T (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSmall : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (A : Matter) (f : Bus B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hPerm : ∀ c : GraphComp H hH, ∃ c' : GraphComp H hH,
      ctx.T * wholeCompProj (compSet H hH c) * ctx.Tᴴ =
        wholeCompProj (compSet H hH c')) :
    False := by
  choose π hπ using hPerm
  have hU := ctx.hG_unit ctx.T ctx.hT_mem
  have hπ_inj : Function.Injective π := by
    intro c₁ c₂ hEq
    have h1 := hπ c₁
    have h2 := hπ c₂
    rw [hEq] at h1
    have hConj : ctx.T * wholeCompProj (compSet H hH c₁) * ctx.Tᴴ =
        ctx.T * wholeCompProj (compSet H hH c₂) * ctx.Tᴴ := h1.trans h2.symm
    have hSame : wholeCompProj (compSet H hH c₁) = wholeCompProj (compSet H hH c₂) := by
      calc
        wholeCompProj (compSet H hH c₁)
            = ctx.Tᴴ * (ctx.T * wholeCompProj (compSet H hH c₁) * ctx.Tᴴ) * ctx.T := by
              simp only [← Matrix.mul_assoc, hU.1, Matrix.one_mul]
              rw [Matrix.mul_assoc, hU.1, Matrix.mul_one]
        _ = ctx.Tᴴ * (ctx.T * wholeCompProj (compSet H hH c₂) * ctx.Tᴴ) * ctx.T := by rw [hConj]
        _ = wholeCompProj (compSet H hH c₂) := by
              simp only [← Matrix.mul_assoc, hU.1, Matrix.one_mul]
              rw [Matrix.mul_assoc, hU.1, Matrix.mul_one]
    exact compSet_eq_of_wholeCompProj_eq hSame
  have hπ_card : ∀ c : GraphComp H hH, (compSet H hH (π c)).card = (compSet H hH c).card := by
    intro c
    have hTr : (wholeCompProj (compSet H hH (π c))).trace =
        (wholeCompProj (compSet H hH c)).trace := by
      rw [← hπ c, Matrix.trace_mul_cycle, hU.1, Matrix.one_mul]
    rw [wholeCompProj_trace, wholeCompProj_trace] at hTr
    have hNat : 4 * (compSet H hH (π c)).card = 4 * (compSet H hH c).card := by
      exact_mod_cast hTr
    omega
  -- Step 1: Every 2-vertex component `c` MUST map to a same-order 2-vertex component `π c`!
  have hImgSameOrder : ∀ c : GraphComp H hH, (compSet H hH c).card = 2 →
      ∀ x ∈ compSet H hH (π c), ∀ y ∈ compSet H hH (π c), x.1 = y.1 := by
    intro c hc2 x hx y hy
    by_contra hDiff
    -- Extract vertices `{u, v}` of `c` with `H u v ≠ 0`
    rcases small_component_vertices H hH c (hSmall c) with ⟨a, ha⟩ | ⟨u, v, huv_ne, huv, hCeq⟩
    · rw [ha, Finset.card_singleton] at hc2; omega
    -- Extract the two distinct vertices `{x, y}` of `π c` (`x.1 ≠ y.1`)
    have hxy_ne : x ≠ y := fun h => hDiff (congrArg Prod.fst h)
    have hπ_card2 : (compSet H hH (π c)).card = 2 := (hπ_card c).trans hc2
    have hPairSub : ({x, y} : Finset (Bus B)) ⊆ compSet H hH (π c) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hPairCard : ({x, y} : Finset (Bus B)).card = 2 := Finset.card_pair hxy_ne
    have hπ_eq : compSet H hH (π c) = {x, y} :=
      (Finset.eq_of_subset_of_card_le hPairSub (by omega)).symm
    have hu_mem : u ∈ compSet H hH c := by simp [hCeq]
    have hv_mem : v ∈ compSet H hH c := by simp [hCeq]
    have hOutZero : ∀ k : Bus B, k ∉ compSet H hH (π c) →
        compressedEffect ctx.ω.matrix ctx.T k u v = 0 := fun k hk =>
      compressedEffect_entry_zero_of_outside_mapped_set ctx
        (compSet H hH c) (compSet H hH (π c)) (hπ c) hk hu_mem hv_mem
    -- Since `x.1 ≠ y.1`, one has order `0` and the other has order `1`!
    have hEachZero (z : Bus B) (hz : z = x ∨ z = y) :
        compressedEffect ctx.ω.matrix ctx.T z u v = 0 := by
      have hSumZero :
          (∑ k : Bus B, if k.1 = z.1 then compressedEffect ctx.ω.matrix ctx.T k u v else 0) = 0 := by
        rcases qubit_eq_zero_or_one z.1 with hz0 | hz1
        · simpa [hz0] using terminalPop_orderZero_sum_offDiag_zero ctx A f hCompare huv_ne
        · simpa [hz1] using terminalPop_orderOne_sum_offDiag_zero ctx A f hCompare huv_ne
      rw [Finset.sum_eq_single z] at hSumZero
      · simpa using hSumZero
      · intro k _ hkz
        by_cases hk1 : k.1 = z.1
        · simp only [hk1, ↓reduceIte]
          apply hOutZero k
          rw [hπ_eq, Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl)
          · rcases hz with rfl | rfl
            · exact hkz rfl
            · exact hDiff hk1
          · rcases hz with rfl | rfl
            · exact hDiff hk1.symm
            · exact hkz rfl
        · simp [hk1]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hAllZero : ∀ k : Bus B, compressedEffect ctx.ω.matrix ctx.T k u v = 0 := by
      intro k
      by_cases hk : k ∈ compSet H hH (π c)
      · rw [hπ_eq, Finset.mem_insert, Finset.mem_singleton] at hk
        exact hEachZero k hk
      · exact hOutZero k hk
    have hAllDiag := strict_b2_all_effects_diag_of_edge_zero ctx H hDiag hKer huv hAllZero
    obtain ⟨k, a, b, hab, hne⟩ := r3_terminal_has_nondiagonal_population ctx H hDiag hNe hKer
    exact hne (hAllDiag k a b hab)
  -- Step 2: Pigeonhole! `π` maps all 2-vertex components injectively into same-order 2-vertex components,
  -- so EVERY 2-vertex component is same-order!
  let E_all : Finset (GraphComp H hH) :=
    Finset.univ.filter fun c => (compSet H hH c).card = 2
  let E_same : Finset (GraphComp H hH) :=
    E_all.filter fun c => ∀ x ∈ compSet H hH c, ∀ y ∈ compSet H hH c, x.1 = y.1
  have hSub : E_same ⊆ E_all := Finset.filter_subset _ _
  have hImgSub : E_all.image π ⊆ E_same := by
    intro c' hc'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    have hc2 : (compSet H hH c).card = 2 := (Finset.mem_filter.mp hc).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hπ_card c).trans hc2⟩, ?_⟩
    exact hImgSameOrder c hc2
  have hCardLe : E_all.card ≤ E_same.card := by
    calc
      E_all.card = (E_all.image π).card := (Finset.card_image_of_injective E_all hπ_inj).symm
      _ ≤ E_same.card := Finset.card_le_card hImgSub
  have hEqSame : E_same = E_all := Finset.eq_of_subset_of_card_le hSub hCardLe
  -- Therefore EVERY component `c` (size 1 OR size 2!) has constant order bit `x.1` across `compSet c`!
  have hAllConstOrder : ∀ (c : GraphComp H hH),
      ∀ x ∈ compSet H hH c, ∀ y ∈ compSet H hH c, x.1 = y.1 := by
    intro c x hx y hy
    rcases small_component_vertices H hH c (hSmall c) with ⟨a, ha⟩ | ⟨u, v, huv_ne, _, hCeq⟩
    · rw [ha, Finset.mem_singleton] at hx hy
      rw [hx, hy]
    · have hc2 : (compSet H hH c).card = 2 := by rw [hCeq]; exact Finset.card_pair huv_ne
      have hcMem : c ∈ E_same := by
        rw [hEqSame]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩
      exact (Finset.mem_filter.mp hcMem).2 x hx y hy
  -- Step 3: `orderProj 0` equals the sum of `mediatorSupportProj (compSet c)` over all order-0
  -- components `c`, hence lies in `span_ℂ{D_k(T)}`!
  let C0 : Finset (GraphComp H hH) :=
    Finset.univ.filter fun c => ∀ x ∈ compSet H hH c, x.1 = 0
  have hMemC0 (i : Bus B) : compOf H hH i ∈ C0 ↔ i.1 = 0 := by
    simp only [C0, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h0
      exact h0 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    · intro hi0 x hx
      have hiMem : i ∈ compSet H hH (compOf H hH i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      exact (hAllConstOrder (compOf H hH i) x hx i hiMem).trans hi0
  have hOrderProj_eq :
      orderProj (B := B) 0 = ∑ c ∈ C0, mediatorSupportProj (compSet H hH c) := by
    ext i j
    simp only [orderProj, Matrix.sum_apply, mediatorSupportProj, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceIte]
        rw [Finset.sum_eq_single (compOf H hH i)]
        · have hiMem : i ∈ compSet H hH (compOf H hH i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          simp [hiMem]
        · intro c _ hc
          have hNot : i ∉ compSet H hH c := fun hm => hc (Finset.mem_filter.mp hm).2.symm
          simp [hNot]
        · intro hNot; exact (hNot ((hMemC0 i).mpr hi0)).elim
      · simp only [hi0, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun c hc => ?_
        have hNot : i ∉ compSet H hH c := fun hm =>
          hi0 ((Finset.mem_filter.mp hc).2 i hm)
        simp [hNot]
    · simp only [hij, ↓reduceIte]
      symm
      exact Finset.sum_eq_zero fun c _ => rfl
  -- Rewrite each `mediatorSupportProj (compSet c)` as `∑ k ∈ compSet (π c), D_k(T)`
  let S0 : Finset (Bus B) := C0.biUnion (fun c => compSet H hH (π c))
  have hDisj : Set.PairwiseDisjoint (C0 : Set (GraphComp H hH)) (fun c => compSet H hH (π c)) := by
    intro c₁ _ c₂ _ hne
    change Disjoint (compSet H hH (π c₁)) (compSet H hH (π c₂))
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 : compOf H hH k = π c₁ := (Finset.mem_filter.mp hk1).2
    have h2 : compOf H hH k = π c₂ := (Finset.mem_filter.mp hk2).2
    exact hne (hπ_inj (h1.symm.trans h2))
  let α : Bus B → ℂ := fun k => if k ∈ S0 then (1 : ℂ) else 0
  have hSpan : orderProj (B := B) 0 = ∑ k : Bus B, α k • compressedEffect ctx.ω.matrix ctx.T k := by
    calc
      orderProj (B := B) 0
          = ∑ c ∈ C0, mediatorSupportProj (compSet H hH c) := hOrderProj_eq
      _ = ∑ c ∈ C0, ∑ k ∈ compSet H hH (π c), compressedEffect ctx.ω.matrix ctx.T k := by
            refine Finset.sum_congr rfl fun c _ => ?_
            exact (sum_compressedEffect_over_set_eq_proj ctx
              (compSet H hH c) (compSet H hH (π c)) (hπ c)).symm
      _ = ∑ k ∈ S0, compressedEffect ctx.ω.matrix ctx.T k := (Finset.sum_biUnion hDisj).symm
      _ = ∑ k : Bus B, α k • compressedEffect ctx.ω.matrix ctx.T k := by
            have hFilt : S0 = Finset.univ.filter (fun k => k ∈ S0) := by
              ext k; simp
            rw [hFilt, Finset.sum_filter]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hk : k ∈ S0 <;> simp [α, hk]
  exact false_of_orderProj0_in_terminalPopSpan ctx H hDiag hNe hKer α hSpan

/-- **UNCONDITIONAL CLOSURE #4 (`Model`-Level Literal `not_gie` — Arbitrary `|B|`,
Arbitrary `edgeCount ≥ 1`, Component-Permuting Terminal `T`, ZERO `PureChoiA` Assumption!):** -/
theorem quantum_strict_b2_r3_eq_tilted_component_permuting_T_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ h : EquatorialTiltedMatchingContext ctx,
          ∀ c : GraphComp h.H h.hermitian, ∃ c' : GraphComp h.H h.hermitian,
            ctx.T * wholeCompProj (compSet h.H h.hermitian c) * ctx.Tᴴ =
              wholeCompProj (compSet h.H h.hermitian c')) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, _, _, hLayout, hω, _, _, _, _, hCirc, _⟩ :=
    quantum_model_to_context_with_temporal_letters kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h, hPerm⟩ := hBranch rest hrest e ctx hLayout hω hCirc
  obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
  exact (false_of_strict_b2_component_permuting_T ctx h.H h.hermitian h.diagonal_zero h.nonzero
    h.kernel h.small (K * ctx.ω.matrix) f hWeighted hPerm).elim

end ComponentPermutingNoGo

/-! ## Section 4: Non-Product-Ray `f`-Opposite `Tᴴ D T` Mixed-Word Capture & Unified Consumer -/

section NonProductRayFOppositeCapture

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [Nonempty B] in
private theorem orderProj_eq_half_one_add_sign (c : Qubit) :
    ((1 : Matter) ⊗ₖ orderProj (B := B) c) =
      (1 / 2 : ℂ) • ((1 : Gate (Bus B)) +
        (if c = 0 then (1 : ℂ) else -1) • outputOrderSign (Prod.fst : Bus B → Qubit)) := by
  ext ⟨p1, i1⟩ ⟨p2, i2⟩
  simp only [Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.one_apply, outputOrderSign, Prod.mk.injEq, smul_eq_mul]
  by_cases hp : p1 = p2 <;> by_cases hi : i1 = i2
  · subst hp; subst hi
    rcases qubit_eq_zero_or_one c with rfl | rfl <;>
      rcases qubit_eq_zero_or_one i1.1 with h1 | h1 <;> simp [h1] <;> ring
  · simp [hp, hi]
  · simp [hp, hi]
  · simp [hp, hi]

private theorem orderProj_mul_T_single_of_scalarSign (ctx : QuantumContext B)
    (s : ℂ) (hs : s = 1 ∨ s = -1) (f : Bus B → ℂ) (hf : ∀ k, f k = 1 ∨ f k = -1)
    (hScalar : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      (s • ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (i j : Bus B) (c : Qubit) :
    ((1 : Matter) ⊗ₖ orderProj (B := B) c) * ctx.T *
        (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) =
      (if (if c = 0 then (1 : ℂ) else -1) = s * f j then (1 : ℂ) else 0) •
        (ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ))) := by
  have hU := ctx.hG_unit ctx.T ctx.hT_mem
  have hReflAct :
      outputOrderSign (Prod.fst : Bus B → Qubit) * ctx.T *
          (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) =
        (s * f j) • (ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ))) := by
    have hLeft :
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) =
          (s * f j) • (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) := by
      calc
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ))
            = (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) *
                ((1 : Matter) ⊗ₖ Matrix.single j i (1 : ℂ)) := by
              rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
        _ = ((s • ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) *
              ((1 : Matter) ⊗ₖ Matrix.single j i (1 : ℂ)) := by rw [hScalar]
        _ = (s • ctx.ω.matrix) ⊗ₖ (Matrix.diagonal f * Matrix.single j i (1 : ℂ)) := by
              rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
        _ = (s * f j) • (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) := by
              ext ⟨p1, m1⟩ ⟨p2, m2⟩
              simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.diagonal_mul,
                Matrix.single_apply, smul_eq_mul]
              by_cases hm : j = m1 ∧ i = m2
              · rcases hm with ⟨rfl, rfl⟩; simp; ring
              · simp [hm]
    calc
      outputOrderSign (Prod.fst : Bus B → Qubit) * ctx.T *
          (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ))
          = (ctx.T * ctx.Tᴴ) * outputOrderSign (Prod.fst : Bus B → Qubit) * ctx.T *
              (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) := by rw [hU.2, Matrix.one_mul]
      _ = ctx.T * (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ))) := by
            unfold reachedOrderReflection
            simp only [Matrix.mul_assoc]
      _ = ctx.T * ((s * f j) • (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ))) := by rw [hLeft]
      _ = (s * f j) • (ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ))) := by
            rw [Matrix.mul_smul]
  rw [orderProj_eq_half_one_add_sign c, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul, hReflAct]
  have hsfj : s * f j = 1 ∨ s * f j = -1 := by
    rcases hs with rfl | rfl <;> rcases hf j with h1 | h1 <;> simp [h1]
  rcases qubit_eq_zero_or_one c with rfl | rfl <;> rcases hsfj with hsf | hsf
  · ext a b; simp [hsf]; ring
  · ext a b
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hsf, ↓reduceIte]
    rw [if_neg (by norm_num : (1 : ℂ) ≠ -1)]
    ring
  · ext a b
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hsf, one_ne_zero, ↓reduceIte]
    rw [if_neg (by norm_num : (-1 : ℂ) ≠ 1)]
    ring
  · ext a b
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hsf, one_ne_zero, ↓reduceIte]
    ring

/-- **UNCONDITIONAL NON-PRODUCT-RAY `f`-OPPOSITE `V = Tᴴ * D * T` `Z_A` CAPTURE THEOREM:**
Eliminates Module #152's exact product-ray bus transport hypothesis whenever the reached comparison
has scalar matter sign `K * ω = s • ω` (`s = ±1`) and `T` commutes with the clock's matter
unitaries `(LA c ⊗ₖ LB c) ⊗ₖ 1` (e.g., arbitrary diagonal-matter-controlled multi-letter circuits
with diagonal clocks — ZERO product-ray or monomial restriction on how `T` acts on the bus!):
For EVERY pair `(i, j)` with **`f i = -f j`** (including SAME-ORDER pairs `i.1 = j.1`!),
whenever `(ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ∉ ℂ • pauliZ`, the legal mixed word `Tᴴ * D * T ∈ ctx.G`
captures `pauliZ ⊗ₖ Matrix.single j i 1 ∈ MixedWordAliceSpan ctx` unconditionally! -/
theorem eq_tilted_f_opposite_conj_clock_captures_Z_offPhase
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (s : ℂ) (hs : s = 1 ∨ s = -1) (f : Bus B → ℂ) (hf : ∀ k, f k = 1 ∨ f k = -1)
    (hScalar : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      (s • ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hCommClock : ∀ c : Qubit,
      Commute ctx.T ((ctx.LA c ⊗ₖ ctx.LB c) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))))
    (i j : Bus B) (hOppIJ : f i = -f j)
    (hNotZ : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) :
    pauliZ ⊗ₖ Matrix.single j i (1 : ℂ) ∈ MixedWordAliceSpan ctx := by
  have hij : i ≠ j := by
    intro eq
    rw [eq] at hOppIJ
    rcases hf j with h1 | h1 <;> rw [h1] at hOppIJ <;> norm_num at hOppIJ
  -- First show `Matrix.single j i 1 ∈ InQuantumShadowKernel` via `strict_phase_reached_sign_constant_on_edges`
  have hK : ((s • (1 : Matter)) : Matter).IsHermitian := by
    rcases hs with rfl | rfl
    · simp [Matrix.IsHermitian]
    · simp [Matrix.IsHermitian]
  have hKComm : Commute (s • (1 : Matter)) ctx.ω.matrix := by
    simp [Commute, SemiconjBy]
  have hKSq : (s • (1 : Matter)) * (s • (1 : Matter)) * ctx.ω.matrix = ctx.ω.matrix := by
    rcases hs with rfl | rfl <;> simp
  have hWeighted' :
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
        ((s • (1 : Matter)) * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f := by
    simpa [Matrix.smul_mul] using hScalar
  have hConj := reachedOrderReflection_conjugates_preparation ctx (s • (1 : Matter)) f hf
    hK hKComm hKSq hWeighted'
  have hOff : h.H i j = 0 := by
    by_contra hne
    have hEq := strict_phase_reached_sign_constant_on_edges ctx h.H h.kernel f hf hConj i j hne
    rw [hEq] at hOppIJ
    rcases hf j with h1 | h1 <;> rw [h1] at hOppIJ <;> norm_num at hOppIJ
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i (1 : ℂ)) := by
    apply (h.kernel _).mpr
    refine ⟨fun k => ?_, ?_⟩
    · have hne : ¬ (j = k ∧ i = k) := fun ⟨a, b⟩ => hij (b.trans a.symm)
      simp [hne]
    · simpa only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] using hOff
  -- Determine the opposite output orders `cj` and `ci` (`cj ≠ ci`)
  let cj : Qubit := if s * f j = 1 then 0 else 1
  let ci : Qubit := if s * f i = 1 then 0 else 1
  have hsfj : s * f j = 1 ∨ s * f j = -1 := by
    rcases hs with rfl | rfl <;> rcases hf j with h1 | h1 <;> simp [h1]
  have hsfi : s * f i = -(s * f j) := by rw [hOppIJ]; ring
  have hcj_sign : (if cj = 0 then (1 : ℂ) else -1) = s * f j := by
    rcases hsfj with h1 | h1
    · simp [cj, h1]
    · simp only [cj, h1]
      rw [if_neg (by norm_num : (-1 : ℂ) ≠ 1)]
      simp
  have hci_sign : (if ci = 0 then (1 : ℂ) else -1) = s * f i := by
    rcases hsfj with h1 | h1
    · simp only [ci, hsfi, h1]
      rw [if_neg (by norm_num : (-1 : ℂ) ≠ 1)]
      simp
    · simp [ci, hsfi, h1]
  have hNotZ_ij : ∀ w : ℂ, (ctx.LA ci)ᴴ * pauliZ * ctx.LA cj ≠ w • pauliZ := by
    rcases hsfj with h1 | h1
    · have hcj0 : cj = 0 := by simp [cj, h1]
      have hci1 : ci = 1 := by
        simp only [ci, hsfi, h1]
        rw [if_neg (by norm_num : (-1 : ℂ) ≠ 1)]
      rw [hcj0, hci1]
      intro w hw
      have hConjZ := congrArg Matrix.conjTranspose hw
      have hZ_herm : pauliZᴴ = pauliZ := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ, Matrix.conjTranspose_apply]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_smul, hZ_herm, ← Matrix.mul_assoc] at hConjZ
      exact hNotZ (star w) hConjZ
    · have hcj1 : cj = 1 := by
        simp only [cj, h1]
        rw [if_neg (by norm_num : (-1 : ℂ) ≠ 1)]
      have hci0 : ci = 0 := by simp [ci, hsfi, h1]
      rw [hcj1, hci0]
      exact hNotZ
  -- Compute `(Tᴴ * D * T) * (ω ⊗ E_{ji}) * (Tᴴ * D * T)ᴴ` with ZERO product-ray assumption!
  let D : Gate (Bus B) := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let V : Gate (Bus B) := ctx.Tᴴ * D * ctx.T
  have hV_mem : V ∈ ctx.G :=
    ctx.hG_mul _ (ctx.hG_mul _ (ctx.hG_adj _ ctx.hT_mem) _ ctx.hD_mem) _ ctx.hT_mem
  have hU := ctx.hG_unit ctx.T ctx.hT_mem
  have hLeft : D * ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) =
      ((ctx.LA cj ⊗ₖ ctx.LB cj) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
        (ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ))) := by
    have hD_sum : D = ∑ c : Qubit,
        ((ctx.LA c ⊗ₖ ctx.LB c) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          ((1 : Matter) ⊗ₖ orderProj (B := B) c) := by
      unfold D sharedTemporalOp
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hD_sum, Matrix.sum_mul, Matrix.sum_mul]
    rw [Finset.sum_eq_single cj]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc ((1 : Matter) ⊗ₖ orderProj (B := B) cj) ctx.T,
        orderProj_mul_T_single_of_scalarSign ctx s hs f hf hScalar i j cj,
        hcj_sign, if_pos rfl, one_smul]
    · intro c _ hccj
      rw [Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc ((1 : Matter) ⊗ₖ orderProj (B := B) c) ctx.T,
        orderProj_mul_T_single_of_scalarSign ctx s hs f hf hScalar i j c]
      have hne : (if c = 0 then (1 : ℂ) else -1) ≠ s * f j := by
        rw [← hcj_sign]
        rcases qubit_eq_zero_or_one c with rfl | rfl <;>
          rcases qubit_eq_zero_or_one cj with hc0 | hc1
        · exact (hccj hc0.symm).elim
        · rw [hc1]; norm_num
        · rw [hc0]; norm_num
        · exact (hccj hc1.symm).elim
      rw [if_neg hne, zero_smul, Matrix.mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hRight : (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * ctx.Tᴴ * Dᴴ =
      ((ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * ctx.Tᴴ) *
        ((ctx.LA ci ⊗ₖ ctx.LB ci) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))ᴴ := by
    have hL' : D * ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) =
        ((ctx.LA ci ⊗ₖ ctx.LB ci) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ))) := by
      have hD_sum : D = ∑ c : Qubit,
          ((ctx.LA c ⊗ₖ ctx.LB c) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            ((1 : Matter) ⊗ₖ orderProj (B := B) c) := by
        unfold D sharedTemporalOp
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      rw [hD_sum, Matrix.sum_mul, Matrix.sum_mul]
      rw [Finset.sum_eq_single ci]
      · rw [Matrix.mul_assoc, Matrix.mul_assoc,
          ← Matrix.mul_assoc ((1 : Matter) ⊗ₖ orderProj (B := B) ci) ctx.T,
          orderProj_mul_T_single_of_scalarSign ctx s hs f hf hScalar j i ci,
          hci_sign, if_pos rfl, one_smul]
      · intro c _ hcci
        rw [Matrix.mul_assoc, Matrix.mul_assoc,
          ← Matrix.mul_assoc ((1 : Matter) ⊗ₖ orderProj (B := B) c) ctx.T,
          orderProj_mul_T_single_of_scalarSign ctx s hs f hf hScalar j i c]
        have hne : (if c = 0 then (1 : ℂ) else -1) ≠ s * f i := by
          rw [← hci_sign]
          rcases qubit_eq_zero_or_one c with rfl | rfl <;>
            rcases qubit_eq_zero_or_one ci with hc0 | hc1
          · exact (hcci hc0.symm).elim
          · rw [hc1]; norm_num
          · rw [hc0]; norm_num
          · exact (hcci hc1.symm).elim
        rw [if_neg hne, zero_smul, Matrix.mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hDag := congrArg Matrix.conjTranspose hL'
    have hS : (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ))ᴴ =
        ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ) := by
      rw [Matrix.conjTranspose_kronecker, ctx.ω.positive.isHermitian.eq]
      congr 1
      ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
      by_cases h1 : i = b ∧ j = a
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · have h2 : ¬ (j = a ∧ i = b) := fun ⟨x, y⟩ => h1 ⟨y, x⟩
        simp [h1, h2]
    simpa only [Matrix.conjTranspose_mul, hS, Matrix.mul_assoc] using hDag
  have hConjV :
      V * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * Vᴴ =
        ((ctx.LA cj ⊗ₖ ctx.LB cj) * ctx.ω.matrix * (ctx.LA ci ⊗ₖ ctx.LB ci)ᴴ) ⊗ₖ
          Matrix.single j i (1 : ℂ) := by
    have hV_dag : Vᴴ = ctx.Tᴴ * Dᴴ * ctx.T := by
      simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hPull (c : Qubit) :
        ctx.Tᴴ * ((ctx.LA c ⊗ₖ ctx.LB c) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * ctx.T =
          ((ctx.LA c ⊗ₖ ctx.LB c) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
      rw [Matrix.mul_assoc, ← (hCommClock c).eq, ← Matrix.mul_assoc, hU.1, Matrix.one_mul]
    have hPullAdj (c : Qubit) :
        ctx.Tᴴ * ((ctx.LA c ⊗ₖ ctx.LB c) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))ᴴ * ctx.T =
          ((ctx.LA c ⊗ₖ ctx.LB c) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))ᴴ := by
      have hC := congrArg Matrix.conjTranspose (hPull c)
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc] using hC
    calc
      V * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * Vᴴ
          = ctx.Tᴴ * (D * ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ))) *
              ctx.Tᴴ * Dᴴ * ctx.T := by
            rw [hV_dag]
            simp only [V, Matrix.mul_assoc]
      _ = ctx.Tᴴ * (((ctx.LA cj ⊗ₖ ctx.LB cj) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            (ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)))) *
            ctx.Tᴴ * Dᴴ * ctx.T := by rw [hLeft]
      _ = (ctx.Tᴴ * ((ctx.LA cj ⊗ₖ ctx.LB cj) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * ctx.T) *
            ((ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * ctx.Tᴴ * Dᴴ) * ctx.T := by
            simp only [Matrix.mul_assoc]
      _ = ((ctx.LA cj ⊗ₖ ctx.LB cj) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            (((ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * ctx.Tᴴ) *
              ((ctx.LA ci ⊗ₖ ctx.LB ci) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))ᴴ) * ctx.T := by
            rw [hPull cj, hRight]
      _ = ((ctx.LA cj ⊗ₖ ctx.LB cj) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) *
            (ctx.Tᴴ * ((ctx.LA ci ⊗ₖ ctx.LB ci) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))ᴴ * ctx.T) := by
            simp only [Matrix.mul_assoc]
      _ = ((ctx.LA cj ⊗ₖ ctx.LB cj) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) *
            ((ctx.LA ci ⊗ₖ ctx.LB ci) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))ᴴ := by
            rw [hPullAdj ci]
      _ = ((ctx.LA cj ⊗ₖ ctx.LB cj) * ctx.ω.matrix * (ctx.LA ci ⊗ₖ ctx.LB ci)ᴴ) ⊗ₖ
            Matrix.single j i (1 : ℂ) := by
            rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
              ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
              Matrix.mul_one]
  -- Assemble `pauliZ ⊗ₖ E_{ji} ∈ MixedWordAliceSpan ctx` from `V = 1` + `V = Tᴴ * D * T`!
  obtain ⟨S₁, S₂, hS₁, hS₂, hEq⟩ :=
    pauliZ_eq_sliceA_add_conj ctx h (ctx.LA ci) (ctx.LA cj) hNotZ_ij
  obtain ⟨QB₀, rfl⟩ := hS₂
  let QB : QMat := ctx.LB ci * QB₀ * (ctx.LB cj)ᴴ
  have h1 := eq_tilted_identity_row_in_mixedWordAliceSpan ctx S₁ hS₁ (Matrix.single j i (1 : ℂ)) hKer
  have h2 : (ctx.LA cj * sliceA_r3 ctx.ω.matrix QB₀ * (ctx.LA ci)ᴴ) ⊗ₖ
      Matrix.single j i (1 : ℂ) ∈ MixedWordAliceSpan ctx := by
    refine Submodule.subset_span ⟨V, hV_mem, QB, Matrix.single j i (1 : ℂ), hKer, ?_⟩
    unfold mixedWordAliceRow
    rw [Matrix.mul_assoc _ V, Matrix.mul_assoc _ (V * _), hConjV, sliceA_eq_partialTraceB_kron,
      sliceA_r3_conj_unitary]
    have hQB : (ctx.LB ci)ᴴ * QB * ctx.LB cj = QB₀ := by
      simp only [QB, ← Matrix.mul_assoc, (ctx.hLB_unit ci).1, Matrix.one_mul]
      rw [Matrix.mul_assoc, (ctx.hLB_unit cj).1, Matrix.mul_one]
    rw [hQB]
  have hAdd : S₁ ⊗ₖ Matrix.single j i (1 : ℂ) +
      (ctx.LA cj * sliceA_r3 ctx.ω.matrix QB₀ * (ctx.LA ci)ᴴ) ⊗ₖ Matrix.single j i (1 : ℂ) =
      pauliZ ⊗ₖ Matrix.single j i (1 : ℂ) := by
    rw [← hEq]
    ext ⟨a1, m1⟩ ⟨a2, m2⟩
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, sliceALinear_r3, LinearMap.coe_mk,
      AddHom.coe_mk]
    ring
  rw [← hAdd]
  exact Submodule.add_mem _ h1 h2

/-- **Unified `orderProj 0` / Mixed-Word Consumer for `V2.V.ROWS.Q.3.EQ_TILTED`:**
Combines ALL four unconditional `orderProj 0 ∈ terminalPopSpan` closures
(`|B| = 1`, `|B| = 2` same-order edge, `Commute T Z_out`, and arbitrary-`|B|` component-permuting `T`)
with Module #152 (`eq_tilted_signed_mixed_word_kernel_capture`) and the 100% unconditional
`PureChoiA` closure (`quantum_strict_b2_r3_eq_tilted_pureChoiA_not_gie`) on the exact same
extracted `QuantumContext (Fin rest)`. -/
theorem quantum_strict_b2_r3_eq_tilted_orderProj_or_mixedWord_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hCtx : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ h : EquatorialTiltedMatchingContext ctx,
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
  refine quantum_strict_b2_r3_eq_tilted_mixedWordCapture_not_gie kappa m hBase hShadow hBg ?_
  intro rest hrest e ctx hLayout hω hCirc
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h, hCase⟩ := hCtx rest hrest e ctx hLayout hω hCirc
  obtain ⟨K, f, hf, hOpp, hK, hComm, hSq, hWeighted⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
  rcases hCase with hOne | ⟨hTwo, u, v, huv, hSame⟩ | hCommZ | hPerm | hMix | hPop
  · have hConst : ∀ b₁ b₂ : Fin rest, f (0, b₁) = f (0, b₂) := fun b₁ b₂ => by
      have : b₁ = b₂ := Fin.ext (by omega)
      rw [this]
    exact (false_of_strict_b2_constant_bus_sign ctx h.H h.diagonal_zero h.nonzero h.kernel
      (K * ctx.ω.matrix) f hf hOpp hConst hWeighted).elim
  · have hConj := reachedOrderReflection_conjugates_preparation ctx K f hf hK hComm hSq hWeighted
    have hFuv : f u = f v :=
      strict_phase_reached_sign_constant_on_edges ctx h.H h.kernel f hf hConj u v huv
    have huv_ne : u ≠ v := fun eq => huv (eq ▸ h.diagonal_zero u)
    have hb_ne : u.2 ≠ v.2 := fun hb => huv_ne (Prod.ext hSame hb)
    have hF0_eq : f (0, u.2) = f (0, v.2) := by
      rcases u with ⟨uc, ub⟩
      rcases v with ⟨vc, vb⟩
      dsimp only at hSame hFuv
      subst hSame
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
  · exact (false_of_strict_b2_component_permuting_T ctx h.H h.hermitian h.diagonal_zero h.nonzero
      h.kernel h.small (K * ctx.ω.matrix) f hWeighted hPerm).elim
  · exact ⟨h, Or.inl hMix⟩
  · exact ⟨h, Or.inr hPop⟩

end NonProductRayFOppositeCapture

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose
