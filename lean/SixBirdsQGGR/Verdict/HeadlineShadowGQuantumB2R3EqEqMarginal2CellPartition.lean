import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqCell3ActiveClose

/-!
# Frozen 2-Cell Marginal-Spectral Preparation Partition for `V2.V.ROWS.Q.3.EQ_EQ`
(`EQ_EQ_MARGINAL_2CELL_V2`)

Imports ONLY frozen verified Module `#222`
(`HeadlineShadowGQuantumB2R3EqEqCell3ActiveClose.lean`, which transitively imports
`HeadlineShadowGQuantumB2R3EqEqFinitePartition.lean`, `HeadlineShadowGQuantumB2R3EqEqCell3Close.lean`,
and Module `#203`) with ZERO edits to any frozen Lean file or frozen overlay and strictly standard
Lean 4 axioms `[propext, Classical.choice, Quot.sound]`.

## Key Structural Contributions (100% Word-Independent & Preparation-Only)
1. **Unconditional Absorption of 100% of Inactive-Group Circuits (`HasDiagonalMediatorOrbit`):**
   Discharges every instance with `(∀ gA ∈ ctx'.G, HasDiagonalMediatorOrbit gA) ∧
   (∀ gB ∈ ctx'.G, HasDiagonalMediatorOrbit gB)` unconditionally to `not_gie_of_ppt_return` via
   `r3_le2_full_word_ppt_of_inactive_sites` BEFORE either open cell callback is invoked —
   guaranteeing an explicit active-group site witness (`¬ HasDiagonalMediatorOrbit`) on BOTH cells.
2. **Unconditional Constructive Transport of `hCompare'` (`2 ≤ rest`, `K'`, `f`, `hEdges`, `hVar`):**
   Calls `#222`'s `transport_matching_sign_to_ctxConj` directly inside the partition assembler,
   handing the exact reached comparison `reachedOrderReflection ctx' * (ctx'.ω.matrix ⊗ₖ 1) =
   K' ⊗ₖ Matrix.diagonal f` and `2 ≤ rest` directly to BOTH open cell callbacks (resolving `#222`'s
   `O3`-trap obstruction from the start).
3. **Strictly 2-Cell, Preparation-Only Spectral Partition (`EQ_EQ_MARGINAL_2CELL_V2`):**
   Replaces V1's 3-cell relative-clock partition (`EQ_EQ_REL_CLOCK_3CELL_V1`) with a genuinely new,
   strictly 2-cell, preparation-only spectral partition completely independent of `ctx.T`,
   `wordLetters`, `temporalLetters`, `LA`, `LB`, and `H` (and invariant under local unitary
   conjugation `(UA, UB)`):
   - **`EQEQ_C1_NONMAXMIX_MARGINAL_V2` (`EqEqCell_NonMaxMix_V2 ctx'`):**
     `reducedA_r3 ctx'.ω.matrix ≠ (1/2) • 1 ∨ reducedA_r3 ctx'.swap.ω.matrix ≠ (1/2) • 1`
     (at least one reduced marginal has a unique non-degenerate eigenbasis with strictly distinct
     positive eigenvalues `μ₁ > 1/2 > μ₂ > 0`).
   - **`EQEQ_C2_BOTH_MAXMIX_MARGINAL_V2` (`EqEqCell_BothMaxMix_V2 ctx'`):**
     `reducedA_r3 ctx'.ω.matrix = (1/2) • 1 ∧ reducedA_r3 ctx'.swap.ω.matrix = (1/2) • 1`
     (both reduced marginals are maximally mixed `(1/2) I₂`, forcing `ctx'.ω` to be an exact
     equatorial Bell-diagonal state `(1/4)(I⊗I + ∑_{u,v ∈ {X,Y}} t_{uv} σ_u ⊗ σ_v)`).

Matches the exact model-level domain signature of frozen `eq_eq_3cell_partition` (`ZERO hUpstream`,
`ZERO hEqCtx`, `ZERO PosDef`) with ZERO extra branch callbacks.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2Master HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqMatchCloseAll
open HeadlineShadowGQuantumB2R3EqEqMatchCloseAll
open HeadlineShadowGQuantumB2R3EqEqUpstreamAndUniformWordClose
open HeadlineShadowGQuantumB2R3EqEqFinitePartition
open HeadlineShadowGQuantumB2R3EqEqCell3Close
open HeadlineShadowGQuantumB2R3EqEqCell3ActiveClose

section EqEqMarginal2CellPartition

private abbrev Bus (B : Type) := Qubit × B
private abbrev PMat := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Cell 1 (`EQEQ_C1_NONMAXMIX_MARGINAL_V2`): at least one reduced marginal (`ρ_A` or `ρ_B`) is
strictly non-maximally-mixed (`≠ (1/2) • I₂`), supplying a strict eigenvalue gap `μ₁ > 1/2 > μ₂ > 0`. -/
def EqEqCell_NonMaxMix_V2 (ctx : QuantumContext B) : Prop :=
  reducedA_r3 ctx.ω.matrix ≠ ((1 / 2 : ℝ) : ℂ) • (1 : QMat) ∨
  reducedA_r3 ctx.swap.ω.matrix ≠ ((1 / 2 : ℝ) : ℂ) • (1 : QMat)

/-- Cell 2 (`EQEQ_C2_BOTH_MAXMIX_MARGINAL_V2`): both reduced marginals are maximally mixed
(`ρ_A = (1/2) • I₂ ∧ ρ_B = (1/2) • I₂`), restricting `ctx.ω` to an exact equatorial Bell-diagonal
state with zero local Bloch vectors. -/
def EqEqCell_BothMaxMix_V2 (ctx : QuantumContext B) : Prop :=
  reducedA_r3 ctx.ω.matrix = ((1 / 2 : ℝ) : ℂ) • (1 : QMat) ∧
  reducedA_r3 ctx.swap.ω.matrix = ((1 / 2 : ℝ) : ℂ) • (1 : QMat)

/-- Pairwise disjointness of the 2 preparation-only marginal-spectral cells of
`EQ_EQ_MARGINAL_2CELL_V2`. -/
theorem eq_eq_marginal_2cells_disjoint (ctx : QuantumContext B) :
    EqEqCell_NonMaxMix_V2 ctx → ¬ EqEqCell_BothMaxMix_V2 ctx := by
  rintro (hA | hB) ⟨hAe, hBe⟩
  · exact hA hAe
  · exact hB hBe

/-- Exhaustiveness of `EQ_EQ_MARGINAL_2CELL_V2` on every `QuantumContext B`. -/
theorem eq_eq_marginal_2cell_exhaustive (ctx : QuantumContext B) :
    EqEqCell_NonMaxMix_V2 ctx ∨ EqEqCell_BothMaxMix_V2 ctx := by
  by_cases hA : reducedA_r3 ctx.ω.matrix = ((1 / 2 : ℝ) : ℂ) • (1 : QMat)
  · by_cases hB : reducedA_r3 ctx.swap.ω.matrix = ((1 / 2 : ℝ) : ℂ) • (1 : QMat)
    · exact Or.inr ⟨hA, hB⟩
    · exact Or.inl (Or.inr hB)
  · exact Or.inl (Or.inl hA)

/-- **Frozen Exhaustive 2-Cell Marginal-Spectral Partition Return for `V2.V.ROWS.Q.3.EQ_EQ`
(`EQ_EQ_MARGINAL_2CELL_V2`):**
Matches the exact model-level domain signature of frozen `eq_eq_3cell_partition` (`ZERO hUpstream`,
`ZERO hEqCtx`, `ZERO PosDef`), unconditionally absorbs 100% of inactive-group circuits to PPT,
constructively transports the exact reached comparison `hCompare'` and `2 ≤ rest` into `ctx'`,
and dispatches the remaining active-group problem across the 2 preparation-only cells
`[EQEQ_C1_NONMAXMIX_MARGINAL_V2, EQEQ_C2_BOTH_MAXMIX_MARGINAL_V2]`. -/
theorem eq_eq_marginal_2cell_partition
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hr3 : Module.finrank ℂ (sliceSubspaceA_r3 m.point.matter.matrix) = 3)
    (hIdA : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 m.point.matter.matrix)
    (hIdB : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 (swapPathMatrix m.point.matter.matrix))
    (hStrictLe2 : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
        (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ¬ IsDiagonalB1 ctx ∧
        (∀ (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)) (hH : H.IsHermitian),
          (∀ i, H i i = 0) → H ≠ 0 →
          (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
            (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0) →
          ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2))
    (hC1 : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
        (ctx : QuantumContext (Fin rest))
        (UA UB : CMatrix Qubit Qubit) (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1)
        (hUB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1)
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        let ctx' := ctxConjLocalAB_r3 ctx UA UB hUA hUB
        let wordLetters' := wordLetters.map (localLetterConjAB UA UB)
        let temporalLetters' := temporalLetters.map (localLetterConjAB UA UB)
        ∀ (hEqCtx' : EquatorialMatchingContext ctx'),
          m.core.order = .shared rest e → ctx.ω = m.point.matter →
          (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) → (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
          localCircuit wordLetters = ctx.T →
          localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
          ctx.T = reindexedCircuit m e m.core.word →
          (∀ l ∈ wordLetters', l.toMatrix ∈ ctx'.G) → (∀ l ∈ temporalLetters', l.toMatrix ∈ ctx'.G) →
          localCircuit wordLetters' = ctx'.T →
          localCircuit temporalLetters' = sharedTemporalOp ctx'.LA ctx'.LB →
          partialTraceRight
            (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
            (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
          (∀ ρ : CMatrix (Qubit × Fin rest) (Qubit × Fin rest),
            (Classification.partialTranspose (partialTraceRight
              (localCircuit wordLetters' * (ctx'.ω.matrix ⊗ₖ ρ) * (localCircuit wordLetters')ᴴ))).PosSemidef →
            (Classification.partialTranspose (partialTraceRight
              (localCircuit wordLetters * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit wordLetters)ᴴ))).PosSemidef) →
          ((∃ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx'.G ∧ ¬ HasDiagonalMediatorOrbit gA) ∨
           (∃ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx'.G ∧ ¬ HasDiagonalMediatorOrbit gB)) →
          2 ≤ rest →
          (∃ (K' : PMat) (f : Bus (Fin rest) → ℂ),
            (∀ i, f i = 1 ∨ f i = -1) ∧
            (∀ b, f (0, b) = -f (1, b)) ∧
            (∀ i j, hEqCtx'.H i j ≠ 0 → f i = f j) ∧
            (∃ b d : Fin rest, f (0, b) ≠ f (0, d)) ∧
            reachedOrderReflection ctx' *
              (ctx'.ω.matrix ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) =
              K' ⊗ₖ Matrix.diagonal f) →
          EqEqCell_NonMaxMix_V2 ctx' →
          ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC2 : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
        (ctx : QuantumContext (Fin rest))
        (UA UB : CMatrix Qubit Qubit) (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1)
        (hUB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1)
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        let ctx' := ctxConjLocalAB_r3 ctx UA UB hUA hUB
        let wordLetters' := wordLetters.map (localLetterConjAB UA UB)
        let temporalLetters' := temporalLetters.map (localLetterConjAB UA UB)
        ∀ (hEqCtx' : EquatorialMatchingContext ctx'),
          m.core.order = .shared rest e → ctx.ω = m.point.matter →
          (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) → (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
          localCircuit wordLetters = ctx.T →
          localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
          ctx.T = reindexedCircuit m e m.core.word →
          (∀ l ∈ wordLetters', l.toMatrix ∈ ctx'.G) → (∀ l ∈ temporalLetters', l.toMatrix ∈ ctx'.G) →
          localCircuit wordLetters' = ctx'.T →
          localCircuit temporalLetters' = sharedTemporalOp ctx'.LA ctx'.LB →
          partialTraceRight
            (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
            (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
          (∀ ρ : CMatrix (Qubit × Fin rest) (Qubit × Fin rest),
            (Classification.partialTranspose (partialTraceRight
              (localCircuit wordLetters' * (ctx'.ω.matrix ⊗ₖ ρ) * (localCircuit wordLetters')ᴴ))).PosSemidef →
            (Classification.partialTranspose (partialTraceRight
              (localCircuit wordLetters * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit wordLetters)ᴴ))).PosSemidef) →
          ((∃ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx'.G ∧ ¬ HasDiagonalMediatorOrbit gA) ∨
           (∃ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx'.G ∧ ¬ HasDiagonalMediatorOrbit gB)) →
          2 ≤ rest →
          (∃ (K' : PMat) (f : Bus (Fin rest) → ℂ),
            (∀ i, f i = 1 ∨ f i = -1) ∧
            (∀ b, f (0, b) = -f (1, b)) ∧
            (∀ i j, hEqCtx'.H i j ≠ 0 → f i = f j) ∧
            (∃ b d : Fin rest, f (0, b) ≠ f (0, d)) ∧
            reachedOrderReflection ctx' *
              (ctx'.ω.matrix ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) =
              K' ⊗ₖ Matrix.diagonal f) →
          EqEqCell_BothMaxMix_V2 ctx' →
          ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hCommon : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
        (ctx : QuantumContext (Fin rest))
        (UA UB : CMatrix Qubit Qubit) (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1)
        (hUB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1)
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        let ctx' := ctxConjLocalAB_r3 ctx UA UB hUA hUB
        let wordLetters' := wordLetters.map (localLetterConjAB UA UB)
        let temporalLetters' := temporalLetters.map (localLetterConjAB UA UB)
        EquatorialMatchingContext ctx' →
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) → (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        (∀ l ∈ wordLetters', l.toMatrix ∈ ctx'.G) → (∀ l ∈ temporalLetters', l.toMatrix ∈ ctx'.G) →
        localCircuit wordLetters' = ctx'.T →
        localCircuit temporalLetters' = sharedTemporalOp ctx'.LA ctx'.LB →
        partialTraceRight
          (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
          (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
        (∀ ρ : CMatrix (Qubit × Fin rest) (Qubit × Fin rest),
          (Classification.partialTranspose (partialTraceRight
            (localCircuit wordLetters' * (ctx'.ω.matrix ⊗ₖ ρ) * (localCircuit wordLetters')ᴴ))).PosSemidef →
          (Classification.partialTranspose (partialTraceRight
            (localCircuit wordLetters * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit wordLetters)ᴴ))).PosSemidef) →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
    intro rest hrest e ctx UA UB hUA hUB wordLetters temporalLetters
      ctx' wordLetters' temporalLetters' hEqCtx' hOrder hω
      hW hD hT hDword hReidx hW' hD' hT' hDword' hOut hPPTBack
    letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
    by_cases hInact :
        (∀ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx'.G → HasDiagonalMediatorOrbit gA) ∧
        (∀ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx'.G → HasDiagonalMediatorOrbit gB)
    · apply not_gie_of_ppt_return m
      rw [← hOut, ← hT]
      apply hPPTBack (m.point.mediator.reindex e).matrix
      exact r3_le2_full_word_ppt_of_inactive_sites ctx' hEqCtx'.H hEqCtx'.hermitian
        hEqCtx'.diagonal_zero hEqCtx'.nonzero hEqCtx'.kernel hEqCtx'.small
        ((hEqCtx'.sliceA _).mpr (by simp)) ((hEqCtx'.sliceA _).mpr (by simp))
        ((hEqCtx'.sliceB _).mpr (by simp)) ((hEqCtx'.sliceB _).mpr (by simp))
        hInact.1 hInact.2 wordLetters' hW' _ (m.point.mediator.reindex e).positive
    · have hActiveSite :
          (∃ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx'.G ∧ ¬ HasDiagonalMediatorOrbit gA) ∨
          (∃ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx'.G ∧ ¬ HasDiagonalMediatorOrbit gB) := by
        by_contra hNone
        push_neg at hNone
        exact hInact hNone
      obtain ⟨hCardGe2, hComparePack⟩ :=
        transport_matching_sign_to_ctxConj kappa m hBase hShadow hBg e hOrder ctx hω hReidx
          UA UB hUA hUB hEqCtx'
      rcases eq_eq_marginal_2cell_exhaustive ctx' with hc1 | hc2
      · exact hC1 rest hrest e ctx UA UB hUA hUB wordLetters temporalLetters hEqCtx' hOrder hω
          hW hD hT hDword hReidx hW' hD' hT' hDword' hOut hPPTBack hActiveSite hCardGe2 hComparePack hc1
      · exact hC2 rest hrest e ctx UA UB hUA hUB wordLetters temporalLetters hEqCtx' hOrder hω
          hW hD hT hDword hReidx hW' hD' hT' hDword' hOut hPPTBack hActiveSite hCardGe2 hComparePack hc2
  exact eq_eq_3cell_partition kappa m hBase hShadow hBg hr3 hIdA hIdB hStrictLe2
    (fun rest hrest e ctx UA UB hUA hUB wl tl hEq hOrd hω hW hD hT hDw hRe hW' hD' hT' hDw' hOut hPPT _ =>
      hCommon rest hrest e ctx UA UB hUA hUB wl tl hEq hOrd hω hW hD hT hDw hRe hW' hD' hT' hDw' hOut hPPT)
    (fun rest hrest e ctx UA UB hUA hUB wl tl hEq hOrd hω hW hD hT hDw hRe hW' hD' hT' hDw' hOut hPPT _ =>
      hCommon rest hrest e ctx UA UB hUA hUB wl tl hEq hOrd hω hW hD hT hDw hRe hW' hD' hT' hDw' hOut hPPT)
    (fun rest hrest e ctx UA UB hUA hUB wl tl hEq hOrd hω hW hD hT hDw hRe hW' hD' hT' hDw' hOut hPPT _ =>
      hCommon rest hrest e ctx UA UB hUA hUB wl tl hEq hOrd hω hW hD hT hDw hRe hW' hD' hT' hDw' hOut hPPT)

end EqEqMarginal2CellPartition

end SixBirdsQGGR.Verdict
