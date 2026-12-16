import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqUpstreamAndUniformWordClose

/-!
# Lean-Proved Word-Independent 3-Cell Finite Exhaustive Partition for `V2.V.ROWS.Q.3.EQ_EQ`

Imports ONLY frozen Module #203 (`HeadlineShadowGQuantumB2R3EqEqUpstreamAndUniformWordClose.lean`)
with ZERO edits to any frozen upstream module and ZERO extra axioms.

Establishes a frozen, word-independent, pairwise-disjoint 3-cell exhaustive relative-clock partition
on the exact original `V2.V.ROWS.Q.3.EQ_EQ` domain (matching
`quantum_strict_b2_r3_eq_eq_uniform_master_not_gie` with ZERO `hUpstream`, ZERO `hEqCtx`, and ZERO
`PosDef` assumptions):
- `EQEQ_C1_BOTH_Z_REL`:     `RelClockZPresA ctx' ∧ RelClockZPresB ctx'`
- `EQEQ_C2_ONE_NON_Z_REL`:  `(¬ RelClockZPresA ctx' ∧ RelClockZPresB ctx') ∨ (RelClockZPresA ctx' ∧ ¬ RelClockZPresB ctx')`
- `EQEQ_C3_BOTH_NON_Z_REL`: `¬ RelClockZPresA ctx' ∧ ¬ RelClockZPresB ctx'`

where `RelClockZPresA ctx'` means `((ctx'.LA 0)ᴴ * ctx'.LA 1)` preserves `ℂ • pauliZ` under
conjugation (equivalently diagonal `Z`-rotation or equatorial `π`-flip) and `RelClockZPresB ctx'`
is the exact Site-B counterpart. Supplying checked whole-cell returns on these three cells closes
`V2.V.ROWS.Q.3.EQ_EQ` unconditionally at the original `1/100, 1/1000` thresholds.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFinitePartition

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3EqMatchCloseAll
open HeadlineShadowGQuantumB2R3EqEqMatchCloseAll
open HeadlineShadowGQuantumB2R3EqEqFibreElim
open HeadlineShadowGQuantumB2R3EqEqPrefixFibreRigidity
open HeadlineShadowGQuantumB2R3EqEqRank1AndDispatchClose
open HeadlineShadowGQuantumB2R3EqEqUpstreamAndUniformWordClose

private abbrev Bus (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Site-A relative-clock `Z`-preservation predicate:
`U_Aᴴ Z U_A ∈ ℂ • Z` where `U_A = (ctx.LA 0)ᴴ * ctx.LA 1`. -/
def RelClockZPresA (ctx : QuantumContext B) : Prop :=
  ∃ w : ℂ, ((ctx.LA 0)ᴴ * ctx.LA 1)ᴴ * pauliZ * ((ctx.LA 0)ᴴ * ctx.LA 1) = w • pauliZ

/-- Site-B relative-clock `Z`-preservation predicate:
`U_Bᴴ Z U_B ∈ ℂ • Z` where `U_B = (ctx.LB 0)ᴴ * ctx.LB 1`. -/
def RelClockZPresB (ctx : QuantumContext B) : Prop :=
  ∃ w : ℂ, ((ctx.LB 0)ᴴ * ctx.LB 1)ᴴ * pauliZ * ((ctx.LB 0)ᴴ * ctx.LB 1) = w • pauliZ

/-- Cell `EQEQ_C1_BOTH_Z_REL`: Both relative clocks `U_A, U_B` preserve `ℂ • pauliZ`. -/
def EqEqCell_C1_BOTH_Z_REL (ctx : QuantumContext B) : Prop :=
  RelClockZPresA ctx ∧ RelClockZPresB ctx

/-- Cell `EQEQ_C2_ONE_NON_Z_REL`: Exactly one of `U_A, U_B` tilts `pauliZ` out of `ℂ • pauliZ`. -/
def EqEqCell_C2_ONE_NON_Z_REL (ctx : QuantumContext B) : Prop :=
  (¬ RelClockZPresA ctx ∧ RelClockZPresB ctx) ∨ (RelClockZPresA ctx ∧ ¬ RelClockZPresB ctx)

/-- Cell `EQEQ_C3_BOTH_NON_Z_REL`: Neither `U_A` nor `U_B` preserves `ℂ • pauliZ`. -/
def EqEqCell_C3_BOTH_NON_Z_REL (ctx : QuantumContext B) : Prop :=
  ¬ RelClockZPresA ctx ∧ ¬ RelClockZPresB ctx

/-- **Exhaustiveness of the 3 Word-Independent Relative-Clock Cells:** -/
theorem eq_eq_three_clock_cells_exhaustive (ctx : QuantumContext B) :
    EqEqCell_C1_BOTH_Z_REL ctx ∨
    EqEqCell_C2_ONE_NON_Z_REL ctx ∨
    EqEqCell_C3_BOTH_NON_Z_REL ctx := by
  by_cases hA : RelClockZPresA ctx
  · by_cases hB : RelClockZPresB ctx
    · exact Or.inl ⟨hA, hB⟩
    · exact Or.inr (Or.inl (Or.inr ⟨hA, hB⟩))
  · by_cases hB : RelClockZPresB ctx
    · exact Or.inr (Or.inl (Or.inl ⟨hA, hB⟩))
    · exact Or.inr (Or.inr ⟨hA, hB⟩)

/-- **Pairwise Disjointness of the 3 Word-Independent Relative-Clock Cells:** -/
theorem eq_eq_three_clock_cells_pairwise_disjoint (ctx : QuantumContext B) :
    ¬ (EqEqCell_C1_BOTH_Z_REL ctx ∧ EqEqCell_C2_ONE_NON_Z_REL ctx) ∧
    ¬ (EqEqCell_C1_BOTH_Z_REL ctx ∧ EqEqCell_C3_BOTH_NON_Z_REL ctx) ∧
    ¬ (EqEqCell_C2_ONE_NON_Z_REL ctx ∧ EqEqCell_C3_BOTH_NON_Z_REL ctx) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨hA, hB⟩, ⟨hNA, _⟩ | ⟨_, hNB⟩⟩
    · exact hNA hA
    · exact hNB hB
  · rintro ⟨⟨hA, _⟩, ⟨hNA, _⟩⟩
    exact hNA hA
  · rintro ⟨⟨_, hB⟩ | ⟨hA, _⟩, ⟨hNA, hNB⟩⟩
    · exact hNB hB
    · exact hNA hA

/-- **Frozen Exhaustive 3-Cell Partition Return for `V2.V.ROWS.Q.3.EQ_EQ`:**
Matches `quantum_strict_b2_r3_eq_eq_uniform_master_not_gie` (ZERO `hUpstream`, ZERO `hEqCtx`,
ZERO `PosDef`) and discharges `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`
from checked whole-cell returns on `EQEQ_C1_BOTH_Z_REL`, `EQEQ_C2_ONE_NON_Z_REL`, and
`EQEQ_C3_BOTH_NON_Z_REL`. -/
theorem quantum_strict_b2_r3_eq_eq_exhaustive_clock_partition
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hr3 : Module.finrank ℂ (sliceSubspaceA_r3 m.point.matter.matrix) = 3)
    (hIdA : (1 : QMat) ∈ sliceSubspaceA_r3 m.point.matter.matrix)
    (hIdB : (1 : QMat) ∈ sliceSubspaceA_r3 (swapPathMatrix m.point.matter.matrix))
    (hStrictLe2 : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest))
        (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ¬ IsDiagonalB1 ctx ∧
        (∀ (H : CMatrix (Bus (Fin rest)) (Bus (Fin rest))) (hH : H.IsHermitian),
          (∀ i, H i i = 0) → H ≠ 0 →
          (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
            (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0) →
          ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2))
    (hC1 : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest))
        (ctx : QuantumContext (Fin rest))
        (UA UB : QMat) (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1)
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
        (∀ ρ : CMatrix (Bus (Fin rest)) (Bus (Fin rest)),
          (Classification.partialTranspose (partialTraceRight
            (localCircuit wordLetters' * (ctx'.ω.matrix ⊗ₖ ρ) * (localCircuit wordLetters')ᴴ))).PosSemidef →
          (Classification.partialTranspose (partialTraceRight
            (localCircuit wordLetters * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit wordLetters)ᴴ))).PosSemidef) →
        EqEqCell_C1_BOTH_Z_REL ctx' →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC2 : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest))
        (ctx : QuantumContext (Fin rest))
        (UA UB : QMat) (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1)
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
        (∀ ρ : CMatrix (Bus (Fin rest)) (Bus (Fin rest)),
          (Classification.partialTranspose (partialTraceRight
            (localCircuit wordLetters' * (ctx'.ω.matrix ⊗ₖ ρ) * (localCircuit wordLetters')ᴴ))).PosSemidef →
          (Classification.partialTranspose (partialTraceRight
            (localCircuit wordLetters * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit wordLetters)ᴴ))).PosSemidef) →
        EqEqCell_C2_ONE_NON_Z_REL ctx' →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC3 : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest))
        (ctx : QuantumContext (Fin rest))
        (UA UB : QMat) (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1)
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
        (∀ ρ : CMatrix (Bus (Fin rest)) (Bus (Fin rest)),
          (Classification.partialTranspose (partialTraceRight
            (localCircuit wordLetters' * (ctx'.ω.matrix ⊗ₖ ρ) * (localCircuit wordLetters')ᴴ))).PosSemidef →
          (Classification.partialTranspose (partialTraceRight
            (localCircuit wordLetters * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit wordLetters)ᴴ))).PosSemidef) →
        EqEqCell_C3_BOTH_NON_Z_REL ctx' →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, wordLetters, temporalLetters, hOrder, hω, hW, hD, hT, hDword,
    hReidx, hOut⟩ := quantum_model_to_context_with_temporal_word kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨hNotB1, hLe2⟩ := hStrictLe2 rest hrest e ctx hOrder hω hReidx
  have hChart := upstreamEqEqChart_of_raw_r3_le2 m ctx hω hNotB1 hLe2 hr3 hIdA hIdB
  obtain ⟨UA, UB, hUA, hUB, hEqCtx', hW', hD', hT', hDword', hPPTBack⟩ :=
    eqEq_context_of_upstream_chart ctx hChart wordLetters temporalLetters hW hD hT hDword
  let ctx' := ctxConjLocalAB_r3 ctx UA UB hUA hUB
  rcases eq_eq_three_clock_cells_exhaustive ctx' with hc1 | hc2 | hc3
  · exact hC1 rest hrest e ctx UA UB hUA hUB wordLetters temporalLetters
      hEqCtx' hOrder hω hW hD hT hDword hReidx hW' hD' hT' hDword' hOut hPPTBack hc1
  · exact hC2 rest hrest e ctx UA UB hUA hUB wordLetters temporalLetters
      hEqCtx' hOrder hω hW hD hT hDword hReidx hW' hD' hT' hDword' hOut hPPTBack hc2
  · exact hC3 rest hrest e ctx UA UB hUA hUB wordLetters temporalLetters
      hEqCtx' hOrder hω hW hD hT hDword hReidx hW' hD' hT' hDword' hOut hPPTBack hc3

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFinitePartition

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3EqMatchCloseAll
open HeadlineShadowGQuantumB2R3EqEqMatchCloseAll
open HeadlineShadowGQuantumB2R3EqEqFibreElim
open HeadlineShadowGQuantumB2R3EqEqPrefixFibreRigidity
open HeadlineShadowGQuantumB2R3EqEqRank1AndDispatchClose
open HeadlineShadowGQuantumB2R3EqEqUpstreamAndUniformWordClose
open HeadlineShadowGQuantumB2R3EqEqFinitePartition

/-- **Short-Name Top-Level Export of Frozen 3-Cell Partition for `V2.V.ROWS.Q.3.EQ_EQ`:** -/
theorem eq_eq_3cell_partition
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
        EqEqCell_C1_BOTH_Z_REL ctx' →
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
        EqEqCell_C2_ONE_NON_Z_REL ctx' →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC3 : ∀ (rest : ℕ) (hrest : 0 < rest),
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
        EqEqCell_C3_BOTH_NON_Z_REL ctx' →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  quantum_strict_b2_r3_eq_eq_exhaustive_clock_partition
    kappa m hBase hShadow hBg hr3 hIdA hIdB hStrictLe2 hC1 hC2 hC3

end SixBirdsQGGR.Verdict
