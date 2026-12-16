import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedAlternatingWordClose

/-!
# Lean-Proved Word-Independent 4-Cell Finite Exhaustive Partition for `V2.V.ROWS.Q.3.EQ_TILTED`

Imports ONLY frozen Module #204 (`HeadlineShadowGQuantumB2R3EqTiltedAlternatingWordClose.lean`)
with ZERO edits to any frozen upstream module and ZERO extra axioms.

Establishes a frozen, word-independent, pairwise-disjoint 4-cell exhaustive clock-regime partition
on the exact original `V2.V.ROWS.Q.3.EQ_TILTED` domain (NO `IsPureChoiA`, NO `hCtx` disjuncts):
- `C1_REGIME3_GENERIC`: `1 ≤ h.edgeCount ≤ 16 ∧ ¬ ClockP00 ctx ∧ ¬ ClockP11 ctx ∧ ¬ ClockP01 ctx`
- `C2_REGIME2`:         `1 ≤ h.edgeCount ≤ 16 ∧ ((ClockP00 ctx ∧ ¬ ClockP11 ctx) ∨ (¬ ClockP00 ctx ∧ ClockP11 ctx))`
- `C3_REGIME4`:         `1 ≤ h.edgeCount ≤ 16 ∧ ClockP00 ctx ∧ ClockP11 ctx`
- `C4_REGIME3_ADV`:     `1 ≤ h.edgeCount ≤ 16 ∧ ¬ ClockP00 ctx ∧ ¬ ClockP11 ctx ∧ ClockP01 ctx`

All cases with `17 ≤ h.edgeCount` are already discharged unconditionally inside this theorem via
`false_of_eq_tilted_edgeCount_ge17` (Module #204). Supplying checked whole-cell returns on the
four cells closes `V2.V.ROWS.Q.3.EQ_TILTED` unconditionally at the original `1/100, 1/1000`
thresholds.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedFinitePartition

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3EqMatchCloseAll
open HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose
open HeadlineShadowGQuantumB2R3EqTiltedAlternatingWordClose
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private edgeCount_pos from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll

private abbrev Bus (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Clock proportionality predicate `P00`: `(LA 0)ᴴ Z (LA 0) ∈ ℂ • Z`. -/
def ClockP00 (ctx : QuantumContext B) : Prop :=
  ∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w • pauliZ

/-- Clock proportionality predicate `P11`: `(LA 1)ᴴ Z (LA 1) ∈ ℂ • Z`. -/
def ClockP11 (ctx : QuantumContext B) : Prop :=
  ∃ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ

/-- Clock cross-proportionality predicate `P01`: `(LA 0)ᴴ Z (LA 1) ∈ ℂ • Z`. -/
def ClockP01 (ctx : QuantumContext B) : Prop :=
  ∃ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ

/-- Cell `C1_REGIME3_GENERIC`: `1 ≤ edgeCount ≤ 16`, neither `LA 0` nor `LA 1` preserves `ℂ • Z`,
and `(LA 0)ᴴ Z (LA 1) ∉ ℂ • Z`. -/
def EqTiltedCell_C1_REGIME3_GENERIC
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx) : Prop :=
  1 ≤ h.edgeCount ∧ h.edgeCount ≤ 16 ∧ ¬ ClockP00 ctx ∧ ¬ ClockP11 ctx ∧ ¬ ClockP01 ctx

/-- Cell `C2_REGIME2`: `1 ≤ edgeCount ≤ 16`, exactly one of `LA 0`, `LA 1` preserves `ℂ • Z`. -/
def EqTiltedCell_C2_REGIME2
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx) : Prop :=
  1 ≤ h.edgeCount ∧ h.edgeCount ≤ 16 ∧
    ((ClockP00 ctx ∧ ¬ ClockP11 ctx) ∨ (¬ ClockP00 ctx ∧ ClockP11 ctx))

/-- Cell `C3_REGIME4`: `1 ≤ edgeCount ≤ 16`, both `LA 0` and `LA 1` preserve `ℂ • Z`. -/
def EqTiltedCell_C3_REGIME4
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx) : Prop :=
  1 ≤ h.edgeCount ∧ h.edgeCount ≤ 16 ∧ ClockP00 ctx ∧ ClockP11 ctx

/-- Cell `C4_REGIME3_ADV`: `1 ≤ edgeCount ≤ 16`, neither `LA 0` nor `LA 1` preserves `ℂ • Z`,
and `(LA 0)ᴴ Z (LA 1) ∈ ℂ • Z`. -/
def EqTiltedCell_C4_REGIME3_ADV
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx) : Prop :=
  1 ≤ h.edgeCount ∧ h.edgeCount ≤ 16 ∧ ¬ ClockP00 ctx ∧ ¬ ClockP11 ctx ∧ ClockP01 ctx

/-- **Exhaustiveness of the 4 Word-Independent Clock Cells (with `17 ≤ edgeCount` Already Discharged):**
Every `EquatorialTiltedMatchingContext ctx` satisfies at least one of the four clock cells. -/
theorem eq_tilted_four_clock_cells_exhaustive
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx) :
    EqTiltedCell_C1_REGIME3_GENERIC ctx h ∨
    EqTiltedCell_C2_REGIME2 ctx h ∨
    EqTiltedCell_C3_REGIME4 ctx h ∨
    EqTiltedCell_C4_REGIME3_ADV ctx h := by
  have hPos : 1 ≤ h.edgeCount := edgeCount_pos h
  have hLe16 : h.edgeCount ≤ 16 := by
    by_contra hGt
    have hGe17 : 17 ≤ h.edgeCount := by omega
    exact false_of_eq_tilted_edgeCount_ge17 ctx h hGe17
  by_cases h00 : ClockP00 ctx
  · by_cases h11 : ClockP11 ctx
    · exact Or.inr (Or.inr (Or.inl ⟨hPos, hLe16, h00, h11⟩))
    · exact Or.inr (Or.inl ⟨hPos, hLe16, Or.inl ⟨h00, h11⟩⟩)
  · by_cases h11 : ClockP11 ctx
    · exact Or.inr (Or.inl ⟨hPos, hLe16, Or.inr ⟨h00, h11⟩⟩)
    · by_cases h01 : ClockP01 ctx
      · exact Or.inr (Or.inr (Or.inr ⟨hPos, hLe16, h00, h11, h01⟩))
      · exact Or.inl ⟨hPos, hLe16, h00, h11, h01⟩

/-- **Pairwise Disjointness of the 4 Word-Independent Clock Cells:** -/
theorem eq_tilted_four_clock_cells_pairwise_disjoint
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx) :
    ¬ (EqTiltedCell_C1_REGIME3_GENERIC ctx h ∧ EqTiltedCell_C2_REGIME2 ctx h) ∧
    ¬ (EqTiltedCell_C1_REGIME3_GENERIC ctx h ∧ EqTiltedCell_C3_REGIME4 ctx h) ∧
    ¬ (EqTiltedCell_C1_REGIME3_GENERIC ctx h ∧ EqTiltedCell_C4_REGIME3_ADV ctx h) ∧
    ¬ (EqTiltedCell_C2_REGIME2 ctx h ∧ EqTiltedCell_C3_REGIME4 ctx h) ∧
    ¬ (EqTiltedCell_C2_REGIME2 ctx h ∧ EqTiltedCell_C4_REGIME3_ADV ctx h) ∧
    ¬ (EqTiltedCell_C3_REGIME4 ctx h ∧ EqTiltedCell_C4_REGIME3_ADV ctx h) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨_, _, h00, h11, _⟩, ⟨_, _, ⟨h0, _⟩ | ⟨_, h1⟩⟩⟩
    · exact h00 h0
    · exact h11 h1
  · rintro ⟨⟨_, _, h00, _, _⟩, ⟨_, _, h0, _⟩⟩
    exact h00 h0
  · rintro ⟨⟨_, _, _, _, h01⟩, ⟨_, _, _, _, h01'⟩⟩
    exact h01 h01'
  · rintro ⟨⟨_, _, ⟨_, h11⟩ | ⟨h00, _⟩⟩, ⟨_, _, h0, h1⟩⟩
    · exact h11 h1
    · exact h00 h0
  · rintro ⟨⟨_, _, ⟨h0, _⟩ | ⟨_, h1⟩⟩, ⟨_, _, h00, h11, _⟩⟩
    · exact h00 h0
    · exact h11 h1
  · rintro ⟨⟨_, _, h0, _⟩, ⟨_, _, h00, _, _⟩⟩
    exact h00 h0

/-- **Frozen Exhaustive 4-Cell Partition Return for `V2.V.ROWS.Q.3.EQ_TILTED`:**
On the exact original `V2.V.ROWS.Q.3.EQ_TILTED` domain (matching
`quantum_strict_b2_r3_eq_tilted_pureChoiA_not_gie` with NO `IsPureChoiA` and NO `hCtx` disjuncts),
discharging the four word-independent clock cells `C1_REGIME3_GENERIC`, `C2_REGIME2`,
`C3_REGIME4`, and `C4_REGIME3_ADV` yields the full unconditional native exclusion
`¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`. -/
theorem quantum_strict_b2_r3_eq_tilted_exhaustive_clock_partition
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hEqTilted : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        Nonempty (EquatorialTiltedMatchingContext ctx))
    (hC1 : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (h : EquatorialTiltedMatchingContext ctx),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        partialTraceRight
          (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
          (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
        EqTiltedCell_C1_REGIME3_GENERIC ctx h →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC2 : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (h : EquatorialTiltedMatchingContext ctx),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        partialTraceRight
          (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
          (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
        EqTiltedCell_C2_REGIME2 ctx h →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC3 : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (h : EquatorialTiltedMatchingContext ctx),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        partialTraceRight
          (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
          (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
        EqTiltedCell_C3_REGIME4 ctx h →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC4 : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (h : EquatorialTiltedMatchingContext ctx),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        partialTraceRight
          (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
          (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
        EqTiltedCell_C4_REGIME3_ADV ctx h →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, wordLetters, temporalLetters, hLayout, hω, hWmem, hTmem,
      hWT, hTD, hCirc, hOut⟩ :=
    quantum_model_to_context_with_temporal_letters kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h⟩ := hEqTilted rest hrest e ctx hLayout hω hCirc
  rcases eq_tilted_four_clock_cells_exhaustive ctx h with hc1 | hc2 | hc3 | hc4
  · exact hC1 rest hrest e ctx wordLetters temporalLetters h hLayout hω hWmem hTmem hWT hTD hCirc hOut hc1
  · exact hC2 rest hrest e ctx wordLetters temporalLetters h hLayout hω hWmem hTmem hWT hTD hCirc hOut hc2
  · exact hC3 rest hrest e ctx wordLetters temporalLetters h hLayout hω hWmem hTmem hWT hTD hCirc hOut hc3
  · exact hC4 rest hrest e ctx wordLetters temporalLetters h hLayout hω hWmem hTmem hWT hTD hCirc hOut hc4

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedFinitePartition

namespace SixBirdsQGGR.Verdict

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2R3EqMatchCloseAll
open HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose
open HeadlineShadowGQuantumB2R3EqTiltedFinitePartition
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

/-- **Frozen Exhaustive 4-Cell Partition Return for `V2.V.ROWS.Q.3.EQ_TILTED`:**
On the exact original `V2.V.ROWS.Q.3.EQ_TILTED` domain (matching
`quantum_strict_b2_r3_eq_tilted_pureChoiA_not_gie` with NO `IsPureChoiA` and NO `hCtx` disjuncts),
discharging the four word-independent clock cells `C1_REGIME3_GENERIC`, `C2_REGIME2`,
`C3_REGIME4`, and `C4_REGIME3_ADV` yields the full unconditional native exclusion
`¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`. -/
theorem eq_tilted_4cell_partition
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hEqTilted : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        Nonempty (EquatorialTiltedMatchingContext ctx))
    (hC1 : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (h : EquatorialTiltedMatchingContext ctx),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        partialTraceRight
          (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
          (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
        EqTiltedCell_C1_REGIME3_GENERIC ctx h →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC2 : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (h : EquatorialTiltedMatchingContext ctx),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        partialTraceRight
          (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
          (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
        EqTiltedCell_C2_REGIME2 ctx h →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC3 : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (h : EquatorialTiltedMatchingContext ctx),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        partialTraceRight
          (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
          (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
        EqTiltedCell_C3_REGIME4 ctx h →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC4 : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (h : EquatorialTiltedMatchingContext ctx),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        partialTraceRight
          (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
          (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
        EqTiltedCell_C4_REGIME3_ADV ctx h →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  quantum_strict_b2_r3_eq_tilted_exhaustive_clock_partition
    kappa m hBase hShadow hBg hEqTilted hC1 hC2 hC3 hC4

end SixBirdsQGGR.Verdict
