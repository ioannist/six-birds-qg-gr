import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell1Close

/-!
# Frozen 4-Cell Edge-Count × Clock-Regime Finite Exhaustive Partition for `V2.V.ROWS.Q.3.EQ_TILTED`
(`EQ_TILTED_EDGE_REGIME_4CELL_V2`)

Imports ONLY frozen Module `#221` (`HeadlineShadowGQuantumB2R3EqTiltedCell1Close.lean`)
with ZERO edits to any frozen upstream file and ZERO extra axioms.

Absorbs BOTH unconditionally closed sectors directly inside the partition theorem:
- `17 ≤ h.edgeCount` (discharged via frozen `#204` `false_of_eq_tilted_edgeCount_ge17`), AND
- `C1_REGIME3_GENERIC` (`1 ≤ h.edgeCount ≤ 16 ∧ ¬ ClockP00 ∧ ¬ ClockP11 ∧ ¬ ClockP01`,
  discharged unconditionally via frozen `#221` `eq_tilted_cell1_close` / `eq_tilted_3cells_remaining`),

and refines the remaining open `C4_REGIME3_ADV` clock regime along the word-independent matching-graph
edge-count invariant `h.edgeCount = 1` vs `2 ≤ h.edgeCount ≤ 16` into 4 pairwise-disjoint,
word-independent open cells covering 100% of the exact original `V2.V.ROWS.Q.3.EQ_TILTED` domain:
- `C2_REGIME2_V2`:            `1 ≤ h.edgeCount ≤ 16 ∧ ((ClockP00 ctx ∧ ¬ ClockP11 ctx) ∨ (¬ ClockP00 ctx ∧ ClockP11 ctx))`
- `C3_REGIME4_V2`:            `1 ≤ h.edgeCount ≤ 16 ∧ ClockP00 ctx ∧ ClockP11 ctx`
- `C4A_REGIME3_ADV_EDGE1`:    `h.edgeCount = 1 ∧ ¬ ClockP00 ctx ∧ ¬ ClockP11 ctx ∧ ClockP01 ctx`
- `C4B_REGIME3_ADV_EDGE2_16`: `2 ≤ h.edgeCount ≤ 16 ∧ ¬ ClockP00 ctx ∧ ¬ ClockP11 ctx ∧ ClockP01 ctx`

Mathematical separation between `C4A` and `C4B`:
- On `C4B` (`2 ≤ h.edgeCount ≤ 16`), a second disjoint edge `{w, z}` supplies a direct one-step
  `Gᴴ * D * G` population-difference kill (`pop_iu - pop_iv = ± 2 H_{wz} m_y ≠ 0`) eliminating
  the `Br2` Clifford-SWAP branch unconditionally without word-length support-locking.
- On `C4A` (`h.edgeCount = 1`), no second edge exists, so `Br2` is eliminated instead by the
  single-edge kernel support-locking invariant (`GA * W` on `|α_+⟩⟨α_-| ∈ ker_T`) while
  `ZeroOffPhaseA` closes directly to `IsPPT`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2R3EqMatchCloseAll
open HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose
open HeadlineShadowGQuantumB2R3EqTiltedFinitePartition
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

section EqTiltedEdgeRegime4CellPartition

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Open cell `C2_REGIME2_V2`: `1 ≤ edgeCount ≤ 16`, exactly one of `LA 0`, `LA 1` preserves `ℂ • Z`. -/
def EqTiltedCell_C2_REGIME2_V2
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx) : Prop :=
  1 ≤ h.edgeCount ∧ h.edgeCount ≤ 16 ∧
    ((ClockP00 ctx ∧ ¬ ClockP11 ctx) ∨ (¬ ClockP00 ctx ∧ ClockP11 ctx))

/-- Open cell `C3_REGIME4_V2`: `1 ≤ edgeCount ≤ 16`, both `LA 0` and `LA 1` preserve `ℂ • Z`. -/
def EqTiltedCell_C3_REGIME4_V2
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx) : Prop :=
  1 ≤ h.edgeCount ∧ h.edgeCount ≤ 16 ∧ ClockP00 ctx ∧ ClockP11 ctx

/-- Open cell `C4A_REGIME3_ADV_EDGE1`: `edgeCount = 1` in adversarial Regime 3 (`¬P00 ∧ ¬P11 ∧ P01`). -/
def EqTiltedCell_C4A_REGIME3_ADV_EDGE1
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx) : Prop :=
  h.edgeCount = 1 ∧ ¬ ClockP00 ctx ∧ ¬ ClockP11 ctx ∧ ClockP01 ctx

/-- Open cell `C4B_REGIME3_ADV_EDGE2_16`: `2 ≤ edgeCount ≤ 16` in adversarial Regime 3 (`¬P00 ∧ ¬P11 ∧ P01`). -/
def EqTiltedCell_C4B_REGIME3_ADV_EDGE2_16
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx) : Prop :=
  2 ≤ h.edgeCount ∧ h.edgeCount ≤ 16 ∧ ¬ ClockP00 ctx ∧ ¬ ClockP11 ctx ∧ ClockP01 ctx

/-- Exact exhaustive split of `EqTiltedCell_C4_REGIME3_ADV` into `C4A` (`edgeCount = 1`) and
`C4B` (`2 ≤ edgeCount ≤ 16`). -/
theorem eq_tilted_c4_edge_split
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hC4 : EqTiltedCell_C4_REGIME3_ADV ctx h) :
    EqTiltedCell_C4A_REGIME3_ADV_EDGE1 ctx h ∨ EqTiltedCell_C4B_REGIME3_ADV_EDGE2_16 ctx h := by
  rcases hC4 with ⟨hGe1, hLe16, h00, h11, h01⟩
  by_cases h1 : h.edgeCount = 1
  · exact Or.inl ⟨h1, h00, h11, h01⟩
  · exact Or.inr ⟨by omega, hLe16, h00, h11, h01⟩

/-- Pairwise disjointness of all 4 open cells in `EQ_TILTED_EDGE_REGIME_4CELL_V2`. -/
theorem eq_tilted_edge_regime_4cells_pairwise_disjoint
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx) :
    ¬ (EqTiltedCell_C2_REGIME2_V2 ctx h ∧ EqTiltedCell_C3_REGIME4_V2 ctx h) ∧
    ¬ (EqTiltedCell_C2_REGIME2_V2 ctx h ∧ EqTiltedCell_C4A_REGIME3_ADV_EDGE1 ctx h) ∧
    ¬ (EqTiltedCell_C2_REGIME2_V2 ctx h ∧ EqTiltedCell_C4B_REGIME3_ADV_EDGE2_16 ctx h) ∧
    ¬ (EqTiltedCell_C3_REGIME4_V2 ctx h ∧ EqTiltedCell_C4A_REGIME3_ADV_EDGE1 ctx h) ∧
    ¬ (EqTiltedCell_C3_REGIME4_V2 ctx h ∧ EqTiltedCell_C4B_REGIME3_ADV_EDGE2_16 ctx h) ∧
    ¬ (EqTiltedCell_C4A_REGIME3_ADV_EDGE1 ctx h ∧ EqTiltedCell_C4B_REGIME3_ADV_EDGE2_16 ctx h) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨_, _, ⟨_, h11⟩ | ⟨h00, _⟩⟩, ⟨_, _, h0, h1⟩⟩
    · exact h11 h1
    · exact h00 h0
  · rintro ⟨⟨_, _, ⟨h0, _⟩ | ⟨_, h1⟩⟩, ⟨_, h00, h11, _⟩⟩
    · exact h00 h0
    · exact h11 h1
  · rintro ⟨⟨_, _, ⟨h0, _⟩ | ⟨_, h1⟩⟩, ⟨_, _, h00, h11, _⟩⟩
    · exact h00 h0
    · exact h11 h1
  · rintro ⟨⟨_, _, h0, _⟩, ⟨_, h00, _, _⟩⟩
    exact h00 h0
  · rintro ⟨⟨_, _, h0, _⟩, ⟨_, _, h00, _, _⟩⟩
    exact h00 h0
  · rintro ⟨⟨h1, _, _, _⟩, ⟨h2, _, _, _, _⟩⟩
    omega

/-- **FROZEN 4-CELL EDGE-COUNT × CLOCK-REGIME EXHAUSTIVE PARTITION FOR `V2.V.ROWS.Q.3.EQ_TILTED`:**
Absorbs already-closed `17 ≤ edgeCount` (`#204`) and `C1_REGIME3_GENERIC` (`#221`) unconditionally
via `eq_tilted_3cells_remaining`, and returns the full native `1/100, 1/1000` No-GIE exclusion on
the exact original `V2.V.ROWS.Q.3.EQ_TILTED` domain from whole-cell returns on the 4 disjoint open
cells `{C2_REGIME2_V2, C3_REGIME4_V2, C4A_REGIME3_ADV_EDGE1, C4B_REGIME3_ADV_EDGE2_16}`. -/
theorem eq_tilted_edge_regime_4cell_partition
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hEqTilted : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        Nonempty (EquatorialTiltedMatchingContext ctx))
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
        EqTiltedCell_C2_REGIME2_V2 ctx h →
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
        EqTiltedCell_C3_REGIME4_V2 ctx h →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC4A : ∀ (rest : ℕ) (hrest : 0 < rest),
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
        EqTiltedCell_C4A_REGIME3_ADV_EDGE1 ctx h →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC4B : ∀ (rest : ℕ) (hrest : 0 < rest),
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
        EqTiltedCell_C4B_REGIME3_ADV_EDGE2_16 ctx h →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine eq_tilted_3cells_remaining kappa m hBase hShadow hBg hEqTilted hC2 hC3 ?_
  intro rest hrest e ctx wordLetters temporalLetters h hLayout hω hWmem hTmem hWT hTD hCirc hOut hC4
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  rcases eq_tilted_c4_edge_split ctx h hC4 with h4a | h4b
  · exact hC4A rest hrest e ctx wordLetters temporalLetters h hLayout hω hWmem hTmem hWT hTD hCirc hOut h4a
  · exact hC4B rest hrest e ctx wordLetters temporalLetters h hLayout hω hWmem hTmem hWT hTD hCirc hOut h4b

end EqTiltedEdgeRegime4CellPartition

end SixBirdsQGGR.Verdict
