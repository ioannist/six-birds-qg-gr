import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1PosReadoutCert

/-!
# Lean-Proved Word-Independent 3-Cell Finite Exhaustive Partition for `V2.V.ROWS.Q.1B`

Imports ONLY frozen verified module `HeadlineShadowGQuantumB2NativeR1PosReadoutCert.lean` with ZERO
edits to any frozen upstream module and ZERO extra axioms.

Authored strictly after inspecting the saved read-only `six-birds-graph` query outputs
(`physics_atlas/wp5_mediation/r1_1b1c_sbg_diagnosis/sbg_status.json` and `sbg_search_cone.json`).

Constructs `(H, hH, hd, hn, hk)` directly from `(quantum_shadow_dichotomy ctx).resolve_left hNotB1`
using ONLY `hStrictExtracted : ∀ ..., ¬ IsDiagonalB1 ctx` (exact match to Codex-approved `II`),
takes the one-pure product matter preparation `m.point.matter.matrix = σ ⊗ₖ τ` directly on `m`
(BOTH orientations `(σ.det = 0 ∧ τ.det ≠ 0) ∨ (σ.det ≠ 0 ∧ τ.det = 0)`), unconditionally discharges:
- 100% of Alice- or Bob-eigenbasis-controlled terminals (`IsAliceEigenControlledT ∨ IsBobEigenControlledT`),
- 100% of unitary-dressed terminals (`ctx.T = V ⊗ₖ U`), and
- Quadrant 4 (`AllDiagShiftedPPT1B ctx ∧ AllDecoupledZeroPhase1B ctx H`)
via frozen `HeadlineShadowGQuantumB2NativeR1PosReadoutCert`, and partitions the entire remaining
`V2.V.ROWS.Q.1B` domain into THREE pairwise-disjoint, word-independent cells:
- `R1_1B_C1_DIAG_PPT_NONZERO_PHASE`: `AllDiagShiftedPPT1B ctx ∧ ¬ AllDecoupledZeroPhase1B ctx H`
- `R1_1B_C2_DIAG_ENT_ZERO_PHASE`:    `¬ AllDiagShiftedPPT1B ctx ∧ AllDecoupledZeroPhase1B ctx H`
- `R1_1B_C3_DIAG_ENT_NONZERO_PHASE`: `¬ AllDiagShiftedPPT1B ctx ∧ ¬ AllDecoupledZeroPhase1B ctx H`
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1BFinitePartition

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR1PositiveCone
open HeadlineShadowGQuantumB2NativeR1SepClockBoundary
open HeadlineShadowGQuantumB2NativeR1LiteralPolytope
open HeadlineShadowGQuantumB2NativeR1PosReadoutCert
open HeadlineShadowGQuantumB2R3EqEqFibreElim

private abbrev Label (B : Type) := Qubit × B
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Word-independent unitary-dressed terminal predicate: `ctx.T = V ⊗ₖ U` for unitaries `V, U`. -/
def IsUnitaryDressedT1B (ctx : QuantumContext B) : Prop :=
  ∃ (V : Matter) (U : BusMat B),
    (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧ (Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧ ctx.T = V ⊗ₖ U

/-- Word-independent diagonal shifted-PPT predicate at the literal `11/1000 = 1/100 + 1/1000` threshold. -/
def AllDiagShiftedPPT1B (ctx : QuantumContext B) : Prop :=
  ∀ i : Label B,
    (terminalPT ctx (Matrix.single i i (1 : ℂ)) + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef

/-- Word-independent decoupled-sector zero-phase predicate on `(ctx, H)`. -/
def AllDecoupledZeroPhase1B (ctx : QuantumContext B) (H : BusMat B) : Prop :=
  ∀ (f : Label B → ℂ) (Ktilde : Matter),
    (∀ i, f i = 1 ∨ f i = -1) →
    Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
    reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
    (∀ i j : Label B, f i ≠ f j → H i j = 0) →
    ∀ (s : ℂ), (s = 1 ∨ s = -1) →
      sectorH H f s ≠ 0 → terminalPT ctx (embedSectorPhase H f s) = 0

/-- Cell `R1_1B_C1_DIAG_PPT_NONZERO_PHASE`: every basis diagonal is shifted-PPT at `11/1000`, and
some decoupled sector has nonzero `terminalPT ctx (embedSectorPhase H f s)`. -/
def CellR1_1B_C1_DIAG_PPT_NONZERO_PHASE (ctx : QuantumContext B) (H : BusMat B) : Prop :=
  AllDiagShiftedPPT1B ctx ∧ ¬ AllDecoupledZeroPhase1B ctx H

/-- Cell `R1_1B_C2_DIAG_ENT_ZERO_PHASE`: some basis diagonal violates `11/1000`-shifted PPT, and
every decoupled sector phase vanishes. -/
def CellR1_1B_C2_DIAG_ENT_ZERO_PHASE (ctx : QuantumContext B) (H : BusMat B) : Prop :=
  ¬ AllDiagShiftedPPT1B ctx ∧ AllDecoupledZeroPhase1B ctx H

/-- Cell `R1_1B_C3_DIAG_ENT_NONZERO_PHASE`: some basis diagonal violates `11/1000`-shifted PPT, and
some decoupled sector phase is nonzero. -/
def CellR1_1B_C3_DIAG_ENT_NONZERO_PHASE (ctx : QuantumContext B) (H : BusMat B) : Prop :=
  ¬ AllDiagShiftedPPT1B ctx ∧ ¬ AllDecoupledZeroPhase1B ctx H

/-- **Pairwise Disjointness of the 3 Word-Independent `1B` Cells:** -/
theorem r1_1b_three_cells_pairwise_disjoint (ctx : QuantumContext B) (H : BusMat B) :
    ¬ (CellR1_1B_C1_DIAG_PPT_NONZERO_PHASE ctx H ∧ CellR1_1B_C2_DIAG_ENT_ZERO_PHASE ctx H) ∧
    ¬ (CellR1_1B_C1_DIAG_PPT_NONZERO_PHASE ctx H ∧ CellR1_1B_C3_DIAG_ENT_NONZERO_PHASE ctx H) ∧
    ¬ (CellR1_1B_C2_DIAG_ENT_ZERO_PHASE ctx H ∧ CellR1_1B_C3_DIAG_ENT_NONZERO_PHASE ctx H) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨hD, _⟩, ⟨hND, _⟩⟩; exact hND hD
  · rintro ⟨⟨hD, _⟩, ⟨hND, _⟩⟩; exact hND hD
  · rintro ⟨⟨_, hZ⟩, ⟨_, hNZ⟩⟩; exact hNZ hZ

/-- **Frozen Exhaustive 3-Cell Partition Return for `V2.V.ROWS.Q.1B` (Dichotomy-Constructed `H`):**
Takes the one-pure product matter preparation `m.point.matter.matrix = σ ⊗ₖ τ` directly on `m`
(BOTH orientations, ALL admitted words, ALL bus sizes `|B| ≥ 1`, strictly covering `|B| ≥ 2`) and
ONLY `hStrictExtracted : ∀ ..., ¬ IsDiagonalB1 ctx`. Unconditionally discharges eigenbasis-controlled
terminals, unitary-dressed terminals, and `AllDiagShiftedPPT1B ∧ AllDecoupledZeroPhase1B`. -/
theorem quantum_strict_b2_r1_1b_exhaustive_3cell_partition
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hProd : m.point.matter.matrix = σ ⊗ₖ τ)
    (hOri : (σ.det = 0 ∧ τ.det ≠ 0) ∨ (σ.det ≠ 0 ∧ τ.det = 0))
    (hStrictExtracted : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Label (Fin rest)),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e →
        ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        ¬ IsDiagonalB1 ctx)
    (hC1 : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Label (Fin rest)),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (K : Matter) (f : Label (Fin rest) → ℂ) (H : BusMat (Fin rest)),
        m.core.order = .shared rest e →
        ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        ¬ IsAliceEigenControlledT σ ctx.T →
        ¬ IsBobEigenControlledT τ ctx.T →
        ¬ IsUnitaryDressedT1B ctx →
        (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
        K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
        (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
          (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
          terminalMatter ctx (m.point.mediator.reindex e).matrix →
        CellR1_1B_C1_DIAG_PPT_NONZERO_PHASE ctx H →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC2 : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Label (Fin rest)),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (K : Matter) (f : Label (Fin rest) → ℂ) (H : BusMat (Fin rest)),
        m.core.order = .shared rest e →
        ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        ¬ IsAliceEigenControlledT σ ctx.T →
        ¬ IsBobEigenControlledT τ ctx.T →
        ¬ IsUnitaryDressedT1B ctx →
        (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
        K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
        (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
          (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
          terminalMatter ctx (m.point.mediator.reindex e).matrix →
        CellR1_1B_C2_DIAG_ENT_ZERO_PHASE ctx H →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC3 : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Label (Fin rest)),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (K : Matter) (f : Label (Fin rest) → ℂ) (H : BusMat (Fin rest)),
        m.core.order = .shared rest e →
        ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        ¬ IsAliceEigenControlledT σ ctx.T →
        ¬ IsBobEigenControlledT τ ctx.T →
        ¬ IsUnitaryDressedT1B ctx →
        (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
        K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
        (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
          (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
          terminalMatter ctx (m.point.mediator.reindex e).matrix →
        CellR1_1B_C3_DIAG_ENT_NONZERO_PHASE ctx H →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have _ := hOri
  obtain ⟨rest, hrest, e, ctx, wordLetters, temporalLetters,
    hOrder, hω, hWordMem, hTempMem, hWordEq, hTempEq, hT, hOutEq⟩ :=
    quantum_model_to_context_with_temporal_word kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  have hProdCtx : ctx.ω.matrix = σ ⊗ₖ τ := by rw [hω]; exact hProd
  by_cases hA : IsAliceEigenControlledT σ ctx.T
  · exact quantum_strict_b2_r1_not_gie_of_aliceEigenControlled_T m e ctx hOutEq.symm σ τ hσ hτ hProdCtx hA
  · by_cases hBc : IsBobEigenControlledT τ ctx.T
    · exact quantum_strict_b2_r1_not_gie_of_bobEigenControlled_T m e ctx hOutEq.symm σ τ hσ hτ hProdCtx hBc
    · have hNotB1 := hStrictExtracted rest hrest e ctx wordLetters temporalLetters
        hOrder hω hWordMem hTempMem hWordEq hTempEq hT
      obtain ⟨H, hH, hd, hn, _, hk, _⟩ := (quantum_shadow_dichotomy ctx).resolve_left hNotB1
      by_cases hU : IsUnitaryDressedT1B ctx
      · obtain ⟨V, U, hV, hUu, hTeq⟩ := hU
        exact quantum_strict_b2_r1_not_gie_of_unitaryDressed_T
          kappa m hB hG hBg e hOrder ctx hω hT V hV U hUu hTeq H hH hd hn hk
      · obtain ⟨K, f, hf, hOpp, hK, hComm, hSq, hCompare⟩ :=
          ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
        by_cases hD : AllDiagShiftedPPT1B ctx
        · by_cases hZ : AllDecoupledZeroPhase1B ctx H
          · exact quantum_strict_b2_r1_all_bus_not_gie_of_zeroPhaseCoupling
              kappa m hB hG hBg e hOrder ctx hω hT wordLetters temporalLetters
              hWordMem hTempMem hWordEq H hH hd hn hk (m.point.mediator.reindex e) hOutEq.symm
              (fun f' Ktilde' hf' hKh' hKsq' hKcomm' hCmp' hDec' s hs =>
                ⟨fun i => hD i.1, fun hHsNe => hZ f' Ktilde' hf' hKh' hKsq' hKcomm' hCmp' hDec' s hs hHsNe⟩)
          · exact hC1 rest hrest e ctx wordLetters temporalLetters K f H
              hOrder hω hWordMem hTempMem hWordEq hTempEq hT
              hA hBc hU hf hOpp hK hComm hSq hCompare hH hd hn hk hOutEq.symm ⟨hD, hZ⟩
        · by_cases hZ : AllDecoupledZeroPhase1B ctx H
          · exact hC2 rest hrest e ctx wordLetters temporalLetters K f H
              hOrder hω hWordMem hTempMem hWordEq hTempEq hT
              hA hBc hU hf hOpp hK hComm hSq hCompare hH hd hn hk hOutEq.symm ⟨hD, hZ⟩
          · exact hC3 rest hrest e ctx wordLetters temporalLetters K f H
              hOrder hω hWordMem hTempMem hWordEq hTempEq hT
              hA hBc hU hf hOpp hK hComm hSq hCompare hH hd hn hk hOutEq.symm ⟨hD, hZ⟩

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1BFinitePartition

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR1PosReadoutCert
open HeadlineShadowGQuantumB2NativeR1BFinitePartition

/-- **Short-Name Top-Level Export of Frozen 3-Cell Partition for `V2.V.ROWS.Q.1B`:** -/
theorem r1_1b_3cell_partition
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (σ τ : CMatrix Qubit Qubit) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hProd : m.point.matter.matrix = σ ⊗ₖ τ)
    (hOri : (σ.det = 0 ∧ τ.det ≠ 0) ∨ (σ.det ≠ 0 ∧ τ.det = 0))
    (hStrictExtracted : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e →
        ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        ¬ IsDiagonalB1 ctx)
    (hC1 : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (K : CMatrix Path Path) (f : Qubit × Fin rest → ℂ)
        (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)),
        m.core.order = .shared rest e →
        ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        ¬ IsAliceEigenControlledT σ ctx.T →
        ¬ IsBobEigenControlledT τ ctx.T →
        ¬ IsUnitaryDressedT1B ctx →
        (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
        K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
        (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
          (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
          terminalMatter ctx (m.point.mediator.reindex e).matrix →
        CellR1_1B_C1_DIAG_PPT_NONZERO_PHASE ctx H →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC2 : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (K : CMatrix Path Path) (f : Qubit × Fin rest → ℂ)
        (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)),
        m.core.order = .shared rest e →
        ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        ¬ IsAliceEigenControlledT σ ctx.T →
        ¬ IsBobEigenControlledT τ ctx.T →
        ¬ IsUnitaryDressedT1B ctx →
        (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
        K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
        (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
          (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
          terminalMatter ctx (m.point.mediator.reindex e).matrix →
        CellR1_1B_C2_DIAG_ENT_ZERO_PHASE ctx H →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC3 : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (K : CMatrix Path Path) (f : Qubit × Fin rest → ℂ)
        (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)),
        m.core.order = .shared rest e →
        ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        ¬ IsAliceEigenControlledT σ ctx.T →
        ¬ IsBobEigenControlledT τ ctx.T →
        ¬ IsUnitaryDressedT1B ctx →
        (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
        K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
        (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
          (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
          terminalMatter ctx (m.point.mediator.reindex e).matrix →
        CellR1_1B_C3_DIAG_ENT_NONZERO_PHASE ctx H →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  quantum_strict_b2_r1_1b_exhaustive_3cell_partition
    kappa m hB hG hBg σ τ hσ hτ hProd hOri hStrictExtracted hC1 hC2 hC3

end SixBirdsQGGR.Verdict
