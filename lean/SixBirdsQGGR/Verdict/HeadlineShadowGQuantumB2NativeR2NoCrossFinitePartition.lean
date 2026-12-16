import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossMultiRowAndHighRankClose

/-!
# Lean-Proved Word-Independent 3-Cell Finite Exhaustive Partition for `V2.V.ROWS.Q.2.IGGI_NOCROSS`

Imports ONLY frozen Module #200 (`HeadlineShadowGQuantumB2NativeR2NoCrossMultiRowAndHighRankClose.lean`)
with ZERO edits to any frozen upstream module and ZERO extra axioms.

Establishes a frozen, word-independent, pairwise-disjoint 3-cell exhaustive reached-comparison and
kernel-sector partition on the exact original `V2.V.ROWS.Q.2.IGGI_NOCROSS` domain (matching
`iggi_nocross_multirow_and_highrank_close` / `quantum_strict_b2_r2_iggi_nocross_not_gie_of_phaseDetF`,
arbitrary literal words, ZERO `hBranch` wrappers):
- `NOCROSS_C1_SCALAR_K_ONE_SIGN_H`:    `IsScalarKNoCross ctx K ∧ ¬ HasTwoSignHNoCross f H`
- `NOCROSS_C2_NONSCALAR_K_ONE_SIGN_H`: `¬ IsScalarKNoCross ctx K ∧ ¬ HasTwoSignHNoCross f H`
- `NOCROSS_C3_NONSCALAR_K_TWO_SIGN_H`: `¬ IsScalarKNoCross ctx K ∧ HasTwoSignHNoCross f H`

Both the degenerate/low-bus regime `¬ (3 ≤ rest ∧ split f)` AND the 4th quadrant
`IsScalarKNoCross ctx K ∧ HasTwoSignHNoCross f H` are ALREADY discharged unconditionally inside
`nocross_3cell_partition` via frozen Module #190/#200 (`phaseDetF_nonneg_of_multirow_and_highrank_close`).
Supplying checked whole-cell returns on these three cells closes `V2.V.ROWS.Q.2.IGGI_NOCROSS`
unconditionally at the original `1/100, 1/1000` thresholds.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossFinitePartition

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2IGGIDoubleFaceSpectral
open HeadlineShadowGQuantumB2NativeR2NoCrossSignedOrder
open HeadlineShadowGQuantumB2NativeR2NoCrossPrepFace
open HeadlineShadowGQuantumB2NativeR2NoCrossPhaseDet
open HeadlineShadowGQuantumB2NativeR2NoCrossGradedContrast
open HeadlineShadowGQuantumB2NativeR2NoCrossVanishingContrastClose
open HeadlineShadowGQuantumB2NativeR2NoCrossTwoSignClose
open HeadlineShadowGQuantumB2NativeR2NoCrossCoarrivalClockClose
open HeadlineShadowGQuantumB2NativeR2NoCrossMultiRowAndHighRankClose

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Matter := CMatrix Path Path

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Scalar-`K` action on `ω`: `K * ctx.ω.matrix = ± ctx.ω.matrix`. -/
def IsScalarKNoCross (ctx : QuantumContext B) (K : Matter) : Prop :=
  K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix

/-- Two-sign active kernel `H`: both `+1` and `-1` `f`-sign sectors of `H` are nonzero. -/
def HasTwoSignHNoCross (f : Label B → ℂ) (H : BusMat B) : Prop :=
  HPos f H ≠ 0 ∧ HNeg f H ≠ 0

/-- Cell `NOCROSS_C1_SCALAR_K_ONE_SIGN_H`: `K * ω = ± ω` and `H` is supported in a single `f`-sign sector. -/
def NoCrossCell_C1_SCALAR_K_ONE_SIGN_H (ctx : QuantumContext B) (K : Matter)
    (f : Label B → ℂ) (H : BusMat B) : Prop :=
  IsScalarKNoCross ctx K ∧ ¬ HasTwoSignHNoCross f H

/-- Cell `NOCROSS_C2_NONSCALAR_K_ONE_SIGN_H`: `K` acts non-scalarly on `ω`, and `H` is single-sign. -/
def NoCrossCell_C2_NONSCALAR_K_ONE_SIGN_H (ctx : QuantumContext B) (K : Matter)
    (f : Label B → ℂ) (H : BusMat B) : Prop :=
  ¬ IsScalarKNoCross ctx K ∧ ¬ HasTwoSignHNoCross f H

/-- Cell `NOCROSS_C3_NONSCALAR_K_TWO_SIGN_H`: `K` acts non-scalarly on `ω`, and `H` is two-sign active. -/
def NoCrossCell_C3_NONSCALAR_K_TWO_SIGN_H (ctx : QuantumContext B) (K : Matter)
    (f : Label B → ℂ) (H : BusMat B) : Prop :=
  ¬ IsScalarKNoCross ctx K ∧ HasTwoSignHNoCross f H

/-- **Pairwise Disjointness of the 3 Word-Independent Spectral/Sector Cells:** -/
theorem nocross_three_cells_pairwise_disjoint (ctx : QuantumContext B) (K : Matter)
    (f : Label B → ℂ) (H : BusMat B) :
    ¬ (NoCrossCell_C1_SCALAR_K_ONE_SIGN_H ctx K f H ∧ NoCrossCell_C2_NONSCALAR_K_ONE_SIGN_H ctx K f H) ∧
    ¬ (NoCrossCell_C1_SCALAR_K_ONE_SIGN_H ctx K f H ∧ NoCrossCell_C3_NONSCALAR_K_TWO_SIGN_H ctx K f H) ∧
    ¬ (NoCrossCell_C2_NONSCALAR_K_ONE_SIGN_H ctx K f H ∧ NoCrossCell_C3_NONSCALAR_K_TWO_SIGN_H ctx K f H) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨hSc, _⟩, ⟨hNSc, _⟩⟩; exact hNSc hSc
  · rintro ⟨⟨hSc, _⟩, ⟨hNSc, _⟩⟩; exact hNSc hSc
  · rintro ⟨⟨_, hNTwo⟩, ⟨_, hTwo⟩⟩; exact hNTwo hTwo

/-- **Frozen Exhaustive 3-Cell Partition Return for `V2.V.ROWS.Q.2.IGGI_NOCROSS`:**
On the exact original `V2.V.ROWS.Q.2.IGGI_NOCROSS` domain (with both `¬ (3 ≤ rest ∧ split f)` AND
the 4th quadrant `SCALAR_K ∧ TWO_SIGN_H` already discharged inside via frozen Module #190/#200),
discharging the three word-independent cells `NOCROSS_C1_SCALAR_K_ONE_SIGN_H`,
`NOCROSS_C2_NONSCALAR_K_ONE_SIGN_H`, and `NOCROSS_C3_NONSCALAR_K_TWO_SIGN_H` yields
`¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`. -/
theorem quantum_strict_b2_r2_nocross_exhaustive_3cell_partition
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hNoCrossKernel : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest)),
        ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ (H : BusMat (Fin rest)),
          H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
          (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
            (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
          (∀ i j, i.1 ≠ j.1 → H i j = 0))
    (hC1 : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (primitiveLetters : Fin m.core.primitiveCount → LocalLetter (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (K : Matter) (f : Qubit × Fin rest → ℂ) (H : BusMat (Fin rest)),
        ctx.ω = m.point.matter →
        (∀ c : Fin m.core.primitiveCount,
          (primitiveLetters c).toMatrix ∈ ctx.G ∧ (primitiveLetters c).toMatrixᴴ ∈ ctx.G) →
        wordLetters = m.core.word.map primitiveLetters →
        temporalLetters = m.temporalWord.map primitiveLetters →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
        K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
        (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
          (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
        (∀ i j, i.1 ≠ j.1 → H i j = 0) →
        (3 ≤ rest ∧ (∃ b₀ : Fin rest, f (0, b₀) = 1) ∧ (∃ b₁ : Fin rest, f (0, b₁) = -1)) →
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
          terminalMatter ctx (m.point.mediator.reindex e).matrix →
        NoCrossCell_C1_SCALAR_K_ONE_SIGN_H ctx K f H →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC2 : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (primitiveLetters : Fin m.core.primitiveCount → LocalLetter (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (K : Matter) (f : Qubit × Fin rest → ℂ) (H : BusMat (Fin rest)),
        ctx.ω = m.point.matter →
        (∀ c : Fin m.core.primitiveCount,
          (primitiveLetters c).toMatrix ∈ ctx.G ∧ (primitiveLetters c).toMatrixᴴ ∈ ctx.G) →
        wordLetters = m.core.word.map primitiveLetters →
        temporalLetters = m.temporalWord.map primitiveLetters →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
        K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
        (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
          (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
        (∀ i j, i.1 ≠ j.1 → H i j = 0) →
        (3 ≤ rest ∧ (∃ b₀ : Fin rest, f (0, b₀) = 1) ∧ (∃ b₁ : Fin rest, f (0, b₁) = -1)) →
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
          terminalMatter ctx (m.point.mediator.reindex e).matrix →
        NoCrossCell_C2_NONSCALAR_K_ONE_SIGN_H ctx K f H →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC3 : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (primitiveLetters : Fin m.core.primitiveCount → LocalLetter (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (K : Matter) (f : Qubit × Fin rest → ℂ) (H : BusMat (Fin rest)),
        ctx.ω = m.point.matter →
        (∀ c : Fin m.core.primitiveCount,
          (primitiveLetters c).toMatrix ∈ ctx.G ∧ (primitiveLetters c).toMatrixᴴ ∈ ctx.G) →
        wordLetters = m.core.word.map primitiveLetters →
        temporalLetters = m.temporalWord.map primitiveLetters →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
        K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
        (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
          (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
        (∀ i j, i.1 ≠ j.1 → H i j = 0) →
        (3 ≤ rest ∧ (∃ b₀ : Fin rest, f (0, b₀) = 1) ∧ (∃ b₁ : Fin rest, f (0, b₁) = -1)) →
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
          terminalMatter ctx (m.point.mediator.reindex e).matrix →
        NoCrossCell_C3_NONSCALAR_K_TWO_SIGN_H ctx K f H →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, hOrder, ctx, primitiveLetters, wordLetters, temporalLetters,
    hω, _hSing, hPrim, hWmap, hTmap, _hWMem, _hTMem, hCirc, hTempCirc, hT, hOut⟩ :=
    quantum_model_to_context_full_alphabet_with_order kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨K, f, hf, hOpp, hK, hComm, hSq, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  obtain ⟨H, hH, hd, hne, hKern, hNoCross⟩ :=
    hNoCrossKernel rest hrest e hOrder ctx hω hT
  by_cases hSplit : 3 ≤ rest ∧ (∃ b₀ : Fin rest, f (0, b₀) = 1) ∧ (∃ b₁ : Fin rest, f (0, b₁) = -1)
  · by_cases hSc : IsScalarKNoCross ctx K
    · by_cases hTwo : HasTwoSignHNoCross f H
      · have hF := phaseDetF_nonneg_of_multirow_and_highrank_close ctx H hH hd hne hKern hNoCross
          K f hf hOpp hK hComm hSq hCompare (m.point.mediator.reindex e)
          (fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨hSc, hTwo.1, hTwo.2⟩))))))))))))
        exact ctx_not_gie_of_phaseDetF_nonneg m ctx H hH hd hne hKern
          (m.point.mediator.reindex e) hOut.symm hF
      · exact hC1 rest hrest e hOrder ctx primitiveLetters wordLetters temporalLetters
          K f H hω hPrim hWmap hTmap hCirc hTempCirc hT hf hOpp hK hComm hSq hCompare
          hH hd hne hKern hNoCross hSplit hOut.symm ⟨hSc, hTwo⟩
    · by_cases hTwo : HasTwoSignHNoCross f H
      · exact hC3 rest hrest e hOrder ctx primitiveLetters wordLetters temporalLetters
          K f H hω hPrim hWmap hTmap hCirc hTempCirc hT hf hOpp hK hComm hSq hCompare
          hH hd hne hKern hNoCross hSplit hOut.symm ⟨hSc, hTwo⟩
      · exact hC2 rest hrest e hOrder ctx primitiveLetters wordLetters temporalLetters
          K f H hω hPrim hWmap hTmap hCirc hTempCirc hT hf hOpp hK hComm hSq hCompare
          hH hd hne hKern hNoCross hSplit hOut.symm ⟨hSc, hTwo⟩
  · have hF := phaseDetF_nonneg_of_multirow_and_highrank_close ctx H hH hd hne hKern hNoCross
      K f hf hOpp hK hComm hSq hCompare (m.point.mediator.reindex e)
      (fun hS => (hSplit ⟨by simpa [Fintype.card_fin] using hS.1, hS.2⟩).elim)
    exact ctx_not_gie_of_phaseDetF_nonneg m ctx H hH hd hne hKern
      (m.point.mediator.reindex e) hOut.symm hF

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossFinitePartition

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2NoCrossFinitePartition

/-- **Short-Name Top-Level Export of Frozen 3-Cell Partition for `V2.V.ROWS.Q.2.IGGI_NOCROSS`:** -/
theorem nocross_3cell_partition
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hNoCrossKernel : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest)),
        ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)),
          H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
          (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
            (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
          (∀ i j, i.1 ≠ j.1 → H i j = 0))
    (hC1 : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (primitiveLetters : Fin m.core.primitiveCount → LocalLetter (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (K : CMatrix Path Path) (f : Qubit × Fin rest → ℂ)
        (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)),
        ctx.ω = m.point.matter →
        (∀ c : Fin m.core.primitiveCount,
          (primitiveLetters c).toMatrix ∈ ctx.G ∧ (primitiveLetters c).toMatrixᴴ ∈ ctx.G) →
        wordLetters = m.core.word.map primitiveLetters →
        temporalLetters = m.temporalWord.map primitiveLetters →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
        K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
        (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
          (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
        (∀ i j, i.1 ≠ j.1 → H i j = 0) →
        (3 ≤ rest ∧ (∃ b₀ : Fin rest, f (0, b₀) = 1) ∧ (∃ b₁ : Fin rest, f (0, b₁) = -1)) →
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
          terminalMatter ctx (m.point.mediator.reindex e).matrix →
        NoCrossCell_C1_SCALAR_K_ONE_SIGN_H ctx K f H →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC2 : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (primitiveLetters : Fin m.core.primitiveCount → LocalLetter (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (K : CMatrix Path Path) (f : Qubit × Fin rest → ℂ)
        (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)),
        ctx.ω = m.point.matter →
        (∀ c : Fin m.core.primitiveCount,
          (primitiveLetters c).toMatrix ∈ ctx.G ∧ (primitiveLetters c).toMatrixᴴ ∈ ctx.G) →
        wordLetters = m.core.word.map primitiveLetters →
        temporalLetters = m.temporalWord.map primitiveLetters →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
        K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
        (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
          (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
        (∀ i j, i.1 ≠ j.1 → H i j = 0) →
        (3 ≤ rest ∧ (∃ b₀ : Fin rest, f (0, b₀) = 1) ∧ (∃ b₁ : Fin rest, f (0, b₁) = -1)) →
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
          terminalMatter ctx (m.point.mediator.reindex e).matrix →
        NoCrossCell_C2_NONSCALAR_K_ONE_SIGN_H ctx K f H →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC3 : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (primitiveLetters : Fin m.core.primitiveCount → LocalLetter (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (K : CMatrix Path Path) (f : Qubit × Fin rest → ℂ)
        (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)),
        ctx.ω = m.point.matter →
        (∀ c : Fin m.core.primitiveCount,
          (primitiveLetters c).toMatrix ∈ ctx.G ∧ (primitiveLetters c).toMatrixᴴ ∈ ctx.G) →
        wordLetters = m.core.word.map primitiveLetters →
        temporalLetters = m.temporalWord.map primitiveLetters →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
        K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
        (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
          (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
        (∀ i j, i.1 ≠ j.1 → H i j = 0) →
        (3 ≤ rest ∧ (∃ b₀ : Fin rest, f (0, b₀) = 1) ∧ (∃ b₁ : Fin rest, f (0, b₁) = -1)) →
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
          terminalMatter ctx (m.point.mediator.reindex e).matrix →
        NoCrossCell_C3_NONSCALAR_K_TWO_SIGN_H ctx K f H →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  quantum_strict_b2_r2_nocross_exhaustive_3cell_partition
    kappa m hB hG hBg hNoCrossKernel hC1 hC2 hC3

end SixBirdsQGGR.Verdict
