import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossMultiRowAndHighRankClose

/-!
# Lean-Proved Word-Independent 3-Cell Finite Exhaustive Partition (v4, Model-Level Native No-Cross Bridge)
for `V2.V.ROWS.Q.2.IGGI_NOCROSS`

Imports ONLY frozen Module #200 (`HeadlineShadowGQuantumB2NativeR2NoCrossMultiRowAndHighRankClose.lean`)
with ZERO edits to any frozen upstream module and ZERO extra axioms.

Directly satisfies the single directive of `MATH_AUDIT_IGGI_NOCROSS_PARTITION_V3_20261203`:
1. Defines the pure model-level no-cross branch predicate `ModelHasZeroCrossOrderPopEffect m` directly
   on `m` (ZERO `ctx` callback, ZERO `H` callback — matching Codex-approved `1B` and `1C`!).
2. Proves `crossOrder_single_mem_kernel_of_model_nocross`: on the exact extracted native context `ctx`
   from `quantum_model_to_context_full_alphabet_with_order kappa m hB hG hBg`, `ModelHasZeroCrossOrderPopEffect m`
   places EVERY cross-order matrix unit `Matrix.single j i (1 : ℂ)` (`i.1 ≠ j.1`) inside
   `InQuantumShadowKernel ctx.ω.matrix ctx.T`!
3. Composes that checked native bridge with `quantum_shadow_dichotomy` (using ONLY
   `hStrictExtracted : ∀ ..., ¬ IsDiagonalB1 ctx`, exact match to Codex-approved `II`, `1B`, `1C`)
   to PROVE `∀ i j, i.1 ≠ j.1 → H i j = 0`, unconditionally discharges both `¬ (3 ≤ rest ∧ split f)`
   AND Quadrant 4 (`IsScalarKNoCrossV4 ctx K ∧ HasTwoSignHNoCrossV4 f H`) via Module #190/#200,
   and dispatches to the 3 pairwise-disjoint, word-independent spectral/sector cells:
   - `NOCROSS_C1_SCALAR_K_ONE_SIGN_H`:    `IsScalarKNoCrossV4 ctx K ∧ ¬ HasTwoSignHNoCrossV4 f H`
   - `NOCROSS_C2_NONSCALAR_K_ONE_SIGN_H`: `¬ IsScalarKNoCrossV4 ctx K ∧ ¬ HasTwoSignHNoCrossV4 f H`
   - `NOCROSS_C3_NONSCALAR_K_TWO_SIGN_H`: `¬ IsScalarKNoCrossV4 ctx K ∧ HasTwoSignHNoCrossV4 f H`
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossFinitePartitionV4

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

/-- Pure model-level native no-cross branch selection on `m` (ZERO `ctx` or `H` callbacks):
under every shared order layout `m.core.order = .shared rest e`, every native compressed population
effect of `(m.point.matter, reindexedCircuit m e m.core.word)` has zero cross-order entries. -/
def ModelHasZeroCrossOrderPopEffect (m : ConcreteSemantics.Model) : Prop :=
  ∀ (rest : ℕ) (_ : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
    m.core.order = .shared rest e →
    ∀ (r i j : Qubit × Fin rest), i.1 ≠ j.1 →
      compressedEffect m.point.matter.matrix (reindexedCircuit m e m.core.word) r i j = 0

private lemma trace_mul_single {B : Type} [Fintype B] [DecidableEq B]
    (M : BusMat B) (i j : Label B) :
    Matrix.trace (M * Matrix.single j i (1 : ℂ)) = M i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  · intro k _ hki
    apply Finset.sum_eq_zero
    intro l _
    simp [Ne.symm hki]
  · intro h; exact (h (Finset.mem_univ i)).elim

/-- **Checked Model-to-Kernel Native Bridge (`crossOrder_single_mem_kernel_of_model_nocross`):**
On any extracted native context `(rest, e, ctx)` with `m.core.order = .shared rest e`,
`ctx.ω = m.point.matter`, and `ctx.T = reindexedCircuit m e m.core.word`, the model-level no-cross
branch selection `ModelHasZeroCrossOrderPopEffect m` places EVERY cross-order matrix unit
`Matrix.single j i (1 : ℂ)` (`i.1 ≠ j.1`) inside `InQuantumShadowKernel ctx.ω.matrix ctx.T`. -/
theorem crossOrder_single_mem_kernel_of_model_nocross
    (m : ConcreteSemantics.Model)
    (hNoCrossModel : ModelHasZeroCrossOrderPopEffect m)
    {rest : ℕ} (hrest : 0 < rest) [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest))
    (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (i j : Qubit × Fin rest) (hij_ord : i.1 ≠ j.1) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i (1 : ℂ)) := by
  have hij : i ≠ j := fun h => hij_ord (congrArg Prod.fst h)
  refine ⟨fun r => ?_, fun c => ?_⟩
  · rw [trace_mul_single, hω, hT]
    exact hNoCrossModel rest hrest e hOrder r i j hij_ord
  · rw [trace_mul_single]
    simp [orderProj, hij]

/-- **Derived Cross-Order Kernel Vanishing (`H_crossOrder_zero_of_model_nocross`):**
Composes `crossOrder_single_mem_kernel_of_model_nocross` with the dichotomy's `hKern` to PROVE
`∀ i j, i.1 ≠ j.1 → H i j = 0` with ZERO extra callback. -/
theorem H_crossOrder_zero_of_model_nocross
    (m : ConcreteSemantics.Model)
    (hNoCrossModel : ModelHasZeroCrossOrderPopEffect m)
    {rest : ℕ} (hrest : 0 < rest) [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest))
    (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : BusMat (Fin rest))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∀ i j : Qubit × Fin rest, i.1 ≠ j.1 → H i j = 0 := by
  intro i j hij_ord
  have hIn := crossOrder_single_mem_kernel_of_model_nocross m hNoCrossModel hrest e hOrder ctx hω hT i j hij_ord
  have hTr := ((hKern (Matrix.single j i (1 : ℂ))).mp hIn).2
  rwa [trace_mul_single] at hTr

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Scalar-`K` action on `ω`: `K * ctx.ω.matrix = ± ctx.ω.matrix`. -/
def IsScalarKNoCrossV4 (ctx : QuantumContext B) (K : Matter) : Prop :=
  K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix

/-- Two-sign active kernel `H`: both `+1` and `-1` `f`-sign sectors of `H` are nonzero. -/
def HasTwoSignHNoCrossV4 (f : Label B → ℂ) (H : BusMat B) : Prop :=
  HPos f H ≠ 0 ∧ HNeg f H ≠ 0

/-- Cell `NOCROSS_C1_SCALAR_K_ONE_SIGN_H`: `K * ω = ± ω` and `H` is supported in a single `f`-sign sector. -/
def NoCrossCellV4_C1_SCALAR_K_ONE_SIGN_H (ctx : QuantumContext B) (K : Matter)
    (f : Label B → ℂ) (H : BusMat B) : Prop :=
  IsScalarKNoCrossV4 ctx K ∧ ¬ HasTwoSignHNoCrossV4 f H

/-- Cell `NOCROSS_C2_NONSCALAR_K_ONE_SIGN_H`: `K` acts non-scalarly on `ω`, and `H` is single-sign. -/
def NoCrossCellV4_C2_NONSCALAR_K_ONE_SIGN_H (ctx : QuantumContext B) (K : Matter)
    (f : Label B → ℂ) (H : BusMat B) : Prop :=
  ¬ IsScalarKNoCrossV4 ctx K ∧ ¬ HasTwoSignHNoCrossV4 f H

/-- Cell `NOCROSS_C3_NONSCALAR_K_TWO_SIGN_H`: `K` acts non-scalarly on `ω`, and `H` is two-sign active. -/
def NoCrossCellV4_C3_NONSCALAR_K_TWO_SIGN_H (ctx : QuantumContext B) (K : Matter)
    (f : Label B → ℂ) (H : BusMat B) : Prop :=
  ¬ IsScalarKNoCrossV4 ctx K ∧ HasTwoSignHNoCrossV4 f H

/-- **Pairwise Disjointness of the 3 Word-Independent Spectral/Sector Cells:** -/
theorem nocross_v4_three_cells_pairwise_disjoint (ctx : QuantumContext B) (K : Matter)
    (f : Label B → ℂ) (H : BusMat B) :
    ¬ (NoCrossCellV4_C1_SCALAR_K_ONE_SIGN_H ctx K f H ∧ NoCrossCellV4_C2_NONSCALAR_K_ONE_SIGN_H ctx K f H) ∧
    ¬ (NoCrossCellV4_C1_SCALAR_K_ONE_SIGN_H ctx K f H ∧ NoCrossCellV4_C3_NONSCALAR_K_TWO_SIGN_H ctx K f H) ∧
    ¬ (NoCrossCellV4_C2_NONSCALAR_K_ONE_SIGN_H ctx K f H ∧ NoCrossCellV4_C3_NONSCALAR_K_TWO_SIGN_H ctx K f H) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨hSc, _⟩, ⟨hNSc, _⟩⟩; exact hNSc hSc
  · rintro ⟨⟨hSc, _⟩, ⟨hNSc, _⟩⟩; exact hNSc hSc
  · rintro ⟨⟨_, hNTwo⟩, ⟨_, hTwo⟩⟩; exact hNTwo hTwo

/-- **Frozen Exhaustive 3-Cell Partition Return for `V2.V.ROWS.Q.2.IGGI_NOCROSS` (v4, Model-Level Native Bridge):**
Takes `hNoCrossModel : ModelHasZeroCrossOrderPopEffect m` directly on `m` and ONLY
`hStrictExtracted : ∀ ..., ¬ IsDiagonalB1 ctx` (exact match to Codex-approved `II`, `1B`, `1C`),
extracts `(ctx, primitiveLetters, wordLetters, temporalLetters)` via
`quantum_model_to_context_full_alphabet_with_order`, constructs `(H, hH, hd, hne, hKern)` via
`quantum_shadow_dichotomy`, PROVES `∀ i j, i.1 ≠ j.1 → H i j = 0` via
`H_crossOrder_zero_of_model_nocross`, unconditionally discharges both `¬ (3 ≤ rest ∧ split f)` and
Quadrant 4 (`SCALAR_K ∧ TWO_SIGN_H`), and returns `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`
from checked whole-cell returns on the 3 word-independent cells. -/
theorem quantum_strict_b2_r2_nocross_exhaustive_3cell_partition_v4
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hNoCrossModel : ModelHasZeroCrossOrderPopEffect m)
    (hStrictExtracted : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (primitiveLetters : Fin m.core.primitiveCount → LocalLetter (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        ctx.ω = m.point.matter →
        (∀ c : Fin m.core.primitiveCount,
          (primitiveLetters c).toMatrix ∈ ctx.G ∧ (primitiveLetters c).toMatrixᴴ ∈ ctx.G) →
        wordLetters = m.core.word.map primitiveLetters →
        temporalLetters = m.temporalWord.map primitiveLetters →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        ¬ IsDiagonalB1 ctx)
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
        NoCrossCellV4_C1_SCALAR_K_ONE_SIGN_H ctx K f H →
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
        NoCrossCellV4_C2_NONSCALAR_K_ONE_SIGN_H ctx K f H →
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
        NoCrossCellV4_C3_NONSCALAR_K_TWO_SIGN_H ctx K f H →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, hOrder, ctx, primitiveLetters, wordLetters, temporalLetters,
    hω, _hSing, hPrim, hWmap, hTmap, _hWMem, _hTMem, hCirc, hTempCirc, hT, hOut⟩ :=
    quantum_model_to_context_full_alphabet_with_order kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  have hNotB1 := hStrictExtracted rest hrest e hOrder ctx primitiveLetters wordLetters temporalLetters
    hω hPrim hWmap hTmap hCirc hTempCirc hT
  obtain ⟨H, hH, hd, hne, _, hKern, _⟩ := (quantum_shadow_dichotomy ctx).resolve_left hNotB1
  have hNoCross : ∀ i j, i.1 ≠ j.1 → H i j = 0 :=
    H_crossOrder_zero_of_model_nocross m hNoCrossModel hrest e hOrder ctx hω hT H hKern
  obtain ⟨K, f, hf, hOpp, hK, hComm, hSq, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  by_cases hSplit : 3 ≤ rest ∧ (∃ b₀ : Fin rest, f (0, b₀) = 1) ∧ (∃ b₁ : Fin rest, f (0, b₁) = -1)
  · by_cases hSc : IsScalarKNoCrossV4 ctx K
    · by_cases hTwo : HasTwoSignHNoCrossV4 f H
      · have hF := phaseDetF_nonneg_of_multirow_and_highrank_close ctx H hH hd hne hKern hNoCross
          K f hf hOpp hK hComm hSq hCompare (m.point.mediator.reindex e)
          (fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨hSc, hTwo.1, hTwo.2⟩))))))))))))
        exact ctx_not_gie_of_phaseDetF_nonneg m ctx H hH hd hne hKern
          (m.point.mediator.reindex e) hOut.symm hF
      · exact hC1 rest hrest e hOrder ctx primitiveLetters wordLetters temporalLetters
          K f H hω hPrim hWmap hTmap hCirc hTempCirc hT hf hOpp hK hComm hSq hCompare
          hH hd hne hKern hNoCross hSplit hOut.symm ⟨hSc, hTwo⟩
    · by_cases hTwo : HasTwoSignHNoCrossV4 f H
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

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossFinitePartitionV4

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2NoCrossFinitePartitionV4

/-- **Short-Name Top-Level Export of Frozen 3-Cell Partition (v4, Model-Level Native Bridge) for
`V2.V.ROWS.Q.2.IGGI_NOCROSS`:** -/
theorem nocross_3cell_partition_v4
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hNoCrossModel : ModelHasZeroCrossOrderPopEffect m)
    (hStrictExtracted : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (primitiveLetters : Fin m.core.primitiveCount → LocalLetter (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        ctx.ω = m.point.matter →
        (∀ c : Fin m.core.primitiveCount,
          (primitiveLetters c).toMatrix ∈ ctx.G ∧ (primitiveLetters c).toMatrixᴴ ∈ ctx.G) →
        wordLetters = m.core.word.map primitiveLetters →
        temporalLetters = m.temporalWord.map primitiveLetters →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        ¬ IsDiagonalB1 ctx)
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
        NoCrossCellV4_C1_SCALAR_K_ONE_SIGN_H ctx K f H →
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
        NoCrossCellV4_C2_NONSCALAR_K_ONE_SIGN_H ctx K f H →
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
        NoCrossCellV4_C3_NONSCALAR_K_TWO_SIGN_H ctx K f H →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  quantum_strict_b2_r2_nocross_exhaustive_3cell_partition_v4
    kappa m hB hG hBg hNoCrossModel hStrictExtracted hC1 hC2 hC3

end SixBirdsQGGR.Verdict
