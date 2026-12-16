import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossMultiRowAndHighRankClose

/-!
# Lean-Proved Word-Independent 3-Cell Finite Exhaustive Partition (v3, Native Cross-Order Population Bridge)
for `V2.V.ROWS.Q.2.IGGI_NOCROSS`

Imports ONLY frozen Module #200 (`HeadlineShadowGQuantumB2NativeR2NoCrossMultiRowAndHighRankClose.lean`)
with ZERO edits to any frozen upstream module and ZERO extra axioms.

Directly addresses the single finding of `MATH_AUDIT_IGGI_NOCROSS_PARTITION_V2_20261203`:
1. Proves the exact native population-effect bridge `nocross_H_iff_zero_cross_order_pop_effect`:
   given `(H, hd, hKern)`, `∀ i j, i.1 ≠ j.1 → H i j = 0` holds **if and only if** every native
   compressed population effect has vanishing cross-order entries
   (`∀ r i j, i.1 ≠ j.1 → compressedEffect ctx.ω.matrix ctx.T r i j = 0`).
2. Eliminates the extra `∀ H, ...` callback completely: takes the extracted native strict context
   `(ctx, hNotB1 : ¬ IsDiagonalB1 ctx, hZeroCrossPop : ∀ r i j, i.1 ≠ j.1 → compressedEffect ctx.ω.matrix ctx.T r i j = 0)`
   directly (matching Codex-approved `IGGI_A`'s `iggi_a_3cell_partition`), constructs
   `(H, hH, hd, hne, hKern)` directly from `(quantum_shadow_dichotomy ctx).resolve_left hNotB1`,
   PROVES `∀ i j, i.1 ≠ j.1 → H i j = 0` via `nocross_H_iff_zero_cross_order_pop_effect`, extracts
   `(K, f)` via `ctx_reached_comparison_matter_sign_all_bus`, unconditionally discharges both
   `¬ (3 ≤ rest ∧ split f)` AND Quadrant 4 (`IsScalarKNoCrossV3 ctx K ∧ HasTwoSignHNoCrossV3 f H`),
   and dispatches to the 3 pairwise-disjoint, word-independent spectral/sector cells:
   - `NOCROSS_C1_SCALAR_K_ONE_SIGN_H`:    `IsScalarKNoCrossV3 ctx K ∧ ¬ HasTwoSignHNoCrossV3 f H`
   - `NOCROSS_C2_NONSCALAR_K_ONE_SIGN_H`: `¬ IsScalarKNoCrossV3 ctx K ∧ ¬ HasTwoSignHNoCrossV3 f H`
   - `NOCROSS_C3_NONSCALAR_K_TWO_SIGN_H`: `¬ IsScalarKNoCrossV3 ctx K ∧ HasTwoSignHNoCrossV3 f H`
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossFinitePartitionV3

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

/-- Native cross-order vanishing of every compressed population effect `compressedEffect ω T r`. -/
def HasZeroCrossOrderPopEffect (ctx : QuantumContext B) : Prop :=
  ∀ (r i j : Label B), i.1 ≠ j.1 → compressedEffect ctx.ω.matrix ctx.T r i j = 0

/-- **Native Cross-Order Population Bridge (`nocross_H_iff_zero_cross_order_pop_effect`):**
Under `hKern`, the no-cross condition `∀ i j, i.1 ≠ j.1 → H i j = 0` is literally equivalent to
the vanishing of every cross-order entry of every native compressed population effect. -/
theorem nocross_H_iff_zero_cross_order_pop_effect
    (ctx : QuantumContext B) (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    (∀ i j : Label B, i.1 ≠ j.1 → H i j = 0) ↔ HasZeroCrossOrderPopEffect ctx := by
  have hSingleTrace : ∀ (M : BusMat B) (i j : Label B),
      Matrix.trace (M * Matrix.single j i (1 : ℂ)) = M i j := by
    intro M i j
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
  have hOrderZero : ∀ (c : Qubit) (i j : Label B), i ≠ j →
      Matrix.trace (orderProj (B := B) c * Matrix.single j i (1 : ℂ)) = 0 := by
    intro c i j hij
    rw [hSingleTrace]
    simp [orderProj, hij]
  have hDiagZero : ∀ (i j : Label B), i ≠ j →
      ∀ k : Label B, (Matrix.single j i (1 : ℂ)) k k = 0 := by
    intro i j hij k
    simp only [Matrix.single_apply]
    by_cases hk : j = k ∧ i = k
    · exact (hij (hk.2.trans hk.1.symm)).elim
    · simp [hk]
  constructor
  · intro hNoCross r i j hij_ord
    have hij : i ≠ j := fun h => hij_ord (congrArg Prod.fst h)
    have hIn : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i (1 : ℂ)) :=
      (hKern (Matrix.single j i (1 : ℂ))).mpr
        ⟨hDiagZero i j hij, by rw [hSingleTrace]; exact hNoCross i j hij_ord⟩
    have hr := hIn.1 r
    rwa [hSingleTrace] at hr
  · intro hPop i j hij_ord
    have hij : i ≠ j := fun h => hij_ord (congrArg Prod.fst h)
    have hIn : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i (1 : ℂ)) := by
      refine ⟨fun r => ?_, fun c => hOrderZero c i j hij⟩
      rw [hSingleTrace]
      exact hPop r i j hij_ord
    have hH0 := ((hKern (Matrix.single j i (1 : ℂ))).mp hIn).2
    rwa [hSingleTrace] at hH0

/-- Scalar-`K` action on `ω`: `K * ctx.ω.matrix = ± ctx.ω.matrix`. -/
def IsScalarKNoCrossV3 (ctx : QuantumContext B) (K : Matter) : Prop :=
  K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix

/-- Two-sign active kernel `H`: both `+1` and `-1` `f`-sign sectors of `H` are nonzero. -/
def HasTwoSignHNoCrossV3 (f : Label B → ℂ) (H : BusMat B) : Prop :=
  HPos f H ≠ 0 ∧ HNeg f H ≠ 0

/-- Cell `NOCROSS_C1_SCALAR_K_ONE_SIGN_H`: `K * ω = ± ω` and `H` is supported in a single `f`-sign sector. -/
def NoCrossCellV3_C1_SCALAR_K_ONE_SIGN_H (ctx : QuantumContext B) (K : Matter)
    (f : Label B → ℂ) (H : BusMat B) : Prop :=
  IsScalarKNoCrossV3 ctx K ∧ ¬ HasTwoSignHNoCrossV3 f H

/-- Cell `NOCROSS_C2_NONSCALAR_K_ONE_SIGN_H`: `K` acts non-scalarly on `ω`, and `H` is single-sign. -/
def NoCrossCellV3_C2_NONSCALAR_K_ONE_SIGN_H (ctx : QuantumContext B) (K : Matter)
    (f : Label B → ℂ) (H : BusMat B) : Prop :=
  ¬ IsScalarKNoCrossV3 ctx K ∧ ¬ HasTwoSignHNoCrossV3 f H

/-- Cell `NOCROSS_C3_NONSCALAR_K_TWO_SIGN_H`: `K` acts non-scalarly on `ω`, and `H` is two-sign active. -/
def NoCrossCellV3_C3_NONSCALAR_K_TWO_SIGN_H (ctx : QuantumContext B) (K : Matter)
    (f : Label B → ℂ) (H : BusMat B) : Prop :=
  ¬ IsScalarKNoCrossV3 ctx K ∧ HasTwoSignHNoCrossV3 f H

/-- **Pairwise Disjointness of the 3 Word-Independent Spectral/Sector Cells:** -/
theorem nocross_v3_three_cells_pairwise_disjoint (ctx : QuantumContext B) (K : Matter)
    (f : Label B → ℂ) (H : BusMat B) :
    ¬ (NoCrossCellV3_C1_SCALAR_K_ONE_SIGN_H ctx K f H ∧ NoCrossCellV3_C2_NONSCALAR_K_ONE_SIGN_H ctx K f H) ∧
    ¬ (NoCrossCellV3_C1_SCALAR_K_ONE_SIGN_H ctx K f H ∧ NoCrossCellV3_C3_NONSCALAR_K_TWO_SIGN_H ctx K f H) ∧
    ¬ (NoCrossCellV3_C2_NONSCALAR_K_ONE_SIGN_H ctx K f H ∧ NoCrossCellV3_C3_NONSCALAR_K_TWO_SIGN_H ctx K f H) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨hSc, _⟩, ⟨hNSc, _⟩⟩; exact hNSc hSc
  · rintro ⟨⟨hSc, _⟩, ⟨hNSc, _⟩⟩; exact hNSc hSc
  · rintro ⟨⟨_, hNTwo⟩, ⟨_, hTwo⟩⟩; exact hNTwo hTwo

/-- **Frozen Exhaustive 3-Cell Partition Return for `V2.V.ROWS.Q.2.IGGI_NOCROSS` (v3, Native Pop Bridge):**
Takes the extracted strict context `(ctx, hNotB1, hZeroCrossPop, ρ, hOut)` directly (ZERO `∀ H` callback!),
constructs `(H, hH, hd, hne, hKern)` via `quantum_shadow_dichotomy ctx`, PROVES `∀ i j, i.1 ≠ j.1 → H i j = 0`
via `nocross_H_iff_zero_cross_order_pop_effect`, unconditionally discharges both `¬ (3 ≤ rest ∧ split f)`
AND `SCALAR_K ∧ TWO_SIGN_H` via Module #190/#200, and dispatches to the 3 word-independent cells. -/
theorem quantum_strict_b2_r2_nocross_exhaustive_3cell_partition_v3
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (hNotB1 : ¬ IsDiagonalB1 ctx)
    (hZeroCrossPop : HasZeroCrossOrderPopEffect ctx)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hC1 : ∀ (K : Matter) (f : Qubit × Fin rest → ℂ) (H : BusMat (Fin rest)),
      (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
      K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
        (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
      (∀ i j, i.1 ≠ j.1 → H i j = 0) →
      (3 ≤ rest ∧ (∃ b₀ : Fin rest, f (0, b₀) = 1) ∧ (∃ b₁ : Fin rest, f (0, b₁) = -1)) →
      NoCrossCellV3_C1_SCALAR_K_ONE_SIGN_H ctx K f H →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC2 : ∀ (K : Matter) (f : Qubit × Fin rest → ℂ) (H : BusMat (Fin rest)),
      (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
      K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
        (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
      (∀ i j, i.1 ≠ j.1 → H i j = 0) →
      (3 ≤ rest ∧ (∃ b₀ : Fin rest, f (0, b₀) = 1) ∧ (∃ b₁ : Fin rest, f (0, b₁) = -1)) →
      NoCrossCellV3_C2_NONSCALAR_K_ONE_SIGN_H ctx K f H →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC3 : ∀ (K : Matter) (f : Qubit × Fin rest → ℂ) (H : BusMat (Fin rest)),
      (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
      K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
        (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
      (∀ i j, i.1 ≠ j.1 → H i j = 0) →
      (3 ≤ rest ∧ (∃ b₀ : Fin rest, f (0, b₀) = 1) ∧ (∃ b₁ : Fin rest, f (0, b₁) = -1)) →
      NoCrossCellV3_C3_NONSCALAR_K_TWO_SIGN_H ctx K f H →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨H, hH, hd, hne, _, hKern, _⟩ := (quantum_shadow_dichotomy ctx).resolve_left hNotB1
  have hNoCross : ∀ i j, i.1 ≠ j.1 → H i j = 0 :=
    (nocross_H_iff_zero_cross_order_pop_effect ctx H hKern).mpr hZeroCrossPop
  obtain ⟨K, f, hf, hOpp, hK, hComm, hSq, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  by_cases hSplit : 3 ≤ rest ∧ (∃ b₀ : Fin rest, f (0, b₀) = 1) ∧ (∃ b₁ : Fin rest, f (0, b₁) = -1)
  · by_cases hSc : IsScalarKNoCrossV3 ctx K
    · by_cases hTwo : HasTwoSignHNoCrossV3 f H
      · have hF := phaseDetF_nonneg_of_multirow_and_highrank_close ctx H hH hd hne hKern hNoCross
          K f hf hOpp hK hComm hSq hCompare ρ
          (fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨hSc, hTwo.1, hTwo.2⟩))))))))))))
        exact ctx_not_gie_of_phaseDetF_nonneg m ctx H hH hd hne hKern ρ hOut hF
      · exact hC1 K f H hf hOpp hK hComm hSq hCompare hH hd hne hKern hNoCross hSplit ⟨hSc, hTwo⟩
    · by_cases hTwo : HasTwoSignHNoCrossV3 f H
      · exact hC3 K f H hf hOpp hK hComm hSq hCompare hH hd hne hKern hNoCross hSplit ⟨hSc, hTwo⟩
      · exact hC2 K f H hf hOpp hK hComm hSq hCompare hH hd hne hKern hNoCross hSplit ⟨hSc, hTwo⟩
  · have hF := phaseDetF_nonneg_of_multirow_and_highrank_close ctx H hH hd hne hKern hNoCross
      K f hf hOpp hK hComm hSq hCompare ρ
      (fun hS => (hSplit ⟨by simpa [Fintype.card_fin] using hS.1, hS.2⟩).elim)
    exact ctx_not_gie_of_phaseDetF_nonneg m ctx H hH hd hne hKern ρ hOut hF

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossFinitePartitionV3

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2NoCrossFinitePartitionV3

/-- **Short-Name Top-Level Export of Frozen 3-Cell Partition (v3, Native Pop Bridge) for
`V2.V.ROWS.Q.2.IGGI_NOCROSS`:** -/
theorem nocross_3cell_partition_v3
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (hNotB1 : ¬ IsDiagonalB1 ctx)
    (hZeroCrossPop : HasZeroCrossOrderPopEffect ctx)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hC1 : ∀ (K : CMatrix Path Path) (f : Qubit × Fin rest → ℂ)
      (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)),
      (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
      K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
        (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
      (∀ i j, i.1 ≠ j.1 → H i j = 0) →
      (3 ≤ rest ∧ (∃ b₀ : Fin rest, f (0, b₀) = 1) ∧ (∃ b₁ : Fin rest, f (0, b₁) = -1)) →
      NoCrossCellV3_C1_SCALAR_K_ONE_SIGN_H ctx K f H →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC2 : ∀ (K : CMatrix Path Path) (f : Qubit × Fin rest → ℂ)
      (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)),
      (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
      K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
        (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
      (∀ i j, i.1 ≠ j.1 → H i j = 0) →
      (3 ≤ rest ∧ (∃ b₀ : Fin rest, f (0, b₀) = 1) ∧ (∃ b₁ : Fin rest, f (0, b₁) = -1)) →
      NoCrossCellV3_C2_NONSCALAR_K_ONE_SIGN_H ctx K f H →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC3 : ∀ (K : CMatrix Path Path) (f : Qubit × Fin rest → ℂ)
      (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)),
      (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
      K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
        (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
      (∀ i j, i.1 ≠ j.1 → H i j = 0) →
      (3 ≤ rest ∧ (∃ b₀ : Fin rest, f (0, b₀) = 1) ∧ (∃ b₁ : Fin rest, f (0, b₁) = -1)) →
      NoCrossCellV3_C3_NONSCALAR_K_TWO_SIGN_H ctx K f H →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  quantum_strict_b2_r2_nocross_exhaustive_3cell_partition_v3
    kappa m hB hG hBg e hOrder ctx hω hT hNotB1 hZeroCrossPop ρ hOut hC1 hC2 hC3

end SixBirdsQGGR.Verdict
