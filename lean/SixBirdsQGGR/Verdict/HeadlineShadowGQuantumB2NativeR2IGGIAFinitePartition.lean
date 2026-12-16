import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIUniformWordAdjointClose

/-!
# Lean-Proved Word-Independent 3-Cell Finite Exhaustive Partition for `V2.V.ROWS.Q.2.IGGI_A`

Imports ONLY frozen Module #201 (`HeadlineShadowGQuantumB2NativeR2IGGIUniformWordAdjointClose.lean`)
with ZERO edits to any frozen upstream module and ZERO extra axioms.

Establishes a frozen, word-independent, pairwise-disjoint 3-cell exhaustive spectral/rank partition
on the exact original `V2.V.ROWS.Q.2.IGGI_A` domain (matching
`quantum_strict_b2_r2_iggi_cross_not_gie_of_doubleFace_primal_or_spectral`, arbitrary finite
nonempty bus `B`, arbitrary literal words, ZERO `hBranch` wrappers):
- `IGGI_A_C1_SCALAR_K_FULL_RANK`: `IsScalarKIGGI ctx Ktilde ∧ HasInvertibleOmega ctx`
- `IGGI_A_C2_SCALAR_K_SINGULAR`:  `IsScalarKIGGI ctx Ktilde ∧ ¬ HasInvertibleOmega ctx`
- `IGGI_A_C3_NONSCALAR_K`:        `¬ IsScalarKIGGI ctx Ktilde`

where `(Ktilde, f)` is canonically extracted from `(ctx, hOrder, hω, hT)` via
`ctx_reached_comparison_matter_sign_all_bus` and `involutionExt`. Supplying checked whole-cell
returns on these three cells closes `V2.V.ROWS.Q.2.IGGI_A` unconditionally at the original
`1/100, 1/1000` thresholds.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIAFinitePartition

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2IGGIComparisonCone
open HeadlineShadowGQuantumB2NativeR2IGGISupportRed
open HeadlineShadowGQuantumB2NativeR2IGGIDoubleFaceSpectral
open HeadlineShadowGQuantumB2NativeR2IGGIUniformWordAdjointClose

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Matter := CMatrix Path Path

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Scalar-`K` action on `ω`: `Ktilde * ctx.ω.matrix = ± ctx.ω.matrix`. -/
def IsScalarKIGGI (ctx : QuantumContext B) (Ktilde : Matter) : Prop :=
  ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix

/-- Full-rank (invertible) matter preparation predicate: `∃ ωinv, ctx.ω.matrix * ωinv = 1`. -/
def HasInvertibleOmega (ctx : QuantumContext B) : Prop :=
  ∃ ωinv : Matter, ctx.ω.matrix * ωinv = 1

/-- Cell `IGGI_A_C1_SCALAR_K_FULL_RANK`: `Ktilde` acts as scalar `±1` on `ω`, and `ω` is full-rank. -/
def IGGIACell_C1_SCALAR_K_FULL_RANK (ctx : QuantumContext B) (Ktilde : Matter) : Prop :=
  IsScalarKIGGI ctx Ktilde ∧ HasInvertibleOmega ctx

/-- Cell `IGGI_A_C2_SCALAR_K_SINGULAR`: `Ktilde` acts as scalar `±1` on `ω`, and `ω` is singular. -/
def IGGIACell_C2_SCALAR_K_SINGULAR (ctx : QuantumContext B) (Ktilde : Matter) : Prop :=
  IsScalarKIGGI ctx Ktilde ∧ ¬ HasInvertibleOmega ctx

/-- Cell `IGGI_A_C3_NONSCALAR_K`: `Ktilde` has both `+1` and `-1` eigenspaces on `supp(ω)`. -/
def IGGIACell_C3_NONSCALAR_K (ctx : QuantumContext B) (Ktilde : Matter) : Prop :=
  ¬ IsScalarKIGGI ctx Ktilde

/-- **Exhaustiveness of the 3 Word-Independent Spectral/Rank Cells:** -/
theorem iggi_a_three_cells_exhaustive (ctx : QuantumContext B) (Ktilde : Matter) :
    IGGIACell_C1_SCALAR_K_FULL_RANK ctx Ktilde ∨
    IGGIACell_C2_SCALAR_K_SINGULAR ctx Ktilde ∨
    IGGIACell_C3_NONSCALAR_K ctx Ktilde := by
  by_cases hSc : IsScalarKIGGI ctx Ktilde
  · by_cases hInv : HasInvertibleOmega ctx
    · exact Or.inl ⟨hSc, hInv⟩
    · exact Or.inr (Or.inl ⟨hSc, hInv⟩)
  · exact Or.inr (Or.inr hSc)

/-- **Pairwise Disjointness of the 3 Word-Independent Spectral/Rank Cells:** -/
theorem iggi_a_three_cells_pairwise_disjoint (ctx : QuantumContext B) (Ktilde : Matter) :
    ¬ (IGGIACell_C1_SCALAR_K_FULL_RANK ctx Ktilde ∧ IGGIACell_C2_SCALAR_K_SINGULAR ctx Ktilde) ∧
    ¬ (IGGIACell_C1_SCALAR_K_FULL_RANK ctx Ktilde ∧ IGGIACell_C3_NONSCALAR_K ctx Ktilde) ∧
    ¬ (IGGIACell_C2_SCALAR_K_SINGULAR ctx Ktilde ∧ IGGIACell_C3_NONSCALAR_K ctx Ktilde) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨_, hInv⟩, ⟨_, hNInv⟩⟩; exact hNInv hInv
  · rintro ⟨⟨hSc, _⟩, hNSc⟩; exact hNSc hSc
  · rintro ⟨⟨hSc, _⟩, hNSc⟩; exact hNSc hSc

/-- **Frozen Exhaustive 3-Cell Partition Return for `V2.V.ROWS.Q.2.IGGI_A`:**
On the exact original `V2.V.ROWS.Q.2.IGGI_A` domain (matching
`quantum_strict_b2_r2_iggi_cross_not_gie_of_doubleFace_primal_or_spectral`), discharging the three
word-independent cells `IGGI_A_C1_SCALAR_K_FULL_RANK`, `IGGI_A_C2_SCALAR_K_SINGULAR`, and
`IGGI_A_C3_NONSCALAR_K` yields `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`. -/
theorem quantum_strict_b2_r2_iggi_a_exhaustive_3cell_partition
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : BusMat (Fin rest)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hC1 : ∀ (Ktilde : Matter) (f : Label (Fin rest) → ℂ),
      (∀ i, f i = 1 ∨ f i = -1) → (∀ b : Fin rest, f (0, b) = -f (1, b)) →
      Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
        (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      IGGIACell_C1_SCALAR_K_FULL_RANK ctx Ktilde →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC2 : ∀ (Ktilde : Matter) (f : Label (Fin rest) → ℂ),
      (∀ i, f i = 1 ∨ f i = -1) → (∀ b : Fin rest, f (0, b) = -f (1, b)) →
      Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
        (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      IGGIACell_C2_SCALAR_K_SINGULAR ctx Ktilde →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC3 : ∀ (Ktilde : Matter) (f : Label (Fin rest) → ℂ),
      (∀ i, f i = 1 ∨ f i = -1) → (∀ b : Fin rest, f (0, b) = -f (1, b)) →
      Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
        (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      IGGIACell_C3_NONSCALAR_K ctx Ktilde →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have _ := hH; have _ := hd; have _ := hn; have _ := hk; have _ := ρ; have _ := hOut
  obtain ⟨K, f, hf, hOpp, hKh, hKcomm, hKsq, hCmp⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  let Ktilde : Matter := involutionExt K hKh
  have hKth : Ktilde.IsHermitian := involutionExt_isHermitian K hKh
  have hKtsq : Ktilde * Ktilde = 1 := involutionExt_sq K hKh
  have hKtcomm : Commute Ktilde ctx.ω.matrix :=
    involutionExt_commute K hKh ctx.ω.matrix ctx.ω.positive.isHermitian hKcomm hKsq
  have hCmp' : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f := by
    rw [involutionExt_mul_eq K hKh ctx.ω.matrix hKsq]
    exact hCmp
  rcases iggi_a_three_cells_exhaustive ctx Ktilde with hc1 | hc2 | hc3
  · exact hC1 Ktilde f hf hOpp hKth hKtsq hKtcomm hCmp' hc1
  · exact hC2 Ktilde f hf hOpp hKth hKtsq hKtcomm hCmp' hc2
  · exact hC3 Ktilde f hf hOpp hKth hKtsq hKtcomm hCmp' hc3

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIAFinitePartition

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2IGGIAFinitePartition

/-- **Short-Name Top-Level Export of Frozen 3-Cell Partition for `V2.V.ROWS.Q.2.IGGI_A`:** -/
theorem iggi_a_3cell_partition
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))
    (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hC1 : ∀ (Ktilde : CMatrix Path Path) (f : Qubit × Fin rest → ℂ),
      (∀ i, f i = 1 ∨ f i = -1) → (∀ b : Fin rest, f (0, b) = -f (1, b)) →
      Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
        (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      IGGIACell_C1_SCALAR_K_FULL_RANK ctx Ktilde →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC2 : ∀ (Ktilde : CMatrix Path Path) (f : Qubit × Fin rest → ℂ),
      (∀ i, f i = 1 ∨ f i = -1) → (∀ b : Fin rest, f (0, b) = -f (1, b)) →
      Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
        (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      IGGIACell_C2_SCALAR_K_SINGULAR ctx Ktilde →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC3 : ∀ (Ktilde : CMatrix Path Path) (f : Qubit × Fin rest → ℂ),
      (∀ i, f i = 1 ∨ f i = -1) → (∀ b : Fin rest, f (0, b) = -f (1, b)) →
      Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
        (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      IGGIACell_C3_NONSCALAR_K ctx Ktilde →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  quantum_strict_b2_r2_iggi_a_exhaustive_3cell_partition
    kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut hC1 hC2 hC3

end SixBirdsQGGR.Verdict
