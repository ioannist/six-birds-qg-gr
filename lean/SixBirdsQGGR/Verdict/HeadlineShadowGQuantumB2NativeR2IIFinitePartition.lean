import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IITwoSiteNonProductClose

/-!
# Lean-Proved Word-Independent 3-Cell Finite Exhaustive Partition for `V2.V.ROWS.Q.2.II`

Imports ONLY frozen Module #202 (`HeadlineShadowGQuantumB2NativeR2IITwoSiteNonProductClose.lean`)
with ZERO edits to any frozen upstream module and ZERO extra axioms.

Establishes a frozen, word-independent, pairwise-disjoint 3-cell exhaustive reached-comparison
and kernel-sector partition on the exact original `V2.V.ROWS.Q.2.II` domain (matching
`r2_ii_twosite_nonproduct_close` with ZERO `hOrbitSepExit`, ZERO `hStrictII_data`, and arbitrary
finite bus `|B| ≥ 1`):
- `II_C1_SCALAR_K_ONE_SIGN_H`:    `IsScalarK ctx d ∧ ¬ HasTwoSignH d`
- `II_C2_NONSCALAR_K_ONE_SIGN_H`: `¬ IsScalarK ctx d ∧ ¬ HasTwoSignH d`
- `II_C3_NONSCALAR_K_TWO_SIGN_H`: `¬ IsScalarK ctx d ∧ HasTwoSignH d`

The fourth quadrant (`IsScalarK ctx d ∧ HasTwoSignH d`) is ALREADY discharged unconditionally
to `False` inside `ii_three_cells_exhaustive` via frozen Module #193/#198/#202
(`ctx_strict_b2_false_of_scalar_K_two_sign_active_H`). Supplying checked whole-cell returns on
these three cells closes `V2.V.ROWS.Q.2.II` unconditionally at the original `1/100, 1/1000`
thresholds.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIFinitePartition

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeR1PositiveCone
open HeadlineShadowGQuantumB2NativeR2IISandwichMargin
open HeadlineShadowGQuantumB2NativeR2IISectorMargin
open HeadlineShadowGQuantumB2NativeR2IIOrbitSep
open HeadlineShadowGQuantumB2NativeR2IIReachedOrderSchur
open HeadlineShadowGQuantumB2NativeR2IIClockedOrbitAndNonProductClose
open HeadlineShadowGQuantumB2NativeR2IITwoSiteNonProductClose
open HeadlineShadowGQuantumB2R3EqEqFibreElim hiding matterBlock

private abbrev Label (B : Type) := Qubit × B

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Scalar-`K` action on `ω`: `d.Ktilde * ctx.ω.matrix = ± ctx.ω.matrix`. -/
def IsScalarK (ctx : QuantumContext B) (d : StrictIIContextData ctx) : Prop :=
  ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ d.Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix

/-- Two-sign active kernel `H`: both `+1` and `-1` reached-`f` sectors of `d.H` are nonzero. -/
def HasTwoSignH {ctx : QuantumContext B} (d : StrictIIContextData ctx) : Prop :=
  sectorH d.H d.f 1 ≠ 0 ∧ sectorH d.H d.f (-1) ≠ 0

/-- Cell `II_C1_SCALAR_K_ONE_SIGN_H`: `Ktilde` acts as a scalar `±1` on `ω`, and `H` is supported
in a single `f`-sign sector (note: by `#198/#202`, same-sign cross-order coarrival is also forced). -/
def IICell_C1_SCALAR_K_ONE_SIGN_H
    (ctx : QuantumContext B) (d : StrictIIContextData ctx) : Prop :=
  IsScalarK ctx d ∧ ¬ HasTwoSignH d

/-- Cell `II_C2_NONSCALAR_K_ONE_SIGN_H`: `Ktilde` has both `±1` eigenspaces on `supp(ω)`, and
`H` is supported in a single `f`-sign sector. -/
def IICell_C2_NONSCALAR_K_ONE_SIGN_H
    (ctx : QuantumContext B) (d : StrictIIContextData ctx) : Prop :=
  ¬ IsScalarK ctx d ∧ ¬ HasTwoSignH d

/-- Cell `II_C3_NONSCALAR_K_TWO_SIGN_H`: `Ktilde` has both `±1` eigenspaces on `supp(ω)`, and
`H` is active in both `+1` and `-1` `f`-sign sectors. -/
def IICell_C3_NONSCALAR_K_TWO_SIGN_H
    (ctx : QuantumContext B) (d : StrictIIContextData ctx) : Prop :=
  ¬ IsScalarK ctx d ∧ HasTwoSignH d

/-- **Exhaustiveness of the 3 Word-Independent Spectral/Sector Cells (with `SCALAR_K ∧ TWO_SIGN_H`
Already Discharged via Frozen Module #193/#202):** -/
theorem ii_three_cells_exhaustive
    (ctx : QuantumContext B) (d : StrictIIContextData ctx) :
    IICell_C1_SCALAR_K_ONE_SIGN_H ctx d ∨
    IICell_C2_NONSCALAR_K_ONE_SIGN_H ctx d ∨
    IICell_C3_NONSCALAR_K_TWO_SIGN_H ctx d := by
  by_cases hSc : IsScalarK ctx d
  · by_cases hTwo : HasTwoSignH d
    · exfalso
      obtain ⟨ε, hε, hKsc⟩ := hSc
      exact ctx_strict_b2_false_of_scalar_K_two_sign_active_H ctx d.H d.hH d.hd d.hn d.hk
        d.f d.hf d.Ktilde d.hKh d.hKsq d.hComm d.hCompare ε hε hKsc hTwo.1 hTwo.2
    · exact Or.inl ⟨hSc, hTwo⟩
  · by_cases hTwo : HasTwoSignH d
    · exact Or.inr (Or.inr ⟨hSc, hTwo⟩)
    · exact Or.inr (Or.inl ⟨hSc, hTwo⟩)

/-- **Pairwise Disjointness of the 3 Word-Independent Spectral/Sector Cells:** -/
theorem ii_three_cells_pairwise_disjoint
    (ctx : QuantumContext B) (d : StrictIIContextData ctx) :
    ¬ (IICell_C1_SCALAR_K_ONE_SIGN_H ctx d ∧ IICell_C2_NONSCALAR_K_ONE_SIGN_H ctx d) ∧
    ¬ (IICell_C1_SCALAR_K_ONE_SIGN_H ctx d ∧ IICell_C3_NONSCALAR_K_TWO_SIGN_H ctx d) ∧
    ¬ (IICell_C2_NONSCALAR_K_ONE_SIGN_H ctx d ∧ IICell_C3_NONSCALAR_K_TWO_SIGN_H ctx d) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨hSc, _⟩, ⟨hNSc, _⟩⟩; exact hNSc hSc
  · rintro ⟨⟨hSc, _⟩, ⟨hNSc, _⟩⟩; exact hNSc hSc
  · rintro ⟨⟨_, hNTwo⟩, ⟨_, hTwo⟩⟩; exact hNTwo hTwo

/-- **Frozen Exhaustive 3-Cell Partition Return for `V2.V.ROWS.Q.2.II`:**
On the exact original `V2.V.ROWS.Q.2.II` domain (matching `r2_ii_twosite_nonproduct_close`,
ZERO `hOrbitSepExit`, ZERO `hStrictII_data`), discharging the three word-independent cells
`II_C1_SCALAR_K_ONE_SIGN_H`, `II_C2_NONSCALAR_K_ONE_SIGN_H`, and `II_C3_NONSCALAR_K_TWO_SIGN_H`
yields `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`. -/
theorem quantum_strict_b2_r2_ii_exhaustive_3cell_partition
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hStrictExtracted :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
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
    (hC1 :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
        letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
        ∀ (ctx : QuantumContext (Fin rest))
          (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
          (d : StrictIIContextData ctx),
          m.core.order = .shared rest e →
          ctx.ω = m.point.matter →
          (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
          (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
          localCircuit wordLetters = ctx.T →
          localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
          ctx.T = reindexedCircuit m e m.core.word →
          partialTraceRight
            (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
            (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
          IICell_C1_SCALAR_K_ONE_SIGN_H ctx d →
          ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC2 :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
        letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
        ∀ (ctx : QuantumContext (Fin rest))
          (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
          (d : StrictIIContextData ctx),
          m.core.order = .shared rest e →
          ctx.ω = m.point.matter →
          (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
          (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
          localCircuit wordLetters = ctx.T →
          localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
          ctx.T = reindexedCircuit m e m.core.word →
          partialTraceRight
            (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
            (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
          IICell_C2_NONSCALAR_K_ONE_SIGN_H ctx d →
          ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC3 :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
        letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
        ∀ (ctx : QuantumContext (Fin rest))
          (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
          (d : StrictIIContextData ctx),
          m.core.order = .shared rest e →
          ctx.ω = m.point.matter →
          (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
          (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
          localCircuit wordLetters = ctx.T →
          localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
          ctx.T = reindexedCircuit m e m.core.word →
          partialTraceRight
            (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
            (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
          IICell_C3_NONSCALAR_K_TWO_SIGN_H ctx d →
          ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, wordLetters, temporalLetters, hOrder, hω, hWord, hTemp,
      hT, hTempCirc, hReidx, hOut⟩ :=
    quantum_model_to_context_with_temporal_word kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  have hNotB1 : ¬ IsDiagonalB1 ctx :=
    hStrictExtracted rest hrest e ctx wordLetters temporalLetters
      hOrder hω hWord hTemp hT hTempCirc hReidx
  obtain ⟨d⟩ := extracted_strictII_context_data kappa m hB hG hBg e hOrder ctx hω hReidx hNotB1
  rcases ii_three_cells_exhaustive ctx d with hc1 | hc2 | hc3
  · exact hC1 rest hrest e ctx wordLetters temporalLetters d
      hOrder hω hWord hTemp hT hTempCirc hReidx hOut hc1
  · exact hC2 rest hrest e ctx wordLetters temporalLetters d
      hOrder hω hWord hTemp hT hTempCirc hReidx hOut hc2
  · exact hC3 rest hrest e ctx wordLetters temporalLetters d
      hOrder hω hWord hTemp hT hTempCirc hReidx hOut hc3

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIFinitePartition

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeR2IISectorMargin
open HeadlineShadowGQuantumB2NativeR2IIFinitePartition

/-- **Short-Name Top-Level Export of Frozen 3-Cell Partition for `V2.V.ROWS.Q.2.II`:** -/
theorem ii_3cell_partition
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hStrictExtracted :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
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
    (hC1 :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
        letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
        ∀ (ctx : QuantumContext (Fin rest))
          (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
          (d : StrictIIContextData ctx),
          m.core.order = .shared rest e →
          ctx.ω = m.point.matter →
          (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
          (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
          localCircuit wordLetters = ctx.T →
          localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
          ctx.T = reindexedCircuit m e m.core.word →
          partialTraceRight
            (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
            (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
          IICell_C1_SCALAR_K_ONE_SIGN_H ctx d →
          ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC2 :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
        letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
        ∀ (ctx : QuantumContext (Fin rest))
          (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
          (d : StrictIIContextData ctx),
          m.core.order = .shared rest e →
          ctx.ω = m.point.matter →
          (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
          (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
          localCircuit wordLetters = ctx.T →
          localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
          ctx.T = reindexedCircuit m e m.core.word →
          partialTraceRight
            (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
            (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
          IICell_C2_NONSCALAR_K_ONE_SIGN_H ctx d →
          ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC3 :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
        letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
        ∀ (ctx : QuantumContext (Fin rest))
          (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
          (d : StrictIIContextData ctx),
          m.core.order = .shared rest e →
          ctx.ω = m.point.matter →
          (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
          (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
          localCircuit wordLetters = ctx.T →
          localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
          ctx.T = reindexedCircuit m e m.core.word →
          partialTraceRight
            (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
            (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
          IICell_C3_NONSCALAR_K_TWO_SIGN_H ctx d →
          ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  quantum_strict_b2_r2_ii_exhaustive_3cell_partition
    kappa m hB hG hBg hStrictExtracted hC1 hC2 hC3

end SixBirdsQGGR.Verdict
