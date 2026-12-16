import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IICell1Obstruction
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IICell3Obstruction

/-!
# Frozen 2-Cell Product / Non-Product Preparation Partition for `V2.V.ROWS.Q.2.II`
(`II_PRODUCT_2CELL_V2`)

Imports ONLY frozen verified modules `HeadlineShadowGQuantumB2NativeR2IICell1Obstruction` (`#205`)
and `HeadlineShadowGQuantumB2NativeR2IICell3Obstruction` (`#215`) with ZERO edits to any frozen
Lean file or frozen overlay and strictly standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]`.

## Key Structural Contributions (100% Word-Independent & Preparation-Only)
1. **Unconditional Absorption of One-Site Circuits (`allSiteA ∨ allSiteB`):**
   Every extracted strict-B2 Type-II circuit whose letters lie on a single site (`allSiteA` or
   `allSiteB`) is discharged unconditionally via `#198` `reachedOrderSchurForm_posSemidef_of_oneSite`
   before either open cell callback is invoked (alongside the already-discharged `ScalarK ∧ TwoSignH`
   quadrant from `#193`/`#202`).
2. **Strictly 2-Cell, Preparation-Only Exhaustive Partition (`II_PRODUCT_2CELL_V2`):**
   Replaces the 3-cell `IsScalarK × HasTwoSignH` split of `II_SPECTRAL_SECTOR_3CELL_V1` with a
   genuinely new, strictly 2-cell, preparation-only partition completely independent of `ctx.T`,
   `wordLetters`, `d.H`, `d.Ktilde`, and `d.f`:
   - **`II_C1_PRODUCT_OMEGA_V2` (`IICell_ProductOmega_V2 ctx`):**
     `∃ ρA ρB, ρA.PosSemidef ∧ ρB.PosSemidef ∧ ρA.trace = 1 ∧ ρB.trace = 1 ∧ ctx.ω.matrix = ρA ⊗ₖ ρB`
     (includes ALL pure separable `rank = 1` states, and unconditionally supplies
     `localLiftA_order_split_annihilation_of_product_omega` and
     `localLiftB_order_split_annihilation_of_product_omega` across every site-A and site-B letter
     in `ctx.G`!).
   - **`II_C2_NONPRODUCT_OMEGA_V2` (`IICell_NonProductOmega_V2 ctx`):**
     `¬ IICell_ProductOmega_V2 ctx` (strictly non-product separable preparations `r_op ≥ 2`).

Matches the exact model-level consumer signature of `ii_3cell_partition`
(`r2_ii_twosite_nonproduct_close`) with ZERO extra branch callbacks.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict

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
open HeadlineShadowGQuantumB2NativeR2IIFinitePartition
open HeadlineShadowGQuantumB2NativeR2IICell1Obstruction

section IIProduct2CellPartition

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Cell 1 (`II_C1_PRODUCT_OMEGA_V2`): product two-qubit preparation `ω = ρA ⊗ₖ ρB`
(includes all pure separable `rank = 1` preparations; automatically equips every site-A and site-B
letter in `ctx.G` with exact order-split annihilation!). -/
def IICell_ProductOmega_V2 (ctx : QuantumContext B) : Prop :=
  ∃ ρA ρB : CMatrix Qubit Qubit,
    ρA.PosSemidef ∧ ρB.PosSemidef ∧ ρA.trace = 1 ∧ ρB.trace = 1 ∧
    ctx.ω.matrix = ρA ⊗ₖ ρB

/-- Cell 2 (`II_C2_NONPRODUCT_OMEGA_V2`): strictly non-product separable preparation (`r_op ≥ 2`). -/
def IICell_NonProductOmega_V2 (ctx : QuantumContext B) : Prop :=
  ¬ IICell_ProductOmega_V2 ctx

/-- Pairwise disjointness of the 2 preparation-only cells of `II_PRODUCT_2CELL_V2`. -/
theorem ii_product_2cells_disjoint (ctx : QuantumContext B) :
    IICell_ProductOmega_V2 ctx → ¬ IICell_NonProductOmega_V2 ctx := by
  intro h1 h2
  exact h2 h1

/-- Exhaustiveness of `II_PRODUCT_2CELL_V2` on every `QuantumContext B`. -/
theorem ii_product_2cell_exhaustive (ctx : QuantumContext B) :
    IICell_ProductOmega_V2 ctx ∨ IICell_NonProductOmega_V2 ctx := by
  by_cases h : IICell_ProductOmega_V2 ctx
  · exact Or.inl h
  · exact Or.inr h

/-- **Universal Local-Letter Order-Split Annihilation Package on `II_C1_PRODUCT_OMEGA_V2`:**
Every product preparation `ω = ρA ⊗ₖ ρB` guarantees that BOTH order-resolved slices vanish for
EVERY `siteA` letter `localLiftA U ∈ ctx.G` and EVERY `siteB` letter `localLiftB V ∈ ctx.G` on
EVERY `X ∈ InQuantumShadowKernel ctx.ω.matrix ctx.T`! -/
theorem ii_product_letter_order_split_annihilation
    (ctx : QuantumContext B) (hProd : IICell_ProductOmega_V2 ctx) :
    ∃ ρA ρB : CMatrix Qubit Qubit,
      ρA.PosSemidef ∧ ρB.PosSemidef ∧ ρA.trace = 1 ∧ ρB.trace = 1 ∧
      ctx.ω.matrix = ρA ⊗ₖ ρB ∧
      (∀ U, localLiftA U ∈ ctx.G → ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
        orderSliceA U ρA X 0 = 0 ∧ orderSliceA U ρA X 1 = 0) ∧
      (∀ V, localLiftB V ∈ ctx.G → ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
        orderSliceB V ρB X 0 = 0 ∧ orderSliceB V ρB X 1 = 0) := by
  rcases hProd with ⟨ρA, ρB, hρA, hρB, hTrA, hTrB, hω⟩
  exact ⟨ρA, ρB, hρA, hρB, hTrA, hTrB, hω,
    fun U hU X hX => localLiftA_order_split_annihilation_of_product_omega ctx ρA ρB hρA hρB hTrB hω U hU X hX,
    fun V hV X hX => localLiftB_order_split_annihilation_of_product_omega ctx ρA ρB hρA hρB hTrA hω V hV X hX⟩

/-- **FROZEN 2-CELL PRODUCT / NON-PRODUCT PREPARATION PARTITION FOR `V2.V.ROWS.Q.2.II`
(`II_PRODUCT_2CELL_V2`, NATIVE `1/100, 1/1000` NO-GIE RETURN):**
Matches the exact original domain and literal `1/100, 1/1000` return of `ii_3cell_partition`
(`r2_ii_twosite_nonproduct_close`, ZERO `hOrbitSepExit`, ZERO `hStrictII_data`), while
unconditionally absorbing all one-site circuits (`allSiteA ∨ allSiteB` via `#198`) and the
`ScalarK ∧ TwoSignH` quadrant (`#193`/`#202`), and partitioning the entire remaining genuine
two-site domain into 2 strictly preparation-only, circuit-independent cells:
`II_C1_PRODUCT_OMEGA_V2` and `II_C2_NONPRODUCT_OMEGA_V2`. -/
theorem ii_product_2cell_partition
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
          (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
          StrictIIContextData ctx →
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
          ¬ ((∀ l ∈ wordLetters, isSiteALetter l) ∨ (∀ l ∈ wordLetters, isSiteBLetter l)) →
          IICell_ProductOmega_V2 ctx →
          ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC2 :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
        letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
        ∀ (ctx : QuantumContext (Fin rest))
          (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
          StrictIIContextData ctx →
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
          ¬ ((∀ l ∈ wordLetters, isSiteALetter l) ∨ (∀ l ∈ wordLetters, isSiteBLetter l)) →
          IICell_NonProductOmega_V2 ctx →
          ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  by_cases hAllOne :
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
          (∀ l ∈ wordLetters, isSiteALetter l) ∨ (∀ l ∈ wordLetters, isSiteBLetter l)
  · exact quantum_model_strict_b2_r2_ii_not_gie_of_oneSite_circuit
      kappa m hB hG hBg hStrictExtracted hAllOne
  · refine ii_3cell_partition kappa m hB hG hBg hStrictExtracted ?_ ?_ ?_
    · intro rest hrest e ctx wordLetters temporalLetters d
        hOrder hω hWord hTemp hT hTempCirc hReidx hOut _
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      by_cases hOne : (∀ l ∈ wordLetters, isSiteALetter l) ∨ (∀ l ∈ wordLetters, isSiteBLetter l)
      · have hOS : (∃ U, ctx.T = localLiftA U) ∨ (∃ V, ctx.T = localLiftB V) := by
          rcases hOne with hA | hB'
          · obtain ⟨U, hU⟩ := localCircuit_allSiteA_eq_localLiftA wordLetters hA
            exact Or.inl ⟨U, hT.symm.trans hU⟩
          · obtain ⟨V, hV⟩ := localCircuit_allSiteB_eq_localLiftB wordLetters hB'
            exact Or.inr ⟨V, hT.symm.trans hV⟩
        have hPPT : (Classification.partialTranspose
            (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef := by
          rw [← hOut]
          apply isPSDProductSum_ppt
          rcases hOS with ⟨U, hU⟩ | ⟨V, hV⟩
          · rw [hU]
            exact localLiftA_terminalMatter_isPSDProductSum ctx.ω.matrix ctx.hSep U _
              (m.point.mediator.reindex e).positive
          · rw [hV]
            exact localLiftB_terminalMatter_isPSDProductSum ctx.ω.matrix ctx.hSep V _
              (m.point.mediator.reindex e).positive
        exact not_gie_of_ppt m hPPT
      · rcases ii_product_2cell_exhaustive ctx with hP | hNP
        · exact hC1 rest hrest e ctx wordLetters temporalLetters d
            hOrder hω hWord hTemp hT hTempCirc hReidx hOut hOne hP
        · exact hC2 rest hrest e ctx wordLetters temporalLetters d
            hOrder hω hWord hTemp hT hTempCirc hReidx hOut hOne hNP
    · intro rest hrest e ctx wordLetters temporalLetters d
        hOrder hω hWord hTemp hT hTempCirc hReidx hOut _
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      by_cases hOne : (∀ l ∈ wordLetters, isSiteALetter l) ∨ (∀ l ∈ wordLetters, isSiteBLetter l)
      · have hOS : (∃ U, ctx.T = localLiftA U) ∨ (∃ V, ctx.T = localLiftB V) := by
          rcases hOne with hA | hB'
          · obtain ⟨U, hU⟩ := localCircuit_allSiteA_eq_localLiftA wordLetters hA
            exact Or.inl ⟨U, hT.symm.trans hU⟩
          · obtain ⟨V, hV⟩ := localCircuit_allSiteB_eq_localLiftB wordLetters hB'
            exact Or.inr ⟨V, hT.symm.trans hV⟩
        have hPPT : (Classification.partialTranspose
            (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef := by
          rw [← hOut]
          apply isPSDProductSum_ppt
          rcases hOS with ⟨U, hU⟩ | ⟨V, hV⟩
          · rw [hU]
            exact localLiftA_terminalMatter_isPSDProductSum ctx.ω.matrix ctx.hSep U _
              (m.point.mediator.reindex e).positive
          · rw [hV]
            exact localLiftB_terminalMatter_isPSDProductSum ctx.ω.matrix ctx.hSep V _
              (m.point.mediator.reindex e).positive
        exact not_gie_of_ppt m hPPT
      · rcases ii_product_2cell_exhaustive ctx with hP | hNP
        · exact hC1 rest hrest e ctx wordLetters temporalLetters d
            hOrder hω hWord hTemp hT hTempCirc hReidx hOut hOne hP
        · exact hC2 rest hrest e ctx wordLetters temporalLetters d
            hOrder hω hWord hTemp hT hTempCirc hReidx hOut hOne hNP
    · intro rest hrest e ctx wordLetters temporalLetters d
        hOrder hω hWord hTemp hT hTempCirc hReidx hOut _
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      by_cases hOne : (∀ l ∈ wordLetters, isSiteALetter l) ∨ (∀ l ∈ wordLetters, isSiteBLetter l)
      · have hOS : (∃ U, ctx.T = localLiftA U) ∨ (∃ V, ctx.T = localLiftB V) := by
          rcases hOne with hA | hB'
          · obtain ⟨U, hU⟩ := localCircuit_allSiteA_eq_localLiftA wordLetters hA
            exact Or.inl ⟨U, hT.symm.trans hU⟩
          · obtain ⟨V, hV⟩ := localCircuit_allSiteB_eq_localLiftB wordLetters hB'
            exact Or.inr ⟨V, hT.symm.trans hV⟩
        have hPPT : (Classification.partialTranspose
            (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef := by
          rw [← hOut]
          apply isPSDProductSum_ppt
          rcases hOS with ⟨U, hU⟩ | ⟨V, hV⟩
          · rw [hU]
            exact localLiftA_terminalMatter_isPSDProductSum ctx.ω.matrix ctx.hSep U _
              (m.point.mediator.reindex e).positive
          · rw [hV]
            exact localLiftB_terminalMatter_isPSDProductSum ctx.ω.matrix ctx.hSep V _
              (m.point.mediator.reindex e).positive
        exact not_gie_of_ppt m hPPT
      · rcases ii_product_2cell_exhaustive ctx with hP | hNP
        · exact hC1 rest hrest e ctx wordLetters temporalLetters d
            hOrder hω hWord hTemp hT hTempCirc hReidx hOut hOne hP
        · exact hC2 rest hrest e ctx wordLetters temporalLetters d
            hOrder hω hWord hTemp hT hTempCirc hReidx hOut hOne hNP

end IIProduct2CellPartition

end SixBirdsQGGR.Verdict
