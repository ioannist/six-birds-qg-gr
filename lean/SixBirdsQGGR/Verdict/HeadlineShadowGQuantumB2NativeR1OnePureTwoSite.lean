import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureSignBlock
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Closing

/-! Native one-pure returns for local words supported on a single site. -/

noncomputable section

set_option autoImplicit false

open scoped Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureTwoSite

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR1OnePureSignBlock HeadlineShadowGQuantumB2R3

open private siteB_product_readout from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private localCircuit_siteA_map localCircuit_siteB_map from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Closing

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev LocalGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)
private abbrev QMat := CMatrix Qubit Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- A Bob-only terminal keeps Alice's positive source factor. The Bob
partial transpose is the ordinary transpose on the active positive marginal. -/
theorem onePure_siteB_terminal_ppt (ctx : QuantumContext B)
    (u : Qubit → ℂ) (τ : QMat) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (g : LocalGate B) (hT : ctx.T = localLiftB g)
    (X : BusMat B) (hX : X.PosSemidef) :
    (Classification.partialTranspose (terminalMatter ctx X)).PosSemidef := by
  change (Classification.partialTranspose (nativeMatterReadout ctx.T ctx.ω.matrix X)).PosSemidef
  rw [hT, hω, siteB_product_readout, Classification.partialTranspose_kronecker]
  exact (Matrix.posSemidef_vecMulVec_self_star u).kronecker
    (Matrix.posSemidef_transpose_iff.mpr
      (partialTraceRight_posSemidef ((hτ.kronecker hX).mul_mul_conjTranspose_same g)))

/-- Native threshold exclusion for Bob-only terminals. -/
theorem onePure_siteB_terminal_not_gie (m : Model) (ctx : QuantumContext B)
    (u : Qubit → ℂ) (τ : QMat) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (g : LocalGate B) (hT : ctx.T = localLiftB g) (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut]
  exact onePure_siteB_terminal_ppt ctx u τ hτ hω g hT ρ.matrix ρ.positive

/-- Collapse a word of Alice letters or a word of Bob letters using the actual
multiplication convention of `localCircuit`. The empty word is included. -/
theorem onePure_single_site_word_ppt (ctx : QuantumContext B)
    (u : Qubit → ℂ) (τ : QMat) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hWord : (∃ gs : List (LocalGate B), word = gs.map LocalLetter.siteA) ∨
      (∃ gs : List (LocalGate B), word = gs.map LocalLetter.siteB))
    (X : BusMat B) (hX : X.PosSemidef) :
    (Classification.partialTranspose (terminalMatter ctx X)).PosSemidef := by
  rcases hWord with ⟨gs, rfl⟩ | ⟨gs, rfl⟩
  · rw [localCircuit_siteA_map] at hT
    exact onePure_siteA_terminal_ppt ctx u τ hτ hω _ hT X hX
  · rw [localCircuit_siteB_map] at hT
    exact onePure_siteB_terminal_ppt ctx u τ hτ hω _ hT X hX

/-- Native threshold exclusion for the single-site word branch. -/
theorem onePure_single_site_word_not_gie (m : Model) (ctx : QuantumContext B)
    (u : Qubit → ℂ) (τ : QMat) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hWord : (∃ gs : List (LocalGate B), word = gs.map LocalLetter.siteA) ∨
      (∃ gs : List (LocalGate B), word = gs.map LocalLetter.siteB))
    (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut]
  exact onePure_single_site_word_ppt ctx u τ hτ hω word hT hWord ρ.matrix ρ.positive

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureTwoSite
