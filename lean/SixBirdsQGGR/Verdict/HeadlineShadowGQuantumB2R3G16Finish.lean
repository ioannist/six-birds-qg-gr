import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16CloseAll
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchFinish

/-! The reached matter sign and the tilted-B return for all-large strict G16. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Finish

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3G16AndLe2
open HeadlineShadowGQuantumB2R3G16Master HeadlineShadowGQuantumB2R3G16CloseAll
open HeadlineShadowGQuantumB2R3EqMatchFinish HeadlineShadowGQuantumB2NativeComponentsClose

open private liftA_mem_swap_iff swap_kernel r3_ge3_tilted_split_or_local_empty from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "QMat" => CMatrix Qubit Qubit

section AllLarge

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
variable (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
variable (hLarge : ∀ d : GraphComp H hH, 3 ≤ (compSet H hH d).card)
variable (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
variable (hG : IsR3G16Gate
  (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)

include hDiag hNe hKern hSlice hr hLarge g hg hG in
/-- The exact reached matter reflection cannot have a single sign on the
preparation support of any all-large strict G16 context. -/
theorem r3_all_large_g16_not_single_matter_sign
    (K : CMatrix Path Path) (f : (Qubit × B) → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b, f (0,b) = -f (1,b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hWeighted : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    K * ctx.ω.matrix ≠ ε • ctx.ω.matrix := by
  apply strict_phase_not_single_matter_sign_of_nonsingleton_components
    ctx H hH hDiag hNe hKern _ K f hf hOpp hK hComm hSq hWeighted ε hε
  intro d
  rw [(r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice d (hLarge d) g hg hG).1]
  decide

variable (lam : ℝ) (hlo : -1 < lam) (hhi : lam < 0)
variable (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
  Y 0 0 + (lam : ℂ) * Y 1 1 = 0)

include hDiag hNe hKern hSlice hr hLarge g hg hG hlo hhi hSliceB in
/-- Each admitted Alice or tilted-Bob letter transports a whole component
to a whole component, including after a Bob move. -/
theorem r3_ge3_g16A_tiltedB_word_component_transport
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (c : GraphComp H hH) :
    ∃ d : GraphComp H hH,
      localCircuit word * ((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj (compSet H hH c)) * (localCircuit word)ᴴ =
        ((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj (compSet H hH d)) := by
  apply r3_ge3_g16A_word_transports_saturated_support_of_all_large
    ctx H hH hDiag hNe hKern hSlice hr g hg hG hLarge word hWord _ c
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  intro b hb
  exact r3_ge3_tilted_split_or_local_empty ctx.swap H hH hDiag hNe
    (fun X => (swap_kernel ctx X).trans (hKern X))
    c (hLarge c) hrB lam hlo.le hhi hlo.ne' hSliceB b
    ((liftA_mem_swap_iff ctx b).mpr (hWord _ hb))

include hDiag hNe hKern hSlice hr hLarge g hg hG hlo hhi hSliceB in
/-- The transported component would have four destinations. The defining
strict kernel requires five population directions from that component. -/
theorem r3_ge3_g16A_exclusion_of_tiltedB_and_all_large
    (terminal : List (LocalLetter B)) (hLetters : ∀ l ∈ terminal, l.toMatrix ∈ ctx.G)
    (hTerminal : localCircuit terminal = ctx.T) : False := by
  let c := compOf H hH (0, Classical.choice ‹Nonempty B›)
  obtain ⟨d, hMove⟩ := r3_ge3_g16A_tiltedB_word_component_transport ctx H hH hDiag hNe
    hKern hSlice hr hLarge g hg hG lam hlo hhi hSliceB terminal hLetters c
  rw [hTerminal] at hMove
  exact r3_ge3_g16A_terminal_no_four_label_transport ctx H hH hDiag hNe hKern hSlice hr
    c (hLarge c) g hg hG _ ((r3_g16_comp_structure ctx hr H hH hDiag hNe hKern
      hSlice d (hLarge d) g hg hG).1.le) hMove

include hDiag hNe hKern hSlice hr hLarge hlo hhi hSliceB in
/-- The defining terminal is PPT on every PSD mediator input in the
all-large equatorial-A and tilted-B branch. -/
theorem r3_ge3_equatorialA_tiltedB_ppt_of_all_large_terminal
    (terminal : List (LocalLetter B)) (hLetters : ∀ l ∈ terminal, l.toMatrix ∈ ctx.G)
    (hTerminal : localCircuit terminal = ctx.T) (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))).PosSemidef := by
  let c := compOf H hH (0, Classical.choice ‹Nonempty B›)
  rw [← hTerminal]
  apply r3_ge3_equatorialA_tiltedB_ppt_of_g16 ctx H hH hDiag hNe hKern c (hLarge c) hr
    hSlice lam hlo hhi hSliceB terminal hLetters ρ hρ
  rintro ⟨q, hq, hQ⟩
  exact (r3_ge3_g16A_exclusion_of_tiltedB_and_all_large ctx H hH hDiag hNe hKern
    hSlice hr hLarge q hq hQ lam hlo hhi hSliceB terminal hLetters hTerminal).elim

include hDiag hNe hKern hSlice hr hLarge hlo hhi hSliceB in
/-- The all-large tilted-B PPT return excludes the native positive
entanglement threshold after identifying the actual marginal. -/
theorem quantum_strict_b2_r3_g16_tiltedB_not_gie (m : Model)
    (terminal : List (LocalLetter B)) (hLetters : ∀ l ∈ terminal, l.toMatrix ∈ ctx.G)
    (hTerminal : localCircuit terminal = ctx.T) (ρ : Density (Qubit × B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ.matrix) * ctx.Tᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut]
  exact r3_ge3_equatorialA_tiltedB_ppt_of_all_large_terminal ctx H hH hDiag hNe hKern
    hSlice hr hLarge lam hlo hhi hSliceB terminal hLetters hTerminal ρ.matrix ρ.positive

end AllLarge

/-- Extract a mixed matter sign from the literal reached comparison on
the same all-large G16 context. -/
theorem ctx_reached_all_large_g16_mixed_matter_sign
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (hLarge : ∀ d : GraphComp H hH, 3 ≤ (compSet H hH d).card)
    (g : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)))
    (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate
      (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1) :
    ∃ (K : CMatrix Path Path) (f : Qubit × Fin rest → ℂ),
      (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b, f (0,b) = -f (1,b)) ∧
      K.IsHermitian ∧ Commute K ctx.ω.matrix ∧ K * K * ctx.ω.matrix = ctx.ω.matrix ∧
      reachedOrderReflection ctx *
        (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f ∧
      (∀ ε : ℂ, (ε = 1 ∨ ε = -1) → K * ctx.ω.matrix ≠ ε • ctx.ω.matrix) := by
  obtain ⟨K, f, hf, hOpp, hK, hComm, hSq, hWeighted⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hOrder ctx hω hT
  exact ⟨K, f, hf, hOpp, hK, hComm, hSq, hWeighted,
    r3_all_large_g16_not_single_matter_sign ctx H hH hDiag hNe hKern hSlice hr hLarge
      g hg hG K f hf hOpp hK hComm hSq hWeighted⟩

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Finish
