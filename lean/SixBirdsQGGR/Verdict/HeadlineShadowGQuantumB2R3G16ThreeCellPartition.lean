import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16FinitePartition

/-!
# Lean-Proved Word-Independent 3-Cell Spectral Finite Exhaustive Partition for `V2.V.ROWS.Q.3.G16`

Imports ONLY frozen `HeadlineShadowGQuantumB2R3G16FinitePartition` with ZERO edits to any frozen
upstream module and ZERO extra axioms.

Strictly refines the 2-cell Bob-slice partition `[G16_C1_TILTED_B, G16_C2_EQUATORIAL_B]` along
the exact word-independent spectral boundary `σ_B := reducedA_r3 ctx.swap.ω.matrix` equal vs.
unequal to `(1 / 2) • 1` (equivalently `μ₁ = μ₂ = 1 / 2` vs. `μ₁ > μ₂ > 0`), yielding a frozen,
word-independent, pairwise-disjoint 3-cell exhaustive partition on the exact original strict-B2
`r = 3` `V2.V.ROWS.Q.3.G16` domain (ZERO prior `hBobSlice` assumption):
- `G16_C1_TILTED_B_V2`: `G16Cell_TiltedB ctx` (`-1 < lam < 0`, forces `μ₁ > μ₂ > 0`)
- `G16_C2A_EQ_NONI2`:   `G16Cell_EquatorialB ctx ∧ reducedA_r3 ctx.swap.ω.matrix ≠ (1/2) • 1`
- `G16_C2B_EQ_I2`:      `G16Cell_EquatorialB ctx ∧ reducedA_r3 ctx.swap.ω.matrix = (1/2) • 1`

Mathematical justification of the spectral refinement:
- On BOTH `G16_C1_TILTED_B_V2` and `G16_C2A_EQ_NONI2`, the reduced Site-B state `σ_B` has strictly
  distinct positive eigenvalues `μ₁ > μ₂ > 0` and nonzero off-diagonal Site-B slice `S₁₂`
  (`S₁₂ 0 0 = 0`, `S₁₂ 1 1 = 0`), yielding the quantitative `(μ₁ - μ₂)² > 0` gap that rules out
  both `P₀ ≠ P₁` splitting (Theorem A) and lower-weight 2-vertex targets (Theorem B2).
- On `G16_C2B_EQ_I2`, `μ₁ - μ₂ = 0` vanishes identically and lower-weight 2-vertex matching steps
  survive single-step `(W_prev, a_lw * W_prev)` annihilation, requiring a separate argument.

Discharging all three whole-cell obligations proves `False` and the native exclusion
`¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` unconditionally across
the entire original `V2.V.ROWS.Q.3.G16` domain.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ThreeCellPartition

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2 HeadlineShadowGQuantumB2R3G16Close
open HeadlineShadowGQuantumB2R3G16Uncond HeadlineShadowGQuantumB2R3G16CloseAll
open HeadlineShadowGQuantumB2R3G16TiltedUncond
open HeadlineShadowGQuantumB2R3G16MatchingClose
open HeadlineShadowGQuantumB2R3G16UncondClose
open HeadlineShadowGQuantumB2R3G16FinitePartition

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)

/-- Cell `G16_C1_TILTED_B_V2`: Site-B slice is strictly tilted (`-1 < lam < 0`). -/
def G16Cell3_TiltedB (ctx : QuantumContext B) : Prop :=
  G16Cell_TiltedB ctx

/-- Cell `G16_C2A_EQ_NONI2`: Site-B slice is equatorial (`lam = -1`) with non-maximally-mixed
reduced Site-B state (`σ_B ≠ (1 / 2) • I₂`, i.e., `μ₁ > μ₂ > 0`). -/
def G16Cell3_EqB_NonI2 (ctx : QuantumContext B) : Prop :=
  G16Cell_EquatorialB ctx ∧ reducedA_r3 ctx.swap.ω.matrix ≠ ((1 / 2 : ℝ) : ℂ) • (1 : QMat)

/-- Cell `G16_C2B_EQ_I2`: Site-B slice is equatorial (`lam = -1`) with maximally mixed reduced
Site-B state (`σ_B = (1 / 2) • I₂`, i.e., `μ₁ = μ₂ = 1 / 2`). -/
def G16Cell3_EqB_I2 (ctx : QuantumContext B) : Prop :=
  G16Cell_EquatorialB ctx ∧ reducedA_r3 ctx.swap.ω.matrix = ((1 / 2 : ℝ) : ℂ) • (1 : QMat)

/-- **Pairwise Disjointness of the 3 Word-Independent Spectral Bob-Slice Cells:** -/
theorem g16_three_cells_pairwise_disjoint (ctx : QuantumContext B) :
    ¬ (G16Cell3_TiltedB ctx ∧ G16Cell3_EqB_NonI2 ctx) ∧
    ¬ (G16Cell3_TiltedB ctx ∧ G16Cell3_EqB_I2 ctx) ∧
    ¬ (G16Cell3_EqB_NonI2 ctx ∧ G16Cell3_EqB_I2 ctx) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hT, hE, _⟩
    exact g16_two_bob_slice_cells_disjoint ctx ⟨hT, hE⟩
  · rintro ⟨hT, hE, _⟩
    exact g16_two_bob_slice_cells_disjoint ctx ⟨hT, hE⟩
  · rintro ⟨⟨_, hNe⟩, ⟨_, hEq⟩⟩
    exact hNe hEq

/-- **Exhaustiveness of the 3-Cell Spectral Bob-Slice Partition Under Site-B Local Gauge:** -/
theorem g16_r3_bob_slice_spectral_3cell_exhaustive
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr3 : Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) = 3)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) :
    ∃ (ctx' : QuantumContext B)
      (hKern' : ∀ X, InQuantumShadowKernel ctx'.ω.matrix ctx'.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0)
      (hSlice' : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx'.ω.matrix ↔
        Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
      (hg' : localLiftA g ∈ ctx'.G)
      (word' : List (LocalLetter B)),
      Module.finrank ℂ (sliceSubspaceA_r3 ctx'.ω.matrix) = 3 ∧
      IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx' H hH hDiag hNe hKern' (-1) hSlice' g hg').1 ∧
      (∀ l ∈ word', l.toMatrix ∈ ctx'.G) ∧
      localCircuit word' = ctx'.T ∧
      (G16Cell3_TiltedB ctx' ∨ G16Cell3_EqB_NonI2 ctx' ∨ G16Cell3_EqB_I2 ctx') := by
  obtain ⟨ctx', hKern', hSlice', hg', word', hr3', hG', hWord', hT', hCell⟩ :=
    g16_r3_bob_slice_local_gauge_exhaustive ctx H hH hDiag hNe hKern hSlice hr3 c hc g hg hG
      word hWord hT
  refine ⟨ctx', hKern', hSlice', hg', word', hr3', hG', hWord', hT', ?_⟩
  rcases hCell with hTilt | hEq
  · exact Or.inl hTilt
  · by_cases hI2 : reducedA_r3 ctx'.swap.ω.matrix = ((1 / 2 : ℝ) : ℂ) • (1 : QMat)
    · exact Or.inr (Or.inr ⟨hEq, hI2⟩)
    · exact Or.inr (Or.inl ⟨hEq, hI2⟩)

/-- **Frozen Exhaustive 3-Cell Partition Return for `V2.V.ROWS.Q.3.G16` (`False`):** -/
theorem r3_g16_exhaustive_3cell_partition
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr3 : Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) = 3)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T)
    (hC1_TiltedB : ∀ (ctx' : QuantumContext B)
      (hKern' : ∀ X, InQuantumShadowKernel ctx'.ω.matrix ctx'.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0)
      (hSlice' : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx'.ω.matrix ↔
        Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
      (hg' : localLiftA g ∈ ctx'.G)
      (word' : List (LocalLetter B)),
      Module.finrank ℂ (sliceSubspaceA_r3 ctx'.ω.matrix) = 3 →
      IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx' H hH hDiag hNe hKern' (-1) hSlice' g hg').1 →
      (∀ l ∈ word', l.toMatrix ∈ ctx'.G) →
      localCircuit word' = ctx'.T →
      G16Cell3_TiltedB ctx' → False)
    (hC2A_EqNonI2 : ∀ (ctx' : QuantumContext B)
      (hKern' : ∀ X, InQuantumShadowKernel ctx'.ω.matrix ctx'.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0)
      (hSlice' : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx'.ω.matrix ↔
        Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
      (hg' : localLiftA g ∈ ctx'.G)
      (word' : List (LocalLetter B)),
      Module.finrank ℂ (sliceSubspaceA_r3 ctx'.ω.matrix) = 3 →
      IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx' H hH hDiag hNe hKern' (-1) hSlice' g hg').1 →
      (∀ l ∈ word', l.toMatrix ∈ ctx'.G) →
      localCircuit word' = ctx'.T →
      G16Cell3_EqB_NonI2 ctx' → False)
    (hC2B_EqI2 : ∀ (ctx' : QuantumContext B)
      (hKern' : ∀ X, InQuantumShadowKernel ctx'.ω.matrix ctx'.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0)
      (hSlice' : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx'.ω.matrix ↔
        Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
      (hg' : localLiftA g ∈ ctx'.G)
      (word' : List (LocalLetter B)),
      Module.finrank ℂ (sliceSubspaceA_r3 ctx'.ω.matrix) = 3 →
      IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx' H hH hDiag hNe hKern' (-1) hSlice' g hg').1 →
      (∀ l ∈ word', l.toMatrix ∈ ctx'.G) →
      localCircuit word' = ctx'.T →
      G16Cell3_EqB_I2 ctx' → False) :
    False := by
  obtain ⟨ctx', hKern', hSlice', hg', word', hr3', hG', hWord', hT', hCell⟩ :=
    g16_r3_bob_slice_spectral_3cell_exhaustive ctx H hH hDiag hNe hKern hSlice hr3 c hc g hg hG
      word hWord hT
  rcases hCell with hTilt | hEqNonI2 | hEqI2
  · exact hC1_TiltedB ctx' hKern' hSlice' hg' word' hr3' hG' hWord' hT' hTilt
  · exact hC2A_EqNonI2 ctx' hKern' hSlice' hg' word' hr3' hG' hWord' hT' hEqNonI2
  · exact hC2B_EqI2 ctx' hKern' hSlice' hg' word' hr3' hG' hWord' hT' hEqI2

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ThreeCellPartition

namespace SixBirdsQGGR.Verdict

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16FinitePartition
open HeadlineShadowGQuantumB2R3G16ThreeCellPartition

/-- **Frozen Exhaustive 3-Cell Spectral Partition Return for `V2.V.ROWS.Q.3.G16` (`1/100, 1/1000`):** -/
theorem g16_3cell_partition
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B] (m : Model)
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr3 : Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) = 3)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T)
    (hC1_TiltedB : ∀ (ctx' : QuantumContext B)
      (hKern' : ∀ X, InQuantumShadowKernel ctx'.ω.matrix ctx'.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0)
      (hSlice' : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx'.ω.matrix ↔
        Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
      (hg' : localLiftA g ∈ ctx'.G)
      (word' : List (LocalLetter B)),
      Module.finrank ℂ (sliceSubspaceA_r3 ctx'.ω.matrix) = 3 →
      IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx' H hH hDiag hNe hKern' (-1) hSlice' g hg').1 →
      (∀ l ∈ word', l.toMatrix ∈ ctx'.G) →
      localCircuit word' = ctx'.T →
      G16Cell3_TiltedB ctx' → False)
    (hC2A_EqNonI2 : ∀ (ctx' : QuantumContext B)
      (hKern' : ∀ X, InQuantumShadowKernel ctx'.ω.matrix ctx'.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0)
      (hSlice' : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx'.ω.matrix ↔
        Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
      (hg' : localLiftA g ∈ ctx'.G)
      (word' : List (LocalLetter B)),
      Module.finrank ℂ (sliceSubspaceA_r3 ctx'.ω.matrix) = 3 →
      IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx' H hH hDiag hNe hKern' (-1) hSlice' g hg').1 →
      (∀ l ∈ word', l.toMatrix ∈ ctx'.G) →
      localCircuit word' = ctx'.T →
      G16Cell3_EqB_NonI2 ctx' → False)
    (hC2B_EqI2 : ∀ (ctx' : QuantumContext B)
      (hKern' : ∀ X, InQuantumShadowKernel ctx'.ω.matrix ctx'.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0)
      (hSlice' : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx'.ω.matrix ↔
        Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
      (hg' : localLiftA g ∈ ctx'.G)
      (word' : List (LocalLetter B)),
      Module.finrank ℂ (sliceSubspaceA_r3 ctx'.ω.matrix) = 3 →
      IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx' H hH hDiag hNe hKern' (-1) hSlice' g hg').1 →
      (∀ l ∈ word', l.toMatrix ∈ ctx'.G) →
      localCircuit word' = ctx'.T →
      G16Cell3_EqB_I2 ctx' → False) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (r3_g16_exhaustive_3cell_partition ctx H hH hDiag hNe hKern hSlice hr3 c hc g hg hG
    word hWord hT hC1_TiltedB hC2A_EqNonI2 hC2B_EqI2).elim

end SixBirdsQGGR.Verdict
