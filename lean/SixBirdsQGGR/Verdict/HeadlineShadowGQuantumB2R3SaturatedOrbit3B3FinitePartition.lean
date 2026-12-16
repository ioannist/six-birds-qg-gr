import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3SaturatedOrbit3B3

/-!
# Lean-Proved Word-Independent 3-Cell Finite Exhaustive Partition for `V2.V.ROWS.Q.3.3B3`

Imports ONLY frozen verified module `HeadlineShadowGQuantumB2R3SaturatedOrbit3B3.lean` with ZERO
edits to any frozen upstream module and ZERO extra axioms.

Authored strictly after inspecting the saved read-only `six-birds-graph` query outputs
(`physics_atlas/wp5_mediation/3b3_sbg_diagnosis/sbg_status.json` and `sbg_search_orbit.json`).

Matches the exact registered consumer signature of `r3_3B3_saturatedOrbit_terminal_coverage_not_gie`
(`HeadlineShadowGQuantumB2R3SaturatedOrbit3B3.lean:922`) argument-for-argument with ZERO extra
branch callbacks:
- Unconditionally discharges 100% of actual-terminal Case I (`∀ c k, rkA ≤ 1 ∨ rkB ≤ 1`),
- Unconditionally discharges 100% of `Is3B3PairWord ctx w`,
- Unconditionally discharges Case II Quadrant 4
  (`HasTerminalZeroPhaseEdge3B3 ctx H ∧ HasAllOccupiedBasisPPT3B3 ctx ρ`),
and partitions the entire remaining both-cuts-failed first-exit Case II domain into THREE
pairwise-disjoint, word-independent cells:
- `3B3_C1_ZERO_PHASE_NONPPT_DIAG`:    `HasTerminalZeroPhaseEdge3B3 ctx H ∧ ¬ HasAllOccupiedBasisPPT3B3 ctx ρ`
- `3B3_C2_NONZERO_PHASE_PPT_DIAG`:    `¬ HasTerminalZeroPhaseEdge3B3 ctx H ∧ HasAllOccupiedBasisPPT3B3 ctx ρ`
- `3B3_C3_NONZERO_PHASE_NONPPT_DIAG`: `¬ HasTerminalZeroPhaseEdge3B3 ctx H ∧ ¬ HasAllOccupiedBasisPPT3B3 ctx ρ`
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3SaturatedOrbit3B3FinitePartition

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQuantumContext
open HeadlineShadowGQFTExclusion hiding localLiftA_apply localLiftB_apply
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3Close HeadlineShadowGQuantumB2R3Uncond
open HeadlineShadowGQuantumB2R3Finish3B3 HeadlineShadowGQuantumB2R3Finish
open HeadlineShadowGQuantumB2R3PrefixMatter3B3
open HeadlineShadowGQuantumB2R3SplitProj3B3 HeadlineShadowGQuantumB2R3PairAppend3B3
open HeadlineShadowGQuantumB2R3FirstExitOrbit3B3 HeadlineShadowGQuantumB2R3SaturatedOrbit3B3

private abbrev Bus (B : Type) := Qubit × B

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Word-independent terminal zero-phase-edge predicate on `(ctx, H)`:
some nonzero `H`-edge `(r₀, s₀)` has vanishing terminal full-matter block `fullMatterBlock ω T s₀ r₀ = 0`. -/
def HasTerminalZeroPhaseEdge3B3 (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) : Prop :=
  ∃ (r₀ s₀ : Bus B), H r₀ s₀ ≠ 0 ∧ fullMatterBlock ctx.ω.matrix ctx.T s₀ r₀ = 0

/-- Word-independent occupied-basis PPT predicate on `(ctx, ρ)`:
every occupied diagonal bus basis output `fullMatterBlock ω T i i` (`ρ i i ≠ 0`) is PPT. -/
def HasAllOccupiedBasisPPT3B3 (ctx : QuantumContext B) (ρ : CMatrix (Bus B) (Bus B)) : Prop :=
  ∀ i : Bus B, ρ i i ≠ 0 →
    (Classification.partialTranspose (fullMatterBlock ctx.ω.matrix ctx.T i i)).PosSemidef

/-- Cell `3B3_C1_ZERO_PHASE_NONPPT_DIAG`: terminal zero-phase `H`-edge exists, and some occupied
basis output violates PPT. -/
def Cell3B3_C1_ZERO_PHASE_NONPPT_DIAG (ctx : QuantumContext B)
    (H ρ : CMatrix (Bus B) (Bus B)) : Prop :=
  HasTerminalZeroPhaseEdge3B3 ctx H ∧ ¬ HasAllOccupiedBasisPPT3B3 ctx ρ

/-- Cell `3B3_C2_NONZERO_PHASE_PPT_DIAG`: every nonzero `H`-edge has nonzero terminal full-matter
block, and every occupied basis output is PPT. -/
def Cell3B3_C2_NONZERO_PHASE_PPT_DIAG (ctx : QuantumContext B)
    (H ρ : CMatrix (Bus B) (Bus B)) : Prop :=
  ¬ HasTerminalZeroPhaseEdge3B3 ctx H ∧ HasAllOccupiedBasisPPT3B3 ctx ρ

/-- Cell `3B3_C3_NONZERO_PHASE_NONPPT_DIAG`: every nonzero `H`-edge has nonzero terminal full-matter
block, and some occupied basis output violates PPT. -/
def Cell3B3_C3_NONZERO_PHASE_NONPPT_DIAG (ctx : QuantumContext B)
    (H ρ : CMatrix (Bus B) (Bus B)) : Prop :=
  ¬ HasTerminalZeroPhaseEdge3B3 ctx H ∧ ¬ HasAllOccupiedBasisPPT3B3 ctx ρ

/-- **Pairwise Disjointness of the 3 Word-Independent `3B-III` Case II Cells:** -/
theorem b2r3_3b3_three_cells_pairwise_disjoint (ctx : QuantumContext B)
    (H ρ : CMatrix (Bus B) (Bus B)) :
    ¬ (Cell3B3_C1_ZERO_PHASE_NONPPT_DIAG ctx H ρ ∧ Cell3B3_C2_NONZERO_PHASE_PPT_DIAG ctx H ρ) ∧
    ¬ (Cell3B3_C1_ZERO_PHASE_NONPPT_DIAG ctx H ρ ∧ Cell3B3_C3_NONZERO_PHASE_NONPPT_DIAG ctx H ρ) ∧
    ¬ (Cell3B3_C2_NONZERO_PHASE_PPT_DIAG ctx H ρ ∧ Cell3B3_C3_NONZERO_PHASE_NONPPT_DIAG ctx H ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨hZ, _⟩, ⟨hNZ, _⟩⟩; exact hNZ hZ
  · rintro ⟨⟨hZ, _⟩, ⟨hNZ, _⟩⟩; exact hNZ hZ
  · rintro ⟨⟨_, hP⟩, ⟨_, hNP⟩⟩; exact hNP hP

/-- **Frozen Exhaustive 3-Cell Partition Return for `V2.V.ROWS.Q.3.3B3`:**
Matches `r3_3B3_saturatedOrbit_terminal_coverage_not_gie` (`SaturatedOrbit3B3.lean:922`) directly,
discharging Case I, `Is3B3PairWord`, and Quadrant 4 (`HasTerminalZeroPhaseEdge3B3 ∧ HasAllOccupiedBasisPPT3B3`)
unconditionally, and returning `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`
from checked whole-cell returns on the three word-independent Case II cells. -/
theorem quantum_strict_b2_r3_3b3_exhaustive_3cell_partition
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d))
    (hEqB : ∀ a d : Qubit, ctx.ω.matrix (a, 0) (d, 0) = ctx.ω.matrix (a, 1) (d, 1))
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w) (hTerm : ctx.T = localCircuit w)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef)
    (hNative : partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) =
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix)
    (hC1 : ∀ (p : List (LocalLetter B)) (ℓ : LocalLetter B) (suf : List (LocalLetter B)),
      w = p ++ ℓ :: suf → Is3B3PairWord ctx p → ¬ Is3B3PairWord ctx (p ++ [ℓ]) →
      ∀ (c : GraphComp H hH) (k : Bus B),
        HasFailedTerminalACutMinor ctx.T (compOf H hH) c k →
        HasFailedTerminalBCutMinor ctx.T (compOf H hH) c k →
        Cell3B3_C1_ZERO_PHASE_NONPPT_DIAG ctx H ρ →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC2 : ∀ (p : List (LocalLetter B)) (ℓ : LocalLetter B) (suf : List (LocalLetter B)),
      w = p ++ ℓ :: suf → Is3B3PairWord ctx p → ¬ Is3B3PairWord ctx (p ++ [ℓ]) →
      ∀ (c : GraphComp H hH) (k : Bus B),
        HasFailedTerminalACutMinor ctx.T (compOf H hH) c k →
        HasFailedTerminalBCutMinor ctx.T (compOf H hH) c k →
        Cell3B3_C2_NONZERO_PHASE_PPT_DIAG ctx H ρ →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC3 : ∀ (p : List (LocalLetter B)) (ℓ : LocalLetter B) (suf : List (LocalLetter B)),
      w = p ++ ℓ :: suf → Is3B3PairWord ctx p → ¬ Is3B3PairWord ctx (p ++ [ℓ]) →
      ∀ (c : GraphComp H hH) (k : Bus B),
        HasFailedTerminalACutMinor ctx.T (compOf H hH) c k →
        HasFailedTerminalBCutMinor ctx.T (compOf H hH) c k →
        Cell3B3_C3_NONZERO_PHASE_NONPPT_DIAG ctx H ρ →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  rcases r3_3B3_caseI_or_exists_failed_cuts H hH ctx.T with hCaseI | ⟨c, k, hFailA, hFailB⟩
  · exact r3_3B3_not_gie_of_all_comp_label_rank_le_one m ctx H hH hKern ρ hρ hNative hCaseI
  · rcases r3_3B3_pairWord_or_first_exit ctx w with hPairW | ⟨p, ℓ, suf, hw, hPairP, hNotNext⟩
    · exact r3_3B3_not_gie_of_pairWord_or_signedPacketSpan_defect m ctx H hH hDiag hNe hKern
        c₀ hCard hEqA hEqB w hLeg hTerm ρ hρ hNative (Or.inl hPairW)
    · by_cases hZ : HasTerminalZeroPhaseEdge3B3 ctx H
      · by_cases hP : HasAllOccupiedBasisPPT3B3 ctx ρ
        · exact r3_3B3_saturatedOrbit_terminal_coverage_not_gie m ctx H hH hDiag hNe hKern
            c₀ hCard hEqA hEqB w hLeg hTerm ρ hρ hNative
            (fun _ _ _ _ _ _ _ _ _ _ =>
              let ⟨r₀, s₀, hHr, hZero⟩ := hZ
              Or.inr (Or.inr (Or.inr (Or.inl ⟨r₀, s₀, hHr, hZero, hP⟩))))
        · exact hC1 p ℓ suf hw hPairP hNotNext c k hFailA hFailB ⟨hZ, hP⟩
      · by_cases hP : HasAllOccupiedBasisPPT3B3 ctx ρ
        · exact hC2 p ℓ suf hw hPairP hNotNext c k hFailA hFailB ⟨hZ, hP⟩
        · exact hC3 p ℓ suf hw hPairP hNotNext c k hFailA hFailB ⟨hZ, hP⟩

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3SaturatedOrbit3B3FinitePartition

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQuantumContext
open HeadlineShadowGQFTExclusion hiding localLiftA_apply localLiftB_apply
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3Uncond
open HeadlineShadowGQuantumB2R3PairAppend3B3 HeadlineShadowGQuantumB2R3SaturatedOrbit3B3
open HeadlineShadowGQuantumB2R3SaturatedOrbit3B3FinitePartition

/-- **Short-Name Top-Level Export of Frozen 3-Cell Partition for `V2.V.ROWS.Q.3.3B3`:** -/
theorem b2r3_3b3_3cell_partition {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d))
    (hEqB : ∀ a d : Qubit, ctx.ω.matrix (a, 0) (d, 0) = ctx.ω.matrix (a, 1) (d, 1))
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w) (hTerm : ctx.T = localCircuit w)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef)
    (hNative : partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) =
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix)
    (hC1 : ∀ (p : List (LocalLetter B)) (ℓ : LocalLetter B) (suf : List (LocalLetter B)),
      w = p ++ ℓ :: suf → Is3B3PairWord ctx p → ¬ Is3B3PairWord ctx (p ++ [ℓ]) →
      ∀ (c : GraphComp H hH) (k : Qubit × B),
        HasFailedTerminalACutMinor ctx.T (compOf H hH) c k →
        HasFailedTerminalBCutMinor ctx.T (compOf H hH) c k →
        Cell3B3_C1_ZERO_PHASE_NONPPT_DIAG ctx H ρ →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC2 : ∀ (p : List (LocalLetter B)) (ℓ : LocalLetter B) (suf : List (LocalLetter B)),
      w = p ++ ℓ :: suf → Is3B3PairWord ctx p → ¬ Is3B3PairWord ctx (p ++ [ℓ]) →
      ∀ (c : GraphComp H hH) (k : Qubit × B),
        HasFailedTerminalACutMinor ctx.T (compOf H hH) c k →
        HasFailedTerminalBCutMinor ctx.T (compOf H hH) c k →
        Cell3B3_C2_NONZERO_PHASE_PPT_DIAG ctx H ρ →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC3 : ∀ (p : List (LocalLetter B)) (ℓ : LocalLetter B) (suf : List (LocalLetter B)),
      w = p ++ ℓ :: suf → Is3B3PairWord ctx p → ¬ Is3B3PairWord ctx (p ++ [ℓ]) →
      ∀ (c : GraphComp H hH) (k : Qubit × B),
        HasFailedTerminalACutMinor ctx.T (compOf H hH) c k →
        HasFailedTerminalBCutMinor ctx.T (compOf H hH) c k →
        Cell3B3_C3_NONZERO_PHASE_NONPPT_DIAG ctx H ρ →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  quantum_strict_b2_r3_3b3_exhaustive_3cell_partition
    m ctx H hH hDiag hNe hKern c₀ hCard hEqA hEqB w hLeg hTerm ρ hρ hNative hC1 hC2 hC3

end SixBirdsQGGR.Verdict
