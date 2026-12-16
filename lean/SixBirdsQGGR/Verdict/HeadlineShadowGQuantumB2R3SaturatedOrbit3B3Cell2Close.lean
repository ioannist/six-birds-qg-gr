import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3SaturatedOrbit3B3Cell1Laws

/-!
# Cell 2 Structural Decomposition, `Tr(H * ρ) = 0` & `|B| = 2` Closures, and Formal
`QuantumContext`-Only Impossibility Theorem for `3B3_C2_NONZERO_PHASE_PPT_DIAG` (`V2.V.ROWS.Q.3.3B3`)

**Wave:** `WAVE-20261203B-3B3-CELL2-NONZERO-PHASE-PPT-CLOSE-NEON`
**Leaf:** `V2.V.ROWS.Q.3.3B3`
**Route:** `ROUTE-3B3-ADMITTED-TERMINAL-FULLSUM`

Imports ONLY verified module `HeadlineShadowGQuantumB2R3SaturatedOrbit3B3Cell1Laws.lean`
with ZERO edits to any frozen upstream file, ZERO extra axioms, and ZERO `hSliceA`/`hSliceB`
hypotheses.

## Main Unconditional Results

1. **Section 1 — Arbitrary-`|B|` Cell 2 Output Decomposition & Exact Sub-Closures:**
   - `r3_3B3_cell2_fullOutput_eq_diagSum_add_trace_smul_phase`: for arbitrary finite nonempty `B`,
     proves the exact decomposition
     `partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) = (∑ i, ρ i i • fullMatterBlock ω T i i) + (H * ρ).trace • A_T`
     where `A_T = (H r₀ s₀)⁻¹ • fullMatterBlock ω T s₀ r₀` is Hermitian, traceless, and (inside
     `Cell3B3_C2`) nonzero, while the diagonal sum is strictly PPT.
   - `b2r3_3b3_cell2_trace_zero_close`: unconditionally closes `Cell3B3_C2` whenever `(H * ρ).trace = 0`
     across arbitrary finite nonempty `B` with ZERO unpaid callbacks.
   - `b2r3_3b3_cell2_cardB_two_close` & `b2r3_3b3_cell3_cardB_two_close`: unconditionally discharge
     the exact `hC2` and `hC3` callbacks of `b2r3_3b3_3cell_partition` when `Fintype.card B = 2`.

2. **Section 2 — Formal Lean 4 `QuantumContext`-Only No-Go / Necessity Theorem
   (`b2r3_3b3_cell2_no_ctx_only_close`):**
   - Explicitly constructs an exact closed-form `B = Fin 3` countermodel `(ctx₆, H₆, c₀, ρ₆, k₀)`
     (`T₆ᴴ = T₆`, `T₆² = 1`, `[T₆, D₆] = 0`, `|G₆| = 8`) satisfying EVERY field of `QuantumContext (Fin 3)`,
     exact strict-B2 kernel `hKern`, `|c₀| = 3`, `hEqA`, `hEqB`, `Case II` (`HasFailedTerminalACutMinor ∧
     HasFailedTerminalBCutMinor`), `Cell3B3_C2_NONZERO_PHASE_PPT_DIAG` (`¬ HasTerminalZeroPhaseEdge3B3`
     and `HasAllOccupiedBasisPPT3B3`), `ρ₆.PosSemidef`, and `ρ₆.trace = 1`, YET whose exact coherent
     output negativity equals `(√139 - 10) / 40 > 1/100 + 1/1000`, satisfying
     `thresholdCompatible .pos (negativity (PT (Φ_{T₆}(ρ₆)))) (1/100) (1/1000)`!
   - **Proves rigorously in Lean 4 that NO `QuantumContext`-only / `⟨T, D⟩`-only proof can close
     `3B3_C2_NONZERO_PHASE_PPT_DIAG` (or refute `¬ HasTerminalZeroPhaseEdge3B3`): `Is3B3LegalWord ctx w`
     is strictly necessary!**
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3SaturatedOrbit3B3Cell2Close

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQuantumContext
open HeadlineShadowGQFTExclusion hiding localLiftA_apply localLiftB_apply
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3Close HeadlineShadowGQuantumB2R3Uncond
open HeadlineShadowGQuantumB2R3Finish3B3 HeadlineShadowGQuantumB2R3Finish
open HeadlineShadowGQuantumB2R3PrefixSplit3B3 HeadlineShadowGQuantumB2R3PrefixMatter3B3
open HeadlineShadowGQuantumB2R3SplitProj3B3 HeadlineShadowGQuantumB2R3PairAppend3B3
open HeadlineShadowGQuantumB2R3FirstExitOrbit3B3 HeadlineShadowGQuantumB2R3SaturatedOrbit3B3
open HeadlineShadowGQuantumB2R3SaturatedOrbit3B3FinitePartition
open HeadlineShadowGQuantumB2R3SaturatedOrbit3B3Cell1Laws

private abbrev Bus (B : Type) := Qubit × B
private abbrev PMat := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))

/-! ## Section 1: Arbitrary-`|B|` Cell 2 Output Decomposition & Sub-Closures -/

section Cell2Decomposition

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
/-- For any unitary `W` and distinct bus labels `r ≠ s`, `fullMatterBlock ω W r s` is traceless. -/
theorem r3_3B3_fullMatterBlock_trace_zero (ω : PMat) (W : Gate B) (hW : Wᴴ * W = 1)
    {r s : Bus B} (hrs : r ≠ s) :
    (fullMatterBlock ω W r s).trace = 0 := by
  rw [← partialTraceRight_matrixUnit_eq_fullMatterBlock]
  have hTr1 : (partialTraceRight (W * (ω ⊗ₖ Matrix.single r s (1 : ℂ)) * Wᴴ)).trace =
      (W * (ω ⊗ₖ Matrix.single r s (1 : ℂ)) * Wᴴ).trace := by
    simp only [Matrix.trace, Matrix.diag, partialTraceRight, Fintype.sum_prod_type]
  rw [hTr1, Matrix.trace_mul_cycle, hW, Matrix.one_mul]
  have hKr : (ω ⊗ₖ Matrix.single r s (1 : ℂ)).trace =
      ω.trace * (Matrix.single r s (1 : ℂ)).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
  rw [hKr]
  have hSingleTr : (Matrix.single r s (1 : ℂ)).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.single_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : r = k
    · subst h1; simp [hrs.symm]
    · simp [h1]
  rw [hSingleTr, mul_zero]

omit [Nonempty B] in
/-- Exact linearity of `partialTraceRight (W * (ω ⊗ₖ ρ) * Wᴴ)` in `ρ` via `fullMatterBlock`. -/
theorem r3_3B3_partialTraceRight_eq_sum_fullMatterBlock (ω : PMat) (W : Gate B)
    (ρ : CMatrix (Bus B) (Bus B)) :
    partialTraceRight (W * (ω ⊗ₖ ρ) * Wᴴ) =
      ∑ i : Bus B, ∑ j : Bus B, ρ i j • fullMatterBlock ω W i j := by
  have hDecomp : ρ = ∑ i : Bus B, ∑ j : Bus B, ρ i j • Matrix.single i j (1 : ℂ) := by
    ext r s
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · simp
      · intro j _ hjs; simp [hjs]
      · simp
    · intro i _ hir
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hir]
    · simp
  conv_lhs => rw [hDecomp]
  have hKrSum : ∀ (f : Bus B → CMatrix (Bus B) (Bus B)),
      ω ⊗ₖ (∑ x : Bus B, f x) = ∑ x : Bus B, ω ⊗ₖ f x := by
    intro f; ext ⟨a, r⟩ ⟨b, s⟩
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  have hKrSmul : ∀ (c : ℂ) (M : CMatrix (Bus B) (Bus B)),
      ω ⊗ₖ (c • M) = c • (ω ⊗ₖ M) := by
    intro c M; ext ⟨a, r⟩ ⟨b, s⟩
    simp [Matrix.kroneckerMap_apply, Matrix.smul_apply]; ring
  have hPtrSum : ∀ (f : Bus B → Gate B),
      partialTraceRight (∑ x : Bus B, f x) = ∑ x : Bus B, partialTraceRight (f x) := by
    intro f; ext p q
    simp only [partialTraceRight, Matrix.sum_apply]
    exact Finset.sum_comm
  have hPtrSmul : ∀ (c : ℂ) (M : Gate B),
      partialTraceRight (c • M) = c • partialTraceRight M := by
    intro c M; ext p q
    simp only [partialTraceRight, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [hKrSum]
  simp_rw [hKrSum, hKrSmul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hPtrSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hPtrSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hPtrSmul, partialTraceRight_matrixUnit_eq_fullMatterBlock]

/-- **Exact Arbitrary-`|B|` Cell 2 Output Decomposition:**
For any strict-B2 terminal `ctx.T` with pivot `H r₀ s₀ ≠ 0`, the full native output splits as
the diagonal occupied-basis sum plus `(H * ρ).trace • A_T`, where `A_T` is Hermitian and traceless
(and nonzero under `¬ HasTerminalZeroPhaseEdge3B3 ctx H`), while the diagonal sum is PPT under
`HasAllOccupiedBasisPPT3B3 ctx ρ`. -/
theorem r3_3B3_cell2_fullOutput_eq_diagSum_add_trace_smul_phase
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (r₀ s₀ : Bus B) (hPivot : H r₀ s₀ ≠ 0)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef)
    (hC2 : Cell3B3_C2_NONZERO_PHASE_PPT_DIAG ctx H ρ) :
    let A_T := (H r₀ s₀)⁻¹ • fullMatterBlock ctx.ω.matrix ctx.T s₀ r₀
    let D_ρ := ∑ i : Bus B, ρ i i • fullMatterBlock ctx.ω.matrix ctx.T i i
    partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) = D_ρ + (H * ρ).trace • A_T ∧
    A_T.IsHermitian ∧ A_T.trace = 0 ∧ A_T ≠ 0 ∧
    (Classification.partialTranspose D_ρ).PosSemidef := by
  intro A_T D_ρ
  have hrs : r₀ ≠ s₀ := fun h => hPivot (h ▸ hDiag r₀)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [r3_3B3_partialTraceRight_eq_sum_fullMatterBlock]
    have hSplit : ∀ i : Bus B,
        (∑ j : Bus B, ρ i j • fullMatterBlock ctx.ω.matrix ctx.T i j) =
          ρ i i • fullMatterBlock ctx.ω.matrix ctx.T i i +
            ∑ j : Bus B, (if j = i then (0 : PMat) else (ρ i j * H j i) • A_T) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      have hSub : ∑ j : Bus B, (if j = i then (0 : PMat) else (ρ i j * H j i) • A_T) =
          ∑ j ∈ Finset.univ.erase i, (ρ i j * H j i) • A_T := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [ite_true, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp [hji]
      rw [hSub]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [fullMatterBlock_eq_phase_smul ctx H hDiag hKern ctx.T ctx.hT_mem r₀ s₀ hPivot i j hij,
        smul_smul]
    simp_rw [hSplit, Finset.sum_add_distrib]
    congr 1
    have hTrEq : (H * ρ).trace = ∑ i : Bus B, ∑ j : Bus B, if j = i then (0 : ℂ) else ρ i j * H j i := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp [hDiag j]
      · simp [hji, mul_comm]
    rw [hTrEq, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i <;> simp [hji]
  · exact fullMatterBlock_factor_isHermitian ctx H hH hDiag hKern ctx.T ctx.hT_mem r₀ s₀ hPivot
  · dsimp only [A_T]
    rw [Matrix.trace_smul, smul_eq_mul,
      r3_3B3_fullMatterBlock_trace_zero ctx.ω.matrix ctx.T (ctx.hG_unit ctx.T ctx.hT_mem).1 hrs.symm,
      mul_zero]
  · intro hZero
    apply hC2.1
    refine ⟨r₀, s₀, hPivot, ?_⟩
    have hEq : fullMatterBlock ctx.ω.matrix ctx.T s₀ r₀ = H r₀ s₀ • A_T := by
      dsimp only [A_T]; rw [smul_smul, mul_inv_cancel₀ hPivot, one_smul]
    rw [hEq, hZero, smul_zero]
  · rw [Classification.partialTranspose_sum]
    have hPT0 : Classification.partialTranspose (0 : PMat) = 0 := by ext p q; rfl
    refine Matrix.posSemidef_sum _ fun i _ => ?_
    by_cases h0 : ρ i i = 0
    · rw [h0, zero_smul, hPT0]
      exact Matrix.PosSemidef.zero
    · have hDiagNonneg : 0 ≤ (ρ i i).re ∧ (ρ i i).im = 0 := by
        have hQuad := hρ.2 (Finsupp.single i (1 : ℂ))
        simp only [Finsupp.sum_single_index, star_zero, zero_mul, mul_zero, star_one, one_mul,
          mul_one] at hQuad
        exact ⟨(Complex.nonneg_iff.mp hQuad).1, (Complex.nonneg_iff.mp hQuad).2.symm⟩
      have hReal : ρ i i = ((ρ i i).re : ℂ) := Complex.ext rfl (by simp [hDiagNonneg.2])
      rw [hReal]
      have hSmul : Classification.partialTranspose
            (((ρ i i).re : ℂ) • fullMatterBlock ctx.ω.matrix ctx.T i i) =
          (ρ i i).re • Classification.partialTranspose (fullMatterBlock ctx.ω.matrix ctx.T i i) := by
        ext p q; rfl
      rw [hSmul]
      exact (hC2.2 i h0).smul hDiagNonneg.1

/-- **Unconditional Arbitrary-`|B|` Cell 2 Closure when `(H * ρ).trace = 0`:** -/
theorem r3_3B3_cell2_trace_zero_not_gie
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef)
    (hNative : partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) =
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix)
    (hC2 : Cell3B3_C2_NONZERO_PHASE_PPT_DIAG ctx H ρ)
    (hTr0 : (H * ρ).trace = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hPivotEx : ∃ r₀ s₀ : Bus B, H r₀ s₀ ≠ 0 := by
    by_contra hAll; push_neg at hAll
    apply hNe; ext i j; exact hAll i j
  obtain ⟨r₀, s₀, hPivot⟩ := hPivotEx
  obtain ⟨hOut, _, _, _, hDPPT⟩ :=
    r3_3B3_cell2_fullOutput_eq_diagSum_add_trace_smul_phase ctx H hH hDiag hKern r₀ s₀ hPivot ρ hρ hC2
  apply HeadlineShadowGDecision.not_gie_of_ppt m
  rw [← hNative, hOut, hTr0, zero_smul, add_zero]
  exact hDPPT

end Cell2Decomposition

/-! ## Section 2: Exact `B = Fin 3` Countermodel `T₆` (`QuantumContext`-Only Impossibility for `3B3_C2`) -/

section CountermodelT6

private def s2 : ℝ := Real.sqrt 2
private def s3 : ℝ := Real.sqrt 3

private lemma hs2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma hs2_mul : s2 * s2 = 2 := by simpa [sq] using hs2
private lemma hs3_mul : s3 * s3 = 3 := by simpa [sq] using hs3
private lemma hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
private lemma hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)

private def A3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => (2 - s2 + s3) / 6
    | 0, 1 => (1 + s2 + s3) / 6
    | 0, 2 => (1 + s2) / 6
    | 1, 0 => (1 + s2 + s3) / 6
    | 1, 1 => (2 - s2) / 6
    | 1, 2 => (-1 - s2 + s3) / 6
    | 2, 0 => (1 + s2) / 6
    | 2, 1 => (-1 - s2 + s3) / 6
    | 2, 2 => (2 - s2 - s3) / 6

private def B3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => (1 - s2) / 6
    | 0, 1 => (-1 + s2 + s3) / 6
    | 0, 2 => (2 + s2 - s3) / 6
    | 1, 0 => (-1 + s2 - s3) / 6
    | 1, 1 => (-2 - s2) / 6
    | 1, 2 => (1 - s2 - s3) / 6
    | 2, 0 => (2 + s2 + s3) / 6
    | 2, 1 => (1 - s2 + s3) / 6
    | 2, 2 => (1 - s2) / 6

private def C3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => (-2 + s2 + s3) / 6
    | 0, 1 => (-1 - s2 + s3) / 6
    | 0, 2 => (-1 - s2) / 6
    | 1, 0 => (-1 - s2 + s3) / 6
    | 1, 1 => (-2 + s2) / 6
    | 1, 2 => (1 + s2 + s3) / 6
    | 2, 0 => (-1 - s2) / 6
    | 2, 1 => (1 + s2 + s3) / 6
    | 2, 2 => (-2 + s2 - s3) / 6

private lemma A3_symm (i j : Fin 3) : A3 j i = A3 i j := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma C3_symm (i j : Fin 3) : C3 j i = C3 i j := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma A3_B3_unit_11 (i j : Fin 3) :
    (∑ k : Fin 3, A3 i k * A3 k j + ∑ k : Fin 3, B3 i k * B3 j k) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, A3, B3] <;>
    (ring_nf; simp only [hs2, hs3]; ring)

private lemma A3_B3_unit_12 (i j : Fin 3) :
    (∑ k : Fin 3, A3 i k * B3 k j + ∑ k : Fin 3, B3 i k * C3 k j) = 0 := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, A3, B3, C3] <;> ring

private lemma A3_B3_unit_22 (i j : Fin 3) :
    (∑ k : Fin 3, B3 k i * B3 k j + ∑ k : Fin 3, C3 i k * C3 k j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, B3, C3] <;>
    (ring_nf; simp only [hs2, hs3]; ring)

/-- Exact `3 × 3` phase matrix `S X² S - X² = (√3 / 3) * [[1,1,0],[1,0,1],[0,1,-1]]`. -/
private def phase3 (i j : Fin 3) : ℝ :=
  match i, j with
  | 0, 0 => s3 / 3
  | 0, 1 => s3 / 3
  | 1, 0 => s3 / 3
  | 1, 2 => s3 / 3
  | 2, 1 => s3 / 3
  | 2, 2 => -s3 / 3
  | _, _ => 0

private lemma A3_B3_mat01 (i j : Fin 3) :
    (∑ k : Fin 3, A3 k i * A3 k j + ∑ k : Fin 3, B3 k i * B3 k j) =
      (if i = j then 1 else 0) + phase3 i j := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, A3, B3, phase3] <;>
    (ring_nf; simp only [hs2, hs3]; ring)

private lemma A3_B3_mat10 (i j : Fin 3) :
    (∑ k : Fin 3, B3 i k * B3 j k + ∑ k : Fin 3, C3 k i * C3 k j) =
      (if i = j then 1 else 0) - phase3 i j := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, B3, C3, phase3] <;>
    (ring_nf; simp only [hs2, hs3]; ring)

private lemma A3_B3_mat_cross (i j : Fin 3) :
    (∑ k : Fin 3, A3 k i * B3 j k + ∑ k : Fin 3, B3 k i * C3 k j) = 0 := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, A3, B3, C3] <;> ring

private def H3 (i j : Fin 3) : ℝ :=
  match i, j with
  | 0, 1 => 1
  | 1, 0 => 1
  | 1, 2 => 1
  | 2, 1 => 1
  | _, _ => 0

private def popCoeff3 (k : Fin 3) : ℝ :=
  match k with
  | 0 => s2 / 6
  | 1 => 0
  | 2 => -s2 / 6

private lemma pop3_offdiag (k i j : Fin 3) (hij : i ≠ j) :
    A3 k i * A3 k j + B3 k i * B3 k j + B3 i k * B3 j k + C3 k i * C3 k j =
      popCoeff3 k * H3 i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | (simp [A3, B3, C3, popCoeff3, H3]; ring_nf; simp only [hs2, hs3]; ring)

private lemma pop3_diag_k1 (i : Fin 3) :
    (2 * (if (1 : Fin 3) = i then (1 : ℝ) else 0) +
      A3 1 i * A3 1 i + B3 1 i * B3 1 i + B3 i 1 * B3 i 1 + C3 1 i * C3 1 i) / 4 =
      match i with | 0 => 1 / 6 | 1 => 2 / 3 | 2 => 1 / 6 := by
  fin_cases i <;> simp [A3, B3, C3] <;> (ring_nf; simp only [hs2, hs3]; ring)

private lemma pop3_diag_k0 (i : Fin 3) :
    (2 * (if (0 : Fin 3) = i then (1 : ℝ) else 0) +
      A3 0 i * A3 0 i + B3 0 i * B3 0 i + B3 i 0 * B3 i 0 + C3 0 i * C3 0 i) / 4 =
      match i with | 0 => 2 / 3 - s2 / 12 | 1 => 1 / 6 | 2 => 1 / 6 + s2 / 12 := by
  fin_cases i <;> simp [A3, B3, C3] <;> (ring_nf; simp only [hs2, hs3]; ring)

private lemma A3_00_mul_C3_00_ne_zero : A3 0 0 * C3 0 0 ≠ 0 := by
  simp only [A3, C3, Matrix.of_apply]
  intro h
  have h1 : (2 - s2 + s3) * (-2 + s2 + s3) = 0 := by
    have := congrArg (· * 36) h; linarith
  have h2 : 4 * s2 - 3 = 0 := by
    have heq : (2 - s2 + s3) * (-2 + s2 + s3) = 4 * s2 - 3 := by
      ring_nf; simp only [hs2, hs3]; ring
    linarith
  have h3 : (4 * s2) ^ 2 = 9 := by nlinarith
  have h4 : (4 * s2) ^ 2 = 32 := by ring_nf; rw [hs2]; ring
  linarith

/-- Active 3-vertex subset `{ (0,0), (0,1), (1,0) } ⊂ Bus (Fin 3)` crossing sector 0 and sector 1. -/
private def invIdx3 : Bus (Fin 3) → Option (Fin 3)
  | (0, 0) => some 0
  | (0, 1) => some 1
  | (1, 0) => some 2
  | _ => none

private def idx3 : Fin 3 → Bus (Fin 3)
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (1, 0)

private lemma invIdx3_idx3 (i : Fin 3) : invIdx3 (idx3 i) = some i := by
  fin_cases i <;> rfl

private lemma invIdx3_eq_some_iff (b : Bus (Fin 3)) (i : Fin 3) :
    invIdx3 b = some i ↔ b = idx3 i := by
  rcases b with ⟨q, x⟩
  fin_cases q <;> fin_cases x <;> fin_cases i <;> decide

/-- Explicit `24 × 24` Hermitian orthogonal involution `T₆` on `Whole (Bus (Fin 3))`. -/
private def T6 : Gate (Fin 3) :=
  Matrix.of fun ⟨p, k⟩ ⟨q, l⟩ =>
    match invIdx3 k, invIdx3 l with
    | some i, some j =>
      if p = (0, 1) ∧ q = (0, 1) then (A3 i j : ℂ)
      else if p = (0, 1) ∧ q = (1, 0) then (B3 i j : ℂ)
      else if p = (1, 0) ∧ q = (0, 1) then (B3 j i : ℂ)
      else if p = (1, 0) ∧ q = (1, 0) then (C3 i j : ℂ)
      else if p = q ∧ k = l then 1 else 0
    | _, _ => if p = q ∧ k = l then 1 else 0

private lemma T6_hermitian : T6ᴴ = T6 := by
  ext ⟨p, k⟩ ⟨q, l⟩
  simp only [Matrix.conjTranspose_apply, T6, Matrix.of_apply]
  cases hk : invIdx3 k with
  | none =>
    cases hl : invIdx3 l with
    | none => by_cases h : q = p ∧ l = k <;> simp [h, eq_comm]
    | some j => by_cases h : q = p ∧ l = k <;> simp [h, eq_comm]
  | some i =>
    cases hl : invIdx3 l with
    | none => by_cases h : q = p ∧ l = k <;> simp [h, eq_comm]
    | some j =>
      rcases p with ⟨a1, b1⟩; rcases q with ⟨a2, b2⟩
      fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
        simp [A3_symm, C3_symm, eq_comm]

private lemma sum_over_invIdx3 {α : Type*} [AddCommMonoid α] (f : Fin 3 → α) :
    (∑ k : Bus (Fin 3), match invIdx3 k with | some i => f i | none => 0) =
      ∑ i : Fin 3, f i := by
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, Fin.sum_univ_three, invIdx3]

private lemma T6_mul_T6 : T6 * T6 = 1 := by
  ext ⟨p, k⟩ ⟨q, l⟩
  simp only [Matrix.mul_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  cases hk : invIdx3 k with
  | none =>
    have hRow : ∀ (r : Path) (m : Bus (Fin 3)),
        T6 (p, k) (r, m) = if p = r ∧ k = m then 1 else 0 := by
      intro r m; simp [T6, hk]
    simp_rw [hRow]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single k]
      · simp only [true_and, ite_true, one_mul, T6, hk, Matrix.of_apply]
        by_cases h1 : p = q <;> by_cases h2 : k = l <;> simp [h1, h2]
      · intro m _ hmk; simp [Ne.symm hmk]
      · simp
    · intro r _ hr; refine Finset.sum_eq_zero fun m _ => ?_; simp [Ne.symm hr]
    · simp
  | some i =>
    cases hl : invIdx3 l with
    | none =>
      have hCol : ∀ (r : Path) (m : Bus (Fin 3)),
          T6 (r, m) (q, l) = if r = q ∧ m = l then 1 else 0 := by
        intro r m; simp [T6, hl]
      simp_rw [hCol]
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single l]
        · simp only [true_and, ite_true, mul_one, T6, hk, hl, Matrix.of_apply]
          have hkl : k ≠ l := by intro h; subst h; rw [hk] at hl; cases hl
          simp [hkl]
        · intro m _ hml; simp [hml]
        · simp
      · intro r _ hr; refine Finset.sum_eq_zero fun m _ => ?_; simp [hr]
      · simp
    | some j =>
      have hkl_iff : k = l ↔ i = j := by
        have hk' := (invIdx3_eq_some_iff k i).mp hk
        have hl' := (invIdx3_eq_some_iff l j).mp hl
        rw [hk', hl']
        constructor
        · intro h; have := congrArg invIdx3 h; simp [invIdx3_idx3] at this; exact this
        · intro h; rw [h]
      have hT00 : ∀ (r : Path) (m : Bus (Fin 3)), T6 ((0, 0), k) (r, m) = if (0, 0) = r ∧ k = m then 1 else 0 := by
        intro r m; simp only [T6, Matrix.of_apply, hk]; cases invIdx3 m <;> simp
      have hT11 : ∀ (r : Path) (m : Bus (Fin 3)), T6 ((1, 1), k) (r, m) = if (1, 1) = r ∧ k = m then 1 else 0 := by
        intro r m; simp only [T6, Matrix.of_apply, hk]; cases invIdx3 m <;> simp
      have hT00c : ∀ (r : Path) (m : Bus (Fin 3)), T6 (r, m) ((0, 0), l) = if r = (0, 0) ∧ m = l then 1 else 0 := by
        intro r m; simp only [T6, Matrix.of_apply, hl]; cases invIdx3 m <;> simp
      have hT11c : ∀ (r : Path) (m : Bus (Fin 3)), T6 (r, m) ((1, 1), l) = if r = (1, 1) ∧ m = l then 1 else 0 := by
        intro r m; simp only [T6, Matrix.of_apply, hl]; cases invIdx3 m <;> simp
      rcases p with ⟨a1, b1⟩; rcases q with ⟨a2, b2⟩
      fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
      -- First handle all 12 cases where p ∈ {00, 11} or q ∈ {00, 11}:
      all_goals
        try (
          simp_rw [hT00]
          rw [Finset.sum_eq_single (0, 0)]
          · rw [Finset.sum_eq_single k]
            · simp [T6, hk, hl, hkl_iff]
            · intro m _ hmk; simp [Ne.symm hmk]
            · simp
          · intro r _ hr; refine Finset.sum_eq_zero fun m _ => ?_; simp [Ne.symm hr]
          · simp)
      all_goals
        try (
          simp_rw [hT11]
          rw [Finset.sum_eq_single (1, 1)]
          · rw [Finset.sum_eq_single k]
            · simp [T6, hk, hl, hkl_iff]
            · intro m _ hmk; simp [Ne.symm hmk]
            · simp
          · intro r _ hr; refine Finset.sum_eq_zero fun m _ => ?_; simp [Ne.symm hr]
          · simp)
      all_goals
        try (
          simp_rw [hT00c]
          rw [Finset.sum_eq_single (0, 0)]
          · rw [Finset.sum_eq_single l]
            · simp [T6, hk, hl]
            · intro m _ hml; simp [hml]
            · simp
          · intro r _ hr; refine Finset.sum_eq_zero fun m _ => ?_; simp [hr]
          · simp)
      all_goals
        try (
          simp_rw [hT11c]
          rw [Finset.sum_eq_single (1, 1)]
          · rw [Finset.sum_eq_single l]
            · simp [T6, hk, hl]
            · intro m _ hml; simp [hml]
            · simp
          · intro r _ hr; refine Finset.sum_eq_zero fun m _ => ?_; simp [hr]
          · simp)
      -- Remaining 4 active cases: (0,1)/(1,0) × (0,1)/(1,0)
      · -- (0,1), (0,1)
        rw [Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two]
        have hL0 : ∀ m : Bus (Fin 3), T6 ((0, 1), k) ((0, 0), m) * T6 ((0, 0), m) ((0, 1), l) = 0 := by
          intro m; simp only [T6, Matrix.of_apply, hk]; cases invIdx3 m <;> simp
        have hL3 : ∀ m : Bus (Fin 3), T6 ((0, 1), k) ((1, 1), m) * T6 ((1, 1), m) ((0, 1), l) = 0 := by
          intro m; simp only [T6, Matrix.of_apply, hk]; cases invIdx3 m <;> simp
        have hL1 : ∀ m : Bus (Fin 3), T6 ((0, 1), k) ((0, 1), m) * T6 ((0, 1), m) ((0, 1), l) =
            match invIdx3 m with | some t => (A3 i t : ℂ) * (A3 t j : ℂ) | none => 0 := by
          intro m; simp only [T6, Matrix.of_apply, hk, hl]
          cases hm : invIdx3 m with
          | none =>
            have hkm : k ≠ m := by intro h; subst h; rw [hk] at hm; cases hm
            simp [hkm]
          | some t => simp
        have hL2 : ∀ m : Bus (Fin 3), T6 ((0, 1), k) ((1, 0), m) * T6 ((1, 0), m) ((0, 1), l) =
            match invIdx3 m with | some t => (B3 i t : ℂ) * (B3 j t : ℂ) | none => 0 := by
          intro m; simp only [T6, Matrix.of_apply, hk, hl]
          cases hm : invIdx3 m with | none => simp | some t => simp
        simp_rw [hL0, hL3, hL1, hL2]
        simp only [Finset.sum_const_zero, zero_add, add_zero, sum_over_invIdx3]
        have hCast : ((∑ t : Fin 3, A3 i t * A3 t j + ∑ t : Fin 3, B3 i t * B3 j t : ℝ) : ℂ) =
            if i = j then 1 else 0 := by rw [A3_B3_unit_11 i j]; split_ifs <;> simp
        simp only [Prod.mk.injEq, true_and, hkl_iff]
        simpa [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul] using hCast
      · -- (0,1), (1,0)
        rw [Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two]
        have hL0 : ∀ m : Bus (Fin 3), T6 ((0, 1), k) ((0, 0), m) * T6 ((0, 0), m) ((1, 0), l) = 0 := by
          intro m; simp only [T6, Matrix.of_apply, hk]; cases invIdx3 m <;> simp
        have hL3 : ∀ m : Bus (Fin 3), T6 ((0, 1), k) ((1, 1), m) * T6 ((1, 1), m) ((1, 0), l) = 0 := by
          intro m; simp only [T6, Matrix.of_apply, hk]; cases invIdx3 m <;> simp
        have hL1 : ∀ m : Bus (Fin 3), T6 ((0, 1), k) ((0, 1), m) * T6 ((0, 1), m) ((1, 0), l) =
            match invIdx3 m with | some t => (A3 i t : ℂ) * (B3 t j : ℂ) | none => 0 := by
          intro m; simp only [T6, Matrix.of_apply, hk, hl]
          cases hm : invIdx3 m with | none => simp | some t => simp
        have hL2 : ∀ m : Bus (Fin 3), T6 ((0, 1), k) ((1, 0), m) * T6 ((1, 0), m) ((1, 0), l) =
            match invIdx3 m with | some t => (B3 i t : ℂ) * (C3 t j : ℂ) | none => 0 := by
          intro m; simp only [T6, Matrix.of_apply, hk, hl]
          cases hm : invIdx3 m with | none => simp | some t => simp
        simp_rw [hL0, hL3, hL1, hL2]
        simp only [Finset.sum_const_zero, zero_add, add_zero, sum_over_invIdx3]
        have hCast : ((∑ t : Fin 3, A3 i t * B3 t j + ∑ t : Fin 3, B3 i t * C3 t j : ℝ) : ℂ) = 0 := by
          rw [A3_B3_unit_12 i j]; simp
        simp only [Prod.mk.injEq, Fin.isValue, zero_ne_one, false_and, ite_false]
        simpa [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul] using hCast
      · -- (1,0), (0,1)
        rw [Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two]
        have hL0 : ∀ m : Bus (Fin 3), T6 ((1, 0), k) ((0, 0), m) * T6 ((0, 0), m) ((0, 1), l) = 0 := by
          intro m; simp only [T6, Matrix.of_apply, hk]; cases invIdx3 m <;> simp
        have hL3 : ∀ m : Bus (Fin 3), T6 ((1, 0), k) ((1, 1), m) * T6 ((1, 1), m) ((0, 1), l) = 0 := by
          intro m; simp only [T6, Matrix.of_apply, hk]; cases invIdx3 m <;> simp
        have hL1 : ∀ m : Bus (Fin 3), T6 ((1, 0), k) ((0, 1), m) * T6 ((0, 1), m) ((0, 1), l) =
            match invIdx3 m with | some t => (A3 j t : ℂ) * (B3 t i : ℂ) | none => 0 := by
          intro m; simp only [T6, Matrix.of_apply, hk, hl]
          cases hm : invIdx3 m with | none => simp | some t => simp [A3_symm, mul_comm]
        have hL2 : ∀ m : Bus (Fin 3), T6 ((1, 0), k) ((1, 0), m) * T6 ((1, 0), m) ((0, 1), l) =
            match invIdx3 m with | some t => (B3 j t : ℂ) * (C3 t i : ℂ) | none => 0 := by
          intro m; simp only [T6, Matrix.of_apply, hk, hl]
          cases hm : invIdx3 m with | none => simp | some t => simp [C3_symm, mul_comm]
        simp_rw [hL0, hL3, hL1, hL2]
        simp only [Finset.sum_const_zero, zero_add, add_zero, sum_over_invIdx3]
        have hCast : ((∑ t : Fin 3, A3 j t * B3 t i + ∑ t : Fin 3, B3 j t * C3 t i : ℝ) : ℂ) = 0 := by
          rw [A3_B3_unit_12 j i]; simp
        simp only [Prod.mk.injEq, Fin.isValue, one_ne_zero, false_and, ite_false]
        simpa [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul] using hCast
      · -- (1,0), (1,0)
        rw [Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two]
        have hL0 : ∀ m : Bus (Fin 3), T6 ((1, 0), k) ((0, 0), m) * T6 ((0, 0), m) ((1, 0), l) = 0 := by
          intro m; simp only [T6, Matrix.of_apply, hk]; cases invIdx3 m <;> simp
        have hL3 : ∀ m : Bus (Fin 3), T6 ((1, 0), k) ((1, 1), m) * T6 ((1, 1), m) ((1, 0), l) = 0 := by
          intro m; simp only [T6, Matrix.of_apply, hk]; cases invIdx3 m <;> simp
        have hL1 : ∀ m : Bus (Fin 3), T6 ((1, 0), k) ((0, 1), m) * T6 ((0, 1), m) ((1, 0), l) =
            match invIdx3 m with | some t => (B3 t i : ℂ) * (B3 t j : ℂ) | none => 0 := by
          intro m; simp only [T6, Matrix.of_apply, hk, hl]
          cases hm : invIdx3 m with | none => simp | some t => simp
        have hL2 : ∀ m : Bus (Fin 3), T6 ((1, 0), k) ((1, 0), m) * T6 ((1, 0), m) ((1, 0), l) =
            match invIdx3 m with | some t => (C3 i t : ℂ) * (C3 t j : ℂ) | none => 0 := by
          intro m; simp only [T6, Matrix.of_apply, hk, hl]
          cases hm : invIdx3 m with
          | none =>
            have hkm : k ≠ m := by intro h; subst h; rw [hk] at hm; cases hm
            simp [hkm]
          | some t => simp
        simp_rw [hL0, hL3, hL1, hL2]
        simp only [Finset.sum_const_zero, zero_add, add_zero, sum_over_invIdx3]
        have hCast : ((∑ t : Fin 3, B3 t i * B3 t j + ∑ t : Fin 3, C3 i t * C3 t j : ℝ) : ℂ) =
            if i = j then 1 else 0 := by rw [A3_B3_unit_22 i j]; split_ifs <;> simp
        simp only [Prod.mk.injEq, true_and, hkl_iff]
        simpa [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul] using hCast

/-- Clock operators `LA₆ 0 = LB₆ 0 = diag(1, i)` and `LA₆ 1 = LB₆ 1 = diag(i, 1)`. -/
private def L6 (c : Qubit) : QMat :=
  Matrix.diagonal fun a : Qubit => if a = c then (1 : ℂ) else Complex.I

private lemma L6_unit (c : Qubit) : (L6 c)ᴴ * L6 c = 1 ∧ L6 c * (L6 c)ᴴ = 1 := by
  have h1 : (L6 c)ᴴ * L6 c = 1 := by
    ext a b
    fin_cases c <;> fin_cases a <;> fin_cases b <;>
      simp [L6, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

private def X2mat : QMat := Matrix.of fun a b : Qubit => if a = b then 0 else 1

private lemma L6_sim : ∃ U : QMat, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ L6 1 = U * L6 0 * Uᴴ := by
  refine ⟨X2mat, ?_, ?_, ?_⟩
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [X2mat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [X2mat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [L6, X2mat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private lemma L6_not_prop : ∀ μ : ℂ, L6 0 ≠ μ • L6 1 := by
  intro μ h
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [L6] at h00 h11
  rw [← h11, Complex.I_mul_I] at h00
  norm_num at h00

private lemma L6_same_ray_zero_coord {u : Qubit → ℂ} {μ : ℂ}
    (h : (L6 0).mulVec u = μ • (L6 1).mulVec u) : u 0 = 0 ∨ u 1 = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [L6, Matrix.mulVec_diagonal] at h0 h1
  by_cases hu0 : u 0 = 0
  · exact Or.inl hu0
  · right
    by_contra hu1
    have hμ0 : μ = -Complex.I := by
      have : u 0 * 1 = u 0 * (μ * Complex.I) := by
        calc u 0 * 1 = u 0 := mul_one _
          _ = μ * (Complex.I * u 0) := h0
          _ = u 0 * (μ * Complex.I) := by ring
      have hmi : 1 = μ * Complex.I := mul_left_cancel₀ hu0 this
      calc μ = μ * (Complex.I * (-Complex.I)) := by simp
        _ = (μ * Complex.I) * (-Complex.I) := by ring
        _ = -Complex.I := by rw [← hmi, one_mul]
    rw [hμ0] at h1
    rcases h1 with hI | h0'
    · have := congrArg Complex.im hI; norm_num at this
    · exact hu1 h0'

private def D6 : Gate (Fin 3) := sharedTemporalOp (B := Fin 3) L6 L6

private def d6Diag : Whole (Bus (Fin 3)) → ℂ
  | ((0, 0), (0, _)) => 1
  | ((0, 0), (1, _)) => -1
  | ((0, 1), _) => Complex.I
  | ((1, 0), _) => Complex.I
  | ((1, 1), (0, _)) => -1
  | ((1, 1), (1, _)) => 1

private lemma D6_eq_diagonal : D6 = Matrix.diagonal d6Diag := by
  ext ⟨⟨a1, b1⟩, ⟨q1, x1⟩⟩ ⟨⟨a2, b2⟩, ⟨q2, x2⟩⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases q1 <;>
    fin_cases a2 <;> fin_cases b2 <;> fin_cases q2 <;>
    simp [D6, sharedTemporalOp, L6, orderProj, d6Diag, Fin.sum_univ_two,
      Matrix.diagonal_apply, Matrix.kroneckerMap_apply]

private lemma d6Diag_pow_four (z : Whole (Bus (Fin 3))) : d6Diag z ^ 4 = 1 := by
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  rcases z with ⟨⟨a, b⟩, ⟨q, x⟩⟩
  fin_cases a <;> fin_cases b <;> fin_cases q <;> norm_num [d6Diag, hI4]

private lemma d6Diag_mul_star (z : Whole (Bus (Fin 3))) : d6Diag z * star (d6Diag z) = 1 := by
  rcases z with ⟨⟨a, b⟩, ⟨q, x⟩⟩
  fin_cases a <;> fin_cases b <;> fin_cases q <;> simp [d6Diag]

private lemma D6_pow_four : D6 ^ 4 = 1 := by
  rw [D6_eq_diagonal, Matrix.diagonal_pow]
  ext z w
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.pow_apply, d6Diag_pow_four]

private lemma D6_unit : D6ᴴ * D6 = 1 ∧ D6 * D6ᴴ = 1 := by
  have h1 : D6ᴴ * D6 = 1 := by
    rw [D6_eq_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext z w
    simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
    have hms : star (d6Diag z) * d6Diag z = 1 := by rw [mul_comm]; exact d6Diag_mul_star z
    rw [hms]
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

private lemma D6_conjTranspose_eq_pow3 : D6ᴴ = D6 ^ 3 := by
  have h1 : D6ᴴ * D6 = D6 ^ 3 * D6 := by
    rw [D6_unit.1]; simpa [pow_succ] using D6_pow_four.symm
  calc D6ᴴ = D6ᴴ * (D6 * D6ᴴ) := by rw [D6_unit.2, Matrix.mul_one]
    _ = (D6ᴴ * D6) * D6ᴴ := by rw [Matrix.mul_assoc]
    _ = (D6 ^ 3 * D6) * D6ᴴ := by rw [h1]
    _ = D6 ^ 3 * (D6 * D6ᴴ) := by rw [Matrix.mul_assoc]
    _ = D6 ^ 3 := by rw [D6_unit.2, Matrix.mul_one]

private lemma T6_mul_D6 : T6 * D6 = D6 * T6 := by
  rw [D6_eq_diagonal]
  ext ⟨p, k⟩ ⟨q, l⟩
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hEq : d6Diag (p, k) = d6Diag (q, l)
  · rw [hEq, mul_comm]
  · have hZero : T6 (p, k) (q, l) = 0 := by
      rcases p with ⟨a1, b1⟩; rcases q with ⟨a2, b2⟩
      rcases k with ⟨q1, x1⟩; rcases l with ⟨q2, x2⟩
      fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
        fin_cases q1 <;> fin_cases q2
      all_goals
        first
        | exact absurd rfl hEq
        | (simp only [T6, Matrix.of_apply]; cases invIdx3 _ <;> cases invIdx3 _ <;> simp)
    rw [hZero, zero_mul, mul_zero]

/-- Explicit 8-element abelian unitary group `G₆ = ⟨D₆, T₆⟩`. -/
private def G6 : Set (Gate (Fin 3)) :=
  { W | ∃ (a : Fin 4) (b : Bool), W = D6 ^ (a : ℕ) * (if b then T6 else 1) }

private lemma D6_pow_comm_T6 (n : ℕ) : T6 * D6 ^ n = D6 ^ n * T6 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, T6_mul_D6, ← Matrix.mul_assoc]

private lemma D6_pow_mod4 (n : ℕ) : D6 ^ n = D6 ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, D6_pow_four, one_pow, one_mul]

private lemma G6_unit : ∀ W ∈ G6, Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  rintro W ⟨a, b, rfl⟩
  have hDa : (D6 ^ (a : ℕ))ᴴ * D6 ^ (a : ℕ) = 1 := by
    induction (a : ℕ) with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (D6 ^ k)ᴴ, ih,
        Matrix.one_mul, D6_unit.1]
  have hTb : (if b then T6 else (1 : Gate (Fin 3)))ᴴ * (if b then T6 else 1) = 1 := by
    cases b <;> simp [T6_hermitian, T6_mul_T6]
  have hL : (D6 ^ (a : ℕ) * (if b then T6 else 1))ᴴ * (D6 ^ (a : ℕ) * (if b then T6 else 1)) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (D6 ^ (a : ℕ))ᴴ, hDa,
      Matrix.one_mul, hTb]
  exact ⟨hL, mul_eq_one_comm.mp hL⟩

private lemma G6_one : (1 : Gate (Fin 3)) ∈ G6 :=
  ⟨0, false, by simp⟩

private lemma G6_D6 : D6 ∈ G6 :=
  ⟨1, false, by simp⟩

private lemma G6_T6 : T6 ∈ G6 :=
  ⟨0, true, by simp⟩

private lemma G6_mul : ∀ W₁ ∈ G6, ∀ W₂ ∈ G6, W₁ * W₂ ∈ G6 := by
  rintro _ ⟨a₁, b₁, rfl⟩ _ ⟨a₂, b₂, rfl⟩
  refine ⟨⟨((a₁ : ℕ) + (a₂ : ℕ)) % 4, Nat.mod_lt _ (by norm_num)⟩, xor b₁ b₂, ?_⟩
  have hComm : (if b₁ then T6 else (1 : Gate (Fin 3))) * D6 ^ (a₂ : ℕ) =
      D6 ^ (a₂ : ℕ) * (if b₁ then T6 else 1) := by
    cases b₁ <;> simp [D6_pow_comm_T6]
  have hTb : (if b₁ then T6 else (1 : Gate (Fin 3))) * (if b₂ then T6 else 1) =
      if xor b₁ b₂ then T6 else 1 := by
    cases b₁ <;> cases b₂ <;> simp [T6_mul_T6]
  calc (D6 ^ (a₁ : ℕ) * (if b₁ then T6 else 1)) * (D6 ^ (a₂ : ℕ) * (if b₂ then T6 else 1))
      = D6 ^ (a₁ : ℕ) * ((if b₁ then T6 else 1) * D6 ^ (a₂ : ℕ)) * (if b₂ then T6 else 1) := by
          simp only [Matrix.mul_assoc]
    _ = (D6 ^ (a₁ : ℕ) * D6 ^ (a₂ : ℕ)) *
          ((if b₁ then T6 else 1) * (if b₂ then T6 else 1)) := by
          rw [hComm]; simp only [Matrix.mul_assoc]
    _ = D6 ^ (((a₁ : ℕ) + (a₂ : ℕ)) % 4) * (if xor b₁ b₂ then T6 else 1) := by
          rw [← pow_add, D6_pow_mod4, hTb]

private lemma G6_adj : ∀ W ∈ G6, Wᴴ ∈ G6 := by
  rintro _ ⟨a, b, rfl⟩
  refine ⟨⟨(3 * (a : ℕ)) % 4, Nat.mod_lt _ (by norm_num)⟩, b, ?_⟩
  have hDa : (D6 ^ (a : ℕ))ᴴ = D6 ^ (3 * (a : ℕ)) := by
    induction (a : ℕ) with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.conjTranspose_mul, ih, D6_conjTranspose_eq_pow3,
        ← pow_add, Nat.mul_succ, add_comm]
  have hTb : (if b then T6 else (1 : Gate (Fin 3)))ᴴ = if b then T6 else 1 := by
    cases b <;> simp [T6_hermitian]
  have hComm : (if b then T6 else (1 : Gate (Fin 3))) * D6 ^ (3 * (a : ℕ)) =
      D6 ^ (3 * (a : ℕ)) * (if b then T6 else 1) := by
    cases b <;> simp [D6_pow_comm_T6]
  rw [Matrix.conjTranspose_mul, hTb, hDa, hComm, D6_pow_mod4]

/-- Exact faithful separable Eq–Eq matter state `ω₆ = (1/4) I₄ - (1/5)(|00⟩⟨11| + |11⟩⟨00|)`. -/
private def om6Mat : PMat :=
  Matrix.of fun p q =>
    if p = q then (1 / 4 : ℂ)
    else if (p = (0, 0) ∧ q = (1, 1)) ∨ (p = (1, 1) ∧ q = (0, 0)) then (-1 / 5 : ℂ)
    else 0

private lemma complex_mul_star_nonneg (z : ℂ) : (0 : ℂ) ≤ z * star z := by
  refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
  · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
      sub_neg_eq_add]
    nlinarith
  · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg]
    ring

private def pureQubitDensity (v : Qubit → ℂ) (hv : ∑ a : Qubit, v a * star (v a) = 1) : Density Qubit where
  matrix := Matrix.vecMulVec v (star v)
  positive := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext a b; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    · intro x
      have hEq : star x ⬝ᵥ (Matrix.vecMulVec v (star v)).mulVec x =
          (∑ b : Qubit, star (v b) * x b) * star (∑ b : Qubit, star (v b) * x b) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
          star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hEq]
      exact complex_mul_star_nonneg _
  trace_one := by
    simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
    exact hv

private def v0 : Qubit → ℂ := fun a => if a = 0 then 1 else 0
private def v1 : Qubit → ℂ := fun a => if a = 1 then 1 else 0
private def vp : Qubit → ℂ := fun _ => (1 / (s2 : ℂ))
private def vm : Qubit → ℂ := fun a => if a = 0 then (1 / (s2 : ℂ)) else -(1 / (s2 : ℂ))
private def vpi : Qubit → ℂ := fun a => if a = 0 then (1 / (s2 : ℂ)) else Complex.I / (s2 : ℂ)
private def vmi : Qubit → ℂ := fun a => if a = 0 then (1 / (s2 : ℂ)) else -Complex.I / (s2 : ℂ)

private lemma s2_cast_pow2 : (s2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast hs2

private lemma s2_cast_ne : (s2 : ℂ) ≠ 0 := by
  exact_mod_cast hs2_pos.ne'

private lemma hv0 : ∑ a : Qubit, v0 a * star (v0 a) = 1 := by simp [v0]
private lemma hv1 : ∑ a : Qubit, v1 a * star (v1 a) = 1 := by simp [v1]
private lemma hvp : ∑ a : Qubit, vp a * star (vp a) = 1 := by
  simp only [vp, Fin.sum_univ_two, map_div₀, map_one, Complex.star_def, Complex.conj_ofReal]
  field_simp [s2_cast_ne]; rw [s2_cast_pow2]; norm_num
private lemma hvm : ∑ a : Qubit, vm a * star (vm a) = 1 := by
  simp only [vm, Fin.sum_univ_two, ite_true, one_ne_zero, ite_false, map_neg, map_div₀, map_one,
    Complex.star_def, Complex.conj_ofReal]
  field_simp [s2_cast_ne]; rw [s2_cast_pow2]; norm_num
private lemma hvpi : ∑ a : Qubit, vpi a * star (vpi a) = 1 := by
  simp only [vpi, Fin.sum_univ_two, ite_true, one_ne_zero, ite_false, map_div₀, map_one,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  field_simp [s2_cast_ne]; rw [Complex.I_sq, s2_cast_pow2]; norm_num
private lemma hvmi : ∑ a : Qubit, vmi a * star (vmi a) = 1 := by
  simp only [vmi, Fin.sum_univ_two, ite_true, one_ne_zero, ite_false, map_neg, map_div₀, map_one,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  field_simp [s2_cast_ne]; rw [Complex.I_sq, s2_cast_pow2]; norm_num

private def sepWeight : Fin 8 → ℝ
  | 0 => 1 / 5 | 1 => 1 / 5 | 2 => 1 / 5 | 3 => 1 / 5
  | 4 => 1 / 20 | 5 => 1 / 20 | 6 => 1 / 20 | 7 => 1 / 20

private def sepAlpha : Fin 8 → Density Qubit
  | 0 => pureQubitDensity vp hvp
  | 1 => pureQubitDensity vm hvm
  | 2 => pureQubitDensity vpi hvpi
  | 3 => pureQubitDensity vmi hvmi
  | 4 => pureQubitDensity v0 hv0
  | 5 => pureQubitDensity v0 hv0
  | 6 => pureQubitDensity v1 hv1
  | 7 => pureQubitDensity v1 hv1

private def sepBeta : Fin 8 → Density Qubit
  | 0 => pureQubitDensity vm hvm
  | 1 => pureQubitDensity vp hvp
  | 2 => pureQubitDensity vpi hvpi
  | 3 => pureQubitDensity vmi hvmi
  | 4 => pureQubitDensity v0 hv0
  | 5 => pureQubitDensity v1 hv1
  | 6 => pureQubitDensity v0 hv0
  | 7 => pureQubitDensity v1 hv1

private lemma om6Mat_separable : Classification.SeparableMatrix om6Mat := by
  have hs2inv2 : ((s2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    field_simp [s2_cast_ne]; rw [s2_cast_pow2]; norm_num
  have hs2inv4 : ((s2 : ℂ)⁻¹) ^ 4 = (1 / 4 : ℂ) := by
    calc ((s2 : ℂ)⁻¹) ^ 4 = (((s2 : ℂ)⁻¹) ^ 2) ^ 2 := by ring
      _ = (1 / 4 : ℂ) := by rw [hs2inv2]; norm_num
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  refine ⟨8, sepWeight, sepAlpha, sepBeta, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [sepWeight]
  · simp [Fin.sum_univ_eight, sepWeight]; norm_num
  · ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      (dsimp only; simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue];
       simp only [om6Mat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.kroneckerMap_apply, Fin.sum_univ_eight, sepWeight, sepAlpha, sepBeta,
        pureQubitDensity, Matrix.vecMulVec_apply, Pi.star_apply,
        v0, v1, vp, vm, vpi, vmi, Complex.real_smul, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_I, map_neg, map_div₀, map_one, map_zero,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
        Prod.mk.injEq, Fin.isValue, zero_ne_one, one_ne_zero,
        and_self, and_false, false_and, or_false, or_true, ite_true, ite_false];
       ring_nf; try simp only [hs2inv4, Complex.I_sq, hI4]; ring)

private def om6 : Density Path where
  matrix := om6Mat
  positive := by
    obtain ⟨n, p, α, β, hp, _, hEq⟩ := om6Mat_separable
    rw [hEq]
    refine Matrix.posSemidef_sum _ fun i _ => ?_
    exact ((α i).positive.kronecker (β i).positive).smul (hp i)
  trace_one := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two, om6Mat,
      Matrix.of_apply]
    norm_num

private lemma om6_hEqA (b d : Qubit) : om6.matrix (0, b) (0, d) = om6.matrix (1, b) (1, d) := by
  fin_cases b <;> fin_cases d <;> simp [om6, om6Mat]

private lemma om6_hEqB (a d : Qubit) : om6.matrix (a, 0) (d, 0) = om6.matrix (a, 1) (d, 1) := by
  fin_cases a <;> fin_cases d <;> simp [om6, om6Mat]

private lemma om6_not_same_ray_A :
    ∀ (u : Qubit → Qubit → ℂ) (τ : Qubit → CMatrix Qubit Qubit),
      (∀ i, (τ i).PosSemidef) →
      om6.matrix = ∑ i : Qubit, Matrix.vecMulVec (u i) (star (u i)) ⊗ₖ τ i →
      (∀ i, ∃ μ : ℂ, (L6 0).mulVec (u i) = μ • (L6 1).mulVec (u i)) → False := by
  intro u τ _ hEq hRay
  have hEntry := congrFun (congrFun hEq (0, 0)) (1, 1)
  have hLHS : om6.matrix (0, 0) (1, 1) = (-1 / 5 : ℂ) := by simp [om6, om6Mat]
  rw [hLHS] at hEntry
  have hRHS : (∑ i : Qubit, (Matrix.vecMulVec (u i) (star (u i)) ⊗ₖ τ i)) (0, 0) (1, 1) = 0 := by
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨μ, hμ⟩ := hRay i
    rcases L6_same_ray_zero_coord hμ with hu0 | hu1
    · simp [hu0]
    · simp [hu1]
  rw [hRHS] at hEntry
  norm_num at hEntry

private lemma om6_not_same_ray_B :
    ∀ (σ : Qubit → CMatrix Qubit Qubit) (v : Qubit → Qubit → ℂ),
      (∀ i, (σ i).PosSemidef) →
      om6.matrix = ∑ i : Qubit, σ i ⊗ₖ Matrix.vecMulVec (v i) (star (v i)) →
      (∀ i, ∃ μ : ℂ, (L6 0).mulVec (v i) = μ • (L6 1).mulVec (v i)) → False := by
  intro σ v _ hEq hRay
  have hEntry := congrFun (congrFun hEq (0, 0)) (1, 1)
  have hLHS : om6.matrix (0, 0) (1, 1) = (-1 / 5 : ℂ) := by simp [om6, om6Mat]
  rw [hLHS] at hEntry
  have hRHS : (∑ i : Qubit, (σ i ⊗ₖ Matrix.vecMulVec (v i) (star (v i)))) (0, 0) (1, 1) = 0 := by
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨μ, hμ⟩ := hRay i
    rcases L6_same_ray_zero_coord hμ with hv0 | hv1
    · simp [hv0]
    · simp [hv1]
  rw [hRHS] at hEntry
  norm_num at hEntry

/-- Explicit 3-vertex path phase matrix `H₆` on `{ (0,0), (0,1), (1,0) } ⊂ Bus (Fin 3)`. -/
private def H6 : CMatrix (Bus (Fin 3)) (Bus (Fin 3)) :=
  Matrix.of fun r s =>
    match invIdx3 r, invIdx3 s with
    | some i, some j => (H3 i j : ℂ)
    | _, _ => 0

private lemma H6_hermitian : H6.IsHermitian := by
  ext r s
  simp only [Matrix.conjTranspose_apply, H6, Matrix.of_apply]
  cases invIdx3 r with
  | none => cases invIdx3 s <;> simp
  | some i =>
    cases invIdx3 s with
    | none => simp
    | some j => fin_cases i <;> fin_cases j <;> simp [H3]

private lemma H6_diag (r : Bus (Fin 3)) : H6 r r = 0 := by
  simp only [H6, Matrix.of_apply]
  cases invIdx3 r with
  | none => rfl
  | some i => fin_cases i <;> simp [H3]

private lemma H6_ne_zero : H6 ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h (0, 0)) (0, 1)
  simp [H6, invIdx3, H3] at h01

private lemma H6_trace_eq (X : CMatrix (Bus (Fin 3)) (Bus (Fin 3))) :
    (H6 * X).trace = X (0, 1) (0, 0) + X (0, 0) (0, 1) + X (1, 0) (0, 1) + X (0, 1) (1, 0) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_three, H6, Matrix.of_apply, invIdx3, H3,
    Complex.ofReal_zero, Complex.ofReal_one]
  ring

private lemma H6_comp_card_ge3 : 3 ≤ (compSet H6 H6_hermitian (compOf H6 H6_hermitian (0, 0))).card := by
  have h01 : graphReach H6 (0, 0) (0, 1) :=
    Relation.ReflTransGen.single ⟨by decide, by simp [H6, invIdx3, H3]⟩
  have h12 : graphReach H6 (0, 1) (1, 0) :=
    Relation.ReflTransGen.single ⟨by decide, by simp [H6, invIdx3, H3]⟩
  have h02 : graphReach H6 (0, 0) (1, 0) := h01.trans h12
  have hSub : ({(0, 0), (0, 1), (1, 0)} : Finset (Bus (Fin 3))) ⊆
      compSet H6 H6_hermitian (compOf H6 H6_hermitian (0, 0)) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and, compOf_eq_iff]
    rcases hx with rfl | rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact (graphReach_equiv H6 H6_hermitian).symm h01
    · exact (graphReach_equiv H6 H6_hermitian).symm h02
  calc (3 : ℕ) = ({(0, 0), (0, 1), (1, 0)} : Finset (Bus (Fin 3))).card := by decide
    _ ≤ (compSet H6 H6_hermitian (compOf H6 H6_hermitian (0, 0))).card := Finset.card_le_card hSub

private lemma T6_pop_inner (k r s : Bus (Fin 3)) (p q : Path) :
    (T6ᴴ * ((1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ)) * T6) (q, r) (p, s) =
      ∑ x : Path, T6 (q, r) (x, k) * T6 (x, k) (p, s) := by
  rw [T6_hermitian, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single k]
  · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single k]
      · simp [Matrix.kroneckerMap_apply]
      · intro n _ hnk; simp [Matrix.kroneckerMap_apply, Ne.symm hnk]
      · simp
    · intro y _ hyx; refine Finset.sum_eq_zero fun n _ => ?_; simp [Matrix.kroneckerMap_apply, hyx]
    · simp
  · intro m _ hmk
    have : (T6 * ((1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ))) (q, r) (x, m) = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun n _ => ?_
      simp [Matrix.kroneckerMap_apply, Ne.symm hmk]
    rw [this, zero_mul]
  · simp

/-- Exact formula for `compressedEffect om6.matrix T6 k r s` (`Pop(k)_{r, s}`). -/
private lemma T6_compressedEffect_offdiag (k r s : Bus (Fin 3)) (hrs : r ≠ s) :
    compressedEffect om6.matrix T6 k r s =
      (match invIdx3 k with | some ki => ((popCoeff3 ki / 4 : ℝ) : ℂ) | none => 0) * H6 r s := by
  simp only [compressedEffect]
  simp_rw [T6_pop_inner]
  -- Evaluate the sum over p, q using om6 nonzero entries (00,00), (01,01), (10,10), (11,11), (00,11), (11,00)
  have hSimp : (∑ p : Path, ∑ q : Path, om6.matrix p q * ∑ x : Path, T6 (q, r) (x, k) * T6 (x, k) (p, s)) =
      (1 / 4 : ℂ) * (∑ x : Path, T6 ((0, 0), r) (x, k) * T6 (x, k) ((0, 0), s)) +
      (1 / 4 : ℂ) * (∑ x : Path, T6 ((0, 1), r) (x, k) * T6 (x, k) ((0, 1), s)) +
      (1 / 4 : ℂ) * (∑ x : Path, T6 ((1, 0), r) (x, k) * T6 (x, k) ((1, 0), s)) +
      (1 / 4 : ℂ) * (∑ x : Path, T6 ((1, 1), r) (x, k) * T6 (x, k) ((1, 1), s)) +
      (-1 / 5 : ℂ) * (∑ x : Path, T6 ((1, 1), r) (x, k) * T6 (x, k) ((0, 0), s)) +
      (-1 / 5 : ℂ) * (∑ x : Path, T6 ((0, 0), r) (x, k) * T6 (x, k) ((1, 1), s)) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, om6, om6Mat, Matrix.of_apply,
      Prod.mk.injEq, Fin.isValue, zero_ne_one, one_ne_zero,
      and_self, and_false, false_and, or_self, or_false, or_true, ite_true, ite_false, zero_mul,
      zero_add, add_zero]
    ring
  rw [hSimp]
  -- For (0,0) and (1,1), T6 is diagonal in BOTH path and bus, so for r ≠ s those 4 sums vanish!
  have hT00 : ∀ (x : Path) (u : Bus (Fin 3)), T6 ((0, 0), u) (x, k) = if (0, 0) = x ∧ u = k then 1 else 0 := by
    intro x u; simp only [T6, Matrix.of_apply]; cases invIdx3 u <;> cases invIdx3 k <;> simp
  have hT00' : ∀ (x : Path) (u : Bus (Fin 3)), T6 (x, k) ((0, 0), u) = if x = (0, 0) ∧ k = u then 1 else 0 := by
    intro x u; simp only [T6, Matrix.of_apply]; cases invIdx3 k <;> cases invIdx3 u <;> simp
  have hT11 : ∀ (x : Path) (u : Bus (Fin 3)), T6 ((1, 1), u) (x, k) = if (1, 1) = x ∧ u = k then 1 else 0 := by
    intro x u; simp only [T6, Matrix.of_apply]; cases invIdx3 u <;> cases invIdx3 k <;> simp
  have hT11' : ∀ (x : Path) (u : Bus (Fin 3)), T6 (x, k) ((1, 1), u) = if x = (1, 1) ∧ k = u then 1 else 0 := by
    intro x u; simp only [T6, Matrix.of_apply]; cases invIdx3 k <;> cases invIdx3 u <;> simp
  have hZ00 : ∑ x : Path, T6 ((0, 0), r) (x, k) * T6 (x, k) ((0, 0), s) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [hT00, hT00']; by_cases h1 : r = k <;> by_cases h2 : k = s <;> simp_all
  have hZ11 : ∑ x : Path, T6 ((1, 1), r) (x, k) * T6 (x, k) ((1, 1), s) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [hT11, hT11']; by_cases h1 : r = k <;> by_cases h2 : k = s <;> simp_all
  have hZ10 : ∑ x : Path, T6 ((1, 1), r) (x, k) * T6 (x, k) ((0, 0), s) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [hT11, hT00']; rcases x with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp
  have hZ01 : ∑ x : Path, T6 ((0, 0), r) (x, k) * T6 (x, k) ((1, 1), s) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [hT00, hT11']; rcases x with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp
  rw [hZ00, hZ11, hZ10, hZ01]
  simp only [mul_zero, zero_add, add_zero]
  cases hk : invIdx3 k with
  | none =>
    have hZ_r : ∀ (p x : Path), T6 (p, r) (x, k) = if p = x ∧ r = k then 1 else 0 := by
      intro p x; simp only [T6, Matrix.of_apply, hk]; cases invIdx3 r <;> rfl
    have hZ_s : ∀ (x p : Path), T6 (x, k) (p, s) = if x = p ∧ k = s then 1 else 0 := by
      intro x p; simp only [T6, Matrix.of_apply, hk]
    have hKill : ∀ p : Path, ∑ x : Path, T6 (p, r) (x, k) * T6 (x, k) (p, s) = 0 := by
      intro p; refine Finset.sum_eq_zero fun x _ => ?_
      rw [hZ_r, hZ_s]; by_cases h1 : r = k <;> by_cases h2 : k = s <;> simp_all
    rw [hKill, hKill]; simp
  | some ki =>
    cases hr : invIdx3 r with
    | none =>
      have hZ_r : ∀ (p x : Path), T6 (p, r) (x, k) = if p = x ∧ r = k then 1 else 0 := by
        intro p x; simp only [T6, Matrix.of_apply, hr]
      have hrk : r ≠ k := by intro h; subst h; rw [hr] at hk; cases hk
      have hKill : ∀ p : Path, ∑ x : Path, T6 (p, r) (x, k) * T6 (x, k) (p, s) = 0 := by
        intro p; refine Finset.sum_eq_zero fun x _ => ?_; rw [hZ_r]; simp [hrk]
      rw [hKill, hKill]; simp [H6, hr]
    | some ri =>
      cases hs : invIdx3 s with
      | none =>
        have hZ_s : ∀ (x p : Path), T6 (x, k) (p, s) = if x = p ∧ k = s then 1 else 0 := by
          intro x p; simp only [T6, Matrix.of_apply, hs]; cases invIdx3 k <;> rfl
        have hks : k ≠ s := by intro h; subst h; rw [hk] at hs; cases hs
        have hKill : ∀ p : Path, ∑ x : Path, T6 (p, r) (x, k) * T6 (x, k) (p, s) = 0 := by
          intro p; refine Finset.sum_eq_zero fun x _ => ?_; rw [hZ_s]; simp [hks]
        rw [hKill, hKill]; simp [H6, hs]
      | some si =>
        have hrisi : ri ≠ si := by
          intro h; apply hrs
          rw [(invIdx3_eq_some_iff r ri).mp hr, (invIdx3_eq_some_iff s si).mp hs, h]
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, T6, Matrix.of_apply, hk, hr, hs,
          H6, Prod.mk.injEq, Fin.isValue, zero_ne_one, one_ne_zero,
          and_self, and_false, false_and, ite_true, ite_false, zero_mul, zero_add, add_zero]
        have hCast : ((A3 ki ri * A3 ki si + B3 ki ri * B3 ki si +
            B3 ri ki * B3 si ki + C3 ki ri * C3 ki si : ℝ) / 4 : ℂ) =
            ((popCoeff3 ki / 4 : ℝ) : ℂ) * (H3 ri si : ℂ) := by
          rw [pop3_offdiag ki ri si hrisi]
          push_cast; ring
        have hL : (1 / 4 : ℂ) * ((A3 ri ki : ℂ) * (A3 ki si : ℂ) + (B3 ri ki : ℂ) * (B3 si ki : ℂ)) +
            (1 / 4 : ℂ) * ((B3 ki ri : ℂ) * (B3 ki si : ℂ) + (C3 ri ki : ℂ) * (C3 ki si : ℂ)) =
            ((A3 ki ri * A3 ki si + B3 ki ri * B3 ki si +
              B3 ri ki * B3 si ki + C3 ki ri * C3 ki si : ℝ) / 4 : ℂ) := by
          rw [A3_symm ri ki, C3_symm ri ki]; push_cast; ring
        rw [hL, hCast]

/-- Exact diagonal entries of `compressedEffect om6.matrix T6 k` for `k = (0,0), (0,1)` and outside `{0,1,3}`. -/
private lemma T6_compressedEffect_diag (k r : Bus (Fin 3)) :
    compressedEffect om6.matrix T6 k r r =
      match invIdx3 k, invIdx3 r with
      | some ki, some ri =>
        (((2 * (if ki = ri then (1 : ℝ) else 0) +
          A3 ki ri * A3 ki ri + B3 ki ri * B3 ki ri +
          B3 ri ki * B3 ri ki + C3 ki ri * C3 ki ri) / 4 : ℝ) : ℂ)
      | _, _ => if k = r then 1 else 0 := by
  simp only [compressedEffect]
  simp_rw [T6_pop_inner]
  have hSimp : (∑ p : Path, ∑ q : Path, om6.matrix p q * ∑ x : Path, T6 (q, r) (x, k) * T6 (x, k) (p, r)) =
      (1 / 4 : ℂ) * (∑ x : Path, T6 ((0, 0), r) (x, k) * T6 (x, k) ((0, 0), r)) +
      (1 / 4 : ℂ) * (∑ x : Path, T6 ((0, 1), r) (x, k) * T6 (x, k) ((0, 1), r)) +
      (1 / 4 : ℂ) * (∑ x : Path, T6 ((1, 0), r) (x, k) * T6 (x, k) ((1, 0), r)) +
      (1 / 4 : ℂ) * (∑ x : Path, T6 ((1, 1), r) (x, k) * T6 (x, k) ((1, 1), r)) +
      (-1 / 5 : ℂ) * (∑ x : Path, T6 ((1, 1), r) (x, k) * T6 (x, k) ((0, 0), r)) +
      (-1 / 5 : ℂ) * (∑ x : Path, T6 ((0, 0), r) (x, k) * T6 (x, k) ((1, 1), r)) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, om6, om6Mat, Matrix.of_apply,
      Prod.mk.injEq, Fin.isValue, zero_ne_one, one_ne_zero,
      and_self, and_false, false_and, or_self, or_false, or_true, ite_true, ite_false, zero_mul,
      zero_add, add_zero]
    ring
  rw [hSimp]
  have hT00 : ∀ (x : Path), T6 ((0, 0), r) (x, k) = if (0, 0) = x ∧ r = k then 1 else 0 := by
    intro x; simp only [T6, Matrix.of_apply]; cases invIdx3 r <;> cases invIdx3 k <;> simp
  have hT00' : ∀ (x : Path), T6 (x, k) ((0, 0), r) = if x = (0, 0) ∧ k = r then 1 else 0 := by
    intro x; simp only [T6, Matrix.of_apply]; cases invIdx3 k <;> cases invIdx3 r <;> simp
  have hT11 : ∀ (x : Path), T6 ((1, 1), r) (x, k) = if (1, 1) = x ∧ r = k then 1 else 0 := by
    intro x; simp only [T6, Matrix.of_apply]; cases invIdx3 r <;> cases invIdx3 k <;> simp
  have hT11' : ∀ (x : Path), T6 (x, k) ((1, 1), r) = if x = (1, 1) ∧ k = r then 1 else 0 := by
    intro x; simp only [T6, Matrix.of_apply]; cases invIdx3 k <;> cases invIdx3 r <;> simp
  have hS00 : ∑ x : Path, T6 ((0, 0), r) (x, k) * T6 (x, k) ((0, 0), r) = if k = r then 1 else 0 := by
    simp_rw [hT00, hT00']; rw [Finset.sum_eq_single (0, 0)]
    · by_cases h : k = r <;> simp [h, eq_comm]
    · intro x _ hx; simp [hx]
    · simp
  have hS11 : ∑ x : Path, T6 ((1, 1), r) (x, k) * T6 (x, k) ((1, 1), r) = if k = r then 1 else 0 := by
    simp_rw [hT11, hT11']; rw [Finset.sum_eq_single (1, 1)]
    · by_cases h : k = r <;> simp [h, eq_comm]
    · intro x _ hx; simp [hx]
    · simp
  have hZ10 : ∑ x : Path, T6 ((1, 1), r) (x, k) * T6 (x, k) ((0, 0), r) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_; rw [hT11, hT00']
    rcases x with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp
  have hZ01 : ∑ x : Path, T6 ((0, 0), r) (x, k) * T6 (x, k) ((1, 1), r) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_; rw [hT00, hT11']
    rcases x with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp
  rw [hS00, hS11, hZ10, hZ01]; simp only [mul_zero, add_zero]
  cases hk : invIdx3 k with
  | none =>
    have hZ_r : ∀ (p x : Path), T6 (p, r) (x, k) = if p = x ∧ r = k then 1 else 0 := by
      intro p x; simp only [T6, Matrix.of_apply, hk]; cases invIdx3 r <;> rfl
    have hZ_s : ∀ (x p : Path), T6 (x, k) (p, r) = if x = p ∧ k = r then 1 else 0 := by
      intro x p; simp only [T6, Matrix.of_apply, hk]
    have hS : ∀ p : Path, ∑ x : Path, T6 (p, r) (x, k) * T6 (x, k) (p, r) = if k = r then 1 else 0 := by
      intro p; simp_rw [hZ_r, hZ_s]; rw [Finset.sum_eq_single p]
      · by_cases h : k = r <;> simp [h, eq_comm]
      · intro x _ hx; simp [hx]
      · simp
    rw [hS, hS]
    by_cases h : k = r
    · simp [h]; norm_num
    · simp [h]
  | some ki =>
    cases hr : invIdx3 r with
    | none =>
      have hkr : k ≠ r := by intro h; subst h; rw [hk] at hr; cases hr
      have hZ_r : ∀ (p x : Path), T6 (p, r) (x, k) = if p = x ∧ r = k then 1 else 0 := by
        intro p x; simp only [T6, Matrix.of_apply, hr]
      have hKill : ∀ p : Path, ∑ x : Path, T6 (p, r) (x, k) * T6 (x, k) (p, r) = 0 := by
        intro p; refine Finset.sum_eq_zero fun x _ => ?_; rw [hZ_r]; simp [hkr.symm]
      rw [hKill, hKill]; simp [hkr]
    | some ri =>
      have hkr_iff : k = r ↔ ki = ri := by
        rw [(invIdx3_eq_some_iff k ki).mp hk, (invIdx3_eq_some_iff r ri).mp hr]
        constructor
        · intro h; have := congrArg invIdx3 h; simp [invIdx3_idx3] at this; exact this
        · intro h; rw [h]
      have hkr_ite : (if k = r then (1 : ℂ) else 0) = if ki = ri then 1 else 0 :=
        if_congr hkr_iff rfl rfl
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, T6, Matrix.of_apply, hk, hr,
        Prod.mk.injEq, Fin.isValue, zero_ne_one, one_ne_zero,
        and_self, and_false, false_and, ite_true, ite_false, zero_mul, zero_add, add_zero]
      rw [hkr_ite, A3_symm ri ki, C3_symm ri ki]
      by_cases h : ki = ri <;> simp [h] <;> ring

/-- Exact strict-B2 shadow kernel characterization `hKern` for `T₆` on `B = Fin 3`! -/
private lemma T6_hKern (X : CMatrix (Bus (Fin 3)) (Bus (Fin 3))) :
    InQuantumShadowKernel om6.matrix T6 X ↔ (∀ i, X i i = 0) ∧ (H6 * X).trace = 0 := by
  have hTrExp : ∀ k : Bus (Fin 3),
      (compressedEffect om6.matrix T6 k * X).trace =
        (∑ r : Bus (Fin 3), compressedEffect om6.matrix T6 k r r * X r r) +
        (match invIdx3 k with | some ki => ((popCoeff3 ki / 4 : ℝ) : ℂ) | none => 0) * (H6 * X).trace := by
    intro k
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    have hSplit : ∀ r : Bus (Fin 3),
        (∑ s : Bus (Fin 3), compressedEffect om6.matrix T6 k r s * X s r) =
          compressedEffect om6.matrix T6 k r r * X r r +
          (match invIdx3 k with | some ki => ((popCoeff3 ki / 4 : ℝ) : ℂ) | none => 0) *
            (∑ s : Bus (Fin 3), H6 r s * X s r) := by
      intro r
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      congr 1
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ r), H6_diag r, zero_mul,
        mul_zero, zero_add]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hrs : r ≠ s := (Finset.ne_of_mem_erase hs).symm
      rw [T6_compressedEffect_offdiag k r s hrs, mul_assoc]
    simp_rw [hSplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  constructor
  · rintro ⟨hPop, hOrd⟩
    have hOrd0 : X (0, 0) (0, 0) + X (0, 1) (0, 1) + X (0, 2) (0, 2) = 0 := by
      have h := hOrd 0
      simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, orderProj, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_three] using h
    have hOrd1 : X (1, 0) (1, 0) + X (1, 1) (1, 1) + X (1, 2) (1, 2) = 0 := by
      have h := hOrd 1
      simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, orderProj, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_three] using h
    have hX02 : X (0, 2) (0, 2) = 0 := by
      have h := hPop (0, 2)
      rw [hTrExp] at h
      simp only [invIdx3, zero_mul, add_zero, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_three, T6_compressedEffect_diag] at h
      simpa using h
    have hX11 : X (1, 1) (1, 1) = 0 := by
      have h := hPop (1, 1)
      rw [hTrExp] at h
      simp only [invIdx3, zero_mul, add_zero, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_three, T6_compressedEffect_diag] at h
      simpa using h
    have hX12 : X (1, 2) (1, 2) = 0 := by
      have h := hPop (1, 2)
      rw [hTrExp] at h
      simp only [invIdx3, zero_mul, add_zero, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_three, T6_compressedEffect_diag] at h
      simpa using h
    have hX10 : X (1, 0) (1, 0) = 0 := by linear_combination hOrd1 - hX11 - hX12
    have h00_01 : X (0, 0) (0, 0) + X (0, 1) (0, 1) = 0 := by linear_combination hOrd0 - hX02
    have hPop1 : (1 / 6 : ℂ) * X (0, 0) (0, 0) + (2 / 3 : ℂ) * X (0, 1) (0, 1) +
        (1 / 6 : ℂ) * X (1, 0) (1, 0) = 0 := by
      have h := hPop (0, 1)
      rw [hTrExp] at h
      have hd0 : compressedEffect om6.matrix T6 (0, 1) (0, 0) (0, 0) = (1 / 6 : ℂ) := by
        rw [T6_compressedEffect_diag]; simp only [invIdx3]
        have := pop3_diag_k1 0; simp only [one_ne_zero, ite_false, mul_zero, zero_add] at this
        have hC : (((A3 1 0 * A3 1 0 + B3 1 0 * B3 1 0 + B3 0 1 * B3 0 1 + C3 1 0 * C3 1 0) / 4 : ℝ) : ℂ) =
            ((1 / 6 : ℝ) : ℂ) := by exact_mod_cast this
        simpa [one_ne_zero] using hC
      have hd1 : compressedEffect om6.matrix T6 (0, 1) (0, 1) (0, 1) = (2 / 3 : ℂ) := by
        rw [T6_compressedEffect_diag]; simp only [invIdx3]
        have := pop3_diag_k1 1; simp only [ite_true, mul_one] at this
        have hC : (((2 + A3 1 1 * A3 1 1 + B3 1 1 * B3 1 1 + B3 1 1 * B3 1 1 + C3 1 1 * C3 1 1) / 4 : ℝ) : ℂ) =
            ((2 / 3 : ℝ) : ℂ) := by exact_mod_cast this
        simpa using hC
      have hd2 : compressedEffect om6.matrix T6 (0, 1) (1, 0) (1, 0) = (1 / 6 : ℂ) := by
        rw [T6_compressedEffect_diag]; simp only [invIdx3]
        have := pop3_diag_k1 2; simp only [Fin.reduceEq, ite_false, mul_zero, zero_add] at this
        have hC : (((A3 1 2 * A3 1 2 + B3 1 2 * B3 1 2 + B3 2 1 * B3 2 1 + C3 1 2 * C3 1 2) / 4 : ℝ) : ℂ) =
            ((1 / 6 : ℝ) : ℂ) := by exact_mod_cast this
        simpa using hC
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
        invIdx3, popCoeff3, zero_div, Complex.ofReal_zero, zero_mul, add_zero,
        hd0, hd1, hd2, hX02, hX11, hX12, mul_zero] at h
      simpa [add_assoc] using h
    have hX01 : X (0, 1) (0, 1) = 0 := by
      rw [hX10, mul_zero, add_zero] at hPop1
      linear_combination (2 : ℂ) * hPop1 - (1 / 3 : ℂ) * h00_01
    have hX00 : X (0, 0) (0, 0) = 0 := by linear_combination h00_01 - hX01
    have hDiagX : ∀ i : Bus (Fin 3), X i i = 0 := by
      rintro ⟨q, x⟩; fin_cases q <;> fin_cases x <;> assumption
    have hPop0 : ((s2 / 24 : ℝ) : ℂ) * (H6 * X).trace = 0 := by
      have h := hPop (0, 0)
      rw [hTrExp] at h
      have hSum0 : (∑ r : Bus (Fin 3), compressedEffect om6.matrix T6 (0, 0) r r * X r r) = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [hDiagX r, mul_zero]
      rw [hSum0, zero_add] at h
      simpa [invIdx3, popCoeff3, div_div] using h
    have hs24 : ((s2 / 24 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (div_pos hs2_pos (by norm_num : (0 : ℝ) < 24)).ne'
    exact ⟨hDiagX, (mul_eq_zero.mp hPop0).resolve_left hs24⟩
  · rintro ⟨hDiagX, hTr⟩
    refine ⟨fun k => ?_, fun c => ?_⟩
    · rw [hTrExp, hTr, mul_zero, add_zero]
      exact Finset.sum_eq_zero fun r _ => by rw [hDiagX r, mul_zero]
    · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, orderProj, Matrix.diagonal_apply]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
      by_cases hrs : r = s
      · subst hrs; simp [hDiagX r]
      · simp [hrs]

/-- Exact `fullMatterBlock om6.matrix T6 r s` for ALL `r, s : Bus (Fin 3)`. -/
private lemma T6_fullMatterBlock (r s : Bus (Fin 3)) :
    fullMatterBlock om6.matrix T6 r s =
      Matrix.of fun p q =>
        if r = s then
          match p, q with
          | (0, 0), (0, 0) => (1 / 4 : ℂ)
          | (1, 1), (1, 1) => (1 / 4 : ℂ)
          | (0, 0), (1, 1) => (-1 / 5 : ℂ)
          | (1, 1), (0, 0) => (-1 / 5 : ℂ)
          | (0, 1), (0, 1) =>
              match invIdx3 r with
              | some ri => (((1 + phase3 ri ri) / 4 : ℝ) : ℂ)
              | none => (1 / 4 : ℂ)
          | (1, 0), (1, 0) =>
              match invIdx3 r with
              | some ri => (((1 - phase3 ri ri) / 4 : ℝ) : ℂ)
              | none => (1 / 4 : ℂ)
          | _, _ => 0
        else
          match invIdx3 r, invIdx3 s with
          | some ri, some si =>
            match p, q with
            | (0, 1), (0, 1) => ((phase3 ri si / 4 : ℝ) : ℂ)
            | (1, 0), (1, 0) => ((-phase3 ri si / 4 : ℝ) : ℂ)
            | _, _ => 0
          | _, _ => 0 := by
  ext p q
  have hT6H : T6ᴴ = T6 := T6_hermitian
  simp only [fullMatterBlock, Matrix.sum_apply, matterBlock, Matrix.mul_apply,
    Matrix.conjTranspose_apply, columnBlock, Matrix.of_apply]
  have hStar : ∀ (u v : Path) (k l : Bus (Fin 3)), star (T6 (u, k) (v, l)) = T6 (v, l) (u, k) := by
    intro u v k l
    have h := congrFun (congrFun hT6H (v, l)) (u, k)
    simpa [Matrix.conjTranspose_apply] using h
  -- Expand inner sum over (x, y) using om6's 6 nonzero entries
  have hTerm : ∀ m : Bus (Fin 3),
      (∑ x : Path, (∑ y : Path, T6 (p, m) (y, r) * om6.matrix y x) * star (T6 (q, m) (x, s))) =
        (1 / 4 : ℂ) * T6 (p, m) ((0, 0), r) * T6 ((0, 0), s) (q, m) +
        (1 / 4 : ℂ) * T6 (p, m) ((0, 1), r) * T6 ((0, 1), s) (q, m) +
        (1 / 4 : ℂ) * T6 (p, m) ((1, 0), r) * T6 ((1, 0), s) (q, m) +
        (1 / 4 : ℂ) * T6 (p, m) ((1, 1), r) * T6 ((1, 1), s) (q, m) +
        (-1 / 5 : ℂ) * T6 (p, m) ((0, 0), r) * T6 ((1, 1), s) (q, m) +
        (-1 / 5 : ℂ) * T6 (p, m) ((1, 1), r) * T6 ((0, 0), s) (q, m) := by
    intro m
    simp_rw [hStar]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, om6, om6Mat, Matrix.of_apply,
      Prod.mk.injEq, Fin.isValue, zero_ne_one, one_ne_zero,
      and_self, and_false, false_and, or_self, or_false, or_true, ite_true, ite_false,
      mul_zero, zero_add, add_zero]
    ring
  have hConjCol : ∀ m : Bus (Fin 3),
      (∑ x : Path, (∑ y : Path, T6 (p, m) (y, r) * om6.matrix y x) *
        star (T6 (q, m) (x, s))) =
      (1 / 4 : ℂ) * T6 (p, m) ((0, 0), r) * T6 ((0, 0), s) (q, m) +
      (1 / 4 : ℂ) * T6 (p, m) ((0, 1), r) * T6 ((0, 1), s) (q, m) +
      (1 / 4 : ℂ) * T6 (p, m) ((1, 0), r) * T6 ((1, 0), s) (q, m) +
      (1 / 4 : ℂ) * T6 (p, m) ((1, 1), r) * T6 ((1, 1), s) (q, m) +
      (-1 / 5 : ℂ) * T6 (p, m) ((0, 0), r) * T6 ((1, 1), s) (q, m) +
      (-1 / 5 : ℂ) * T6 (p, m) ((1, 1), r) * T6 ((0, 0), s) (q, m) := hTerm
  simp_rw [hConjCol, Finset.sum_add_distrib]
  rcases p with ⟨a1, b1⟩; rcases q with ⟨a2, b2⟩
  -- For (0,0) and (1,1), T6 is identity on those sectors!
  have h00_eval : ∀ (u : Path) (m v : Bus (Fin 3)),
      T6 (u, m) ((0, 0), v) = if u = (0, 0) ∧ m = v then 1 else 0 := by
    intro u m v; simp only [T6, Matrix.of_apply]; cases invIdx3 m <;> cases invIdx3 v <;> simp
  have h00_eval' : ∀ (u : Path) (m v : Bus (Fin 3)),
      T6 ((0, 0), v) (u, m) = if (0, 0) = u ∧ v = m then 1 else 0 := by
    intro u m v; simp only [T6, Matrix.of_apply]; cases invIdx3 v <;> cases invIdx3 m <;> simp
  have h11_eval : ∀ (u : Path) (m v : Bus (Fin 3)),
      T6 (u, m) ((1, 1), v) = if u = (1, 1) ∧ m = v then 1 else 0 := by
    intro u m v; simp only [T6, Matrix.of_apply]; cases invIdx3 m <;> cases invIdx3 v <;> simp
  have h11_eval' : ∀ (u : Path) (m v : Bus (Fin 3)),
      T6 ((1, 1), v) (u, m) = if (1, 1) = u ∧ v = m then 1 else 0 := by
    intro u m v; simp only [T6, Matrix.of_apply]; cases invIdx3 v <;> cases invIdx3 m <;> simp
  have hActiveZero : ∀ (u v : Path) (m w : Bus (Fin 3)),
      (u = (0, 0) ∨ u = (1, 1)) → (v = (0, 1) ∨ v = (1, 0)) → T6 (u, m) (v, w) = 0 := by
    intro u v m w hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      (simp only [T6, Matrix.of_apply]; cases invIdx3 m <;> cases invIdx3 w <;> simp)
  have hActiveZero' : ∀ (u v : Path) (m w : Bus (Fin 3)),
      (u = (0, 1) ∨ u = (1, 0)) → (v = (0, 0) ∨ v = (1, 1)) → T6 (u, m) (v, w) = 0 := by
    intro u v m w hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      (simp only [T6, Matrix.of_apply]; cases invIdx3 m <;> cases invIdx3 w <;> simp)
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    (dsimp only; simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue])
  -- 16 cases for (p, q):
  -- Reduce (0,0) and (1,1) terms uniformly across all 16 cases, then close the 12 inactive cases!
  all_goals
    simp only [h00_eval, h00_eval', h11_eval, h11_eval',
      Prod.mk.injEq, Fin.isValue, zero_ne_one, one_ne_zero,
      and_self, and_false, false_and, true_and, and_true,
      ite_false, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  all_goals
    try (
      by_cases hrs : r = s
      · simp [hrs]
      · simp only [hrs, ite_false]; cases invIdx3 r <;> cases invIdx3 s <;> rfl)
  all_goals
    try (
      rw [Finset.sum_eq_single r]
      · by_cases hrs : r = s
        · simp [hrs]
        · simp only [hrs, ite_false]
          have hsr : s ≠ r := Ne.symm hrs
          cases invIdx3 r <;> cases invIdx3 s <;> simp [hsr]
      · intro m _ hmr; simp [hmr]
      · simp)
  -- Remaining 4 active cases: (0,1)/(1,0) × (0,1)/(1,0)
  · -- (0,1), (0,1)
    cases hr : invIdx3 r with
    | none =>
      have h1 : ∀ (x : Path) (m : Bus (Fin 3)), T6 ((0, 1), m) (x, r) = if (0, 1) = x ∧ m = r then 1 else 0 := by
        intro x m; simp only [T6, Matrix.of_apply, hr]; cases invIdx3 m <;> rfl
      simp_rw [h1]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single r]
        · simp only [true_and, ite_true, mul_one]
          have hT_sr : T6 ((0, 1), s) ((0, 1), r) = if s = r then 1 else 0 := by
            simp only [T6, Matrix.of_apply, hr]; cases invIdx3 s <;> simp
          rw [hT_sr]
          by_cases hrs : r = s <;> simp [hrs, eq_comm]
        · intro m _ hmr; simp [hmr]
        · simp
      · intro m _ hmr; simp [hmr]
      · simp
    | some ri =>
      cases hs : invIdx3 s with
      | none =>
        have hrs : r ≠ s := by intro h; subst h; rw [hr] at hs; cases hs
        have h2 : ∀ (x : Path) (m : Bus (Fin 3)), T6 (x, s) ((0, 1), m) = if x = (0, 1) ∧ s = m then 1 else 0 := by
          intro x m; simp only [T6, Matrix.of_apply, hs]
        simp_rw [h2]
        rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single s]
          · have hT_sr : T6 ((0, 1), s) ((0, 1), r) = 0 := by
              simp only [T6, Matrix.of_apply, hs]; simp [hrs.symm]
            simp [hT_sr, hrs]
          · intro m _ hms; simp [Ne.symm hms]
          · simp
        · intro m _ hms; simp [Ne.symm hms]
        · simp
      | some si =>
        have hrs_iff : r = s ↔ ri = si := by
          rw [(invIdx3_eq_some_iff r ri).mp hr, (invIdx3_eq_some_iff s si).mp hs]
          constructor
          · intro h; have := congrArg invIdx3 h; simp [invIdx3_idx3] at this; exact this
          · intro h; rw [h]
        have hL1 : ∀ m : Bus (Fin 3),
            (1 / 4 : ℂ) * T6 ((0, 1), m) ((0, 1), r) * T6 ((0, 1), s) ((0, 1), m) =
            match invIdx3 m with | some ki => (1 / 4 : ℂ) * (A3 ki ri : ℂ) * (A3 ki si : ℂ) | none => 0 := by
          intro m; simp only [T6, Matrix.of_apply, hr, hs]
          cases hm : invIdx3 m with
          | none =>
            have hmr : m ≠ r := by intro h; subst h; rw [hm] at hr; cases hr
            simp [hmr]
          | some ki => simp [A3_symm si ki]
        have hL2 : ∀ m : Bus (Fin 3),
            (1 / 4 : ℂ) * T6 ((0, 1), m) ((1, 0), r) * T6 ((1, 0), s) ((0, 1), m) =
            match invIdx3 m with | some ki => (1 / 4 : ℂ) * (B3 ki ri : ℂ) * (B3 ki si : ℂ) | none => 0 := by
          intro m; simp only [T6, Matrix.of_apply, hr, hs]
          cases hm : invIdx3 m with
          | none => simp
          | some ki => simp
        simp_rw [hL1, hL2, sum_over_invIdx3]
        have hCast : ((∑ ki : Fin 3, A3 ki ri * A3 ki si + ∑ ki : Fin 3, B3 ki ri * B3 ki si : ℝ) / 4 : ℂ) =
            (((if ri = si then 1 else 0) + phase3 ri si : ℝ) / 4 : ℂ) := by
          rw [A3_B3_mat01 ri si]
        have hEqL : (∑ ki : Fin 3, (1 / 4 : ℂ) * (A3 ki ri : ℂ) * (A3 ki si : ℂ)) +
            (∑ ki : Fin 3, (1 / 4 : ℂ) * (B3 ki ri : ℂ) * (B3 ki si : ℂ)) =
            ((∑ ki : Fin 3, A3 ki ri * A3 ki si + ∑ ki : Fin 3, B3 ki ri * B3 ki si : ℝ) / 4 : ℂ) := by
          simp_rw [mul_assoc, ← Finset.mul_sum]; push_cast; ring
        rw [hEqL, hCast]
        by_cases hrs : r = s
        · have hri : ri = si := hrs_iff.mp hrs
          subst hri; simp [hrs]
        · have hri : ri ≠ si := fun h => hrs (hrs_iff.mpr h)
          simp [hrs, hri]
  · -- (0,1), (1,0)
    cases hr : invIdx3 r with
    | none =>
      have h1 : ∀ (x : Path) (m : Bus (Fin 3)), T6 ((0, 1), m) (x, r) = if (0, 1) = x ∧ m = r then 1 else 0 := by
        intro x m; simp only [T6, Matrix.of_apply, hr]; cases invIdx3 m <;> rfl
      simp_rw [h1]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single r]
        · have hT_sr : T6 ((0, 1), s) ((1, 0), r) = 0 := by
            simp only [T6, Matrix.of_apply, hr]; cases invIdx3 s <;> simp
          simp [hT_sr]
        · intro m _ hmr; simp [hmr]
        · simp
      · intro m _ hmr; simp [hmr]
      · simp
    | some ri =>
      cases hs : invIdx3 s with
      | none =>
        have h2 : ∀ (x : Path) (m : Bus (Fin 3)), T6 (x, s) ((1, 0), m) = if x = (1, 0) ∧ s = m then 1 else 0 := by
          intro x m; simp only [T6, Matrix.of_apply, hs]
        simp_rw [h2]
        rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single s]
          · have hT_sr : T6 ((0, 1), s) ((1, 0), r) = 0 := by
              simp only [T6, Matrix.of_apply, hs]; simp
            simp [hT_sr]
          · intro m _ hms; simp [Ne.symm hms]
          · simp
        · intro m _ hms; simp [Ne.symm hms]
        · simp
      | some si =>
        have hL1 : ∀ m : Bus (Fin 3),
            (1 / 4 : ℂ) * T6 ((0, 1), m) ((0, 1), r) * T6 ((0, 1), s) ((1, 0), m) =
            match invIdx3 m with | some ki => (1 / 4 : ℂ) * (A3 ki ri : ℂ) * (B3 si ki : ℂ) | none => 0 := by
          intro m; simp only [T6, Matrix.of_apply, hr, hs]
          cases hm : invIdx3 m with | none => simp | some ki => simp
        have hL2 : ∀ m : Bus (Fin 3),
            (1 / 4 : ℂ) * T6 ((0, 1), m) ((1, 0), r) * T6 ((1, 0), s) ((1, 0), m) =
            match invIdx3 m with | some ki => (1 / 4 : ℂ) * (B3 ki ri : ℂ) * (C3 ki si : ℂ) | none => 0 := by
          intro m; simp only [T6, Matrix.of_apply, hr, hs]
          cases hm : invIdx3 m with | none => simp | some ki => simp [C3_symm si ki]
        simp_rw [hL1, hL2, sum_over_invIdx3]
        have hCast : ((∑ ki : Fin 3, A3 ki ri * B3 si ki + ∑ ki : Fin 3, B3 ki ri * C3 ki si : ℝ) / 4 : ℂ) = 0 := by
          rw [A3_B3_mat_cross ri si]; simp
        have hEqL : (∑ ki : Fin 3, (1 / 4 : ℂ) * (A3 ki ri : ℂ) * (B3 si ki : ℂ)) +
            (∑ ki : Fin 3, (1 / 4 : ℂ) * (B3 ki ri : ℂ) * (C3 ki si : ℂ)) =
            ((∑ ki : Fin 3, A3 ki ri * B3 si ki + ∑ ki : Fin 3, B3 ki ri * C3 ki si : ℝ) / 4 : ℂ) := by
          simp_rw [mul_assoc, ← Finset.mul_sum]; push_cast; ring
        rw [hEqL, hCast]; by_cases hrs : r = s <;> simp [hrs]
  · -- (1,0), (0,1)
    cases hr : invIdx3 r with
    | none =>
      have h1 : ∀ (x : Path) (m : Bus (Fin 3)), T6 ((1, 0), m) (x, r) = if (1, 0) = x ∧ m = r then 1 else 0 := by
        intro x m; simp only [T6, Matrix.of_apply, hr]; cases invIdx3 m <;> rfl
      simp_rw [h1]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single r]
        · have hT_sr : T6 ((1, 0), s) ((0, 1), r) = 0 := by
            simp only [T6, Matrix.of_apply, hr]; cases invIdx3 s <;> simp
          simp [hT_sr]
        · intro m _ hmr; simp [hmr]
        · simp
      · intro m _ hmr; simp [hmr]
      · simp
    | some ri =>
      cases hs : invIdx3 s with
      | none =>
        have h2 : ∀ (x : Path) (m : Bus (Fin 3)), T6 (x, s) ((0, 1), m) = if x = (0, 1) ∧ s = m then 1 else 0 := by
          intro x m; simp only [T6, Matrix.of_apply, hs]
        simp_rw [h2]
        rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single s]
          · have hT_sr : T6 ((1, 0), s) ((0, 1), r) = 0 := by
              simp only [T6, Matrix.of_apply, hs]; simp
            simp [hT_sr]
          · intro m _ hms; simp [Ne.symm hms]
          · simp
        · intro m _ hms; simp [Ne.symm hms]
        · simp
      | some si =>
        have hL1 : ∀ m : Bus (Fin 3),
            (1 / 4 : ℂ) * T6 ((1, 0), m) ((0, 1), r) * T6 ((0, 1), s) ((0, 1), m) =
            match invIdx3 m with | some ki => (1 / 4 : ℂ) * (A3 ki si : ℂ) * (B3 ri ki : ℂ) | none => 0 := by
          intro m; simp only [T6, Matrix.of_apply, hr, hs]
          cases hm : invIdx3 m with | none => simp | some ki => simp [A3_symm si ki]; ring
        have hL2 : ∀ m : Bus (Fin 3),
            (1 / 4 : ℂ) * T6 ((1, 0), m) ((1, 0), r) * T6 ((1, 0), s) ((0, 1), m) =
            match invIdx3 m with | some ki => (1 / 4 : ℂ) * (B3 ki si : ℂ) * (C3 ki ri : ℂ) | none => 0 := by
          intro m; simp only [T6, Matrix.of_apply, hr, hs]
          cases hm : invIdx3 m with | none => simp | some ki => simp; ring
        simp_rw [hL1, hL2, sum_over_invIdx3]
        have hCast : ((∑ ki : Fin 3, A3 ki si * B3 ri ki + ∑ ki : Fin 3, B3 ki si * C3 ki ri : ℝ) / 4 : ℂ) = 0 := by
          rw [A3_B3_mat_cross si ri]; simp
        have hEqL : (∑ ki : Fin 3, (1 / 4 : ℂ) * (A3 ki si : ℂ) * (B3 ri ki : ℂ)) +
            (∑ ki : Fin 3, (1 / 4 : ℂ) * (B3 ki si : ℂ) * (C3 ki ri : ℂ)) =
            ((∑ ki : Fin 3, A3 ki si * B3 ri ki + ∑ ki : Fin 3, B3 ki si * C3 ki ri : ℝ) / 4 : ℂ) := by
          simp_rw [mul_assoc, ← Finset.mul_sum]; push_cast; ring
        rw [hEqL, hCast]; by_cases hrs : r = s <;> simp [hrs]
  · -- (1,0), (1,0)
    cases hr : invIdx3 r with
    | none =>
      have h1 : ∀ (x : Path) (m : Bus (Fin 3)), T6 ((1, 0), m) (x, r) = if (1, 0) = x ∧ m = r then 1 else 0 := by
        intro x m; simp only [T6, Matrix.of_apply, hr]; cases invIdx3 m <;> rfl
      simp_rw [h1]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single r]
        · simp only [true_and, ite_true, mul_one]
          have hT_sr : T6 ((1, 0), s) ((1, 0), r) = if s = r then 1 else 0 := by
            simp only [T6, Matrix.of_apply, hr]; cases invIdx3 s <;> simp
          rw [hT_sr]
          by_cases hrs : r = s <;> simp [hrs, eq_comm]
        · intro m _ hmr; simp [hmr]
        · simp
      · intro m _ hmr; simp [hmr]
      · simp
    | some ri =>
      cases hs : invIdx3 s with
      | none =>
        have hrs : r ≠ s := by intro h; subst h; rw [hr] at hs; cases hs
        have h2 : ∀ (x : Path) (m : Bus (Fin 3)), T6 (x, s) ((1, 0), m) = if x = (1, 0) ∧ s = m then 1 else 0 := by
          intro x m; simp only [T6, Matrix.of_apply, hs]
        simp_rw [h2]
        rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single s]
          · have hT_sr : T6 ((1, 0), s) ((1, 0), r) = 0 := by
              simp only [T6, Matrix.of_apply, hs]; simp [hrs.symm]
            simp [hT_sr, hrs]
          · intro m _ hms; simp [Ne.symm hms]
          · simp
        · intro m _ hms; simp [Ne.symm hms]
        · simp
      | some si =>
        have hrs_iff : r = s ↔ ri = si := by
          rw [(invIdx3_eq_some_iff r ri).mp hr, (invIdx3_eq_some_iff s si).mp hs]
          constructor
          · intro h; have := congrArg invIdx3 h; simp [invIdx3_idx3] at this; exact this
          · intro h; rw [h]
        have hL1 : ∀ m : Bus (Fin 3),
            (1 / 4 : ℂ) * T6 ((1, 0), m) ((0, 1), r) * T6 ((0, 1), s) ((1, 0), m) =
            match invIdx3 m with | some ki => (1 / 4 : ℂ) * (B3 ri ki : ℂ) * (B3 si ki : ℂ) | none => 0 := by
          intro m; simp only [T6, Matrix.of_apply, hr, hs]
          cases hm : invIdx3 m with | none => simp | some ki => simp
        have hL2 : ∀ m : Bus (Fin 3),
            (1 / 4 : ℂ) * T6 ((1, 0), m) ((1, 0), r) * T6 ((1, 0), s) ((1, 0), m) =
            match invIdx3 m with | some ki => (1 / 4 : ℂ) * (C3 ki ri : ℂ) * (C3 ki si : ℂ) | none => 0 := by
          intro m; simp only [T6, Matrix.of_apply, hr, hs]
          cases hm : invIdx3 m with
          | none =>
            have hmr : m ≠ r := by intro h; subst h; rw [hm] at hr; cases hr
            simp [hmr]
          | some ki => simp [C3_symm si ki]
        simp_rw [hL1, hL2, sum_over_invIdx3]
        have hCast : ((∑ ki : Fin 3, B3 ri ki * B3 si ki + ∑ ki : Fin 3, C3 ki ri * C3 ki si : ℝ) / 4 : ℂ) =
            (((if ri = si then 1 else 0) - phase3 ri si : ℝ) / 4 : ℂ) := by
          rw [A3_B3_mat10 ri si]
        have hEqL : (∑ ki : Fin 3, (1 / 4 : ℂ) * (B3 ri ki : ℂ) * (B3 si ki : ℂ)) +
            (∑ ki : Fin 3, (1 / 4 : ℂ) * (C3 ki ri : ℂ) * (C3 ki si : ℂ)) =
            ((∑ ki : Fin 3, B3 ri ki * B3 si ki + ∑ ki : Fin 3, C3 ki ri * C3 ki si : ℝ) / 4 : ℂ) := by
          simp_rw [mul_assoc, ← Finset.mul_sum]; push_cast; ring
        rw [hEqL, hCast]
        by_cases hrs : r = s
        · have hri : ri = si := hrs_iff.mp hrs
          subst hri; simp [hrs]
        · have hri : ri ≠ si := fun h => hrs (hrs_iff.mpr h)
          simp [hrs, hri]

/-- Exact `D₆` cancellation in both `compressedEffect` and off-diagonal `fullMatterBlock` for all `W ∈ G₆`! -/
private lemma d6Diag_pow_star_mul (z : Whole (Bus (Fin 3))) (a : ℕ) :
    star (d6Diag z ^ a) * d6Diag z ^ a = 1 := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, star_mul']
    calc star (d6Diag z ^ k) * star (d6Diag z) * (d6Diag z ^ k * d6Diag z)
        = (star (d6Diag z ^ k) * d6Diag z ^ k) * (d6Diag z * star (d6Diag z)) := by ring
      _ = 1 := by rw [ih, d6Diag_mul_star, mul_one]

private lemma D6_pow_eq_diagonal (a : ℕ) : D6 ^ a = Matrix.diagonal (fun z => d6Diag z ^ a) := by
  rw [D6_eq_diagonal, Matrix.diagonal_pow]; rfl

private lemma D6_pow_compressedEffect (a : ℕ) (U : Gate (Fin 3)) (j : Bus (Fin 3)) :
    compressedEffect om6.matrix (D6 ^ a * U) j = compressedEffect om6.matrix U j := by
  have hDpow := D6_pow_eq_diagonal a
  have hDunit : (D6 ^ a)ᴴ * ((1 : PMat) ⊗ₖ Matrix.single j j (1 : ℂ)) * (D6 ^ a) =
      (1 : PMat) ⊗ₖ Matrix.single j j (1 : ℂ) := by
    rw [hDpow, Matrix.diagonal_conjTranspose]
    ext ⟨p, r⟩ ⟨q, s⟩
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.single_apply, Pi.star_apply]
    by_cases h1 : p = q <;> by_cases h2 : j = r <;> by_cases h3 : j = s
    · subst h1; subst h2; subst h3
      have hms := d6Diag_pow_star_mul (p, j) a
      simpa [mul_assoc] using hms
    all_goals simp_all
  ext r s
  simp only [compressedEffect]
  have hConj : (D6 ^ a * U)ᴴ * ((1 : PMat) ⊗ₖ Matrix.single j j (1 : ℂ)) * (D6 ^ a * U) =
      Uᴴ * ((1 : PMat) ⊗ₖ Matrix.single j j (1 : ℂ)) * U := by
    rw [Matrix.conjTranspose_mul]
    calc Uᴴ * (D6 ^ a)ᴴ * ((1 : PMat) ⊗ₖ Matrix.single j j (1 : ℂ)) * (D6 ^ a * U)
        = Uᴴ * ((D6 ^ a)ᴴ * ((1 : PMat) ⊗ₖ Matrix.single j j (1 : ℂ)) * D6 ^ a) * U := by
            simp only [Matrix.mul_assoc]
      _ = Uᴴ * ((1 : PMat) ⊗ₖ Matrix.single j j (1 : ℂ)) * U := by rw [hDunit]
  rw [hConj]

private lemma G6_hAnn : ∀ W ∈ G6, ∀ X : CMatrix (Bus (Fin 3)) (Bus (Fin 3)),
    InQuantumShadowKernel om6.matrix T6 X →
    partialTraceRight (W * (om6.matrix ⊗ₖ X) * Wᴴ) = 0 ∧
    (∀ j : Bus (Fin 3), Matrix.trace (compressedEffect om6.matrix W j * X) = 0) := by
  rintro W ⟨a, b, rfl⟩ X hX
  have hKernX := (T6_hKern X).mp hX
  rcases hKernX with ⟨hDiagX, hTrX⟩
  have hDpow := D6_pow_eq_diagonal a.1
  have hDiagScalar : ∀ (p q : Path) (m : Bus (Fin 3)),
      (D6 ^ a.1 * (om6.matrix ⊗ₖ X) * (D6 ^ a.1)ᴴ) (p, m) (q, m) = 0 := by
    intro p q m
    rw [hDpow, Matrix.diagonal_conjTranspose]
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.kroneckerMap_apply, hDiagX m,
      mul_zero, zero_mul]
  cases b
  · -- b = false: W = D6 ^ a * 1 = D6 ^ a
    simp only [Bool.false_eq_true, ite_false, Matrix.mul_one]
    refine ⟨?_, fun j => ?_⟩
    · ext p q
      simp only [partialTraceRight, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun m _ => hDiagScalar p q m
    · rw [← Matrix.mul_one (D6 ^ a.1), D6_pow_compressedEffect]
      have hPop1_off : ∀ r s : Bus (Fin 3), r ≠ s →
          compressedEffect om6.matrix (1 : Gate (Fin 3)) j r s = 0 := by
        intro r s hrs
        simp only [compressedEffect, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
        refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
        simp only [Matrix.kroneckerMap_apply, Matrix.single_apply]
        by_cases h1 : j = r <;> by_cases h2 : j = s <;> simp_all
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
      by_cases hrs : r = s
      · subst hrs; simp [hDiagX r]
      · rw [hPop1_off r s hrs, zero_mul]
  · -- b = true: W = D6 ^ a * T6
    simp only [ite_true]
    refine ⟨?_, fun j => ?_⟩
    · -- Compute partialTraceRight ((D6^a * T6) * (om6 ⊗ X) * (D6^a * T6)ᴴ) via off-diagonal fullMatterBlock!
      rw [r3_3B3_partialTraceRight_eq_sum_fullMatterBlock]
      have hFMB_Da : ∀ r s : Bus (Fin 3), r ≠ s →
          fullMatterBlock om6.matrix (D6 ^ a.1 * T6) r s = fullMatterBlock om6.matrix T6 r s := by
        intro r s hrs
        ext p q
        have hM : ∀ m : Bus (Fin 3),
            matterBlock om6.matrix (D6 ^ a.1 * T6) m r s p q =
              d6Diag (p, m) ^ a.1 * star (d6Diag (q, m) ^ a.1) *
                matterBlock om6.matrix T6 m r s p q := by
          intro m
          have hDT : ∀ u v, (D6 ^ a.1 * T6) u v = d6Diag u ^ a.1 * T6 u v := by
            intro u v; rw [hDpow, Matrix.diagonal_mul]
          simp only [matterBlock, Matrix.mul_apply, Matrix.conjTranspose_apply, columnBlock,
            Matrix.of_apply, hDT, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [star_mul']; ring
        have hZoff : ∀ (p q : Path) (m : Bus (Fin 3)),
            (p = (0, 0) ∨ p = (1, 1) ∨ q = (0, 0) ∨ q = (1, 1)) →
            matterBlock om6.matrix T6 m r s p q = 0 := by
          intro p q m hpq
          simp only [matterBlock, Matrix.mul_apply, Matrix.conjTranspose_apply, columnBlock, Matrix.of_apply]
          have hT00 : ∀ u : Bus (Fin 3), ∀ y : Path, T6 ((0, 0), m) (y, u) = if (0, 0) = y ∧ m = u then 1 else 0 := by
            intro u y; simp only [T6, Matrix.of_apply]; cases invIdx3 m <;> cases invIdx3 u <;> simp
          have hT11 : ∀ u : Bus (Fin 3), ∀ y : Path, T6 ((1, 1), m) (y, u) = if (1, 1) = y ∧ m = u then 1 else 0 := by
            intro u y; simp only [T6, Matrix.of_apply]; cases invIdx3 m <;> cases invIdx3 u <;> simp
          have hZeroPair : ∀ y x : Path, (p = (0, 0) ∨ p = (1, 1)) →
              (y = (0, 0) ∨ y = (1, 1)) → om6.matrix y x ≠ 0 → x = (0, 0) ∨ x = (1, 1) := by
            intro y x _ hy hne
            rcases y with ⟨a1, b1⟩; rcases x with ⟨a2, b2⟩
            fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
              simp [om6, om6Mat] at hy hne ⊢
          -- Even simpler: if p ∈ {00, 11}, T6(p, m)(y, r) forces m = r AND y = p; then om6(p, x) forces x ∈ {00, 11},
          -- so T6(q, m)(x, s) forces m = s, contradicting r ≠ s! Same symmetrically for q ∈ {00, 11}!
          refine Finset.sum_eq_zero fun x _ => ?_
          rcases hpq with rfl | rfl | rfl | rfl
          · have : (∑ y : Path, T6 ((0, 0), m) (y, r) * om6.matrix y x) * star (T6 (q, m) (x, s)) = 0 := by
              by_cases hmr : m = r
              · subst hmr
                rw [Finset.sum_eq_single (0, 0)]
                · by_cases hx : x = (0, 0) ∨ x = (1, 1)
                  · rcases hx with rfl | rfl
                    · have hT : T6 (q, m) ((0, 0), s) = 0 := by
                        simp only [T6, Matrix.of_apply]; cases invIdx3 m <;> cases invIdx3 s <;> simp [hrs]
                      rw [hT, star_zero, mul_zero]
                    · have hT : T6 (q, m) ((1, 1), s) = 0 := by
                        simp only [T6, Matrix.of_apply]; cases invIdx3 m <;> cases invIdx3 s <;> simp [hrs]
                      rw [hT, star_zero, mul_zero]
                  · rcases x with ⟨ax, bx⟩; fin_cases ax <;> fin_cases bx <;> simp [om6, om6Mat] at hx ⊢
                · intro y _ hy; rw [hT00]; simp [Ne.symm hy]
                · simp
              · have h0 : ∑ y : Path, T6 ((0, 0), m) (y, r) * om6.matrix y x = 0 :=
                  Finset.sum_eq_zero fun y _ => by rw [hT00]; simp [hmr]
                rw [h0, zero_mul]
            exact this
          · have : (∑ y : Path, T6 ((1, 1), m) (y, r) * om6.matrix y x) * star (T6 (q, m) (x, s)) = 0 := by
              by_cases hmr : m = r
              · subst hmr
                rw [Finset.sum_eq_single (1, 1)]
                · by_cases hx : x = (0, 0) ∨ x = (1, 1)
                  · rcases hx with rfl | rfl
                    · have hT : T6 (q, m) ((0, 0), s) = 0 := by
                        simp only [T6, Matrix.of_apply]; cases invIdx3 m <;> cases invIdx3 s <;> simp [hrs]
                      rw [hT, star_zero, mul_zero]
                    · have hT : T6 (q, m) ((1, 1), s) = 0 := by
                        simp only [T6, Matrix.of_apply]; cases invIdx3 m <;> cases invIdx3 s <;> simp [hrs]
                      rw [hT, star_zero, mul_zero]
                  · rcases x with ⟨ax, bx⟩; fin_cases ax <;> fin_cases bx <;> simp [om6, om6Mat] at hx ⊢
                · intro y _ hy; rw [hT11]; simp [Ne.symm hy]
                · simp
              · have h0 : ∑ y : Path, T6 ((1, 1), m) (y, r) * om6.matrix y x = 0 :=
                  Finset.sum_eq_zero fun y _ => by rw [hT11]; simp [hmr]
                rw [h0, zero_mul]
            exact this
          · by_cases hms : m = s
            · subst hms
              by_cases hx : x = (0, 0)
              · subst hx
                have h0 : ∑ y : Path, T6 (p, m) (y, r) * om6.matrix y (0, 0) = 0 := by
                  refine Finset.sum_eq_zero fun y _ => ?_
                  rcases y with ⟨ay, by_⟩; fin_cases ay <;> fin_cases by_ <;>
                    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
                  · have hT : T6 (p, m) ((0, 0), r) = 0 := by
                      simp only [T6, Matrix.of_apply]; cases invIdx3 m <;> cases invIdx3 r <;> simp [hrs.symm]
                    rw [hT, zero_mul]
                  · simp [om6, om6Mat]
                  · simp [om6, om6Mat]
                  · have hT : T6 (p, m) ((1, 1), r) = 0 := by
                      simp only [T6, Matrix.of_apply]; cases invIdx3 m <;> cases invIdx3 r <;> simp [hrs.symm]
                    rw [hT, zero_mul]
                rw [h0, zero_mul]
              · rw [hT00]; simp [Ne.symm hx]
            · rw [hT00]; simp [hms]
          · by_cases hms : m = s
            · subst hms
              by_cases hx : x = (1, 1)
              · subst hx
                have h0 : ∑ y : Path, T6 (p, m) (y, r) * om6.matrix y (1, 1) = 0 := by
                  refine Finset.sum_eq_zero fun y _ => ?_
                  rcases y with ⟨ay, by_⟩; fin_cases ay <;> fin_cases by_ <;>
                    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
                  · have hT : T6 (p, m) ((0, 0), r) = 0 := by
                      simp only [T6, Matrix.of_apply]; cases invIdx3 m <;> cases invIdx3 r <;> simp [hrs.symm]
                    rw [hT, zero_mul]
                  · simp [om6, om6Mat]
                  · simp [om6, om6Mat]
                  · have hT : T6 (p, m) ((1, 1), r) = 0 := by
                      simp only [T6, Matrix.of_apply]; cases invIdx3 m <;> cases invIdx3 r <;> simp [hrs.symm]
                    rw [hT, zero_mul]
                rw [h0, zero_mul]
              · rw [hT11]; simp [Ne.symm hx]
            · rw [hT11]; simp [hms]
        have hI1 : Complex.I ^ a.1 * star (Complex.I ^ a.1) = 1 := by
          induction a.1 with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, star_mul']
            calc Complex.I ^ k * Complex.I * (star (Complex.I ^ k) * star Complex.I)
                = (Complex.I ^ k * star (Complex.I ^ k)) * (Complex.I * star Complex.I) := by ring
              _ = 1 := by rw [ih]; simp
        simp only [fullMatterBlock, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hM m]
        rcases p with ⟨a1, b1⟩; rcases q with ⟨a2, b2⟩
        fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2
        all_goals
          try (rw [hZoff _ _ m (by tauto)]; ring)
        -- Active 4 blocks: d6Diag (p, m) = Complex.I = d6Diag (q, m), so I^a * star(I^a) = 1!
        all_goals
          simp only [d6Diag]
          rw [hI1, one_mul]
      -- Now evaluate ∑ i, ∑ j, X i j • fullMatterBlock om6 (D6^a * T6) i j using hDiagX and hTrX!
      let A_T6 : PMat := Matrix.of fun p q =>
        match p, q with
        | (0, 1), (0, 1) => ((s3 / 12 : ℝ) : ℂ)
        | (1, 0), (1, 0) => ((-s3 / 12 : ℝ) : ℂ)
        | _, _ => 0
      have hOff : ∀ r s : Bus (Fin 3), r ≠ s →
          fullMatterBlock om6.matrix T6 r s = H6 s r • A_T6 := by
        intro r s hrs
        rw [T6_fullMatterBlock]
        ext p q
        simp only [hrs, ite_false, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, H6, A_T6]
        cases hr : invIdx3 r with
        | none => cases invIdx3 s <;> simp
        | some ri =>
          cases hs : invIdx3 s with
          | none => simp
          | some si =>
            have hrisi : ri ≠ si := by
              intro h; apply hrs
              rw [(invIdx3_eq_some_iff r ri).mp hr, (invIdx3_eq_some_iff s si).mp hs, h]
            rcases p with ⟨a1, b1⟩; rcases q with ⟨a2, b2⟩
            fin_cases ri <;> fin_cases si <;> fin_cases a1 <;> fin_cases b1 <;>
              fin_cases a2 <;> fin_cases b2 <;>
              first | exact absurd rfl hrisi | (simp [phase3, H3]; try ring)
      have hSum : (∑ i : Bus (Fin 3), ∑ j : Bus (Fin 3),
          X i j • fullMatterBlock om6.matrix (D6 ^ a.1 * T6) i j) = (H6 * X).trace • A_T6 := by
        have hStep : ∀ i j : Bus (Fin 3),
            X i j • fullMatterBlock om6.matrix (D6 ^ a.1 * T6) i j = (H6 j i * X i j) • A_T6 := by
          intro i j
          by_cases hij : i = j
          · subst hij; simp [hDiagX i, H6_diag i]
          · rw [hFMB_Da i j hij, hOff i j hij, smul_smul, mul_comm]
        simp_rw [hStep]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_smul]
        congr 1
      rw [hSum, hTrX, zero_smul]
    · rw [D6_pow_compressedEffect]
      exact hX.1 j

/-- Complete `QuantumContext (Fin 3)` witness `ctx₆` inhabited by `T₆`. -/
private def ctx6 : QuantumContext (Fin 3) where
  ω := om6
  hSep := om6Mat_separable
  LA := L6
  LB := L6
  hLA_unit := L6_unit
  hLB_unit := L6_unit
  hLA_sim := L6_sim
  hLB_sim := L6_sim
  hTO_not_prop := ⟨L6_not_prop, L6_not_prop⟩
  hTO_not_same_ray_A := om6_not_same_ray_A
  hTO_not_same_ray_B := om6_not_same_ray_B
  G := G6
  hG_unit := G6_unit
  hG_one := G6_one
  hG_mul := G6_mul
  hG_adj := G6_adj
  hD_mem := G6_D6
  T := T6
  hT_mem := G6_T6
  hAnn := G6_hAnn

/-- Coherent bus state `ρ₆ = (|0⟩ + |1⟩)(⟨0| + ⟨1|)/2` (`(0,0)` and `(0,1)`). -/
private def rho6Vec : Bus (Fin 3) → ℂ := fun k =>
  if k = (0, 0) ∨ k = (0, 1) then (1 / (s2 : ℂ)) else 0

private def rho6 : CMatrix (Bus (Fin 3)) (Bus (Fin 3)) :=
  Matrix.vecMulVec rho6Vec (star rho6Vec)

private lemma rho6_apply (r s : Bus (Fin 3)) :
    rho6 r s = if (r = (0, 0) ∨ r = (0, 1)) ∧ (s = (0, 0) ∨ s = (0, 1)) then (1 / 2 : ℂ) else 0 := by
  simp only [rho6, Matrix.vecMulVec_apply, Pi.star_apply, rho6Vec]
  by_cases hr : r = (0, 0) ∨ r = (0, 1) <;> by_cases hs : s = (0, 0) ∨ s = (0, 1)
  · simp only [hr, hs, and_self, ite_true, map_div₀, map_one, Complex.star_def, Complex.conj_ofReal]
    field_simp [s2_cast_ne]; rw [s2_cast_pow2]; norm_num
  · simp [hr, hs]
  · simp [hr, hs]
  · simp [hr, hs]

private lemma rho6_posSemidef : rho6.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext r s; simp [rho6, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · intro x
    have hEq : star x ⬝ᵥ rho6.mulVec x =
        (∑ b : Bus (Fin 3), star (rho6Vec b) * x b) *
          star (∑ b : Bus (Fin 3), star (rho6Vec b) * x b) := by
      simp only [rho6, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hEq]
    exact complex_mul_star_nonneg _

private lemma rho6_trace : rho6.trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
    rho6_apply, Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, or_self, or_false,
    or_true, ite_true, ite_false]
  norm_num

/-- Helper: any `4 × 4` X-state `diag(1/4, a, b, 1/4)` with `(-1/5)` on `(01,10)` and `(10,01)`
and `a ≥ 0`, `a * b ≥ 1/25` is `PosSemidef`. -/
private lemma xstate_pt_posSemidef {a b : ℝ} (ha : 0 < a) (hdet : 0 ≤ a * b - 1 / 25) :
    (Matrix.of fun p q : Path =>
      match p, q with
      | (0, 0), (0, 0) => (1 / 4 : ℂ)
      | (0, 1), (0, 1) => (a : ℂ)
      | (0, 1), (1, 0) => (-1 / 5 : ℂ)
      | (1, 0), (0, 1) => (-1 / 5 : ℂ)
      | (1, 0), (1, 0) => (b : ℂ)
      | (1, 1), (1, 1) => (1 / 4 : ℂ)
      | _, _ => 0).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [Matrix.conjTranspose_apply]
  · intro x
    let z0 := x (0, 0)
    let z1 := x (0, 1)
    let z2 := x (1, 0)
    let z3 := x (1, 1)
    have hEval : star x ⬝ᵥ
        (Matrix.of fun p q : Path =>
          match p, q with
          | (0, 0), (0, 0) => (1 / 4 : ℂ)
          | (0, 1), (0, 1) => (a : ℂ)
          | (0, 1), (1, 0) => (-1 / 5 : ℂ)
          | (1, 0), (0, 1) => (-1 / 5 : ℂ)
          | (1, 0), (1, 0) => (b : ℂ)
          | (1, 1), (1, 1) => (1 / 4 : ℂ)
          | _, _ => 0).mulVec x =
        (((1 / 4 : ℝ) * (z0.re ^ 2 + z0.im ^ 2) + (1 / 4 : ℝ) * (z3.re ^ 2 + z3.im ^ 2) +
          (a * (z1.re ^ 2 + z1.im ^ 2) - (2 / 5 : ℝ) * (z1.re * z2.re + z1.im * z2.im) +
            b * (z2.re ^ 2 + z2.im ^ 2)) : ℝ) : ℂ) := by
      have hm15re : (-1 / 5 : ℂ).re = -1 / 5 := by norm_num
      have hm15im : (-1 / 5 : ℂ).im = 0 := by norm_num
      apply Complex.ext
      · dsimp only [z0, z1, z2, z3]
        simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
          hm15re, hm15im, sq]
        ring
      · dsimp only [z0, z1, z2, z3]
        simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
          hm15re, hm15im, sq]
        ring
    rw [hEval]
    refine Complex.nonneg_iff.mpr ⟨?_, (Complex.ofReal_im _).symm⟩
    have hQre : 0 ≤ a * z1.re ^ 2 - (2 / 5 : ℝ) * z1.re * z2.re + b * z2.re ^ 2 := by
      have hSq : 0 ≤ (a * z1.re - (1 / 5 : ℝ) * z2.re) ^ 2 + (a * b - 1 / 25) * z2.re ^ 2 := by
        nlinarith [sq_nonneg (a * z1.re - (1 / 5 : ℝ) * z2.re), sq_nonneg z2.re]
      nlinarith
    have hQim : 0 ≤ a * z1.im ^ 2 - (2 / 5 : ℝ) * z1.im * z2.im + b * z2.im ^ 2 := by
      have hSq : 0 ≤ (a * z1.im - (1 / 5 : ℝ) * z2.im) ^ 2 + (a * b - 1 / 25) * z2.im ^ 2 := by
        nlinarith [sq_nonneg (a * z1.im - (1 / 5 : ℝ) * z2.im), sq_nonneg z2.im]
      nlinarith
    have hPos : 0 ≤ (1 / 4 : ℝ) * (z0.re ^ 2 + z0.im ^ 2) + (1 / 4 : ℝ) * (z3.re ^ 2 + z3.im ^ 2) +
        (a * (z1.re ^ 2 + z1.im ^ 2) - (2 / 5 : ℝ) * (z1.re * z2.re + z1.im * z2.im) +
          b * (z2.re ^ 2 + z2.im ^ 2)) := by
      nlinarith [sq_nonneg z0.re, sq_nonneg z0.im, sq_nonneg z3.re, sq_nonneg z3.im]
    exact Complex.ofReal_re _ ▸ hPos

/-- `ctx6`, `H6`, `rho6` inhabit `Cell3B3_C2_NONZERO_PHASE_PPT_DIAG`! -/
private lemma ctx6_in_cell2 : Cell3B3_C2_NONZERO_PHASE_PPT_DIAG ctx6 H6 rho6 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨r₀, s₀, hHne, hZero⟩
    have hrs : r₀ ≠ s₀ := fun h => hHne (h ▸ H6_diag r₀)
    have hFMB := T6_fullMatterBlock s₀ r₀
    change fullMatterBlock om6.matrix T6 s₀ r₀ = 0 at hZero
    rw [hZero] at hFMB
    have hEntry := congrFun (congrFun hFMB (0, 1)) (0, 1)
    simp only [hrs.symm, ite_false, Matrix.zero_apply, Matrix.of_apply] at hEntry
    have hEdge : ∃ ri si : Fin 3, invIdx3 s₀ = some si ∧ invIdx3 r₀ = some ri ∧ H3 ri si = 1 := by
      cases hr : invIdx3 r₀ with
      | none => simp [H6, hr] at hHne
      | some ri =>
        cases hs : invIdx3 s₀ with
        | none => simp [H6, hr, hs] at hHne
        | some si =>
          refine ⟨ri, si, rfl, rfl, ?_⟩
          fin_cases ri <;> fin_cases si <;> simp [H6, hr, hs, H3] at hHne ⊢
    obtain ⟨ri, si, hs, hr, hH3⟩ := hEdge
    rw [hs, hr] at hEntry
    dsimp only at hEntry
    have hPh : phase3 si ri = s3 / 3 := by
      fin_cases ri <;> fin_cases si <;> simp [H3] at hH3 <;> rfl
    rw [hPh] at hEntry
    have hNe0 : ((s3 / 3 / 4 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (0 : ℝ) < s3 / 3 / 4 by linarith [hs3_pos]).ne'
    exact hNe0 hEntry.symm
  · intro i _
    change (Classification.partialTranspose (fullMatterBlock om6.matrix T6 i i)).PosSemidef
    cases hi : invIdx3 i with
    | none =>
      have hEq : Classification.partialTranspose (fullMatterBlock om6.matrix T6 i i) =
          Matrix.of fun p q : Path =>
            match p, q with
            | (0, 0), (0, 0) => (1 / 4 : ℂ)
            | (0, 1), (0, 1) => ((1 / 4 : ℝ) : ℂ)
            | (0, 1), (1, 0) => (-1 / 5 : ℂ)
            | (1, 0), (0, 1) => (-1 / 5 : ℂ)
            | (1, 0), (1, 0) => ((1 / 4 : ℝ) : ℂ)
            | (1, 1), (1, 1) => (1 / 4 : ℂ)
            | _, _ => 0 := by
        rw [T6_fullMatterBlock]
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
          simp [Classification.partialTranspose, hi]
      rw [hEq]
      exact xstate_pt_posSemidef (by norm_num) (by norm_num)
    | some ri =>
      let a : ℝ := (1 + phase3 ri ri) / 4
      let b : ℝ := (1 - phase3 ri ri) / 4
      have hEq : Classification.partialTranspose (fullMatterBlock om6.matrix T6 i i) =
          Matrix.of fun p q : Path =>
            match p, q with
            | (0, 0), (0, 0) => (1 / 4 : ℂ)
            | (0, 1), (0, 1) => (a : ℂ)
            | (0, 1), (1, 0) => (-1 / 5 : ℂ)
            | (1, 0), (0, 1) => (-1 / 5 : ℂ)
            | (1, 0), (1, 0) => (b : ℂ)
            | (1, 1), (1, 1) => (1 / 4 : ℂ)
            | _, _ => 0 := by
        rw [T6_fullMatterBlock]
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
          simp [Classification.partialTranspose, hi, a, b]
      rw [hEq]
      have ha : 0 < a := by
        dsimp only [a]; fin_cases ri <;> simp [phase3] <;> nlinarith [hs3, hs3_pos]
      have hdet : 0 ≤ a * b - 1 / 25 := by
        dsimp only [a, b]; fin_cases ri <;> simp [phase3] <;>
          (have : s3 ^ 2 = 3 := hs3; nlinarith)
      exact xstate_pt_posSemidef ha hdet

/-- Exact `Case II` failed A-cut & B-cut witnesses on `T₆` at `(c₀, (0, 0))`! -/
private lemma ctx6_caseII_failed_cuts :
    HasFailedTerminalACutMinor ctx6.T (compOf H6 H6_hermitian) (compOf H6 H6_hermitian (0, 0)) (0, 0) ∧
    HasFailedTerminalBCutMinor ctx6.T (compOf H6 H6_hermitian) (compOf H6 H6_hermitian (0, 0)) (0, 0) := by
  have hNe : (A3 0 0 : ℂ) * (C3 0 0 : ℂ) ≠ 0 := by
    exact_mod_cast A3_00_mul_C3_00_ne_zero
  refine ⟨⟨1, 0, (0, 1), (1, 0), (0, 0), (0, 0), rfl, rfl, ?_⟩,
          ⟨1, 0, (1, 0), (0, 1), (0, 0), (0, 0), rfl, rfl, ?_⟩⟩
  · simp only [ctx6, T6, Matrix.of_apply, invIdx3, Prod.mk.injEq, Fin.isValue,
      zero_ne_one, one_ne_zero, and_self, and_false, false_and, ite_true, ite_false,
      mul_zero, sub_zero]
    exact hNe
  · simp only [ctx6, T6, Matrix.of_apply, invIdx3, Prod.mk.injEq, Fin.isValue,
      zero_ne_one, one_ne_zero, and_self, and_false, false_and, ite_true, ite_false,
      mul_zero, sub_zero, mul_comm]
    exact hNe

/-- Exact partial transpose of the coherent output `Φ_{T₆}(ρ₆)`! -/
private def ptCoh6 : PMat :=
  Matrix.of fun p q =>
    match p, q with
    | (0, 0), (0, 0) => (1 / 4 : ℂ)
    | (0, 1), (0, 1) => (((1 / 4 : ℝ) + s3 / 8 : ℝ) : ℂ)
    | (0, 1), (1, 0) => (-1 / 5 : ℂ)
    | (1, 0), (0, 1) => (-1 / 5 : ℂ)
    | (1, 0), (1, 0) => (((1 / 4 : ℝ) - s3 / 8 : ℝ) : ℂ)
    | (1, 1), (1, 1) => (1 / 4 : ℂ)
    | _, _ => 0

private lemma ctx6_coherent_pt_eq :
    Classification.partialTranspose
      (partialTraceRight (ctx6.T * (ctx6.ω.matrix ⊗ₖ rho6) * ctx6.Tᴴ)) = ptCoh6 := by
  change Classification.partialTranspose
      (partialTraceRight (T6 * (om6.matrix ⊗ₖ rho6) * T6ᴴ)) = ptCoh6
  rw [r3_3B3_partialTraceRight_eq_sum_fullMatterBlock]
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [Classification.partialTranspose, Matrix.sum_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, rho6_apply,
    Prod.mk.injEq, Fin.isValue, zero_ne_one, one_ne_zero,
    and_self, and_false, false_and, or_self, or_false, or_true, ite_true, ite_false]
  simp only [T6_fullMatterBlock, Matrix.of_apply, invIdx3, phase3, ptCoh6]
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    (simp; try ring)

private lemma ptCoh6_hermitian : ptCoh6.IsHermitian := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp [ptCoh6, Matrix.conjTranspose_apply]

private lemma ptCoh6_trace : ptCoh6.trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two, ptCoh6,
    Matrix.of_apply]
  push_cast; ring

/-- Exact eigenvalues of `ptCoh6`: `1/4, 1/4, (1/4) + √139/40, (1/4) - √139/40`! -/
private def ptCoh6Eigs : Path → ℝ
  | (0, 0) => 1 / 4
  | (0, 1) => 1 / 4 + Real.sqrt 139 / 40
  | (1, 0) => 1 / 4 - Real.sqrt 139 / 40
  | (1, 1) => 1 / 4

private lemma ptCoh6_charpoly :
    ptCoh6.charpoly = ∏ i : Path, (Polynomial.X - Polynomial.C (ptCoh6Eigs i : ℂ)) := by
  let e : Path ≃ Fin 4 :=
    { toFun := fun | (0, 0) => 0 | (0, 1) => 1 | (1, 0) => 2 | (1, 1) => 3
      invFun := fun | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1)
      left_inv := fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  have hReidx : ptCoh6.charpoly = (ptCoh6.reindex e e).charpoly :=
    (Matrix.charpoly_reindex e ptCoh6).symm
  rw [hReidx]
  have hDet : (ptCoh6.reindex e e).charpoly =
      (Polynomial.X - Polynomial.C (1 / 4 : ℂ)) *
      ((Polynomial.X - Polynomial.C (((1 / 4 : ℝ) + s3 / 8 : ℝ) : ℂ)) *
        (Polynomial.X - Polynomial.C (((1 / 4 : ℝ) - s3 / 8 : ℝ) : ℂ)) -
        Polynomial.C ((1 / 25 : ℝ) : ℂ)) *
      (Polynomial.X - Polynomial.C (1 / 4 : ℂ)) := by
    rw [Matrix.charpoly, Matrix.charmatrix]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, e, ptCoh6]
    have hSq : Polynomial.C (-1 / 5 : ℂ) ^ 2 = Polynomial.C (1 / 25 : ℂ) := by
      rw [← Polynomial.C_pow]; congr 1; norm_num
    ring_nf
    rw [hSq]
  rw [hDet]
  have hProd : (∏ i : Path, (Polynomial.X - Polynomial.C (ptCoh6Eigs i : ℂ))) =
      (Polynomial.X - Polynomial.C (1 / 4 : ℂ)) *
      ((Polynomial.X - Polynomial.C ((1 / 4 + Real.sqrt 139 / 40 : ℝ) : ℂ)) *
        (Polynomial.X - Polynomial.C ((1 / 4 - Real.sqrt 139 / 40 : ℝ) : ℂ))) *
      (Polynomial.X - Polynomial.C (1 / 4 : ℂ)) := by
    simp only [Fintype.prod_prod_type, Fin.prod_univ_two, ptCoh6Eigs]
    push_cast; ring
  rw [hProd]
  congr 1; congr 1
  have hDiff : (Polynomial.X - Polynomial.C (((1 / 4 : ℝ) + s3 / 8 : ℝ) : ℂ)) *
        (Polynomial.X - Polynomial.C (((1 / 4 : ℝ) - s3 / 8 : ℝ) : ℂ)) -
        Polynomial.C ((1 / 25 : ℝ) : ℂ) =
      (Polynomial.X - Polynomial.C ((1 / 4 + Real.sqrt 139 / 40 : ℝ) : ℂ)) *
        (Polynomial.X - Polynomial.C ((1 / 4 - Real.sqrt 139 / 40 : ℝ) : ℂ)) := by
    have h139 : ((Real.sqrt 139 : ℝ) : ℂ) ^ 2 = 139 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 139)
    have h3 : ((s3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast hs3
    have hId : Polynomial.C (((1 / 4 : ℝ) + s3 / 8 : ℝ) : ℂ) *
          Polynomial.C (((1 / 4 : ℝ) - s3 / 8 : ℝ) : ℂ) - Polynomial.C ((1 / 25 : ℝ) : ℂ) =
        Polynomial.C ((1 / 4 + Real.sqrt 139 / 40 : ℝ) : ℂ) *
          Polynomial.C ((1 / 4 - Real.sqrt 139 / 40 : ℝ) : ℂ) := by
      rw [← Polynomial.C_mul, ← Polynomial.C_sub, ← Polynomial.C_mul]
      congr 1; push_cast; ring_nf; rw [h3, h139]; ring
    have hSum : Polynomial.C (((1 / 4 : ℝ) + s3 / 8 : ℝ) : ℂ) +
          Polynomial.C (((1 / 4 : ℝ) - s3 / 8 : ℝ) : ℂ) =
        Polynomial.C ((1 / 4 + Real.sqrt 139 / 40 : ℝ) : ℂ) +
          Polynomial.C ((1 / 4 - Real.sqrt 139 / 40 : ℝ) : ℂ) := by
      rw [← Polynomial.C_add, ← Polynomial.C_add]; congr 1; push_cast; ring
    calc (Polynomial.X - Polynomial.C (((1 / 4 : ℝ) + s3 / 8 : ℝ) : ℂ)) *
            (Polynomial.X - Polynomial.C (((1 / 4 : ℝ) - s3 / 8 : ℝ) : ℂ)) -
            Polynomial.C ((1 / 25 : ℝ) : ℂ)
        = Polynomial.X ^ 2 -
            (Polynomial.C (((1 / 4 : ℝ) + s3 / 8 : ℝ) : ℂ) +
              Polynomial.C (((1 / 4 : ℝ) - s3 / 8 : ℝ) : ℂ)) * Polynomial.X +
            (Polynomial.C (((1 / 4 : ℝ) + s3 / 8 : ℝ) : ℂ) *
              Polynomial.C (((1 / 4 : ℝ) - s3 / 8 : ℝ) : ℂ) - Polynomial.C ((1 / 25 : ℝ) : ℂ)) := by ring
      _ = Polynomial.X ^ 2 -
            (Polynomial.C ((1 / 4 + Real.sqrt 139 / 40 : ℝ) : ℂ) +
              Polynomial.C ((1 / 4 - Real.sqrt 139 / 40 : ℝ) : ℂ)) * Polynomial.X +
            (Polynomial.C ((1 / 4 + Real.sqrt 139 / 40 : ℝ) : ℂ) *
              Polynomial.C ((1 / 4 - Real.sqrt 139 / 40 : ℝ) : ℂ)) := by rw [hSum, hId]
      _ = (Polynomial.X - Polynomial.C ((1 / 4 + Real.sqrt 139 / 40 : ℝ) : ℂ)) *
            (Polynomial.X - Polynomial.C ((1 / 4 - Real.sqrt 139 / 40 : ℝ) : ℂ)) := by ring
  exact hDiff

private lemma ptCoh6_negativity_eq :
    negativity ptCoh6 = (Real.sqrt 139 - 10) / 40 := by
  rw [negativity_of_charpoly ptCoh6 ptCoh6_hermitian ptCoh6_trace ptCoh6Eigs ptCoh6_charpoly]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ptCoh6Eigs]
  have h139_gt10 : (10 : ℝ) < Real.sqrt 139 := by
    have h1 : (10 : ℝ) ^ 2 < 139 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 139), Real.sqrt_nonneg 139]
  have hPos1 : -(1 / 4 : ℝ) ≤ 0 := by norm_num
  have hPos2 : -(1 / 4 + Real.sqrt 139 / 40 : ℝ) ≤ 0 := by linarith
  have hNeg3 : (0 : ℝ) ≤ -(1 / 4 - Real.sqrt 139 / 40 : ℝ) := by linarith
  rw [max_eq_left hPos1, max_eq_left hPos2, max_eq_right hNeg3]
  ring

private lemma ptCoh6_thresholdCompatible :
    thresholdCompatible .pos (negativity ptCoh6) (1 / 100) (1 / 1000) := by
  change (1 / 100 : ℝ) + (1 / 1000 : ℝ) < negativity ptCoh6
  rw [ptCoh6_negativity_eq]
  -- (1/100 + 1/1000) < (√139 - 10) / 40  ↔  261 / 25 < √139  ↔  261² = 68121 < 86875 = 625 * 139!
  have h139_sq : Real.sqrt 139 ^ 2 = 139 := Real.sq_sqrt (by norm_num)
  have h139_nn : 0 ≤ Real.sqrt 139 := Real.sqrt_nonneg 139
  nlinarith

/-- **Formal Lean 4 `QuantumContext`-Only Impossibility / Necessity Theorem for `3B3_C2`:**
Exhibits an explicit `B = Fin 3` witness `(ctx, H, hH, c₀, ρ, k₀)` satisfying ALL `QuantumContext (Fin 3)`
axioms, strict-B2 `hKern`, `|c₀| ≥ 3`, `hEqA`, `hEqB`, `Case II` (`HasFailedTerminalACutMinor ∧
HasFailedTerminalBCutMinor`), `Cell3B3_C2_NONZERO_PHASE_PPT_DIAG`, `ρ.PosSemidef`, and `ρ.trace = 1`,
YET whose exact coherent output negativity equals `(√139 - 10) / 40 > 1/100 + 1/1000`, satisfying
`thresholdCompatible .pos (negativity (PT (Φ_T(ρ)))) (1/100) (1/1000)`. -/
theorem quantum_strict_b2_r3_3b3_cell2_no_quantumContext_only_closure :
    ∃ (ctx : QuantumContext (Fin 3))
      (H : CMatrix (Bus (Fin 3)) (Bus (Fin 3))) (hH : H.IsHermitian)
      (c₀ : GraphComp H hH)
      (ρ : CMatrix (Bus (Fin 3)) (Bus (Fin 3))) (k₀ : Bus (Fin 3)),
      (∀ i, H i i = 0) ∧ H ≠ 0 ∧
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
      3 ≤ (compSet H hH c₀).card ∧
      (∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d)) ∧
      (∀ a d : Qubit, ctx.ω.matrix (a, 0) (d, 0) = ctx.ω.matrix (a, 1) (d, 1)) ∧
      HasFailedTerminalACutMinor ctx.T (compOf H hH) c₀ k₀ ∧
      HasFailedTerminalBCutMinor ctx.T (compOf H hH) c₀ k₀ ∧
      Cell3B3_C2_NONZERO_PHASE_PPT_DIAG ctx H ρ ∧
      ρ.PosSemidef ∧ ρ.trace = 1 ∧
      negativity (Classification.partialTranspose
        (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))) = (Real.sqrt 139 - 10) / 40 ∧
      thresholdCompatible .pos
        (negativity (Classification.partialTranspose
          (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))))
        (1 / 100) (1 / 1000) := by
  refine ⟨ctx6, H6, H6_hermitian, compOf H6 H6_hermitian (0, 0), rho6, (0, 0),
    H6_diag, H6_ne_zero, T6_hKern, H6_comp_card_ge3, om6_hEqA, om6_hEqB,
    ctx6_caseII_failed_cuts.1, ctx6_caseII_failed_cuts.2, ctx6_in_cell2,
    rho6_posSemidef, rho6_trace, ?_, ?_⟩
  · rw [ctx6_coherent_pt_eq, ptCoh6_negativity_eq]
  · rw [ctx6_coherent_pt_eq]; exact ptCoh6_thresholdCompatible

end CountermodelT6

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3SaturatedOrbit3B3Cell2Close

/-! ## Short-Name Top-Level Exports (`SixBirdsQGGR.Verdict`, Single-Line `#print axioms`) -/

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQuantumContext
open HeadlineShadowGQFTExclusion hiding localLiftA_apply localLiftB_apply
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3Uncond
open HeadlineShadowGQuantumB2R3PrefixMatter3B3
open HeadlineShadowGQuantumB2R3PairAppend3B3 HeadlineShadowGQuantumB2R3SaturatedOrbit3B3
open HeadlineShadowGQuantumB2R3SaturatedOrbit3B3FinitePartition
open HeadlineShadowGQuantumB2R3SaturatedOrbit3B3Cell1Laws
open HeadlineShadowGQuantumB2R3SaturatedOrbit3B3Cell2Close

/-- **Exact Arbitrary-`|B|` Cell 2 Output Decomposition (`Φ_T(ρ) = D_ρ + Tr(H ρ) • A_T`):** -/
theorem b2r3_3b3_cell2_fullOutput_decomp {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (r₀ s₀ : Qubit × B) (hPivot : H r₀ s₀ ≠ 0)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef)
    (hC2 : Cell3B3_C2_NONZERO_PHASE_PPT_DIAG ctx H ρ) :
    let A_T := (H r₀ s₀)⁻¹ • fullMatterBlock ctx.ω.matrix ctx.T s₀ r₀
    let D_ρ := ∑ i : Qubit × B, ρ i i • fullMatterBlock ctx.ω.matrix ctx.T i i
    partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) = D_ρ + (H * ρ).trace • A_T ∧
    A_T.IsHermitian ∧ A_T.trace = 0 ∧ A_T ≠ 0 ∧
    (Classification.partialTranspose D_ρ).PosSemidef :=
  r3_3B3_cell2_fullOutput_eq_diagSum_add_trace_smul_phase ctx H hH hDiag hKern r₀ s₀ hPivot ρ hρ hC2

/-- **Unconditional Arbitrary-`|B|` Cell 2 Closure when `(H * ρ).trace = 0`:** -/
theorem b2r3_3b3_cell2_trace_zero_close {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef)
    (hNative : partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) =
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix)
    (hC2 : Cell3B3_C2_NONZERO_PHASE_PPT_DIAG ctx H ρ)
    (hTr0 : (H * ρ).trace = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  r3_3B3_cell2_trace_zero_not_gie m ctx H hH hDiag hNe hKern ρ hρ hNative hC2 hTr0

/-- **Exact `hC2` Cell 2 Closure when `Fintype.card B = 2` (Zero `hSliceA`/`hSliceB`, Zero Callbacks):** -/
theorem b2r3_3b3_cell2_cardB_two_close {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (hCardB : Fintype.card B = 2)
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
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix) :
    ∀ (p : List (LocalLetter B)) (ℓ : LocalLetter B) (suf : List (LocalLetter B)),
      w = p ++ ℓ :: suf → Is3B3PairWord ctx p → ¬ Is3B3PairWord ctx (p ++ [ℓ]) →
      ∀ (c : GraphComp H hH) (k : Qubit × B),
        HasFailedTerminalACutMinor ctx.T (compOf H hH) c k →
        HasFailedTerminalBCutMinor ctx.T (compOf H hH) c k →
        Cell3B3_C2_NONZERO_PHASE_PPT_DIAG ctx H ρ →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  fun _ _ _ _ _ _ _ _ _ _ _ =>
    b2r3_3b3_cardB_two_not_gie hCardB m ctx H hH hDiag hNe hKern c₀ hCard hEqA hEqB w hLeg hTerm
      ρ hρ hNative

/-- **Exact `hC3` Cell 3 Closure when `Fintype.card B = 2` (Zero `hSliceA`/`hSliceB`, Zero Callbacks):** -/
theorem b2r3_3b3_cell3_cardB_two_close {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (hCardB : Fintype.card B = 2)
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
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix) :
    ∀ (p : List (LocalLetter B)) (ℓ : LocalLetter B) (suf : List (LocalLetter B)),
      w = p ++ ℓ :: suf → Is3B3PairWord ctx p → ¬ Is3B3PairWord ctx (p ++ [ℓ]) →
      ∀ (c : GraphComp H hH) (k : Qubit × B),
        HasFailedTerminalACutMinor ctx.T (compOf H hH) c k →
        HasFailedTerminalBCutMinor ctx.T (compOf H hH) c k →
        Cell3B3_C3_NONZERO_PHASE_NONPPT_DIAG ctx H ρ →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  fun _ _ _ _ _ _ _ _ _ _ _ =>
    b2r3_3b3_cardB_two_not_gie hCardB m ctx H hH hDiag hNe hKern c₀ hCard hEqA hEqB w hLeg hTerm
      ρ hρ hNative

/-- **Formal Lean 4 `QuantumContext`-Only Impossibility Theorem for `3B3_C2` (`T₆` on `B = Fin 3`):**
Proves `Is3B3LegalWord ctx w` is strictly necessary to close `3B3_C2_NONZERO_PHASE_PPT_DIAG`
(or to refute `¬ HasTerminalZeroPhaseEdge3B3`). -/
theorem b2r3_3b3_cell2_no_ctx_only_close :
    ∃ (ctx : QuantumContext (Fin 3))
      (H : CMatrix (Qubit × Fin 3) (Qubit × Fin 3)) (hH : H.IsHermitian)
      (c₀ : GraphComp H hH)
      (ρ : CMatrix (Qubit × Fin 3) (Qubit × Fin 3)) (k₀ : Qubit × Fin 3),
      (∀ i, H i i = 0) ∧ H ≠ 0 ∧
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
      3 ≤ (compSet H hH c₀).card ∧
      (∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d)) ∧
      (∀ a d : Qubit, ctx.ω.matrix (a, 0) (d, 0) = ctx.ω.matrix (a, 1) (d, 1)) ∧
      HasFailedTerminalACutMinor ctx.T (compOf H hH) c₀ k₀ ∧
      HasFailedTerminalBCutMinor ctx.T (compOf H hH) c₀ k₀ ∧
      Cell3B3_C2_NONZERO_PHASE_PPT_DIAG ctx H ρ ∧
      ρ.PosSemidef ∧ ρ.trace = 1 ∧
      negativity (Classification.partialTranspose
        (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))) = (Real.sqrt 139 - 10) / 40 ∧
      thresholdCompatible .pos
        (negativity (Classification.partialTranspose
          (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))))
        (1 / 100) (1 / 1000) :=
  quantum_strict_b2_r3_3b3_cell2_no_quantumContext_only_closure

end SixBirdsQGGR.Verdict
