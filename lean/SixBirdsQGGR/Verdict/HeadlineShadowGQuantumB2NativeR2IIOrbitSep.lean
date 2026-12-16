import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IISectorMargin
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1SepClockBoundary
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGISupportRed

/-!
# Orbit-Transport Rigidity, Direct Extracted `StrictIIContextData` Adapter, and Exact Backward
Sector-Separator Equivalence for `V2.V.ROWS.Q.2.II`

Under `WAVE-20261201-R2-II-ORBIT-TRANSPORT-SECTOR-SEPARATION-NEON`
(`ROUTE-B2-R2-II-ORBIT-TRANSPORT-SECTOR-SEPARATION`), this strictly additive Lean 4 module
builds directly on verified Module #138 (`HeadlineShadowGQuantumB2NativeR2IISectorMargin.lean`),
Module #132 (`HeadlineShadowGQuantumB2NativeR1SepClockBoundary.lean`), Module #128
(`HeadlineShadowGQuantumB2NativeR2IISandwichMargin.lean`), and Module #125
(`HeadlineShadowGQuantumB2NativeR1PositiveCone.lean`) over an arbitrary finite nonempty bus `B`:

1. **Section 1 — Direct Extracted `StrictIIContextData` Adapter (Eliminates `hStrictII_data` Completely!):**
   - Fixes Module #138's model-wrapper coverage defect (`L1704`, which omitted `ctx.T = reindexedCircuit`)
     by constructing `StrictIIContextData ctx` directly on the extracted literal context from
     `quantum_shadow_dichotomy` (`¬ IsDiagonalB1 ctx`) + `ctx_reached_comparison_matter_sign_all_bus`
     (`ComponentsClose.lean:1856`) + `involutionExt` (`IGGISupportRed.lean:1448`).

2. **Section 2 — Exact Backward Separator Equivalence (`not_sectorDiagBudget_iff_exists_signedOrbit_separator`):**
   - For any reached-sign sector `{i : Label B // f i = s}` with `sectorH H f s ≠ 0`, `b(v) ≠ 0`,
     and `∀ i, 0 ≤ a_s(v) i`, proves the exact bidirectional (`↔`) Hahn–Banach separation equivalence:
     failure of `SectorDiagBudgetHolds ctx S H f s v` holds **IF AND ONLY IF** there exists a probability
     vector `λ` and scalar `τ` such that the single Hermitian sector input
       `X := sectorBoundaryInput H f s λ σ τ = diag(λ) - (σ τ / Tr(H_s²)) H_s`
     has nonnegative population readouts AND positive matter marginals throughout the ENTIRE signed
     orbit `SignedWordSubgroup S`, while its terminal shifted test is strictly negative
     (`∑ i, λ i * a_s(v) i - τ * |b(v)| < 0`)!

3. **Section 3 — Spelling-Independent Primal-Orbit Cross-Fibre Exclusion (`TDAlphabet`) & Zero-Phase Closure:**
   - Isolates `TDAlphabet ctx := {ctx.T, sharedTemporalOp ctx.LA ctx.LB}` (completely independent of
     temporal spelling!) inside `FullSignedAlphabet ctx wordLetters temporalLetters`.
   - Proves `primal_orbit_contains_fibre_crossUnits_ppt` and `primal_orbit_contains_fibre_crossUnits_contradicts_npt`:
     if all cross-fibre matrix units `|x⟩⟨w|` (`x ∈ orthCompl (coordSubspace {k₀})`, `w ∈ coordSubspace {k₀}`)
     lie in `primalFullOrbit ctx (TDAlphabet ctx)`, then EVERY one-site terminal circuit `wordLetters`
     transports `coordSubspace {k₀}` along a singleton coordinate-subspace path, forcing exact PPT on
     output label `k₀` and contradicting any NPT label-`k₀` block **regardless of temporal spelling**!
   - Proves `sectorDiagBudgetHolds_of_zeroPhaseResponse` (unconditional zero-phase-response closure).

4. **Section 4 — Clean Model-Level Master Return With ZERO `hStrictII_data`:**
   - Exports `quantum_model_strict_b2_r2_ii_orbitSep_not_gie` scoping EVERY hypothesis strictly to
     the actual extracted literal context (`ctx.T = reindexedCircuit m e m.core.word`) at literal
     `1 / 100, 1 / 1000`!
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIOrbitSep

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR1PositiveCone
open HeadlineShadowGQuantumB2NativeR1SepClockBoundary
open HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil
open HeadlineShadowGQuantumB2NativeR2IGGISupportRed
open HeadlineShadowGQuantumB2NativeR2IISandwichMargin
open HeadlineShadowGQuantumB2NativeR2IISectorMargin
open HeadlineShadowGQuantumB2NativeR1JointOrbitPTShift
open HeadlineShadowGQuantumB2NativeR2IGGIComparisonCone
open HeadlineShadowGQuantumB2R3EqEqFibreElim
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

private abbrev Label (B : Type) := Qubit × B
local notation "Matter" => CMatrix Path Path
local notation "QMat" => CMatrix Qubit Qubit
local notation "BusMat" B => CMatrix (Qubit × B) (Qubit × B)
local notation "Gate" B => CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))
local notation "Vec" B => Whole (Qubit × B) → ℂ

/-! ## Section 1: Direct Extracted `StrictIIContextData` Adapter (Eliminates `hStrictII_data`!) -/

section ExtractedAdapter

/-- **Direct Extracted `StrictIIContextData` Constructor (Eliminates `hStrictII_data` Completely!):**
On ANY actual extracted literal context (`hT : ctx.T = reindexedCircuit m e m.core.word`) lying in
the strict branch of `quantum_shadow_dichotomy` (`hNotB1 : ¬ IsDiagonalB1 ctx`), constructs a full
`StrictIIContextData ctx` directly via `quantum_shadow_dichotomy`,
`ctx_reached_comparison_matter_sign_all_bus`, and `involutionExt`! -/
theorem extracted_strictII_context_data
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (hNotB1 : ¬ IsDiagonalB1 ctx) :
    Nonempty (StrictIIContextData ctx) := by
  obtain ⟨H, hH, hd, hn, _, hk, _⟩ := (quantum_shadow_dichotomy ctx).resolve_left hNotB1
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
  exact ⟨{
    H := H
    hH := hH
    hd := hd
    hn := hn
    hk := hk
    f := f
    hf := hf
    hOppBus := hOpp
    Ktilde := Ktilde
    hKh := hKth
    hKsq := hKtsq
    hComm := hKtcomm
    hCompare := hCmp'
  }⟩

end ExtractedAdapter

/-! ## Section 2: Exact Backward Separator Equivalence (`not_sectorDiagBudget_iff_exists_signedOrbit_separator`) -/

section BackwardSeparator

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
/-- **Exact Trace Pairing of `diag(p_full) + c • H` Against `sectorBoundaryInput H f s lam σ τ`:**
Whenever `H` is Hermitian with zero diagonal and `sectorH H f s ≠ 0`,
`Tr((diag(p_full) + c • H) * sectorBoundaryInput H f s lam σ τ) = ∑_{i : f i = s} p_full i * lam i - τ * (σ * c)`! -/
theorem trace_diag_add_smul_H_mul_sectorBoundaryInput
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (f : Label B → ℂ) (s : ℂ) (hHsNe : sectorH H f s ≠ 0)
    (p_full : Label B → ℝ) (c : ℝ)
    (lam : {i : Label B // f i = s} → ℝ) (σ τ : ℝ) :
    ((Matrix.diagonal (fun i => (p_full i : ℂ)) + (c : ℂ) • H) *
        sectorBoundaryInput H f s lam σ τ).trace =
      (((∑ i : {i : Label B // f i = s}, p_full i.1 * lam i) - τ * (σ * c) : ℝ) : ℂ) := by
  let E_H : BusMat B := embedSectorPhase H f s
  have hEhH : E_H.IsHermitian := embedSectorPhase_isHermitian hH f s
  have hEhNe : E_H ≠ 0 := embedSectorPhase_ne_zero_of_sectorH_ne_zero hHsNe
  have hTrEhNe : (E_H * E_H).trace ≠ 0 :=
    trace_mul_self_ne_zero_of_isHermitian_ne_zero hEhH hEhNe
  have hDiag_diag :
      (Matrix.diagonal (fun i => (p_full i : ℂ)) * embedSectorDiag f s lam).trace =
        ((∑ i : {i : Label B // f i = s}, p_full i.1 * lam i : ℝ) : ℂ) := by
    simp only [embedSectorDiag, Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag_apply,
      Matrix.diagonal_apply_eq, Complex.ofReal_sum, Complex.ofReal_mul]
    calc
      (∑ i : Label B, (p_full i : ℂ) * if h : f i = s then (lam ⟨i, h⟩ : ℂ) else 0)
          = ∑ i : Label B, if h : f i = s then (p_full i : ℂ) * (lam ⟨i, h⟩ : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : f i = s <;> simp [hi]
      _ = ∑ i ∈ Finset.univ.filter (fun i : Label B => f i = s),
            if h : f i = s then (p_full i : ℂ) * (lam ⟨i, h⟩ : ℂ) else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : f i = s <;> simp [hi]
      _ = ∑ i : {i : Label B // f i = s}, (p_full i.1 : ℂ) * (lam i : ℂ) := by
            refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => congrArg Subtype.val h)
              (fun b _ => ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, by simp⟩)
              (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
  have hDiag_phase : (Matrix.diagonal (fun i => (p_full i : ℂ)) * E_H).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, E_H, embedSectorPhase]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : f i = s <;> simp [hi, hd i]
  have hH_diag : (H * embedSectorDiag f s lam).trace = 0 := by
    simp only [embedSectorDiag, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
    refine Finset.sum_eq_zero fun i _ => by simp [hd i]
  have hH_phase : (H * E_H).trace = (E_H * E_H).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, E_H, embedSectorPhase]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : f i = s <;> by_cases hj : f j = s <;> simp [hi, hj]
  unfold sectorBoundaryInput
  change ((Matrix.diagonal (fun i => (p_full i : ℂ)) + (c : ℂ) • H) *
    (embedSectorDiag f s lam - ((σ * τ : ℝ) : ℂ) • (((E_H * E_H).trace)⁻¹ • E_H))).trace = _
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul,
    hDiag_diag, hDiag_phase, hH_diag, hH_phase,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hInv : (E_H * E_H).trace⁻¹ * (E_H * E_H).trace = 1 := inv_mul_cancel₀ hTrEhNe
  push_cast
  calc
    ((∑ i : {i : Label B // f i = s}, (p_full i.1 : ℂ) * (lam i : ℂ)) -
        ((σ : ℂ) * (τ : ℂ)) * ((E_H * E_H).trace⁻¹ * 0)) +
      ((c : ℂ) * 0 - (c : ℂ) * (((σ : ℂ) * (τ : ℂ)) * ((E_H * E_H).trace⁻¹ * (E_H * E_H).trace)))
        = (∑ i : {i : Label B // f i = s}, (p_full i.1 : ℂ) * (lam i : ℂ)) -
            (c : ℂ) * ((σ : ℂ) * (τ : ℂ)) * ((E_H * E_H).trace⁻¹ * (E_H * E_H).trace) := by ring
    _ = (∑ i : {i : Label B // f i = s}, (p_full i.1 : ℂ) * (lam i : ℂ)) -
            (τ : ℂ) * ((σ : ℂ) * (c : ℂ)) := by rw [hInv]; ring

/-- **Signed-Orbit Sector Separator Predicate (`IsSignedOrbitSeparator`):**
For a reached-sign sector `{i : Label B // f i = s}` with `b := (v† terminalPT(H / Tr H²) v).re`,
`σ := if 0 < b then 1 else -1`, and `a i := 11/1000 + (v† terminalPT(E_{i,i}) v).re`,
a pair `(lam, τ)` is a **signed-orbit separator** over `S` when:
1. `lam` is a probability vector on `{i // f i = s}` (`0 ≤ lam i`, `∑ i, lam i = 1`),
2. The single Hermitian sector input `X := sectorBoundaryInput H f s lam σ τ` has
   - nonnegative population readouts `0 ≤ (compressedEffect ω W j * X).trace.re` for EVERY `W ∈ SignedWordSubgroup S` and `j`, AND
   - nonnegative PSD-matter readouts `0 ≤ (compressedMatterEffect ω W M * X).trace.re` for EVERY `W ∈ SignedWordSubgroup S` and `M.PosSemidef`
     (equivalently `(partialTraceRight (W * (ω ⊗ X) * Wᴴ)).PosSemidef` throughout `SignedWordSubgroup S`!),
3. While its terminal shifted test is strictly negative: `∑ i, lam i * a i - τ * |b| < 0`! -/
def IsSignedOrbitSeparator (ctx : QuantumContext B) (S : Set (Gate B))
    (H : BusMat B) (f : Label B → ℂ) (s : ℂ) (v : Path → ℂ)
    (lam : {i : Label B // f i = s} → ℝ) (τ : ℝ) : Prop :=
  let a : {i : Label B // f i = s} → ℝ := fun i =>
    (11 / 1000 : ℝ) + (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v)).re
  let b : ℝ := (star v ⬝ᵥ (terminalPT ctx (((H * H).trace)⁻¹ • H) *ᵥ v)).re
  let σ : ℝ := if 0 < b then 1 else -1
  let X : BusMat B := sectorBoundaryInput H f s lam σ τ
  (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧
  (∀ W : Gate B, SignedWordSubgroup S W →
    (∀ j : Label B, 0 ≤ (compressedEffect ctx.ω.matrix W j * X).trace.re) ∧
    (∀ M : Matter, M.PosSemidef → 0 ≤ (compressedMatterEffect ctx.ω.matrix W M * X).trace.re)) ∧
  (∑ i, lam i * a i) - τ * |b| < 0

/-- **Exact Terminal Shifted-Test Identity for a Separator `X = sectorBoundaryInput H f s lam σ τ`:**
For any unit vector `v` (`∑ p, star (v p) * v p = 1`) and simplex `lam` (`∑ i, lam i = 1`),
`(v† (terminalPT ctx X + (11/1000) • 1) v).re = ∑ i, lam i * a i - τ * |b|`! -/
theorem terminalPT_quadForm_sectorBoundaryInput_eq (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (s : ℂ) (hHsNe : sectorH H f s ≠ 0)
    (v : Path → ℂ) (hv : ∑ p : Path, star (v p) * v p = 1)
    (lam : {i : Label B // f i = s} → ℝ) (hSum : ∑ i, lam i = 1) (τ : ℝ) :
    let a : {i : Label B // f i = s} → ℝ := fun i =>
      (11 / 1000 : ℝ) + (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v)).re
    let b : ℝ := (star v ⬝ᵥ (terminalPT ctx (((H * H).trace)⁻¹ • H) *ᵥ v)).re
    let σ : ℝ := if 0 < b then 1 else -1
    (star v ⬝ᵥ ((terminalPT ctx (sectorBoundaryInput H f s lam σ τ) +
        ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)) *ᵥ v)).re =
      (∑ i, lam i * a i) - τ * |b| := by
  dsimp only
  set b : ℝ := (star v ⬝ᵥ (terminalPT ctx (((H * H).trace)⁻¹ • H) *ᵥ v)).re
  set σ : ℝ := if 0 < b then 1 else -1
  have hTPT_add (X Y : BusMat B) : terminalPT ctx (X + Y) = terminalPT ctx X + terminalPT ctx Y := by
    have hM : terminalMatter ctx (X + Y) = terminalMatter ctx X + terminalMatter ctx Y := by
      unfold terminalMatter
      have hK : ctx.ω.matrix ⊗ₖ (X + Y) = ctx.ω.matrix ⊗ₖ X + ctx.ω.matrix ⊗ₖ Y := by
        ext ⟨p1, i1⟩ ⟨p2, i2⟩; simp [Matrix.kroneckerMap_apply, mul_add]
      rw [hK, Matrix.mul_add, Matrix.add_mul]
      ext p q; simp [partialTraceRight, Matrix.add_apply, Finset.sum_add_distrib]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [terminalPT, Classification.partialTranspose, hM]
  have hTPT_smul (c : ℂ) (X : BusMat B) : terminalPT ctx (c • X) = c • terminalPT ctx X := by
    have hM : terminalMatter ctx (c • X) = c • terminalMatter ctx X := by
      unfold terminalMatter
      rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
      ext p q; simp [partialTraceRight, Matrix.smul_apply, Finset.mul_sum]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [terminalPT, Classification.partialTranspose, hM]
  have hTPT_sub (X Y : BusMat B) : terminalPT ctx (X - Y) = terminalPT ctx X - terminalPT ctx Y := by
    have hEq : X - Y = X + (-1 : ℂ) • Y := by ext i j; simp [sub_eq_add_neg]
    rw [hEq, hTPT_add, hTPT_smul]; ext p q; simp [sub_eq_add_neg]
  have hTPT_sum (tS : Finset {i : Label B // f i = s}) (F : {i : Label B // f i = s} → BusMat B) :
      terminalPT ctx (∑ i ∈ tS, F i) = ∑ i ∈ tS, terminalPT ctx (F i) := by
    induction tS using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      simpa using hTPT_smul 0 (0 : BusMat B)
    | @insert a t' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hTPT_add, ih]
  have hPhaseEq := terminalPT_embedSectorPhase_eq ctx H hH hd hn hk f s hHsNe
  have hvv : star v ⬝ᵥ v = 1 := by simpa [dotProduct, Pi.star_apply] using hv
  have hExpand :
      terminalPT ctx (sectorBoundaryInput H f s lam σ τ) =
        (∑ i : {i : Label B // f i = s},
            ((lam i : ℝ) : ℂ) • terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ))) -
          (((σ * τ : ℝ) : ℂ) • terminalPT ctx (((H * H).trace)⁻¹ • H)) := by
    unfold sectorBoundaryInput
    rw [hTPT_sub, hTPT_smul, hPhaseEq, embedSectorDiag_eq_sum, hTPT_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => hTPT_smul _ _
  rw [hExpand, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_sum,
    dotProduct_smul, dotProduct_smul, hvv, smul_eq_mul, smul_eq_mul, mul_one,
    Complex.add_re, Complex.sub_re, Complex.re_sum, Complex.ofReal_re]
  have hDiagTerm :
      (∑ i : {i : Label B // f i = s},
          (star v ⬝ᵥ ((((lam i : ℝ) : ℂ) • terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ))) *ᵥ v)).re) =
        ∑ i : {i : Label B // f i = s},
          lam i * (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ)) *ᵥ v)).re := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hPhaseTerm :
      ((((σ * τ : ℝ) : ℂ) * (star v ⬝ᵥ (terminalPT ctx (((H * H).trace)⁻¹ • H) *ᵥ v))).re) =
        τ * |b| := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change (σ * τ) * b = τ * |b|
    by_cases hb : 0 < b
    · simp only [σ, if_pos hb, abs_of_pos hb]; ring
    · simp only [σ, if_neg hb, abs_of_nonpos (le_of_not_gt hb)]; ring
  rw [hDiagTerm, hPhaseTerm]
  have hSumA :
      (∑ i : {i : Label B // f i = s},
          lam i * ((11 / 1000 : ℝ) +
            (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v)).re)) =
        (∑ i : {i : Label B // f i = s},
            lam i * (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v)).re) +
          (11 / 1000 : ℝ) := by
    calc
      (∑ i : {i : Label B // f i = s},
          lam i * ((11 / 1000 : ℝ) +
            (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v)).re))
          = (∑ i : {i : Label B // f i = s}, lam i * (11 / 1000 : ℝ)) +
            (∑ i : {i : Label B // f i = s},
              lam i * (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v)).re) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i : {i : Label B // f i = s}, lam i) * (11 / 1000 : ℝ) +
            (∑ i : {i : Label B // f i = s},
              lam i * (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v)).re) := by
            rw [← Finset.sum_mul]
      _ = (∑ i : {i : Label B // f i = s},
            lam i * (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v)).re) +
          (11 / 1000 : ℝ) := by rw [hSum, one_mul]; ring
  linarith

/-- **EXACT BACKWARD SEPARATOR EQUIVALENCE (`not_sectorDiagBudget_iff_exists_signedOrbit_separator`):**
For any reached-sign sector `{i : Label B // f i = s}` with `S ⊆ ctx.G`, `ctx.T ∈ S`,
`sectorH H f s ≠ 0`, `b ≠ 0`, and nonnegative shifted label diagonals `∀ i, 0 ≤ a i`,
failure of `SectorDiagBudgetHolds ctx S H f s v` is **EXACTLY EQUIVALENT (`↔`)** to the existence
of a single Hermitian signed-orbit separator `X = sectorBoundaryInput H f s lam σ τ`! -/
theorem not_sectorDiagBudget_iff_exists_signedOrbit_separator (ctx : QuantumContext B)
    (S : Set (Gate B)) (hS : S ⊆ ctx.G) (hTmemS : ctx.T ∈ S)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (s : ℂ) (hHsNe : sectorH H f s ≠ 0)
    (v : Path → ℂ)
    (hbNe : (star v ⬝ᵥ (terminalPT ctx (((H * H).trace)⁻¹ • H) *ᵥ v)).re ≠ 0)
    (haNN : ∀ i : {i : Label B // f i = s},
      0 ≤ (11 / 1000 : ℝ) + (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v)).re) :
    ¬ SectorDiagBudgetHolds ctx S H f s v ↔
      ∃ (lam : {i : Label B // f i = s} → ℝ) (τ : ℝ),
        IsSignedOrbitSeparator ctx S H f s v lam τ := by
  set a : {i : Label B // f i = s} → ℝ := fun i =>
    (11 / 1000 : ℝ) + (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v)).re
  set b : ℝ := (star v ⬝ᵥ (terminalPT ctx (((H * H).trace)⁻¹ • H) *ᵥ v)).re
  set σ : ℝ := if 0 < b then 1 else -1
  let BSet : Set ({i : Label B // f i = s} → ℝ) :=
    if 0 < b then posBudgetSet ctx S H f s else negBudgetSet ctx S H f s
  have hAbsB : 0 < |b| := abs_pos.mpr hbNe
  have hSigmaB : σ * b = |b| := by
    by_cases hb : 0 < b
    · simp [σ, if_pos hb, abs_of_pos hb]
    · simp [σ, if_neg hb, abs_of_nonpos (le_of_not_gt hb)]
  obtain ⟨hPosNe, hNegNe⟩ := posBudgetSet_and_negBudgetSet_nonempty ctx S hTmemS H hH hd hn hk f s
  have hBNe : BSet.Nonempty := by
    by_cases hb : 0 < b
    · simpa [BSet, if_pos hb] using hPosNe
    · simpa [BSet, if_neg hb] using hNegNe
  have hBNN : BSet ⊆ nonnegOrthant {i : Label B // f i = s} := by
    by_cases hb : 0 < b
    · simpa [BSet, if_pos hb] using posBudgetSet_subset_nonnegOrthant_of_diag_zero ctx S H hd f s
    · simpa [BSet, if_neg hb] using negBudgetSet_subset_nonnegOrthant_of_diag_zero ctx S H hd f s
  let q : {i : Label B // f i = s} → ℝ := fun i => a i / |b|
  have hBudgetIff : SectorDiagBudgetHolds ctx S H f s v ↔ q ∈ closedBudgetCone BSet := by
    unfold SectorDiagBudgetHolds
    constructor
    · intro hB
      by_cases hb : 0 < b
      · have h1 := hB.2.1 ⟨hb, hHsNe⟩
        have hEqQ : (fun i : {i : Label B // f i = s} =>
            ((11 / 1000 : ℝ) +
              (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v)).re) / b) = q := by
          ext i; simp only [q, a, abs_of_pos hb]
        rw [hEqQ] at h1
        simpa [BSet, if_pos hb] using h1
      · have hbNeg : b < 0 := lt_of_le_of_ne (le_of_not_gt hb) hbNe
        have h1 := hB.2.2 ⟨hbNeg, hHsNe⟩
        have hEqQ : (fun i : {i : Label B // f i = s} =>
            ((11 / 1000 : ℝ) +
              (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v)).re) / (-b)) = q := by
          ext i; simp only [q, a, abs_of_neg hbNeg]
        rw [hEqQ] at h1
        simpa [BSet, if_neg hb] using h1
    · intro hMem
      refine ⟨fun _ => haNN, fun ⟨hb, _⟩ => ?_, fun ⟨hbNeg, _⟩ => ?_⟩
      · have hb' : 0 < b := hb
        have hEqQ : (fun i : {i : Label B // f i = s} =>
            ((11 / 1000 : ℝ) +
              (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v)).re) / b) = q := by
          ext i; simp only [q, a, abs_of_pos hb']
        rw [hEqQ]
        simpa [BSet, if_pos hb'] using hMem
      · have hbNeg' : b < 0 := hbNeg
        have hNotPos : ¬ 0 < b := not_lt.mpr hbNeg'.le
        have hEqQ : (fun i : {i : Label B // f i = s} =>
            ((11 / 1000 : ℝ) +
              (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v)).re) / (-b)) = q := by
          ext i; simp only [q, a, abs_of_neg hbNeg']
        rw [hEqQ]
        simpa [BSet, if_neg hNotPos] using hMem
  have hBddBelow (lam : {i : Label B // f i = s} → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
      BddBelow ((fun g : {i : Label B // f i = s} → ℝ => ∑ i, lam i * g i) '' BSet) := by
    refine ⟨0, ?_⟩
    rintro y ⟨g, hg, rfl⟩
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (hBNN hg i)
  have hDotQ (lam : {i : Label B // f i = s} → ℝ) :
      (∑ i, lam i * q i) * |b| = ∑ i, lam i * a i := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [q]
    have hNe : |b| ≠ 0 := hAbsB.ne'
    field_simp [hNe]
  rw [hBudgetIff, mem_closedBudgetCone_iff_prob_dot_ge_sInf BSet hBNe hBNN q]
  push_neg
  constructor
  · -- Forward: failed closedBudgetCone → explicit signed-orbit separator (lam, τ)
    rintro ⟨lam, hlam, hSum, hLt⟩
    let τ : ℝ := ((∑ i, lam i * q i) + boundaryParam BSet lam) / 2
    have hqLtτ : ∑ i, lam i * q i < τ := by dsimp only [τ]; linarith
    have hτLtBdry : τ < boundaryParam BSet lam := by dsimp only [τ]; linarith
    have hτPos : 0 < τ := lt_of_le_of_lt
      (Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (div_nonneg (haNN i) hAbsB.le)) hqLtτ
    have hτLeG : ∀ g ∈ BSet, τ ≤ ∑ i, lam i * g i := fun g hg =>
      le_trans hτLtBdry.le (csInf_le (hBddBelow lam hlam) ⟨g, hg, rfl⟩)
    -- Helper proving nonnegative trace pairing for any effect E = diag(p_full) + c • H with ReadoutConeEntry!
    have hPairNN (p_full : Label B → ℝ) (c : ℝ) (hpNN : ∀ i, 0 ≤ p_full i)
        (hEntry : ReadoutConeEntry ctx S H f s (fun i => p_full i.1) c) :
        0 ≤ ((Matrix.diagonal (fun i => (p_full i : ℂ)) + (c : ℂ) • H) *
              sectorBoundaryInput H f s lam σ τ).trace.re := by
      rw [trace_diag_add_smul_H_mul_sectorBoundaryInput H hH hd f s hHsNe p_full c lam σ τ,
        Complex.ofReal_re]
      by_cases hsc : 0 < σ * c
      · let g : {i : Label B // f i = s} → ℝ := fun i => p_full i.1 / (σ * c)
        have hgMem : g ∈ BSet := by
          by_cases hb : 0 < b
          · simp only [BSet, if_pos hb, posBudgetSet, Set.mem_setOf_eq]
            have hcPos : 0 < c := by simpa [σ, if_pos hb] using hsc
            exact ⟨fun i => p_full i.1, c, hcPos, hEntry, by ext i; simp [g, σ, if_pos hb]⟩
          · simp only [BSet, if_neg hb, negBudgetSet, Set.mem_setOf_eq]
            have hcNeg : c < 0 := by
              have : 0 < (-1 : ℝ) * c := by simpa [σ, if_neg hb] using hsc
              linarith
            exact ⟨fun i => p_full i.1, c, hcNeg, hEntry, by ext i; simp [g, σ, if_neg hb]⟩
        have hLe := hτLeG g hgMem
        have hMul := mul_le_mul_of_nonneg_right hLe hsc.le
        have hRHS : (∑ i : {i : Label B // f i = s}, lam i * g i) * (σ * c) =
            ∑ i : {i : Label B // f i = s}, p_full i.1 * lam i := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [g]
          have hNe : σ * c ≠ 0 := hsc.ne'
          rw [mul_assoc, div_mul_cancel₀ _ hNe, mul_comm]
        linarith
      · have hscLe : σ * c ≤ 0 := le_of_not_gt hsc
        have hSumNN : 0 ≤ ∑ i : {i : Label B // f i = s}, p_full i.1 * lam i :=
          Finset.sum_nonneg fun i _ => mul_nonneg (hpNN i.1) (hlam i)
        have hNeg : τ * (σ * c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτPos.le hscLe
        linarith
    refine ⟨lam, τ, hlam, hSum, fun W hW => ⟨fun j => ?_, fun M hM => ?_⟩, ?_⟩
    · obtain ⟨p_full, c, hpNN, hEq, _⟩ :=
        signedWord_popEffect_decomp ctx S (fun _ hw => hS hw) H hH hd hn hk hW j
      have hEntry : ReadoutConeEntry ctx S H f s (fun i => p_full i.1) c := by
        refine ⟨W, hW, Or.inl ⟨j, ?_⟩⟩
        ext i1 i2
        have hE := congrFun (congrFun hEq i1.1) i2.1
        simp only [Matrix.submatrix_apply, hE, Matrix.add_apply, Matrix.diagonal_apply,
          Matrix.smul_apply, smul_eq_mul, sectorSliceMatrix, sectorH, Subtype.ext_iff]
      rw [hEq]
      exact hPairNN p_full c hpNN hEntry
    · obtain ⟨p_full, c, hpNN, hEq, _⟩ :=
        signedWord_matterEffect_decomp ctx S (fun _ hw => hS hw) H hH hd hn hk hW M hM
      have hEntry : ReadoutConeEntry ctx S H f s (fun i => p_full i.1) c := by
        refine ⟨W, hW, Or.inr ⟨M, hM, ?_⟩⟩
        ext i1 i2
        have hE := congrFun (congrFun hEq i1.1) i2.1
        simp only [Matrix.submatrix_apply, hE, Matrix.add_apply, Matrix.diagonal_apply,
          Matrix.smul_apply, smul_eq_mul, sectorSliceMatrix, sectorH, Subtype.ext_iff]
      rw [hEq]
      exact hPairNN p_full c hpNN hEntry
    · have hMul := mul_lt_mul_of_pos_right hqLtτ hAbsB
      rw [hDotQ lam] at hMul
      linarith
  · -- Backward: explicit signed-orbit separator (lam, τ) → failed closedBudgetCone!
    rintro ⟨lam, τ, hlam, hSum, hOrbitNN, hTermNeg⟩
    refine ⟨lam, hlam, hSum, ?_⟩
    have hqLtτ : ∑ i, lam i * q i < τ := by
      have h1 : (∑ i, lam i * q i) * |b| < τ * |b| := by rw [hDotQ lam]; linarith
      exact lt_of_mul_lt_mul_right h1 hAbsB.le
    have hτLeBdry : τ ≤ boundaryParam BSet lam := by
      refine le_csInf (hBNe.image _) ?_
      rintro _ ⟨g, hg, rfl⟩
      -- Unpack g ∈ BSet to obtain W ∈ SignedWordSubgroup S and (p, c) with σ * c > 0!
      have hUnpack : ∃ (p : {i : Label B // f i = s} → ℝ) (c : ℝ),
          0 < σ * c ∧ ReadoutConeEntry ctx S H f s p c ∧ g = fun i => p i / (σ * c) := by
        by_cases hb : 0 < b
        · simp only [BSet, if_pos hb, posBudgetSet, Set.mem_setOf_eq] at hg
          obtain ⟨p, c, hcPos, hE, rfl⟩ := hg
          exact ⟨p, c, by simpa [σ, if_pos hb] using hcPos, hE, by ext i; simp [σ, if_pos hb]⟩
        · simp only [BSet, if_neg hb, negBudgetSet, Set.mem_setOf_eq] at hg
          obtain ⟨p, c, hcNeg, hE, rfl⟩ := hg
          exact ⟨p, c, by simp [σ, if_neg hb]; linarith, hE, by ext i; simp [σ, if_neg hb]⟩
      obtain ⟨p, c, hscPos, ⟨W, hW, hObs⟩, rfl⟩ := hUnpack
      -- Compute trace pairing of the realizing effect against X = sectorBoundaryInput H f s lam σ τ
      have hPair : 0 ≤ (∑ i : {i : Label B // f i = s}, p i * lam i) - τ * (σ * c) := by
        have hSubMatch (E : BusMat B) (p_full : Label B → ℝ) (c_full : ℝ)
            (hFull : E = Matrix.diagonal (fun i => (p_full i : ℂ)) + (c_full : ℂ) • H)
            (hSec : E.submatrix Subtype.val Subtype.val = sectorSliceMatrix (sectorH H f s) p c)
            (hNN : 0 ≤ (E * sectorBoundaryInput H f s lam σ τ).trace.re) :
            0 ≤ (∑ i : {i : Label B // f i = s}, p i * lam i) - τ * (σ * c) := by
          have hpEq : ∀ i : {i : Label B // f i = s}, p_full i.1 = p i := by
            intro i
            have h1 := congrFun (congrFun hSec i) i
            simp only [Matrix.submatrix_apply, hFull, Matrix.add_apply, Matrix.diagonal_apply_eq,
              Matrix.smul_apply, smul_eq_mul, hd i.1, mul_zero, add_zero, sectorSliceMatrix,
              sectorH] at h1
            exact Complex.ofReal_injective h1
          have hcEq : c_full = c := by
            obtain ⟨i1, i2, hNe⟩ : ∃ i1 i2 : {i : Label B // f i = s}, sectorH H f s i1 i2 ≠ 0 := by
              by_contra hall; push_neg at hall; exact hHsNe (Matrix.ext hall)
            have h12 : i1 ≠ i2 := fun hEq => by subst hEq; exact hNe (by simp [sectorH, hd i1.1])
            have h12Val : i1.1 ≠ i2.1 := fun hVal => h12 (Subtype.ext hVal)
            have h1 := congrFun (congrFun hSec i1) i2
            simp only [Matrix.submatrix_apply, hFull, Matrix.add_apply, Matrix.diagonal_apply,
              if_neg h12Val, if_neg h12, zero_add, Matrix.smul_apply, smul_eq_mul,
              sectorSliceMatrix] at h1
            change (c_full : ℂ) * sectorH H f s i1 i2 = (c : ℂ) * sectorH H f s i1 i2 at h1
            exact Complex.ofReal_injective (mul_right_cancel₀ hNe h1)
          rw [hFull, trace_diag_add_smul_H_mul_sectorBoundaryInput H hH hd f s hHsNe p_full c_full lam σ τ,
            Complex.ofReal_re, hcEq] at hNN
          have hSumEq : (∑ i : {i : Label B // f i = s}, p_full i.1 * lam i) =
              ∑ i : {i : Label B // f i = s}, p i * lam i :=
            Finset.sum_congr rfl fun i _ => by rw [hpEq i]
          rwa [hSumEq] at hNN
        rcases hObs with ⟨j, hSec⟩ | ⟨M, hM, hSec⟩
        · obtain ⟨p_full, c_full, _, hFull, _⟩ :=
            signedWord_popEffect_decomp ctx S (fun _ hw => hS hw) H hH hd hn hk hW j
          exact hSubMatch _ p_full c_full hFull hSec ((hOrbitNN W hW).1 j)
        · obtain ⟨p_full, c_full, _, hFull, _⟩ :=
            signedWord_matterEffect_decomp ctx S (fun _ hw => hS hw) H hH hd hn hk hW M hM
          exact hSubMatch _ p_full c_full hFull hSec ((hOrbitNN W hW).2 M hM)
      have hRHS : (∑ i : {i : Label B // f i = s}, lam i * (p i / (σ * c))) * (σ * c) =
          ∑ i : {i : Label B // f i = s}, p i * lam i := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hNe : σ * c ≠ 0 := hscPos.ne'
        rw [mul_assoc, div_mul_cancel₀ _ hNe, mul_comm]
      have hMul : τ * (σ * c) ≤ (∑ i : {i : Label B // f i = s}, lam i * (p i / (σ * c))) * (σ * c) := by
        rw [hRHS]; linarith
      exact le_of_mul_le_mul_right hMul hscPos
    exact lt_of_lt_of_le hqLtτ hτLeBdry

/-- **Positive Matter Marginal Readout Property of Any Signed-Orbit Separator:**
For every `W ∈ SignedWordSubgroup S`, every separator `X = sectorBoundaryInput H f s lam σ τ`
produces a genuinely **PSD** transported matter marginal `partialTraceRight (W * (ω ⊗ X) * Wᴴ) ⪰ 0`! -/
theorem signedOrbitSeparator_matterMarginal_posSemidef (ctx : QuantumContext B)
    (S : Set (Gate B)) (H : BusMat B) (hH : H.IsHermitian)
    (f : Label B → ℂ) (s : ℂ) (v : Path → ℂ)
    (lam : {i : Label B // f i = s} → ℝ) (τ : ℝ)
    (hSep : IsSignedOrbitSeparator ctx S H f s v lam τ)
    {W : Gate B} (hW : SignedWordSubgroup S W) :
    let b : ℝ := (star v ⬝ᵥ (terminalPT ctx (((H * H).trace)⁻¹ • H) *ᵥ v)).re
    let σ : ℝ := if 0 < b then 1 else -1
    (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ sectorBoundaryInput H f s lam σ τ) * Wᴴ)).PosSemidef := by
  dsimp only
  set b : ℝ := (star v ⬝ᵥ (terminalPT ctx (((H * H).trace)⁻¹ • H) *ᵥ v)).re
  set σ : ℝ := if 0 < b then 1 else -1
  let X : BusMat B := sectorBoundaryInput H f s lam σ τ
  have hXH : X.IsHermitian := by
    have hDiagH : (embedSectorDiag f s lam).IsHermitian := by
      rw [Matrix.IsHermitian]; ext i j
      simp only [embedSectorDiag, Matrix.conjTranspose_apply]
      by_cases hij : j = i
      · subst hij; by_cases hi : f j = s <;> simp [hi]
      · simp [hij, Ne.symm hij]
    have hEsH : (embedSectorPhase H f s).IsHermitian := embedSectorPhase_isHermitian hH f s
    have hTrReal : star (embedSectorPhase H f s * embedSectorPhase H f s).trace =
        (embedSectorPhase H f s * embedSectorPhase H f s).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hEsH.eq]
    have hPhaseH : (((embedSectorPhase H f s * embedSectorPhase H f s).trace)⁻¹ •
        embedSectorPhase H f s).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_inv₀, hTrReal, hEsH.eq]
    unfold X sectorBoundaryInput
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, hDiagH.eq, hPhaseH.eq]
  let ρM : Matter := partialTraceRight (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ)
  have hρH : ρM.IsHermitian := by
    rw [Matrix.IsHermitian]; ext p q
    simp only [ρM, partialTraceRight, Matrix.conjTranspose_apply, star_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hFullH : (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker,
        ctx.ω.positive.1.eq, hXH.eq, Matrix.mul_assoc]
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hFullH.eq (p, j)) (q, j)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hρH, fun u => ?_⟩
  let M : Matter := Matrix.vecMulVec u (star u)
  have hM : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext p q; simp [M, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm], fun z => ?_⟩
    have hDot : star z ⬝ᵥ M.mulVec z = star (star u ⬝ᵥ z) * (star u ⬝ᵥ z) := by
      simp only [M, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [hDot, Complex.nonneg_iff]
    set c := star u ⬝ᵥ z
    exact ⟨by simp [Complex.mul_re]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _),
      by simp [Complex.mul_im]; ring⟩
  have hTrEq : (compressedMatterEffect ctx.ω.matrix W M * X).trace = star u ⬝ᵥ ρM.mulVec u := by
    rw [compressedMatterEffect_trace_duality]
    change (M * ρM).trace = star u ⬝ᵥ ρM.mulVec u
    simp only [M, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hReNN : 0 ≤ (star u ⬝ᵥ ρM.mulVec u).re := by
    rw [← hTrEq]
    exact (hSep.2.2.1 W hW).2 M hM
  have hIm0 : (star u ⬝ᵥ ρM.mulVec u).im = 0 := by
    have hConj : star (star u ⬝ᵥ ρM.mulVec u) = star u ⬝ᵥ ρM.mulVec u := by
      simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Pi.star_apply, star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      have hE := congrFun (congrFun hρH.eq p) q
      simp only [Matrix.conjTranspose_apply] at hE
      rw [hE]; ring
    have hI := congrArg Complex.im hConj
    simp only [Complex.star_def, Complex.conj_im] at hI
    linarith
  exact Complex.le_def.mpr ⟨hReNN, hIm0.symm⟩

end BackwardSeparator

/-! ## Section 3: Spelling-Independent Primal-Orbit Cross-Fibre Exclusion & Zero-Phase Closure -/

section SpellingIndependentPrimalOrbit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **Spelling-Independent `TDAlphabet`:**
Contains ONLY `ctx.T` and the product temporal operator `D = sharedTemporalOp ctx.LA ctx.LB` —
completely independent of how `temporalLetters` factors `D`! -/
def TDAlphabet (ctx : QuantumContext B) : Set (Gate B) :=
  { W | W = ctx.T ∨ W = sharedTemporalOp ctx.LA ctx.LB }

theorem TDAlphabet_subset_full (ctx : QuantumContext B)
    (wordLetters temporalLetters : List (LocalLetter B)) :
    TDAlphabet ctx ⊆ FullSignedAlphabet ctx wordLetters temporalLetters := by
  rintro W (rfl | rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

omit [Nonempty B] in
private lemma localCircuit_append (l₁ l₂ : List (LocalLetter B)) :
    localCircuit (l₁ ++ l₂) = localCircuit l₂ * localCircuit l₁ := by
  induction l₁ with
  | nil => simp [localCircuit]
  | cons a s ih =>
    simp only [List.cons_append, localCircuit, ih, Matrix.mul_assoc]

omit [Nonempty B] in
private lemma localCircuit_take_succ (word : List (LocalLetter B)) (t : Fin word.length) :
    localCircuit (word.take (t.val + 1)) = (word.get t).toMatrix * localCircuit (word.take t.val) := by
  have hTake : word.take (t.val + 1) = word.take t.val ++ [word.get t] := by
    rw [List.take_add_one, List.getElem?_eq_getElem t.isLt]
    simp [List.get_eq_getElem]
  rw [hTake, localCircuit_append]
  simp [localCircuit]

private lemma localCircuit_mem_signedWordSubgroup (ctx : QuantumContext B)
    (wordLetters temporalLetters : List (LocalLetter B))
    (sub : List (LocalLetter B)) (hSub : ∀ l ∈ sub, l ∈ wordLetters) :
    SignedWordSubgroup (FullSignedAlphabet ctx wordLetters temporalLetters) (localCircuit sub) := by
  induction sub with
  | nil => simpa [localCircuit] using SignedWordSubgroup.one
  | cons a s ih =>
    simp only [localCircuit]
    refine SignedWordSubgroup.mul (ih fun l hl => hSub l (List.mem_cons_of_mem a hl)) ?_
    exact SignedWordSubgroup.gen (Or.inr (Or.inr (Or.inl ⟨a, hSub a List.mem_cons_self, rfl⟩)))

omit [Nonempty B] in
/-- For any unitary `g` (`gᴴ * g = 1`) and any input label `k₀ : Label B`, the transported
4D fibre `(coordSubspace {k₀}).map g.mulVecLin` has `1 ≤ Module.finrank ℂ (medCoeffSpan …)`! -/
private lemma one_le_finrank_medCoeffSpan_of_unitary_singleton (g : Gate B) (hg : gᴴ * g = 1)
    (k₀ : Label B) :
    1 ≤ Module.finrank ℂ
      (medCoeffSpan ((coordSubspace ({k₀} : Finset (Label B))).map g.mulVecLin)) := by
  let e₀ : Vec B := Pi.single ((0, 0), k₀) (1 : ℂ)
  have he₀Mem : e₀ ∈ coordSubspace ({k₀} : Finset (Label B)) := by
    intro p k hk
    have hne : ((p, k) : Whole (Label B)) ≠ ((0, 0), k₀) := fun h =>
      hk (Finset.mem_singleton.mpr (congrArg Prod.snd h))
    exact Pi.single_eq_of_ne hne _
  let v : Vec B := g *ᵥ e₀
  have hvMem : v ∈ (coordSubspace ({k₀} : Finset (Label B))).map g.mulVecLin :=
    Submodule.mem_map_of_mem he₀Mem
  have hvNe : v ≠ 0 := by
    intro h0
    have h1 := congrArg (gᴴ *ᵥ ·) h0
    simp only [v, Matrix.mulVec_mulVec, hg, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    have h2 := congrFun h1 ((0, 0), k₀)
    simp [e₀] at h2
  obtain ⟨⟨p₀, k₁⟩, hpk⟩ : ∃ x : Whole (Label B), v x ≠ 0 := by
    by_contra hall; push_neg at hall; exact hvNe (funext hall)
  let cVec : Label B → ℂ := fun k => v (p₀, k)
  have hcMem : cVec ∈ medCoeffSpan ((coordSubspace ({k₀} : Finset (Label B))).map g.mulVecLin) :=
    Submodule.subset_span ⟨v, hvMem, p₀, rfl⟩
  have hcNe : cVec ≠ 0 := fun h0 => hpk (congrFun h0 k₁)
  have hPos : 0 < Module.finrank ℂ
      (medCoeffSpan ((coordSubspace ({k₀} : Finset (Label B))).map g.mulVecLin)) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨cVec, hcMem⟩, fun h0 => hcNe (congrArg Subtype.val h0)⟩
  omega

/-- **SPELLING-INDEPENDENT PRIMAL-ORBIT CROSS-FIBRE PPT THEOREM (`TDAlphabet`):**
If ALL cross-fibre matrix units `|x⟩⟨w|` (`x ∈ orthCompl (coordSubspace {k₀})`,
`w ∈ coordSubspace {k₀}`) lie in the spelling-independent primal orbit `primalFullOrbit ctx (TDAlphabet ctx)`,
then for **EVERY** one-site local circuit `wordLetters` with `localCircuit wordLetters = ctx.T`
(`∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G`) and **EVERY** temporal spelling, the terminal label-`k₀`
matter output `terminalMatter ctx (Matrix.single k₀ k₀ 1)` is **EXACTLY PPT**! -/
theorem primal_orbit_contains_fibre_crossUnits_ppt (ctx : QuantumContext B)
    (wordLetters temporalLetters : List (LocalLetter B))
    (hWord : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hTemp : ∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G)
    (hT : localCircuit wordLetters = ctx.T)
    (k₀ : Label B)
    (hCrossUnits :
      ∀ x ∈ orthCompl (coordSubspace ({k₀} : Finset (Label B))),
      ∀ w ∈ coordSubspace ({k₀} : Finset (Label B)),
        Matrix.vecMulVec x (star w) ∈ primalFullOrbit ctx (TDAlphabet ctx)) :
    (Classification.partialTranspose (terminalMatter ctx (Matrix.single k₀ k₀ (1 : ℂ)))).PosSemidef := by
  let S_full := FullSignedAlphabet ctx wordLetters temporalLetters
  have hSubG : S_full ⊆ ctx.G := FullSignedAlphabet_subset_G ctx wordLetters temporalLetters hWord hTemp
  have hTDLe : primalFullOrbit ctx (TDAlphabet ctx) ≤ primalFullOrbit ctx S_full :=
    primalFullOrbit_mono ctx (TDAlphabet_subset_full ctx wordLetters temporalLetters)
  have hRankOne :
      ∀ x ∈ orthCompl (coordSubspace ({k₀} : Finset (Label B))),
      ∀ w ∈ coordSubspace ({k₀} : Finset (Label B)),
        Matrix.vecMulVec x (star w) ∈ primalFullOrbit ctx S_full :=
    fun x hx w hw => hTDLe (hCrossUnits x hx w hw)
  have hDimE : Module.finrank ℂ (coordSubspace ({k₀} : Finset (Label B))) = 4 * 1 := by
    rw [finrank_coordSubspace, Finset.card_singleton]
  -- For EVERY prefix index i : Fin (wordLetters.length + 1), extract its unique singleton label k i!
  have hPrefixSingleton : ∀ i : Fin (wordLetters.length + 1),
      ∃ ki : Label B,
        (coordSubspace ({k₀} : Finset (Label B))).map
            (localCircuit (wordLetters.take i.val)).mulVecLin =
          coordSubspace ({ki} : Finset (Label B)) := by
    intro i
    let g_i : Gate B := localCircuit (wordLetters.take i.val)
    have hgMem : SignedWordSubgroup S_full g_i :=
      localCircuit_mem_signedWordSubgroup ctx wordLetters temporalLetters (wordLetters.take i.val)
        (fun l hl => List.mem_of_mem_take hl)
    have hgUnit : g_iᴴ * g_i = 1 :=
      (ctx.hG_unit g_i
        (HeadlineShadowGQuantumB2NativeR2IISectorMargin.signedWordSubgroup_subset_G ctx hSubG hgMem)).1
    have hCoeff : 1 ≤ Module.finrank ℂ
        (medCoeffSpan ((coordSubspace ({k₀} : Finset (Label B))).map g_i.mulVecLin)) :=
      one_le_finrank_medCoeffSpan_of_unitary_singleton g_i hgUnit k₀
    obtain ⟨S_i, hCard, hEq⟩ :=
      fullOrbit_primal_rankOne_transported_coordSubspace ctx hSubG hDimE hRankOne hgMem hCoeff
    obtain ⟨ki, rfl⟩ := Finset.card_eq_one.mp hCard
    exact ⟨ki, hEq⟩
  choose k hk using hPrefixSingleton
  -- Note k 0 = k₀ (since take 0 = [], localCircuit [] = 1)!
  have hk0 : k 0 = k₀ := by
    have h0 := hk 0
    simp only [Fin.val_zero, List.take_zero, localCircuit] at h0
    have hMap1 : (coordSubspace ({k₀} : Finset (Label B))).map (1 : Gate B).mulVecLin =
        coordSubspace ({k₀} : Finset (Label B)) := by
      ext v
      simp only [Submodule.mem_map, Matrix.mulVecLin_apply, Matrix.one_mulVec, exists_eq_right]
    rw [hMap1] at h0
    by_contra hne
    let e₀ : Vec B := Pi.single ((0, 0), k₀) (1 : ℂ)
    have he₀ : e₀ ∈ coordSubspace ({k₀} : Finset (Label B)) := by
      intro p m hm
      have hneq : ((p, m) : Whole (Label B)) ≠ ((0, 0), k₀) := fun h =>
        hm (Finset.mem_singleton.mpr (congrArg Prod.snd h))
      exact Pi.single_eq_of_ne hneq _
    rw [h0] at he₀
    have hZero := he₀ (0, 0) k₀ (by simp [Ne.symm hne])
    simp [e₀] at hZero
  -- Verify singleton coordinate-subspace transport path along wordLetters!
  have hPath : ∀ t : Fin wordLetters.length,
      (coordSubspace ({k t.castSucc} : Finset (Label B))).map (wordLetters.get t).toMatrix.mulVecLin ≤
        coordSubspace ({k t.succ} : Finset (Label B)) := by
    intro t
    rw [← hk t.castSucc, ← hk t.succ]
    change ((coordSubspace ({k₀} : Finset (Label B))).map
        (localCircuit (wordLetters.take t.val)).mulVecLin).map (wordLetters.get t).toMatrix.mulVecLin ≤
      (coordSubspace ({k₀} : Finset (Label B))).map
        (localCircuit (wordLetters.take (t.val + 1))).mulVecLin
    rw [← Submodule.map_comp, localCircuit_take_succ wordLetters t]
    have hComp : (wordLetters.get t).toMatrix.mulVecLin.comp
        (localCircuit (wordLetters.take t.val)).mulVecLin =
        ((wordLetters.get t).toMatrix * localCircuit (wordLetters.take t.val)).mulVecLin := by
      ext v x
      simp
    rw [hComp]
  have hPPT := transported_subspace_r1_path_unitary_ppt ctx wordLetters k hT hWord hPath
  rwa [hk0] at hPPT

/-- **SPELLING-INDEPENDENT PRIMAL-ORBIT CROSS-FIBRE NPT CONTRADICTION (`TDAlphabet`):**
Mechanizes Codex's exact spelling-independent exclusion of `T6_nat_NPT` (and every analogous NPT
witness): if cross-fibre matrix units `|x⟩⟨w|` lie in `primalFullOrbit ctx (TDAlphabet ctx)` while
label `k₀` has an NPT terminal block, `False` follows for EVERY one-site terminal spelling and
EVERY temporal spelling! -/
theorem primal_orbit_contains_fibre_crossUnits_contradicts_npt (ctx : QuantumContext B)
    (wordLetters temporalLetters : List (LocalLetter B))
    (hWord : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hTemp : ∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G)
    (hT : localCircuit wordLetters = ctx.T)
    (k₀ : Label B)
    (hCrossUnits :
      ∀ x ∈ orthCompl (coordSubspace ({k₀} : Finset (Label B))),
      ∀ w ∈ coordSubspace ({k₀} : Finset (Label B)),
        Matrix.vecMulVec x (star w) ∈ primalFullOrbit ctx (TDAlphabet ctx))
    (hNPT : ¬ (Classification.partialTranspose
      (terminalMatter ctx (Matrix.single k₀ k₀ (1 : ℂ)))).PosSemidef) :
    False :=
  hNPT (primal_orbit_contains_fibre_crossUnits_ppt ctx wordLetters temporalLetters
    hWord hTemp hT k₀ hCrossUnits)

/-- **Unconditional Zero-Phase-Response Closure (`b(v) = 0 ∧ a_s(v) ≥ 0`):** -/
theorem sectorDiagBudgetHolds_of_zeroPhaseResponse (ctx : QuantumContext B) (S : Set (Gate B))
    (H : BusMat B) (f : Label B → ℂ) (s : ℂ) (v : Path → ℂ)
    (hb0 : (star v ⬝ᵥ (terminalPT ctx (((H * H).trace)⁻¹ • H) *ᵥ v)).re = 0)
    (haNN : ∀ i : {i : Label B // f i = s},
      0 ≤ (11 / 1000 : ℝ) + (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v)).re) :
    SectorDiagBudgetHolds ctx S H f s v := by
  refine ⟨fun _ => haNN, fun ⟨hpos, _⟩ => ?_, fun ⟨hneg, _⟩ => ?_⟩
  · rw [hb0] at hpos; exact (lt_irrefl 0 hpos).elim
  · rw [hb0] at hneg; exact (lt_irrefl 0 hneg).elim

end SpellingIndependentPrimalOrbit

/-! ## Section 4: Clean Model-Level Master Return With ZERO `hStrictII_data` -/

section MasterReturn

/-- **LITERAL `.quantum` MODEL-LEVEL STRICT-II MASTER RETURN WITH ZERO `hStrictII_data`:**
Fixes Module #138's overbroad context quantification (`L1704`) completely:
- Extracts `(rest, e, ctx, wordLetters, temporalLetters)` via `quantum_model_to_context_with_temporal_word`,
- Constructs `d : StrictIIContextData ctx` AUTOMATICALLY from `extracted_strictII_context_data`
  (needing ONLY `¬ IsDiagonalB1 ctx` on the actual extracted context — ZERO `hStrictII_data` premise!),
- Scopes EVERY remaining hypothesis strictly to the actual extracted context
  (`ctx.T = reindexedCircuit m e m.core.word`),
- Discharges `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` via ANY of:
  1. **Spelling-Independent `TDAlphabet` Cross-Fibre NPT Contradiction**,
  2. **Unconditional Zero-Phase-Response Closure (`b(v) = 0 ∧ a_s(v) ≥ 0`)**,
  3. **Direct Sector-PSD Closure** (`shiftedMarginPencilSector ... 1 v ⪰ 0 ∧ (-1) v ⪰ 0`, Trigger-2A pivot!),
  4. **Non-Existence of Any Signed-Orbit Sector Separator** (exact backward characterization of `SectorDiagBudgetHolds`)! -/
theorem quantum_model_strict_b2_r2_ii_orbitSep_not_gie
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
    (hOrbitSepExit :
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
          -- Exit 1: Spelling-independent TDAlphabet primal-orbit cross-fibre contradiction
          (∃ k₀ : Label (Fin rest),
            (∀ x ∈ orthCompl (coordSubspace ({k₀} : Finset (Label (Fin rest)))),
             ∀ w ∈ coordSubspace ({k₀} : Finset (Label (Fin rest))),
               Matrix.vecMulVec x (star w) ∈ primalFullOrbit ctx (TDAlphabet ctx)) ∧
            ¬ (Classification.partialTranspose
                (terminalMatter ctx (Matrix.single k₀ k₀ (1 : ℂ)))).PosSemidef)
          ∨
          -- Exit 2: Unconditional zero-phase-response closure (b(v) = 0 and a_s(v) ≥ 0)
          (∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
            (star v ⬝ᵥ (terminalPT ctx (((d.H * d.H).trace)⁻¹ • d.H) *ᵥ v)).re = 0 ∧
            (∀ i : Label (Fin rest),
              0 ≤ (11 / 1000 : ℝ) +
                (star v ⬝ᵥ (terminalPT ctx (Matrix.single i i 1) *ᵥ v)).re))
          ∨
          -- Exit 3: Direct sector-PSD closure (Trigger-2A pivot path)
          (∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
            (shiftedMarginPencilSector ctx d.H d.f 1 v).PosSemidef ∧
            (shiftedMarginPencilSector ctx d.H d.f (-1) v).PosSemidef)
          ∨
          -- Exit 4: Exact backward non-separator closure over FullSignedAlphabet
          (∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
            (∀ i : Label (Fin rest),
              0 ≤ (11 / 1000 : ℝ) +
                (star v ⬝ᵥ (terminalPT ctx (Matrix.single i i 1) *ᵥ v)).re) ∧
            (∀ s : ℂ, (s = 1 ∨ s = -1) →
              sectorH d.H d.f s ≠ 0 →
              (star v ⬝ᵥ (terminalPT ctx (((d.H * d.H).trace)⁻¹ • d.H) *ᵥ v)).re ≠ 0 →
              ¬ ∃ (lam : {i : Label (Fin rest) // d.f i = s} → ℝ) (τ : ℝ),
                IsSignedOrbitSeparator ctx (FullSignedAlphabet ctx wordLetters temporalLetters)
                  d.H d.f s v lam τ))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, wordLetters, temporalLetters, hOrder, hω, hWord, hTemp, hT, hTempCirc,
    hReidx, hOutEq⟩ := quantum_model_to_context_with_temporal_word kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  have hNotB1 := hStrictExtracted rest hrest e ctx wordLetters temporalLetters
    hOrder hω hWord hTemp hT hTempCirc hReidx
  obtain ⟨d⟩ := extracted_strictII_context_data kappa m hB hG hBg e hOrder ctx hω hReidx hNotB1
  have hSubG := FullSignedAlphabet_subset_G ctx wordLetters temporalLetters hWord hTemp
  have hTmemS : ctx.T ∈ FullSignedAlphabet ctx wordLetters temporalLetters := Or.inl rfl
  rcases hOrbitSepExit rest hrest e ctx wordLetters temporalLetters d
      hOrder hω hWord hTemp hT hTempCirc hReidx with
    ⟨k₀, hCross, hNPT⟩ | hZeroPh | hSecPSD | hNoSep
  · exact (primal_orbit_contains_fibre_crossUnits_contradicts_npt ctx wordLetters temporalLetters
      hWord hTemp hT k₀ hCross hNPT).elim
  · refine not_gie_of_strictB2_sector_diag_budget m ctx
      (FullSignedAlphabet ctx wordLetters temporalLetters)
      d.H d.hH d.hd d.hn d.hk d.f d.hf d.Ktilde d.hKh d.hKsq d.hComm d.hCompare
      (m.point.mediator.reindex e) hOutEq.symm fun v hv => ?_
    obtain ⟨hb0, haAll⟩ := hZeroPh v hv
    exact ⟨sectorDiagBudgetHolds_of_zeroPhaseResponse ctx _ d.H d.f 1 v hb0 (fun i => haAll i.1),
           sectorDiagBudgetHolds_of_zeroPhaseResponse ctx _ d.H d.f (-1) v hb0 (fun i => haAll i.1)⟩
  · refine not_gie_of_terminalMatterDual_rankOne_margin m ctx (m.point.mediator.reindex e) hOutEq.symm
      fun v hv => ?_
    rw [terminalMatterDual_pt_rankOne_add_margin_posSemidef_iff_signSectors ctx
      d.H d.hH d.hd d.hn d.hk d.f d.hf d.Ktilde d.hKh d.hKsq d.hComm d.hCompare v]
    exact hSecPSD v hv
  · refine not_gie_of_strictB2_sector_diag_budget m ctx
      (FullSignedAlphabet ctx wordLetters temporalLetters)
      d.H d.hH d.hd d.hn d.hk d.f d.hf d.Ktilde d.hKh d.hKsq d.hComm d.hCompare
      (m.point.mediator.reindex e) hOutEq.symm fun v hv => ?_
    obtain ⟨haAll, hNoSepV⟩ := hNoSep v hv
    have hSecBudget (s : ℂ) (hs : s = 1 ∨ s = -1) :
        SectorDiagBudgetHolds ctx (FullSignedAlphabet ctx wordLetters temporalLetters) d.H d.f s v := by
      by_cases hHs : sectorH d.H d.f s = 0
      · exact ⟨fun _ i => haAll i.1, fun ⟨_, hne⟩ => (hne hHs).elim, fun ⟨_, hne⟩ => (hne hHs).elim⟩
      · by_cases hb : (star v ⬝ᵥ (terminalPT ctx (((d.H * d.H).trace)⁻¹ • d.H) *ᵥ v)).re = 0
        · exact sectorDiagBudgetHolds_of_zeroPhaseResponse ctx _ d.H d.f s v hb (fun i => haAll i.1)
        · by_contra hNotBud
          have hSep := (not_sectorDiagBudget_iff_exists_signedOrbit_separator ctx
            (FullSignedAlphabet ctx wordLetters temporalLetters) hSubG hTmemS
            d.H d.hH d.hd d.hn d.hk d.f s hHs v hb (fun i => haAll i.1)).mp hNotBud
          exact hNoSepV s hs hHs hb hSep
    exact ⟨hSecBudget 1 (Or.inl rfl), hSecBudget (-1) (Or.inr rfl)⟩

end MasterReturn

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIOrbitSep
