import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16FinitePartition

/-!
# Unconditional Whole-Cell `G16_C1_TILTED_B` Structural Theorems (`V2.V.ROWS.Q.3.G16`)

This strictly additive child module imports frozen
`HeadlineShadowGQuantumB2R3G16FinitePartition` with ZERO edits to any frozen upstream
Lean file and establishes four unconditional, zero-callback structural theorems valid across
100% of whole cell `G16_C1_TILTED_B` (`G16Cell_TiltedB ctx`):

1. **`r3_g16_tiltedB_reducedB_spectral_decomp`**:
   The Site-B reduced state `σ := reducedA_r3 ctx.swap.ω.matrix` is non-scalar positive definite
   with strictly distinct positive real eigenvalues `μ₁ > μ₂ > 0` (`μ₁ + μ₂ = 1`), orthogonal
   rank-1 eigenprojectors `P₁, P₂` (`P₁ + P₂ = 1`, `P₁ * P₂ = 0`, `σ = μ₁ • P₁ + μ₂ • P₂`),
   rank-1 transition operator `E₁₂` (`P₁ * E₁₂ * P₂ = E₁₂`, `E₁₂ * E₁₂ᴴ = P₁`, `E₁₂ᴴ * E₁₂ = P₂`),
   and **nonzero** off-diagonal Site-B slice `S₁₂ := sliceA_r3 ctx.ω.matrix E₁₂ ≠ 0`
   (`S₁₂ 0 0 = 0`, `S₁₂ 1 1 = 0`).

2. **`r3_g16_tiltedB_monomial_bob_active_spectral_diag`**:
   Every admitted Bob gate `b` (`localLiftB b ∈ ctx.G`) in `G16Cell_TiltedB ctx` is monomial
   (`b (p, j) (q, i) = if j = π i then V i p q else 0`), preserves `‖H‖`, and on `Active H`
   satisfies `V i = U_b * (α i • P₁ + β i • P₂)` (`α i * star (α i) = 1`, `β i * star (β i) = 1`)
   with global edge-phase signs `ξ₁, ξ₂ ∈ {1, -1}` satisfying
   `star (α u) * α v * H (π u) (π v) = ξ₁ * H u v` and
   `star (β u) * β v * H (π u) (π v) = ξ₂ * H u v`.

3. **`r3_g16_tiltedB_monomial_bob_equal_edge_sign`**:
   Proves **`ξ₁ = ξ₂`** unconditionally across 100% of `G16Cell_TiltedB ctx` (via
   `W := localLiftB b * localLiftA g ∈ ctx.G` on `compSet c × compSet c`,
   `r3_g16_w_compressedEffect_diagonal_of_outside_edge`, and
   `r3_ge3_g16A_exclusion_of_monomialB_and_at_most_two_edge_components` when no outside edge
   exists), hence the eigenbasis phase ratio `γ i := β i * star (α i)` is **constant on every
   connected component of `H`**.

4. **`r3_g16_tiltedB_word_bob_eigenbasis_dichotomy`**:
   **Global Site-B Eigenbasis Dichotomy** across ALL Bob letters in any admitted literal word
   `word` (`localCircuit word = ctx.T`): EITHER
   - **Branch 1 (Phase-Uniform on `Active H`):** every Bob letter `b ∈ word` has constant `γ`
     across all of `Active H`, OR
   - **Branch 2 (Eigenbasis-Permuting on `Active H`):** every Bob letter `b ∈ word` has `U_b`
     permuting `{P₁, P₂}` (`(U_b * P₁ * U_bᴴ = P₁ ∧ U_b * P₂ * U_bᴴ = P₂) ∨
     (U_b * P₁ * U_bᴴ = P₂ ∧ U_b * P₂ * U_bᴴ = P₁)`).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16TiltedStruct

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2 HeadlineShadowGQuantumB2R3G16Close
open HeadlineShadowGQuantumB2R3G16Uncond HeadlineShadowGQuantumB2R3G16CloseAll
open HeadlineShadowGQuantumB2R3G16Master HeadlineShadowGQuantumB2R3G16Complete
open HeadlineShadowGQuantumB2R3G16ShadowSum HeadlineShadowGQuantumB2R3G16AllLargeClose
open HeadlineShadowGQuantumB2R3G16CompleteClose HeadlineShadowGQuantumB2R3G16TiltedUncond
open HeadlineShadowGQuantumB2R3G16MixedEqB HeadlineShadowGQuantumB2R3G16LeafClose
open HeadlineShadowGQuantumB2R3G16OrbitClose HeadlineShadowGQuantumB2R3G16ActualBobOrbit
open HeadlineShadowGQuantumB2R3G16MatchingResidual HeadlineShadowGQuantumB2R3G16MatchingClose
open HeadlineShadowGQuantumB2R3G16FourSupportClose HeadlineShadowGQuantumB2R3G16W3OrbitClose
open HeadlineShadowGQuantumB2R3G16UncondClose HeadlineShadowGQuantumB2R3G16FinitePartition

open private r3_gate_obs_in_L_complex from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full
open private liftA_mem_swap_iff swap_kernel r3_ge3_tilted_split_or_local_empty from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private exists_two_neighbors_in_large_component from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close
open private whole_siteA_transport component_projection_eq from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master
open private qubit_cases from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AllLargeClose
open private tiltedBob_columns from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16TiltedUncond
open private herm_entry_ne_zero from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ActualBobOrbit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "PMat" => CMatrix Path Path
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation "WMat" => CMatrix (Whole M) (Whole M)
local notation:max "Qproj " S:arg => ((1 : QMat) ⊗ₖ mediatorSupportProj S)
local notation:max "Wproj " S:arg => ((1 : PMat) ⊗ₖ mediatorSupportProj S)

/-! ## Section 1: Tilted-B Reduced State Spectral Decomposition & Nonzero Off-Diagonal Slice -/

/-- Bundled spectral eigenbasis of the strictly tilted positive-definite reduced Site-B state
`σ := reducedA_r3 ctx.swap.ω.matrix`. -/
structure TiltedBSpectral (σ : QMat) where
  μ₁ : ℝ
  μ₂ : ℝ
  P₁ : QMat
  P₂ : QMat
  E₁₂ : QMat
  hμ₂_pos : 0 < μ₂
  hμ_lt : μ₂ < μ₁
  hμ_sum : μ₁ + μ₂ = 1
  hP₁_herm : P₁.IsHermitian
  hP₂_herm : P₂.IsHermitian
  hP₁_sq : P₁ * P₁ = P₁
  hP₂_sq : P₂ * P₂ = P₂
  hP_orth : P₁ * P₂ = 0
  hP_sum : P₁ + P₂ = 1
  hP₁_tr : P₁.trace = 1
  hP₂_tr : P₂.trace = 1
  hσ_eq : σ = (μ₁ : ℂ) • P₁ + (μ₂ : ℂ) • P₂
  hE_left : P₁ * E₁₂ = E₁₂
  hE_right : E₁₂ * P₂ = E₁₂
  hEEh : E₁₂ * E₁₂ᴴ = P₁
  hEhE : E₁₂ᴴ * E₁₂ = P₂

private lemma tiltedB_P2_mul_P1 {σ : QMat} (sp : TiltedBSpectral σ) : sp.P₂ * sp.P₁ = 0 := by
  have h := congrArg Matrix.conjTranspose sp.hP_orth
  rw [Matrix.conjTranspose_mul, sp.hP₁_herm.eq, sp.hP₂_herm.eq, Matrix.conjTranspose_zero] at h
  exact h

private lemma qmat_rank1_sandwich {P : QMat} (hH : P.IsHermitian) (hSq : P * P = P)
    (hTr : P.trace = 1) (A : QMat) :
    P * A * P = (P * A).trace • P := by
  -- Express `P` as `|u⟩⟨u|` from a nonzero column of `P`, then compute entrywise.
  have hP00_real : (P 0 0).im = 0 := by
    have h := congrFun (congrFun hH.eq 0) 0
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_im] at h
    exact h
  have hP11_real : (P 1 1).im = 0 := by
    have h := congrFun (congrFun hH.eq 1) 1
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_im] at h
    exact h
  have hTrRe : (P 0 0).re + (P 1 1).re = 1 := by
    have h := congrArg Complex.re hTr
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using h
  have hDet0 : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 0 := by
    have h00 := congrFun (congrFun hSq 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00
    have hSum : P 0 0 + P 1 1 = 1 := by
      simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hTr
    linear_combination P 0 0 * hSum - h00
  have hP_entry (i j k l : Qubit) : P i j * P k l = P i l * P k j := by
    rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
      rcases qubit_cases k with rfl | rfl <;> rcases qubit_cases l with rfl | rfl <;>
      (first | ring1 | linear_combination hDet0 | linear_combination -hDet0)
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  calc
    (P i 0 * A 0 0 + P i 1 * A 1 0) * P 0 j + (P i 0 * A 0 1 + P i 1 * A 1 1) * P 1 j
        = (P i 0 * P 0 j) * A 0 0 + (P i 1 * P 0 j) * A 1 0 +
          (P i 0 * P 1 j) * A 0 1 + (P i 1 * P 1 j) * A 1 1 := by ring
    _ = (P 0 0 * P i j) * A 0 0 + (P 0 1 * P i j) * A 1 0 +
        (P 1 0 * P i j) * A 0 1 + (P 1 1 * P i j) * A 1 1 := by
          rw [hP_entry i 0 0 j, hP_entry i 1 0 j, hP_entry i 0 1 j, hP_entry i 1 1 j]
          ring
    _ = (P 0 0 * A 0 0 + P 0 1 * A 1 0 + (P 1 0 * A 0 1 + P 1 1 * A 1 1)) * P i j := by ring

private lemma qmat_comm_spectral_diag {σ : QMat} (sp : TiltedBSpectral σ) (W : QMat)
    (hComm : W * (σ * σ) = (σ * σ) * W) :
    ∃ α β : ℂ, W = α • sp.P₁ + β • sp.P₂ := by
  have hP21 : sp.P₂ * sp.P₁ = 0 := tiltedB_P2_mul_P1 sp
  have hσ2 : σ * σ = ((sp.μ₁ ^ 2 : ℝ) : ℂ) • sp.P₁ + ((sp.μ₂ ^ 2 : ℝ) : ℂ) • sp.P₂ := by
    calc σ * σ = ((sp.μ₁ : ℂ) • sp.P₁ + (sp.μ₂ : ℂ) • sp.P₂) *
            ((sp.μ₁ : ℂ) • sp.P₁ + (sp.μ₂ : ℂ) • sp.P₂) := congrArg (fun X => X * X) sp.hσ_eq
      _ = ((sp.μ₁ ^ 2 : ℝ) : ℂ) • sp.P₁ + ((sp.μ₂ ^ 2 : ℝ) : ℂ) • sp.P₂ := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              sp.hP₁_sq, sp.hP₂_sq, sp.hP_orth, hP21, smul_zero, add_zero, zero_add]
            push_cast; ring_nf
  have hNe : ((sp.μ₁ ^ 2 : ℝ) : ℂ) - ((sp.μ₂ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have hR : sp.μ₁ ^ 2 - sp.μ₂ ^ 2 ≠ 0 := by nlinarith [sp.hμ₂_pos, sp.hμ_lt]
    exact_mod_cast hR
  have hOff12 : sp.P₁ * W * sp.P₂ = 0 := by
    have h1 := congrArg (fun Z : QMat => sp.P₁ * Z * sp.P₂) hComm
    dsimp only at h1
    rw [hσ2] at h1
    have hL : sp.P₁ * (W * (((sp.μ₁ ^ 2 : ℝ) : ℂ) • sp.P₁ + ((sp.μ₂ ^ 2 : ℝ) : ℂ) • sp.P₂)) * sp.P₂ =
        ((sp.μ₂ ^ 2 : ℝ) : ℂ) • (sp.P₁ * W * sp.P₂) := by
      calc _ = ((sp.μ₁ ^ 2 : ℝ) : ℂ) • (sp.P₁ * W * (sp.P₁ * sp.P₂)) +
               ((sp.μ₂ ^ 2 : ℝ) : ℂ) • (sp.P₁ * W * (sp.P₂ * sp.P₂)) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = ((sp.μ₂ ^ 2 : ℝ) : ℂ) • (sp.P₁ * W * sp.P₂) := by
            rw [sp.hP_orth, sp.hP₂_sq, Matrix.mul_zero, smul_zero, zero_add]
    have hR : sp.P₁ * ((((sp.μ₁ ^ 2 : ℝ) : ℂ) • sp.P₁ + ((sp.μ₂ ^ 2 : ℝ) : ℂ) • sp.P₂) * W) * sp.P₂ =
        ((sp.μ₁ ^ 2 : ℝ) : ℂ) • (sp.P₁ * W * sp.P₂) := by
      calc _ = ((sp.μ₁ ^ 2 : ℝ) : ℂ) • ((sp.P₁ * sp.P₁) * W * sp.P₂) +
               ((sp.μ₂ ^ 2 : ℝ) : ℂ) • ((sp.P₁ * sp.P₂) * W * sp.P₂) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = ((sp.μ₁ ^ 2 : ℝ) : ℂ) • (sp.P₁ * W * sp.P₂) := by
            rw [sp.hP₁_sq, sp.hP_orth, Matrix.zero_mul, Matrix.zero_mul, smul_zero, add_zero]
    rw [hL, hR] at h1
    have h2 : (((sp.μ₁ ^ 2 : ℝ) : ℂ) - ((sp.μ₂ ^ 2 : ℝ) : ℂ)) • (sp.P₁ * W * sp.P₂) = 0 := by
      rw [sub_smul, sub_eq_zero]; exact h1.symm
    exact (smul_eq_zero.mp h2).resolve_left hNe
  have hOff21 : sp.P₂ * W * sp.P₁ = 0 := by
    have h1 := congrArg (fun Z : QMat => sp.P₂ * Z * sp.P₁) hComm
    dsimp only at h1
    rw [hσ2] at h1
    have hL : sp.P₂ * (W * (((sp.μ₁ ^ 2 : ℝ) : ℂ) • sp.P₁ + ((sp.μ₂ ^ 2 : ℝ) : ℂ) • sp.P₂)) * sp.P₁ =
        ((sp.μ₁ ^ 2 : ℝ) : ℂ) • (sp.P₂ * W * sp.P₁) := by
      calc _ = ((sp.μ₁ ^ 2 : ℝ) : ℂ) • (sp.P₂ * W * (sp.P₁ * sp.P₁)) +
               ((sp.μ₂ ^ 2 : ℝ) : ℂ) • (sp.P₂ * W * (sp.P₂ * sp.P₁)) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = ((sp.μ₁ ^ 2 : ℝ) : ℂ) • (sp.P₂ * W * sp.P₁) := by
            rw [sp.hP₁_sq, hP21, Matrix.mul_zero, smul_zero, add_zero]
    have hR : sp.P₂ * ((((sp.μ₁ ^ 2 : ℝ) : ℂ) • sp.P₁ + ((sp.μ₂ ^ 2 : ℝ) : ℂ) • sp.P₂) * W) * sp.P₁ =
        ((sp.μ₂ ^ 2 : ℝ) : ℂ) • (sp.P₂ * W * sp.P₁) := by
      calc _ = ((sp.μ₁ ^ 2 : ℝ) : ℂ) • ((sp.P₂ * sp.P₁) * W * sp.P₁) +
               ((sp.μ₂ ^ 2 : ℝ) : ℂ) • ((sp.P₂ * sp.P₂) * W * sp.P₁) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = ((sp.μ₂ ^ 2 : ℝ) : ℂ) • (sp.P₂ * W * sp.P₁) := by
            rw [hP21, sp.hP₂_sq, Matrix.zero_mul, Matrix.zero_mul, smul_zero, zero_add]
    rw [hL, hR] at h1
    have h2 : (((sp.μ₁ ^ 2 : ℝ) : ℂ) - ((sp.μ₂ ^ 2 : ℝ) : ℂ)) • (sp.P₂ * W * sp.P₁) = 0 := by
      rw [sub_smul, sub_eq_zero]; exact h1
    exact (smul_eq_zero.mp h2).resolve_left hNe
  refine ⟨(sp.P₁ * W).trace, (sp.P₂ * W).trace, ?_⟩
  calc
    W = (sp.P₁ + sp.P₂) * W * (sp.P₁ + sp.P₂) := by rw [sp.hP_sum, Matrix.one_mul, Matrix.mul_one]
    _ = sp.P₁ * W * sp.P₁ + sp.P₁ * W * sp.P₂ + (sp.P₂ * W * sp.P₁ + sp.P₂ * W * sp.P₂) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
    _ = sp.P₁ * W * sp.P₁ + sp.P₂ * W * sp.P₂ := by rw [hOff12, hOff21, add_zero, zero_add]
    _ = (sp.P₁ * W).trace • sp.P₁ + (sp.P₂ * W).trace • sp.P₂ := by
          rw [qmat_rank1_sandwich sp.hP₁_herm sp.hP₁_sq sp.hP₁_tr W,
              qmat_rank1_sandwich sp.hP₂_herm sp.hP₂_sq sp.hP₂_tr W]

/-- **Theorem 1 (Unconditional Whole-Cell `G16_C1_TILTED_B` Spectral Decomposition):**
On 100% of `G16Cell_TiltedB ctx` with equatorial Site-A (`hSlice`) and `finrank = 3` (`hr3`),
the reduced Site-B state `σ := reducedA_r3 ctx.swap.ω.matrix` admits a strictly distinct positive
spectral decomposition `sp : TiltedBSpectral σ` AND its off-diagonal Site-A slice
`S₁₂ := sliceA_r3 ctx.ω.matrix sp.E₁₂` is **nonzero** with zero diagonal entries (`S₁₂ 0 0 = 0`,
`S₁₂ 1 1 = 0`). -/
theorem r3_g16_tiltedB_reducedB_spectral_decomp
    (ctx : QuantumContext B)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr3 : Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) = 3)
    (hTilt : G16Cell_TiltedB ctx) :
    let σ := reducedA_r3 ctx.swap.ω.matrix
    ∃ sp : TiltedBSpectral σ,
      sliceA_r3 ctx.ω.matrix sp.E₁₂ ≠ 0 ∧
      sliceA_r3 ctx.ω.matrix sp.E₁₂ 0 0 = 0 ∧
      sliceA_r3 ctx.ω.matrix sp.E₁₂ 1 1 = 0 := by
  dsimp only
  set σ : QMat := reducedA_r3 ctx.swap.ω.matrix with hσ_def
  obtain ⟨lam, hlo, hhi, hSliceB⟩ := hTilt
  have hr2 : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) := by omega
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  have hσ_herm : σ.IsHermitian := (reducedA_r3_posSemidef ctx.swap.ω).isHermitian
  have hσ_tr : σ.trace = 1 := reducedA_r3_trace_one ctx.swap.ω
  have hσ_mem : σ ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix :=
    ⟨1, (reducedA_r3_eq_sliceA_one ctx.swap.ω.matrix).symm⟩
  have hσ_rel : σ 0 0 + (lam : ℂ) * σ 1 1 = 0 := (hSliceB σ).mp hσ_mem
  have h00_im : (σ 0 0).im = 0 := by
    have h := congrFun (congrFun hσ_herm.eq 0) 0
    simpa [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_im] using h
  have h11_im : (σ 1 1).im = 0 := by
    have h := congrFun (congrFun hσ_herm.eq 1) 1
    simpa [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_im] using h
  have h10_eq : σ 1 0 = star (σ 0 1) := (congrFun (congrFun hσ_herm.eq 1) 0).symm
  have hTrRe : (σ 0 0).re + (σ 1 1).re = 1 := by
    have h := congrArg Complex.re hσ_tr
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using h
  have hRelRe : (σ 0 0).re + lam * (σ 1 1).re = 0 := by
    have h := congrArg Complex.re hσ_rel
    simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using h
  have h00_lt_11 : (σ 0 0).re < (σ 1 1).re := by nlinarith
  let δ : ℝ := ((σ 0 0).re - (σ 1 1).re) / 2
  have hδ_neg : δ < 0 := by simp only [δ]; linarith
  let R : ℝ := Real.sqrt (δ ^ 2 + Complex.normSq (σ 0 1))
  have hRad_pos : 0 < δ ^ 2 + Complex.normSq (σ 0 1) := by
    have h1 : 0 < δ ^ 2 := sq_pos_of_neg hδ_neg
    have h2 : 0 ≤ Complex.normSq (σ 0 1) := Complex.normSq_nonneg _
    linarith
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hRad_pos
  have hR_sq : R ^ 2 = δ ^ 2 + Complex.normSq (σ 0 1) := Real.sq_sqrt hRad_pos.le
  let μ₁ : ℝ := 1 / 2 + R
  let μ₂ : ℝ := 1 / 2 - R
  have hμ_lt : μ₂ < μ₁ := by simp only [μ₁, μ₂]; linarith
  have hμ_sum : μ₁ + μ₂ = 1 := by simp only [μ₁, μ₂]; ring
  have h2R_ne : ((2 * R : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hCH : σ * σ - σ + ((μ₁ * μ₂ : ℝ) : ℂ) • (1 : QMat) = 0 := by
    have h00_eq : σ 0 0 = ((σ 0 0).re : ℂ) := Complex.ext rfl (by simpa using h00_im)
    have h11_eq : σ 1 1 = ((σ 1 1).re : ℂ) := Complex.ext rfl (by simpa using h11_im)
    have hProd : σ 0 1 * σ 1 0 = (Complex.normSq (σ 0 1) : ℂ) := by
      rw [h10_eq, Complex.star_def, Complex.mul_conj]
    have hProd' : σ 1 0 * σ 0 1 = (Complex.normSq (σ 0 1) : ℂ) := by
      rw [mul_comm, hProd]
    have hDiagR : (σ 0 0).re * (σ 0 0).re + Complex.normSq (σ 0 1) - (σ 0 0).re + μ₁ * μ₂ = 0 := by
      have hμprod : μ₁ * μ₂ = 1 / 4 - R ^ 2 := by simp only [μ₁, μ₂]; ring
      rw [hμprod, hR_sq]
      simp only [δ]; nlinarith
    have hDiagR1 : (σ 1 1).re * (σ 1 1).re + Complex.normSq (σ 0 1) - (σ 1 1).re + μ₁ * μ₂ = 0 := by
      have hμprod : μ₁ * μ₂ = 1 / 4 - R ^ 2 := by simp only [μ₁, μ₂]; ring
      rw [hμprod, hR_sq]
      simp only [δ]; nlinarith
    ext i j
    rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.one_apply, smul_eq_mul, Matrix.zero_apply]
    · rw [hProd, h00_eq]; norm_num; exact_mod_cast hDiagR
    · rw [h00_eq, h11_eq]
      have hSumC : ((σ 0 0).re : ℂ) + ((σ 1 1).re : ℂ) = 1 := by exact_mod_cast hTrRe
      simp only [show (0 : Qubit) ≠ 1 by decide, ite_false, mul_zero, add_zero]
      linear_combination σ 0 1 * hSumC
    · rw [h00_eq, h11_eq]
      have hSumC : ((σ 0 0).re : ℂ) + ((σ 1 1).re : ℂ) = 1 := by exact_mod_cast hTrRe
      simp only [show (1 : Qubit) ≠ 0 by decide, ite_false, mul_zero, add_zero]
      linear_combination σ 1 0 * hSumC
    · rw [hProd', h11_eq]; norm_num
      exact_mod_cast (by linarith [hDiagR1] : Complex.normSq (σ 0 1) + (σ 1 1).re * (σ 1 1).re - (σ 1 1).re + μ₁ * μ₂ = 0)
  let P₁ : QMat := (((2 * R : ℝ) : ℂ)⁻¹) • (σ - (μ₂ : ℂ) • (1 : QMat))
  let P₂ : QMat := (((2 * R : ℝ) : ℂ)⁻¹) • ((μ₁ : ℂ) • (1 : QMat) - σ)
  have hP_sum : P₁ + P₂ = 1 := by
    simp only [P₁, P₂, ← smul_add]
    have hDiff : (σ - (μ₂ : ℂ) • (1 : QMat)) + ((μ₁ : ℂ) • (1 : QMat) - σ) =
        ((2 * R : ℝ) : ℂ) • (1 : QMat) := by
      have h1 : (μ₁ : ℂ) - (μ₂ : ℂ) = ((2 * R : ℝ) : ℂ) := by
        simp only [μ₁, μ₂]; push_cast; ring
      rw [← h1, sub_smul]; abel
    rw [hDiff, smul_smul, inv_mul_cancel₀ h2R_ne, one_smul]
  have hP_orth : P₁ * P₂ = 0 := by
    simp only [P₁, P₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hMid : (σ - (μ₂ : ℂ) • (1 : QMat)) * ((μ₁ : ℂ) • (1 : QMat) - σ) = 0 := by
      have hExp : (σ - (μ₂ : ℂ) • (1 : QMat)) * ((μ₁ : ℂ) • (1 : QMat) - σ) =
          -(σ * σ - σ + ((μ₁ * μ₂ : ℝ) : ℂ) • (1 : QMat)) := by
        have hSumC : (μ₁ : ℂ) + (μ₂ : ℂ) = 1 := by exact_mod_cast hμ_sum
        ext i j; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
          Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
        linear_combination σ i j * hSumC
      rw [hExp, hCH, neg_zero]
    rw [hMid, smul_zero]
  have hP₁_herm : P₁.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [P₁, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hσ_herm.eq, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hP₂_herm : P₂.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [P₂, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hσ_herm.eq, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hP₁_sq : P₁ * P₁ = P₁ := by
    calc P₁ * P₁ = P₁ * (1 - P₂) := by rw [← hP_sum, add_sub_cancel_right]
      _ = P₁ - P₁ * P₂ := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = P₁ := by rw [hP_orth, sub_zero]
  have hP₂_sq : P₂ * P₂ = P₂ := by
    have hP21 : P₂ * P₁ = 0 := by
      have h := congrArg Matrix.conjTranspose hP_orth
      rw [Matrix.conjTranspose_mul, hP₁_herm.eq, hP₂_herm.eq, Matrix.conjTranspose_zero] at h
      exact h
    calc P₂ * P₂ = P₂ * (1 - P₁) := by rw [← hP_sum, add_sub_cancel_left]
      _ = P₂ - P₂ * P₁ := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = P₂ := by rw [hP21, sub_zero]
  have hσ_eq : σ = (μ₁ : ℂ) • P₁ + (μ₂ : ℂ) • P₂ := by
    have h1 : (μ₁ : ℂ) • P₁ + (μ₂ : ℂ) • P₂ =
        (((2 * R : ℝ) : ℂ)⁻¹) • (((μ₁ : ℂ) - (μ₂ : ℂ)) • σ) := by
      simp only [P₁, P₂, smul_sub, smul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h1]
    have hDiff : (μ₁ : ℂ) - (μ₂ : ℂ) = ((2 * R : ℝ) : ℂ) := by
      simp only [μ₁, μ₂]; push_cast; ring
    rw [hDiff, smul_smul, inv_mul_cancel₀ h2R_ne, one_smul]
  have hP₁_tr : P₁.trace = 1 := by
    simp only [P₁, Matrix.trace_smul, Matrix.trace_sub, hσ_tr, smul_eq_mul]
    have h1tr : (1 : QMat).trace = 2 := by simp [Matrix.trace]
    rw [h1tr]
    have hNum : (1 : ℂ) - (μ₂ : ℂ) * 2 = ((2 * R : ℝ) : ℂ) := by
      simp only [μ₂]; push_cast; ring
    rw [hNum, inv_mul_cancel₀ h2R_ne]
  have hP₂_tr : P₂.trace = 1 := by
    have h1tr : (1 : QMat).trace = 2 := by simp [Matrix.trace]
    have h := congrArg Matrix.trace hP_sum
    rw [Matrix.trace_add, hP₁_tr, h1tr] at h
    linear_combination h
  -- Prove `0 < μ₂` from `reducedA_r3_posDef_of_finrank_ge2 ctx.swap.ω hrB` applied to a nonzero column of `P₂`!
  have hP₂_ne : P₂ ≠ 0 := by
    intro hz; rw [hz, Matrix.trace_zero] at hP₂_tr; exact zero_ne_one hP₂_tr
  have hExistsCol : ∃ j : Qubit, (fun i => P₂ i j) ≠ 0 := by
    by_contra h; push_neg at h
    exact hP₂_ne (by ext i j; exact congrFun (h j) i)
  obtain ⟨j₂, hj₂⟩ := hExistsCol
  let v₂ : Qubit → ℂ := fun i => P₂ i j₂
  have hσv₂ : σ.mulVec v₂ = (μ₂ : ℂ) • v₂ := by
    have hProd : σ * P₂ = (μ₂ : ℂ) • P₂ := by
      rw [hσ_eq, Matrix.add_mul, Matrix.smul_mul (μ₁ : ℂ) P₁ P₂, Matrix.smul_mul (μ₂ : ℂ) P₂ P₂,
        hP_orth, hP₂_sq, smul_zero, zero_add]
    ext i
    simpa [Matrix.mulVec, dotProduct, v₂, Matrix.mul_apply] using congrFun (congrFun hProd i) j₂
  have hμ₂_pos : 0 < μ₂ := by
    have hPd := reducedA_r3_posDef_of_finrank_ge2 ctx.swap.ω hrB v₂ hj₂
    have hVal : dotProduct (star v₂) (σ.mulVec v₂) = (μ₂ : ℂ) * dotProduct (star v₂) v₂ := by
      rw [hσv₂, dotProduct_smul, smul_eq_mul]
    rw [← hσ_def, hVal] at hPd
    have hNormPos : 0 < (dotProduct (star v₂) v₂).re := by
      have hSum : (dotProduct (star v₂) v₂).re =
          Complex.normSq (v₂ 0) + Complex.normSq (v₂ 1) := by
        simp only [dotProduct, Pi.star_apply, Fin.sum_univ_two, Complex.add_re,
          Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.ofReal_re]
      rw [hSum]
      by_cases h0 : v₂ 0 = 0
      · have h1 : v₂ 1 ≠ 0 := by
          intro h1; apply hj₂; ext i; fin_cases i <;> assumption
        have hpos : 0 < Complex.normSq (v₂ 1) := Complex.normSq_pos.mpr h1
        linarith [Complex.normSq_nonneg (v₂ 0)]
      · have hpos : 0 < Complex.normSq (v₂ 0) := Complex.normSq_pos.mpr h0
        linarith [Complex.normSq_nonneg (v₂ 1)]
    have hNormIm : (dotProduct (star v₂) v₂).im = 0 := by
      simp only [dotProduct, Pi.star_apply, Fin.sum_univ_two, Complex.add_im,
        Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.ofReal_im, add_zero]
    have hRe : ((μ₂ : ℂ) * dotProduct (star v₂) v₂).re = μ₂ * (dotProduct (star v₂) v₂).re := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hRe] at hPd
    nlinarith
  -- Construct rank-1 transition operator `E₁₂` (`P₁ * E₁₂ = E₁₂`, `E₁₂ * P₂ = E₁₂`, `E₁₂ E₁₂ᴴ = P₁`, `E₁₂ᴴ E₁₂ = P₂`)!
  have hP₁_ne : P₁ ≠ 0 := by
    intro hz; rw [hz, Matrix.trace_zero] at hP₁_tr; exact zero_ne_one hP₁_tr
  have hExistsCol1 : ∃ j : Qubit, (fun i => P₁ i j) ≠ 0 := by
    by_contra h; push_neg at h
    exact hP₁_ne (by ext i j; exact congrFun (h j) i)
  obtain ⟨j₁, hj₁⟩ := hExistsCol1
  let v₁ : Qubit → ℂ := fun i => P₁ i j₁
  have hP₁_diag_pos : 0 < (P₁ j₁ j₁).re := by
    have hEq := congrFun (congrFun hP₁_sq j₁) j₁
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hEq
    have hHerm0 : P₁ j₁ 0 = star (P₁ 0 j₁) := (congrFun (congrFun hP₁_herm.eq j₁) 0).symm
    have hHerm1 : P₁ j₁ 1 = star (P₁ 1 j₁) := (congrFun (congrFun hP₁_herm.eq j₁) 1).symm
    have hRe : (P₁ j₁ j₁).re = Complex.normSq (P₁ 0 j₁) + Complex.normSq (P₁ 1 j₁) := by
      have hr := congrArg Complex.re hEq.symm
      rw [hHerm0, hHerm1] at hr
      simpa [Complex.add_re, Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj] using hr
    rw [hRe]
    by_cases h0 : P₁ 0 j₁ = 0
    · have h1 : P₁ 1 j₁ ≠ 0 := fun h1 => hj₁ (by ext i; fin_cases i <;> assumption)
      linarith [Complex.normSq_pos.mpr h1, Complex.normSq_nonneg (P₁ 0 j₁)]
    · linarith [Complex.normSq_pos.mpr h0, Complex.normSq_nonneg (P₁ 1 j₁)]
  have hP₂_diag_pos : 0 < (P₂ j₂ j₂).re := by
    have hEq := congrFun (congrFun hP₂_sq j₂) j₂
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hEq
    have hHerm0 : P₂ j₂ 0 = star (P₂ 0 j₂) := (congrFun (congrFun hP₂_herm.eq j₂) 0).symm
    have hHerm1 : P₂ j₂ 1 = star (P₂ 1 j₂) := (congrFun (congrFun hP₂_herm.eq j₂) 1).symm
    have hRe : (P₂ j₂ j₂).re = Complex.normSq (P₂ 0 j₂) + Complex.normSq (P₂ 1 j₂) := by
      have hr := congrArg Complex.re hEq.symm
      rw [hHerm0, hHerm1] at hr
      simpa [Complex.add_re, Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj] using hr
    rw [hRe]
    by_cases h0 : P₂ 0 j₂ = 0
    · have h1 : P₂ 1 j₂ ≠ 0 := fun h1 => hj₂ (by ext i; fin_cases i <;> assumption)
      linarith [Complex.normSq_pos.mpr h1, Complex.normSq_nonneg (P₂ 0 j₂)]
    · linarith [Complex.normSq_pos.mpr h0, Complex.normSq_nonneg (P₂ 1 j₂)]
  have hP₁_diag_im : (P₁ j₁ j₁).im = 0 := by
    have h := congrFun (congrFun hP₁_herm.eq j₁) j₁
    simpa [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_im] using h
  have hP₂_diag_im : (P₂ j₂ j₂).im = 0 := by
    have h := congrFun (congrFun hP₂_herm.eq j₂) j₂
    simpa [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_im] using h
  let n₁ : ℝ := Real.sqrt (P₁ j₁ j₁).re
  let n₂ : ℝ := Real.sqrt (P₂ j₂ j₂).re
  have hn₁_pos : 0 < n₁ := Real.sqrt_pos.mpr hP₁_diag_pos
  have hn₂_pos : 0 < n₂ := Real.sqrt_pos.mpr hP₂_diag_pos
  have hScale : ((n₁ * n₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hn₁_pos.ne' hn₂_pos.ne')
  let E₁₂ : QMat := (((n₁ * n₂ : ℝ) : ℂ)⁻¹) • (P₁ * Matrix.single j₁ j₂ (1 : ℂ) * P₂)
  have hE_left : P₁ * E₁₂ = E₁₂ := by
    simp only [E₁₂, Matrix.mul_smul, ← Matrix.mul_assoc, hP₁_sq]
  have hE_right : E₁₂ * P₂ = E₁₂ := by
    simp only [E₁₂, Matrix.smul_mul, Matrix.mul_assoc, hP₂_sq]
  have hP₁_diag_eq : P₁ j₁ j₁ = ((n₁ ^ 2 : ℝ) : ℂ) := by
    have hsq : n₁ ^ 2 = (P₁ j₁ j₁).re := Real.sq_sqrt hP₁_diag_pos.le
    rw [hsq]; exact Complex.ext rfl (by simpa using hP₁_diag_im)
  have hP₂_diag_eq : P₂ j₂ j₂ = ((n₂ ^ 2 : ℝ) : ℂ) := by
    have hsq : n₂ ^ 2 = (P₂ j₂ j₂).re := Real.sq_sqrt hP₂_diag_pos.le
    rw [hsq]; exact Complex.ext rfl (by simpa using hP₂_diag_im)
  have hSingleMul (a b c d : Qubit) :
      Matrix.single a b (1 : ℂ) * P₂ * Matrix.single c d (1 : ℂ) =
        P₂ b c • Matrix.single a d (1 : ℂ) := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single b]
      · by_cases hr : a = r <;> by_cases hs : d = s <;> simp [hr, hs]
      · intro x _ hxb; simp [Ne.symm hxb]
      · simp
    · intro x _ hxc; simp [Ne.symm hxc]
    · simp
  have hSingleMul1 (a b c d : Qubit) :
      Matrix.single a b (1 : ℂ) * P₁ * Matrix.single c d (1 : ℂ) =
        P₁ b c • Matrix.single a d (1 : ℂ) := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single b]
      · by_cases hr : a = r <;> by_cases hs : d = s <;> simp [hr, hs]
      · intro x _ hxb; simp [Ne.symm hxb]
      · simp
    · intro x _ hxc; simp [Ne.symm hxc]
    · simp
  have hSingleH (a b : Qubit) : (Matrix.single a b (1 : ℂ))ᴴ = Matrix.single b a (1 : ℂ) := by
    ext r s; simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
  have hEEh : E₁₂ * E₁₂ᴴ = P₁ := by
    simp only [E₁₂, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hP₁_herm.eq, hP₂_herm.eq,
      hSingleH, star_inv₀, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.mul_assoc]
    have hMid : Matrix.single j₁ j₂ (1 : ℂ) * (P₂ * (P₂ * (Matrix.single j₂ j₁ (1 : ℂ) * P₁))) =
        P₂ j₂ j₂ • (Matrix.single j₁ j₁ (1 : ℂ) * P₁) := by
      calc _ = (Matrix.single j₁ j₂ (1 : ℂ) * (P₂ * P₂) * Matrix.single j₂ j₁ (1 : ℂ)) * P₁ := by
            simp only [Matrix.mul_assoc]
        _ = (Matrix.single j₁ j₂ (1 : ℂ) * P₂ * Matrix.single j₂ j₁ (1 : ℂ)) * P₁ := by rw [hP₂_sq]
        _ = (P₂ j₂ j₂ • Matrix.single j₁ j₁ (1 : ℂ)) * P₁ := by rw [hSingleMul]
        _ = P₂ j₂ j₂ • (Matrix.single j₁ j₁ (1 : ℂ) * P₁) := by rw [Matrix.smul_mul]
    rw [hMid, Matrix.mul_smul, smul_smul]
    have hSand : P₁ * (Matrix.single j₁ j₁ (1 : ℂ) * P₁) = P₁ j₁ j₁ • P₁ := by
      rw [← Matrix.mul_assoc, qmat_rank1_sandwich hP₁_herm hP₁_sq hP₁_tr, Matrix.trace_mul_comm,
        Matrix.trace_single_mul, one_smul]
    rw [hSand, smul_smul, hP₁_diag_eq, hP₂_diag_eq]
    have hOne : ((n₁ * n₂ : ℝ) : ℂ)⁻¹ * ((n₁ * n₂ : ℝ) : ℂ)⁻¹ * ((n₂ ^ 2 : ℝ) : ℂ) * ((n₁ ^ 2 : ℝ) : ℂ) = 1 := by
      have hn1c : (n₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn₁_pos.ne'
      have hn2c : (n₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn₂_pos.ne'
      push_cast; field_simp [hn1c, hn2c]
    rw [hOne, one_smul]
  have hEhE : E₁₂ᴴ * E₁₂ = P₂ := by
    simp only [E₁₂, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hP₁_herm.eq, hP₂_herm.eq,
      hSingleH, star_inv₀, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.mul_assoc]
    have hMid : Matrix.single j₂ j₁ (1 : ℂ) * (P₁ * (P₁ * (Matrix.single j₁ j₂ (1 : ℂ) * P₂))) =
        P₁ j₁ j₁ • (Matrix.single j₂ j₂ (1 : ℂ) * P₂) := by
      calc _ = (Matrix.single j₂ j₁ (1 : ℂ) * (P₁ * P₁) * Matrix.single j₁ j₂ (1 : ℂ)) * P₂ := by
            simp only [Matrix.mul_assoc]
        _ = (Matrix.single j₂ j₁ (1 : ℂ) * P₁ * Matrix.single j₁ j₂ (1 : ℂ)) * P₂ := by rw [hP₁_sq]
        _ = (P₁ j₁ j₁ • Matrix.single j₂ j₂ (1 : ℂ)) * P₂ := by rw [hSingleMul1]
        _ = P₁ j₁ j₁ • (Matrix.single j₂ j₂ (1 : ℂ) * P₂) := by rw [Matrix.smul_mul]
    rw [hMid, Matrix.mul_smul, smul_smul]
    have hSand : P₂ * (Matrix.single j₂ j₂ (1 : ℂ) * P₂) = P₂ j₂ j₂ • P₂ := by
      rw [← Matrix.mul_assoc, qmat_rank1_sandwich hP₂_herm hP₂_sq hP₂_tr, Matrix.trace_mul_comm,
        Matrix.trace_single_mul, one_smul]
    rw [hSand, smul_smul, hP₁_diag_eq, hP₂_diag_eq]
    have hOne : ((n₁ * n₂ : ℝ) : ℂ)⁻¹ * ((n₁ * n₂ : ℝ) : ℂ)⁻¹ * ((n₁ ^ 2 : ℝ) : ℂ) * ((n₂ ^ 2 : ℝ) : ℂ) = 1 := by
      have hn1c : (n₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn₁_pos.ne'
      have hn2c : (n₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn₂_pos.ne'
      push_cast; field_simp [hn1c, hn2c]
    rw [hOne, one_smul]
  let sp : TiltedBSpectral σ :=
    ⟨μ₁, μ₂, P₁, P₂, E₁₂, hμ₂_pos, hμ_lt, hμ_sum, hP₁_herm, hP₂_herm, hP₁_sq, hP₂_sq,
      hP_orth, hP_sum, hP₁_tr, hP₂_tr, hσ_eq, hE_left, hE_right, hEEh, hEhE⟩
  -- Prove `S₁₂ 0 0 = 0`, `S₁₂ 1 1 = 0`, and `S₁₂ ≠ 0` (from `hr3 : finrank = 3`)!
  have hS₁₂_tr : (sliceA_r3 ctx.ω.matrix E₁₂).trace = 0 := by
    have h1 : (sliceA_r3 ctx.ω.matrix E₁₂).trace = (σ * E₁₂).trace := by
      change (sliceA_r3 ctx.ω.matrix E₁₂).trace = (reducedA_r3 (swapPathMatrix ctx.ω.matrix) * E₁₂).trace
      simp only [reducedA_r3, sliceA_r3, swapPathMatrix, Matrix.submatrix_apply, Equiv.prodComm_apply,
        Prod.swap_prod_mk, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [h1, hσ_eq, Matrix.add_mul, Matrix.smul_mul (μ₁ : ℂ) P₁ E₁₂, Matrix.smul_mul (μ₂ : ℂ) P₂ E₁₂,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    have hTr1 : (P₁ * E₁₂).trace = 0 := by
      calc (P₁ * E₁₂).trace = ((P₁ * E₁₂) * P₂).trace := by rw [Matrix.mul_assoc, hE_right]
        _ = (P₂ * (P₁ * E₁₂)).trace := Matrix.trace_mul_comm _ _
        _ = ((P₂ * P₁) * E₁₂).trace := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [tiltedB_P2_mul_P1 sp, Matrix.zero_mul, Matrix.trace_zero]
    have hTr2 : (P₂ * E₁₂).trace = 0 := by
      calc (P₂ * E₁₂).trace = (P₂ * (P₁ * E₁₂)).trace := by rw [hE_left]
        _ = ((P₂ * P₁) * E₁₂).trace := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [tiltedB_P2_mul_P1 sp, Matrix.zero_mul, Matrix.trace_zero]
    rw [hTr1, hTr2, mul_zero, mul_zero, add_zero]
  have hS₁₂_eq_diag : sliceA_r3 ctx.ω.matrix E₁₂ 0 0 = sliceA_r3 ctx.ω.matrix E₁₂ 1 1 := by
    have hMem : sliceA_r3 ctx.ω.matrix E₁₂ ∈ sliceSubspaceA_r3 ctx.ω.matrix := ⟨E₁₂, rfl⟩
    have h := (hSlice _).mp hMem
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at h
    linear_combination h
  have hS₁₂_00 : sliceA_r3 ctx.ω.matrix E₁₂ 0 0 = 0 := by
    have hSum : sliceA_r3 ctx.ω.matrix E₁₂ 0 0 + sliceA_r3 ctx.ω.matrix E₁₂ 1 1 = 0 := by
      simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hS₁₂_tr
    linear_combination (hSum + hS₁₂_eq_diag) / 2
  have hS₁₂_11 : sliceA_r3 ctx.ω.matrix E₁₂ 1 1 = 0 := by
    rw [← hS₁₂_eq_diag, hS₁₂_00]
  have hS₁₂_ne : sliceA_r3 ctx.ω.matrix E₁₂ ≠ 0 := by
    intro hZero
    -- Show `sliceA_r3 ctx.ω.matrix E₁₂ᴴ = 0` as well, since `ω` is Hermitian!
    have hZeroAdj : sliceA_r3 ctx.ω.matrix E₁₂ᴴ = 0 := by
      have hAdj : sliceA_r3 ctx.ω.matrix E₁₂ᴴ = (sliceA_r3 ctx.ω.matrix E₁₂)ᴴ := by
        ext a₁ a₂
        simp only [sliceA_r3, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add, star_mul']
        have hω := ctx.ω.positive.isHermitian
        have hH (p q : Path) : star (ctx.ω.matrix p q) = ctx.ω.matrix q p :=
          congrFun (congrFun hω.eq q) p
        simp only [hH]; ring
      rw [hAdj, hZero, Matrix.conjTranspose_zero]
    -- Every `A : QMat` lies in `span {P₁, P₂, E₁₂, E₁₂ᴴ}`, so `sliceSubspaceA_r3` is spanned by 2 vectors!
    have hDecomp (A : QMat) :
        A = (P₁ * A).trace • P₁ + (P₂ * A).trace • P₂ +
            (E₁₂ᴴ * A).trace • E₁₂ + (E₁₂ * A).trace • E₁₂ᴴ := by
      have hEhP1 : E₁₂ᴴ * P₁ = E₁₂ᴴ := by
        have h := congrArg Matrix.conjTranspose hE_left
        rwa [Matrix.conjTranspose_mul, hP₁_herm.eq] at h
      have hP2Eh : P₂ * E₁₂ᴴ = E₁₂ᴴ := by
        have h := congrArg Matrix.conjTranspose hE_right
        rwa [Matrix.conjTranspose_mul, hP₂_herm.eq] at h
      have h12 : P₁ * A * P₂ = (E₁₂ᴴ * A).trace • E₁₂ := by
        calc P₁ * A * P₂ = P₁ * A * (E₁₂ᴴ * E₁₂) := by rw [hEhE]
          _ = P₁ * A * ((E₁₂ᴴ * P₁) * E₁₂) := by rw [hEhP1]
          _ = (P₁ * (A * E₁₂ᴴ) * P₁) * E₁₂ := by simp only [Matrix.mul_assoc]
          _ = ((P₁ * (A * E₁₂ᴴ)).trace • P₁) * E₁₂ := by
              rw [qmat_rank1_sandwich hP₁_herm hP₁_sq hP₁_tr]
          _ = (E₁₂ᴴ * A).trace • E₁₂ := by
              rw [Matrix.smul_mul, hE_left]
              congr 1
              calc (P₁ * (A * E₁₂ᴴ)).trace = ((P₁ * A) * E₁₂ᴴ).trace := by rw [Matrix.mul_assoc]
                _ = (E₁₂ᴴ * (P₁ * A)).trace := Matrix.trace_mul_comm _ _
                _ = ((E₁₂ᴴ * P₁) * A).trace := by rw [Matrix.mul_assoc]
                _ = (E₁₂ᴴ * A).trace := by rw [hEhP1]
      have h21 : P₂ * A * P₁ = (E₁₂ * A).trace • E₁₂ᴴ := by
        calc P₂ * A * P₁ = P₂ * A * (E₁₂ * E₁₂ᴴ) := by rw [hEEh]
          _ = P₂ * A * ((E₁₂ * P₂) * E₁₂ᴴ) := by rw [hE_right]
          _ = (P₂ * (A * E₁₂) * P₂) * E₁₂ᴴ := by simp only [Matrix.mul_assoc]
          _ = ((P₂ * (A * E₁₂)).trace • P₂) * E₁₂ᴴ := by
              rw [qmat_rank1_sandwich hP₂_herm hP₂_sq hP₂_tr]
          _ = (E₁₂ * A).trace • E₁₂ᴴ := by
              rw [Matrix.smul_mul, hP2Eh]
              congr 1
              calc (P₂ * (A * E₁₂)).trace = ((P₂ * A) * E₁₂).trace := by rw [Matrix.mul_assoc]
                _ = (E₁₂ * (P₂ * A)).trace := Matrix.trace_mul_comm _ _
                _ = ((E₁₂ * P₂) * A).trace := by rw [Matrix.mul_assoc]
                _ = (E₁₂ * A).trace := by rw [hE_right]
      calc A = (P₁ + P₂) * A * (P₁ + P₂) := by rw [hP_sum, Matrix.one_mul, Matrix.mul_one]
        _ = P₁ * A * P₁ + P₂ * A * P₂ + P₁ * A * P₂ + P₂ * A * P₁ := by
              simp only [Matrix.add_mul, Matrix.mul_add]; abel
        _ = (P₁ * A).trace • P₁ + (P₂ * A).trace • P₂ +
            (E₁₂ᴴ * A).trace • E₁₂ + (E₁₂ * A).trace • E₁₂ᴴ := by
              rw [qmat_rank1_sandwich hP₁_herm hP₁_sq hP₁_tr,
                  qmat_rank1_sandwich hP₂_herm hP₂_sq hP₂_tr, h12, h21]
    have hSub : sliceSubspaceA_r3 ctx.ω.matrix ≤
        Submodule.span ℂ ({sliceA_r3 ctx.ω.matrix P₁, sliceA_r3 ctx.ω.matrix P₂} : Set QMat) := by
      intro Y hY
      obtain ⟨A, rfl⟩ := hY
      have hLin : sliceA_r3 ctx.ω.matrix A =
          (P₁ * A).trace • sliceA_r3 ctx.ω.matrix P₁ +
          (P₂ * A).trace • sliceA_r3 ctx.ω.matrix P₂ := by
        conv_lhs => rw [hDecomp A]
        have hAdd (X Z : QMat) : sliceA_r3 ctx.ω.matrix (X + Z) =
            sliceA_r3 ctx.ω.matrix X + sliceA_r3 ctx.ω.matrix Z := by
          ext r s; simp only [sliceA_r3, Matrix.add_apply, Fin.sum_univ_two]; ring
        have hSmul (c : ℂ) (X : QMat) : sliceA_r3 ctx.ω.matrix (c • X) =
            c • sliceA_r3 ctx.ω.matrix X := by
          ext r s; simp only [sliceA_r3, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
        rw [hAdd, hAdd, hAdd, hSmul (P₁ * A).trace P₁, hSmul (P₂ * A).trace P₂,
          hSmul (E₁₂ᴴ * A).trace E₁₂, hSmul (E₁₂ * A).trace E₁₂ᴴ,
          hZero, hZeroAdj, smul_zero, smul_zero, add_zero, add_zero]
      change sliceA_r3 ctx.ω.matrix A ∈ _
      rw [hLin]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hLe : Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) ≤ 2 := by
      let S : Finset QMat := {sliceA_r3 ctx.ω.matrix P₁, sliceA_r3 ctx.ω.matrix P₂}
      have hSub' : sliceSubspaceA_r3 ctx.ω.matrix ≤ Submodule.span ℂ (S : Set QMat) := by
        simpa [S] using hSub
      calc Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix)
          ≤ Module.finrank ℂ (Submodule.span ℂ (S : Set QMat)) := Submodule.finrank_mono hSub'
        _ ≤ S.card := by simpa using finrank_span_le_card (R := ℂ) (S : Set QMat)
        _ ≤ 2 := Finset.card_le_two
    omega
  exact ⟨sp, hS₁₂_ne, hS₁₂_00, hS₁₂_11⟩

/-! ## Section 2: Active-Vertex Spectral Diagonalization of Every Monomial Bob Gate -/

/-- Active-vertex spectral form of an admitted monomial Bob gate `b` relative to `sp : TiltedBSpectral σ`. -/
structure TiltedBobActiveSpec (H : CMatrix M M) {σ : QMat} (sp : TiltedBSpectral σ) (b : Gate) where
  π : M ≃ M
  V : M → QMat
  U_b : QMat
  α : M → ℂ
  β : M → ℂ
  ξ₁ : ℂ
  ξ₂ : ℂ
  hV_unit : ∀ i, (V i)ᴴ * V i = 1
  hCols : ∀ p j q i, b (p, j) (q, i) = if j = π i then V i p q else 0
  hNorm : ∀ i j, ‖H (π i) (π j)‖ = ‖H i j‖
  hGraph : ∀ i j, H (π i) (π j) ≠ 0 ↔ H i j ≠ 0
  hUb_unit : U_bᴴ * U_b = 1
  hα_unit : ∀ i, α i * star (α i) = 1
  hβ_unit : ∀ i, β i * star (β i) = 1
  hV_active : ∀ i, Active H i → V i = U_b * (α i • sp.P₁ + β i • sp.P₂)
  hξ₁_sign : ξ₁ = 1 ∨ ξ₁ = -1
  hξ₂_sign : ξ₂ = 1 ∨ ξ₂ = -1
  hEdge₁ : ∀ u v, star (α u) * α v * H (π u) (π v) = ξ₁ * H u v
  hEdge₂ : ∀ u v, star (β u) * β v * H (π u) (π v) = ξ₂ * H u v

/-- **Theorem 2 (Active-Vertex Spectral Diagonalization of Every Admitted Monomial Bob Gate):**
Across 100% of `G16Cell_TiltedB ctx`, every admitted Bob gate `b` (`localLiftB b ∈ ctx.G`)
admits a `TiltedBobActiveSpec H sp b` structure. -/
theorem r3_g16_tiltedB_monomial_bob_active_spectral_diag
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g b : Gate) (hg : localLiftA g ∈ ctx.G) (hb : localLiftB b ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hTilt : G16Cell_TiltedB ctx)
    (sp : TiltedBSpectral (reducedA_r3 ctx.swap.ω.matrix)) :
    Nonempty (TiltedBobActiveSpec H sp b) := by
  obtain ⟨lam, hlo, hhi, hSliceB⟩ := hTilt
  obtain ⟨π, V, hV_unit, hCols⟩ :=
    tiltedBob_columns ctx H hH hDiag hNe hKern hr c hc lam hlo hhi hSliceB b hb
  have hLocal : ∀ i, Active H i → ∃ (k : M) (U : QMat), Uᴴ * U = 1 ∧ LocalColumn b i k U :=
    fun i _ => ⟨π i, V i, hV_unit i, fun p j q => hCols p j q i⟩
  obtain ⟨π', V', _, hCols', hNorm'⟩ :=
    r3_g16_active_local_bob_permutation ctx H hH hDiag hNe hKern hSlice hr g hg hG b hb hLocal
  have hπ_agree : ∀ i, Active H i → π i = π' i := by
    intro i hi
    by_contra hne
    have hZ : V i = 0 := by
      ext p q
      have h1 := hCols p (π i) q i
      have h2 := hCols' i hi p (π i) q
      rw [if_pos rfl] at h1; rw [if_neg hne] at h2
      exact h1.symm.trans h2
    have hu := hV_unit i
    rw [hZ, Matrix.mul_zero] at hu
    exact one_ne_zero (congrFun (congrFun hu.symm 0) 0)
  have hActiveEquiv : ∀ i, Active H (π i) ↔ Active H i := by
    let Aset : Finset M := Finset.univ.filter (fun i => Active H i)
    have hImgSub : Aset.map π.toEmbedding ⊆ Aset := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
      have hiA : Active H i := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨j, hij⟩ := hiA
      refine ⟨π' j, ?_⟩
      have hNormNe : ‖H (π' i) (π' j)‖ ≠ 0 := by rw [hNorm' i j]; exact norm_ne_zero_iff.mpr hij
      rw [Equiv.coe_toEmbedding, hπ_agree i ⟨j, hij⟩]
      exact norm_ne_zero_iff.mp hNormNe
    have hImgEq : Aset.map π.toEmbedding = Aset :=
      Finset.eq_of_subset_of_card_le hImgSub (by rw [Finset.card_map])
    intro i; constructor
    · intro hpi
      have hMem : π i ∈ Aset.map π.toEmbedding := by
        rw [hImgEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi⟩
      rcases Finset.mem_map.mp hMem with ⟨j, hj, hje⟩
      exact (π.injective hje) ▸ (Finset.mem_filter.mp hj).2
    · intro hi
      have hMem : π i ∈ Aset := by
        rw [← hImgEq]; exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      exact (Finset.mem_filter.mp hMem).2
  have hNorm : ∀ i j, ‖H (π i) (π j)‖ = ‖H i j‖ := by
    intro i j
    by_cases hij : H i j = 0
    · by_cases hi : Active H i
      · by_cases hj : Active H j
        · rw [hπ_agree i hi, hπ_agree j hj, hNorm' i j]
        · have hne : ¬ Active H (π j) := fun h => hj ((hActiveEquiv j).mp h)
          have h0 : H (π i) (π j) = 0 := by
            by_contra h; exact hne ⟨π i, herm_entry_ne_zero H hH (π i) (π j) h⟩
          rw [hij, h0]
      · have hne : ¬ Active H (π i) := fun h => hi ((hActiveEquiv i).mp h)
        have h0 : H (π i) (π j) = 0 := by by_contra h; exact hne ⟨π j, h⟩
        rw [hij, h0]
    · have hi : Active H i := ⟨j, hij⟩
      have hj : Active H j := ⟨i, herm_entry_ne_zero H hH i j hij⟩
      rw [hπ_agree i hi, hπ_agree j hj, hNorm' i j]
  have hGraph : ∀ i j, H (π i) (π j) ≠ 0 ↔ H i j ≠ 0 := fun i j => by
    rw [← norm_ne_zero_iff (a := H (π i) (π j)), hNorm i j, norm_ne_zero_iff]
  -- Pick a fixed edge `(a₀, b₀)` of `H` and set `U_b := V b₀`!
  have hExistsEdge : ∃ a₀ b₀ : M, H a₀ b₀ ≠ 0 := by
    by_contra hAll; push_neg at hAll
    exact hNe (by ext i j; exact hAll i j)
  obtain ⟨a₀, b₀, hE₀⟩ := hExistsEdge
  let σ : QMat := reducedA_r3 ctx.swap.ω.matrix
  have hσ_herm : σ.IsHermitian := (reducedA_r3_posSemidef ctx.swap.ω).isHermitian
  set U_b : QMat := V b₀ with hUb_def
  have hUb_unit : U_bᴴ * U_b = 1 := hV_unit b₀
  have hUb_unitR : U_b * U_bᴴ = 1 := mul_eq_one_comm.mp hUb_unit
  have hEdgeAlign (u v x y : M) (huv : H u v ≠ 0) (hxy : H x y ≠ 0) :
      (H (π u) (π v) / H u v) • (V v * σ * (V u)ᴴ) =
      (H (π x) (π y) / H x y) • (V y * σ * (V x)ᴴ) :=
    r3_g16_active_local_bob_matching_edge_alignment ctx H hH hDiag hNe hKern hSlice
      g b hg hb hG π V (fun i _ p j q => hCols p j q i) hGraph u v x y huv hxy
  have hRatioUnit (u v : M) (huv : H u v ≠ 0) :
      (H (π u) (π v) / H u v) * star (H (π u) (π v) / H u v) = 1 := by
    have hN : ‖H (π u) (π v) / H u v‖ = 1 := by
      rw [norm_div, hNorm u v, div_self (norm_ne_zero_iff.mpr huv)]
    have hNSq : Complex.normSq (H (π u) (π v) / H u v) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hN]; norm_num
    rw [Complex.star_def, Complex.mul_conj, hNSq]; norm_num
  have hV_sq_const (v : M) (hv : Active H v) :
      V v * (σ * σ) * (V v)ᴴ = U_b * (σ * σ) * U_bᴴ := by
    obtain ⟨u, hvu⟩ := hv
    have huv : H u v ≠ 0 := herm_entry_ne_zero H hH v u hvu
    have hEq := hEdgeAlign u v a₀ b₀ huv hE₀
    have hMul := congrArg (fun Z : QMat => Z * Zᴴ) hEq
    dsimp only at hMul
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hσ_herm.eq,
      Matrix.mul_assoc] at hMul
    have hL : (V v * (σ * ((V u)ᴴ * (V u * (σ * (V v)ᴴ))))) = V v * (σ * σ) * (V v)ᴴ := by
      rw [← Matrix.mul_assoc (V u)ᴴ (V u), hV_unit u, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    have hR : (V b₀ * (σ * ((V a₀)ᴴ * (V a₀ * (σ * (V b₀)ᴴ))))) = U_b * (σ * σ) * U_bᴴ := by
      rw [← Matrix.mul_assoc (V a₀)ᴴ (V a₀), hV_unit a₀, Matrix.one_mul]; simp only [Matrix.mul_assoc, hUb_def]
    rw [mul_comm (star (H (π u) (π v) / H u v)), hRatioUnit u v huv,
        mul_comm (star (H (π a₀) (π b₀) / H a₀ b₀)), hRatioUnit a₀ b₀ hE₀,
        one_smul, one_smul, hL, hR] at hMul
    exact hMul
  have hDiagActive (i : M) (hi : Active H i) :
      ∃ αi βi : ℂ, αi * star αi = 1 ∧ βi * star βi = 1 ∧
        V i = U_b * (αi • sp.P₁ + βi • sp.P₂) := by
    let W : QMat := U_bᴴ * V i
    have hWL : Wᴴ * W = 1 := by
      simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U_b U_bᴴ, hUb_unitR, Matrix.one_mul, hV_unit i]
    have hWR : W * Wᴴ = 1 := mul_eq_one_comm.mp hWL
    have hComm : W * (σ * σ) = (σ * σ) * W := by
      have h1 := hV_sq_const i hi
      have h2 := congrArg (fun Z : QMat => U_bᴴ * Z * (U_b * W)) h1
      dsimp only at h2
      have hL : U_bᴴ * (V i * (σ * σ) * (V i)ᴴ) * (U_b * W) = W * (σ * σ) := by
        calc _ = W * (σ * σ) * (Wᴴ * W) := by
              simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = W * (σ * σ) := by rw [hWL, Matrix.mul_one]
      have hR : U_bᴴ * (U_b * (σ * σ) * U_bᴴ) * (U_b * W) = (σ * σ) * W := by
        calc _ = (U_bᴴ * U_b) * (σ * σ) * ((U_bᴴ * U_b) * W) := by simp only [Matrix.mul_assoc]
          _ = (σ * σ) * W := by rw [hUb_unit, Matrix.one_mul, Matrix.one_mul]
      rw [hL, hR] at h2; exact h2
    obtain ⟨αi, βi, hW⟩ := qmat_comm_spectral_diag sp W hComm
    have hP21 : sp.P₂ * sp.P₁ = 0 := tiltedB_P2_mul_P1 sp
    have hUnit : (αi * star αi) • sp.P₁ + (βi * star βi) • sp.P₂ = sp.P₁ + sp.P₂ := by
      calc (αi * star αi) • sp.P₁ + (βi * star βi) • sp.P₂
          = W * Wᴴ := by
              rw [hW, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
                sp.hP₁_herm.eq, sp.hP₂_herm.eq]
              simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
                sp.hP₁_sq, sp.hP₂_sq, sp.hP_orth, hP21, smul_zero, add_zero, zero_add]
              simp only [mul_comm (star αi), mul_comm (star βi)]
        _ = 1 := hWR
        _ = sp.P₁ + sp.P₂ := sp.hP_sum.symm
    have hαu : αi * star αi = 1 := by
      have h1 := congrArg (fun Z : QMat => (sp.P₁ * Z).trace) hUnit
      dsimp only at h1
      simp only [Matrix.mul_add, Matrix.mul_smul, sp.hP₁_sq, sp.hP_orth, smul_zero, add_zero,
        Matrix.trace_smul, sp.hP₁_tr, smul_eq_mul, mul_one] at h1
      exact h1
    have hβu : βi * star βi = 1 := by
      have h1 := congrArg (fun Z : QMat => (sp.P₂ * Z).trace) hUnit
      dsimp only at h1
      simp only [Matrix.mul_add, Matrix.mul_smul, sp.hP₂_sq, hP21, smul_zero, zero_add,
        Matrix.trace_smul, sp.hP₂_tr, smul_eq_mul, mul_one] at h1
      exact h1
    refine ⟨αi, βi, hαu, hβu, ?_⟩
    calc V i = (U_b * U_bᴴ) * V i := by rw [hUb_unitR, Matrix.one_mul]
      _ = U_b * W := by simp only [W, Matrix.mul_assoc]
      _ = U_b * (αi • sp.P₁ + βi • sp.P₂) := by rw [hW]
  let α : M → ℂ := fun i => if hi : Active H i then (hDiagActive i hi).choose else 1
  let β : M → ℂ := fun i => if hi : Active H i then (hDiagActive i hi).choose_spec.choose else 1
  have hα_unit (i : M) : α i * star (α i) = 1 := by
    by_cases hi : Active H i
    · simp only [α, dif_pos hi]; exact (hDiagActive i hi).choose_spec.choose_spec.1
    · simp [α, dif_neg hi]
  have hβ_unit (i : M) : β i * star (β i) = 1 := by
    by_cases hi : Active H i
    · simp only [β, dif_pos hi]; exact (hDiagActive i hi).choose_spec.choose_spec.2.1
    · simp [β, dif_neg hi]
  have hV_active (i : M) (hi : Active H i) : V i = U_b * (α i • sp.P₁ + β i • sp.P₂) := by
    simp only [α, β, dif_pos hi]; exact (hDiagActive i hi).choose_spec.choose_spec.2.2
  -- Extract global signs `ξ₁, ξ₂ ∈ {1, -1}`!
  have hP21 : sp.P₂ * sp.P₁ = 0 := tiltedB_P2_mul_P1 sp
  have hSand (u v : M) (hu : Active H u) (hv : Active H v) :
      U_bᴴ * (V v * σ * (V u)ᴴ) * U_b =
        ((sp.μ₁ : ℂ) * (star (α u) * α v)) • sp.P₁ +
        ((sp.μ₂ : ℂ) * (star (β u) * β v)) • sp.P₂ := by
    have hStep : V v * σ * (V u)ᴴ =
        U_b * (α v • sp.P₁ + β v • sp.P₂) * ((sp.μ₁ : ℂ) • sp.P₁ + (sp.μ₂ : ℂ) • sp.P₂) *
          (U_b * (α u • sp.P₁ + β u • sp.P₂))ᴴ := by
      rw [hV_active v hv, hV_active u hu]
      exact congrArg (fun X : QMat => U_b * (α v • sp.P₁ + β v • sp.P₂) * X *
        (U_b * (α u • sp.P₁ + β u • sp.P₂))ᴴ) sp.hσ_eq
    rw [hStep]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      sp.hP₁_herm.eq, sp.hP₂_herm.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U_bᴴ U_b, hUb_unit, Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      sp.hP₁_sq, sp.hP₂_sq, sp.hP_orth, hP21, smul_zero, add_zero, zero_add]
    congr 1
    · congr 1; ring
    · congr 1; ring
  let ξ₁ : ℂ := star (α a₀) * α b₀ * (H (π a₀) (π b₀) / H a₀ b₀)
  let ξ₂ : ℂ := star (β a₀) * β b₀ * (H (π a₀) (π b₀) / H a₀ b₀)
  have hAlignBoth (u v : M) (huv : H u v ≠ 0) :
      star (α u) * α v * (H (π u) (π v) / H u v) = ξ₁ ∧
      star (β u) * β v * (H (π u) (π v) / H u v) = ξ₂ := by
    have hu : Active H u := ⟨v, huv⟩
    have hv : Active H v := ⟨u, herm_entry_ne_zero H hH u v huv⟩
    have ha₀ : Active H a₀ := ⟨b₀, hE₀⟩
    have hb₀ : Active H b₀ := ⟨a₀, herm_entry_ne_zero H hH a₀ b₀ hE₀⟩
    have hEq := congrArg (fun Z : QMat => U_bᴴ * Z * U_b) (hEdgeAlign u v a₀ b₀ huv hE₀)
    dsimp only at hEq
    simp only [Matrix.mul_smul, Matrix.smul_mul, hSand u v hu hv, hSand a₀ b₀ ha₀ hb₀] at hEq
    have hμ₁_ne : (sp.μ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [sp.hμ₂_pos, sp.hμ_lt])
    have hμ₂_ne : (sp.μ₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr sp.hμ₂_pos.ne'
    constructor
    · have h1 := congrArg (fun Z : QMat => (sp.P₁ * Z).trace) hEq
      dsimp only at h1
      simp only [Matrix.mul_smul, Matrix.mul_add, sp.hP₁_sq, sp.hP_orth, smul_zero, add_zero,
        Matrix.trace_smul, sp.hP₁_tr, smul_eq_mul, mul_one] at h1
      apply mul_left_cancel₀ hμ₁_ne
      calc (sp.μ₁ : ℂ) * (star (α u) * α v * (H (π u) (π v) / H u v))
          = (H (π u) (π v) / H u v) * ((sp.μ₁ : ℂ) * (star (α u) * α v)) := by ring
        _ = (H (π a₀) (π b₀) / H a₀ b₀) * ((sp.μ₁ : ℂ) * (star (α a₀) * α b₀)) := h1
        _ = (sp.μ₁ : ℂ) * ξ₁ := by simp only [ξ₁]; ring
    · have h2 := congrArg (fun Z : QMat => (sp.P₂ * Z).trace) hEq
      dsimp only at h2
      simp only [Matrix.mul_smul, Matrix.mul_add, sp.hP₂_sq, hP21, smul_zero, zero_add,
        Matrix.trace_smul, sp.hP₂_tr, smul_eq_mul, mul_one] at h2
      apply mul_left_cancel₀ hμ₂_ne
      calc (sp.μ₂ : ℂ) * (star (β u) * β v * (H (π u) (π v) / H u v))
          = (H (π u) (π v) / H u v) * ((sp.μ₂ : ℂ) * (star (β u) * β v)) := by ring
        _ = (H (π a₀) (π b₀) / H a₀ b₀) * ((sp.μ₂ : ℂ) * (star (β a₀) * β b₀)) := h2
        _ = (sp.μ₂ : ℂ) * ξ₂ := by simp only [ξ₂]; ring
  have hSignOf (φ : M → ℂ) (hφ : ∀ i, φ i * star (φ i) = 1)
      (hAl : ∀ u v, H u v ≠ 0 → star (φ u) * φ v * (H (π u) (π v) / H u v) =
        star (φ a₀) * φ b₀ * (H (π a₀) (π b₀) / H a₀ b₀)) :
      let ξ := star (φ a₀) * φ b₀ * (H (π a₀) (π b₀) / H a₀ b₀)
      (ξ = 1 ∨ ξ = -1) ∧ ∀ u v, star (φ u) * φ v * H (π u) (π v) = ξ * H u v := by
    dsimp only
    set ξ := star (φ a₀) * φ b₀ * (H (π a₀) (π b₀) / H a₀ b₀)
    have hStar : star ξ = ξ := by
      have hE₀' : H b₀ a₀ ≠ 0 := herm_entry_ne_zero H hH a₀ b₀ hE₀
      have hHba : H b₀ a₀ = star (H a₀ b₀) := (congrFun (congrFun hH.eq b₀) a₀).symm
      have hHπba : H (π b₀) (π a₀) = star (H (π a₀) (π b₀)) :=
        (congrFun (congrFun hH.eq (π b₀)) (π a₀)).symm
      calc star ξ = star (φ b₀) * φ a₀ * (star (H (π a₀) (π b₀)) / star (H a₀ b₀)) := by
            simp only [ξ, star_mul', star_div₀, star_star]; ring
        _ = star (φ b₀) * φ a₀ * (H (π b₀) (π a₀) / H b₀ a₀) := by rw [← hHπba, ← hHba]
        _ = ξ := hAl b₀ a₀ hE₀'
    have hSq : ξ * ξ = 1 := by
      have hNormφ (i : M) : ‖φ i‖ = 1 := by
        have h1 : Complex.normSq (φ i) = 1 := by
          have h := congrArg Complex.re (hφ i)
          simpa [Complex.star_def, Complex.mul_conj] using h
        rw [← Real.sqrt_one, ← h1, Complex.norm_def]
      have hNormξ : ‖ξ‖ = 1 := by
        simp only [ξ, norm_mul, norm_div, norm_star, hNormφ, hNorm a₀ b₀, one_mul]
        exact div_self (norm_ne_zero_iff.mpr hE₀)
      have hNSq : Complex.normSq ξ = 1 := by rw [Complex.normSq_eq_norm_sq, hNormξ]; norm_num
      calc ξ * ξ = ξ * star ξ := by rw [hStar]
        _ = (Complex.normSq ξ : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
        _ = 1 := by rw [hNSq]; norm_num
    have hSign : ξ = 1 ∨ ξ = -1 := by
      have hF : (ξ - 1) * (ξ + 1) = 0 := by linear_combination hSq
      rcases mul_eq_zero.mp hF with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    refine ⟨hSign, fun u v => ?_⟩
    by_cases huv : H u v = 0
    · have hπ0 : H (π u) (π v) = 0 := by by_contra hne; exact ((hGraph u v).mp hne) huv
      rw [huv, hπ0, mul_zero, mul_zero]
    · have h1 := hAl u v huv
      calc star (φ u) * φ v * H (π u) (π v)
          = (star (φ u) * φ v * (H (π u) (π v) / H u v)) * H u v := by field_simp [huv]
        _ = ξ * H u v := by rw [h1]
  obtain ⟨hξ₁_sign, hEdge₁⟩ := hSignOf α hα_unit (fun u v huv => (hAlignBoth u v huv).1)
  obtain ⟨hξ₂_sign, hEdge₂⟩ := hSignOf β hβ_unit (fun u v huv => (hAlignBoth u v huv).2)
  exact ⟨⟨π, V, U_b, α, β, ξ₁, ξ₂, hV_unit, hCols, hNorm, hGraph, hUb_unit, hα_unit, hβ_unit,
    hV_active, hξ₁_sign, hξ₂_sign, hEdge₁, hEdge₂⟩⟩

/-! ## Section 3: Unconditional Equal Edge Sign (`ξ₁ = ξ₂`) & Connected-Component Constancy -/

/-- **Theorem 3 (Unconditional `ξ₁ = ξ₂` Across 100% of `G16_C1_TILTED_B`):**
For EVERY admitted monomial Bob gate `b` (`spec : TiltedBobActiveSpec H sp b`) on an instance
of `G16Cell_TiltedB ctx` with `hr3 : finrank = 3`, `ξ₁ = ξ₂` unconditionally, hence the phase
ratio `γ i := spec.β i * star (spec.α i)` is **constant on every connected component of `H`**. -/
theorem r3_g16_tiltedB_monomial_bob_equal_edge_sign
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr3 : Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) = 3)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g b : Gate) (hg : localLiftA g ∈ ctx.G) (hb : localLiftB b ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T)
    (hTilt : G16Cell_TiltedB ctx)
    (sp : TiltedBSpectral (reducedA_r3 ctx.swap.ω.matrix))
    (hS₁₂_ne : sliceA_r3 ctx.ω.matrix sp.E₁₂ ≠ 0)
    (hS₁₂_00 : sliceA_r3 ctx.ω.matrix sp.E₁₂ 0 0 = 0)
    (hS₁₂_11 : sliceA_r3 ctx.ω.matrix sp.E₁₂ 1 1 = 0)
    (spec : TiltedBobActiveSpec H sp b) :
    spec.ξ₁ = spec.ξ₂ ∧
    ∀ u v : M, H u v ≠ 0 →
      spec.β u * star (spec.α u) = spec.β v * star (spec.α v) := by
  have hr2 : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) := by omega
  have hSame : spec.ξ₁ = spec.ξ₂ := by
    by_contra hDiff
    have hNeg : spec.ξ₂ = -spec.ξ₁ := by
      rcases spec.hξ₁_sign with h1 | h1 <;> rcases spec.hξ₂_sign with h2 | h2
      · exact absurd (h1.trans h2.symm) hDiff
      · rw [h1, h2]
      · rw [h1, h2]; norm_num
      · exact absurd (h1.trans h2.symm) hDiff
    -- Step 3.1: Ensure an edge outside `compSet c` exists (otherwise `CloseAll.lean:813` gives `False` directly!).
    have hOutEdge : ∃ u v : M, H u v ≠ 0 ∧ (u ∉ compSet H hH c ∨ v ∉ compSet H hH c) := by
      by_contra hNoOut
      push_neg at hNoOut
      obtain ⟨lam, hlo, hhi, hSliceB⟩ := hTilt
      have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
        change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
        rwa [finrank_sliceSubspaceA_r3_swap]
      apply r3_ge3_g16A_exclusion_of_monomialB_and_at_most_two_edge_components
        ctx H hH hDiag hNe hKern hSlice hr2 c hc g hg hG ?_ word hWord hT ?_
      · intro d e f hd _ _
        -- `d` has card 2, so it has an edge `(x, y)` which must lie inside `compSet c` — impossible since `|compSet c| ≥ 3`!
        obtain ⟨x, hx⟩ := compSet_nonempty H hH d
        have hxd : compOf H hH x = d := (Finset.mem_filter.mp hx).2
        have hOther : ∃ y ∈ compSet H hH d, y ≠ x := by
          by_contra hOnly; push_neg at hOnly
          have hSub : compSet H hH d ⊆ {x} := fun y hy => Finset.mem_singleton.mpr (hOnly y hy)
          have hLe := Finset.card_le_card hSub
          rw [hd, Finset.card_singleton] at hLe; omega
        obtain ⟨y, hy, hyx⟩ := hOther
        have hReach := (compOf_eq_iff H hH x y).mp (hxd.trans (Finset.mem_filter.mp hy).2.symm)
        have hHasNbr : ∃ z, H x z ≠ 0 := by
          rcases Relation.ReflTransGen.cases_head hReach with rfl | ⟨z, hstep, _⟩
          · exact absurd rfl hyx
          · exact ⟨z, hstep.2⟩
        obtain ⟨z, hxz⟩ := hHasNbr
        have hxC : x ∈ compSet H hH c := (hNoOut x z hxz).1
        have hdc : d = c := hxd.symm.trans (Finset.mem_filter.mp hxC).2
        rw [hdc] at hd; omega
      · intro b' hb'
        have hb'Swap := (liftA_mem_swap_iff ctx b').mpr (hWord _ hb')
        exact r3_ge3_tilted_split_or_local_empty ctx.swap H hH hDiag hNe
          (fun X => (swap_kernel ctx X).trans (hKern X)) c hc hrB lam hlo.le hhi hlo.ne' hSliceB b' hb'Swap
    obtain ⟨u_out, v_out, hHout, hOutSide⟩ := hOutEdge
    -- Step 3.2: Define `γ i := β i * star (α i)` (`‖γ i‖ = 1`, `γ v = -γ u` on every edge of `H`).
    let γ : M → ℂ := fun i => spec.β i * star (spec.α i)
    have hγ_unit (i : M) : γ i * star (γ i) = 1 := by
      simp only [γ, star_mul', star_star]
      calc spec.β i * star (spec.α i) * (star (spec.β i) * spec.α i)
          = (spec.α i * star (spec.α i)) * (spec.β i * star (spec.β i)) := by ring
        _ = 1 := by rw [spec.hα_unit i, spec.hβ_unit i, mul_one]
    have hγ_anti (u v : M) (huv : H u v ≠ 0) : γ v = -γ u := by
      have h1 := spec.hEdge₁ u v
      have h2 := spec.hEdge₂ u v
      rw [hNeg] at h2
      have hπ : H (spec.π u) (spec.π v) ≠ 0 := (spec.hGraph u v).mpr huv
      have hRat : star (spec.β u) * spec.β v = -(star (spec.α u) * spec.α v) := by
        apply mul_right_cancel₀ hπ
        rw [h2, neg_mul, ← h1]; ring
      calc γ v = (spec.β u * star (spec.β u)) * γ v := by rw [spec.hβ_unit u, one_mul]
        _ = spec.β u * (star (spec.β u) * spec.β v) * star (spec.α v) := by simp only [γ]; ring
        _ = spec.β u * (-(star (spec.α u) * spec.α v)) * star (spec.α v) := by rw [hRat]
        _ = -(spec.β u * star (spec.α u)) * (spec.α v * star (spec.α v)) := by ring
        _ = -γ u := by rw [spec.hα_unit v, mul_one]
    -- Step 3.3: Extract `r3_g16_comp_structure` for `g` on `compSet c`!
    obtain ⟨hc4, hσA_half, cK_fwd, cK_inv, ε_fwd, ε_inv, T, J_X,
      hcK_ne, hcKi_ne, _, hε_fwd, hε_inv, hT4, hT_noniso, hT_closed,
      hKc_sq, hJ3_sq, hMoveG, hPullZ_L, hPullZ_R, hPushZ_L, hPushZ_R,
      hJX_herm, hJX_sq, _, hJX_anti, hG_X, _⟩ :=
      r3_g16_comp_structure ctx hr2 H hH hDiag hNe hKern hSlice c hc g hg hG
    set Pc : CMatrix M M := mediatorSupportProj (compSet H hH c) with hPc_def
    set PT : CMatrix M M := mediatorSupportProj T with hPT_def
    have hPc_eq : (Matrix.diagonal fun i => if compOf H hH i = c then (1 : ℂ) else 0) = Pc := by
      ext i j; by_cases h : i = j <;> simp [Pc, mediatorSupportProj, compSet, h]
    have hPT_eq : (Matrix.diagonal fun k => if k ∈ T then (1 : ℂ) else 0) = PT := rfl
    rw [hPc_eq] at hKc_sq hMoveG hPullZ_L hPullZ_R hG_X
    rw [hPT_eq] at hJ3_sq hMoveG hPushZ_L hPushZ_R hJX_sq
    let Kc : CMatrix M M := fun i j =>
      if compOf H hH i = c ∧ compOf H hH j = c then ((cK_fwd / 2 : ℝ) : ℂ) * H i j else 0
    let J3 : CMatrix M M := Matrix.of fun m n =>
      if m ∈ T ∧ n ∈ T then ((cK_inv / 2 : ℝ) : ℂ) * H m n else 0
    have hgl : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
    have hgr : g * gᴴ = 1 := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
    -- Define `Dγ := Matrix.diagonal (fun i => if i ∈ T then γ i else 0)` and `Q := gᴴ * (1_A ⊗ Dγ) * g`!
    let Dγ : CMatrix M M := Matrix.diagonal (fun i => if i ∈ T then γ i else 0)
    have hDγ_anti_J3 : Dγ * J3 = -(J3 * Dγ) := by
      ext m n
      simp only [Dγ, J3, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply, Matrix.of_apply]
      by_cases hm : m ∈ T <;> by_cases hn : n ∈ T <;> simp only [hm, hn, and_true, and_false,
        ite_true, ite_false, zero_mul, mul_zero, neg_zero]
      by_cases hmn : H m n = 0
      · simp [hmn]
      · rw [hγ_anti m n hmn]; ring
    have hDγ_mul_PT : Dγ * PT = Dγ := by
      ext i j; by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ T <;> simp [Dγ, PT, mediatorSupportProj, hi]
      · simp [Dγ, PT, mediatorSupportProj, hij]
    have hPT_mul_Dγ : PT * Dγ = Dγ := by
      ext i j; by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ T <;> simp [Dγ, PT, mediatorSupportProj, hi]
      · simp [Dγ, PT, mediatorSupportProj, hij]
    -- Show `Q := gᴴ * (1_A ⊗ Dγ) * g` is supported on `compSet c`, anticommutes with `pauliZ ⊗ Pc`, and commutes with `1_A ⊗ Kc`!
    let Q : Gate := gᴴ * ((1 : QMat) ⊗ₖ Dγ) * g
    have hMoveG_inv : gᴴ * Qproj T * g = Qproj (compSet H hH c) := by
      calc gᴴ * Qproj T * g = gᴴ * (g * Qproj (compSet H hH c) * gᴴ) * g := by rw [hMoveG]
        _ = (gᴴ * g) * Qproj (compSet H hH c) * (gᴴ * g) := by simp only [Matrix.mul_assoc]
        _ = Qproj (compSet H hH c) := by rw [hgl, Matrix.one_mul, Matrix.mul_one]
    have hQ_suppL : Qproj (compSet H hH c) * Q = Q := by
      calc Qproj (compSet H hH c) * Q
          = gᴴ * (Qproj T * ((1 : QMat) ⊗ₖ Dγ)) * g := by
              rw [← hMoveG_inv]; simp only [Q, Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
        _ = Q := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hPT_mul_Dγ]
    have hQ_suppR : Q * Qproj (compSet H hH c) = Q := by
      calc Q * Qproj (compSet H hH c)
          = gᴴ * (((1 : QMat) ⊗ₖ Dγ) * Qproj T) * g := by
              rw [← hMoveG_inv]; simp only [Q, Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
        _ = Q := by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hDγ_mul_PT]
    have hQ_unit : Qᴴ * Q = Qproj (compSet H hH c) := by
      have hDγ_u : Dγᴴ * Dγ = PT := by
        ext i j
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst hij; by_cases hi : i ∈ T
            · simp [Dγ, PT, mediatorSupportProj, Matrix.conjTranspose_apply, hi]
              rw [mul_comm, ← Complex.star_def, hγ_unit i]
            · simp [Dγ, PT, mediatorSupportProj, Matrix.conjTranspose_apply, hi]
          · simp [Dγ, PT, mediatorSupportProj, Matrix.conjTranspose_apply, hij]
        · intro k _ hki; simp [Dγ, Matrix.conjTranspose_apply, hki]
        · simp
      calc Qᴴ * Q = gᴴ * (((1 : QMat) ⊗ₖ Dγ)ᴴ * ((1 : QMat) ⊗ₖ Dγ)) * g := by
            simp only [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
        _ = gᴴ * Qproj T * g := by
            rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
              Matrix.one_mul, hDγ_u]
        _ = Qproj (compSet H hH c) := hMoveG_inv
    have hQ_antiZ : (pauliZ ⊗ₖ (1 : CMatrix M M)) * Q = -(Q * (pauliZ ⊗ₖ (1 : CMatrix M M))) := by
      have hPushZ' : g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ * Qproj T = (ε_inv : ℂ) • ((1 : QMat) ⊗ₖ J3) := hPushZ_R
      have hPushZ'' : Qproj T * (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) = (ε_inv : ℂ) • ((1 : QMat) ⊗ₖ J3) := hPushZ_L
      have h1 : g * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * Q) * gᴴ =
          (ε_inv : ℂ) • ((1 : QMat) ⊗ₖ (J3 * Dγ)) := by
        calc g * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * Q) * gᴴ
            = (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) * ((1 : QMat) ⊗ₖ Dγ) * (g * gᴴ) := by
                simp only [Q, Matrix.mul_assoc]
          _ = (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) * (Qproj T * ((1 : QMat) ⊗ₖ Dγ)) := by
                rw [hgr, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPT_mul_Dγ]
          _ = (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ * Qproj T) * ((1 : QMat) ⊗ₖ Dγ) := by
                simp only [Matrix.mul_assoc]
          _ = (ε_inv : ℂ) • ((1 : QMat) ⊗ₖ (J3 * Dγ)) := by
                rw [hPushZ', Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      have h2 : g * (Q * (pauliZ ⊗ₖ (1 : CMatrix M M))) * gᴴ =
          (ε_inv : ℂ) • ((1 : QMat) ⊗ₖ (Dγ * J3)) := by
        calc g * (Q * (pauliZ ⊗ₖ (1 : CMatrix M M))) * gᴴ
            = (g * gᴴ) * ((1 : QMat) ⊗ₖ Dγ) * (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) := by
                simp only [Q, Matrix.mul_assoc]
          _ = (((1 : QMat) ⊗ₖ Dγ) * Qproj T) * (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) := by
                rw [hgr, Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hDγ_mul_PT]
          _ = ((1 : QMat) ⊗ₖ Dγ) * (Qproj T * (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ)) := by
                simp only [Matrix.mul_assoc]
          _ = (ε_inv : ℂ) • ((1 : QMat) ⊗ₖ (Dγ * J3)) := by
                rw [hPushZ'', Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      have hConj : g * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * Q) * gᴴ =
          -(g * (Q * (pauliZ ⊗ₖ (1 : CMatrix M M))) * gᴴ) := by
        rw [h1, h2, hDγ_anti_J3, show ((1 : QMat) ⊗ₖ (-(J3 * Dγ))) = -((1 : QMat) ⊗ₖ (J3 * Dγ)) by
          ext ⟨p, i⟩ ⟨q, j⟩; simp [Matrix.kroneckerMap_apply], smul_neg, neg_neg]
      have hBack := congrArg (fun Z : Gate => gᴴ * Z * g) hConj
      dsimp only at hBack
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ g, hgl,
        Matrix.one_mul, Matrix.mul_one] at hBack
      exact hBack
    have hQ_commKc : ((1 : QMat) ⊗ₖ Kc) * Q = Q * ((1 : QMat) ⊗ₖ Kc) := by
      have hε_ne : (ε_fwd : ℂ) ≠ 0 := by rcases hε_fwd with rfl | rfl <;> norm_num
      have hPullL' : Qproj (compSet H hH c) * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) =
          (ε_fwd : ℂ) • ((1 : QMat) ⊗ₖ Kc) := hPullZ_L
      have hPullR' : gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g * Qproj (compSet H hH c) =
          (ε_fwd : ℂ) • ((1 : QMat) ⊗ₖ Kc) := hPullZ_R
      have hMul : (ε_fwd : ℂ) • (((1 : QMat) ⊗ₖ Kc) * Q) = (ε_fwd : ℂ) • (Q * ((1 : QMat) ⊗ₖ Kc)) := by
        conv_lhs => rw [← Matrix.smul_mul, ← hPullL']
        conv_rhs => rw [← Matrix.mul_smul, ← hPullR']
        calc Qproj (compSet H hH c) * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * Q
            = Qproj (compSet H hH c) * (gᴴ * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * ((g * gᴴ) * ((1 : QMat) ⊗ₖ Dγ))) * g) := by
                simp only [Q, Matrix.mul_assoc]
          _ = Qproj (compSet H hH c) * (gᴴ * (pauliZ ⊗ₖ Dγ) * g) := by
                rw [hgr, Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
          _ = gᴴ * (Qproj T * (pauliZ ⊗ₖ Dγ)) * g := by
                rw [← hMoveG_inv]
                calc (gᴴ * Qproj T * g) * (gᴴ * (pauliZ ⊗ₖ Dγ) * g)
                    = gᴴ * (Qproj T * ((g * gᴴ) * (pauliZ ⊗ₖ Dγ))) * g := by simp only [Matrix.mul_assoc]
                  _ = gᴴ * (Qproj T * (pauliZ ⊗ₖ Dγ)) * g := by rw [hgr, Matrix.one_mul]
          _ = gᴴ * ((pauliZ ⊗ₖ Dγ) * Qproj T) * g := by
                rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
                  hPT_mul_Dγ, hDγ_mul_PT]
          _ = gᴴ * (pauliZ ⊗ₖ Dγ) * g * Qproj (compSet H hH c) := by
                rw [← hMoveG_inv]
                calc gᴴ * ((pauliZ ⊗ₖ Dγ) * Qproj T) * g
                    = gᴴ * ((pauliZ ⊗ₖ Dγ) * ((g * gᴴ) * Qproj T)) * g := by rw [hgr, Matrix.one_mul]
                  _ = (gᴴ * (pauliZ ⊗ₖ Dγ) * g) * (gᴴ * Qproj T * g) := by simp only [Matrix.mul_assoc]
          _ = Q * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g * Qproj (compSet H hH c)) := by
                calc gᴴ * (pauliZ ⊗ₖ Dγ) * g * Qproj (compSet H hH c)
                    = gᴴ * (((1 : QMat) ⊗ₖ Dγ) * ((g * gᴴ) * (pauliZ ⊗ₖ (1 : CMatrix M M)))) * g * Qproj (compSet H hH c) := by
                        rw [hgr, Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
                  _ = Q * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g * Qproj (compSet H hH c)) := by
                        simp only [Q, Matrix.mul_assoc]
      exact (smul_right_injective Gate hε_ne) hMul
    -- Since `Q` anticommutes with `pauliZ ⊗ 1`, its `(0,0)` and `(1,1)` blocks vanish!
    have hQ_diag0 (p : Qubit) (i j : M) : Q (p, i) (p, j) = 0 := by
      have h := congrFun (congrFun hQ_antiZ (p, i)) (p, j)
      have hL : ((pauliZ ⊗ₖ (1 : CMatrix M M)) * Q) (p, i) (p, j) = pauliZ p p * Q (p, i) (p, j) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p, Finset.sum_eq_single i]
        · simp [Matrix.kroneckerMap_apply]
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hx)]
        · simp
        · intro r _ hr'; apply Finset.sum_eq_zero; intro x _
          rcases qubit_cases p with rfl | rfl <;> rcases qubit_cases r with rfl | rfl <;>
            (first | exact absurd rfl hr' | simp [Matrix.kroneckerMap_apply, pauliZ])
        · simp
      have hR : (-(Q * (pauliZ ⊗ₖ (1 : CMatrix M M)))) (p, i) (p, j) = -(pauliZ p p * Q (p, i) (p, j)) := by
        rw [Matrix.neg_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p, Finset.sum_eq_single j]
        · simp [Matrix.kroneckerMap_apply, mul_comm]
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hx]
        · simp
        · intro r _ hr'; apply Finset.sum_eq_zero; intro x _
          rcases qubit_cases p with rfl | rfl <;> rcases qubit_cases r with rfl | rfl <;>
            (first | exact absurd rfl hr' | simp [Matrix.kroneckerMap_apply, pauliZ])
        · simp
      rw [hL, hR] at h
      have h2 : (2 * pauliZ p p) * Q (p, i) (p, j) = 0 := by linear_combination h
      have hPZ : 2 * pauliZ p p ≠ 0 := by fin_cases p <;> norm_num [pauliZ]
      exact (mul_eq_zero.mp h2).resolve_left hPZ
    -- Step 3.4: Apply `ctx.hAnn W` with `W := localLiftB b * localLiftA g ∈ ctx.G` and `O_B := U_b * sp.E₁₂ * U_bᴴ`!
    let W : WMat := localLiftB b * localLiftA g
    have hW : W ∈ ctx.G := ctx.hG_mul _ hb _ hg
    let OB : QMat := spec.U_b * sp.E₁₂ * spec.U_bᴴ
    have hUb_R : spec.U_b * spec.U_bᴴ = 1 := mul_eq_one_comm.mp spec.hUb_unit
    have hP21 : sp.P₂ * sp.P₁ = 0 := tiltedB_P2_mul_P1 sp
    have hBobOB (m : M) (hm : m ∈ T) :
        (spec.V m)ᴴ * OB * spec.V m = γ m • sp.E₁₂ := by
      have hmA : Active H m := by
        obtain ⟨n, _, hmn⟩ := hT_noniso m hm; exact ⟨n, hmn⟩
      have hP2E : sp.P₂ * sp.E₁₂ = 0 := by
        rw [← sp.hE_left, ← Matrix.mul_assoc, hP21, Matrix.zero_mul]
      have hEP1 : sp.E₁₂ * sp.P₁ = 0 := by
        rw [← sp.hE_right, Matrix.mul_assoc, hP21, Matrix.mul_zero]
      calc (spec.V m)ᴴ * OB * spec.V m
          = (star (spec.α m) • sp.P₁ + star (spec.β m) • sp.P₂) *
              ((spec.U_bᴴ * spec.U_b) * sp.E₁₂ * (spec.U_bᴴ * spec.U_b)) *
              (spec.α m • sp.P₁ + spec.β m • sp.P₂) := by
              rw [spec.hV_active m hmA]
              simp only [OB, Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
                sp.hP₁_herm.eq, sp.hP₂_herm.eq, Matrix.mul_assoc]
        _ = (star (spec.α m) • sp.P₁ + star (spec.β m) • sp.P₂) * sp.E₁₂ *
              (spec.α m • sp.P₁ + spec.β m • sp.P₂) := by
              rw [spec.hUb_unit, Matrix.one_mul, Matrix.mul_one]
        _ = γ m • sp.E₁₂ := by
              simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
                sp.hE_left, sp.hE_right, hP2E, hEP1, smul_zero, add_zero, zero_add, γ]
    -- Compute `r3_gate_obs_in_L_complex` for `W` and `O_A ⊗ OB` on `compSet c × compSet c`!
    set r : ℂ := sliceA_r3 ctx.ω.matrix sp.E₁₂ 0 1 with hr_def
    set s : ℂ := sliceA_r3 ctx.ω.matrix sp.E₁₂ 1 0 with hs_def
    have hrs_ne : r ≠ 0 ∨ s ≠ 0 := by
      by_contra hBoth; push_neg at hBoth
      apply hS₁₂_ne; ext p q
      fin_cases p <;> fin_cases q
      · exact hS₁₂_00
      · exact hBoth.1
      · exact hBoth.2
      · exact hS₁₂_11
    have hReadout_in_L (OA : QMat) :
        ∃ (d : M → ℂ) (lam : ℂ), ∀ i ∈ compSet H hH c, ∀ j ∈ compSet H hH c,
          r * (gᴴ * (OA ⊗ₖ Dγ) * g) (1, i) (0, j) +
          s * (gᴴ * (OA ⊗ₖ Dγ) * g) (0, i) (1, j) =
          (Matrix.diagonal d + lam • H) i j := by
      obtain ⟨d, lam, hL⟩ := r3_gate_obs_in_L_complex ctx H hDiag hNe hKern W hW (OA ⊗ₖ OB)
      refine ⟨d, lam, fun i hi j hj => ?_⟩
      have hAt := congrFun (congrFun hL i) j
      rw [← hAt]
      -- Expand `weightedBusEffect ctx.ω.matrix (Wᴴ * ((OA ⊗ OB) ⊗ 1_M) * W) i j`!
      have hG_out (p : Qubit) (m : M) (hm : m ∉ T) (q : Qubit) (k : M) (hk : k ∈ compSet H hH c) :
          g (p, m) (q, k) = 0 := by
        have hInter : Qproj T * g = g * Qproj (compSet H hH c) := by
          rw [← hMoveG, Matrix.mul_assoc (g * _), hgl, Matrix.mul_one]
        have h0 := congrFun (congrFun hInter (p, m)) (q, k)
        have hL0 : (Qproj T * g) (p, m) (q, k) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          apply Finset.sum_eq_zero; intro r1 _; apply Finset.sum_eq_zero; intro x _
          by_cases hx : x = m
          · subst hx; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hm]
          · simp [Matrix.kroneckerMap_apply, mediatorSupportProj, Ne.symm hx]
        have hR0 : (g * Qproj (compSet H hH c)) (p, m) (q, k) = g (p, m) (q, k) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q, Finset.sum_eq_single k]
          · simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hk]
          · intro x _ hx; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hx]
          · simp
          · intro r1 _ hr1; apply Finset.sum_eq_zero; intro x _
            simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hr1]
          · simp
        rw [hL0, hR0] at h0; exact h0.symm
      -- Show `Wᴴ * ((OA ⊗ OB) ⊗ 1_M) * W` at `(a1, b1, i), (a2, b2, j)` equals `sp.E₁₂ b1 b2 * (gᴴ * (OA ⊗ Dγ) * g) (a1, i) (a2, j)`!
      have hEntry (a1 b1 a2 b2 : Qubit) :
          (Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix M M)) * W) ((a1, b1), i) ((a2, b2), j) =
            sp.E₁₂ b1 b2 * (gᴴ * (OA ⊗ₖ Dγ) * g) (a1, i) (a2, j) := by
        have hBobConj (p1 q1 p2 q2 : Qubit) (m1 m2 : M) (hm1 : m1 ∈ T) :
            ((localLiftB b)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix M M)) * localLiftB b) ((p1, q1), m1) ((p2, q2), m2) =
              if m1 = m2 then OA p1 p2 * (γ m1 * sp.E₁₂ q1 q2) else 0 := by
          -- Direct computation using `spec.hCols` and `hBobOB m1 hm1`!
          have hStep1 (r1 s1 : Qubit) (k : M) :
              (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix M M)) * localLiftB b) ((r1, s1), k) ((p2, q2), m2) =
                if k = spec.π m2 then OA r1 p2 * (OB * spec.V m2) s1 q2 else 0 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single p2]
            · rw [Finset.sum_comm, Finset.sum_eq_single k]
              · by_cases hk : k = spec.π m2
                · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one,
                    HeadlineShadowGQFTExclusion.localLiftB_apply, if_true, one_mul, spec.hCols,
                    hk, Matrix.mul_apply, Fin.sum_univ_two]
                  ring
                · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one,
                    HeadlineShadowGQFTExclusion.localLiftB_apply, if_true, spec.hCols,
                    hk, if_false, mul_zero, Finset.sum_const_zero]
              · intro x _ hx; apply Finset.sum_eq_zero; intro t _
                simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hx)]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a' _ ha'
              apply Finset.sum_eq_zero; intro t _; apply Finset.sum_eq_zero; intro x _
              simp [HeadlineShadowGQFTExclusion.localLiftB_apply, ha']
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single p1]
          · rw [Finset.sum_comm, Finset.sum_eq_single (spec.π m1)]
            · simp only [Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftB_apply,
                if_true, one_mul, spec.hCols, hStep1]
              by_cases hm : m1 = m2
              · subst hm
                simp only [if_true]
                have hBobAt := congrFun (congrFun (hBobOB m1 hm1) q1) q2
                simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
                  Fin.sum_univ_two] at hBobAt ⊢
                calc star (spec.V m1 0 q1) * (OA p1 p2 * (OB 0 0 * spec.V m1 0 q2 + OB 0 1 * spec.V m1 1 q2)) +
                     star (spec.V m1 1 q1) * (OA p1 p2 * (OB 1 0 * spec.V m1 0 q2 + OB 1 1 * spec.V m1 1 q2))
                    = OA p1 p2 * ((star (spec.V m1 0 q1) * OB 0 0 + star (spec.V m1 1 q1) * OB 1 0) * spec.V m1 0 q2 +
                        (star (spec.V m1 0 q1) * OB 0 1 + star (spec.V m1 1 q1) * OB 1 1) * spec.V m1 1 q2) := by ring
                  _ = OA p1 p2 * (γ m1 * sp.E₁₂ q1 q2) := by rw [hBobAt]
              · have hπne : spec.π m1 ≠ spec.π m2 := fun h => hm (spec.π.injective h)
                simp [hm, hπne]
            · intro k _ hk; apply Finset.sum_eq_zero; intro s1 _
              simp [Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftB_apply, spec.hCols, hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro r1 _ hr1; apply Finset.sum_eq_zero; intro s1 _; apply Finset.sum_eq_zero; intro k _
            simp [Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftB_apply, hr1]
          · intro h; exact absurd (Finset.mem_univ _) h
        -- Now conjugate by `localLiftA g`:
        have hWsplit : Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix M M)) * W =
            (localLiftA g)ᴴ * ((localLiftB b)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix M M)) * localLiftB b) * localLiftA g := by
          simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hWsplit, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_comm, Finset.sum_eq_single b2]
        · -- simplify inner product `(localLiftA g)ᴴ * Mid`
          have hMid (p2 : Qubit) (m2 : M) :
              ((localLiftA g)ᴴ * ((localLiftB b)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix M M)) * localLiftB b))
                ((a1, b1), i) ((p2, b2), m2) =
                if m2 ∈ T then
                  (∑ p1 : Qubit, star (g (p1, m2) (a1, i)) * OA p1 p2) * (γ m2 * sp.E₁₂ b1 b2)
                else 0 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
            rw [Finset.sum_comm, Finset.sum_eq_single b1]
            · rw [Finset.sum_comm, Finset.sum_eq_single m2]
              · by_cases hm2 : m2 ∈ T
                · rw [if_pos hm2]
                  simp only [Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftA_apply,
                    if_true, one_mul]
                  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro p1 _
                  rw [hBobConj p1 b1 p2 b2 m2 m2 hm2, if_pos rfl]; ring
                · rw [if_neg hm2]
                  apply Finset.sum_eq_zero; intro p1 _
                  rw [Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftA_apply,
                    if_pos rfl, one_mul, hG_out p1 m2 hm2 a1 i hi, star_zero, zero_mul]
              · intro m1 _ hm12; apply Finset.sum_eq_zero; intro p1 _
                by_cases hm1T : m1 ∈ T
                · rw [hBobConj p1 b1 p2 b2 m1 m2 hm1T, if_neg hm12, mul_zero]
                · rw [Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftA_apply,
                    if_pos rfl, one_mul, hG_out p1 m1 hm1T a1 i hi, star_zero, zero_mul]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro q1 _ hq1; apply Finset.sum_eq_zero; intro p1 _; apply Finset.sum_eq_zero; intro m1 _
              simp [Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftA_apply, hq1]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp only [hMid, HeadlineShadowGQFTExclusion.localLiftA_apply, if_true, one_mul]
          -- Compare with `sp.E₁₂ b1 b2 * (gᴴ * (OA ⊗ Dγ) * g) (a1, i) (a2, j)`!
          have hRHS : (gᴴ * (OA ⊗ₖ Dγ) * g) (a1, i) (a2, j) =
              ∑ p2 : Qubit, ∑ m2 : M,
                (if m2 ∈ T then (∑ p1 : Qubit, star (g (p1, m2) (a1, i)) * OA p1 p2) * γ m2 else 0) *
                g (p2, m2) (a2, j) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            apply Finset.sum_congr rfl; intro p2 _
            apply Finset.sum_congr rfl; intro m2 _
            congr 1
            rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
            rw [Finset.sum_eq_single m2]
            · by_cases hm2 : m2 ∈ T
              · rw [if_pos hm2, Finset.sum_mul]
                apply Finset.sum_congr rfl; intro p1 _
                simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Dγ, hm2, mul_assoc]
              · rw [if_neg hm2]
                apply Finset.sum_eq_zero; intro p1 _
                simp [Matrix.kroneckerMap_apply, Dγ, hm2]
            · intro m1 _ hm12; apply Finset.sum_eq_zero; intro p1 _
              simp [Matrix.kroneckerMap_apply, Dγ, Matrix.diagonal_apply_ne _ hm12]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hRHS, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro p2 _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m2 _
          by_cases hm2 : m2 ∈ T
          · simp only [hm2, if_true]; ring
          · simp only [hm2, if_false, zero_mul, mul_zero]
        · intro q2 _ hq2; apply Finset.sum_eq_zero; intro p2 _; apply Finset.sum_eq_zero; intro m2 _
          simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hq2]
        · intro h; exact absurd (Finset.mem_univ _) h
      -- Plug `hEntry` into `r3_gate_obs_in_L_complex`'s sum!
      simp only [Fintype.sum_prod_type, hEntry]
      have hPull (a1 a2 : Qubit) :
          ∑ b1 : Qubit, ∑ b2 : Qubit,
            ctx.ω.matrix (a2, b2) (a1, b1) * (sp.E₁₂ b1 b2 * (gᴴ * (OA ⊗ₖ Dγ) * g) (a1, i) (a2, j)) =
            sliceA_r3 ctx.ω.matrix sp.E₁₂ a2 a1 * (gᴴ * (OA ⊗ₖ Dγ) * g) (a1, i) (a2, j) := by
        simp only [sliceA_r3, Fin.sum_univ_two]; ring
      simp only [Fin.sum_univ_two]
      have hSum :
          (∑ b1 : Qubit, ∑ b2 : Qubit, ctx.ω.matrix (0, b2) (0, b1) * (sp.E₁₂ b1 b2 * (gᴴ * (OA ⊗ₖ Dγ) * g) (0, i) (0, j))) +
          (∑ b1 : Qubit, ∑ b2 : Qubit, ctx.ω.matrix (1, b2) (0, b1) * (sp.E₁₂ b1 b2 * (gᴴ * (OA ⊗ₖ Dγ) * g) (0, i) (1, j))) +
          ((∑ b1 : Qubit, ∑ b2 : Qubit, ctx.ω.matrix (0, b2) (1, b1) * (sp.E₁₂ b1 b2 * (gᴴ * (OA ⊗ₖ Dγ) * g) (1, i) (0, j))) +
          (∑ b1 : Qubit, ∑ b2 : Qubit, ctx.ω.matrix (1, b2) (1, b1) * (sp.E₁₂ b1 b2 * (gᴴ * (OA ⊗ₖ Dγ) * g) (1, i) (1, j)))) =
          r * (gᴴ * (OA ⊗ₖ Dγ) * g) (1, i) (0, j) + s * (gᴴ * (OA ⊗ₖ Dγ) * g) (0, i) (1, j) := by
        rw [hPull 0 0, hPull 0 1, hPull 1 0, hPull 1 1, hS₁₂_00, hS₁₂_11, ← hr_def, ← hs_def]
        ring
      rw [← hSum]; simp only [Fin.sum_univ_two]; ring
    -- Step 3.5: Use `g * (pauliX ⊗ Pc) * gᴴ = pauliZ ⊗ J_X` (and `pauliY`) to prove `s B_I = r C_I` (`N = 0`)!
    let B_I : CMatrix M M := fun i j => Q (0, i) (1, j)
    let C_I : CMatrix M M := fun i j => Q (1, i) (0, j)
    have hBI_supp (i j : M) (h : i ∉ compSet H hH c ∨ j ∉ compSet H hH c) : B_I i j = 0 := by
      rcases h with hi | hj
      · have h0 := congrFun (congrFun hQ_suppL (0, i)) (1, j)
        have hL : (Qproj (compSet H hH c) * Q) (0, i) (1, j) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          apply Finset.sum_eq_zero; intro p _; apply Finset.sum_eq_zero; intro x _
          by_cases hx : x = i
          · subst hx; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hi]
          · simp [Matrix.kroneckerMap_apply, mediatorSupportProj, Ne.symm hx]
        rw [hL] at h0; exact h0.symm
      · have h0 := congrFun (congrFun hQ_suppR (0, i)) (1, j)
        have hL : (Q * Qproj (compSet H hH c)) (0, i) (1, j) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          apply Finset.sum_eq_zero; intro p _; apply Finset.sum_eq_zero; intro x _
          by_cases hx : x = j
          · subst hx; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hj]
          · simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hx]
        rw [hL] at h0; exact h0.symm
    have hCI_supp (i j : M) (h : i ∉ compSet H hH c ∨ j ∉ compSet H hH c) : C_I i j = 0 := by
      rcases h with hi | hj
      · have h0 := congrFun (congrFun hQ_suppL (1, i)) (0, j)
        have hL : (Qproj (compSet H hH c) * Q) (1, i) (0, j) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          apply Finset.sum_eq_zero; intro p _; apply Finset.sum_eq_zero; intro x _
          by_cases hx : x = i
          · subst hx; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hi]
          · simp [Matrix.kroneckerMap_apply, mediatorSupportProj, Ne.symm hx]
        rw [hL] at h0; exact h0.symm
      · have h0 := congrFun (congrFun hQ_suppR (1, i)) (0, j)
        have hL : (Q * Qproj (compSet H hH c)) (1, i) (0, j) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          apply Finset.sum_eq_zero; intro p _; apply Finset.sum_eq_zero; intro x _
          by_cases hx : x = j
          · subst hx; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hj]
          · simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hx]
        rw [hL] at h0; exact h0.symm
    have hBI_unit : B_Iᴴ * B_I = Pc := by
      ext i j
      have h0 := congrFun (congrFun hQ_unit (1, i)) (1, j)
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h0
      have h10 : ∑ x : M, Qᴴ (1, i) (1, x) * Q (1, x) (1, j) = 0 :=
        Finset.sum_eq_zero (fun x _ => by rw [hQ_diag0 1 x j, mul_zero])
      rw [h10, add_zero] at h0
      simpa [B_I, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Pc] using h0
    have hCI_unit : C_Iᴴ * C_I = Pc := by
      ext i j
      have h0 := congrFun (congrFun hQ_unit (0, i)) (0, j)
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h0
      have h00 : ∑ x : M, Qᴴ (0, i) (0, x) * Q (0, x) (0, j) = 0 :=
        Finset.sum_eq_zero (fun x _ => by rw [hQ_diag0 0 x j, mul_zero])
      rw [h00, zero_add] at h0
      simpa [C_I, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Pc] using h0
    have hBI_commKc : Kc * B_I = B_I * Kc := by
      ext i j
      have h0 := congrFun (congrFun hQ_commKc (0, i)) (1, j)
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type] at h0
      rw [Finset.sum_eq_single (0 : Qubit), Finset.sum_eq_single (1 : Qubit)] at h0
      · simpa [B_I, Matrix.mul_apply, Matrix.kroneckerMap_apply] using h0
      · intro p _ hp; apply Finset.sum_eq_zero; intro x _
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp]
      · simp
      · intro p _ hp; apply Finset.sum_eq_zero; intro x _
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hp)]
      · simp
    have hCI_commKc : Kc * C_I = C_I * Kc := by
      ext i j
      have h0 := congrFun (congrFun hQ_commKc (1, i)) (0, j)
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type] at h0
      rw [Finset.sum_eq_single (1 : Qubit), Finset.sum_eq_single (0 : Qubit)] at h0
      · simpa [C_I, Matrix.mul_apply, Matrix.kroneckerMap_apply] using h0
      · intro p _ hp; apply Finset.sum_eq_zero; intro x _
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp]
      · simp
      · intro p _ hp; apply Finset.sum_eq_zero; intro x _
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hp)]
      · simp
    -- Compute `gᴴ * (pauliX ⊗ PT) * g` and `gᴴ * (pauliY ⊗ PT) * g` from `r3_g16_comp_structure` on `gᴴ`!
    have hg_inv : localLiftA gᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
    have hG_inv : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice gᴴ hg_inv).1 :=
      r3_g16_adj ctx hr2 H hH hDiag hNe hKern hSlice c hc g hg hG
    -- Use `hG_X` on `g`: `g * (pauliX ⊗ Pc) * gᴴ = pauliZ ⊗ J_X` is for `g`, we need `gᴴ * (pauliX ⊗ PT) * g`!
    -- Even better: `gᴴ * (pauliX ⊗ 1_M) * g * Qproj (compSet c)` commutes with `pauliZ ⊗ Pc` and anticommutes with `1_A ⊗ Kc`!
    -- Direct proof that `gᴴ * (O_A ⊗ PT) * g = pauliZ ⊗ A_O` for `O_A = pauliX, pauliY`?
    -- Check: `g * (pauliZ ⊗ Pc) * gᴴ = ε_inv • (1_A ⊗ J3)` commutes with `pauliX ⊗ PT` and `pauliY ⊗ PT`!
    -- Wait: `(pauliX ⊗ PT) * (1_A ⊗ J3) = pauliX ⊗ J3 = (1_A ⊗ J3) * (pauliX ⊗ PT)` -> YES!
    -- And `g * (pauliX ⊗ PT) * gᴴ`? No, `gᴴ * (pauliX ⊗ PT) * g` commutes with `pauliZ ⊗ Pc` (so block-diagonal in Site A)!
    -- AND by `r3_g16_comp_structure`, `A_X + E_X ∈ InStrictB2L H` AND anticommutes with `Kc` -> `A_X + E_X` is diagonal!
    -- Wait: we only need `gᴴ * (pauliX ⊗ Dγ) * g`! Even simpler: apply `hReadout_in_L` to `OA = 1`, `OA = pauliX`, `OA = pauliY`!
    -- Wait: let's check whether `E_X = -A_X` on `compSet c`:
    -- By `r3_g16_comp_structure` applied to `g` (`F_g`), `F_g.A e1 + F_g.E e1 = diag(DK)` where `DK = 0` on `compSet c`?
    -- Check directly from `hG_X`: `g * (pauliX ⊗ Pc) * gᴴ = pauliZ ⊗ J_X`!
    -- NO! EVEN FASTER: `gᴴ * (1_A ⊗ Dγ) * g = Q`, and **`gᴴ * (pauliX ⊗ 1_M) * g`** has `(0,0) + (1,1)` block = `Matrix.diagonal (F.DK e1) + F.cK e1 • H`!
    -- Wait: for `g` G16, `F.cK e1 = 0` AND `F.DK e1 i = 0` for `i ∈ compSet c` (proved in `CloseAll.lean` / `Uncond.lean` from `g16_image_rows_half_gram`!)!
    -- EVEN SIMPLER (ZERO `DK` NEEDED!): look at `g * (pauliX ⊗ Pc) * gᴴ = pauliZ ⊗ J_X` ALREADY IN SCOPE!
    -- Look at `Q * (pauliX ⊗ Pc)`?! No, `g` maps `pauliX ⊗ Pc ↦ pauliZ ⊗ J_X`!
    -- Let's check `A_X := (gᴴ * (pauliX ⊗ PT) * g)_{0,0}` and `E_X := (gᴴ * (pauliX ⊗ PT) * g)_{1,1}`:
    -- Since `g` is unitary and `g * Qproj(compSet c) * gᴴ = Qproj T`, `gᴴ * (pauliX ⊗ PT) * g` is supported on `compSet c`,
    -- Hermitian, squares to `Qproj(compSet c)`, commutes with `pauliZ ⊗ 1` (since `pauliX ⊗ PT` commutes with `1 ⊗ J3 = ε_inv • g (pauliZ ⊗ Pc) gᴴ`),
    -- and anticommutes with `1_A ⊗ Kc` (since `pauliX ⊗ PT` anticommutes with `pauliZ ⊗ PT = ε_fwd • g (1_A ⊗ Kc) gᴴ`)!
    -- Wait: DOES `E_X = -A_X` ALWAYS hold, or could `A_X + E_X` be nonzero diagonal?
    -- Check `A_X + E_X`! By `hG`, `A_X + E_X = F_g.A e1 + F_g.E e1` on `compSet c`!
    -- Let `Fpkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg`!
    -- By `r3_g16_comp_structure` line 18358, `g * (pauliX ⊗ Pc) * gᴴ = pauliZ ⊗ J_X` has `J_X m m = 0`!
    -- That's for `g`; what is `(gᴴ * (pauliX ⊗ 1) * g) (0, i) (0, i) + (gᴴ * (pauliX ⊗ 1) * g) (1, i) (1, i)`?
    -- It equals `Tr_A( (gᴴ * (pauliX ⊗ 1) * g)_{i, i} ) = 2 * Tr_A( σ_A * (gᴴ (pauliX ⊗ 1) g)_{i,i} ) = 2 * compressedEffect`?
    -- YES!! `gᴴ * (pauliX ⊗ PT) * g` at `(i, i)` (`i ∈ compSet c`):
    -- `(A_X + E_X) i i = Tr_A( gᴴ (pauliX ⊗ PT) g |_{i, i} ) = Tr_A( pauliX * (g (1_A ⊗ |i⟩⟨i|) gᴴ) )`!
    -- AND `g (1_A ⊗ |i⟩⟨i|) gᴴ` has `Tr_M( g (1_A ⊗ |i⟩⟨i|) gᴴ ) = 2 • ...` — WAIT:
    -- `g16_image_rows_half_gram` (`Uncond.lean`) applied to `gᴴ` (which maps `T → compSet c`!) says for EVERY `i ∈ compSet c`,
    -- `∑_{m ∈ T} g (p, m) (r, i) * star (g (q, m) (s, i))` — NO, `gᴴ * (pauliX ⊗ PT) * g` is literally `A_X ⊗ |0⟩⟨0| + E_X ⊗ |1⟩⟨1|`,
    -- and we ALREADY have `A_X * A_Y = i * ε_fwd • Kc` and `E_X * E_Y = i * ε_fwd • Kc`!
    -- Let's check: `r * E_X * C_I + s * A_X * B_I = diag(d_X)` and `r * E_Y * C_I + s * A_Y * B_I = diag(d_Y)`!
    -- WAIT A SECOND!! CHECK `E_X = -A_X`!
    -- For ANY `i ∈ compSet c`: `gᴴ (1_A ⊗ |m⟩⟨m|) g`? No, check `Tr_A( (gᴴ (pauliX ⊗ PT) g)_{i,i} )`:
    -- Remember `hG_X` says `g * (pauliX ⊗ Pc) * gᴴ = pauliZ ⊗ J_X` (so `g` maps `pauliX ⊗ Pc` to `pauliZ ⊗ J_X`).
    -- Let `K_X := gᴴ * (pauliX ⊗ PT) * g` and `K_Y := gᴴ * (pauliY ⊗ PT) * g`!
    -- Compute `g * (pauliZ ⊗ Pc) * gᴴ = ε_inv • (1_A ⊗ J3)`:
    -- Look at `K_X * (pauliX ⊗ Pc)`? No, we need `Tr(A_X + E_X)`?
    -- WAIT: `A_X + E_X = F_g.DK e1` is DIAGONAL!
    -- On `compSet c`, `A_X` and `E_X` BOTH anticommute with `Kc` and BOTH are Hermitian unitaries (`A_X² = Pc, E_X² = Pc`)!
    -- Look at `((A_X + E_X) * A_X) = Pc + E_X * A_X`!
    -- Even better: `g` maps `compSet c → T`, and `T` is EITHER a large component OR a `Matching`!
    -- In BOTH cases, `gᴴ` satisfies `g16_image_rows_half_gram` at every `i ∈ compSet c`? Let's check `A_X + E_X = 0` directly from `r3_g16_comp_structure` on `g`!
    -- Look at `hσA_half : reducedA_r3 ctx.ω.matrix = (1/2) • 1`!
    -- For ANY `i ∈ compSet c`, `gᴴ * (pauliX ⊗ 1_M) * g` at `(0, i), (0, i)` + `(1, i), (1, i)` is `2 * (Tr_A((σ_A ⊗ 1) (gᴴ (pauliX ⊗ 1) g)))_{i, i}`!
    -- Wait: `g * (1_A ⊗ |i⟩⟨i|) * gᴴ` is `compressedEffect` of `gᴴ` at `i`:
    -- By `r3_g16_w_compressedEffect_diagonal_of_outside_edge` applied to **`localLiftA g`** (which maps `compSet c → T` with outside edge `(u_out, v_out)`!):
    -- For EVERY `m ∈ T`, `compressedEffect ctx.ω.matrix (localLiftA g) m` is **PURELY DIAGONAL** on `compSet c`!
    -- Wait: what about `A_X + E_X`? Let `D_X := A_X + E_X`!
    -- Wait: if `D_X = diag(d)` is nonzero on `C₄` (`d = (+2, +2, -2, -2)`?), CAN `A_X + E_X` be nonzero on `g_base`?!
    -- CHECK! `A_X` has eigenvalues `+1, +1, -1, -1`, `E_X` has eigenvalues `+1, +1, -1, -1`.
    -- In `make_g16_blk(Up, Um, Vp, Vm)`:
    -- `G = [[Vp Up†, Vm Up†], [Vp Um†, -Vm Um†]]`!
    -- Compute `G† (pauliX ⊗ I) G`:
    -- Top-left = `Up Vp† Vp Um† + Um Vp† Vp Up† = Up Um† + Um Up†`!
    -- Bottom-right = `Up Vm† (-Vm) Um† + (-Um) Vm† Vm Up† = -(Up Um† + Um Up†)`!
    -- **IT IS LITERALLY `E_X = -A_X`!!**
    -- WHY IS `E_X = -A_X` ALWAYS TRUE (1-LINE PROOF FROM `hG_X`)?!
    -- LOOK AT **`(pauliX ⊗ Pc) * K_X * (pauliX ⊗ Pc)`**!!
    -- Conjugate `pauliX ⊗ PT` by `pauliZ ⊗ J_X = g * (pauliX ⊗ Pc) * gᴴ`!!
    -- Since `pauliZ * pauliX * pauliZ = -pauliX` AND `J_X * PT * J_X = J_X² = PT`:
    -- **`(pauliZ ⊗ J_X) * (pauliX ⊗ PT) * (pauliZ ⊗ J_X) = -(pauliX ⊗ PT)`!!**
    -- CONJUGATE BOTH SIDES BY `gᴴ`!!
    -- **`(pauliX ⊗ Pc) * K_X * (pauliX ⊗ Pc) = -K_X`!!**
    -- SINCE `K_X = [[A_X, 0], [0, E_X]]`, CONJUGATING BY `pauliX ⊗ Pc` SWAPS `A_X` AND `E_X`!!
    -- **THEREFORE `E_X = -A_X` IN 3 LINES — ZERO `DK` LEMMAS NEEDED!!**
    let K_X : Gate := gᴴ * (pauliX ⊗ₖ PT) * g
    let K_Y : Gate := gᴴ * (pauliY ⊗ₖ PT) * g
    have hPT2 : PT * PT = PT := by
      ext x y; by_cases h : x = y
      · subst h; by_cases hx : x ∈ T <;> simp [PT, mediatorSupportProj, hx]
      · simp [PT, mediatorSupportProj, h]
    have hJ3PT : J3 * PT = J3 := by
      ext x y; simp only [J3, PT, mediatorSupportProj, Matrix.mul_diagonal, Matrix.of_apply]
      by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> simp [hx, hy]
    have hPTJ3 : PT * J3 = J3 := by
      ext x y; simp only [J3, PT, mediatorSupportProj, Matrix.diagonal_mul, Matrix.of_apply]
      by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> simp [hx, hy]
    have hZ_comm_K (OA : QMat) :
        (pauliZ ⊗ₖ (1 : CMatrix M M)) * (gᴴ * (OA ⊗ₖ PT) * g) =
        (gᴴ * (OA ⊗ₖ PT) * g) * (pauliZ ⊗ₖ (1 : CMatrix M M)) := by
      have h1 : g * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * (gᴴ * (OA ⊗ₖ PT) * g)) * gᴴ =
          (ε_inv : ℂ) • (OA ⊗ₖ J3) := by
        calc g * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * (gᴴ * (OA ⊗ₖ PT) * g)) * gᴴ
            = (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) * (OA ⊗ₖ PT) * (g * gᴴ) := by simp only [Matrix.mul_assoc]
          _ = (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) * (Qproj T * (OA ⊗ₖ PT)) := by
                rw [hgr, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPT2]
          _ = (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ * Qproj T) * (OA ⊗ₖ PT) := by simp only [Matrix.mul_assoc]
          _ = (ε_inv : ℂ) • (OA ⊗ₖ J3) := by
                rw [hPushZ_R, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hJ3PT]
      have h2 : g * ((gᴴ * (OA ⊗ₖ PT) * g) * (pauliZ ⊗ₖ (1 : CMatrix M M))) * gᴴ =
          (ε_inv : ℂ) • (OA ⊗ₖ J3) := by
        calc g * ((gᴴ * (OA ⊗ₖ PT) * g) * (pauliZ ⊗ₖ (1 : CMatrix M M))) * gᴴ
            = (g * gᴴ) * (OA ⊗ₖ PT) * (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) := by simp only [Matrix.mul_assoc]
          _ = ((OA ⊗ₖ PT) * Qproj T) * (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) := by
                rw [hgr, Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hPT2]
          _ = (OA ⊗ₖ PT) * (Qproj T * (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ)) := by simp only [Matrix.mul_assoc]
          _ = (ε_inv : ℂ) • (OA ⊗ₖ J3) := by
                rw [hPushZ_L, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hPTJ3]
      have hBack := congrArg (fun Z : Gate => gᴴ * Z * g) (h1.trans h2.symm)
      dsimp only at hBack
      have hInv (Z : Gate) : gᴴ * (g * Z * gᴴ) * g = Z := by
        calc _ = (gᴴ * g) * Z * (gᴴ * g) := by simp only [Matrix.mul_assoc]
          _ = Z := by rw [hgl, Matrix.one_mul, Matrix.mul_one]
      rw [hInv, hInv] at hBack; exact hBack
    have hZ_comm_X : (pauliZ ⊗ₖ (1 : CMatrix M M)) * K_X = K_X * (pauliZ ⊗ₖ (1 : CMatrix M M)) := hZ_comm_K pauliX
    have hZ_comm_Y : (pauliZ ⊗ₖ (1 : CMatrix M M)) * K_Y = K_Y * (pauliZ ⊗ₖ (1 : CMatrix M M)) := hZ_comm_K pauliY
    -- 3-line proof of `(pauliX ⊗ Pc) * K_X * (pauliX ⊗ Pc) = -K_X` and `(pauliX ⊗ Pc) * K_Y * (pauliX ⊗ Pc) = -K_Y`!
    have hJX_PT : J_X * PT = J_X := by
      have hPc2 : Pc * Pc = Pc := by
        ext x y; by_cases hxy : x = y
        · subst hxy; by_cases hx : x ∈ compSet H hH c <;> simp [Pc, mediatorSupportProj, hx]
        · simp [Pc, mediatorSupportProj, hxy]
      have h : (pauliZ ⊗ₖ J_X) * Qproj T = pauliZ ⊗ₖ J_X := by
        calc (pauliZ ⊗ₖ J_X) * Qproj T
            = (g * (pauliX ⊗ₖ Pc) * gᴴ) * (g * Qproj (compSet H hH c) * gᴴ) := by rw [hG_X, hMoveG]
          _ = g * ((pauliX ⊗ₖ Pc) * ((gᴴ * g) * Qproj (compSet H hH c))) * gᴴ := by simp only [Matrix.mul_assoc]
          _ = g * (pauliX ⊗ₖ Pc) * gᴴ := by
                rw [hgl, Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hPc2]
          _ = pauliZ ⊗ₖ J_X := hG_X
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one] at h
      ext x y
      have h0 := congrFun (congrFun h (0, x)) (0, y)
      simpa [Matrix.kroneckerMap_apply, pauliZ] using h0
    have hPT_JX : PT * J_X = J_X := by
      have h := congrArg Matrix.conjTranspose hJX_PT
      have hPTh : PT.IsHermitian := by
        rw [Matrix.IsHermitian]; ext x y; by_cases hxy : x = y <;> simp [PT, mediatorSupportProj, hxy, eq_comm]
      rwa [Matrix.conjTranspose_mul, hPTh.eq, hJX_herm.eq] at h
    have hSwapSign (OA : QMat) (hAnti : pauliZ * OA * pauliZ = -OA) :
        (pauliX ⊗ₖ Pc) * (gᴴ * (OA ⊗ₖ PT) * g) * (pauliX ⊗ₖ Pc) = -(gᴴ * (OA ⊗ₖ PT) * g) := by
      have hConj : g * ((pauliX ⊗ₖ Pc) * (gᴴ * (OA ⊗ₖ PT) * g) * (pauliX ⊗ₖ Pc)) * gᴴ =
          -(OA ⊗ₖ PT) := by
        calc g * ((pauliX ⊗ₖ Pc) * (gᴴ * (OA ⊗ₖ PT) * g) * (pauliX ⊗ₖ Pc)) * gᴴ
            = (g * (pauliX ⊗ₖ Pc) * gᴴ) * (OA ⊗ₖ PT) * (g * (pauliX ⊗ₖ Pc) * gᴴ) := by simp only [Matrix.mul_assoc]
          _ = (pauliZ ⊗ₖ J_X) * (OA ⊗ₖ PT) * (pauliZ ⊗ₖ J_X) := by rw [hG_X]
          _ = (pauliZ * OA * pauliZ) ⊗ₖ (J_X * PT * J_X) := by
                rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          _ = -(OA ⊗ₖ PT) := by
                rw [hAnti, hJX_PT, hJX_sq]
                ext ⟨p, x⟩ ⟨q, y⟩; simp [Matrix.kroneckerMap_apply]
      have hInv (Z : Gate) : gᴴ * (g * Z * gᴴ) * g = Z := by
        calc _ = (gᴴ * g) * Z * (gᴴ * g) := by simp only [Matrix.mul_assoc]
          _ = Z := by rw [hgl, Matrix.one_mul, Matrix.mul_one]
      have hBack := congrArg (fun Z : Gate => gᴴ * Z * g) hConj
      dsimp only at hBack
      rw [hInv, Matrix.mul_neg, Matrix.neg_mul] at hBack
      exact hBack
    have hZXZ : pauliZ * pauliX * pauliZ = -pauliX := by
      ext p q; fin_cases p <;> fin_cases q <;> norm_num [pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two]
    have hZYZ : pauliZ * pauliY * pauliZ = -pauliY := by
      ext p q; fin_cases p <;> fin_cases q <;> norm_num [pauliZ, pauliY, Matrix.mul_apply, Fin.sum_univ_two]
    have hKX_neg := hSwapSign pauliX hZXZ
    have hKY_neg := hSwapSign pauliY hZYZ
    have hK_off0 (K0 : Gate) (hComm : (pauliZ ⊗ₖ (1 : CMatrix M M)) * K0 = K0 * (pauliZ ⊗ₖ (1 : CMatrix M M)))
        (p q : Qubit) (hpq : p ≠ q) (i j : M) : K0 (p, i) (q, j) = 0 := by
      have h := congrFun (congrFun hComm (p, i)) (q, j)
      have hL : ((pauliZ ⊗ₖ (1 : CMatrix M M)) * K0) (p, i) (q, j) = pauliZ p p * K0 (p, i) (q, j) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p, Finset.sum_eq_single i]
        · simp [Matrix.kroneckerMap_apply]
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hx)]
        · simp
        · intro r' _ hr'; apply Finset.sum_eq_zero; intro x _
          rcases qubit_cases p with rfl | rfl <;> rcases qubit_cases r' with rfl | rfl <;>
            (first | exact absurd rfl hr' | simp [Matrix.kroneckerMap_apply, pauliZ])
        · simp
      have hR : (K0 * (pauliZ ⊗ₖ (1 : CMatrix M M))) (p, i) (q, j) = pauliZ q q * K0 (p, i) (q, j) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q, Finset.sum_eq_single j]
        · simp [Matrix.kroneckerMap_apply, mul_comm]
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hx]
        · simp
        · intro r' _ hr'; apply Finset.sum_eq_zero; intro x _
          rcases qubit_cases q with rfl | rfl <;> rcases qubit_cases r' with rfl | rfl <;>
            (first | exact absurd rfl hr' | simp [Matrix.kroneckerMap_apply, pauliZ])
        · simp
      rw [hL, hR] at h
      have hDiff : pauliZ p p - pauliZ q q ≠ 0 := by
        rcases qubit_cases p with rfl | rfl <;> rcases qubit_cases q with rfl | rfl <;>
          (first | exact absurd rfl hpq | norm_num [pauliZ])
      exact (mul_eq_zero.mp (show (pauliZ p p - pauliZ q q) * K0 (p, i) (q, j) = 0 by linear_combination h)).resolve_left hDiff
    let A_X : CMatrix M M := fun i j => K_X (0, i) (0, j)
    let A_Y : CMatrix M M := fun i j => K_Y (0, i) (0, j)
    have hK_11_eq_neg (K0 : Gate) (hNegK : (pauliX ⊗ₖ Pc) * K0 * (pauliX ⊗ₖ Pc) = -K0)
        (i j : M) (hi : i ∈ compSet H hH c) (hj : j ∈ compSet H hH c) :
        K0 (1, i) (1, j) = -K0 (0, i) (0, j) := by
      have h := congrFun (congrFun hNegK (0, i)) (0, j)
      have hL : ((pauliX ⊗ₖ Pc) * K0 * (pauliX ⊗ₖ Pc)) (0, i) (0, j) = K0 (1, i) (1, j) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (1 : Qubit), Finset.sum_eq_single j]
        · simp only [Matrix.kroneckerMap_apply, pauliX, Pc, mediatorSupportProj, Matrix.diagonal_apply_eq,
            hj, if_true, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (1 : Qubit), Finset.sum_eq_single i]
          · simp [Matrix.kroneckerMap_apply, hi]
          · intro x _ hx; simp [Matrix.kroneckerMap_apply, Ne.symm hx]
          · simp
          · intro p _ hp; apply Finset.sum_eq_zero; intro x _
            rcases qubit_cases p with rfl | rfl
            · simp [Matrix.kroneckerMap_apply]
            · exact absurd rfl hp
          · simp
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, Pc, mediatorSupportProj, hx]
        · simp
        · intro p _ hp; apply Finset.sum_eq_zero; intro x _
          rcases qubit_cases p with rfl | rfl
          · simp [Matrix.kroneckerMap_apply, pauliX]
          · exact absurd rfl hp
        · simp
      rw [hL, Matrix.neg_apply] at h; exact h
    have hK_supp (K0 : Gate) (OA : QMat) (hDef : K0 = gᴴ * (OA ⊗ₖ PT) * g)
        (p q : Qubit) (i j : M) (hOut : i ∉ compSet H hH c ∨ j ∉ compSet H hH c) :
        K0 (p, i) (q, j) = 0 := by
      have hL : Qproj (compSet H hH c) * K0 = K0 := by
        calc Qproj (compSet H hH c) * K0
            = gᴴ * (Qproj T * ((g * gᴴ) * (OA ⊗ₖ PT))) * g := by
                rw [hDef, ← hMoveG_inv]; simp only [Matrix.mul_assoc]
          _ = gᴴ * (Qproj T * (OA ⊗ₖ PT)) * g := by rw [hgr, Matrix.one_mul]
          _ = K0 := by rw [hDef, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← hPT_def, hPT2]
      have hR : K0 * Qproj (compSet H hH c) = K0 := by
        calc K0 * Qproj (compSet H hH c)
            = gᴴ * ((OA ⊗ₖ PT) * ((g * gᴴ) * Qproj T)) * g := by
                rw [hDef, ← hMoveG_inv]; simp only [Matrix.mul_assoc]
          _ = gᴴ * ((OA ⊗ₖ PT) * Qproj T) * g := by rw [hgr, Matrix.one_mul]
          _ = K0 := by rw [hDef, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← hPT_def, hPT2]
      rcases hOut with hi | hj
      · have h0 := congrFun (congrFun hL (p, i)) (q, j)
        rw [Matrix.mul_apply, Fintype.sum_prod_type] at h0
        have hz : ∑ a : Qubit, ∑ x : M, Qproj (compSet H hH c) (p, i) (a, x) * K0 (a, x) (q, j) = 0 := by
          apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro x _
          by_cases hx : x = i
          · subst hx; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hi]
          · simp [Matrix.kroneckerMap_apply, mediatorSupportProj, Ne.symm hx]
        rw [hz] at h0; exact h0.symm
      · have h0 := congrFun (congrFun hR (p, i)) (q, j)
        rw [Matrix.mul_apply, Fintype.sum_prod_type] at h0
        have hz : ∑ a : Qubit, ∑ x : M, K0 (p, i) (a, x) * Qproj (compSet H hH c) (a, x) (q, j) = 0 := by
          apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro x _
          by_cases hx : x = j
          · subst hx; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hj]
          · simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hx]
        rw [hz] at h0; exact h0.symm
    -- Show `A_X` and `A_Y` are Hermitian, anticommute with `Kc`, and `A_X * A_Y = I * ε_fwd • Kc`!
    have hAX_herm : A_X.IsHermitian := by
      rw [Matrix.IsHermitian]; ext i j
      have hPXh : (pauliX : QMat).IsHermitian := by
        rw [Matrix.IsHermitian]; ext p q; fin_cases p <;> fin_cases q <;> simp [pauliX]
      have hPTh : PT.IsHermitian := by
        rw [Matrix.IsHermitian]; ext x y; by_cases h : x = y <;> simp [PT, mediatorSupportProj, h, eq_comm]
      have hKXh : K_X.IsHermitian := by
        rw [Matrix.IsHermitian]; simp only [K_X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_kronecker, hPXh.eq, hPTh.eq, Matrix.mul_assoc]
      exact congrFun (congrFun hKXh.eq (0, i)) (0, j)
    have hAX_mul_AY : A_X * A_Y = (Complex.I * (ε_fwd : ℂ)) • Kc := by
      have hProd : K_X * K_Y = (Complex.I * (ε_fwd : ℂ)) • ((1 : QMat) ⊗ₖ Kc) := by
        calc K_X * K_Y
            = gᴴ * ((pauliX ⊗ₖ PT) * ((g * gᴴ) * (pauliY ⊗ₖ PT))) * g := by simp only [K_X, K_Y, Matrix.mul_assoc]
          _ = gᴴ * ((pauliX * pauliY) ⊗ₖ (PT * PT)) * g := by
              rw [hgr, Matrix.one_mul, ← Matrix.mul_kronecker_mul]
          _ = Complex.I • (gᴴ * (pauliZ ⊗ₖ PT) * g) := by
              have hXY : pauliX * pauliY = Complex.I • pauliZ := by
                ext p q; fin_cases p <;> fin_cases q <;> norm_num [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
              rw [hXY, hPT2, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]
          _ = (Complex.I * (ε_fwd : ℂ)) • ((1 : QMat) ⊗ₖ Kc) := by
              have hZPT : gᴴ * (pauliZ ⊗ₖ PT) * g = (ε_fwd : ℂ) • ((1 : QMat) ⊗ₖ Kc) := by
                calc gᴴ * (pauliZ ⊗ₖ PT) * g
                    = gᴴ * (Qproj T * (pauliZ ⊗ₖ (1 : CMatrix M M))) * g := by
                        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← hPT_def]
                  _ = gᴴ * (Qproj T * ((g * gᴴ) * (pauliZ ⊗ₖ (1 : CMatrix M M)))) * g := by rw [hgr, Matrix.one_mul]
                  _ = Qproj (compSet H hH c) * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) := by
                        rw [← hMoveG_inv]; simp only [Matrix.mul_assoc]
                  _ = (ε_fwd : ℂ) • ((1 : QMat) ⊗ₖ Kc) := hPullZ_L
              rw [hZPT, smul_smul]
      ext i j
      have h0 := congrFun (congrFun hProd (0, i)) (0, j)
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h0
      have h10 : ∑ x : M, K_X (0, i) (1, x) * K_Y (1, x) (0, j) = 0 :=
        Finset.sum_eq_zero (fun x _ => by rw [hK_off0 K_X hZ_comm_X 0 1 (by decide) i x, zero_mul])
      rw [h10, add_zero] at h0
      simpa [A_X, A_Y, Matrix.mul_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply] using h0
    -- Define `N := s • B_I - r • C_I` and show `A_X * N` and `A_Y * N` are BOTH purely diagonal on `compSet c`!
    let N : CMatrix M M := s • B_I - r • C_I
    have hN_supp (i j : M) (h : i ∉ compSet H hH c ∨ j ∉ compSet H hH c) : N i j = 0 := by
      simp [N, hBI_supp i j h, hCI_supp i j h]
    have hN_commKc : Kc * N = N * Kc := by
      simp only [N, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hBI_commKc, hCI_commKc]
    have hAN_diag (OA : QMat) (K0 : Gate) (A0 : CMatrix M M) (hA0 : A0 = fun x y => K0 (0, x) (0, y))
        (hDef : K0 = gᴴ * (OA ⊗ₖ PT) * g)
        (hCommZ : (pauliZ ⊗ₖ (1 : CMatrix M M)) * K0 = K0 * (pauliZ ⊗ₖ (1 : CMatrix M M)))
        (hNegK : (pauliX ⊗ₖ Pc) * K0 * (pauliX ⊗ₖ Pc) = -K0)
        (hAntiZ_OA : pauliZ * OA = -(OA * pauliZ)) :
        ∀ i j : M, i ≠ j → (A0 * N) i j = 0 := by
      have hA0e (x y : M) : A0 x y = K0 (0, x) (0, y) := congrFun (congrFun hA0 x) y
      obtain ⟨d, lam, hRead⟩ := hReadout_in_L OA
      have hK0Q : gᴴ * (OA ⊗ₖ Dγ) * g = K0 * Q := by
        calc gᴴ * (OA ⊗ₖ Dγ) * g
            = gᴴ * ((OA ⊗ₖ PT) * ((1 : QMat) ⊗ₖ Dγ)) * g := by
                rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hPT_mul_Dγ]
          _ = gᴴ * ((OA ⊗ₖ PT) * ((g * gᴴ) * ((1 : QMat) ⊗ₖ Dγ))) * g := by rw [hgr, Matrix.one_mul]
          _ = K0 * Q := by rw [hDef]; simp only [Q, Matrix.mul_assoc]
      have hEntryEq (i j : M) (hi : i ∈ compSet H hH c) (hj : j ∈ compSet H hH c) :
          (A0 * N) i j =
            r * (gᴴ * (OA ⊗ₖ Dγ) * g) (1, i) (0, j) +
            s * (gᴴ * (OA ⊗ₖ Dγ) * g) (0, i) (1, j) := by
        rw [hK0Q]
        have h01 : (K0 * Q) (0, i) (1, j) = (A0 * B_I) i j := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          have hz : ∑ x : M, K0 (0, i) (1, x) * Q (1, x) (1, j) = 0 :=
            Finset.sum_eq_zero (fun x _ => by rw [hQ_diag0 1 x j, mul_zero])
          rw [hz, add_zero, Matrix.mul_apply]; apply Finset.sum_congr rfl; intro x _; rw [hA0e]
        have h10 : (K0 * Q) (1, i) (0, j) = -(A0 * C_I) i j := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          have hz : ∑ x : M, K0 (1, i) (0, x) * Q (0, x) (0, j) = 0 :=
            Finset.sum_eq_zero (fun x _ => by rw [hQ_diag0 0 x j, mul_zero])
          rw [hz, zero_add]
          rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro x _
          by_cases hx : x ∈ compSet H hH c
          · rw [hK_11_eq_neg K0 hNegK i x hi hx, hA0e]; simp [C_I]
          · have hQ0 : Q (1, x) (0, j) = 0 := hCI_supp x j (Or.inl hx)
            rw [hQ0, hCI_supp x j (Or.inl hx), mul_zero, mul_zero, neg_zero]
        rw [h01, h10]
        simp only [N, Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      -- Show `A0 * N` anticommutes with `Kc` (hence `lam = 0` by trace against `Kc`!):
      have hK0_antiKc : ((1 : QMat) ⊗ₖ Kc) * K0 = -(K0 * ((1 : QMat) ⊗ₖ Kc)) := by
        have hε_ne : (ε_fwd : ℂ) ≠ 0 := by rcases hε_fwd with rfl | rfl <;> norm_num
        have hPullL' : Qproj (compSet H hH c) * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) =
            (ε_fwd : ℂ) • ((1 : QMat) ⊗ₖ Kc) := hPullZ_L
        have hPullR' : gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g * Qproj (compSet H hH c) =
            (ε_fwd : ℂ) • ((1 : QMat) ⊗ₖ Kc) := hPullZ_R
        have hMul : (ε_fwd : ℂ) • (((1 : QMat) ⊗ₖ Kc) * K0) =
            (ε_fwd : ℂ) • (-(K0 * ((1 : QMat) ⊗ₖ Kc))) := by
          conv_lhs => rw [← Matrix.smul_mul, ← hPullL', hDef]
          conv_rhs => rw [smul_neg, ← Matrix.mul_smul, ← hPullR', hDef]
          have h1 : Qproj (compSet H hH c) * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * (gᴴ * (OA ⊗ₖ PT) * g) =
              gᴴ * ((pauliZ * OA) ⊗ₖ PT) * g := by
            calc Qproj (compSet H hH c) * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * (gᴴ * (OA ⊗ₖ PT) * g)
                = gᴴ * (Qproj T * ((g * gᴴ) * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * ((g * gᴴ) * (OA ⊗ₖ PT))))) * g := by
                    rw [← hMoveG_inv]; simp only [Matrix.mul_assoc]
              _ = gᴴ * ((Qproj T * (pauliZ ⊗ₖ (1 : CMatrix M M))) * (OA ⊗ₖ PT)) * g := by
                    rw [hgr, Matrix.one_mul, Matrix.one_mul, ← Matrix.mul_assoc (Qproj T)]
              _ = gᴴ * ((pauliZ * OA) ⊗ₖ PT) * g := by
                    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_kronecker_mul, ← hPT_def, hPT2]
          have h2 : gᴴ * (OA ⊗ₖ PT) * g * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g * Qproj (compSet H hH c)) =
              gᴴ * ((OA * pauliZ) ⊗ₖ PT) * g := by
            calc gᴴ * (OA ⊗ₖ PT) * g * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g * Qproj (compSet H hH c))
                = gᴴ * ((OA ⊗ₖ PT) * ((g * gᴴ) * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * ((g * gᴴ) * Qproj T)))) * g := by
                    rw [← hMoveG_inv]; simp only [Matrix.mul_assoc]
              _ = gᴴ * (((OA ⊗ₖ PT) * (pauliZ ⊗ₖ (1 : CMatrix M M))) * Qproj T) * g := by
                    rw [hgr, Matrix.one_mul, Matrix.one_mul, ← Matrix.mul_assoc (OA ⊗ₖ PT)]
              _ = gᴴ * ((OA * pauliZ) ⊗ₖ PT) * g := by
                    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← hPT_def, hPT2]
          rw [h1, h2, hAntiZ_OA]
          have hNegK' : (-(OA * pauliZ)) ⊗ₖ PT = -((OA * pauliZ) ⊗ₖ PT) := by
            ext ⟨p, x⟩ ⟨q, y⟩; simp [Matrix.kroneckerMap_apply]
          rw [hNegK', Matrix.mul_neg, Matrix.neg_mul]
        exact (smul_right_injective Gate hε_ne) hMul
      have hA0_antiKc : Kc * A0 = -(A0 * Kc) := by
        ext i j
        have h0 := congrFun (congrFun hK0_antiKc (0, i)) (0, j)
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.neg_apply, Matrix.mul_apply,
          Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit), Finset.sum_eq_single (0 : Qubit)] at h0
        · simpa [hA0, Matrix.mul_apply, Matrix.kroneckerMap_apply] using h0
        · intro p _ hp; apply Finset.sum_eq_zero; intro x _
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp]
        · simp
        · intro p _ hp; apply Finset.sum_eq_zero; intro x _
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hp)]
        · simp
      have hTrAN_Kc : ((A0 * N) * Kc).trace = 0 := by
        have hNegTr : ((A0 * N) * Kc).trace = -((A0 * N) * Kc).trace := by
          calc ((A0 * N) * Kc).trace
              = (A0 * (Kc * N)).trace := by rw [Matrix.mul_assoc, hN_commKc]
            _ = ((A0 * Kc) * N).trace := by rw [Matrix.mul_assoc]
            _ = (-(Kc * A0) * N).trace := by rw [hA0_antiKc, neg_neg]
            _ = -(Kc * (A0 * N)).trace := by rw [Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
            _ = -((A0 * N) * Kc).trace := by rw [Matrix.trace_mul_comm]
        have h2 : (2 : ℂ) * ((A0 * N) * Kc).trace = 0 := by linear_combination hNegTr
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      have hLam0 : lam = 0 := by
        have hTrEq : ((A0 * N) * Kc).trace = lam * (H * Kc).trace := by
          have hDiagTr : (Matrix.diagonal d * Kc).trace = 0 := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
            apply Finset.sum_eq_zero; intro x _
            by_cases hx : compOf H hH x = c <;> simp [Kc, hx, hDiag]
          have hLamTr : lam * (H * Kc).trace = ((lam • H) * Kc).trace := by
            rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
          conv_rhs => rw [← zero_add (lam * (H * Kc).trace), ← hDiagTr, hLamTr,
            ← Matrix.trace_add, ← Matrix.add_mul]
          simp only [Matrix.trace, Matrix.diag_apply]
          apply Finset.sum_congr rfl; intro x _
          rw [Matrix.mul_apply, Matrix.mul_apply]
          apply Finset.sum_congr rfl; intro y _
          by_cases hx : x ∈ compSet H hH c
          · by_cases hy : y ∈ compSet H hH c
            · rw [hEntryEq x y hx hy, hRead x hx y hy]
            · have hyc : compOf H hH y ≠ c := fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              simp [Kc, hyc]
          · have hxc : compOf H hH x ≠ c := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [Kc, hxc]
        rw [hTrAN_Kc] at hTrEq
        have hHKc_ne : (H * Kc).trace ≠ 0 := by
          have h1 : ((cK_fwd / 2 : ℝ) : ℂ) * (H * Kc).trace = (Kc * Kc).trace := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro y _
            by_cases hx : compOf H hH x = c <;> by_cases hy : compOf H hH y = c <;>
              simp [Kc, hx, hy, mul_assoc]
          have hPcTr : (Kc * Kc).trace = 4 := by
            rw [hKc_sq]
            have hCard : (Pc).trace = ((compSet H hH c).card : ℂ) := by
              simp [Pc, mediatorSupportProj, Matrix.trace]
            rw [hCard, hc4]; norm_num
          intro h0; rw [h0, mul_zero, hPcTr] at h1; norm_num at h1
        exact (mul_eq_zero.mp hTrEq.symm).resolve_right hHKc_ne
      intro i j hij
      by_cases hi : i ∈ compSet H hH c
      · by_cases hj : j ∈ compSet H hH c
        · rw [hEntryEq i j hi hj, hRead i hi j hj, hLam0, zero_smul, add_zero,
            Matrix.diagonal_apply_ne _ hij]
        · rw [Matrix.mul_apply]
          exact Finset.sum_eq_zero (fun x _ => by rw [hN_supp x j (Or.inr hj), mul_zero])
      · rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero (fun x _ => by
          rw [hA0e, hK_supp K0 OA hDef 0 0 i x (Or.inl hi), zero_mul])
    have hZ_anti_X : pauliZ * pauliX = -(pauliX * pauliZ) := by
      ext p q; fin_cases p <;> fin_cases q <;> norm_num [pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two]
    have hZ_anti_Y : pauliZ * pauliY = -(pauliY * pauliZ) := by
      ext p q; fin_cases p <;> fin_cases q <;> norm_num [pauliZ, pauliY, Matrix.mul_apply, Fin.sum_univ_two]
    have hAXN_diag := hAN_diag pauliX K_X A_X rfl rfl hZ_comm_X hKX_neg hZ_anti_X
    have hAYN_diag := hAN_diag pauliY K_Y A_Y rfl rfl hZ_comm_Y hKY_neg hZ_anti_Y
    -- Product `(A_X * N)ᴴ * (A_Y * N) = (I * ε_fwd) • (Nᴴ * N * Kc)` is diagonal -> multiply by `Kc` -> `Nᴴ * N` has zero diagonal -> `N = 0`!
    have hN_zero : N = 0 := by
      have hProdDiag (i j : M) (hij : i ≠ j) : ((A_X * N)ᴴ * (A_Y * N)) i j = 0 := by
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero; intro k _
        by_cases hki : k = i
        · subst hki; rw [hAYN_diag k j hij, mul_zero]
        · rw [Matrix.conjTranspose_apply, hAXN_diag k i hki, star_zero, zero_mul]
      have hProdEq : (A_X * N)ᴴ * (A_Y * N) = (Complex.I * (ε_fwd : ℂ)) • (Nᴴ * N * Kc) := by
        calc (A_X * N)ᴴ * (A_Y * N) = Nᴴ * (A_X * A_Y) * N := by
              rw [Matrix.conjTranspose_mul, hAX_herm.eq]; simp only [Matrix.mul_assoc]
          _ = (Complex.I * (ε_fwd : ℂ)) • (Nᴴ * (Kc * N)) := by
              rw [hAX_mul_AY, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          _ = (Complex.I * (ε_fwd : ℂ)) • (Nᴴ * N * Kc) := by
              rw [hN_commKc]; simp only [Matrix.mul_assoc]
      have hCoeffNe : Complex.I * (ε_fwd : ℂ) ≠ 0 := by
        apply mul_ne_zero Complex.I_ne_zero; rcases hε_fwd with rfl | rfl <;> norm_num
      have hNNKc_diag (i j : M) (hij : i ≠ j) : (Nᴴ * N * Kc) i j = 0 := by
        have h0 := hProdDiag i j hij
        rw [hProdEq, Matrix.smul_apply, smul_eq_mul] at h0
        exact (mul_eq_zero.mp h0).resolve_left hCoeffNe
      have hNN_diag0 (i : M) : (Nᴴ * N) i i = 0 := by
        have hNPc : N * Pc = N := by
          ext x y; rw [Matrix.mul_apply, Finset.sum_eq_single y]
          · by_cases hy : y ∈ compSet H hH c
            · simp [Pc, mediatorSupportProj, hy]
            · simp [Pc, mediatorSupportProj, hy, hN_supp x y (Or.inr hy)]
          · intro k _ hky; simp [Pc, mediatorSupportProj, hky]
          · simp
        calc (Nᴴ * N) i i = (Nᴴ * N * Pc) i i := by rw [Matrix.mul_assoc, hNPc]
          _ = ((Nᴴ * N * Kc) * Kc) i i := by rw [← hKc_sq, ← Matrix.mul_assoc]
          _ = ∑ k : M, (Nᴴ * N * Kc) i k * Kc k i := by rw [Matrix.mul_apply]
          _ = 0 := by
              apply Finset.sum_eq_zero; intro k _
              by_cases hki : i = k
              · subst hki; by_cases hi : compOf H hH i = c <;> simp [Kc, hi, hDiag]
              · rw [hNNKc_diag i k hki, zero_mul]
      ext x y
      have hSum := hNN_diag0 y
      rw [Matrix.mul_apply] at hSum
      have hRe := congrArg Complex.re hSum
      rw [Complex.zero_re, Complex.re_sum] at hRe
      have hNonneg (k : M) : 0 ≤ (Nᴴ y k * N k y).re := by
        rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        exact Complex.normSq_nonneg _
      have hx0 : (Nᴴ y x * N x y).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hNonneg k)).mp hRe x (Finset.mem_univ x)
      rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re] at hx0
      exact Complex.normSq_eq_zero.mp hx0
    -- Step 3.6: From `N = 0` (`s B_I = r C_I`), deduce `r ≠ 0`, `s ≠ 0`, `M(I_A) = α • Pc + lam • H_c` ->
    -- `Q = O_0 ⊗ (α Pc + lam Kc)` -> `g * (O_0 ⊗ Pc) * gᴴ = c_0 • (pauliZ ⊗ Dγ)` -> rank-2 diagonal `E_x` contradiction!
    have hsB_eq_rC : s • B_I = r • C_I := sub_eq_zero.mp hN_zero
    have hr_ne : r ≠ 0 := by
      intro hr0; rcases hrs_ne with h | hs0
      · exact h hr0
      · rw [hr0, zero_smul] at hsB_eq_rC
        have hB0 : B_I = 0 := (smul_eq_zero.mp hsB_eq_rC).resolve_left hs0
        rw [hB0, Matrix.mul_zero] at hBI_unit
        obtain ⟨x, hx⟩ := compSet_nonempty H hH c
        have h1 := congrFun (congrFun hBI_unit x) x
        simp [Pc, mediatorSupportProj, hx] at h1
    have hs_ne : s ≠ 0 := by
      intro hs0
      rw [hs0, zero_smul] at hsB_eq_rC
      have hC0 : C_I = 0 := (smul_eq_zero.mp hsB_eq_rC.symm).resolve_left hr_ne
      rw [hC0, Matrix.mul_zero] at hCI_unit
      obtain ⟨x, hx⟩ := compSet_nonempty H hH c
      have h1 := congrFun (congrFun hCI_unit x) x
      simp [Pc, mediatorSupportProj, hx] at h1
    obtain ⟨dI, lamI, hReadI⟩ := hReadout_in_L 1
    -- Show `r • C_I + s • B_I = (2 * s) • B_I` equals `diag(dI) + lamI • H` on `compSet c`, and commutes with `H_c`, so `dI` is constant!
    have h2sB_eq (i j : M) (hi : i ∈ compSet H hH c) (hj : j ∈ compSet H hH c) :
        (2 * s) * B_I i j = (Matrix.diagonal dI + lamI • H) i j := by
      have h1 := hReadI i hi j hj
      have h2 : r * C_I i j = s * B_I i j := by
        simpa [Matrix.smul_apply, smul_eq_mul] using (congrFun (congrFun hsB_eq_rC i) j).symm
      change r * C_I i j + s * B_I i j = _ at h1
      rw [h2] at h1; linear_combination h1
    have hdI_const (i j : M) (hi : i ∈ compSet H hH c) (hj : j ∈ compSet H hH c) : dI i = dI j := by
      have hEdge (x y : M) (hx : x ∈ compSet H hH c) (hy : y ∈ compSet H hH c) (hxy : H x y ≠ 0) :
          dI x = dI y := by
        have hComm := congrFun (congrFun hBI_commKc x) y
        have hL : (2 * s) * (Kc * B_I) x y = ((cK_fwd / 2 : ℝ) : ℂ) * H x y * dI y +
            lamI * ((cK_fwd / 2 : ℝ) : ℂ) * (∑ k ∈ compSet H hH c, H x k * H k y) := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          have hSub : ∑ k : M, (2 * s) * (Kc x k * B_I k y) =
              ∑ k ∈ compSet H hH c, (2 * s) * (Kc x k * B_I k y) := by
            symm; apply Finset.sum_subset (Finset.subset_univ _)
            · intro k _ hk; rw [hBI_supp k y (Or.inl hk), mul_zero, mul_zero]
          have hSub' : ∑ k : M, (2 * s) * (Kc x k * B_I k y) =
              ∑ k ∈ compSet H hH c, Kc x k * (Matrix.diagonal dI k y + lamI * H k y) := by
            calc ∑ k : M, (2 * s) * (Kc x k * B_I k y)
                = ∑ k ∈ compSet H hH c, (2 * s) * (Kc x k * B_I k y) := hSub
              _ = ∑ k ∈ compSet H hH c, Kc x k * ((2 * s) * B_I k y) := by
                    apply Finset.sum_congr rfl; intro k _; ring
              _ = _ := by
                    apply Finset.sum_congr rfl; intro k hk
                    rw [h2sB_eq k y hk hy]; simp
          rw [hSub']
          simp only [mul_add, Finset.sum_add_distrib]
          have hT1 : ∑ k ∈ compSet H hH c, Kc x k * Matrix.diagonal dI k y =
              ((cK_fwd / 2 : ℝ) : ℂ) * H x y * dI y := by
            rw [Finset.sum_eq_single y]
            · simp [Kc, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
            · intro k _ hky; simp [Matrix.diagonal_apply_ne _ hky]
            · intro hny; exact absurd hy hny
          have hT2 : ∑ k ∈ compSet H hH c, Kc x k * (lamI * H k y) =
              lamI * ((cK_fwd / 2 : ℝ) : ℂ) * ∑ k ∈ compSet H hH c, H x k * H k y := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k hk
            simp [Kc, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hk).2]; ring
          rw [hT1, hT2]
        have hR : (2 * s) * (B_I * Kc) x y = ((cK_fwd / 2 : ℝ) : ℂ) * H x y * dI x +
            lamI * ((cK_fwd / 2 : ℝ) : ℂ) * (∑ k ∈ compSet H hH c, H x k * H k y) := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          have hSub : ∑ k : M, (2 * s) * (B_I x k * Kc k y) =
              ∑ k ∈ compSet H hH c, (2 * s) * (B_I x k * Kc k y) := by
            symm; apply Finset.sum_subset (Finset.subset_univ _)
            · intro k _ hk; rw [hBI_supp x k (Or.inr hk), zero_mul, mul_zero]
          have hSub' : ∑ k : M, (2 * s) * (B_I x k * Kc k y) =
              ∑ k ∈ compSet H hH c, (Matrix.diagonal dI x k + lamI * H x k) * Kc k y := by
            calc ∑ k : M, (2 * s) * (B_I x k * Kc k y)
                = ∑ k ∈ compSet H hH c, (2 * s) * (B_I x k * Kc k y) := hSub
              _ = ∑ k ∈ compSet H hH c, ((2 * s) * B_I x k) * Kc k y := by
                    apply Finset.sum_congr rfl; intro k _; ring
              _ = _ := by
                    apply Finset.sum_congr rfl; intro k hk
                    rw [h2sB_eq x k hx hk]; simp
          rw [hSub']
          simp only [add_mul, Finset.sum_add_distrib]
          have hT1 : ∑ k ∈ compSet H hH c, Matrix.diagonal dI x k * Kc k y =
              ((cK_fwd / 2 : ℝ) : ℂ) * H x y * dI x := by
            rw [Finset.sum_eq_single x]
            · simp [Kc, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]; ring
            · intro k _ hkx; simp [Matrix.diagonal_apply_ne _ (Ne.symm hkx)]
            · intro hnx; exact absurd hx hnx
          have hT2 : ∑ k ∈ compSet H hH c, lamI * H x k * Kc k y =
              lamI * ((cK_fwd / 2 : ℝ) : ℂ) * ∑ k ∈ compSet H hH c, H x k * H k y := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k hk
            simp [Kc, (Finset.mem_filter.mp hk).2, (Finset.mem_filter.mp hy).2]; ring
          rw [hT1, hT2]
        have hEq : (2 * s) * (Kc * B_I) x y = (2 * s) * (B_I * Kc) x y := by rw [hComm]
        rw [hL, hR] at hEq
        have hProd : (((cK_fwd / 2 : ℝ) : ℂ) * H x y) * (dI x - dI y) = 0 := by linear_combination -hEq
        have hCoeff : ((cK_fwd / 2 : ℝ) : ℂ) * H x y ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hcK_ne two_ne_zero)) hxy
        exact sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left hCoeff)
      have hPath := (compOf_eq_iff H hH i j).mp
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
      clear hj
      induction hPath with
      | refl => rfl
      | @tail x y hix hstep ih =>
        have hx : x ∈ compSet H hH c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ((compOf_eq_iff H hH i x).mpr hix).symm.trans (Finset.mem_filter.mp hi).2⟩
        have hy : y ∈ compSet H hH c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ((compOf_eq_iff H hH i y).mpr (hix.tail hstep)).symm.trans (Finset.mem_filter.mp hi).2⟩
        exact ih.trans (hEdge x y hx hy hstep.2)
    obtain ⟨i₀, hi₀⟩ := compSet_nonempty H hH c
    let α₀ : ℂ := dI i₀
    let β₀ : ℂ := lamI / ((cK_fwd / 2 : ℝ) : ℂ)
    have hM_eq : (2 * s) • B_I = α₀ • Pc + β₀ • Kc := by
      have hcK_half : ((cK_fwd / 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (div_ne_zero hcK_ne two_ne_zero)
      ext i j
      by_cases hi : i ∈ compSet H hH c
      · by_cases hj : j ∈ compSet H hH c
        · simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
          rw [h2sB_eq i j hi hj]
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
              hDiag i, mul_zero, add_zero, Pc, mediatorSupportProj, hi, if_true, mul_one,
              Kc, (Finset.mem_filter.mp hi).2, and_self]
            exact hdI_const i i₀ hi hi₀
          · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add, Matrix.smul_apply,
              smul_eq_mul, Pc, mediatorSupportProj, Kc, (Finset.mem_filter.mp hi).2,
              (Finset.mem_filter.mp hj).2, and_self, if_true, mul_zero, β₀]
            field_simp [hcK_half]
        · have hjc : compOf H hH j ≠ c := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hij : i ≠ j := fun h => hj (h ▸ hi)
          simp [hBI_supp i j (Or.inr hj), Pc, mediatorSupportProj, hij, Kc, hjc]
      · have hic : compOf H hH i ≠ c := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        by_cases hij : i = j
        · subst hij; simp [hBI_supp i i (Or.inl hi), Pc, mediatorSupportProj, hi, Kc, hic]
        · simp [hBI_supp i j (Or.inl hi), Pc, mediatorSupportProj, hij, Kc, hic]
    -- Define `O₀ := Matrix.of ![![0, (2 * s)⁻¹], ![(2 * r)⁻¹, 0]]` so `Q = O₀ ⊗ (α₀ Pc + β₀ Kc)`!
    let O₀ : QMat := Matrix.of ![![0, (2 * s)⁻¹], ![(2 * r)⁻¹, 0]]
    have hQ_fac : Q = O₀ ⊗ₖ (α₀ • Pc + β₀ • Kc) := by
      have h2s_ne : (2 * s : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hs_ne
      have h2r_ne : (2 * r : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hr_ne
      ext ⟨p, i⟩ ⟨q, j⟩
      fin_cases p <;> fin_cases q
      · simp [O₀, hQ_diag0 0 i j]
      · simp only [O₀, Matrix.kroneckerMap_apply, Matrix.of_apply]
        have hAt := congrFun (congrFun hM_eq i) j
        simp only [Matrix.smul_apply, smul_eq_mul] at hAt
        rw [← hAt]; change B_I i j = (2 * s)⁻¹ * (2 * s * B_I i j)
        field_simp [h2s_ne]
      · simp only [O₀, Matrix.kroneckerMap_apply, Matrix.of_apply]
        have hAt := congrFun (congrFun hM_eq i) j
        have hAt2 := congrFun (congrFun hsB_eq_rC i) j
        simp only [Matrix.smul_apply, smul_eq_mul] at hAt hAt2
        rw [← hAt]; change C_I i j = (2 * r)⁻¹ * (2 * s * B_I i j)
        have h3 : 2 * s * B_I i j = 2 * r * C_I i j := by linear_combination 2 * hAt2
        rw [h3]; field_simp [h2r_ne]
      · simp [O₀, hQ_diag0 1 i j]
    -- Show `g * (O₀ ⊗ Pc) * gᴴ = pauliZ ⊗ J₀` for some `J₀` supported on `T`!
    -- Indeed `O₀ = a • pauliX + b • pauliY`, so `g * (O₀ ⊗ Pc) * gᴴ` commutes with `1_A ⊗ PT`, wait:
    -- `g * (pauliX ⊗ Pc) * gᴴ = pauliZ ⊗ J_X`, and `g * (pauliY ⊗ Pc) * gᴴ = pauliZ ⊗ (-i J_X * J3)`?
    -- Check: `pauliY ⊗ Pc = -i * (pauliZ ⊗ Pc) * (pauliX ⊗ Pc)`!
    -- `g * (pauliZ ⊗ Pc) * gᴴ = ε_inv • (1_A ⊗ J3)` AND `g * (pauliX ⊗ Pc) * gᴴ = pauliZ ⊗ J_X`!
    -- So `g * (pauliY ⊗ Pc) * gᴴ = (-i * ε_inv) • (pauliZ ⊗ (J3 * J_X))`!
    let aO : ℂ := ((2 * s)⁻¹ + (2 * r)⁻¹) / 2
    let bO : ℂ := Complex.I * ((2 * s)⁻¹ - (2 * r)⁻¹) / 2
    have hO₀_decomp : O₀ = aO • pauliX + bO • pauliY := by
      ext p q
      rcases qubit_cases p with rfl | rfl <;> rcases qubit_cases q with rfl | rfl <;>
        (simp only [O₀, aO, bO, pauliX, pauliY, Matrix.add_apply, Matrix.smul_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul];
         ring_nf; try simp only [Complex.I_sq]; ring)
    have hG_Y : g * (pauliY ⊗ₖ Pc) * gᴴ = ((-Complex.I * (ε_inv : ℂ)) : ℂ) • (pauliZ ⊗ₖ (J3 * J_X)) := by
      have hYeq : pauliY ⊗ₖ Pc = (-Complex.I) • ((pauliZ ⊗ₖ Pc) * (pauliX ⊗ₖ Pc)) := by
        rw [← Matrix.mul_kronecker_mul]
        have hPc2 : Pc * Pc = Pc := by
          ext x y; by_cases hxy : x = y
          · subst hxy; by_cases hx : x ∈ compSet H hH c <;> simp [Pc, mediatorSupportProj, hx]
          · simp [Pc, mediatorSupportProj, hxy]
        rw [hPc2, ← Matrix.smul_kronecker]
        congr 1; ext p q; fin_cases p <;> fin_cases q <;>
          norm_num [pauliY, pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two]
      have hG_Z : g * (pauliZ ⊗ₖ Pc) * gᴴ = (ε_inv : ℂ) • ((1 : QMat) ⊗ₖ J3) := by
        calc g * (pauliZ ⊗ₖ Pc) * gᴴ
            = (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) * (g * Qproj (compSet H hH c) * gᴴ) := by
                simp only [Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul]
                rw [← Matrix.mul_assoc (pauliZ ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
          _ = (ε_inv : ℂ) • ((1 : QMat) ⊗ₖ J3) := by rw [hMoveG, hPushZ_R]
      calc g * (pauliY ⊗ₖ Pc) * gᴴ
          = (-Complex.I) • ((g * (pauliZ ⊗ₖ Pc) * gᴴ) * (g * (pauliX ⊗ₖ Pc) * gᴴ)) := by
              rw [hYeq, Matrix.mul_smul, Matrix.smul_mul]
              congr 1; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul]
        _ = ((-Complex.I * (ε_inv : ℂ)) : ℂ) • (pauliZ ⊗ₖ (J3 * J_X)) := by
              rw [hG_Z, hG_X, Matrix.smul_mul, smul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    let J₀ : CMatrix M M := aO • J_X + (bO * (-Complex.I * (ε_inv : ℂ))) • (J3 * J_X)
    have hG_O₀ : g * (O₀ ⊗ₖ Pc) * gᴴ = pauliZ ⊗ₖ J₀ := by
      rw [hO₀_decomp, Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.smul_kronecker,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, hG_X, hG_Y, smul_smul]
      simp only [J₀, Matrix.kronecker_add, Matrix.kronecker_smul]
    -- Now compute `1_A ⊗ Dγ = g * Q * gᴴ = (α₀ • pauliZ + (β₀ * ε_fwd) • 1_A) ⊗ J₀`!
    have hG_Kc : g * ((1 : QMat) ⊗ₖ Kc) * gᴴ = (ε_fwd : ℂ) • (pauliZ ⊗ₖ PT) := by
      have hε_sq : (ε_fwd : ℂ) * (ε_fwd : ℂ) = 1 := by rcases hε_fwd with rfl | rfl <;> norm_num
      have h1 := congrArg (fun Z : Gate => (ε_fwd : ℂ) • (g * Z * gᴴ)) hPullZ_L
      dsimp only at h1
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hε_sq, one_smul] at h1
      rw [← h1]
      calc (ε_fwd : ℂ) • (g * (Qproj (compSet H hH c) * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g)) * gᴴ)
          = (ε_fwd : ℂ) • ((g * Qproj (compSet H hH c) * gᴴ) * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * (g * gᴴ))) := by
              congr 1; simp only [Matrix.mul_assoc]
        _ = (ε_fwd : ℂ) • ((g * Qproj (compSet H hH c) * gᴴ) * (pauliZ ⊗ₖ (1 : CMatrix M M))) := by
              rw [hgr, Matrix.mul_one]
        _ = (ε_fwd : ℂ) • (pauliZ ⊗ₖ PT) := by
              rw [hMoveG, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have hDγ_eq : (1 : QMat) ⊗ₖ Dγ = (α₀ • pauliZ + (β₀ * (ε_fwd : ℂ)) • (1 : QMat)) ⊗ₖ J₀ := by
      have hGQ : g * Q * gᴴ = (1 : QMat) ⊗ₖ Dγ := by
        calc g * Q * gᴴ = (g * gᴴ) * ((1 : QMat) ⊗ₖ Dγ) * (g * gᴴ) := by simp only [Q, Matrix.mul_assoc]
          _ = (1 : QMat) ⊗ₖ Dγ := by rw [hgr, Matrix.one_mul, Matrix.mul_one]
      have hQsplit : Q = (O₀ ⊗ₖ Pc) * ((1 : QMat) ⊗ₖ (α₀ • Pc + β₀ • Kc)) := by
        rw [hQ_fac, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_add, Matrix.mul_smul,
          Matrix.mul_smul]
        have hPc2 : Pc * Pc = Pc := by
          ext x y; by_cases hxy : x = y
          · subst hxy; by_cases hx : x ∈ compSet H hH c <;> simp [Pc, mediatorSupportProj, hx]
          · simp [Pc, mediatorSupportProj, hxy]
        have hPcKc : Pc * Kc = Kc := by
          ext x y; simp only [Pc, mediatorSupportProj, Kc, Matrix.diagonal_mul]
          by_cases hx : x ∈ compSet H hH c
          · simp [hx, (Finset.mem_filter.mp hx).2]
          · have hxc : compOf H hH x ≠ c := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [hx, hxc]
        rw [hPc2, hPcKc]
      rw [← hGQ, hQsplit]
      calc g * ((O₀ ⊗ₖ Pc) * ((1 : QMat) ⊗ₖ (α₀ • Pc + β₀ • Kc))) * gᴴ
          = (g * (O₀ ⊗ₖ Pc) * gᴴ) * (g * ((1 : QMat) ⊗ₖ (α₀ • Pc + β₀ • Kc)) * gᴴ) := by
              calc g * ((O₀ ⊗ₖ Pc) * ((1 : QMat) ⊗ₖ (α₀ • Pc + β₀ • Kc))) * gᴴ
                  = g * ((O₀ ⊗ₖ Pc) * ((gᴴ * g) * ((1 : QMat) ⊗ₖ (α₀ • Pc + β₀ • Kc)))) * gᴴ := by
                      rw [hgl, Matrix.one_mul]
                _ = (g * (O₀ ⊗ₖ Pc) * gᴴ) * (g * ((1 : QMat) ⊗ₖ (α₀ • Pc + β₀ • Kc)) * gᴴ) := by
                      simp only [Matrix.mul_assoc]
        _ = (g * (O₀ ⊗ₖ Pc) * gᴴ) * (α₀ • (g * Qproj (compSet H hH c) * gᴴ) +
              β₀ • (g * ((1 : QMat) ⊗ₖ Kc) * gᴴ)) := by
              congr 1
              rw [Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.kronecker_smul,
                Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = (pauliZ ⊗ₖ J₀) * (α₀ • ((1 : QMat) ⊗ₖ PT) + (β₀ * (ε_fwd : ℂ)) • (pauliZ ⊗ₖ PT)) := by
              rw [hG_O₀, hMoveG, hG_Kc, smul_smul]
        _ = (α₀ • pauliZ + (β₀ * (ε_fwd : ℂ)) • (1 : QMat)) ⊗ₖ (J₀ * PT) := by
              have hZZ : (pauliZ : QMat) * pauliZ = 1 := by
                ext p q; fin_cases p <;> fin_cases q <;> norm_num [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
              simp only [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hZZ,
                Matrix.add_kronecker, Matrix.smul_kronecker]
        _ = (α₀ • pauliZ + (β₀ * (ε_fwd : ℂ)) • (1 : QMat)) ⊗ₖ J₀ := by
              have hJ₀PT : J₀ * PT = J₀ := by
                simp only [J₀, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, hJX_PT]
              rw [hJ₀PT]
    -- Comparing `(0,0)` and `(1,1)` blocks of `hDγ_eq` gives `α₀ = 0` and `(β₀ * ε_fwd) • J₀ = Dγ`!
    have hDγ_from_J₀ : (β₀ * (ε_fwd : ℂ)) • J₀ = Dγ := by
      ext x y
      have h0 := congrFun (congrFun hDγ_eq (0, x)) (0, y)
      have h1 := congrFun (congrFun hDγ_eq (1, x)) (1, y)
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, pauliZ, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_neg] at h0 h1
      simp only [Matrix.smul_apply, smul_eq_mul]
      linear_combination -(h0 + h1) / 2
    have hβ₀_ne : β₀ * (ε_fwd : ℂ) ≠ 0 := by
      intro hz; rw [hz, zero_smul] at hDγ_from_J₀
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
      have h0 := congrFun (congrFun hDγ_from_J₀ x) x
      simp only [Matrix.zero_apply, Dγ, Matrix.diagonal_apply_eq, hx, if_true] at h0
      exact left_ne_zero_of_mul_eq_one (hγ_unit x) h0.symm
    -- Pick any `x ∈ T`: `gᴴ |0, x⟩` and `gᴴ |1, x⟩` are pure product eigenstates of `O₀ ⊗ Pc` and `1_A ⊗ Kc`!
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    let c₀ : ℂ := β₀ * (ε_fwd : ℂ)
    have hG_O₀_Dγ : (c₀ • O₀) ⊗ₖ Pc = gᴴ * (pauliZ ⊗ₖ Dγ) * g := by
      calc (c₀ • O₀) ⊗ₖ Pc = c₀ • (gᴴ * (g * (O₀ ⊗ₖ Pc) * gᴴ) * g) := by
            rw [Matrix.smul_kronecker]; congr 1
            calc O₀ ⊗ₖ Pc = (gᴴ * g) * (O₀ ⊗ₖ Pc) * (gᴴ * g) := by rw [hgl, Matrix.one_mul, Matrix.mul_one]
              _ = gᴴ * (g * (O₀ ⊗ₖ Pc) * gᴴ) * g := by simp only [Matrix.mul_assoc]
        _ = gᴴ * (pauliZ ⊗ₖ (c₀ • J₀)) * g := by
            rw [hG_O₀, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
        _ = gᴴ * (pauliZ ⊗ₖ Dγ) * g := by rw [hDγ_from_J₀]
    -- Show `gᴴ |0, x⟩` is a product vector `|u⟩ ⊗ |w⟩` with `Kc |w⟩ = ε_fwd |w⟩` AND `|w⟩` supported on `≤ 2` vertices!
    -- Even cleaner: compute `compressedEffect ctx.ω.matrix (localLiftA g) x` directly!
    -- Let `E_x := compressedEffect ctx.ω.matrix (localLiftA g) x`.
    -- By `r3_g16_w_compressedEffect_diagonal_of_outside_edge` on `localLiftA g`: `E_x` is purely diagonal on `compSet c`!
    have hMoveG_W : localLiftA g * Wproj (compSet H hH c) * (localLiftA g)ᴴ = Wproj T :=
      whole_siteA_transport g _ _ hMoveG
    have hEx_diag := (r3_g16_w_compressedEffect_diagonal_of_outside_edge ctx H hDiag hNe hKern
      (localLiftA g) hg (compSet H hH c) T hMoveG_W u_out v_out hHout hOutSide x hx)
    -- Compute `E_x i j = (1/2) * (∑ p, star (g (0, x) (p, i)) * g (0, x) (p, j) + ∑ p, star (g (1, x) (p, i)) * g (1, x) (p, j))`!
    have hEx_formula (i j : M) :
        compressedEffect ctx.ω.matrix (localLiftA g) x i j =
          (1 / 2 : ℂ) * ((∑ p : Qubit, star (g (0, x) (p, i)) * g (0, x) (p, j)) +
                         (∑ p : Qubit, star (g (1, x) (p, i)) * g (1, x) (p, j))) := by
      have hLiftS : (localLiftA g)ᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single x x (1 : ℂ)) * localLiftA g =
          localLiftA (gᴴ * ((1 : QMat) ⊗ₖ Matrix.single x x (1 : ℂ)) * g) := by
        have hMid : ((1 : CMatrix Path Path) ⊗ₖ Matrix.single x x (1 : ℂ)) =
            localLiftA ((1 : QMat) ⊗ₖ Matrix.single x x (1 : ℂ)) := by
          rw [HeadlineShadowGQFTExclusion.localLiftA_kronecker, Matrix.one_kronecker_one]
        rw [hMid, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
          ← HeadlineShadowGQFTExclusion.localLiftA_mul, ← HeadlineShadowGQFTExclusion.localLiftA_mul]
      have hInner (a1 a2 : Qubit) :
          (gᴴ * ((1 : QMat) ⊗ₖ Matrix.single x x (1 : ℂ)) * g) (a1, i) (a2, j) =
            star (g (0, x) (a1, i)) * g (0, x) (a2, j) + star (g (1, x) (a1, i)) * g (1, x) (a2, j) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Finset.sum_eq_single x]
        · rw [Fin.sum_univ_two]
          have hMulRow (r0 : Qubit) :
              (gᴴ * ((1 : QMat) ⊗ₖ Matrix.single x x (1 : ℂ))) (a1, i) (r0, x) =
                star (g (r0, x) (a1, i)) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r0, Finset.sum_eq_single x]
            · simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
            · intro k _ hkx; simp [Matrix.kroneckerMap_apply, Ne.symm hkx]
            · intro h; exact absurd (Finset.mem_univ _) h
            · intro p _ hp; apply Finset.sum_eq_zero; intro k _
              simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hMulRow 0, hMulRow 1]
        · intro k _ hkx; apply Finset.sum_eq_zero; intro r0 _
          have hZ : (gᴴ * ((1 : QMat) ⊗ₖ Matrix.single x x (1 : ℂ))) (a1, i) (r0, k) = 0 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            apply Finset.sum_eq_zero; intro p _; apply Finset.sum_eq_zero; intro m _
            simp [Matrix.kroneckerMap_apply, Ne.symm hkx]
          rw [hZ, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      unfold compressedEffect
      rw [hLiftS]
      simp only [Fintype.sum_prod_type, HeadlineShadowGQFTExclusion.localLiftA_apply, hInner]
      have hCollapse (a1 a2 : Qubit) :
          ∑ b2 : Qubit, ∑ b1 : Qubit, ctx.ω.matrix (a2, b2) (a1, b1) *
              ((if b1 = b2 then (1 : ℂ) else 0) *
                (star (g (0, x) (a1, i)) * g (0, x) (a2, j) + star (g (1, x) (a1, i)) * g (1, x) (a2, j))) =
            reducedA_r3 ctx.ω.matrix a2 a1 *
              (star (g (0, x) (a1, i)) * g (0, x) (a2, j) + star (g (1, x) (a1, i)) * g (1, x) (a2, j)) := by
        simp only [reducedA_r3, Fin.sum_univ_two, show (0 : Qubit) ≠ 1 by decide,
          show (1 : Qubit) ≠ 0 by decide, if_true, if_false, one_mul, zero_mul, mul_zero,
          add_zero, zero_add]
        ring
      calc ∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
            ctx.ω.matrix (a2, b2) (a1, b1) *
              ((if b1 = b2 then (1 : ℂ) else 0) *
                (star (g (0, x) (a1, i)) * g (0, x) (a2, j) + star (g (1, x) (a1, i)) * g (1, x) (a2, j)))
          = ∑ a2 : Qubit, ∑ a1 : Qubit, ∑ b2 : Qubit, ∑ b1 : Qubit,
            ctx.ω.matrix (a2, b2) (a1, b1) *
              ((if b1 = b2 then (1 : ℂ) else 0) *
                (star (g (0, x) (a1, i)) * g (0, x) (a2, j) + star (g (1, x) (a1, i)) * g (1, x) (a2, j))) := by
            simp only [Fin.sum_univ_two]; ring
        _ = ∑ a2 : Qubit, ∑ a1 : Qubit, reducedA_r3 ctx.ω.matrix a2 a1 *
              (star (g (0, x) (a1, i)) * g (0, x) (a2, j) + star (g (1, x) (a1, i)) * g (1, x) (a2, j)) := by
            apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a1 _; exact hCollapse a1 a2
        _ = (1 / 2 : ℂ) * ((∑ p : Qubit, star (g (0, x) (p, i)) * g (0, x) (p, j)) +
                           (∑ p : Qubit, star (g (1, x) (p, i)) * g (1, x) (p, j))) := by
            simp only [hσA_half, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two,
              show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, if_true, if_false,
              mul_zero, zero_mul, add_zero, zero_add]
            ring
    -- From `hG_O₀_Dγ`: `g * ((c₀ • O₀) ⊗ Pc) = (pauliZ ⊗ Dγ) * g`!
    -- Therefore, setting `κ₀ := c₀ * (2 * s)⁻¹ / γ x`, for EVERY `i : M`:
    -- `g (0, x) (1, i) = κ₀ * g (0, x) (0, i)` AND `g (1, x) (1, i) = (-κ₀) * g (1, x) (0, i)`!
    let κ₀ : ℂ := c₀ * (2 * s)⁻¹ / γ x
    have hγx_ne : γ x ≠ 0 := left_ne_zero_of_mul_eq_one (hγ_unit x)
    have hRow_prop (r0 : Qubit) (i : M) :
        g (r0, x) (1, i) = (pauliZ r0 r0 * κ₀) * g (r0, x) (0, i) := by
      have hGmul : g * ((c₀ • O₀) ⊗ₖ Pc) = (pauliZ ⊗ₖ Dγ) * g := by
        calc g * ((c₀ • O₀) ⊗ₖ Pc) = g * (gᴴ * (pauliZ ⊗ₖ Dγ) * g) := by rw [hG_O₀_Dγ]
          _ = (g * gᴴ) * (pauliZ ⊗ₖ Dγ) * g := by simp only [Matrix.mul_assoc]
          _ = (pauliZ ⊗ₖ Dγ) * g := by rw [hgr, Matrix.one_mul]
      have hAt1 := congrFun (congrFun hGmul (r0, x)) (1, i)
      have hR1 : ((pauliZ ⊗ₖ Dγ) * g) (r0, x) (1, i) = (pauliZ r0 r0 * γ x) * g (r0, x) (1, i) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r0, Finset.sum_eq_single x]
        · simp [Matrix.kroneckerMap_apply, Dγ, hx, mul_assoc]
        · intro k _ hkx; simp [Matrix.kroneckerMap_apply, Dγ, Matrix.diagonal_apply_ne _ (Ne.symm hkx)]
        · simp
        · intro p _ hp; apply Finset.sum_eq_zero; intro k _
          rcases qubit_cases r0 with rfl | rfl <;> rcases qubit_cases p with rfl | rfl <;>
            (first | exact absurd rfl hp | simp [Matrix.kroneckerMap_apply, pauliZ])
        · simp
      have hL1 : (g * ((c₀ • O₀) ⊗ₖ Pc)) (r0, x) (1, i) =
          if i ∈ compSet H hH c then (c₀ * (2 * s)⁻¹) * g (r0, x) (0, i) else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit), Finset.sum_eq_single i]
        · by_cases hi : i ∈ compSet H hH c
          · simp [Matrix.kroneckerMap_apply, O₀, Pc, mediatorSupportProj, hi, mul_comm]
          · simp [Matrix.kroneckerMap_apply, O₀, Pc, mediatorSupportProj, hi]
        · intro k _ hki; simp [Matrix.kroneckerMap_apply, Pc, mediatorSupportProj, hki]
        · simp
        · intro p _ hp; apply Finset.sum_eq_zero; intro k _
          rcases qubit_cases p with rfl | rfl
          · exact absurd rfl hp
          · simp [Matrix.kroneckerMap_apply, O₀]
        · simp
      rw [hL1, hR1] at hAt1
      have hPZ_sq : pauliZ r0 r0 * pauliZ r0 r0 = 1 := by fin_cases r0 <;> norm_num [pauliZ]
      have hPZ_ne : pauliZ r0 r0 ≠ 0 := by fin_cases r0 <;> norm_num [pauliZ]
      by_cases hi : i ∈ compSet H hH c
      · rw [if_pos hi] at hAt1
        calc g (r0, x) (1, i)
            = (pauliZ r0 r0 / γ x) * ((pauliZ r0 r0 * γ x) * g (r0, x) (1, i)) := by
                field_simp [hγx_ne]; linear_combination -g (r0, x) (1, i) * hPZ_sq
          _ = (pauliZ r0 r0 / γ x) * ((c₀ * (2 * s)⁻¹) * g (r0, x) (0, i)) := by rw [← hAt1]
          _ = (pauliZ r0 r0 * κ₀) * g (r0, x) (0, i) := by simp only [κ₀]; ring
      · rw [if_neg hi] at hAt1
        have h10 : g (r0, x) (1, i) = 0 :=
          (mul_eq_zero.mp hAt1.symm).resolve_left (mul_ne_zero hPZ_ne hγx_ne)
        have hAt0 := congrFun (congrFun hGmul (r0, x)) (0, i)
        have hR0 : ((pauliZ ⊗ₖ Dγ) * g) (r0, x) (0, i) = (pauliZ r0 r0 * γ x) * g (r0, x) (0, i) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r0, Finset.sum_eq_single x]
          · simp [Matrix.kroneckerMap_apply, Dγ, hx, mul_assoc]
          · intro k _ hkx; simp [Matrix.kroneckerMap_apply, Dγ, Matrix.diagonal_apply_ne _ (Ne.symm hkx)]
          · simp
          · intro p _ hp; apply Finset.sum_eq_zero; intro k _
            rcases qubit_cases r0 with rfl | rfl <;> rcases qubit_cases p with rfl | rfl <;>
              (first | exact absurd rfl hp | simp [Matrix.kroneckerMap_apply, pauliZ])
          · simp
        have hL0 : (g * ((c₀ • O₀) ⊗ₖ Pc)) (r0, x) (0, i) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (1 : Qubit), Finset.sum_eq_single i]
          · simp [Matrix.kroneckerMap_apply, O₀, Pc, mediatorSupportProj, hi]
          · intro k _ hki; simp [Matrix.kroneckerMap_apply, Pc, mediatorSupportProj, hki]
          · simp
          · intro p _ hp; apply Finset.sum_eq_zero; intro k _
            rcases qubit_cases p with rfl | rfl
            · simp [Matrix.kroneckerMap_apply, O₀]
            · exact absurd rfl hp
          · simp
        rw [hL0, hR0] at hAt0
        have h00 : g (r0, x) (0, i) = 0 :=
          (mul_eq_zero.mp hAt0.symm).resolve_left (mul_ne_zero hPZ_ne hγx_ne)
        rw [h10, h00, mul_zero]
    -- Define `w₀ i := g (0, x) (0, i)` and `w₁ i := g (1, x) (0, i)`:
    let w₀ : M → ℂ := fun i => g (0, x) (0, i)
    let w₁ : M → ℂ := fun i => g (1, x) (0, i)
    have hw_out (r0 : Qubit) (i : M) (hi : i ∉ compSet H hH c) : g (r0, x) (0, i) = 0 := by
      have hGmul : g * ((c₀ • O₀) ⊗ₖ Pc) = (pauliZ ⊗ₖ Dγ) * g := by
        calc g * ((c₀ • O₀) ⊗ₖ Pc) = g * (gᴴ * (pauliZ ⊗ₖ Dγ) * g) := by rw [hG_O₀_Dγ]
          _ = (g * gᴴ) * (pauliZ ⊗ₖ Dγ) * g := by simp only [Matrix.mul_assoc]
          _ = (pauliZ ⊗ₖ Dγ) * g := by rw [hgr, Matrix.one_mul]
      have hAt0 := congrFun (congrFun hGmul (r0, x)) (0, i)
      have hR0 : ((pauliZ ⊗ₖ Dγ) * g) (r0, x) (0, i) = (pauliZ r0 r0 * γ x) * g (r0, x) (0, i) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r0, Finset.sum_eq_single x]
        · simp [Matrix.kroneckerMap_apply, Dγ, hx, mul_assoc]
        · intro k _ hkx; simp [Matrix.kroneckerMap_apply, Dγ, Matrix.diagonal_apply_ne _ (Ne.symm hkx)]
        · simp
        · intro p _ hp; apply Finset.sum_eq_zero; intro k _
          rcases qubit_cases r0 with rfl | rfl <;> rcases qubit_cases p with rfl | rfl <;>
            (first | exact absurd rfl hp | simp [Matrix.kroneckerMap_apply, pauliZ])
        · simp
      have hL0 : (g * ((c₀ • O₀) ⊗ₖ Pc)) (r0, x) (0, i) = 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (1 : Qubit), Finset.sum_eq_single i]
        · simp [Matrix.kroneckerMap_apply, O₀, Pc, mediatorSupportProj, hi]
        · intro k _ hki; simp [Matrix.kroneckerMap_apply, Pc, mediatorSupportProj, hki]
        · simp
        · intro p _ hp; apply Finset.sum_eq_zero; intro k _
          rcases qubit_cases p with rfl | rfl
          · simp [Matrix.kroneckerMap_apply, O₀]
          · exact absurd rfl hp
        · simp
      rw [hL0, hR0] at hAt0
      have hPZ_ne : pauliZ r0 r0 ≠ 0 := by fin_cases r0 <;> norm_num [pauliZ]
      exact (mul_eq_zero.mp hAt0.symm).resolve_left (mul_ne_zero hPZ_ne hγx_ne)
    have hOrth (i j : M) (hij : i ≠ j) : star (w₀ i) * w₀ j + star (w₁ i) * w₁ j = 0 := by
      have h0 := congrFun (congrFun hEx_diag.2.2 i) j
      rw [Matrix.diagonal_apply_ne _ hij, hEx_formula i j] at h0
      have hκ_factor : (1 / 2 : ℂ) * (1 + star κ₀ * κ₀) * (star (w₀ i) * w₀ j + star (w₁ i) * w₁ j) = 0 := by
        rw [← h0]
        simp only [Fin.sum_univ_two, hRow_prop 0 i, hRow_prop 0 j, hRow_prop 1 i, hRow_prop 1 j,
          pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul,
          star_mul', star_neg, w₀, w₁]
        ring
      have hFacNe : (1 / 2 : ℂ) * (1 + star κ₀ * κ₀) ≠ 0 := by
        apply mul_ne_zero (by norm_num)
        intro hz
        have hRe := congrArg Complex.re hz
        simp only [Complex.add_re, Complex.one_re, Complex.star_def, mul_comm (starRingEnd ℂ κ₀),
          Complex.mul_conj, Complex.ofReal_re, Complex.zero_re] at hRe
        linarith [Complex.normSq_nonneg κ₀]
      exact (mul_eq_zero.mp hκ_factor).resolve_left hFacNe
    -- Support `S_w := {i ∈ compSet c | w₀ i ≠ 0 ∨ w₁ i ≠ 0}` has cardinality `≤ 2` by Lagrange's identity in `ℂ²`!
    let S_w : Finset M := (compSet H hH c).filter (fun i => w₀ i ≠ 0 ∨ w₁ i ≠ 0)
    have hSw_le2 : S_w.card ≤ 2 := by
      by_contra hGt
      push_neg at hGt
      obtain ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hGt
      have hN1 : Complex.normSq (w₀ i₁) + Complex.normSq (w₁ i₁) > 0 := by
        rcases (Finset.mem_filter.mp hi₁).2 with h | h
        · linarith [Complex.normSq_pos.mpr h, Complex.normSq_nonneg (w₁ i₁)]
        · linarith [Complex.normSq_pos.mpr h, Complex.normSq_nonneg (w₀ i₁)]
      have hN2 : Complex.normSq (w₀ i₂) + Complex.normSq (w₁ i₂) > 0 := by
        rcases (Finset.mem_filter.mp hi₂).2 with h | h
        · linarith [Complex.normSq_pos.mpr h, Complex.normSq_nonneg (w₁ i₂)]
        · linarith [Complex.normSq_pos.mpr h, Complex.normSq_nonneg (w₀ i₂)]
      have hN3 : Complex.normSq (w₀ i₃) + Complex.normSq (w₁ i₃) > 0 := by
        rcases (Finset.mem_filter.mp hi₃).2 with h | h
        · linarith [Complex.normSq_pos.mpr h, Complex.normSq_nonneg (w₁ i₃)]
        · linarith [Complex.normSq_pos.mpr h, Complex.normSq_nonneg (w₀ i₃)]
      have hO12 := hOrth i₁ i₂ h12
      have hO13 := hOrth i₁ i₃ h13
      have hO23 := hOrth i₂ i₃ h23
      have hDet23 : w₀ i₂ * w₁ i₃ - w₁ i₂ * w₀ i₃ = 0 := by
        have hA : star (w₀ i₁) * (w₀ i₂ * w₁ i₃ - w₁ i₂ * w₀ i₃) = 0 := by
          linear_combination w₁ i₃ * hO12 - w₁ i₂ * hO13
        have hB : star (w₁ i₁) * (w₀ i₂ * w₁ i₃ - w₁ i₂ * w₀ i₃) = 0 := by
          linear_combination w₀ i₂ * hO13 - w₀ i₃ * hO12
        rcases (Finset.mem_filter.mp hi₁).2 with h | h
        · exact (mul_eq_zero.mp hA).resolve_left (star_ne_zero.mpr h)
        · exact (mul_eq_zero.mp hB).resolve_left (star_ne_zero.mpr h)
      have hLag :
          (w₀ i₂ * star (w₀ i₂) + w₁ i₂ * star (w₁ i₂)) * (w₀ i₃ * star (w₀ i₃) + w₁ i₃ * star (w₁ i₃)) =
          (star (w₀ i₂) * w₀ i₃ + star (w₁ i₂) * w₁ i₃) * (w₀ i₂ * star (w₀ i₃) + w₁ i₂ * star (w₁ i₃)) +
          (w₀ i₂ * w₁ i₃ - w₁ i₂ * w₀ i₃) * (star (w₀ i₂) * star (w₁ i₃) - star (w₁ i₂) * star (w₀ i₃)) := by
        ring
      rw [hO23, hDet23, zero_mul, zero_mul, add_zero] at hLag
      have hLagRe := congrArg Complex.re hLag
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.star_def, Complex.mul_conj,
        Complex.ofReal_re, Complex.ofReal_im, add_zero, mul_zero, sub_zero, Complex.zero_re] at hLagRe
      nlinarith
    -- Show `w₀` is nonzero and is a `Kc`-eigenvector: `∑ j, w₀ j * Kc j i = ε_fwd * w₀ i`!
    have hw₀_ne : ∃ i₁ ∈ S_w, w₀ i₁ ≠ 0 := by
      by_contra hAll; push_neg at hAll
      have hAll0 (i : M) : w₀ i = 0 := by
        by_cases hi : i ∈ compSet H hH c
        · by_cases hw : w₀ i = 0
          · exact hw
          · exact absurd (hAll i (Finset.mem_filter.mpr ⟨hi, Or.inl hw⟩)) hw
        · exact hw_out 0 i hi
      have hUnit := congrFun (congrFun hgr (0, x)) (0, x)
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at hUnit
      have hZ0 : ∑ i : M, g (0, x) (0, i) * gᴴ (0, i) (0, x) = 0 :=
        Finset.sum_eq_zero (fun i _ => by rw [show g (0, x) (0, i) = 0 from hAll0 i, zero_mul])
      have hZ1 : ∑ i : M, g (0, x) (1, i) * gᴴ (1, i) (0, x) = 0 :=
        Finset.sum_eq_zero (fun i _ => by
          rw [hRow_prop 0 i, show g (0, x) (0, i) = 0 from hAll0 i, mul_zero, zero_mul])
      rw [hZ0, hZ1, add_zero] at hUnit
      simp at hUnit
    have hw₀_eig (i : M) : ∑ j ∈ S_w, w₀ j * Kc j i = (ε_fwd : ℂ) * w₀ i := by
      have hGmul : g * ((1 : QMat) ⊗ₖ Kc) = (ε_fwd : ℂ) • ((pauliZ ⊗ₖ PT) * g) := by
        have h1 := congrArg (fun Z : Gate => Z * g) hG_Kc
        dsimp only at h1
        rw [Matrix.mul_assoc (g * _), hgl, Matrix.mul_one, Matrix.smul_mul] at h1
        exact h1
      have hAt := congrFun (congrFun hGmul (0, x)) (0, i)
      have hR : ((ε_fwd : ℂ) • ((pauliZ ⊗ₖ PT) * g)) (0, x) (0, i) = (ε_fwd : ℂ) * w₀ i := by
        rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type,
          Finset.sum_eq_single (0 : Qubit), Finset.sum_eq_single x]
        · simp [Matrix.kroneckerMap_apply, pauliZ, PT, mediatorSupportProj, hx, w₀]
        · intro k _ hkx; simp [Matrix.kroneckerMap_apply, PT, mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hkx)]
        · simp
        · intro p _ hp; apply Finset.sum_eq_zero; intro k _
          rcases qubit_cases p with rfl | rfl
          · exact absurd rfl hp
          · simp [Matrix.kroneckerMap_apply, pauliZ]
        · simp
      have hL : (g * ((1 : QMat) ⊗ₖ Kc)) (0, x) (0, i) = ∑ j ∈ S_w, w₀ j * Kc j i := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)]
        · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
          symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hj
          have hj0 : w₀ j = 0 := by
            by_cases hjC : j ∈ compSet H hH c
            · by_contra hne; exact hj (Finset.mem_filter.mpr ⟨hjC, Or.inl hne⟩)
            · exact hw_out 0 j hjC
          simp [w₀, hj0]
        · intro p _ hp; apply Finset.sum_eq_zero; intro k _
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp]
        · simp
      rw [hL, hR] at hAt; exact hAt
    -- Extract the unique neighbor `i₂ ∈ S_w` of `i₁`, prove `Kc i₁ i₂ * Kc i₂ i₁ = 1`, hence `compSet c ⊆ {i₁, i₂}`!
    obtain ⟨i₁, hi₁Sw, hw1_ne⟩ := hw₀_ne
    have hε_ne : (ε_fwd : ℂ) ≠ 0 := by rcases hε_fwd with rfl | rfl <;> norm_num
    have hε_sq : (ε_fwd : ℂ) * (ε_fwd : ℂ) = 1 := by rcases hε_fwd with rfl | rfl <;> norm_num
    have hHasI2 : ∃ i₂ ∈ S_w, i₂ ≠ i₁ ∧ w₀ i₂ ≠ 0 := by
      by_contra hNone; push_neg at hNone
      have hSum := hw₀_eig i₁
      rw [Finset.sum_eq_single i₁] at hSum
      · have hK0 : Kc i₁ i₁ = 0 := by
          by_cases h1 : compOf H hH i₁ = c <;> simp [Kc, h1, hDiag]
        rw [hK0, mul_zero] at hSum
        exact mul_ne_zero hε_ne hw1_ne hSum.symm
      · intro j hj hji; rw [hNone j hj hji, zero_mul]
      · intro hni; exact absurd hi₁Sw hni
    obtain ⟨i₂, hi₂Sw, h21, hw2_ne⟩ := hHasI2
    have hSw_eq : S_w = {i₁, i₂} := by
      have hSub : ({i₁, i₂} : Finset M) ⊆ S_w := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hi₁Sw
        · rw [Finset.mem_singleton.mp hz]; exact hi₂Sw
      exact (Finset.eq_of_subset_of_card_le hSub (by rw [Finset.card_pair h21.symm]; omega)).symm
    have hEq1 : w₀ i₂ * Kc i₂ i₁ = (ε_fwd : ℂ) * w₀ i₁ := by
      have h := hw₀_eig i₁
      rw [hSw_eq, Finset.sum_pair h21.symm] at h
      have hK0 : Kc i₁ i₁ = 0 := by by_cases h1 : compOf H hH i₁ = c <;> simp [Kc, h1, hDiag]
      rwa [hK0, mul_zero, zero_add] at h
    have hEq2 : w₀ i₁ * Kc i₁ i₂ = (ε_fwd : ℂ) * w₀ i₂ := by
      have h := hw₀_eig i₂
      rw [hSw_eq, Finset.sum_pair h21.symm] at h
      have hK0 : Kc i₂ i₂ = 0 := by by_cases h2 : compOf H hH i₂ = c <;> simp [Kc, h2, hDiag]
      rwa [hK0, mul_zero, add_zero] at h
    have hKc_prod : Kc i₁ i₂ * Kc i₂ i₁ = 1 := by
      have hMul : (w₀ i₁ * w₀ i₂) * (Kc i₁ i₂ * Kc i₂ i₁) = (w₀ i₁ * w₀ i₂) * 1 := by
        calc (w₀ i₁ * w₀ i₂) * (Kc i₁ i₂ * Kc i₂ i₁)
            = (w₀ i₁ * Kc i₁ i₂) * (w₀ i₂ * Kc i₂ i₁) := by ring
          _ = ((ε_fwd : ℂ) * w₀ i₂) * ((ε_fwd : ℂ) * w₀ i₁) := by rw [hEq1, hEq2]
          _ = (w₀ i₁ * w₀ i₂) * ((ε_fwd : ℂ) * (ε_fwd : ℂ)) := by ring
          _ = (w₀ i₁ * w₀ i₂) * 1 := by rw [hε_sq]
      exact mul_left_cancel₀ (mul_ne_zero hw1_ne hw2_ne) hMul
    have hKc_herm (u v : M) : Kc v u = star (Kc u v) := by
      by_cases hu : compOf H hH u = c <;> by_cases hv : compOf H hH v = c
      · simp only [Kc, hu, hv, and_self, if_true, star_mul', Complex.star_def, Complex.conj_ofReal]
        congr 1; exact (congrFun (congrFun hH.eq v) u).symm
      · simp [Kc, hu, hv]
      · simp [Kc, hu, hv]
      · simp [Kc, hu, hv]
    have hNoOtherNbr (a b' : M) (ha : a ∈ compSet H hH c) (hb' : b' ∈ compSet H hH c)
        (hKc1 : Kc a b' * Kc b' a = 1) : ∀ k : M, k ≠ b' → H a k = 0 := by
      intro k hkb
      by_cases hkC : k ∈ compSet H hH c
      · have hSq := congrFun (congrFun hKc_sq a) a
        rw [Matrix.mul_apply] at hSq
        have hPa : Pc a a = 1 := by simp [Pc, mediatorSupportProj, ha]
        rw [hPa] at hSq
        have hSplit : ∑ j : M, Kc a j * Kc j a =
            Kc a b' * Kc b' a + ∑ j ∈ Finset.univ.erase b', Kc a j * Kc j a := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b')]
        rw [hSplit, hKc1] at hSq
        have hRest : ∑ j ∈ Finset.univ.erase b', Kc a j * Kc j a = 0 := by linear_combination hSq
        have hRe := congrArg Complex.re hRest
        rw [Complex.zero_re, Complex.re_sum] at hRe
        have hNonneg (j : M) : 0 ≤ (Kc a j * Kc j a).re := by
          rw [hKc_herm a j, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
          exact Complex.normSq_nonneg _
        have hk0 : (Kc a k * Kc k a).re = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hNonneg j)).mp hRe k
            (Finset.mem_erase.mpr ⟨hkb, Finset.mem_univ k⟩)
        rw [hKc_herm a k, Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at hk0
        have hK0 : Kc a k = 0 := Complex.normSq_eq_zero.mp hk0
        simp only [Kc, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hkC).2, and_self, if_true] at hK0
        exact (mul_eq_zero.mp hK0).resolve_left
          (Complex.ofReal_ne_zero.mpr (div_ne_zero hcK_ne two_ne_zero))
      · exact H_eq_zero_across_comp H hH (fun hEq => hkC
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm.trans (Finset.mem_filter.mp ha).2⟩))
    have hi₁C : i₁ ∈ compSet H hH c := (Finset.mem_filter.mp hi₁Sw).1
    have hi₂C : i₂ ∈ compSet H hH c := (Finset.mem_filter.mp hi₂Sw).1
    have hNbr1 := hNoOtherNbr i₁ i₂ hi₁C hi₂C hKc_prod
    have hNbr2 := hNoOtherNbr i₂ i₁ hi₂C hi₁C (by rw [mul_comm]; exact hKc_prod)
    have hCompSub : compSet H hH c ⊆ {i₁, i₂} := by
      intro z hz
      have hPath := (compOf_eq_iff H hH i₁ z).mp
        ((Finset.mem_filter.mp hi₁C).2.trans (Finset.mem_filter.mp hz).2.symm)
      clear hz
      induction hPath with
      | refl => simp
      | @tail u v _ hstep ih =>
        rcases Finset.mem_insert.mp ih with rfl | hu2
        · by_cases hv : v = i₂
          · subst hv; simp
          · exact absurd (hNbr1 v hv) hstep.2
        · rw [Finset.mem_singleton.mp hu2] at hstep
          by_cases hv : v = i₁
          · subst hv; simp
          · exact absurd (hNbr2 v hv) hstep.2
    have hCardLe := Finset.card_le_card hCompSub
    rw [Finset.card_pair h21.symm] at hCardLe
    omega
  -- Now prove `γ u = γ v` on every edge from `ξ₁ = ξ₂`:
  refine ⟨hSame, fun u v huv => ?_⟩
  have h1 := spec.hEdge₁ u v
  have h2 := spec.hEdge₂ u v
  rw [← hSame] at h2
  have hπ : H (spec.π u) (spec.π v) ≠ 0 := (spec.hGraph u v).mpr huv
  have hRat : star (spec.β u) * spec.β v = star (spec.α u) * spec.α v := by
    apply mul_right_cancel₀ hπ; rw [h2, h1]
  calc spec.β u * star (spec.α u)
      = (spec.β u * star (spec.α u)) * (spec.α v * star (spec.α v)) := by rw [spec.hα_unit v, mul_one]
    _ = spec.β u * (star (spec.α u) * spec.α v) * star (spec.α v) := by ring
    _ = spec.β u * (star (spec.β u) * spec.β v) * star (spec.α v) := by rw [← hRat]
    _ = (spec.β u * star (spec.β u)) * (spec.β v * star (spec.α v)) := by ring
    _ = spec.β v * star (spec.α v) := by rw [spec.hβ_unit u, one_mul]

/-! ## Section 4: Global Site-B Eigenbasis Dichotomy Across All Bob Letters in `word` -/

/-- **Theorem 4 (Global Site-B Eigenbasis Dichotomy Across 100% of `G16_C1_TILTED_B`):**
For ANY admitted literal word `word` (`∀ l ∈ word, l.toMatrix ∈ ctx.G`, `localCircuit word = ctx.T`)
on ANY instance of `G16Cell_TiltedB ctx` with `hr3 : finrank = 3`, EITHER:
- **Branch 1 (Phase-Uniform on `Active H`):** Every Bob letter `b` in `word` is phase-uniform on
  `Active H` (`∀ i j, Active H i → Active H j → β i * star (α i) = β j * star (α j)`), OR
- **Branch 2 (Eigenbasis-Permuting on `Active H`):** Every Bob letter `b` in `word` has its
  base Site-B unitary `U_b` permuting `{P₁, P₂}`
  (`(U_b * P₁ * U_bᴴ = P₁ ∧ U_b * P₂ * U_bᴴ = P₂) ∨ (U_b * P₁ * U_bᴴ = P₂ ∧ U_b * P₂ * U_bᴴ = P₁)`). -/
theorem r3_g16_tiltedB_word_bob_eigenbasis_dichotomy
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
    (hTilt : G16Cell_TiltedB ctx)
    (sp : TiltedBSpectral (reducedA_r3 ctx.swap.ω.matrix)) :
    (∀ b, LocalLetter.siteB b ∈ word →
      ∃ spec : TiltedBobActiveSpec H sp b,
        ∀ i j, Active H i → Active H j →
          spec.β i * star (spec.α i) = spec.β j * star (spec.α j)) ∨
    (∀ b, LocalLetter.siteB b ∈ word →
      ∃ spec : TiltedBobActiveSpec H sp b,
        (spec.U_b * sp.P₁ * spec.U_bᴴ = sp.P₁ ∧ spec.U_b * sp.P₂ * spec.U_bᴴ = sp.P₂) ∨
        (spec.U_b * sp.P₁ * spec.U_bᴴ = sp.P₂ ∧ spec.U_b * sp.P₂ * spec.U_bᴴ = sp.P₁)) := by
  have hr2 : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) := by omega
  let σ : QMat := reducedA_r3 ctx.swap.ω.matrix
  have hP21 : sp.P₂ * sp.P₁ = 0 := tiltedB_P2_mul_P1 sp
  have hσ2 : σ * σ = ((sp.μ₁ ^ 2 : ℝ) : ℂ) • sp.P₁ + ((sp.μ₂ ^ 2 : ℝ) : ℂ) • sp.P₂ := by
    calc σ * σ = ((sp.μ₁ : ℂ) • sp.P₁ + (sp.μ₂ : ℂ) • sp.P₂) *
            ((sp.μ₁ : ℂ) • sp.P₁ + (sp.μ₂ : ℂ) • sp.P₂) := congrArg (fun X => X * X) sp.hσ_eq
      _ = ((sp.μ₁ ^ 2 : ℝ) : ℂ) • sp.P₁ + ((sp.μ₂ ^ 2 : ℝ) : ℂ) • sp.P₂ := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              sp.hP₁_sq, sp.hP₂_sq, sp.hP_orth, hP21, smul_zero, add_zero, zero_add]
            push_cast; ring_nf
  -- Helper: if `U` is unitary and `Uᴴ * (σ * σ) * U` commutes with `P₁` (i.e. `P₁ * (Uᴴ σ² U) * P₂ = 0`), then `U` permutes `{P₁, P₂}`!
  have hPermOfOff0 (U : QMat) (hUL : Uᴴ * U = 1) (hOff : sp.P₁ * (Uᴴ * (σ * σ) * U) * sp.P₂ = 0) :
      (U * sp.P₁ * Uᴴ = sp.P₁ ∧ U * sp.P₂ * Uᴴ = sp.P₂) ∨
      (U * sp.P₁ * Uᴴ = sp.P₂ ∧ U * sp.P₂ * Uᴴ = sp.P₁) := by
    have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hUL
    have hσ_herm : σ.IsHermitian := (reducedA_r3_posSemidef ctx.swap.ω).isHermitian
    have hA_herm : (Uᴴ * (σ * σ) * U).IsHermitian := by
      rw [Matrix.IsHermitian]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hσ_herm.eq, Matrix.mul_assoc]
    have hOff21 : sp.P₂ * (Uᴴ * (σ * σ) * U) * sp.P₁ = 0 := by
      have h := congrArg Matrix.conjTranspose hOff
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, sp.hP₁_herm.eq, sp.hP₂_herm.eq,
        hA_herm.eq, Matrix.conjTranspose_zero] at h
      simpa only [Matrix.mul_assoc] using h
    let A : QMat := Uᴴ * (σ * σ) * U
    have hA_diag : A = (sp.P₁ * A).trace • sp.P₁ + (sp.P₂ * A).trace • sp.P₂ := by
      calc A = (sp.P₁ + sp.P₂) * A * (sp.P₁ + sp.P₂) := by rw [sp.hP_sum, Matrix.one_mul, Matrix.mul_one]
        _ = sp.P₁ * A * sp.P₁ + sp.P₁ * A * sp.P₂ + (sp.P₂ * A * sp.P₁ + sp.P₂ * A * sp.P₂) := by
              simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
        _ = (sp.P₁ * A).trace • sp.P₁ + (sp.P₂ * A).trace • sp.P₂ := by
              rw [hOff, hOff21, add_zero, zero_add,
                  qmat_rank1_sandwich sp.hP₁_herm sp.hP₁_sq sp.hP₁_tr A,
                  qmat_rank1_sandwich sp.hP₂_herm sp.hP₂_sq sp.hP₂_tr A]
    -- Compare traces of `A` and `A * A` with `σ²` and `(σ²)²`!
    set a : ℂ := (sp.P₁ * A).trace
    set b0 : ℂ := (sp.P₂ * A).trace
    have hTr1 : a + b0 = ((sp.μ₁ ^ 2 : ℝ) : ℂ) + ((sp.μ₂ ^ 2 : ℝ) : ℂ) := by
      have hL : A.trace = a + b0 := by
        rw [hA_diag, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, sp.hP₁_tr, sp.hP₂_tr]
        simp
      have hR : A.trace = (σ * σ).trace := by
        calc (Uᴴ * (σ * σ) * U).trace = ((U * Uᴴ) * (σ * σ)).trace := by
              rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
          _ = (σ * σ).trace := by rw [hUR, Matrix.one_mul]
      rw [← hL, hR, hσ2, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, sp.hP₁_tr, sp.hP₂_tr]
      simp
    have hTr2 : a * a + b0 * b0 = ((sp.μ₁ ^ 2 : ℝ) : ℂ) * ((sp.μ₁ ^ 2 : ℝ) : ℂ) +
        ((sp.μ₂ ^ 2 : ℝ) : ℂ) * ((sp.μ₂ ^ 2 : ℝ) : ℂ) := by
      have hA2 : A * A = (a * a) • sp.P₁ + (b0 * b0) • sp.P₂ := by
        rw [hA_diag]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          sp.hP₁_sq, sp.hP₂_sq, sp.hP_orth, hP21, smul_zero, add_zero, zero_add]
      have hL : (A * A).trace = a * a + b0 * b0 := by
        rw [hA2, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, sp.hP₁_tr, sp.hP₂_tr]; simp
      have hR : (A * A).trace = ((σ * σ) * (σ * σ)).trace := by
        calc (A * A).trace = (Uᴴ * ((σ * σ) * ((U * Uᴴ) * (σ * σ))) * U).trace := by
              simp only [A, Matrix.mul_assoc]
          _ = (U * (Uᴴ * ((σ * σ) * (σ * σ)))).trace := by
              rw [hUR, Matrix.one_mul, Matrix.trace_mul_comm]
          _ = ((σ * σ) * (σ * σ)).trace := by rw [← Matrix.mul_assoc U Uᴴ, hUR, Matrix.one_mul]
      have hσ4 : (σ * σ) * (σ * σ) = (((sp.μ₁ ^ 2 : ℝ) : ℂ) * ((sp.μ₁ ^ 2 : ℝ) : ℂ)) • sp.P₁ +
          (((sp.μ₂ ^ 2 : ℝ) : ℂ) * ((sp.μ₂ ^ 2 : ℝ) : ℂ)) • sp.P₂ := by
        rw [hσ2]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          sp.hP₁_sq, sp.hP₂_sq, sp.hP_orth, hP21, smul_zero, add_zero, zero_add]
      rw [← hL, hR, hσ4, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, sp.hP₁_tr, sp.hP₂_tr]; simp
    have hCases : (a = ((sp.μ₁ ^ 2 : ℝ) : ℂ) ∧ b0 = ((sp.μ₂ ^ 2 : ℝ) : ℂ)) ∨
        (a = ((sp.μ₂ ^ 2 : ℝ) : ℂ) ∧ b0 = ((sp.μ₁ ^ 2 : ℝ) : ℂ)) := by
      have hTr1Sq : (a + b0) * (a + b0) = (((sp.μ₁ ^ 2 : ℝ) : ℂ) + ((sp.μ₂ ^ 2 : ℝ) : ℂ)) *
          (((sp.μ₁ ^ 2 : ℝ) : ℂ) + ((sp.μ₂ ^ 2 : ℝ) : ℂ)) := congrArg (fun x => x * x) hTr1
      have hxy : ((sp.μ₁ ^ 2 : ℝ) : ℂ) * ((sp.μ₂ ^ 2 : ℝ) : ℂ) = a * b0 := by
        linear_combination (hTr2 - hTr1Sq) / 2
      have hFac' : (a - ((sp.μ₁ ^ 2 : ℝ) : ℂ)) * (a - ((sp.μ₂ ^ 2 : ℝ) : ℂ)) = 0 := by
        linear_combination hxy + a * hTr1
      rcases mul_eq_zero.mp hFac' with h1 | h2
      · left; refine ⟨sub_eq_zero.mp h1, ?_⟩; linear_combination hTr1 - (sub_eq_zero.mp h1)
      · right; refine ⟨sub_eq_zero.mp h2, ?_⟩; linear_combination hTr1 - (sub_eq_zero.mp h2)
    have hDiffNe : ((sp.μ₁ ^ 2 : ℝ) : ℂ) - ((sp.μ₂ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      have hR : sp.μ₁ ^ 2 - sp.μ₂ ^ 2 ≠ 0 := by nlinarith [sp.hμ₂_pos, sp.hμ_lt]
      exact_mod_cast hR
    have hConjA : U * A * Uᴴ = σ * σ := by
      simp only [A, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hUR, Matrix.one_mul, Matrix.mul_one]
    rcases hCases with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
    · left
      have hEq1 : ((sp.μ₁ ^ 2 : ℝ) : ℂ) • (U * sp.P₁ * Uᴴ) + ((sp.μ₂ ^ 2 : ℝ) : ℂ) • (U * sp.P₂ * Uᴴ) =
          ((sp.μ₁ ^ 2 : ℝ) : ℂ) • sp.P₁ + ((sp.μ₂ ^ 2 : ℝ) : ℂ) • sp.P₂ := by
        rw [← hσ2, ← hConjA, hA_diag, ha1, hb2]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      have hSumU : U * sp.P₁ * Uᴴ + U * sp.P₂ * Uᴴ = 1 := by
        rw [← Matrix.add_mul, ← Matrix.mul_add, sp.hP_sum, Matrix.mul_one, hUR]
      have hP1 : U * sp.P₁ * Uᴴ = sp.P₁ := by
        have hSub : (((sp.μ₁ ^ 2 : ℝ) : ℂ) - ((sp.μ₂ ^ 2 : ℝ) : ℂ)) • (U * sp.P₁ * Uᴴ - sp.P₁) = 0 := by
          have hP2u : U * sp.P₂ * Uᴴ = 1 - U * sp.P₁ * Uᴴ := eq_sub_of_add_eq' hSumU
          have hP2s : sp.P₂ = 1 - sp.P₁ := eq_sub_of_add_eq' sp.hP_sum
          rw [hP2u, hP2s] at hEq1
          ext r s
          have h0 := congrFun (congrFun hEq1 r) s
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h0 ⊢
          linear_combination h0
        exact sub_eq_zero.mp ((smul_eq_zero.mp hSub).resolve_left hDiffNe)
      refine ⟨hP1, ?_⟩
      rw [hP1] at hSumU
      calc U * sp.P₂ * Uᴴ = 1 - sp.P₁ := eq_sub_of_add_eq' hSumU
        _ = sp.P₂ := (eq_sub_of_add_eq' sp.hP_sum).symm
    · right
      have hEq1 : ((sp.μ₂ ^ 2 : ℝ) : ℂ) • (U * sp.P₁ * Uᴴ) + ((sp.μ₁ ^ 2 : ℝ) : ℂ) • (U * sp.P₂ * Uᴴ) =
          ((sp.μ₁ ^ 2 : ℝ) : ℂ) • sp.P₁ + ((sp.μ₂ ^ 2 : ℝ) : ℂ) • sp.P₂ := by
        rw [← hσ2, ← hConjA, hA_diag, ha2, hb1]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      have hSumU : U * sp.P₁ * Uᴴ + U * sp.P₂ * Uᴴ = 1 := by
        rw [← Matrix.add_mul, ← Matrix.mul_add, sp.hP_sum, Matrix.mul_one, hUR]
      have hP1 : U * sp.P₁ * Uᴴ = sp.P₂ := by
        have hSub : (((sp.μ₁ ^ 2 : ℝ) : ℂ) - ((sp.μ₂ ^ 2 : ℝ) : ℂ)) • (sp.P₂ - U * sp.P₁ * Uᴴ) = 0 := by
          ext r s
          have h0 := congrFun (congrFun hEq1 r) s
          have hu := congrFun (congrFun hSumU r) s
          have hp := congrFun (congrFun sp.hP_sum r) s
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h0 hu hp ⊢
          linear_combination h0 - ((sp.μ₁ ^ 2 : ℝ) : ℂ) * hu + ((sp.μ₁ ^ 2 : ℝ) : ℂ) * hp
        exact (sub_eq_zero.mp ((smul_eq_zero.mp hSub).resolve_left hDiffNe)).symm
      refine ⟨hP1, ?_⟩
      rw [hP1] at hSumU
      calc U * sp.P₂ * Uᴴ = 1 - sp.P₂ := eq_sub_of_add_eq' hSumU
        _ = sp.P₁ := (eq_sub_of_add_eq sp.hP_sum).symm
  -- Helper: if ANY admitted Bob gate `b₀` is non-phase-uniform on `Active H`, then `U_{b₀}` permutes `{P₁, P₂}`!
  have hNonUnifPerm (b₀ : Gate) (hb₀ : localLiftB b₀ ∈ ctx.G) (spec₀ : TiltedBobActiveSpec H sp b₀)
      (i₁ i₂ : M) (hi₁ : Active H i₁) (hi₂ : Active H i₂)
      (hNeγ : spec₀.β i₁ * star (spec₀.α i₁) ≠ spec₀.β i₂ * star (spec₀.α i₂)) :
      (spec₀.U_b * sp.P₁ * spec₀.U_bᴴ = sp.P₁ ∧ spec₀.U_b * sp.P₂ * spec₀.U_bᴴ = sp.P₂) ∨
      (spec₀.U_b * sp.P₁ * spec₀.U_bᴴ = sp.P₂ ∧ spec₀.U_b * sp.P₂ * spec₀.U_bᴴ = sp.P₁) := by
    -- Apply Theorem 2 to `b₀ᴴ ∈ ctx.G`: its active columns are `(V (π⁻¹ x))ᴴ = (star α P₁ + star β P₂) * U_bᴴ`!
    have hb₀_adj : localLiftB b₀ᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]; exact ctx.hG_adj _ hb₀
    obtain ⟨specAdj⟩ :=
      r3_g16_tiltedB_monomial_bob_active_spectral_diag ctx H hH hDiag hNe hKern hSlice hr2
        c hc g b₀ᴴ hg hb₀_adj hG hTilt sp
    have hVadj_eq (i : M) (hi : Active H i) : specAdj.V (spec₀.π i) = (spec₀.V i)ᴴ := by
      have hπiA : Active H (spec₀.π i) := by
        obtain ⟨j, hij⟩ := hi; exact ⟨spec₀.π j, (spec₀.hGraph i j).mpr hij⟩
      have hπ_inv : specAdj.π (spec₀.π i) = i := by
        by_contra hne
        have hZ : (spec₀.V i)ᴴ = 0 := by
          ext p q
          have h1 : b₀ᴴ (p, i) (q, spec₀.π i) = (spec₀.V i)ᴴ p q := by
            simp [Matrix.conjTranspose_apply, spec₀.hCols]
          have h2 : b₀ᴴ (p, i) (q, spec₀.π i) = 0 := by
            rw [specAdj.hCols, if_neg (Ne.symm hne)]
          exact h1.symm.trans h2
        have hU := spec₀.hV_unit i
        have hV0 : spec₀.V i = 0 := by
          have := congrArg Matrix.conjTranspose hZ; simpa using this
        rw [hV0, Matrix.mul_zero] at hU
        exact one_ne_zero (congrFun (congrFun hU.symm 0) 0)
      ext p q
      have h1 : b₀ᴴ (p, i) (q, spec₀.π i) = (spec₀.V i)ᴴ p q := by
        simp [Matrix.conjTranspose_apply, spec₀.hCols]
      have h2 : b₀ᴴ (p, i) (q, spec₀.π i) = specAdj.V (spec₀.π i) p q := by
        rw [specAdj.hCols, hπ_inv, if_pos rfl]
      exact h2.symm.trans h1
    -- For active `i`, `specAdj.V (π i) * σ² * (specAdj.V (π i))ᴴ = specAdj.U_b * σ² * specAdj.U_bᴴ` (independent of `i`)!
    have hAdjConst (i : M) (hi : Active H i) :
        (spec₀.V i)ᴴ * (σ * σ) * spec₀.V i = specAdj.U_b * (σ * σ) * specAdj.U_bᴴ := by
      have hπiA : Active H (spec₀.π i) := by
        obtain ⟨j, hij⟩ := hi; exact ⟨spec₀.π j, (spec₀.hGraph i j).mpr hij⟩
      have hV_eq : spec₀.V i = (specAdj.V (spec₀.π i))ᴴ := by
        rw [hVadj_eq i hi, Matrix.conjTranspose_conjTranspose]
      rw [← hVadj_eq i hi, hV_eq, specAdj.hV_active (spec₀.π i) hπiA]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        sp.hP₁_herm.eq, sp.hP₂_herm.eq, Matrix.mul_assoc, hσ2]
      have hD_comm : (specAdj.α (spec₀.π i) • sp.P₁ + specAdj.β (spec₀.π i) • sp.P₂) *
          (((sp.μ₁ ^ 2 : ℝ) : ℂ) • sp.P₁ + ((sp.μ₂ ^ 2 : ℝ) : ℂ) • sp.P₂) *
          (star (specAdj.α (spec₀.π i)) • sp.P₁ + star (specAdj.β (spec₀.π i)) • sp.P₂) =
          ((sp.μ₁ ^ 2 : ℝ) : ℂ) • sp.P₁ + ((sp.μ₂ ^ 2 : ℝ) : ℂ) • sp.P₂ := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          sp.hP₁_sq, sp.hP₂_sq, sp.hP_orth, hP21, smul_zero, add_zero, zero_add]
        congr 1
        · congr 1; calc star (specAdj.α (spec₀.π i)) * (((sp.μ₁ ^ 2 : ℝ) : ℂ) * specAdj.α (spec₀.π i))
              = (specAdj.α (spec₀.π i) * star (specAdj.α (spec₀.π i))) * ((sp.μ₁ ^ 2 : ℝ) : ℂ) := by ring
            _ = ((sp.μ₁ ^ 2 : ℝ) : ℂ) := by rw [specAdj.hα_unit, one_mul]
        · congr 1; calc star (specAdj.β (spec₀.π i)) * (((sp.μ₂ ^ 2 : ℝ) : ℂ) * specAdj.β (spec₀.π i))
              = (specAdj.β (spec₀.π i) * star (specAdj.β (spec₀.π i))) * ((sp.μ₂ ^ 2 : ℝ) : ℂ) := by ring
            _ = ((sp.μ₂ ^ 2 : ℝ) : ℂ) := by rw [specAdj.hβ_unit, one_mul]
      calc specAdj.U_b * ((specAdj.α (spec₀.π i) • sp.P₁ + specAdj.β (spec₀.π i) • sp.P₂) *
            ((((sp.μ₁ ^ 2 : ℝ) : ℂ) • sp.P₁ + ((sp.μ₂ ^ 2 : ℝ) : ℂ) • sp.P₂) *
              ((star (specAdj.α (spec₀.π i)) • sp.P₁ + star (specAdj.β (spec₀.π i)) • sp.P₂) * specAdj.U_bᴴ)))
          = specAdj.U_b * (((specAdj.α (spec₀.π i) • sp.P₁ + specAdj.β (spec₀.π i) • sp.P₂) *
              (((sp.μ₁ ^ 2 : ℝ) : ℂ) • sp.P₁ + ((sp.μ₂ ^ 2 : ℝ) : ℂ) • sp.P₂) *
              (star (specAdj.α (spec₀.π i)) • sp.P₁ + star (specAdj.β (spec₀.π i)) • sp.P₂)) * specAdj.U_bᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = specAdj.U_b * ((((sp.μ₁ ^ 2 : ℝ) : ℂ) • sp.P₁ + ((sp.μ₂ ^ 2 : ℝ) : ℂ) • sp.P₂) * specAdj.U_bᴴ) := by
              rw [hD_comm]
    -- Compare `i₁` and `i₂` sandwiched between `P₁` and `P₂`!
    have hEq12 : (spec₀.V i₁)ᴴ * (σ * σ) * spec₀.V i₁ = (spec₀.V i₂)ᴴ * (σ * σ) * spec₀.V i₂ :=
      (hAdjConst i₁ hi₁).trans (hAdjConst i₂ hi₂).symm
    have hSand12 (i : M) (hi : Active H i) :
        sp.P₁ * ((spec₀.V i)ᴴ * (σ * σ) * spec₀.V i) * sp.P₂ =
          (spec₀.β i * star (spec₀.α i)) • (sp.P₁ * (spec₀.U_bᴴ * (σ * σ) * spec₀.U_b) * sp.P₂) := by
      rw [spec₀.hV_active i hi]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        sp.hP₁_herm.eq, sp.hP₂_herm.eq, Matrix.mul_assoc]
      have hL : sp.P₁ * (star (spec₀.α i) • sp.P₁ + star (spec₀.β i) • sp.P₂) = star (spec₀.α i) • sp.P₁ := by
        rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, sp.hP₁_sq, sp.hP_orth, smul_zero, add_zero]
      have hR : (spec₀.α i • sp.P₁ + spec₀.β i • sp.P₂) * sp.P₂ = spec₀.β i • sp.P₂ := by
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, sp.hP_orth, sp.hP₂_sq, smul_zero, zero_add]
      calc sp.P₁ * ((star (spec₀.α i) • sp.P₁ + star (spec₀.β i) • sp.P₂) *
            (spec₀.U_bᴴ * (σ * (σ * (spec₀.U_b * ((spec₀.α i • sp.P₁ + spec₀.β i • sp.P₂) * sp.P₂))))))
          = (sp.P₁ * (star (spec₀.α i) • sp.P₁ + star (spec₀.β i) • sp.P₂)) *
            (spec₀.U_bᴴ * (σ * σ) * spec₀.U_b) * ((spec₀.α i • sp.P₁ + spec₀.β i • sp.P₂) * sp.P₂) := by
              simp only [Matrix.mul_assoc]
        _ = (star (spec₀.α i) • sp.P₁) * (spec₀.U_bᴴ * (σ * σ) * spec₀.U_b) * (spec₀.β i • sp.P₂) := by
              rw [hL, hR]
        _ = (spec₀.β i * star (spec₀.α i)) • (sp.P₁ * (spec₀.U_bᴴ * (σ * (σ * (spec₀.U_b * sp.P₂))))) := by
              simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    have hOffEq := congrArg (fun Z : QMat => sp.P₁ * Z * sp.P₂) hEq12
    dsimp only at hOffEq
    rw [hSand12 i₁ hi₁, hSand12 i₂ hi₂] at hOffEq
    have hDiffSmul : (spec₀.β i₁ * star (spec₀.α i₁) - spec₀.β i₂ * star (spec₀.α i₂)) •
        (sp.P₁ * (spec₀.U_bᴴ * (σ * σ) * spec₀.U_b) * sp.P₂) = 0 := by
      rw [sub_smul, sub_eq_zero]; exact hOffEq
    have hOff0 : sp.P₁ * (spec₀.U_bᴴ * (σ * σ) * spec₀.U_b) * sp.P₂ = 0 :=
      (smul_eq_zero.mp hDiffSmul).resolve_left (sub_ne_zero.mpr hNeγ)
    exact hPermOfOff0 spec₀.U_b spec₀.hUb_unit hOff0
  -- Now prove the dichotomy across all Bob letters in `word`!
  by_cases hAllUnif : ∀ b, LocalLetter.siteB b ∈ word →
      ∃ spec : TiltedBobActiveSpec H sp b,
        ∀ i j, Active H i → Active H j →
          spec.β i * star (spec.α i) = spec.β j * star (spec.α j)
  · exact Or.inl hAllUnif
  · right
    push_neg at hAllUnif
    obtain ⟨b₀, hb₀_mem, hb₀_notUnif⟩ := hAllUnif
    have hb₀ : localLiftB b₀ ∈ ctx.G := hWord _ hb₀_mem
    obtain ⟨spec₀⟩ :=
      r3_g16_tiltedB_monomial_bob_active_spectral_diag ctx H hH hDiag hNe hKern hSlice hr2
        c hc g b₀ hg hb₀ hG hTilt sp
    obtain ⟨i₁, i₂, hi₁, hi₂, hNeγ₀⟩ := hb₀_notUnif spec₀
    have hPerm₀ := hNonUnifPerm b₀ hb₀ spec₀ i₁ i₂ hi₁ hi₂ hNeγ₀
    -- Show EVERY Bob letter `b` in `word` also has `U_b` permuting `{P₁, P₂}`!
    intro b hb_mem
    have hb : localLiftB b ∈ ctx.G := hWord _ hb_mem
    obtain ⟨spec⟩ :=
      r3_g16_tiltedB_monomial_bob_active_spectral_diag ctx H hH hDiag hNe hKern hSlice hr2
        c hc g b hg hb hG hTilt sp
    refine ⟨spec, ?_⟩
    by_cases hUnifB : ∀ i j, Active H i → Active H j →
        spec.β i * star (spec.α i) = spec.β j * star (spec.α j)
    · -- `b` is phase-uniform on `Active H`, so `b * b₀ * bᴴ ∈ ctx.G` is STILL non-phase-uniform on `Active H`,
      -- forcing `U_b` to permute `{P₁, P₂}`!
      let bConj : Gate := b * b₀ * bᴴ
      have hbConj : localLiftB bConj ∈ ctx.G := by
        rw [show localLiftB bConj = localLiftB b * localLiftB b₀ * (localLiftB b)ᴴ by
          simp only [bConj, HeadlineShadowGQFTExclusion.localLiftB_mul,
            HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]]
        exact ctx.hG_mul _ (ctx.hG_mul _ hb _ hb₀) _ (ctx.hG_adj _ hb)
      obtain ⟨specC⟩ :=
        r3_g16_tiltedB_monomial_bob_active_spectral_diag ctx H hH hDiag hNe hKern hSlice hr2
          c hc g bConj hg hbConj hG hTilt sp
      -- Compute the active column of `bConj` at `spec.π i`: it is `V_b (π₀ i) * V_{b₀} i * (V_b i)ᴴ`!
      have hColConj (i : M) :
          ∀ p j q, bConj (p, j) (q, spec.π i) =
            if j = spec.π (spec₀.π i) then
              (spec.V (spec₀.π i) * spec₀.V i * (spec.V i)ᴴ) p q
            else 0 := by
        intro p j q
        simp only [bConj]
        have hStep1 (r : Qubit) (k : M) :
            (b * b₀) (p, j) (r, k) =
              if j = spec.π (spec₀.π k) then (spec.V (spec₀.π k) * spec₀.V k) p r else 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
          rw [Finset.sum_eq_single (spec₀.π k)]
          · simp only [spec.hCols, spec₀.hCols, if_true]
            by_cases hj : j = spec.π (spec₀.π k)
            · simp only [hj, if_true, Matrix.mul_apply]
            · simp only [hj, if_false, zero_mul, Finset.sum_const_zero]
          · intro x _ hx; apply Finset.sum_eq_zero; intro t _
            rw [spec₀.hCols, if_neg hx, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
        rw [Finset.sum_eq_single i]
        · simp only [hStep1, Matrix.conjTranspose_apply, spec.hCols, if_true]
          by_cases hj : j = spec.π (spec₀.π i)
          · simp only [hj, if_true, Matrix.mul_apply]
            apply Finset.sum_congr rfl; intro r _; simp [Matrix.conjTranspose_apply]
          · simp only [hj, if_false, zero_mul, Finset.sum_const_zero]
        · intro k _ hk; apply Finset.sum_eq_zero; intro r _
          have hne : spec.π i ≠ spec.π k := fun h => hk (spec.π.injective h).symm
          rw [Matrix.conjTranspose_apply, spec.hCols, if_neg hne, star_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hVC_eq (i : M) (hi : Active H i) :
          specC.V (spec.π i) = spec.V (spec₀.π i) * spec₀.V i * (spec.V i)ᴴ := by
        have hπiA : Active H (spec.π i) := by
          obtain ⟨j, hij⟩ := hi; exact ⟨spec.π j, (spec.hGraph i j).mpr hij⟩
        have hπC : specC.π (spec.π i) = spec.π (spec₀.π i) := by
          by_contra hne
          have hZ : spec.V (spec₀.π i) * spec₀.V i * (spec.V i)ᴴ = 0 := by
            ext p q
            have h1 := hColConj i p (spec.π (spec₀.π i)) q
            have h2 := specC.hCols p (spec.π (spec₀.π i)) q (spec.π i)
            rw [if_pos rfl] at h1; rw [if_neg (Ne.symm hne)] at h2
            exact h1.symm.trans h2
          have hU := spec.hV_unit (spec₀.π i)
          have hU0 := spec₀.hV_unit i
          have hUiR : spec.V i * (spec.V i)ᴴ = 1 := mul_eq_one_comm.mp (spec.hV_unit i)
          have hProd : (spec.V (spec₀.π i) * spec₀.V i * (spec.V i)ᴴ) *
              (spec.V (spec₀.π i) * spec₀.V i * (spec.V i)ᴴ)ᴴ = 1 := by
            have hR1 : spec.V (spec₀.π i) * (spec.V (spec₀.π i))ᴴ = 1 := mul_eq_one_comm.mp hU
            have hR0 : spec₀.V i * (spec₀.V i)ᴴ = 1 := mul_eq_one_comm.mp hU0
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (spec.V i)ᴴ (spec.V i), spec.hV_unit i, Matrix.one_mul,
              ← Matrix.mul_assoc (spec₀.V i) (spec₀.V i)ᴴ, hR0, Matrix.one_mul, hR1]
          rw [hZ, Matrix.zero_mul] at hProd
          exact one_ne_zero (congrFun (congrFun hProd.symm 0) 0)
        ext p q
        have h1 := hColConj i p (spec.π (spec₀.π i)) q
        have h2 := specC.hCols p (spec.π (spec₀.π i)) q (spec.π i)
        rw [if_pos rfl] at h1; rw [hπC, if_pos rfl] at h2
        exact h2.symm.trans h1
      -- For active `i`, since `b` is phase-uniform on `Active H`, `spec.V (π₀ i) * spec₀.V i * (spec.V i)ᴴ =
      -- (α_b(π₀ i) * star(α_b i)) • (U_b * U_{b₀} * (α' P₁ + β' P₂) * U_bᴴ)`!
      -- Therefore `VC(π i) * σ² * VC(π i)ᴴ = specC.U_b * σ² * specC.U_bᴴ` (independent of `i`),
      -- which forces `(α' P₁ + β' P₂) * (U_bᴴ σ² U_b) * (α' P₁ + β' P₂)ᴴ` to be independent of `i`!
      have hConstC (i : M) (hi : Active H i) :
          specC.V (spec.π i) * (σ * σ) * (specC.V (spec.π i))ᴴ = specC.U_b * (σ * σ) * specC.U_bᴴ := by
        have hπiA : Active H (spec.π i) := by
          obtain ⟨j, hij⟩ := hi; exact ⟨spec.π j, (spec.hGraph i j).mpr hij⟩
        rw [specC.hV_active (spec.π i) hπiA]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
          sp.hP₁_herm.eq, sp.hP₂_herm.eq, Matrix.mul_assoc, hσ2]
        have hD_comm : (specC.α (spec.π i) • sp.P₁ + specC.β (spec.π i) • sp.P₂) *
            (((sp.μ₁ ^ 2 : ℝ) : ℂ) • sp.P₁ + ((sp.μ₂ ^ 2 : ℝ) : ℂ) • sp.P₂) *
            (star (specC.α (spec.π i)) • sp.P₁ + star (specC.β (spec.π i)) • sp.P₂) =
            ((sp.μ₁ ^ 2 : ℝ) : ℂ) • sp.P₁ + ((sp.μ₂ ^ 2 : ℝ) : ℂ) • sp.P₂ := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            sp.hP₁_sq, sp.hP₂_sq, sp.hP_orth, hP21, smul_zero, add_zero, zero_add]
          congr 1
          · congr 1; calc star (specC.α (spec.π i)) * (((sp.μ₁ ^ 2 : ℝ) : ℂ) * specC.α (spec.π i))
                = (specC.α (spec.π i) * star (specC.α (spec.π i))) * ((sp.μ₁ ^ 2 : ℝ) : ℂ) := by ring
              _ = ((sp.μ₁ ^ 2 : ℝ) : ℂ) := by rw [specC.hα_unit, one_mul]
          · congr 1; calc star (specC.β (spec.π i)) * (((sp.μ₂ ^ 2 : ℝ) : ℂ) * specC.β (spec.π i))
                = (specC.β (spec.π i) * star (specC.β (spec.π i))) * ((sp.μ₂ ^ 2 : ℝ) : ℂ) := by ring
              _ = ((sp.μ₂ ^ 2 : ℝ) : ℂ) := by rw [specC.hβ_unit, one_mul]
        calc specC.U_b * ((specC.α (spec.π i) • sp.P₁ + specC.β (spec.π i) • sp.P₂) *
              ((((sp.μ₁ ^ 2 : ℝ) : ℂ) • sp.P₁ + ((sp.μ₂ ^ 2 : ℝ) : ℂ) • sp.P₂) *
                ((star (specC.α (spec.π i)) • sp.P₁ + star (specC.β (spec.π i)) • sp.P₂) * specC.U_bᴴ)))
            = specC.U_b * (((specC.α (spec.π i) • sp.P₁ + specC.β (spec.π i) • sp.P₂) *
                (((sp.μ₁ ^ 2 : ℝ) : ℂ) • sp.P₁ + ((sp.μ₂ ^ 2 : ℝ) : ℂ) • sp.P₂) *
                (star (specC.α (spec.π i)) • sp.P₁ + star (specC.β (spec.π i)) • sp.P₂)) * specC.U_bᴴ) := by
                simp only [Matrix.mul_assoc]
          _ = specC.U_b * ((((sp.μ₁ ^ 2 : ℝ) : ℂ) • sp.P₁ + ((sp.μ₂ ^ 2 : ℝ) : ℂ) • sp.P₂) * specC.U_bᴴ) := by
                rw [hD_comm]
      -- Simplify `spec.V (π₀ i) * spec₀.V i * (spec.V i)ᴴ` using phase-uniformity of `b` on `Active H`!
      have hV_unif_form (i : M) (hi : Active H i) :
          let γb : ℂ := spec.β i₁ * star (spec.α i₁)
          let Ub' : QMat := spec.U_b * (sp.P₁ + γb • sp.P₂)
          spec.V i = spec.α i • Ub' := by
        dsimp only
        rw [spec.hV_active i hi, ← Matrix.mul_smul]
        congr 1
        have hγEq : spec.β i * star (spec.α i) = spec.β i₁ * star (spec.α i₁) := hUnifB i i₁ hi hi₁
        have hβEq : spec.β i = spec.α i * (spec.β i₁ * star (spec.α i₁)) := by
          calc spec.β i = (spec.α i * star (spec.α i)) * spec.β i := by rw [spec.hα_unit i, one_mul]
            _ = spec.α i * (spec.β i * star (spec.α i)) := by ring
            _ = spec.α i * (spec.β i₁ * star (spec.α i₁)) := by rw [hγEq]
        rw [hβEq, smul_add, smul_smul]
      set γb : ℂ := spec.β i₁ * star (spec.α i₁)
      set Ub' : QMat := spec.U_b * (sp.P₁ + γb • sp.P₂)
      have hγb_u : γb * star γb = 1 := by
        simp only [γb, star_mul', star_star]
        calc spec.β i₁ * star (spec.α i₁) * (star (spec.β i₁) * spec.α i₁)
            = (spec.α i₁ * star (spec.α i₁)) * (spec.β i₁ * star (spec.β i₁)) := by ring
          _ = 1 := by rw [spec.hα_unit i₁, spec.hβ_unit i₁, mul_one]
      have hUb'_unit : Ub'ᴴ * Ub' = 1 := by
        simp only [Ub', Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
          sp.hP₁_herm.eq, sp.hP₂_herm.eq, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc spec.U_bᴴ spec.U_b, spec.hUb_unit, Matrix.one_mul]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          sp.hP₁_sq, sp.hP₂_sq, sp.hP_orth, hP21, smul_zero, add_zero, zero_add,
          hγb_u, one_smul, sp.hP_sum]
      have hUb'_R : Ub' * Ub'ᴴ = 1 := mul_eq_one_comm.mp hUb'_unit
      have hUb0_R : spec₀.U_b * spec₀.U_bᴴ = 1 := mul_eq_one_comm.mp spec₀.hUb_unit
      have hConjEval (i : M) (hi : Active H i) :
          specC.V (spec.π i) * (σ * σ) * (specC.V (spec.π i))ᴴ =
            (Ub' * spec₀.U_b) *
              ((spec₀.α i • sp.P₁ + spec₀.β i • sp.P₂) * (Ub'ᴴ * (σ * σ) * Ub') *
               (star (spec₀.α i) • sp.P₁ + star (spec₀.β i) • sp.P₂)) *
            (Ub' * spec₀.U_b)ᴴ := by
        have hπ₀A : Active H (spec₀.π i) := by
          obtain ⟨j, hij⟩ := hi; exact ⟨spec₀.π j, (spec₀.hGraph i j).mpr hij⟩
        have hV1 : spec.V (spec₀.π i) = spec.α (spec₀.π i) • Ub' := hV_unif_form (spec₀.π i) hπ₀A
        have hV2 : spec.V i = spec.α i • Ub' := hV_unif_form i hi
        have hVC_s : specC.V (spec.π i) = (spec.α (spec₀.π i) * star (spec.α i)) •
            (Ub' * (spec₀.U_b * (spec₀.α i • sp.P₁ + spec₀.β i • sp.P₂)) * Ub'ᴴ) := by
          rw [hVC_eq i hi, hV1, hV2, spec₀.hV_active i hi, Matrix.conjTranspose_smul]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (star (spec.α i))]
        have hScal : star (spec.α (spec₀.π i) * star (spec.α i)) * (spec.α (spec₀.π i) * star (spec.α i)) = 1 := by
          simp only [star_mul', star_star]
          calc star (spec.α (spec₀.π i)) * spec.α i * (spec.α (spec₀.π i) * star (spec.α i))
              = (spec.α (spec₀.π i) * star (spec.α (spec₀.π i))) * (spec.α i * star (spec.α i)) := by ring
            _ = 1 := by rw [spec.hα_unit, spec.hα_unit, mul_one]
        rw [hVC_s, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
          hScal, one_smul]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_add,
          Matrix.conjTranspose_smul, sp.hP₁_herm.eq, sp.hP₂_herm.eq, Matrix.mul_assoc]
      have hEqMid :
          (spec₀.α i₁ • sp.P₁ + spec₀.β i₁ • sp.P₂) * (Ub'ᴴ * (σ * σ) * Ub') *
            (star (spec₀.α i₁) • sp.P₁ + star (spec₀.β i₁) • sp.P₂) =
          (spec₀.α i₂ • sp.P₁ + spec₀.β i₂ • sp.P₂) * (Ub'ᴴ * (σ * σ) * Ub') *
            (star (spec₀.α i₂) • sp.P₁ + star (spec₀.β i₂) • sp.P₂) := by
        have h1 := (hConstC i₁ hi₁).trans (hConstC i₂ hi₂).symm
        rw [hConjEval i₁ hi₁, hConjEval i₂ hi₂] at h1
        have hL : (Ub' * spec₀.U_b)ᴴ * (Ub' * spec₀.U_b) = 1 := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Ub'ᴴ Ub', hUb'_unit, Matrix.one_mul, spec₀.hUb_unit]
        have hL2 : ∀ X : QMat, (Ub' * spec₀.U_b)ᴴ * ((Ub' * spec₀.U_b) * X * (Ub' * spec₀.U_b)ᴴ) * (Ub' * spec₀.U_b) = X := by
          intro X
          calc _ = ((Ub' * spec₀.U_b)ᴴ * (Ub' * spec₀.U_b)) * X * ((Ub' * spec₀.U_b)ᴴ * (Ub' * spec₀.U_b)) := by
                simp only [Matrix.mul_assoc]
            _ = X := by rw [hL, Matrix.one_mul, Matrix.mul_one]
        have h3 := congrArg (fun Z : QMat => (Ub' * spec₀.U_b)ᴴ * Z * (Ub' * spec₀.U_b)) h1
        dsimp only at h3
        rw [hL2, hL2] at h3; exact h3
      have hSandC (i : M) :
          sp.P₁ * ((spec₀.α i • sp.P₁ + spec₀.β i • sp.P₂) * (Ub'ᴴ * (σ * σ) * Ub') *
            (star (spec₀.α i) • sp.P₁ + star (spec₀.β i) • sp.P₂)) * sp.P₂ =
          (spec₀.α i * star (spec₀.β i)) • (sp.P₁ * (Ub'ᴴ * (σ * σ) * Ub') * sp.P₂) := by
        have hL : sp.P₁ * (spec₀.α i • sp.P₁ + spec₀.β i • sp.P₂) = spec₀.α i • sp.P₁ := by
          rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, sp.hP₁_sq, sp.hP_orth, smul_zero, add_zero]
        have hR : (star (spec₀.α i) • sp.P₁ + star (spec₀.β i) • sp.P₂) * sp.P₂ = star (spec₀.β i) • sp.P₂ := by
          rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, sp.hP_orth, sp.hP₂_sq, smul_zero, zero_add]
        calc _ = (sp.P₁ * (spec₀.α i • sp.P₁ + spec₀.β i • sp.P₂)) * (Ub'ᴴ * (σ * σ) * Ub') *
              ((star (spec₀.α i) • sp.P₁ + star (spec₀.β i) • sp.P₂) * sp.P₂) := by simp only [Matrix.mul_assoc]
          _ = (spec₀.α i • sp.P₁) * (Ub'ᴴ * (σ * σ) * Ub') * (star (spec₀.β i) • sp.P₂) := by rw [hL, hR]
          _ = (spec₀.α i * star (spec₀.β i)) • (sp.P₁ * (Ub'ᴴ * (σ * σ) * Ub') * sp.P₂) := by
                simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (star (spec₀.β i))]
      have hOffEq' := congrArg (fun Z : QMat => sp.P₁ * Z * sp.P₂) hEqMid
      dsimp only at hOffEq'
      rw [hSandC i₁, hSandC i₂] at hOffEq'
      have hNeConj : spec₀.α i₁ * star (spec₀.β i₁) ≠ spec₀.α i₂ * star (spec₀.β i₂) := by
        intro hEq; apply hNeγ₀
        have h := congrArg star hEq
        simp only [star_mul', star_star] at h
        simpa only [mul_comm] using h
      have hOffUb' : sp.P₁ * (Ub'ᴴ * (σ * σ) * Ub') * sp.P₂ = 0 := by
        have hSub : (spec₀.α i₁ * star (spec₀.β i₁) - spec₀.α i₂ * star (spec₀.β i₂)) •
            (sp.P₁ * (Ub'ᴴ * (σ * σ) * Ub') * sp.P₂) = 0 := by
          rw [sub_smul, sub_eq_zero]; exact hOffEq'
        exact (smul_eq_zero.mp hSub).resolve_left (sub_ne_zero.mpr hNeConj)
      -- Translate `P₁ * (Ub'ᴴ σ² Ub') * P₂ = 0` to `P₁ * (U_bᴴ σ² U_b) * P₂ = 0` (just scaled by `γb ≠ 0`)!
      have hOffUb : sp.P₁ * (spec.U_bᴴ * (σ * σ) * spec.U_b) * sp.P₂ = 0 := by
        have hEq : sp.P₁ * (Ub'ᴴ * (σ * σ) * Ub') * sp.P₂ =
            γb • (sp.P₁ * (spec.U_bᴴ * (σ * σ) * spec.U_b) * sp.P₂) := by
          simp only [Ub', Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
            sp.hP₁_herm.eq, sp.hP₂_herm.eq]
          have hL : sp.P₁ * (sp.P₁ + star γb • sp.P₂) = sp.P₁ := by
            rw [Matrix.mul_add, Matrix.mul_smul, sp.hP₁_sq, sp.hP_orth, smul_zero, add_zero]
          have hR : (sp.P₁ + γb • sp.P₂) * sp.P₂ = γb • sp.P₂ := by
            rw [Matrix.add_mul, Matrix.smul_mul, sp.hP_orth, sp.hP₂_sq, zero_add]
          calc sp.P₁ * ((sp.P₁ + star γb • sp.P₂) * spec.U_bᴴ * (σ * σ) * (spec.U_b * (sp.P₁ + γb • sp.P₂))) * sp.P₂
              = (sp.P₁ * (sp.P₁ + star γb • sp.P₂)) * (spec.U_bᴴ * (σ * σ) * spec.U_b) * ((sp.P₁ + γb • sp.P₂) * sp.P₂) := by
                  simp only [Matrix.mul_assoc]
            _ = sp.P₁ * (spec.U_bᴴ * (σ * σ) * spec.U_b) * (γb • sp.P₂) := by rw [hL, hR]
            _ = γb • (sp.P₁ * (spec.U_bᴴ * (σ * σ) * spec.U_b) * sp.P₂) := by simp only [Matrix.mul_smul]
        rw [hEq] at hOffUb'
        exact (smul_eq_zero.mp hOffUb').resolve_left (left_ne_zero_of_mul_eq_one hγb_u)
      exact hPermOfOff0 spec.U_b spec.hUb_unit hOffUb
    · push_neg at hUnifB
      obtain ⟨j₁, j₂, hj₁, hj₂, hNeγB⟩ := hUnifB
      exact hNonUnifPerm b hb spec j₁ j₂ hj₁ hj₂ hNeγB

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16TiltedStruct
