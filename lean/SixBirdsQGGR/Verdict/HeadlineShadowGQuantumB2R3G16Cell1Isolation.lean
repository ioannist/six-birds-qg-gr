import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1Base
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1Core

/-!
# Algebraic Engine for Whole-Cell `G16_C1_TILTED_B_V2` Closure (Section 1 Dev Module)

Self-contained algebraic lemmas for both Branch 1 and Branch 2 of `G16Cell3_TiltedB`:
1. `embedB K R`: Site-A × Site-B block embedding + exact forward/reverse population & matter readouts.
2. `r3_g16_bloch_ker_Adiag`: Universal Bloch-sphere `ker(A_diag)` identity `‖M‖_F² = 2 * ‖M.det‖`
   valid on EVERY connected 4-vertex component `compSet c` (`H_c² = P_c`, both `K_{2,2}` and `K_4`).
3. `r3_g16_rank1_sum_frob_det_gap`: 10-line trig-free proof of `‖N‖_F² > 2 * ‖N.det‖` for
   `N = w₁ |u₁⟩⟨v₁| + w₂ |u₂⟩⟨v₂|` (`w₁ > w₂ > 0`, `u_k ⊥ v_k` unit vectors in `ℂ²`).
4. `r3_g16_rank1_vplus_vminus_bound`: For `u ∈ V_+` unit, `v ∈ V_+`, `w ∈ V_-` on a 4-vertex
   connected component with `u i * star (v i + w i) = 0` for all `i ∈ compSet c`, `‖v‖ ≤ ‖w‖`.
5. `r3_g16_slice_psd_offdiag_bound`: `‖sliceA_r3 ctx.ω.matrix sp.P₁ 1 0‖ ≤ sp.μ₂ / 2`.
6. `r3_g16_matching_lower_weight_a_isolation`: Exact `a`-isolation `aᴴ * Qproj U₁ * a = Qproj E₁`
   (or `Qproj E₂`) for any 2-vertex component `U₁ = {u, v} ⊆ U` with `d_u = (B₀) u u ≠ 0`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.G16Cell1Dev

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
open HeadlineShadowGQuantumB2R3G16TiltedStruct HeadlineShadowGQuantumB2R3G16ThreeCellPartition
open HeadlineShadowGQuantumB2R3G16Cell1Close

open private diag_comm_H_const_on_compSet inL_comm_H_eq_linear Hnorm_isHermitian Hnorm_diag_zero
  Hnorm_mul_proj_right proj_mul_Hnorm_left r3_g16_comp_eigenvector_support_ge_three
  r3_g16_tiltedB_slice_decomp r3_g16_matching_P0_P1_scalar_compression
  g16_matching_pullback_B0_eq_B1 from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1Base
open private EdgePair Matching g16_image_shape g16_mul_classD from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Stabilizer
open private largeWeight from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16MixedEqB
open private exists_two_neighbors_in_large_component compSet_map_edge_permutation from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close
open private coordinate_support_injective whole_siteA_transport component_projection_eq from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master
open private qubit_cases from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AllLargeClose
open private e1Vec e3Vec pauliVec_e3 herm_entry_ne_zero from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ActualBobOrbit
open private wproj_eq_localLiftA from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16W3OrbitClose
open private phasePermMat phasePermMat_unitary graphAdj_elim compressedEffect_of_localLiftA from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16UncondClose
open private tiltedB_P2_mul_P1 from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16TiltedStruct

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "PMat" => CMatrix Path Path
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation "WMat" => CMatrix (Whole M) (Whole M)
local notation:max "Qproj " S:arg => ((1 : QMat) ⊗ₖ mediatorSupportProj S)
local notation:max "Wproj " S:arg => ((1 : PMat) ⊗ₖ mediatorSupportProj S)

/-! ### Part 1: `embedB` Algebra & Compressed Readout Formulas -/

/-! ### Part 6: Exact `a`-Isolation for Lower-Weight 2-Vertex Components -/

/-- **Exact `a`-Isolation (`Theorem B2 Step 1`):**
If `a` is G16, `T = E₁ ∪ E₂` is a weight-`w` matching, `a * Qproj T * aᴴ = Qproj U` (`|U| = 4`),
`U₁ = {u, v} ⊆ U` is an `H`-closed 2-vertex component with `u ≠ v`, `H u v ≠ 0`, and
`d_u = (B₀) u u ≠ 0` (strictly lower weight `|c' H u v| < 1`), then
`aᴴ * Qproj U₁ * a = Qproj E₁ ∨ aᴴ * Qproj U₁ * a = Qproj E₂`! -/
lemma r3_g16_matching_lower_weight_a_isolation
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card) (r0 : M) (hr0 : r0 ∈ compSet H hH c)
    (a : Gate) (ha : localLiftA a ∈ ctx.G)
    (hA : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1)
    (x₁ y₁ x₂ y₂ : M)
    (hE1 : EdgePair H hH (largeWeight H hH c r0) x₁ y₁)
    (hE2 : EdgePair H hH (largeWeight H hH c r0) x₂ y₂)
    (hNeComp : compOf H hH x₁ ≠ compOf H hH x₂)
    (U : Finset M)
    (hPushU : a * Qproj (({x₁, y₁} : Finset M) ∪ {x₂, y₂}) * aᴴ = Qproj U)
    (u v : M) (huv : u ≠ v) (hHuv : H u v ≠ 0)
    (hU1_sub : ({u, v} : Finset M) ⊆ U)
    (hU1_closed : ∀ m ∈ ({u, v} : Finset M), ∀ n ∉ ({u, v} : Finset M), H m n = 0)
    (hd_ne : (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice aᴴ
      (by rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ ha)).1.DK e3Vec u ≠ 0) :
    aᴴ * Qproj ({u, v} : Finset M) * a = Qproj ({x₁, y₁} : Finset M) ∨
    aᴴ * Qproj ({u, v} : Finset M) * a = Qproj ({x₂, y₂} : Finset M) := by
  set E₁ : Finset M := {x₁, y₁}
  set E₂ : Finset M := {x₂, y₂}
  set T : Finset M := E₁ ∪ E₂
  set U₁ : Finset M := {u, v}
  have haL : aᴴ * a = 1 := localLiftA_unitary_left a (ctx.hG_unit _ ha).1
  have haR : a * aᴴ = 1 := localLiftA_unitary_right a (ctx.hG_unit _ ha).2
  have ha' : localLiftA aᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ ha
  have hA' : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice aᴴ ha').1 :=
    r3_g16_adj ctx hr H hH hDiag hNe hKern hSlice c hc a ha hA
  have hPullU : aᴴᴴ * Qproj T * aᴴ = Qproj U := by simpa only [Matrix.conjTranspose_conjTranspose] using hPushU
  have hB0_res := g16_matching_pullback_B0_eq_B1 ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0
    aᴴ ha' hA' x₁ y₁ x₂ y₂ hE1 hE2 U hPullU
  dsimp only at hB0_res
  simp only [Matrix.conjTranspose_conjTranspose] at hB0_res
  let F' := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice aᴴ ha').1
  let B₀ : CMatrix M M := (1 / 2 : ℂ) • (mediatorSupportProj U *
    (Matrix.diagonal (fun i => (F'.DK e3Vec i : ℂ)) + (F'.cK e3Vec : ℂ) • H) * mediatorSupportProj U)
  have hZ_B0 : a * (pauliZ ⊗ₖ mediatorSupportProj T) * aᴴ = (1 : QMat) ⊗ₖ B₀ := hB0_res.1
  have hB0_comm_U1 : B₀ * mediatorSupportProj U₁ = mediatorSupportProj U₁ * B₀ :=
    (hB0_res.2 U₁ hU1_sub hU1_closed).1
  -- Also `B₀` is Hermitian and `B₀ * B₀ = mediatorSupportProj U`!
  have hB0_sq : B₀ * B₀ = mediatorSupportProj U := by
    have hPT_sq : mediatorSupportProj T * mediatorSupportProj T = mediatorSupportProj T := by
      ext i j; simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ T <;> simp [hi]
      · simp [hij]
    have hZsq : (pauliZ : QMat) * pauliZ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
    have hSq : ((1 : QMat) ⊗ₖ B₀) * ((1 : QMat) ⊗ₖ B₀) = Qproj U := by
      calc ((1 : QMat) ⊗ₖ B₀) * ((1 : QMat) ⊗ₖ B₀)
          = (a * (pauliZ ⊗ₖ mediatorSupportProj T) * aᴴ) * (a * (pauliZ ⊗ₖ mediatorSupportProj T) * aᴴ) := by
              rw [hZ_B0]
        _ = a * ((pauliZ ⊗ₖ mediatorSupportProj T) * (pauliZ ⊗ₖ mediatorSupportProj T)) * aᴴ := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul]
        _ = a * Qproj T * aᴴ := by rw [← Matrix.mul_kronecker_mul, hZsq, hPT_sq]
        _ = Qproj U := hPushU
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul] at hSq
    ext i j
    have h := congrFun (congrFun hSq (0, i)) (0, j)
    simpa [Matrix.kroneckerMap_apply] using h
  -- Compute `B₀` on `U₁ = {u, v}`: `B₀ u u = d_u`, `B₀ v v = -d_u`, `B₀ u v = h ≠ 0`, `B₀ v u = star h`!
  have huU : u ∈ U := hU1_sub (by simp [U₁])
  have hvU : v ∈ U := hU1_sub (by simp [U₁])
  have hB0_out (m : M) (hm : m ∈ U₁) (n : M) (hn : n ∉ U₁) : B₀ m n = 0 ∧ B₀ n m = 0 := by
    have hHmn : H m n = 0 := hU1_closed m hm n hn
    have hHnm : H n m = 0 := by
      have h := congrFun (congrFun hH.eq n) m; rw [Matrix.conjTranspose_apply, hHmn, star_zero] at h; exact h.symm
    have hmn : m ≠ n := fun h => hn (h ▸ hm)
    have hEntry (x y : M) : B₀ x y = if x ∈ U ∧ y ∈ U then
        (1 / 2 : ℂ) * ((if x = y then (F'.DK e3Vec x : ℂ) else 0) + (F'.cK e3Vec : ℂ) * H x y) else 0 := by
      simp only [B₀, Matrix.smul_apply, smul_eq_mul]
      rw [Matrix.mul_apply, Finset.sum_eq_single y]
      · rw [Matrix.mul_apply, Finset.sum_eq_single x]
        · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.diagonal_apply,
            Matrix.smul_apply, smul_eq_mul]
          by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [hx, hy]
        · intro k _ hkx; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hkx)]
        · simp
      · intro k _ hky; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hky]
      · simp
    rw [hEntry m n, hEntry n m, hHmn, hHnm]
    simp [hmn, hmn.symm]
  have hB0_entry (x y : M) (hx : x ∈ U) (hy : y ∈ U) :
      B₀ x y = (1 / 2 : ℂ) * ((if x = y then (F'.DK e3Vec x : ℂ) else 0) + (F'.cK e3Vec : ℂ) * H x y) := by
    simp only [B₀, Matrix.smul_apply, smul_eq_mul]
    rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · rw [Matrix.mul_apply, Finset.sum_eq_single x]
      · simp [mediatorSupportProj, Matrix.diagonal_apply, hx, hy]
      · intro k _ hkx; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hkx)]
      · simp
    · intro k _ hky; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hky]
    · simp
  let d_u : ℝ := F'.DK e3Vec u / 2
  have hdu_ne : d_u ≠ 0 := div_ne_zero hd_ne two_ne_zero
  have hB0_uu : B₀ u u = (d_u : ℂ) := by
    rw [hB0_entry u u huU huU, if_pos rfl, hDiag u, mul_zero, add_zero]; simp only [d_u]; push_cast; ring
  have hcK'_ne : F'.cK e3Vec ≠ 0 := by
    have hSqW := r3_g16_cK_e3_sq_mul_largeWeight ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0 aᴴ ha' hA'
    dsimp only at hSqW
    intro hz; simp only [F'] at hz; rw [hz] at hSqW; norm_num at hSqW
  have hB0_uv_ne : B₀ u v ≠ 0 := by
    rw [hB0_entry u v huU hvU, if_neg huv, zero_add]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (Complex.ofReal_ne_zero.mpr hcK'_ne) hHuv)
  have hB0_vv : B₀ v v = -(d_u : ℂ) := by
    have hSq_uv := congrFun (congrFun hB0_sq u) v
    rw [Matrix.mul_apply, mediatorSupportProj, Matrix.diagonal_apply_ne _ huv] at hSq_uv
    rw [← Finset.sum_subset (Finset.subset_univ U₁)] at hSq_uv
    · rw [Finset.sum_pair huv, hB0_uu] at hSq_uv
      have hFac : ((d_u : ℂ) + B₀ v v) * B₀ u v = 0 := by linear_combination hSq_uv
      have hSum0 := (mul_eq_zero.mp hFac).resolve_right hB0_uv_ne
      linear_combination hSum0
    · intro k _ hk; rw [(hB0_out u (by simp [U₁]) k hk).1, zero_mul]
  -- Define `R := aᴴ * Qproj U₁ * a`! Show `R` commutes with `pauliZ ⊗ P_T` AND `1_A ⊗ Hnorm H c' T`!
  set R : Gate := aᴴ * Qproj U₁ * a
  have hR_comm_Z : R * (pauliZ ⊗ₖ mediatorSupportProj T) = (pauliZ ⊗ₖ mediatorSupportProj T) * R := by
    have hA1 (Y : Gate) : aᴴ * (a * Y) = Y := by rw [← Matrix.mul_assoc, haL, Matrix.one_mul]
    calc R * (pauliZ ⊗ₖ mediatorSupportProj T)
        = aᴴ * (Qproj U₁ * (a * (pauliZ ⊗ₖ mediatorSupportProj T) * aᴴ)) * a := by
            simp only [R, Matrix.mul_assoc, haL, Matrix.mul_one]
      _ = aᴴ * (Qproj U₁ * ((1 : QMat) ⊗ₖ B₀)) * a := by rw [hZ_B0]
      _ = aᴴ * (((1 : QMat) ⊗ₖ B₀) * Qproj U₁) * a := by
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hB0_comm_U1]
      _ = (pauliZ ⊗ₖ mediatorSupportProj T) * R := by
            rw [← hZ_B0]; simp only [R, Matrix.mul_assoc, hA1]
  -- Extract the diagonal blocks `P₀₁, P₁₁` of `R` (and show `R` is supported on `T` and block-diagonal in `A`)!
  have hR_supp : Qproj T * R * Qproj T = R := by
    have hU1_U : Qproj U * Qproj U₁ = Qproj U₁ ∧ Qproj U₁ * Qproj U = Qproj U₁ := by
      have h1 : mediatorSupportProj U * mediatorSupportProj U₁ = mediatorSupportProj U₁ := by
        ext i j; simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; by_cases hi : i ∈ U₁
          · simp [hi, hU1_sub hi]
          · simp [hi]
        · simp [hij]
      have h2 : mediatorSupportProj U₁ * mediatorSupportProj U = mediatorSupportProj U₁ := by
        ext i j; simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; by_cases hi : i ∈ U₁
          · simp [hi, hU1_sub hi]
          · simp [hi]
        · simp [hij]
      exact ⟨by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, h1],
             by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, h2]⟩
    have hQT_eq : Qproj T = aᴴ * Qproj U * a := by
      rw [← hPushU]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul, Matrix.mul_one]
    calc Qproj T * R * Qproj T
        = aᴴ * (Qproj U * Qproj U₁ * Qproj U) * a := by
            rw [hQT_eq]; simp only [R, Matrix.mul_assoc, ← Matrix.mul_assoc a aᴴ, haR, Matrix.one_mul]
      _ = R := by rw [hU1_U.1, hU1_U.2]
  -- Let `P₀₁ i j := R (0, i) (0, j)`, `P₁₁ i j := R (1, i) (1, j)`.
  let P₀₁ : CMatrix M M := fun i j => R (0, i) (0, j)
  let P₁₁ : CMatrix M M := fun i j => R (1, i) (1, j)
  have hR_entry_supp (r s : Qubit) (i j : M) (hij : ¬ (i ∈ T ∧ j ∈ T)) : R (r, i) (s, j) = 0 := by
    have h := congrFun (congrFun hR_supp (r, i)) (s, j)
    have hL : (Qproj T * R * Qproj T) (r, i) (s, j) = if i ∈ T ∧ j ∈ T then R (r, i) (s, j) else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single j]
        · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
          · rw [Finset.sum_eq_single i]
            · simp only [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
              by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi, hj]
            · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
            · simp
          · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
          · simp
        · intro k _ hkj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkj]
        · simp
      · intro q _ hqs; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqs])
      · simp
    rw [hL, if_neg hij] at h; exact h.symm
  have hR_off (r s : Qubit) (hrs : r ≠ s) (i j : M) : R (r, i) (s, j) = 0 := by
    by_cases hij : i ∈ T ∧ j ∈ T
    · have h := congrFun (congrFun hR_comm_Z (r, i)) (s, j)
      have hL : (R * (pauliZ ⊗ₖ mediatorSupportProj T)) (r, i) (s, j) = R (r, i) (s, j) * pauliZ s s := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single j]
          · simp [mediatorSupportProj, hij.2, Matrix.kroneckerMap_apply]
          · intro k _ hkj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkj]
          · simp
        · intro q _ hqs; exact Finset.sum_eq_zero (fun k _ => by
            have hZ0 : pauliZ q s = 0 := by
              rcases qubit_cases q with rfl | rfl <;> rcases qubit_cases s with rfl | rfl <;>
                first | exact absurd rfl hqs | simp [pauliZ]
            simp [Matrix.kroneckerMap_apply, hZ0])
        · simp
      have hR' : ((pauliZ ⊗ₖ mediatorSupportProj T) * R) (r, i) (s, j) = pauliZ r r * R (r, i) (s, j) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single i]
          · simp [mediatorSupportProj, hij.1, Matrix.kroneckerMap_apply]
          · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
          · simp
        · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by
            have hZ0 : pauliZ r q = 0 := by
              rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases q with rfl | rfl <;>
                first | exact absurd rfl hqr | simp [pauliZ]
            simp [Matrix.kroneckerMap_apply, hZ0])
        · simp
      rw [hL, hR'] at h
      rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl
      · exact absurd rfl hrs
      · simp only [pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h; linear_combination -h / 2
      · simp only [pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h; linear_combination h / 2
      · exact absurd rfl hrs
    · exact hR_entry_supp r s i j hij
  -- Compute `2 * D_u(a)` and `2 * D_v(a)` via `aᴴ * (1_A ⊗ E_{u,u}) * a`!
  -- Actually even cleaner: express `E_{u,u} - E_{v,v}`? Wait:
  -- On `U₁`, `B₀ * P_{U₁} = d_u • (E_{u,u} - E_{v,v}) + B₀ u v • E_{u,v} + B₀ v u • E_{v,u}`!
  -- NO! Look at `aᴴ * (1_A ⊗ (E_{u,u} - E_{v,v})) * a`? Wait:
  -- Directly compute `((1 : QMat) ⊗ₖ B₀) * (1_A ⊗ E_{u,u}) + (1_A ⊗ E_{u,u}) * (1_A ⊗ B₀)`!
  -- Look at the diagonal blocks of `aᴴ * (1_A ⊗ E_{u,u}) * a`!
  -- Better: `B₀ * P_{U₁} = Q₊ - Q₋` where `Q₊ := (P_{U₁} + B₀ * P_{U₁}) / 2` and `Q₋ := (P_{U₁} - B₀ * P_{U₁}) / 2`!
  -- Look at `Q₊` and `Q₋`:
  --   `aᴴ * (1_A ⊗ Q₊) * a = |0⟩⟨0| ⊗ P₀₁`  and  `aᴴ * (1_A ⊗ Q₋) * a = |1⟩⟨1| ⊗ P₁₁`!!
  --   AND `Q₊ * E_{u,u} * Q₊ = Q₊ u u • Q₊ = ((1 + d_u)/2) • Q₊` (since `Q₊` is rank 1 on `U₁`!!)!
  --   AND `Q₋ * E_{u,u} * Q₋ = ((1 - d_u)/2) • Q₋`!
  --   AND `Q₊ * E_{u,u} * Q₋` pulls back to the `(0, 1)` block of `aᴴ (1_A ⊗ E_{u,u}) a`, which DROPS OUT of `D_u(a)`!
  --   WAIT A SECOND!! CHECK THAT!!
  --   `E_{u,u} = (Q₊ + Q₋) * E_{u,u} * (Q₊ + Q₋) = Q₊ E_{u,u} Q₊ + Q₋ E_{u,u} Q₋ + Q₊ E_{u,u} Q₋ + Q₋ E_{u,u} Q₊`!
  --   AND `Q₊ E_{u,u} Q₊ = ((1 + d_u)/2) • Q₊`, `Q₋ E_{u,u} Q₋ = ((1 - d_u)/2) • Q₋`!!
  let Qp : CMatrix M M := (1 / 2 : ℂ) • (mediatorSupportProj U₁ + B₀ * mediatorSupportProj U₁)
  let Qm : CMatrix M M := (1 / 2 : ℂ) • (mediatorSupportProj U₁ - B₀ * mediatorSupportProj U₁)
  have hQ_sum : Qp + Qm = mediatorSupportProj U₁ := by
    ext i j; simp only [Qp, Qm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hPull_Qp : aᴴ * ((1 : QMat) ⊗ₖ Qp) * a = Matrix.diagonal ![1, 0] ⊗ₖ P₀₁ := by
    have h1 : aᴴ * ((1 : QMat) ⊗ₖ (B₀ * mediatorSupportProj U₁)) * a = (pauliZ ⊗ₖ mediatorSupportProj T) * R := by
      have hA1 (Y : Gate) : aᴴ * (a * Y) = Y := by rw [← Matrix.mul_assoc, haL, Matrix.one_mul]
      calc aᴴ * ((1 : QMat) ⊗ₖ (B₀ * mediatorSupportProj U₁)) * a
          = aᴴ * (((1 : QMat) ⊗ₖ B₀) * Qproj U₁) * a := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
        _ = aᴴ * ((a * (pauliZ ⊗ₖ mediatorSupportProj T) * aᴴ) * Qproj U₁) * a := by rw [← hZ_B0]
        _ = (pauliZ ⊗ₖ mediatorSupportProj T) * R := by simp only [R, Matrix.mul_assoc, hA1]
    have h2 : aᴴ * ((1 : QMat) ⊗ₖ Qp) * a = (1 / 2 : ℂ) • (R + (pauliZ ⊗ₖ mediatorSupportProj T) * R) := by
      rw [show ((1 : QMat) ⊗ₖ Qp) = (1 / 2 : ℂ) • (Qproj U₁ + ((1 : QMat) ⊗ₖ (B₀ * mediatorSupportProj U₁))) by
        ext ⟨r, i⟩ ⟨s, j⟩; simp [Qp, Matrix.kroneckerMap_apply]; ring]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, h1, R]
    rw [h2]; ext ⟨r, i⟩ ⟨s, j⟩
    have hZR : ((pauliZ ⊗ₖ mediatorSupportProj T) * R) (r, i) (s, j) =
        pauliZ r r * R (r, i) (s, j) := by
      by_cases hi : i ∈ T
      · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single i]
          · simp [mediatorSupportProj, hi, Matrix.kroneckerMap_apply]
          · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
          · simp
        · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by
            have hZ0 : pauliZ r q = 0 := by
              rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases q with rfl | rfl <;>
                first | exact absurd rfl hqr | simp [pauliZ]
            simp [Matrix.kroneckerMap_apply, hZ0])
        · simp
      · rw [hR_entry_supp r s i j (fun h => hi h.1), mul_zero]
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single i]
          · simp [mediatorSupportProj, hi, Matrix.kroneckerMap_apply]
          · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
          · simp
        · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by
            have hZ0 : pauliZ r q = 0 := by
              rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases q with rfl | rfl <;>
                first | exact absurd rfl hqr | simp [pauliZ]
            simp [Matrix.kroneckerMap_apply, hZ0])
        · simp
    simp only [Matrix.smul_apply, Matrix.add_apply, hZR, smul_eq_mul, Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
    rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl
    · simp only [pauliZ, Matrix.of_apply, Matrix.cons_val_zero, if_true, one_mul, P₀₁]; ring
    · simp only [hR_off 0 1 (by decide) i j, mul_zero, add_zero, show (0 : Qubit) ≠ 1 by decide, if_false, zero_mul]
    · simp only [hR_off 1 0 (by decide) i j, mul_zero, add_zero, show (1 : Qubit) ≠ 0 by decide, if_false, zero_mul]
    · simp [pauliZ, P₀₁]
  have hPull_Qm : aᴴ * ((1 : QMat) ⊗ₖ Qm) * a = Matrix.diagonal ![0, 1] ⊗ₖ P₁₁ := by
    have hAdd : aᴴ * ((1 : QMat) ⊗ₖ Qp) * a + aᴴ * ((1 : QMat) ⊗ₖ Qm) * a = R := by
      rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.kronecker_add, hQ_sum]
    ext ⟨r, i⟩ ⟨s, j⟩
    have h := congrFun (congrFun hAdd (r, i)) (s, j)
    rw [Matrix.add_apply, hPull_Qp] at h
    rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl
    · simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, if_true, Matrix.cons_val_zero, one_mul, zero_mul, P₀₁] at h ⊢
      linear_combination h
    · simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, show (0 : Qubit) ≠ 1 by decide, if_false, zero_mul, zero_add, hR_off 0 1 (by decide)] at h ⊢
      exact h
    · simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, show (1 : Qubit) ≠ 0 by decide, if_false, zero_mul, zero_add, hR_off 1 0 (by decide)] at h ⊢
      exact h
    · simp [Matrix.kroneckerMap_apply, P₁₁] at h ⊢
      exact h
  -- Rank-1 sandwich on `U₁ = {u, v}`: `Qp * E_{u,u} * Qp = ((1 + d_u)/2) • Qp` and `Qm * E_{u,u} * Qm = ((1 - d_u)/2) • Qm`!
  have hQ_sand (s_sign : ℂ) (hs : s_sign = 1 ∨ s_sign = -1) :
      let Q : CMatrix M M := (1 / 2 : ℂ) • (mediatorSupportProj U₁ + s_sign • (B₀ * mediatorSupportProj U₁))
      Q * Matrix.single u u (1 : ℂ) * Q = ((1 + s_sign * (d_u : ℂ)) / 2) • Q ∧
      Q * Matrix.single v v (1 : ℂ) * Q = ((1 - s_sign * (d_u : ℂ)) / 2) • Q := by
    dsimp only
    set Q : CMatrix M M := (1 / 2 : ℂ) • (mediatorSupportProj U₁ + s_sign • (B₀ * mediatorSupportProj U₁))
    have hQ_supp (x y : M) (hxy : ¬ (x ∈ U₁ ∧ y ∈ U₁)) : Q x y = 0 := by
      simp only [Q, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      have h1 : mediatorSupportProj U₁ x y = 0 := by
        simp only [mediatorSupportProj, Matrix.diagonal_apply]
        by_cases h : x = y
        · subst h; simp [show x ∉ U₁ from fun hx => hxy ⟨hx, hx⟩]
        · simp [h]
      have h2 : (B₀ * mediatorSupportProj U₁) x y = 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single y]
        · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq]
          by_cases hy : y ∈ U₁
          · simp only [hy, if_true, mul_one]; exact (hB0_out y hy x (fun hx => hxy ⟨hx, hy⟩)).2
          · simp [hy]
        · intro k _ hky; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hky]
        · simp
      rw [h1, h2]; ring
    have hQ_uu : Q u u = (1 + s_sign * (d_u : ℂ)) / 2 := by
      have hBu : (B₀ * mediatorSupportProj U₁) u u = (d_u : ℂ) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single u]
        · simp [mediatorSupportProj, show u ∈ U₁ by simp [U₁], hB0_uu]
        · intro k _ hku; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hku]
        · simp
      simp only [Q, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hBu]
      simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, show u ∈ U₁ by simp [U₁], if_true]; ring
    have hQ_vv : Q v v = (1 - s_sign * (d_u : ℂ)) / 2 := by
      have hBv : (B₀ * mediatorSupportProj U₁) v v = -(d_u : ℂ) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single v]
        · simp [mediatorSupportProj, show v ∈ U₁ by simp [U₁], hB0_vv]
        · intro k _ hkv; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hkv]
        · simp
      simp only [Q, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hBv]
      simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, show v ∈ U₁ by simp [U₁], if_true]; ring
    have hQ_uv : Q u v = s_sign * B₀ u v / 2 := by
      have hBuv : (B₀ * mediatorSupportProj U₁) u v = B₀ u v := by
        rw [Matrix.mul_apply, Finset.sum_eq_single v]
        · simp [mediatorSupportProj, show v ∈ U₁ by simp [U₁]]
        · intro k _ hkv; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hkv]
        · simp
      simp only [Q, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hBuv]
      simp only [mediatorSupportProj, Matrix.diagonal_apply_ne _ huv, zero_add]; ring
    have hQ_vu : Q v u = s_sign * B₀ v u / 2 := by
      have hBvu : (B₀ * mediatorSupportProj U₁) v u = B₀ v u := by
        rw [Matrix.mul_apply, Finset.sum_eq_single u]
        · simp [mediatorSupportProj, show u ∈ U₁ by simp [U₁]]
        · intro k _ hku; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hku]
        · simp
      simp only [Q, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hBvu]
      simp only [mediatorSupportProj, Matrix.diagonal_apply_ne _ huv.symm, zero_add]; ring
    have hDet0 : Q u u * Q v v - Q u v * Q v u = 0 := by
      have hSq_uu := congrFun (congrFun hB0_sq u) u
      rw [Matrix.mul_apply, mediatorSupportProj, Matrix.diagonal_apply_eq, if_pos huU] at hSq_uu
      rw [← Finset.sum_subset (Finset.subset_univ U₁)] at hSq_uu
      · rw [Finset.sum_pair huv, hB0_uu] at hSq_uu
        have hs2 : s_sign ^ 2 = 1 := by rcases hs with rfl | rfl <;> ring
        rw [hQ_uu, hQ_vv, hQ_uv, hQ_vu]
        linear_combination -(1 / 4 : ℂ) * hSq_uu - ((d_u : ℂ) ^ 2 + B₀ u v * B₀ v u) / 4 * hs2
      · intro k _ hk; rw [(hB0_out u (by simp [U₁]) k hk).1, zero_mul]
    have hEntry (w : M) (x y : M) : (Q * Matrix.single w w (1 : ℂ) * Q) x y = Q x w * Q w y := by
      rw [Matrix.mul_apply, Finset.sum_eq_single w]
      · rw [Matrix.mul_apply, Finset.sum_eq_single w]
        · simp
        · intro k _ hkw; simp [Ne.symm hkw]
        · simp
      · intro k _ hkw
        rw [Matrix.mul_apply, Finset.sum_eq_zero (fun m _ => by simp [Ne.symm hkw]), zero_mul]
      · simp
    refine ⟨?_, ?_⟩
    · ext x y
      rw [hEntry u x y, Matrix.smul_apply, smul_eq_mul, ← hQ_uu]
      by_cases hx : x ∈ U₁
      · by_cases hy : y ∈ U₁
        · have hx' : x = u ∨ x = v := by simpa [U₁] using hx
          have hy' : y = u ∨ y = v := by simpa [U₁] using hy
          rcases hx' with hx1 | hx1 <;> rcases hy' with hy1 | hy1 <;> rw [hx1, hy1] <;>
            (first | ring1 | linear_combination -hDet0)
        · rw [hQ_supp u y (fun h => hy h.2), hQ_supp x y (fun h => hy h.2), mul_zero, mul_zero]
      · rw [hQ_supp x u (fun h => hx h.1), hQ_supp x y (fun h => hx h.1), zero_mul, mul_zero]
    · ext x y
      rw [hEntry v x y, Matrix.smul_apply, smul_eq_mul, ← hQ_vv]
      by_cases hx : x ∈ U₁
      · by_cases hy : y ∈ U₁
        · have hx' : x = u ∨ x = v := by simpa [U₁] using hx
          have hy' : y = u ∨ y = v := by simpa [U₁] using hy
          rcases hx' with hx1 | hx1 <;> rcases hy' with hy1 | hy1 <;> rw [hx1, hy1] <;>
            (first | ring1 | linear_combination -hDet0)
        · rw [hQ_supp v y (fun h => hy h.2), hQ_supp x y (fun h => hy h.2), mul_zero, mul_zero]
      · rw [hQ_supp x v (fun h => hx h.1), hQ_supp x y (fun h => hx h.1), zero_mul, mul_zero]
  have hQp_sand := hQ_sand 1 (Or.inl rfl)
  have hQm_sand := hQ_sand (-1) (Or.inr rfl)
  -- Check `compressedEffect ctx.ω.matrix (localLiftA a) u` = `((1+d_u)/4) • P₀₁ + ((1-d_u)/4) • P₁₁`!
  have hRedA : reducedA_r3 ctx.ω.matrix = (1 / 2 : ℂ) • (1 : QMat) :=
    (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc a ha hA).2.1
  have hEffLiftA (w : M) (i j : M) :
      compressedEffect ctx.ω.matrix (localLiftA a) w i j =
        (1 / 2 : ℂ) * ((aᴴ * ((1 : QMat) ⊗ₖ Matrix.single w w (1 : ℂ)) * a) (0, i) (0, j) +
          (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single w w (1 : ℂ)) * a) (1, i) (1, j)) := by
    apply compressedEffect_of_localLiftA ctx (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single w w (1 : ℂ)) * a) (localLiftA a) w hRedA
    have hMid : ((1 : PMat) ⊗ₖ Matrix.single w w (1 : ℂ)) =
        localLiftA ((1 : QMat) ⊗ₖ Matrix.single w w (1 : ℂ)) := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases ha12 : a1 = a2 <;> by_cases hb12 : b1 = b2 <;> simp [ha12, hb12]
    rw [hMid, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      ← HeadlineShadowGQFTExclusion.localLiftA_mul, ← HeadlineShadowGQFTExclusion.localLiftA_mul]
  -- Compute diagonal blocks `(0,0)` and `(1,1)` of `aᴴ (1_A ⊗ E_{w,w}) a` (`w ∈ {u, v}`)!
  have hEff_uv :
      compressedEffect ctx.ω.matrix (localLiftA a) u =
        (((1 + d_u) / 4 : ℝ) : ℂ) • P₀₁ + (((1 - d_u) / 4 : ℝ) : ℂ) • P₁₁ ∧
      compressedEffect ctx.ω.matrix (localLiftA a) v =
        (((1 - d_u) / 4 : ℝ) : ℂ) • P₀₁ + (((1 + d_u) / 4 : ℝ) : ℂ) • P₁₁ := by
    have hDiagBlk (w : M) (hw : w ∈ U₁) (c_p c_m : ℂ)
        (hSp : Qp * Matrix.single w w (1 : ℂ) * Qp = c_p • Qp)
        (hSm : Qm * Matrix.single w w (1 : ℂ) * Qm = c_m • Qm) :
        compressedEffect ctx.ω.matrix (localLiftA a) w = (c_p / 2) • P₀₁ + (c_m / 2) • P₁₁ := by
      have hSw : mediatorSupportProj U₁ * Matrix.single w w (1 : ℂ) * mediatorSupportProj U₁ =
          Matrix.single w w (1 : ℂ) := by
        ext x y; rw [Matrix.mul_apply, Finset.sum_eq_single y]
        · rw [Matrix.mul_apply, Finset.sum_eq_single x]
          · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, Matrix.single_apply]
            by_cases hwx : w = x
            · subst hwx; by_cases hwy : w = y
              · subst hwy; simp [hw]
              · simp [hwy]
            · simp [hwx]
          · intro k _ hkx; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hkx)]
          · simp
        · intro k _ hky; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hky]
        · simp
      have hSplit : Matrix.single w w (1 : ℂ) =
          c_p • Qp + c_m • Qm + Qp * Matrix.single w w (1 : ℂ) * Qm + Qm * Matrix.single w w (1 : ℂ) * Qp := by
        calc Matrix.single w w (1 : ℂ)
            = (Qp + Qm) * Matrix.single w w (1 : ℂ) * (Qp + Qm) := by rw [hQ_sum, hSw]
          _ = Qp * Matrix.single w w (1 : ℂ) * Qp + Qm * Matrix.single w w (1 : ℂ) * Qm +
              Qp * Matrix.single w w (1 : ℂ) * Qm + Qm * Matrix.single w w (1 : ℂ) * Qp := by
                simp only [Matrix.add_mul, Matrix.mul_add]; abel
          _ = c_p • Qp + c_m • Qm + Qp * Matrix.single w w (1 : ℂ) * Qm + Qm * Matrix.single w w (1 : ℂ) * Qp := by
                rw [hSp, hSm]
      have hCross0 (r : Qubit) (i j : M) :
          (aᴴ * ((1 : QMat) ⊗ₖ (Qp * Matrix.single w w (1 : ℂ) * Qm)) * a) (r, i) (r, j) = 0 ∧
          (aᴴ * ((1 : QMat) ⊗ₖ (Qm * Matrix.single w w (1 : ℂ) * Qp)) * a) (r, i) (r, j) = 0 := by
        have hA1 (Y : Gate) : aᴴ * (a * Y) = Y := by rw [← Matrix.mul_assoc, haL, Matrix.one_mul]
        have h1 : aᴴ * ((1 : QMat) ⊗ₖ (Qp * Matrix.single w w (1 : ℂ) * Qm)) * a =
            (Matrix.diagonal ![1, 0] ⊗ₖ P₀₁) * (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single w w (1 : ℂ)) * a) *
              (Matrix.diagonal ![0, 1] ⊗ₖ P₁₁) := by
          rw [← hPull_Qp, ← hPull_Qm]
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc a aᴴ, haR, Matrix.one_mul]
          rw [← Matrix.mul_assoc ((1 : QMat) ⊗ₖ Qp), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
            ← Matrix.mul_assoc ((1 : QMat) ⊗ₖ (Qp * Matrix.single w w (1 : ℂ))),
            ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
        have h2 : aᴴ * ((1 : QMat) ⊗ₖ (Qm * Matrix.single w w (1 : ℂ) * Qp)) * a =
            (Matrix.diagonal ![0, 1] ⊗ₖ P₁₁) * (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single w w (1 : ℂ)) * a) *
              (Matrix.diagonal ![1, 0] ⊗ₖ P₀₁) := by
          rw [← hPull_Qp, ← hPull_Qm]
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc a aᴴ, haR, Matrix.one_mul]
          rw [← Matrix.mul_assoc ((1 : QMat) ⊗ₖ Qm), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
            ← Matrix.mul_assoc ((1 : QMat) ⊗ₖ (Qm * Matrix.single w w (1 : ℂ))),
            ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
        constructor
        · rw [h1, Matrix.mul_apply, Fintype.sum_prod_type]
          apply Finset.sum_eq_zero; intro q _; apply Finset.sum_eq_zero; intro m _
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          rcases qubit_cases r with rfl | rfl
          · rcases qubit_cases q with rfl | rfl <;> simp [Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
          · simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
            have hL0 : ∑ a_1 : Qubit, ∑ b : M,
                (if 1 = a_1 then (![1, 0] : Qubit → ℂ) 1 else 0) * P₀₁ i b *
                  (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single w w (1 : ℂ)) * a) (a_1, b) (q, m) = 0 := by
              apply Finset.sum_eq_zero; intro a1 _; apply Finset.sum_eq_zero; intro b _
              simp
            rw [hL0, zero_mul]
        · rw [h2, Matrix.mul_apply, Fintype.sum_prod_type]
          apply Finset.sum_eq_zero; intro q _; apply Finset.sum_eq_zero; intro m _
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          rcases qubit_cases r with rfl | rfl
          · simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
            have hL0 : ∑ a_1 : Qubit, ∑ b : M,
                (if 0 = a_1 then (![0, 1] : Qubit → ℂ) 0 else 0) * P₁₁ i b *
                  (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single w w (1 : ℂ)) * a) (a_1, b) (q, m) = 0 := by
              apply Finset.sum_eq_zero; intro a1 _; apply Finset.sum_eq_zero; intro b _
              simp
            rw [hL0, zero_mul]
          · rcases qubit_cases q with rfl | rfl <;> simp [Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
      ext i j
      rw [hEffLiftA w i j, hSplit]
      have hExpand : aᴴ * ((1 : QMat) ⊗ₖ (c_p • Qp + c_m • Qm +
            Qp * Matrix.single w w (1 : ℂ) * Qm + Qm * Matrix.single w w (1 : ℂ) * Qp)) * a =
          c_p • (Matrix.diagonal ![1, 0] ⊗ₖ P₀₁) + c_m • (Matrix.diagonal ![0, 1] ⊗ₖ P₁₁) +
          aᴴ * ((1 : QMat) ⊗ₖ (Qp * Matrix.single w w (1 : ℂ) * Qm)) * a +
          aᴴ * ((1 : QMat) ⊗ₖ (Qm * Matrix.single w w (1 : ℂ) * Qp)) * a := by
        simp only [Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul, Matrix.smul_mul, hPull_Qp, hPull_Qm]
      rw [hExpand]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, (hCross0 0 i j).1, (hCross0 0 i j).2,
        (hCross0 1 i j).1, (hCross0 1 i j).2, add_zero, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
        if_true, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, mul_zero]
      ring
    refine ⟨?_, ?_⟩
    · have h1 := hDiagBlk u (by simp [U₁]) ((1 + (d_u : ℂ)) / 2) ((1 - (d_u : ℂ)) / 2)
        (by simpa [Qp] using hQp_sand.1) (by simpa [Qm, sub_eq_add_neg] using hQm_sand.1)
      rw [h1]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    · have h2 := hDiagBlk v (by simp [U₁]) ((1 - (d_u : ℂ)) / 2) ((1 + (d_u : ℂ)) / 2)
        (by simpa [Qp] using hQp_sand.2) (by simpa [Qm, sub_eq_add_neg] using hQm_sand.2)
      rw [h2]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  -- BOTH `D_u(a)` and `D_v(a)` are purely diagonal because `a` maps `T` to `U` and `compSet c` is disjoint from `T`!
  have hT_disj_c : Disjoint T (compSet H hH c) := by
    rw [Finset.disjoint_left]
    intro m hmT hmC
    have hmc : compOf H hH m = c := (Finset.mem_filter.mp hmC).2
    have hCard2 : (compSet H hH (compOf H hH m)).card = 2 := by
      rcases Finset.mem_union.mp hmT with hm1 | hm2
      · have hEq : compOf H hH m = compOf H hH x₁ := by
          have : m ∈ compSet H hH (compOf H hH x₁) := by rw [hE1.2.1]; exact hm1
          exact (Finset.mem_filter.mp this).2
        rw [hEq, hE1.2.1, Finset.card_pair (fun h => hE1.1 (by rw [h]; exact hDiag y₁))]
      · have hEq : compOf H hH m = compOf H hH x₂ := by
          have : m ∈ compSet H hH (compOf H hH x₂) := by rw [hE2.2.1]; exact hm2
          exact (Finset.mem_filter.mp this).2
        rw [hEq, hE2.2.1, Finset.card_pair (fun h => hE2.1 (by rw [h]; exact hDiag y₂))]
    rw [hmc] at hCard2; omega
  have hEdgeInC : ∃ p q : M, p ∈ compSet H hH c ∧ q ∈ compSet H hH c ∧ p ≠ q ∧ H p q ≠ 0 := by
    obtain ⟨p, hp, q, _, hpq, _, _, hHpq, _⟩ := exists_two_neighbors_in_large_component H hH c hc
    have hq : q ∈ compSet H hH c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((compOf_eq_iff H hH p q).mpr (Relation.ReflTransGen.single ⟨hpq, hHpq⟩)).symm.trans (Finset.mem_filter.mp hp).2⟩
    exact ⟨p, q, hp, hq, hpq, hHpq⟩
  have hDiag_eff (w : M) (hw : w ∈ U₁) :
      ∀ i j, i ≠ j → compressedEffect ctx.ω.matrix (localLiftA a) w i j = 0 := by
    have hInL : InStrictB2L H (compressedEffect ctx.ω.matrix (localLiftA a) w) := by
      apply mem_L_complex_of_ann_kern H hDiag hNe
      intro X hXd hTrH
      exact (ctx.hAnn (localLiftA a) ha X ((hKern X).mpr ⟨hXd, hTrH⟩)).2 w
    obtain ⟨diagF, lam, hF⟩ := hInL
    obtain ⟨p, q, hp, hq, hpq, hHpq⟩ := hEdgeInC
    have hpNotT : p ∉ T := Finset.disjoint_right.mp hT_disj_c hp
    have hZeroPQ : compressedEffect ctx.ω.matrix (localLiftA a) w p q = 0 := by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · rw [hEff_uv.1]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, P₀₁, P₁₁,
          hR_entry_supp 0 0 p q (fun h => hpNotT h.1), hR_entry_supp 1 1 p q (fun h => hpNotT h.1),
          mul_zero, add_zero]
      · rw [Finset.mem_singleton.mp hw', hEff_uv.2]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, P₀₁, P₁₁,
          hR_entry_supp 0 0 p q (fun h => hpNotT h.1), hR_entry_supp 1 1 p q (fun h => hpNotT h.1),
          mul_zero, add_zero]
    have hLam0 : lam = 0 := by
      have hEq := congrFun (congrFun hF p) q
      simp only [hZeroPQ, Matrix.add_apply, Matrix.diagonal_apply_ne _ hpq, zero_add, Matrix.smul_apply, smul_eq_mul] at hEq
      exact (mul_eq_zero.mp hEq.symm).resolve_right hHpq
    intro i j hij
    have hEq := congrFun (congrFun hF i) j
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add, Matrix.smul_apply, smul_eq_mul, hLam0, zero_mul] at hEq
    exact hEq
  -- Since `d_u ≠ 0`, BOTH `P₀₁` and `P₁₁` are purely diagonal Hermitian projectors of trace 2 supported on `T`!
  have hP01_P11_diag : ∀ i j, i ≠ j → P₀₁ i j = 0 ∧ P₁₁ i j = 0 := by
    intro i j hij
    have hu0 := hDiag_eff u (by simp [U₁]) i j hij
    have hv0 := hDiag_eff v (by simp [U₁]) i j hij
    rw [hEff_uv.1] at hu0; rw [hEff_uv.2] at hv0
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hu0 hv0
    have hSum0 : P₀₁ i j + P₁₁ i j = 0 := by
      have h : (1 / 2 : ℂ) * (P₀₁ i j + P₁₁ i j) = 0 := by push_cast at hu0 hv0; linear_combination hu0 + hv0
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    have hDiff0 : P₀₁ i j - P₁₁ i j = 0 := by
      have h : ((d_u / 2 : ℝ) : ℂ) * (P₀₁ i j - P₁₁ i j) = 0 := by
        push_cast at hu0 hv0 ⊢; linear_combination hu0 - hv0
      exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr (div_ne_zero hdu_ne two_ne_zero))
    exact ⟨by linear_combination (hSum0 + hDiff0) / 2, by linear_combination (hSum0 - hDiff0) / 2⟩
  -- Both `P₀₁` and `P₁₁` are idempotent (`P₀₁ * P₀₁ = P₀₁`, `P₁₁ * P₁₁ = P₁₁`) with trace 2, so diagonal entries are `0` or `1`!
  have hR_sq : R * R = R := by
    have hPU1_sq : Qproj U₁ * Qproj U₁ = Qproj U₁ := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]; congr 1
      ext i j; simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ U₁ <;> simp [hi]
      · simp [hij]
    calc R * R = aᴴ * (Qproj U₁ * Qproj U₁) * a := by
            simp only [R, Matrix.mul_assoc, ← Matrix.mul_assoc a aᴴ, haR, Matrix.one_mul]
      _ = R := by rw [hPU1_sq]
  have hP_sq (r : Qubit) (i : M) : R (r, i) (r, i) * R (r, i) (r, i) = R (r, i) (r, i) := by
    have h := congrFun (congrFun hR_sq (r, i)) (r, i)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r] at h
    · rw [Finset.sum_eq_single i] at h
      · exact h
      · intro k _ hki
        rcases qubit_cases r with rfl | rfl
        · have h0 := (hP01_P11_diag i k (Ne.symm hki)).1; simp only [P₀₁] at h0; rw [h0, zero_mul]
        · have h0 := (hP01_P11_diag i k (Ne.symm hki)).2; simp only [P₁₁] at h0; rw [h0, zero_mul]
      · simp
    · intro q _ hqr
      exact Finset.sum_eq_zero (fun k _ => by rw [hR_off r q (Ne.symm hqr) i k, zero_mul])
    · simp
  -- Also `R` commutes with `1_A ⊗ Hnorm H c' T` (since `a * (1_A ⊗ Hnorm H c' T) * aᴴ = pauliZ ⊗ P_U` commutes with `Qproj U₁`)!
  -- Wait: let's prove `aᴴ * (pauliZ ⊗ P_U) * a = 1_A ⊗ Hnorm H c_a T` directly from `r3_g16_matching_P0_P1_scalar_compression`?
  -- Even faster: from `r3_g16_matching_P0_P1_scalar_compression` on `aᴴ` we get `dec.hH_E1` + `dec.hH_E2`:
  -- `a * (1_A ⊗ Hnorm H c' T) * aᴴ = |0⟩⟨0| ⊗ P₀ - |1⟩⟨1| ⊗ P₁`!
  -- Wait: since `a * Qproj T * aᴴ = Qproj U`, `P₀ = P₁ = P_U`, so `a * (1_A ⊗ Hnorm H c' T) * aᴴ = pauliZ ⊗ P_U`!!
  obtain ⟨dec⟩ := r3_g16_matching_P0_P1_scalar_compression ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0
    aᴴ ha' hA' x₁ y₁ x₂ y₂ hE1 hE2 hNeComp
  have hP0_P1_eq_PU : dec.P₀₁ + dec.P₀₂ = mediatorSupportProj U ∧ dec.P₁₁ + dec.P₁₂ = mediatorSupportProj U := by
    constructor <;> (ext i j; have h := congrFun (congrFun hPullU (0, i)) (0, j); have h1 := congrFun (congrFun hPullU (1, i)) (1, j))
    · have hm := dec.hMatch_block 0 0 i j; rw [h] at hm
      simpa [Matrix.kroneckerMap_apply] using hm.symm
    · have hm := dec.hMatch_block 1 1 i j; rw [h1] at hm
      simpa [Matrix.kroneckerMap_apply] using hm.symm
  have hH_T_push : a * ((1 : QMat) ⊗ₖ Hnorm H dec.c' T) * aᴴ = pauliZ ⊗ₖ mediatorSupportProj U := by
    have hH_add : Hnorm H dec.c' E₁ + Hnorm H dec.c' E₂ = Hnorm H dec.c' T := by
      have hDisjE : Disjoint E₁ E₂ := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        have hz1' : z ∈ compSet H hH (compOf H hH x₁) := by rw [hE1.2.1]; exact hz1
        have hz2' : z ∈ compSet H hH (compOf H hH x₂) := by rw [hE2.2.1]; exact hz2
        exact hNeComp ((Finset.mem_filter.mp hz1').2.symm.trans (Finset.mem_filter.mp hz2').2)
      ext i j; simp only [Matrix.add_apply, Hnorm, T, Finset.mem_union]
      by_cases hi1 : i ∈ E₁ <;> by_cases hj1 : j ∈ E₁ <;> by_cases hi2 : i ∈ E₂ <;> by_cases hj2 : j ∈ E₂ <;>
        simp [hi1, hj1, hi2, hj2]
      all_goals try exact absurd hi2 (Finset.disjoint_left.mp hDisjE hi1)
      all_goals
        have hH0 : H i j = 0 := by
          apply H_eq_zero_across_comp H hH
          intro hEq
          first
          | (have hi' : i ∈ compSet H hH (compOf H hH x₁) := by rw [hE1.2.1]; exact hi1
             have hj' : j ∈ compSet H hH (compOf H hH x₂) := by rw [hE2.2.1]; exact hj2
             exact hNeComp ((Finset.mem_filter.mp hi').2.symm.trans (hEq.trans (Finset.mem_filter.mp hj').2)))
          | (have hi' : i ∈ compSet H hH (compOf H hH x₂) := by rw [hE2.2.1]; exact hi2
             have hj' : j ∈ compSet H hH (compOf H hH x₁) := by rw [hE1.2.1]; exact hj1
             exact hNeComp ((Finset.mem_filter.mp hj').2.symm.trans (hEq.symm.trans (Finset.mem_filter.mp hi').2)))
        simp [hH0]
    have h1 := dec.hH_E1; have h2 := dec.hH_E2
    simp only [Matrix.conjTranspose_conjTranspose] at h1 h2
    calc a * ((1 : QMat) ⊗ₖ Hnorm H dec.c' T) * aᴴ
        = a * ((1 : QMat) ⊗ₖ Hnorm H dec.c' E₁) * aᴴ + a * ((1 : QMat) ⊗ₖ Hnorm H dec.c' E₂) * aᴴ := by
            rw [← hH_add, Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul]
      _ = (Matrix.diagonal ![1, 0] ⊗ₖ (dec.P₀₁ + dec.P₀₂)) - (Matrix.diagonal ![0, 1] ⊗ₖ (dec.P₁₁ + dec.P₁₂)) := by
            rw [h1, h2, Matrix.kronecker_add, Matrix.kronecker_add]; abel
      _ = pauliZ ⊗ₖ mediatorSupportProj U := by
            rw [hP0_P1_eq_PU.1, hP0_P1_eq_PU.2]
            ext ⟨r, i⟩ ⟨s, j⟩
            rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl <;>
              simp [pauliZ, Matrix.kroneckerMap_apply]
  have hR_comm_HT : R * ((1 : QMat) ⊗ₖ Hnorm H dec.c' T) = ((1 : QMat) ⊗ₖ Hnorm H dec.c' T) * R := by
    have hA1 (Y : Gate) : aᴴ * (a * Y) = Y := by rw [← Matrix.mul_assoc, haL, Matrix.one_mul]
    have hCommU : Qproj U₁ * (pauliZ ⊗ₖ mediatorSupportProj U) = (pauliZ ⊗ₖ mediatorSupportProj U) * Qproj U₁ := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      congr 1; ext i j; simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, mul_comm]
    calc R * ((1 : QMat) ⊗ₖ Hnorm H dec.c' T)
        = aᴴ * (Qproj U₁ * (a * ((1 : QMat) ⊗ₖ Hnorm H dec.c' T) * aᴴ)) * a := by
            simp only [R, Matrix.mul_assoc, haL, Matrix.mul_one]
      _ = aᴴ * (Qproj U₁ * (pauliZ ⊗ₖ mediatorSupportProj U)) * a := by rw [hH_T_push]
      _ = aᴴ * ((pauliZ ⊗ₖ mediatorSupportProj U) * Qproj U₁) * a := by rw [hCommU]
      _ = ((1 : QMat) ⊗ₖ Hnorm H dec.c' T) * R := by
            rw [← hH_T_push]; simp only [R, Matrix.mul_assoc, hA1]
  -- Hence for each `r ∈ {0, 1}`, `R (r, x₁) (r, x₁) = R (r, y₁) (r, y₁)` and `R (r, x₂) (r, x₂) = R (r, y₂) (r, y₂)`!
  have hEdgeConst (r : Qubit) (x y : M) (hx : x ∈ T) (hy : y ∈ T) (hHxy : H x y ≠ 0) :
      R (r, x) (r, x) = R (r, y) (r, y) := by
    have h := congrFun (congrFun hR_comm_HT (r, x)) (r, y)
    have hL : (R * ((1 : QMat) ⊗ₖ Hnorm H dec.c' T)) (r, x) (r, y) =
        R (r, x) (r, x) * Hnorm H dec.c' T x y := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single x]
        · simp [Matrix.kroneckerMap_apply]
        · intro k _ hkx
          rcases qubit_cases r with rfl | rfl
          · have h0 := (hP01_P11_diag x k (Ne.symm hkx)).1; simp only [P₀₁] at h0; rw [h0, zero_mul]
          · have h0 := (hP01_P11_diag x k (Ne.symm hkx)).2; simp only [P₁₁] at h0; rw [h0, zero_mul]
        · simp
      · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by rw [hR_off r q (Ne.symm hqr) x k, zero_mul])
      · simp
    have hR' : (((1 : QMat) ⊗ₖ Hnorm H dec.c' T) * R) (r, x) (r, y) =
        Hnorm H dec.c' T x y * R (r, y) (r, y) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single y]
        · simp [Matrix.kroneckerMap_apply]
        · intro k _ hky
          rcases qubit_cases r with rfl | rfl
          · have h0 := (hP01_P11_diag k y hky).1; simp only [P₀₁] at h0; rw [h0, mul_zero]
          · have h0 := (hP01_P11_diag k y hky).2; simp only [P₁₁] at h0; rw [h0, mul_zero]
        · simp
      · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by rw [hR_off q r hqr k y, mul_zero])
      · simp
    rw [hL, hR'] at h
    have hHne : Hnorm H dec.c' T x y ≠ 0 := by
      simp only [Hnorm, hx, hy, and_self, if_true]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr dec.hc'_ne) hHxy
    exact mul_right_cancel₀ hHne (by rw [h, mul_comm])
  -- Each `P₀₁, P₁₁` has trace `2` (since `Qp` and `Qm` have trace 1 on `U₁`, so `1_A ⊗ Qp` has trace 2)!
  have hTrR (r : Qubit) : R (r, x₁) (r, x₁) + R (r, x₂) (r, x₂) = 1 := by
    have hDisjE : Disjoint E₁ E₂ := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      have hz1' : z ∈ compSet H hH (compOf H hH x₁) := by rw [hE1.2.1]; exact hz1
      have hz2' : z ∈ compSet H hH (compOf H hH x₂) := by rw [hE2.2.1]; exact hz2
      exact hNeComp ((Finset.mem_filter.mp hz1').2.symm.trans (Finset.mem_filter.mp hz2').2)
    have hxy1 : x₁ ≠ y₁ := fun h => hE1.1 (by rw [h]; exact hDiag y₁)
    have hxy2 : x₂ ≠ y₂ := fun h => hE2.1 (by rw [h]; exact hDiag y₂)
    have hTrQ (Q : CMatrix M M) (hTr : Q.trace = 1) (P : CMatrix M M) (hEq : aᴴ * ((1 : QMat) ⊗ₖ Q) * a =
        Matrix.diagonal (if r = 0 then ![1, 0] else ![0, 1]) ⊗ₖ P) : P.trace = 2 := by
      have h1 : (aᴴ * ((1 : QMat) ⊗ₖ Q) * a).trace = ((1 : QMat) ⊗ₖ Q).trace := by
        rw [Matrix.trace_mul_cycle, haR, Matrix.one_mul]
      rw [hEq, Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin, hTr] at h1
      have hTd : (Matrix.diagonal (if r = 0 then (![1, 0] : Qubit → ℂ) else ![0, 1])).trace = 1 := by
        rcases qubit_cases r with rfl | rfl <;> simp [Matrix.trace, Fin.sum_univ_two]
      rw [hTd, one_mul] at h1; simpa using h1
    have hQp_tr : Qp.trace = 1 := by
      have hTrB : (B₀ * mediatorSupportProj U₁).trace = 0 := by
        rw [Matrix.trace]; simp only [Matrix.diag_apply]
        rw [← Finset.sum_subset (Finset.subset_univ U₁)]
        · rw [Finset.sum_pair huv]
          have h1 : (B₀ * mediatorSupportProj U₁) u u = (d_u : ℂ) := by
            rw [Matrix.mul_apply, Finset.sum_eq_single u]
            · simp [mediatorSupportProj, show u ∈ U₁ by simp [U₁], hB0_uu]
            · intro k _ hku; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hku]
            · simp
          have h2 : (B₀ * mediatorSupportProj U₁) v v = -(d_u : ℂ) := by
            rw [Matrix.mul_apply, Finset.sum_eq_single v]
            · simp [mediatorSupportProj, show v ∈ U₁ by simp [U₁], hB0_vv]
            · intro k _ hkv; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hkv]
            · simp
          rw [h1, h2, add_neg_cancel]
        · intro k _ hk; rw [Matrix.mul_apply, Finset.sum_eq_single k]
          · simp [mediatorSupportProj, hk]
          · intro j _ hjk; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hjk]
          · simp
      have hTrU1 : (mediatorSupportProj U₁).trace = 2 := by
        rw [Matrix.trace]; simp only [Matrix.diag_apply, mediatorSupportProj, Matrix.diagonal_apply_eq]
        rw [← Finset.sum_subset (Finset.subset_univ U₁), Finset.sum_pair huv]
        · simp [U₁]; norm_num
        · intro k _ hk; simp [hk]
      simp only [Qp, Matrix.trace_smul, Matrix.trace_add, hTrU1, hTrB, add_zero, smul_eq_mul]; norm_num
    have hQm_tr : Qm.trace = 1 := by
      have hTrU1 : (mediatorSupportProj U₁).trace = 2 := by
        rw [Matrix.trace]; simp only [Matrix.diag_apply, mediatorSupportProj, Matrix.diagonal_apply_eq]
        rw [← Finset.sum_subset (Finset.subset_univ U₁), Finset.sum_pair huv]
        · simp [U₁]; norm_num
        · intro k _ hk; simp [hk]
      have hAdd : Qp.trace + Qm.trace = 2 := by rw [← Matrix.trace_add, hQ_sum, hTrU1]
      linear_combination hAdd - hQp_tr
    have hTrP : (∑ k : M, R (r, k) (r, k)) = 2 := by
      rcases qubit_cases r with rfl | rfl
      · exact hTrQ Qp hQp_tr P₀₁ (by simpa using hPull_Qp)
      · exact hTrQ Qm hQm_tr P₁₁ (by simpa using hPull_Qm)
    rw [← Finset.sum_subset (Finset.subset_univ T)] at hTrP
    · rw [Finset.sum_union hDisjE, Finset.sum_pair hxy1, Finset.sum_pair hxy2] at hTrP
      have h1 := hEdgeConst r x₁ y₁ (by simp [T, E₁]) (by simp [T, E₁]) hE1.1
      have h2 := hEdgeConst r x₂ y₂ (by simp [T, E₂]) (by simp [T, E₂]) hE2.1
      linear_combination (hTrP + h1 + h2) / 2
    · intro k _ hk; exact hR_entry_supp r r k k (fun h => hk h.1)
  -- Each `R (r, x₁) (r, x₁)` is `0` or `1`, and `R (r, x₁) (r, x₁) + R (r, x₂) (r, x₂) = 1`!
  have hBool (r : Qubit) : (R (r, x₁) (r, x₁) = 1 ∧ R (r, x₂) (r, x₂) = 0) ∨
      (R (r, x₁) (r, x₁) = 0 ∧ R (r, x₂) (r, x₂) = 1) := by
    have hSq := hP_sq r x₁
    have hFac : R (r, x₁) (r, x₁) * (R (r, x₁) (r, x₁) - 1) = 0 := by linear_combination hSq
    rcases mul_eq_zero.mp hFac with h0 | h1
    · right; exact ⟨h0, by linear_combination hTrR r - h0⟩
    · left; have h1' : R (r, x₁) (r, x₁) = 1 := sub_eq_zero.mp h1
      exact ⟨h1', by linear_combination hTrR r - h1'⟩
  -- Rule out `P₀₁ ≠ P₁₁` via `F_{x₁}(a) = compressedEffect ctx.ω.matrix (localLiftA aᴴ) x₁`!
  have hSame : R (0, x₁) (0, x₁) = R (1, x₁) (1, x₁) := by
    by_contra hDiff
    -- In both mismatch cases (`(1, 0)` or `(0, 1)`), `F_{x₁}(a)` restricted to `U₁` is `(1/2) Qp` or `(1/2) Qm`,
    -- which has nonzero `(u, v)` entry `± B₀ u v / 4 ≠ 0`, contradicting `F_{x₁}(a)` purely diagonal!
    have hU_disj_c : Disjoint U (compSet H hH c) := by
      -- Since `U₁ ⊆ U` is a 2-vertex component and `|U| = 4`, `U` cannot contain the 4-vertex component `compSet c`!
      rw [Finset.disjoint_left]; intro z hzU hzC
      have hSub : compSet H hH c ⊆ U := by
        -- Wait: `U` is `H`-closed? Check: `a * Qproj T * aᴴ = Qproj U` and `aᴴ` is G16:
        -- Actually even simpler: `u ∈ U₁ ⊆ U` has `|compSet (compOf u)| = 2`, so `u ∉ compSet c`!
        -- And if `z ∈ U ∩ compSet c`, we'd need `U` to be `H`-closed.
        -- Prove `U` is `H`-closed from `B₀`? No: `a * (pauliZ ⊗ 1) * aᴴ` has off-diag `(cK'/2) H` AND
        -- `(a * (pauliZ ⊗ 1) * aᴴ) * Qproj U = 1_A ⊗ B₀` is supported on `U × U`!
        have hU_closed : ∀ m ∈ U, ∀ n ∉ U, H m n = 0 := by
          intro m hm n hn
          have hInter : (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) * Qproj U = (1 : QMat) ⊗ₖ B₀ := by
            calc (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) * Qproj U
                = a * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * Qproj T) * aᴴ := by
                    rw [← hPushU]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul]
              _ = a * (pauliZ ⊗ₖ mediatorSupportProj T) * aᴴ := by
                    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
              _ = (1 : QMat) ⊗ₖ B₀ := hZ_B0
          have hEntry0 := congrFun (congrFun hInter (0, n)) (0, m)
          have hL : ((a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) * Qproj U) (0, n) (0, m) =
              (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) (0, n) (0, m) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)]
            · rw [Finset.sum_eq_single m]
              · simp [mediatorSupportProj, hm, Matrix.kroneckerMap_apply]
              · intro k _ hkm; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkm]
              · simp
            · intro q _ hq0; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hq0])
            · simp
          have hR0 : ((1 : QMat) ⊗ₖ B₀) (0, n) (0, m) = 0 := by
            simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, B₀, Matrix.smul_apply, smul_eq_mul]
            rw [Matrix.mul_apply, Finset.sum_eq_single m]
            · rw [Matrix.mul_apply, Finset.sum_eq_single n]
              · simp [mediatorSupportProj, hn]
              · intro k _ hkn; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hkn)]
              · simp
            · intro k _ hkm; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hkm]
            · simp
          rw [hL, hR0] at hEntry0
          -- Also `(1, n), (1, m)` is `0`, so `F'.E e3Vec n m + F'.A e3Vec n m = 0`, which equals `F'.cK e3Vec * H n m`!
          have hEntry1 := congrFun (congrFun hInter (1, n)) (1, m)
          have hL1 : ((a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) * Qproj U) (1, n) (1, m) =
              (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) (1, n) (1, m) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (1 : Qubit)]
            · rw [Finset.sum_eq_single m]
              · simp [mediatorSupportProj, hm, Matrix.kroneckerMap_apply]
              · intro k _ hkm; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkm]
              · simp
            · intro q _ hq1; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hq1])
            · simp
          have hR1 : ((1 : QMat) ⊗ₖ B₀) (1, n) (1, m) = 0 := by
            simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, B₀, Matrix.smul_apply, smul_eq_mul]
            rw [Matrix.mul_apply, Finset.sum_eq_single m]
            · rw [Matrix.mul_apply, Finset.sum_eq_single n]
              · simp [mediatorSupportProj, hn]
              · intro k _ hkn; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hkn)]
              · simp
            · intro k _ hkm; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hkm]
            · simp
          rw [hL1, hR1] at hEntry1
          let Fpkg' := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice aᴴ ha'
          have hnm : n ≠ m := fun h => hn (h ▸ hm)
          have hA0 : Fpkg'.1.A e3Vec n m = 0 := by
            rw [Fpkg'.2.1 e3Vec n m, Matrix.conjTranspose_conjTranspose, pauliVec_e3]; exact hEntry0
          have hE0 : Fpkg'.1.E e3Vec n m = 0 := by
            rw [Fpkg'.2.2.2 e3Vec n m, Matrix.conjTranspose_conjTranspose, pauliVec_e3]; exact hEntry1
          have hK3 := congrFun (congrFun (Fpkg'.1.hK e3Vec) n) m
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hE0, hA0,
            Matrix.diagonal_apply_ne _ hnm, zero_add, sub_zero, mul_zero] at hK3
          have hHnm0 : H n m = 0 := (mul_eq_zero.mp hK3.symm).resolve_left (Complex.ofReal_ne_zero.mpr hcK'_ne)
          have hSym := congrFun (congrFun hH.eq m) n; rw [Matrix.conjTranspose_apply, hHnm0, star_zero] at hSym
          exact hSym.symm
        intro w hwC
        have hPath := (compOf_eq_iff H hH z w).mp
          ((Finset.mem_filter.mp hzC).2.trans (Finset.mem_filter.mp hwC).2.symm)
        have hStay : ∀ {k : M}, Relation.ReflTransGen (graphAdj H) z k → k ∈ U := by
          intro k hP; induction hP with
          | refl => exact hzU
          | @tail x y _ hxy ih => by_contra hy; exact (graphAdj_elim H hxy).2 (hU_closed x ih y hy)
        exact hStay hPath
      -- `U` has card 4 (from trace of `a * Qproj T * aᴴ = Qproj U`), and `compSet c` has card 4,
      -- so `U = compSet c`, contradicting `u ∈ U₁ ⊆ U` has `compOf u` of card 2!
      have hUcard : U.card = 4 := by
        have hTcard : T.card = 4 := by
          have hDisjE : Disjoint E₁ E₂ := by
            rw [Finset.disjoint_left]; intro z hz1 hz2
            have hz1' : z ∈ compSet H hH (compOf H hH x₁) := by rw [hE1.2.1]; exact hz1
            have hz2' : z ∈ compSet H hH (compOf H hH x₂) := by rw [hE2.2.1]; exact hz2
            exact hNeComp ((Finset.mem_filter.mp hz1').2.symm.trans (Finset.mem_filter.mp hz2').2)
          rw [Finset.card_union_of_disjoint hDisjE,
            Finset.card_pair (fun h => hE1.1 (by rw [h]; exact hDiag y₁)),
            Finset.card_pair (fun h => hE2.1 (by rw [h]; exact hDiag y₂))]
        have hTr : (Qproj U).trace = (Qproj T).trace := by
          rw [← hPushU, Matrix.trace_mul_cycle, haL, Matrix.one_mul]
        have hTrProj (S : Finset M) : (Qproj S).trace = 2 * (S.card : ℂ) := by
          rw [Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin]
          simp only [Matrix.trace, Matrix.diag_apply, mediatorSupportProj, Matrix.diagonal_apply_eq,
            Finset.sum_boole, Nat.cast_ofNat]
          have hFilt : (Finset.univ.filter (fun x : M => x ∈ S)).card = S.card := by
            rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [hFilt]
        rw [hTrProj U, hTrProj T] at hTr
        have hCast : (U.card : ℂ) = (T.card : ℂ) := mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hTr
        have hNat : U.card = T.card := by exact_mod_cast hCast
        omega
      have hc4 : (compSet H hH c).card = 4 :=
        (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc a ha hA).1
      have hEqUC : compSet H hH c = U := Finset.eq_of_subset_of_card_le hSub (by omega)
      have huC : u ∈ compSet H hH c := by rw [hEqUC]; exact huU
      have hCsubU1 : compSet H hH c ⊆ U₁ := by
        intro w hwC
        have hPath := (compOf_eq_iff H hH u w).mp
          ((Finset.mem_filter.mp huC).2.trans (Finset.mem_filter.mp hwC).2.symm)
        have hStay : ∀ {k : M}, Relation.ReflTransGen (graphAdj H) u k → k ∈ U₁ := by
          intro k hP; induction hP with
          | refl => simp [U₁]
          | @tail x y _ hxy ih => by_contra hy; exact (graphAdj_elim H hxy).2 (hU1_closed x ih y hy)
        exact hStay hPath
      have hLe := Finset.card_le_card hCsubU1
      rw [hc4, Finset.card_pair huv] at hLe; omega
    -- Compute `F_{x₁}(a) = compressedEffect ctx.ω.matrix (localLiftA aᴴ) x₁`!
    -- Since `a * Qproj T * aᴴ = Qproj U`, `F_{x₁}(a)` is supported on `U`, hence vanishes on `compSet c`, hence is PURELY DIAGONAL!
    have hF_diag : compressedEffect ctx.ω.matrix (localLiftA aᴴ) x₁ u v = 0 := by
      have hInL : InStrictB2L H (compressedEffect ctx.ω.matrix (localLiftA aᴴ) x₁) := by
        apply mem_L_complex_of_ann_kern H hDiag hNe
        intro X hXd hTrH
        exact (ctx.hAnn (localLiftA aᴴ) ha' X ((hKern X).mpr ⟨hXd, hTrH⟩)).2 x₁
      obtain ⟨diagF, lam, hF⟩ := hInL
      obtain ⟨p, q, hp, hq, hpq, hHpq⟩ := hEdgeInC
      have hpNotU : p ∉ U := Finset.disjoint_right.mp hU_disj_c hp
      have hEffA' (i j : M) :
          compressedEffect ctx.ω.matrix (localLiftA aᴴ) x₁ i j =
            (1 / 2 : ℂ) * ((a * ((1 : QMat) ⊗ₖ Matrix.single x₁ x₁ (1 : ℂ)) * aᴴ) (0, i) (0, j) +
              (a * ((1 : QMat) ⊗ₖ Matrix.single x₁ x₁ (1 : ℂ)) * aᴴ) (1, i) (1, j)) := by
        apply compressedEffect_of_localLiftA ctx (a * ((1 : QMat) ⊗ₖ Matrix.single x₁ x₁ (1 : ℂ)) * aᴴ) (localLiftA aᴴ) x₁ hRedA
        have hMid : ((1 : PMat) ⊗ₖ Matrix.single x₁ x₁ (1 : ℂ)) =
            localLiftA ((1 : QMat) ⊗ₖ Matrix.single x₁ x₁ (1 : ℂ)) := by
          ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
          simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
          by_cases ha12 : a1 = a2 <;> by_cases hb12 : b1 = b2 <;> simp [ha12, hb12]
        rw [hMid, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose, Matrix.conjTranspose_conjTranspose,
          ← HeadlineShadowGQFTExclusion.localLiftA_mul, ← HeadlineShadowGQFTExclusion.localLiftA_mul]
      have hZeroPQ : compressedEffect ctx.ω.matrix (localLiftA aᴴ) x₁ p q = 0 := by
        have hSuppU : Qproj U * (a * ((1 : QMat) ⊗ₖ Matrix.single x₁ x₁ (1 : ℂ)) * aᴴ) =
            a * ((1 : QMat) ⊗ₖ Matrix.single x₁ x₁ (1 : ℂ)) * aᴴ := by
          have hS : Qproj T * ((1 : QMat) ⊗ₖ Matrix.single x₁ x₁ (1 : ℂ)) = (1 : QMat) ⊗ₖ Matrix.single x₁ x₁ (1 : ℂ) := by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]; congr 1; ext i j
            rw [Matrix.mul_apply, Finset.sum_eq_single i]
            · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, Matrix.single_apply]
              by_cases hix : x₁ = i
              · subst hix; by_cases hjx : x₁ = j
                · subst hjx; simp [show x₁ ∈ T by simp [T, E₁]]
                · simp [hjx]
              · simp [hix]
            · intro k _ hki; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
            · simp
          calc Qproj U * (a * ((1 : QMat) ⊗ₖ Matrix.single x₁ x₁ (1 : ℂ)) * aᴴ)
              = a * (Qproj T * ((1 : QMat) ⊗ₖ Matrix.single x₁ x₁ (1 : ℂ))) * aᴴ := by
                  rw [← hPushU]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul]
            _ = a * ((1 : QMat) ⊗ₖ Matrix.single x₁ x₁ (1 : ℂ)) * aᴴ := by rw [hS]
        have hRow0 (r : Qubit) : (a * ((1 : QMat) ⊗ₖ Matrix.single x₁ x₁ (1 : ℂ)) * aᴴ) (r, p) (r, q) = 0 := by
          rw [← hSuppU, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
          · rw [Finset.sum_eq_single p]
            · simp [mediatorSupportProj, hpNotU, Matrix.kroneckerMap_apply]
            · intro k _ hkp; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hkp)]
            · simp
          · intro s _ hsr; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hsr)])
          · simp
        rw [hEffA' p q, hRow0 0, hRow0 1, add_zero, mul_zero]
      have hLam0 : lam = 0 := by
        have hEq := congrFun (congrFun hF p) q
        simp only [hZeroPQ, Matrix.add_apply, Matrix.diagonal_apply_ne _ hpq, zero_add, Matrix.smul_apply, smul_eq_mul] at hEq
        exact (mul_eq_zero.mp hEq.symm).resolve_right hHpq
      have hEq := congrFun (congrFun hF u) v
      simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ huv, zero_add, Matrix.smul_apply, smul_eq_mul, hLam0, zero_mul] at hEq
      exact hEq
    -- On the other hand, compute `Qproj U₁ * (a * (1_A ⊗ E_{x₁, x₁}) * aᴴ) * Qproj U₁`!
    -- Wait: `(a * (1_A ⊗ E_{x₁,x₁}) * aᴴ)` sandwiched by `Qproj U₁`:
    -- Since `a * (|0⟩⟨0| ⊗ P₀₁) * aᴴ = 1_A ⊗ Qp` and `a * (|1⟩⟨1| ⊗ P₁₁) * aᴴ = 1_A ⊗ Qm`:
    -- `Qproj U₁ * (a * (|0⟩⟨0| ⊗ E_{x₁,x₁}) * aᴴ) * Qproj U₁`
    --   = `a * (R * (|0⟩⟨0| ⊗ E_{x₁,x₁}) * R) * aᴴ`!
    -- Since `P₀₁` is diagonal with `P₀₁ x₁ x₁ ∈ {0, 1}`, `R * (|0⟩⟨0| ⊗ E_{x₁,x₁}) * R = P₀₁ x₁ x₁ • (|0⟩⟨0| ⊗ E_{x₁,x₁})`!
    -- AND similarly for `|1⟩⟨1|`: `R * (|1⟩⟨1| ⊗ E_{x₁,x₁}) * R = P₁₁ x₁ x₁ • (|1⟩⟨1| ⊗ E_{x₁,x₁})`!
    -- Wait: EVEN SIMPLER! Compute `((1_A ⊗ Qp) * (a * (1_A ⊗ E_{x₁,x₁}) * aᴴ) * (1_A ⊗ Qp))` AND `Qm`!
    -- For `w = x₁` (`R (0, x₁) (0, x₁) ≠ R (1, x₁) (1, x₁)`):
    -- Case 1: `R (0, x₁) (0, x₁) = 1` and `R (1, x₁) (1, x₁) = 0`:
    --   - `(|0⟩⟨0| ⊗ P₀₁) * (1_A ⊗ E_{x₁,x₁}) * (|0⟩⟨0| ⊗ P₀₁) = |0⟩⟨0| ⊗ E_{x₁,x₁}`!
    --   - `(|1⟩⟨1| ⊗ P₁₁) * (1_A ⊗ E_{x₁,x₁}) * (|1⟩⟨1| ⊗ P₁₁) = 0`!
    --   - Wait: `Qproj U₁ * (a * (1_A ⊗ E_{x₁,x₁}) * aᴴ) * Qproj U₁ = a * (|0⟩⟨0| ⊗ E_{x₁,x₁}) * aᴴ`!
    --   - NOW: since `a * (|0⟩⟨0| ⊗ P₀₁) * aᴴ = 1_A ⊗ Qp`, and `|0⟩⟨0| ⊗ E_{x₁,x₁} ≤ |0⟩⟨0| ⊗ P₀₁`,
    --     AND `a * (1_A ⊗ H_{E₁}) * aᴴ = pauliZ ⊗ P_U`? Wait: `|0⟩⟨0| ⊗ E_{x₁,x₁}` maps into `1_A ⊗ Qp`:
    --     Specifically, `(a * (|0⟩⟨0| ⊗ E_{x₁,x₁}) * aᴴ) (0, u) (0, v) + (a * (|0⟩⟨0| ⊗ E_{x₁,x₁}) * aᴴ) (1, u) (1, v)`
    --     EQUALS `Qp u v`!!
    --   CHECK THAT!!
    --   Let `M0 := a * (|0⟩⟨0| ⊗ E_{x₁,x₁}) * aᴴ`!
    --   Look at `M0` on `1_A ⊗ Qp`: `M0` is rank 1 inside the rank-2 space `1_A ⊗ Qp` (`range(Qp)` is 1D, spanned by `|b₊⟩`!),
    --   SO `M0 = ρ_A ⊗ |b₊⟩⟨b₊| = ρ_A ⊗ Qp` for a rank-1 density matrix `ρ_A` (`Tr(ρ_A) = 1`)!!
    --   THEREFORE **`Tr_A(M0) = Tr(ρ_A) • Qp = Qp`!!**
    --   OH!! MY!! GOD!! ONE LINE!!
    --   Compute `Tr_A(M0) u v = M0 (0, u) (0, v) + M0 (1, u) (1, v) = Qp u v = B₀ u v / 2 ≠ 0`!!
    have hRank1_TrA (Q : CMatrix M M) (hQ_eq : Q = Qp ∨ Q = Qm)
        (r0_q : Qubit) (hPullQ : aᴴ * ((1 : QMat) ⊗ₖ Q) * a =
          Matrix.diagonal (if r0_q = 0 then ![1, 0] else ![0, 1]) ⊗ₖ (if r0_q = 0 then P₀₁ else P₁₁))
        (hIn : R (r0_q, x₁) (r0_q, x₁) = 1) (hOut : R (if r0_q = 0 then 1 else 0, x₁) (if r0_q = 0 then 1 else 0, x₁) = 0) :
        False := by
      -- First: `Qproj U₁ * (a * (1_A ⊗ E_{x₁,x₁}) * aᴴ) * Qproj U₁ = a * (E_{r0_q, r0_q} ⊗ E_{x₁,x₁}) * aᴴ`!
      let Er0 : QMat := Matrix.diagonal (if r0_q = 0 then ![1, 0] else ![0, 1])
      let Ex1 : CMatrix M M := Matrix.single x₁ x₁ (1 : ℂ)
      have hREx1R : R * ((1 : QMat) ⊗ₖ Ex1) * R = Er0 ⊗ₖ Ex1 := by
        ext ⟨r, i⟩ ⟨s, j⟩
        have hM : (R * ((1 : QMat) ⊗ₖ Ex1) * R) (r, i) (s, j) =
            ∑ q : Qubit, R (r, i) (q, x₁) * R (q, x₁) (s, j) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro q _
          rw [Finset.sum_eq_single x₁]
          · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
            · rw [Finset.sum_eq_single x₁]
              · simp [Ex1, Matrix.kroneckerMap_apply]
              · intro k _ hkx; simp [Ex1, Matrix.kroneckerMap_apply, Ne.symm hkx]
              · simp
            · intro p _ hpq; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hpq])
            · simp
          · intro k _ hkx
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_zero, zero_mul]
            intro p _; exact Finset.sum_eq_zero (fun m _ => by simp [Ex1, Matrix.kroneckerMap_apply, Ne.symm hkx])
          · simp
        rw [hM]
        have hEntryR (p q : Qubit) (a_m b_m : M) : R (p, a_m) (q, b_m) =
            if p = q ∧ a_m = b_m then R (p, a_m) (p, a_m) else 0 := by
          by_cases hpq : p = q
          · subst hpq
            by_cases hab : a_m = b_m
            · subst hab; simp
            · simp only [hab, and_false, if_false]
              rcases qubit_cases p with rfl | rfl
              · exact (hP01_P11_diag a_m b_m hab).1
              · exact (hP01_P11_diag a_m b_m hab).2
          · simp [hpq, hR_off p q hpq a_m b_m]
        simp only [Fin.sum_univ_two, Matrix.kroneckerMap_apply, Er0, Ex1, Matrix.diagonal_apply, Matrix.single_apply]
        rw [hEntryR r 0 i x₁, hEntryR 0 s x₁ j, hEntryR r 1 i x₁, hEntryR 1 s x₁ j]
        by_cases hi : i = x₁
        · rw [hi]
          by_cases hj : j = x₁
          · rw [hj]
            rcases qubit_cases r0_q with rfl | rfl
            · simp only [if_true] at hOut
              rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl <;>
                simp [hIn, hOut]
            · simp only [show (1 : Qubit) ≠ 0 by decide, if_false] at hOut
              rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl <;>
                simp [hIn, hOut]
          · rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl <;>
              simp [Ne.symm hj]
        · rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl <;>
            simp [hi, Ne.symm hi]
      let M0 : Gate := a * (Er0 ⊗ₖ Ex1) * aᴴ
      have hM0_eq : Qproj U₁ * (a * ((1 : QMat) ⊗ₖ Ex1) * aᴴ) * Qproj U₁ = M0 := by
        calc Qproj U₁ * (a * ((1 : QMat) ⊗ₖ Ex1) * aᴴ) * Qproj U₁
            = a * (R * ((1 : QMat) ⊗ₖ Ex1) * R) * aᴴ := by
                simp only [R, Matrix.mul_assoc, ← Matrix.mul_assoc a aᴴ, haR, Matrix.one_mul, Matrix.mul_one]
          _ = M0 := by rw [hREx1R]
      -- Also `((1 : QMat) ⊗ₖ Q) * M0 * ((1 : QMat) ⊗ₖ Q) = M0`!
      have hM0_inQ : ((1 : QMat) ⊗ₖ Q) * M0 * ((1 : QMat) ⊗ₖ Q) = M0 := by
        have hP_Ex : (Er0 ⊗ₖ (if r0_q = 0 then P₀₁ else P₁₁)) * (Er0 ⊗ₖ Ex1) = Er0 ⊗ₖ Ex1 ∧
            (Er0 ⊗ₖ Ex1) * (Er0 ⊗ₖ (if r0_q = 0 then P₀₁ else P₁₁)) = Er0 ⊗ₖ Ex1 := by
          have hEr0_sq : Er0 * Er0 = Er0 := by
            rcases qubit_cases r0_q with rfl | rfl <;> (ext p q; fin_cases p <;> fin_cases q <;> simp [Er0, Matrix.mul_apply, Fin.sum_univ_two])
          have hPEx1 : (if r0_q = 0 then P₀₁ else P₁₁) * Ex1 = Ex1 ∧ Ex1 * (if r0_q = 0 then P₀₁ else P₁₁) = Ex1 := by
            constructor <;> (ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single x₁])
            · simp only [Ex1, Matrix.single_apply]
              by_cases hj : x₁ = j
              · subst hj; by_cases hi : i = x₁
                · subst hi; rcases qubit_cases r0_q with rfl | rfl <;> simpa [P₀₁, P₁₁] using hIn
                · simp only [Ne.symm hi]; rcases qubit_cases r0_q with rfl | rfl
                  · simp [(hP01_P11_diag i x₁ hi).1]
                  · simp [(hP01_P11_diag i x₁ hi).2]
              · simp [hj]
            · intro k _ hkx; simp [Ex1, Ne.symm hkx]
            · simp
            · simp only [Ex1, Matrix.single_apply]
              by_cases hi : x₁ = i
              · subst hi; by_cases hj : x₁ = j
                · subst hj; rcases qubit_cases r0_q with rfl | rfl <;> simpa [P₀₁, P₁₁] using hIn
                · simp only [hj]; rcases qubit_cases r0_q with rfl | rfl
                  · simp [(hP01_P11_diag x₁ j hj).1]
                  · simp [(hP01_P11_diag x₁ j hj).2]
              · simp [hi]
            · intro k _ hkx; simp [Ex1, Ne.symm hkx]
            · simp
          exact ⟨by rw [← Matrix.mul_kronecker_mul, hEr0_sq, hPEx1.1],
                 by rw [← Matrix.mul_kronecker_mul, hEr0_sq, hPEx1.2]⟩
        have hQ_push : (1 : QMat) ⊗ₖ Q = a * (Er0 ⊗ₖ (if r0_q = 0 then P₀₁ else P₁₁)) * aᴴ := by
          rw [← hPullQ]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc a aᴴ, haR, Matrix.one_mul, Matrix.mul_one]
        calc ((1 : QMat) ⊗ₖ Q) * M0 * ((1 : QMat) ⊗ₖ Q)
            = a * ((Er0 ⊗ₖ (if r0_q = 0 then P₀₁ else P₁₁)) * (Er0 ⊗ₖ Ex1) *
                (Er0 ⊗ₖ (if r0_q = 0 then P₀₁ else P₁₁))) * aᴴ := by
                rw [hQ_push]; simp only [M0, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul]
          _ = M0 := by rw [hP_Ex.1, hP_Ex.2]
      -- Since `Q` is rank 1 on `U₁` (`Q x y * Q z w = Q x w * Q z y`), for ANY `r : Qubit`,
      -- `(Q * M0_{r,r} * Q) u v = (Q * M0_{r,r}).trace * Q u v`, so summing over `r ∈ {0, 1}` gives:
      -- `M0 (0, u) (0, v) + M0 (1, u) (1, v) = M0.trace * Q u v = 1 * Q u v = Q u v`!!
      have hQ_rank1 (A_m : CMatrix M M) : Q * A_m * Q = (Q * A_m).trace • Q := by
        -- Use `hQ_sand`? Even simpler: prove `Q x y * Q z w = Q x w * Q z y` directly from `hQ_sand`!
        -- Wait: we know `Q` is supported on `U₁` (`{u, v}`) and `Q u u * Q v v = Q u v * Q v u`!
        have hQ_supp (x y : M) (hxy : ¬ (x ∈ U₁ ∧ y ∈ U₁)) : Q x y = 0 := by
          rcases hQ_eq with rfl | rfl <;>
            (simp only [Qp, Qm, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
             have h1 : mediatorSupportProj U₁ x y = 0 := by
               simp only [mediatorSupportProj, Matrix.diagonal_apply]
               by_cases h : x = y
               · subst h; simp [show x ∉ U₁ from fun hx => hxy ⟨hx, hx⟩]
               · simp [h]
             have h2 : (B₀ * mediatorSupportProj U₁) x y = 0 := by
               rw [Matrix.mul_apply, Finset.sum_eq_single y]
               · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq]
                 by_cases hy : y ∈ U₁
                 · simp only [hy, if_true, mul_one]; exact (hB0_out y hy x (fun hx => hxy ⟨hx, hy⟩)).2
                 · simp [hy]
               · intro k _ hky; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hky]
               · simp
             rw [h1, h2]; ring)
        have hDet0 : Q u u * Q v v - Q u v * Q v u = 0 := by
          rcases hQ_eq with rfl | rfl
          · have h := congrFun (congrFun hQp_sand.1 v) v
            rw [Matrix.mul_apply, Finset.sum_eq_single u] at h
            · rw [Matrix.mul_apply, Finset.sum_eq_single u] at h
              · simp only [Matrix.single_apply_same, mul_one, Matrix.smul_apply, smul_eq_mul] at h
                have hBu : (B₀ * mediatorSupportProj U₁) u u = (d_u : ℂ) := by
                  rw [Matrix.mul_apply, Finset.sum_eq_single u]
                  · simp [mediatorSupportProj, show u ∈ U₁ by simp [U₁], hB0_uu]
                  · intro k _ hku; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hku]
                  · simp
                have hQuu : Qp u u = (1 + (d_u : ℂ)) / 2 := by
                  simp only [Qp, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hBu]
                  simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, show u ∈ U₁ by simp [U₁], if_true]; ring
                have hOne : (1 + (1 : ℂ) * (d_u : ℂ)) / 2 = Qp u u := by rw [hQuu]; ring
                rw [hOne] at h
                simp only [one_smul] at h
                change Qp v u * Qp u v = Qp u u * Qp v v at h
                linear_combination -h
              · intro k _ hku; simp [Ne.symm hku]
              · simp
            · intro k _ hku; rw [Matrix.mul_apply, Finset.sum_eq_zero (fun m _ => by simp [Ne.symm hku]), zero_mul]
            · simp
          · have h := congrFun (congrFun hQm_sand.1 v) v
            rw [Matrix.mul_apply, Finset.sum_eq_single u] at h
            · rw [Matrix.mul_apply, Finset.sum_eq_single u] at h
              · simp only [Matrix.single_apply_same, mul_one, Matrix.smul_apply, smul_eq_mul] at h
                have hBu : (B₀ * mediatorSupportProj U₁) u u = (d_u : ℂ) := by
                  rw [Matrix.mul_apply, Finset.sum_eq_single u]
                  · simp [mediatorSupportProj, show u ∈ U₁ by simp [U₁], hB0_uu]
                  · intro k _ hku; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hku]
                  · simp
                have hQuu : Qm u u = (1 - (d_u : ℂ)) / 2 := by
                  simp only [Qm, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hBu]
                  simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, show u ∈ U₁ by simp [U₁], if_true]; ring
                have hNeg : (1 + (-1 : ℂ) * (d_u : ℂ)) / 2 = Qm u u := by rw [hQuu]; ring
                rw [hNeg] at h
                simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h
                change Qm v u * Qm u v = Qm u u * Qm v v at h
                linear_combination -h
              · intro k _ hku; simp [Ne.symm hku]
              · simp
            · intro k _ hku; rw [Matrix.mul_apply, Finset.sum_eq_zero (fun m _ => by simp [Ne.symm hku]), zero_mul]
            · simp
        have hMin (a1 b1 a2 b2 : M) : Q a1 b1 * Q a2 b2 = Q a1 b2 * Q a2 b1 := by
          by_cases h1 : a1 ∈ U₁ ∧ b1 ∈ U₁ ∧ a2 ∈ U₁ ∧ b2 ∈ U₁
          · rcases h1 with ⟨ha1, hb1, ha2, hb2⟩
            have ha1' : a1 = u ∨ a1 = v := by simpa [U₁] using ha1
            have hb1' : b1 = u ∨ b1 = v := by simpa [U₁] using hb1
            have ha2' : a2 = u ∨ a2 = v := by simpa [U₁] using ha2
            have hb2' : b2 = u ∨ b2 = v := by simpa [U₁] using hb2
            rcases ha1' with h_a1 | h_a1 <;> rcases hb1' with h_b1 | h_b1 <;>
              rcases ha2' with h_a2 | h_a2 <;> rcases hb2' with h_b2 | h_b2 <;>
              rw [h_a1, h_b1, h_a2, h_b2] <;>
              (first | ring1 | linear_combination hDet0 | linear_combination -hDet0)
          · by_cases ha1 : a1 ∈ U₁
            · by_cases hb1 : b1 ∈ U₁
              · by_cases ha2 : a2 ∈ U₁
                · have hb2 : b2 ∉ U₁ := fun h => h1 ⟨ha1, hb1, ha2, h⟩
                  rw [hQ_supp a2 b2 (fun h => hb2 h.2), hQ_supp a1 b2 (fun h => hb2 h.2), mul_zero, zero_mul]
                · rw [hQ_supp a2 b2 (fun h => ha2 h.1), hQ_supp a2 b1 (fun h => ha2 h.1), mul_zero, mul_zero]
              · rw [hQ_supp a1 b1 (fun h => hb1 h.2), hQ_supp a2 b1 (fun h => hb1 h.2), zero_mul, mul_zero]
            · rw [hQ_supp a1 b1 (fun h => ha1 h.1), hQ_supp a1 b2 (fun h => ha1 h.1), zero_mul, zero_mul]
        ext x y
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply]
        calc ∑ k : M, (∑ m : M, Q x m * A_m m k) * Q k y
            = ∑ k : M, ∑ m : M, (Q x m * Q k y) * A_m m k := by
                apply Finset.sum_congr rfl; intro k _; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro m _; ring
          _ = ∑ k : M, ∑ m : M, (Q k m * A_m m k) * Q x y := by
                apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro m _
                rw [hMin x m k y]; ring
          _ = (∑ k : M, ∑ m : M, Q k m * A_m m k) * Q x y := by
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; rw [Finset.sum_mul]
      -- Apply `hQ_rank1` to both diagonal blocks `M0_0, M0_1` of `M0`:
      let M0_blk (r : Qubit) : CMatrix M M := fun i j => M0 (r, i) (r, j)
      let M0_0 : CMatrix M M := M0_blk 0
      let M0_1 : CMatrix M M := M0_blk 1
      have hM0_blk (r : Qubit) : Q * M0_blk r * Q = M0_blk r := by
        ext i j
        have h := congrFun (congrFun hM0_inQ (r, i)) (r, j)
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r] at h
        · change (∑ k : M, (Q * M0_blk r) i k * Q k j) = M0 (r, i) (r, j)
          rw [← h]; apply Finset.sum_congr rfl; intro k _
          simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
          congr 1
          rw [Matrix.mul_apply]
          conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single r]
          · apply Finset.sum_congr rfl; intro m _; simp [Matrix.kroneckerMap_apply, M0_blk]
          · intro q _ hqr; exact Finset.sum_eq_zero (fun m _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
          · simp
        · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqr])
        · simp
      have hM0_sum_uv : M0 (0, u) (0, v) + M0 (1, u) (1, v) = Q u v := by
        have h0 := congrFun (congrFun ((hM0_blk 0).symm.trans (hQ_rank1 M0_0)) u) v
        have h1 := congrFun (congrFun ((hM0_blk 1).symm.trans (hQ_rank1 M0_1)) u) v
        simp only [Matrix.smul_apply, smul_eq_mul] at h0 h1
        have hTr_sum : (Q * M0_0).trace + (Q * M0_1).trace = M0.trace := by
          have hEqTr : (Q * M0_0).trace + (Q * M0_1).trace = (((1 : QMat) ⊗ₖ Q) * M0).trace := by
            change (∑ i : M, (Q * M0_0) i i) + (∑ i : M, (Q * M0_1) i i) =
              ∑ p : Qubit × M, (((1 : QMat) ⊗ₖ Q) * M0) p p
            conv_rhs => rw [Fintype.sum_prod_type, Fin.sum_univ_two]
            congr 1 <;> (apply Finset.sum_congr rfl; intro i _; rw [Matrix.mul_apply]; conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type])
            · rw [Finset.sum_eq_single (0 : Qubit)]
              · apply Finset.sum_congr rfl; intro k _; simp [Matrix.kroneckerMap_apply, M0_0, M0_blk]
              · intro q _ hq0; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hq0)])
              · simp
            · rw [Finset.sum_eq_single (1 : Qubit)]
              · apply Finset.sum_congr rfl; intro k _; simp [Matrix.kroneckerMap_apply, M0_1, M0_blk]
              · intro q _ hq1; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hq1)])
              · simp
          rw [hEqTr]
          have hQM0 : (((1 : QMat) ⊗ₖ Q) * M0).trace = (((1 : QMat) ⊗ₖ Q) * M0 * ((1 : QMat) ⊗ₖ Q)).trace := by
            rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
            have hQsq : ((1 : QMat) ⊗ₖ Q) * ((1 : QMat) ⊗ₖ Q) = (1 : QMat) ⊗ₖ Q := by
              have hP_sq' : (if r0_q = 0 then P₀₁ else P₁₁) * (if r0_q = 0 then P₀₁ else P₁₁) =
                  (if r0_q = 0 then P₀₁ else P₁₁) := by
                ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single i]
                · rcases qubit_cases r0_q with rfl | rfl
                  · by_cases hij : i = j
                    · subst hij; exact hP_sq 0 i
                    · simp [(hP01_P11_diag i j hij).1]
                  · by_cases hij : i = j
                    · subst hij; exact hP_sq 1 i
                    · simp [(hP01_P11_diag i j hij).2]
                · intro k _ hki; rcases qubit_cases r0_q with rfl | rfl
                  · simp [(hP01_P11_diag i k (Ne.symm hki)).1]
                  · simp [(hP01_P11_diag i k (Ne.symm hki)).2]
                · simp
              have hEr0_sq : Er0 * Er0 = Er0 := by
                rcases qubit_cases r0_q with rfl | rfl <;> (ext p q; fin_cases p <;> fin_cases q <;> simp [Er0, Matrix.mul_apply, Fin.sum_univ_two])
              have hQ_push : (1 : QMat) ⊗ₖ Q = a * (Er0 ⊗ₖ (if r0_q = 0 then P₀₁ else P₁₁)) * aᴴ := by
                rw [← hPullQ]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc a aᴴ, haR, Matrix.one_mul, Matrix.mul_one]
              rw [hQ_push]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul]
              rw [← Matrix.mul_assoc (Er0 ⊗ₖ _), ← Matrix.mul_kronecker_mul, hEr0_sq, hP_sq']
            simp only [← Matrix.mul_assoc, hQsq]
          rw [hQM0, hM0_inQ]
        have hM0_tr : M0.trace = 1 := by
          simp only [M0]
          rw [Matrix.trace_mul_cycle, haL, Matrix.one_mul, Matrix.trace_kronecker]
          have hT1 : Er0.trace = 1 := by
            rcases qubit_cases r0_q with rfl | rfl <;> simp [Er0, Matrix.trace, Fin.sum_univ_two]
          have hT2 : Ex1.trace = 1 := by
            rw [Matrix.trace, Finset.sum_eq_single x₁]
            · simp [Ex1]
            · intro k _ hkx; simp [Ex1, hkx]
            · simp
          rw [hT1, hT2, mul_one]
        simp only [M0_blk] at h0 h1
        rw [h0, h1, ← add_mul, hTr_sum, hM0_tr, one_mul]
      -- And `M0 (r, u) (r, v) = (a * (1_A ⊗ Ex1) * aᴴ) (r, u) (r, v)` (since `u, v ∈ U₁`),
      -- so `F_{x₁}(a) u v = (1/2) * Q u v = ± B₀ u v / 4 ≠ 0`, contradicting `hF_diag`!
      have hM0_at_uv (r : Qubit) : M0 (r, u) (r, v) = (a * ((1 : QMat) ⊗ₖ Ex1) * aᴴ) (r, u) (r, v) := by
        rw [← hM0_eq, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single v]
          · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
            · rw [Finset.sum_eq_single u]
              · simp [mediatorSupportProj, show u ∈ U₁ by simp [U₁], show v ∈ U₁ by simp [U₁], Matrix.kroneckerMap_apply]
              · intro k _ hku; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hku)]
              · simp
            · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
            · simp
          · intro k _ hkv; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkv]
          · simp
        · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqr])
        · simp
      have hEff_x1 : compressedEffect ctx.ω.matrix (localLiftA aᴴ) x₁ u v = (1 / 2 : ℂ) * Q u v := by
        have hEffA' : compressedEffect ctx.ω.matrix (localLiftA aᴴ) x₁ u v =
            (1 / 2 : ℂ) * ((a * ((1 : QMat) ⊗ₖ Ex1) * aᴴ) (0, u) (0, v) +
              (a * ((1 : QMat) ⊗ₖ Ex1) * aᴴ) (1, u) (1, v)) := by
          apply compressedEffect_of_localLiftA ctx (a * ((1 : QMat) ⊗ₖ Ex1) * aᴴ) (localLiftA aᴴ) x₁ hRedA
          have hMid : ((1 : PMat) ⊗ₖ Ex1) = localLiftA ((1 : QMat) ⊗ₖ Ex1) := by
            ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
            simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
            by_cases ha12 : a1 = a2 <;> by_cases hb12 : b1 = b2 <;> simp [ha12, hb12]
          rw [hMid, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose, Matrix.conjTranspose_conjTranspose,
            ← HeadlineShadowGQFTExclusion.localLiftA_mul, ← HeadlineShadowGQFTExclusion.localLiftA_mul]
        rw [hEffA', ← hM0_at_uv 0, ← hM0_at_uv 1, hM0_sum_uv]
      have hQuv_ne : Q u v ≠ 0 := by
        have hBuv : (B₀ * mediatorSupportProj U₁) u v = B₀ u v := by
          rw [Matrix.mul_apply, Finset.sum_eq_single v]
          · simp [mediatorSupportProj, show v ∈ U₁ by simp [U₁]]
          · intro k _ hkv; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hkv]
          · simp
        rcases hQ_eq with rfl | rfl
        · simp only [Qp, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hBuv]
          simp only [mediatorSupportProj, Matrix.diagonal_apply_ne _ huv, zero_add]
          exact mul_ne_zero (by norm_num) hB0_uv_ne
        · simp only [Qm, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hBuv]
          simp only [mediatorSupportProj, Matrix.diagonal_apply_ne _ huv, zero_sub]
          exact mul_ne_zero (by norm_num) (neg_ne_zero.mpr hB0_uv_ne)
      rw [hEff_x1] at hF_diag
      exact hQuv_ne ((mul_eq_zero.mp hF_diag).resolve_left (by norm_num))
    rcases hBool 0 with ⟨h01, _⟩ | ⟨h00, _⟩ <;> rcases hBool 1 with ⟨h11, _⟩ | ⟨h10, _⟩
    · exact hDiff (h01.trans h11.symm)
    · exact hRank1_TrA Qp (Or.inl rfl) 0 (by simpa using hPull_Qp) h01 h10
    · exact hRank1_TrA Qm (Or.inr rfl) 1 (by simpa using hPull_Qm) h11 h00
    · exact hDiff (h00.trans h10.symm)
  -- Done! Either `R = Qproj E₁` (when `R (0, x₁) (0, x₁) = 1`) or `R = Qproj E₂` (when `R (0, x₁) (0, x₁) = 0`)!
  rcases hBool 0 with ⟨h01, h02⟩ | ⟨h00, h02⟩
  · left
    have h11 : R (1, x₁) (1, x₁) = 1 := hSame.symm.trans h01
    have h12 : R (1, x₂) (1, x₂) = 0 := by linear_combination hTrR 1 - h11
    ext ⟨r, i⟩ ⟨s, j⟩
    by_cases hrs : r = s
    · subst hrs
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, mediatorSupportProj, Matrix.diagonal_apply_eq]
        by_cases hi1 : i ∈ E₁
        · rw [if_pos hi1]
          rcases Finset.mem_insert.mp hi1 with rfl | hi'
          · rcases qubit_cases r with rfl | rfl <;> assumption
          · rw [Finset.mem_singleton.mp hi', ← hEdgeConst r x₁ y₁ (by simp [T, E₁]) (by simp [T, E₁]) hE1.1]
            rcases qubit_cases r with rfl | rfl <;> assumption
        · rw [if_neg hi1]
          by_cases hi2 : i ∈ E₂
          · rcases Finset.mem_insert.mp hi2 with rfl | hi'
            · rcases qubit_cases r with rfl | rfl <;> assumption
            · rw [Finset.mem_singleton.mp hi', ← hEdgeConst r x₂ y₂ (by simp [T, E₂]) (by simp [T, E₂]) hE2.1]
              rcases qubit_cases r with rfl | rfl <;> assumption
          · exact hR_entry_supp r r i i (fun h => by rcases Finset.mem_union.mp h.1 with h1 | h2 <;> [exact hi1 h1; exact hi2 h2])
      · simp only [Matrix.kroneckerMap_apply, mediatorSupportProj, Matrix.diagonal_apply_ne _ hij, mul_zero]
        rcases qubit_cases r with rfl | rfl
        · exact (hP01_P11_diag i j hij).1
        · exact (hP01_P11_diag i j hij).2
    · rw [hR_off r s hrs i j]; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hrs]
  · right
    have h11 : R (1, x₁) (1, x₁) = 0 := hSame.symm.trans h00
    have h12 : R (1, x₂) (1, x₂) = 1 := by linear_combination hTrR 1 - h11
    ext ⟨r, i⟩ ⟨s, j⟩
    by_cases hrs : r = s
    · subst hrs
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, mediatorSupportProj, Matrix.diagonal_apply_eq]
        by_cases hi2 : i ∈ E₂
        · rw [if_pos hi2]
          rcases Finset.mem_insert.mp hi2 with rfl | hi'
          · rcases qubit_cases r with rfl | rfl <;> assumption
          · rw [Finset.mem_singleton.mp hi', ← hEdgeConst r x₂ y₂ (by simp [T, E₂]) (by simp [T, E₂]) hE2.1]
            rcases qubit_cases r with rfl | rfl <;> assumption
        · rw [if_neg hi2]
          by_cases hi1 : i ∈ E₁
          · rcases Finset.mem_insert.mp hi1 with rfl | hi'
            · rcases qubit_cases r with rfl | rfl <;> assumption
            · rw [Finset.mem_singleton.mp hi', ← hEdgeConst r x₁ y₁ (by simp [T, E₁]) (by simp [T, E₁]) hE1.1]
              rcases qubit_cases r with rfl | rfl <;> assumption
          · exact hR_entry_supp r r i i (fun h => by rcases Finset.mem_union.mp h.1 with h1 | h2 <;> [exact hi1 h1; exact hi2 h2])
      · simp only [Matrix.kroneckerMap_apply, mediatorSupportProj, Matrix.diagonal_apply_ne _ hij, mul_zero]
        rcases qubit_cases r with rfl | rfl
        · exact (hP01_P11_diag i j hij).1
        · exact (hP01_P11_diag i j hij).2
    · rw [hR_off r s hrs i j]; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hrs]


end SixBirdsQGGR.Verdict.G16Cell1Dev
