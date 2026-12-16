import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1Base
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1Core
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1Isolation
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1State

/-!
# Theorem B (`∀ u ∈ U, F'.DK e3Vec u = 0`) for Whole-Cell `G16_C1_TILTED_B_V2`

Proves `r3_g16_tilted_matching_DK_zero`: for ANY `st : TiltedWordState H hH c r0 κ₀ sp W S`
(covering BOTH Branch 1 and Branch 2, BOTH `swapped = true` and `swapped = false`) on a weight-`w`
matching `S = E₁ ∪ E₂` and ANY G16 Alice gate `a` with `a * Qproj S * aᴴ = Qproj U`,
proves `∀ u ∈ U, F'.DK e3Vec u = 0`:
- **`swapped = true`:** 15-line trace identity `(Hnorm c * D_u).trace = 0` vs `(1/2) * st.ε₂ * F'.DK e3Vec u`!
- **`swapped = false`:**
  - **Theorem B1 (no isolated vertices `u ∈ U`):** `D_u|_{D} = (1/4) • P_D` vs `(μ₁/2) R₁^+ + (μ₂/2) R₂^+`,
    contradicting `μ₁ / 2 > 1 / 4`.
  - **Theorem B2 (no lower-weight 2-vertex components `U₁ = {u, v} ⊆ U`):**
    `r3_g16_matching_lower_weight_a_isolation` + `(D_u + D_v)|_D = (1/2) • P_D` + (`Y₁ 1 0 = 0` via
    `(D_u - D_v)|_D = 0`, or `Y₁ 1 0 ≠ 0` via `tiltedWordState_swappedFalse_rel_comm`) forces
    `μ₁ • R₁ + μ₂ • R₂ = (1/2) • P_+`, contradicting `μ₁ > 1/2`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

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

open private diag_comm_H_const_on_compSet Hnorm_isHermitian Hnorm_diag_zero
  Hnorm_mul_proj_right proj_mul_Hnorm_left r3_g16_tiltedB_slice_decomp from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1Base
open private EdgePair from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Stabilizer
open private largeWeight from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16MixedEqB
open private qubit_cases from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AllLargeClose
open private e3Vec from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ActualBobOrbit
open private wproj_eq_localLiftA from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16W3OrbitClose
open private graphAdj_elim from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16UncondClose

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "PMat" => CMatrix Path Path
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation "WMat" => CMatrix (Whole M) (Whole M)
local notation:max "Qproj " S:arg => ((1 : QMat) ⊗ₖ mediatorSupportProj S)
local notation:max "Wproj " S:arg => ((1 : PMat) ⊗ₖ mediatorSupportProj S)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Elementary `2D` PSD inequality: if `c₁ • |v₁⟩⟨v₁| + c₂ • |v₂⟩⟨v₂| = α • P_s` on `D`
where `v₁` is a unit vector in `range(P_s)` (`P_s *ᵥ v₁ = v₁`), `c₂ ≥ 0`, and `c₁ > α`, then `False`! -/
private lemma r3_g16_rank1_convex_contra
    (D : Finset M) (P_s : CMatrix M M) {c₁ c₂ α : ℝ} (hc₂ : 0 ≤ c₂) (hGt : α < c₁)
    (v₁ v₂ : M → ℂ)
    (hv₁_n : ∑ i ∈ D, Complex.normSq (v₁ i) = 1)
    (hv₁_P : ∀ i ∈ D, (∑ j ∈ D, P_s i j * v₁ j) = v₁ i)
    (hEq : ∀ i ∈ D, ∀ j ∈ D,
      (c₁ : ℂ) * (v₁ i * star (v₁ j)) + (c₂ : ℂ) * (v₂ i * star (v₂ j)) = (α : ℂ) * P_s i j) :
    False := by
  -- Evaluate the quadratic form `⟨v₁, (LHS) v₁⟩ = ⟨v₁, (RHS) v₁⟩`!
  have hQuad : ∑ i ∈ D, ∑ j ∈ D, star (v₁ i) *
      ((c₁ : ℂ) * (v₁ i * star (v₁ j)) + (c₂ : ℂ) * (v₂ i * star (v₂ j))) * v₁ j =
      ∑ i ∈ D, ∑ j ∈ D, star (v₁ i) * ((α : ℂ) * P_s i j) * v₁ j := by
    apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj; rw [hEq i hi j hj]
  have hInner1 : ∑ i ∈ D, star (v₁ i) * v₁ i = 1 := by
    have h : ∑ i ∈ D, star (v₁ i) * v₁ i = ((∑ i ∈ D, Complex.normSq (v₁ i) : ℝ) : ℂ) := by
      push_cast; apply Finset.sum_congr rfl; intro i _; rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [h, hv₁_n]; simp
  set z : ℂ := ∑ j ∈ D, star (v₂ j) * v₁ j
  have hLHS : ∑ i ∈ D, ∑ j ∈ D, star (v₁ i) *
      ((c₁ : ℂ) * (v₁ i * star (v₁ j)) + (c₂ : ℂ) * (v₂ i * star (v₂ j))) * v₁ j =
      (c₁ : ℂ) + (c₂ : ℂ) * (Complex.normSq z : ℂ) := by
    have hSplit : ∀ i ∈ D, ∀ j ∈ D,
        star (v₁ i) * ((c₁ : ℂ) * (v₁ i * star (v₁ j)) + (c₂ : ℂ) * (v₂ i * star (v₂ j))) * v₁ j =
        (c₁ : ℂ) * ((star (v₁ i) * v₁ i) * (star (v₁ j) * v₁ j)) +
        (c₂ : ℂ) * ((star (v₁ i) * v₂ i) * (star (v₂ j) * v₁ j)) := by
      intro i _ j _; ring
    calc ∑ i ∈ D, ∑ j ∈ D, star (v₁ i) * ((c₁ : ℂ) * (v₁ i * star (v₁ j)) + (c₂ : ℂ) * (v₂ i * star (v₂ j))) * v₁ j
        = (c₁ : ℂ) * ((∑ i ∈ D, star (v₁ i) * v₁ i) * (∑ j ∈ D, star (v₁ j) * v₁ j)) +
          (c₂ : ℂ) * ((∑ i ∈ D, star (v₁ i) * v₂ i) * (∑ j ∈ D, star (v₂ j) * v₁ j)) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj; exact hSplit i hi j hj
      _ = (c₁ : ℂ) + (c₂ : ℂ) * (star z * z) := by
            rw [hInner1, mul_one, mul_one]
            congr 2; simp only [z, star_sum, star_mul', star_star]; congr 1
            apply Finset.sum_congr rfl; intro i _; ring
      _ = (c₁ : ℂ) + (c₂ : ℂ) * (Complex.normSq z : ℂ) := by
            rw [Complex.star_def, mul_comm (starRingEnd ℂ z) z, Complex.mul_conj]
  have hRHS : ∑ i ∈ D, ∑ j ∈ D, star (v₁ i) * ((α : ℂ) * P_s i j) * v₁ j = (α : ℂ) := by
    calc ∑ i ∈ D, ∑ j ∈ D, star (v₁ i) * ((α : ℂ) * P_s i j) * v₁ j
        = (α : ℂ) * ∑ i ∈ D, star (v₁ i) * (∑ j ∈ D, P_s i j * v₁ j) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ = (α : ℂ) * ∑ i ∈ D, star (v₁ i) * v₁ i := by
            congr 1; apply Finset.sum_congr rfl; intro i hi; rw [hv₁_P i hi]
      _ = (α : ℂ) := by rw [hInner1, mul_one]
  rw [hLHS, hRHS] at hQuad
  have hRe := congrArg Complex.re hQuad
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hRe
  nlinarith [Complex.normSq_nonneg z]

/-- **Theorem B (`∀ u ∈ U, F'.DK e3Vec u = 0`) Across 100% of `G16_C1_TILTED_B_V2`:**
Works uniformly for BOTH Branch 1 and Branch 2, BOTH `swapped = true` and `swapped = false`! -/
theorem r3_g16_tilted_matching_DK_zero
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card) (r0 : M) (hr0 : r0 ∈ compSet H hH c)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (κ₀ : ℝ) (hκ₀_sq : ((κ₀ : ℂ) ^ 2) * largeWeight H hH c r0 = 1)
    (sp : TiltedBSpectral (reducedA_r3 ctx.swap.ω.matrix))
    (hS12_ne : sliceA_r3 ctx.ω.matrix sp.E₁₂ ≠ 0)
    (hS12_00 : sliceA_r3 ctx.ω.matrix sp.E₁₂ 0 0 = 0)
    (hS12_11 : sliceA_r3 ctx.ω.matrix sp.E₁₂ 1 1 = 0)
    (W : WMat) (hW : W ∈ ctx.G)
    (x₁ y₁ x₂ y₂ : M)
    (hE1 : EdgePair H hH (largeWeight H hH c r0) x₁ y₁)
    (hE2 : EdgePair H hH (largeWeight H hH c r0) x₂ y₂)
    (hNeComp : compOf H hH x₁ ≠ compOf H hH x₂)
    (st : TiltedWordState H hH c r0 κ₀ sp W (({x₁, y₁} : Finset M) ∪ {x₂, y₂}))
    (a : Gate) (ha : localLiftA a ∈ ctx.G)
    (hA : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1)
    (U : Finset M) (hPushU : a * Qproj (({x₁, y₁} : Finset M) ∪ {x₂, y₂}) * aᴴ = Qproj U) :
    let ha' : localLiftA aᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ ha
    ∀ u ∈ U, (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice aᴴ ha').1.DK e3Vec u = 0 := by
  dsimp only
  set D := compSet H hH c
  set E₁ : Finset M := {x₁, y₁}
  set E₂ : Finset M := {x₂, y₂}
  set S : Finset M := E₁ ∪ E₂
  set Kc := Hnorm H κ₀ D
  set Ks := Hnorm H κ₀ S
  have hc4 : D.card = 4 := (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG).1
  have hκ₀_ne : κ₀ ≠ 0 := by intro h0; rw [h0] at hκ₀_sq; norm_num at hκ₀_sq
  have hκ₀C : (κ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ₀_ne
  have hKc_sq : Kc * Kc = mediatorSupportProj D :=
    r3_g16_Hnorm_sq_good4 ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0 g hg hG κ₀ hκ₀_sq D (Or.inl ⟨c, hc, rfl⟩)
  have haL : aᴴ * a = 1 := localLiftA_unitary_left a (ctx.hG_unit _ ha).1
  have haR : a * aᴴ = 1 := localLiftA_unitary_right a (ctx.hG_unit _ ha).2
  have ha' : localLiftA aᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ ha
  let F' := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice aᴴ ha').1
  let B₀ : CMatrix M M := (1 / 2 : ℂ) • (mediatorSupportProj U *
    (Matrix.diagonal (fun i => (F'.DK e3Vec i : ℂ)) + (F'.cK e3Vec : ℂ) • H) * mediatorSupportProj U)
  obtain ⟨hUcard, hUclosed, hB0_herm, hB0_sq, hSqW, hZ_B0, s', hs', hH_Z⟩ :=
    r3_g16_matching_B0_push ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0 κ₀ hκ₀_sq a ha hA
      x₁ y₁ x₂ y₂ hE1 hE2 hNeComp U hPushU
  have hDec := r3_g16_tiltedB_slice_decomp ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG sp
  dsimp only at hDec
  set W_next : WMat := localLiftA a * W
  have hWn_mem : W_next ∈ ctx.G := ctx.hG_mul _ ha _ hW
  have hWn_L : W_nextᴴ * W_next = 1 := (ctx.hG_unit _ hWn_mem).1
  have hWn_move : W_next * Wproj D * W_nextᴴ = Wproj U := by
    calc W_next * Wproj D * W_nextᴴ
        = localLiftA a * (W * Wproj D * Wᴴ) * (localLiftA a)ᴴ := by
            simp only [W_next, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = localLiftA a * localLiftA (Qproj S) * localLiftA aᴴ := by
            rw [st.hMove, wproj_eq_localLiftA, ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
      _ = Wproj U := by
            rw [HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul,
              hPushU, ← wproj_eq_localLiftA]
  have hWn_decomp : W_next * Wproj D =
      (embedB (a * st.K₁) (st.U_B * sp.P₁) + embedB (a * st.K₂) (st.U_B * sp.P₂)) * Wproj D := by
    calc W_next * Wproj D = localLiftA a * (W * Wproj D) := by simp only [W_next, Matrix.mul_assoc]
      _ = embedB a 1 * ((embedB st.K₁ (st.U_B * sp.P₁) + embedB st.K₂ (st.U_B * sp.P₂)) * Wproj D) := by
            rw [localLiftA_eq_embedB, st.hDecomp]
      _ = _ := by simp only [← Matrix.mul_assoc, Matrix.mul_add, embedB_mul, Matrix.one_mul]
  -- Shared fact: for EVERY `u ∈ U`, `D_u := compressedEffect ctx.ω.matrix W_next u` is supported on `D` AND DIAGONAL!
  have hDu_supp (u : M) (hu : u ∈ U) (i j : M) (hNot : i ∉ D ∨ j ∉ D) :
      compressedEffect ctx.ω.matrix W_next u i j = 0 := by
    have hSandU : Wproj U * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * Wproj U =
        ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      congr 1; ext x y; rw [Matrix.mul_apply, Finset.sum_eq_single y]
      · rw [Matrix.mul_apply, Finset.sum_eq_single x]
        · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, Matrix.single_apply]
          by_cases hx : x = u
          · subst hx; by_cases hy : y = x
            · subst hy; simp [hu]
            · simp [Ne.symm hy]
          · simp [Ne.symm hx]
        · intro k _ hkx; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hkx)]
        · simp
      · intro k _ hky; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hky]
      · simp
    have hSandD : W_nextᴴ * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * W_next =
        Wproj D * (W_nextᴴ * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * W_next) * Wproj D := by
      have hInter : W_nextᴴ * Wproj U = Wproj D * W_nextᴴ := by
        calc W_nextᴴ * Wproj U = W_nextᴴ * (W_next * Wproj D * W_nextᴴ) := by rw [← hWn_move]
          _ = Wproj D * W_nextᴴ := by simp only [← Matrix.mul_assoc, hWn_L, Matrix.one_mul]
      have hInter2 : Wproj U * W_next = W_next * Wproj D := by
        calc Wproj U * W_next = (W_next * Wproj D * W_nextᴴ) * W_next := by rw [← hWn_move]
          _ = W_next * Wproj D := by simp only [Matrix.mul_assoc, hWn_L, Matrix.mul_one]
      calc W_nextᴴ * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * W_next
          = W_nextᴴ * (Wproj U * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * Wproj U) * W_next := by rw [hSandU]
        _ = (W_nextᴴ * Wproj U) * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (Wproj U * W_next) := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [hInter, hInter2]; simp only [Matrix.mul_assoc]
    simp only [compressedEffect]
    rw [hSandD]
    apply Finset.sum_eq_zero; intro p _; apply Finset.sum_eq_zero; intro q _
    have hZero : (Wproj D * (W_nextᴴ * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * W_next) * Wproj D) (q, i) (p, j) = 0 := by
      rcases hNot with hi | hj
      · rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
        · rw [Finset.sum_eq_single i]
          · simp [mediatorSupportProj, hi, Matrix.kroneckerMap_apply]
          · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
          · simp
        · intro r _ hrq; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hrq)])
        · simp
      · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single j]
          · simp [mediatorSupportProj, hj, Matrix.kroneckerMap_apply]
          · intro k _ hkj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkj]
          · simp
        · intro r _ hrp; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hrp])
        · simp
    rw [hZero, mul_zero]
  have hx1_notD : x₁ ∉ D := by
    intro hx1D
    have hEq : compOf H hH x₁ = c := (Finset.mem_filter.mp hx1D).2
    have hCard := congrArg Finset.card hE1.2.1
    rw [hEq, hc4, Finset.card_pair (fun h => hE1.1 (by rw [h]; exact hDiag y₁))] at hCard
    omega
  have hDu_diag (u : M) (hu : u ∈ U) (i j : M) (hij : i ≠ j) :
      compressedEffect ctx.ω.matrix W_next u i j = 0 := by
    obtain ⟨d_r, c_r, hEq⟩ := compressedEffect_in_L_real ctx H hH hDiag hNe hKern W_next hWn_mem u
    have hxy1 : x₁ ≠ y₁ := fun h => hE1.1 (by rw [h]; exact hDiag y₁)
    have hAt := congrFun (congrFun hEq x₁) y₁
    rw [hDu_supp u hu x₁ y₁ (Or.inl hx1_notD)] at hAt
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hxy1, zero_add, Matrix.smul_apply, smul_eq_mul] at hAt
    have hcr0 : (c_r : ℂ) = 0 := (mul_eq_zero.mp hAt.symm).resolve_right hE1.1
    have hAtij := congrFun (congrFun hEq i) j
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add, Matrix.smul_apply, smul_eq_mul,
      hcr0, zero_mul] at hAtij
    exact hAtij
  -- Split on `st.swapped`:
  cases hSw : st.swapped
  · -- =========================================================================
    -- CASE 1: `st.swapped = false` (Theorems B1 & B2)
    -- =========================================================================
    have hZ := st.hZ_conj; rw [hSw] at hZ; simp only [Bool.false_eq_true, if_false] at hZ
    have hHc := st.hH_conj; rw [hSw] at hHc; simp only [Bool.false_eq_true, if_false] at hHc
    let Kof (k : Qubit) : Gate := if k = 0 then st.K₁ else st.K₂
    have hKL (k : Qubit) : (Kof k)ᴴ * Kof k = 1 := by rcases qubit_cases k with rfl | rfl; exact st.hK₁_L; exact st.hK₂_L
    have hKR (k : Qubit) : Kof k * (Kof k)ᴴ = 1 := mul_eq_one_comm.mp (hKL k)
    have hKMove (k : Qubit) : Kof k * Qproj D * (Kof k)ᴴ = Qproj S := by
      rcases qubit_cases k with rfl | rfl; exact st.hK₁_move; exact st.hK₂_move
    have hKZ (k : Qubit) : Kof k * (pauliZ ⊗ₖ mediatorSupportProj D) * (Kof k)ᴴ =
        st.ε₁ • (pauliZ ⊗ₖ mediatorSupportProj S) := by
      rcases qubit_cases k with rfl | rfl; exact hZ.1; exact hZ.2
    have hKH (k : Qubit) : Kof k * ((1 : QMat) ⊗ₖ Kc) * (Kof k)ᴴ = st.ε₂ • ((1 : QMat) ⊗ₖ Ks) := by
      rcases qubit_cases k with rfl | rfl; exact hHc.1; exact hHc.2
    -- Helper: for ANY `u ∈ U`, `D_u` commutes with `Kc`, hence `D_u` is a scalar multiple of `mediatorSupportProj D`!
    have hDu_scalar (u : M) (hu : u ∈ U) :
        ∃ α : ℂ, ∀ i j, compressedEffect ctx.ω.matrix W_next u i j = α * mediatorSupportProj D i j := by
      -- `X_k := (a * K_k)ᴴ * (1_A ⊗ |u⟩⟨u|) * (a * K_k)` commutes with `1_A ⊗ Kc`!
      have hComm_Xk (k : Qubit) :
          let Xk := (a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)
          Xk * ((1 : QMat) ⊗ₖ Kc) = ((1 : QMat) ⊗ₖ Kc) * Xk := by
        dsimp only
        have h1 : (a * Kof k) * ((1 : QMat) ⊗ₖ Kc) * (a * Kof k)ᴴ =
            (st.ε₂ * s') • (pauliZ ⊗ₖ mediatorSupportProj U) := by
          calc (a * Kof k) * ((1 : QMat) ⊗ₖ Kc) * (a * Kof k)ᴴ
              = a * (Kof k * ((1 : QMat) ⊗ₖ Kc) * (Kof k)ᴴ) * aᴴ := by
                  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = st.ε₂ • (a * ((1 : QMat) ⊗ₖ Ks) * aᴴ) := by
                  rw [hKH k, Matrix.mul_smul, Matrix.smul_mul]
            _ = (st.ε₂ * s') • (pauliZ ⊗ₖ mediatorSupportProj U) := by
                  rw [hH_Z, smul_smul]
        have hComm_U : ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (pauliZ ⊗ₖ mediatorSupportProj U) =
            (pauliZ ⊗ₖ mediatorSupportProj U) * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
          congr 1; ext i j
          rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single j, Finset.sum_eq_single i]
          · simp only [Matrix.single_apply, mediatorSupportProj, Matrix.diagonal_apply_eq]
            by_cases hi : u = i
            · subst hi; by_cases hj : u = j
              · subst hj; simp [hu]
              · simp [hj]
            · simp [hi]
          · intro m _ hmi; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hmi)]
          · simp
          · intro m _ hmj; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hmj]
          · simp
        have hUnitL : (a * Kof k)ᴴ * (a * Kof k) = 1 := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul, hKL k]
        have h2 : (a * Kof k) * ((1 : QMat) ⊗ₖ Kc) =
            ((st.ε₂ * s') • (pauliZ ⊗ₖ mediatorSupportProj U)) * (a * Kof k) := by
          calc (a * Kof k) * ((1 : QMat) ⊗ₖ Kc)
              = ((a * Kof k) * ((1 : QMat) ⊗ₖ Kc) * (a * Kof k)ᴴ) * (a * Kof k) := by
                  simp only [Matrix.mul_assoc, hUnitL, Matrix.mul_one]
            _ = _ := by rw [h1]
        have h3 : ((1 : QMat) ⊗ₖ Kc) * (a * Kof k)ᴴ =
            (a * Kof k)ᴴ * ((st.ε₂ * s') • (pauliZ ⊗ₖ mediatorSupportProj U)) := by
          calc ((1 : QMat) ⊗ₖ Kc) * (a * Kof k)ᴴ
              = (a * Kof k)ᴴ * ((a * Kof k) * ((1 : QMat) ⊗ₖ Kc) * (a * Kof k)ᴴ) := by
                  simp only [← Matrix.mul_assoc, hUnitL, Matrix.one_mul]
            _ = _ := by rw [h1]
        calc (a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k) * ((1 : QMat) ⊗ₖ Kc)
            = (a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) *
                (((st.ε₂ * s') • (pauliZ ⊗ₖ mediatorSupportProj U)) * (a * Kof k)) := by
                  rw [Matrix.mul_assoc _ (a * Kof k), h2]
          _ = (st.ε₂ * s') • ((a * Kof k)ᴴ * (((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) *
                (pauliZ ⊗ₖ mediatorSupportProj U)) * (a * Kof k)) := by
                  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
          _ = (st.ε₂ * s') • ((a * Kof k)ᴴ * ((pauliZ ⊗ₖ mediatorSupportProj U) *
                ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ))) * (a * Kof k)) := by rw [hComm_U]
          _ = ((a * Kof k)ᴴ * ((st.ε₂ * s') • (pauliZ ⊗ₖ mediatorSupportProj U))) *
                ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k) := by
                  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
          _ = ((1 : QMat) ⊗ₖ Kc) * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) := by
                  rw [← h3]; simp only [Matrix.mul_assoc]
      -- Therefore `compressedEffect ω W_next u` commutes with `Kc` (and hence with `H` on `D`)!
      have hComm_Du : ∀ i ∈ D, ∀ j ∈ D,
          compressedEffect ctx.ω.matrix W_next u i i * H i j =
          H i j * compressedEffect ctx.ω.matrix W_next u j j := by
        intro i hi j hj
        by_cases hij : i = j
        · subst hij; ring
        · have hCommEntry : (∑ m ∈ D, compressedEffect ctx.ω.matrix W_next u i m * Kc m j) =
              ∑ m ∈ D, Kc i m * compressedEffect ctx.ω.matrix W_next u m j := by
            have hL : (∑ m ∈ D, compressedEffect ctx.ω.matrix W_next u i m * Kc m j) =
                (∑ a₁ : Qubit, ∑ a₂ : Qubit, sliceA_r3 ctx.ω.matrix sp.P₁ a₁ a₂ *
                  (((a * st.K₁)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * st.K₁)) * ((1 : QMat) ⊗ₖ Kc)) (a₂, i) (a₁, j)) +
                (∑ a₁ : Qubit, ∑ a₂ : Qubit, sliceA_r3 ctx.ω.matrix sp.P₂ a₁ a₂ *
                  (((a * st.K₂)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * st.K₂)) * ((1 : QMat) ⊗ₖ Kc)) (a₂, i) (a₁, j)) := by
              have hMul (X : Gate) (a₂ a₁ : Qubit) :
                  (X * ((1 : QMat) ⊗ₖ Kc)) (a₂, i) (a₁, j) = ∑ m ∈ D, X (a₂, i) (a₁, m) * Kc m j := by
                rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a₁, ← Finset.sum_subset (Finset.subset_univ D)]
                · apply Finset.sum_congr rfl; intro m _; simp [Matrix.kroneckerMap_apply]
                · intro m _ hm; simp [Kc, Hnorm, Matrix.kroneckerMap_apply, hm]
                · intro q _ hqa; exact Finset.sum_eq_zero (fun m _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqa])
                · simp
              simp_rw [hMul, Finset.mul_sum]
              calc ∑ m ∈ D, compressedEffect ctx.ω.matrix W_next u i m * Kc m j
                  = ∑ m ∈ D,
                      ((∑ a₁ : Qubit, ∑ a₂ : Qubit, sliceA_r3 ctx.ω.matrix sp.P₁ a₁ a₂ *
                        ((a * st.K₁)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * st.K₁)) (a₂, i) (a₁, m)) * Kc m j +
                       (∑ a₁ : Qubit, ∑ a₂ : Qubit, sliceA_r3 ctx.ω.matrix sp.P₂ a₁ a₂ *
                        ((a * st.K₂)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * st.K₂)) (a₂, i) (a₁, m)) * Kc m j) := by
                        apply Finset.sum_congr rfl; intro m hm
                        rw [tiltedWordState_pop_fwd_general ctx.ω.matrix D sp W_next (a * st.K₁) (a * st.K₂) st.U_B st.hUB_L hWn_decomp u i m hi hm, add_mul]
                _ = _ := by
                      have hSwap (f : Qubit → Qubit → M → ℂ) (g : Qubit → Qubit → ℂ) :
                          ∑ m ∈ D, (∑ a₁ : Qubit, ∑ a₂ : Qubit, g a₁ a₂ * f a₁ a₂ m) * Kc m j =
                          ∑ a₁ : Qubit, ∑ a₂ : Qubit, ∑ m ∈ D, g a₁ a₂ * (f a₁ a₂ m * Kc m j) := by
                        simp only [Fin.sum_univ_two, add_mul, Finset.sum_add_distrib]
                        have h1 (a₁ a₂ : Qubit) : ∑ m ∈ D, (g a₁ a₂ * f a₁ a₂ m) * Kc m j =
                            ∑ m ∈ D, g a₁ a₂ * (f a₁ a₂ m * Kc m j) :=
                          Finset.sum_congr rfl fun m _ => by ring
                        rw [h1 0 0, h1 0 1, h1 1 0, h1 1 1]
                      rw [Finset.sum_add_distrib, hSwap, hSwap]
            have hR : (∑ m ∈ D, Kc i m * compressedEffect ctx.ω.matrix W_next u m j) =
                (∑ a₁ : Qubit, ∑ a₂ : Qubit, sliceA_r3 ctx.ω.matrix sp.P₁ a₁ a₂ *
                  (((1 : QMat) ⊗ₖ Kc) * ((a * st.K₁)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * st.K₁))) (a₂, i) (a₁, j)) +
                (∑ a₁ : Qubit, ∑ a₂ : Qubit, sliceA_r3 ctx.ω.matrix sp.P₂ a₁ a₂ *
                  (((1 : QMat) ⊗ₖ Kc) * ((a * st.K₂)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * st.K₂))) (a₂, i) (a₁, j)) := by
              have hMul (X : Gate) (a₂ a₁ : Qubit) :
                  (((1 : QMat) ⊗ₖ Kc) * X) (a₂, i) (a₁, j) = ∑ m ∈ D, Kc i m * X (a₂, m) (a₁, j) := by
                rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a₂, ← Finset.sum_subset (Finset.subset_univ D)]
                · apply Finset.sum_congr rfl; intro m _; simp [Matrix.kroneckerMap_apply]
                · intro m _ hm; simp [Kc, Hnorm, Matrix.kroneckerMap_apply, hm]
                · intro q _ hqa; exact Finset.sum_eq_zero (fun m _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqa)])
                · simp
              simp_rw [hMul, Finset.mul_sum]
              calc ∑ m ∈ D, Kc i m * compressedEffect ctx.ω.matrix W_next u m j
                  = ∑ m ∈ D,
                      (Kc i m * (∑ a₁ : Qubit, ∑ a₂ : Qubit, sliceA_r3 ctx.ω.matrix sp.P₁ a₁ a₂ *
                        ((a * st.K₁)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * st.K₁)) (a₂, m) (a₁, j)) +
                       Kc i m * (∑ a₁ : Qubit, ∑ a₂ : Qubit, sliceA_r3 ctx.ω.matrix sp.P₂ a₁ a₂ *
                        ((a * st.K₂)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * st.K₂)) (a₂, m) (a₁, j))) := by
                        apply Finset.sum_congr rfl; intro m hm
                        rw [tiltedWordState_pop_fwd_general ctx.ω.matrix D sp W_next (a * st.K₁) (a * st.K₂) st.U_B st.hUB_L hWn_decomp u m j hm hj, mul_add]
                _ = _ := by
                      have hSwap (f : Qubit → Qubit → M → ℂ) (g : Qubit → Qubit → ℂ) :
                          ∑ m ∈ D, Kc i m * (∑ a₁ : Qubit, ∑ a₂ : Qubit, g a₁ a₂ * f a₁ a₂ m) =
                          ∑ a₁ : Qubit, ∑ a₂ : Qubit, ∑ m ∈ D, g a₁ a₂ * (Kc i m * f a₁ a₂ m) := by
                        simp only [Fin.sum_univ_two, mul_add, Finset.sum_add_distrib]
                        have h1 (a₁ a₂ : Qubit) : ∑ m ∈ D, Kc i m * (g a₁ a₂ * f a₁ a₂ m) =
                            ∑ m ∈ D, g a₁ a₂ * (Kc i m * f a₁ a₂ m) :=
                          Finset.sum_congr rfl fun m _ => by ring
                        rw [h1 0 0, h1 0 1, h1 1 0, h1 1 1]
                      rw [Finset.sum_add_distrib, hSwap, hSwap]
            rw [hL, hR]
            have hc0 := hComm_Xk 0; have hc1 := hComm_Xk 1
            dsimp only [Kof] at hc0 hc1
            simp only [if_true, show (1 : Qubit) ≠ 0 by decide, if_false] at hc0 hc1
            rw [hc0, hc1]
          rw [Finset.sum_eq_single i, Finset.sum_eq_single j] at hCommEntry
          · simp only [Kc, Hnorm, hi, hj, and_self, if_true] at hCommEntry
            apply mul_left_cancel₀ hκ₀C; linear_combination hCommEntry
          · intro m _ hmj; rw [hDu_diag u hu m j hmj, mul_zero]
          · intro hnj; exact absurd hj hnj
          · intro m _ hmi; rw [hDu_diag u hu i m (Ne.symm hmi), zero_mul]
          · intro hni; exact absurd hi hni
      refine ⟨compressedEffect ctx.ω.matrix W_next u r0 r0, fun i j => ?_⟩
      by_cases hi : i ∈ D
      · by_cases hij : i = j
        · subst hij
          simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, hi, if_true, mul_one]
          exact (diag_comm_H_const_on_compSet H hH c (fun k => compressedEffect ctx.ω.matrix W_next u k k)
            hComm_Du hr0 hi).symm
        · simp only [mediatorSupportProj, Matrix.diagonal_apply_ne _ hij, mul_zero]
          exact hDu_diag u hu i j hij
      · rw [hDu_supp u hu i j (Or.inl hi)]
        simp [mediatorSupportProj, Matrix.diagonal_apply, hi]
    -- Define the `V_+` projector `P_plus := (1/2) (P_D + Kc)` on `D`!
    let P_plus : CMatrix M M := (1 / 2 : ℂ) • (mediatorSupportProj D + Kc)
    -- Define the Site-A diagonal blocks `blk k r` of `K_k`:
    let blk (k r : Qubit) : CMatrix M M := fun i j =>
      if i ∈ S ∧ j ∈ D then Kof k (r, i) (inQubit st.ε₁ r, j) else 0
    have hBlk_K (k r : Qubit) (i j : M) (hj : j ∈ D) :
        ∀ s : Qubit, Kof k (r, i) (s, j) = if s = inQubit st.ε₁ r then blk k r i j else 0 := by
      intro s; by_cases hs : s = inQubit st.ε₁ r
      · subst hs; rw [if_pos rfl]
        by_cases hi : i ∈ S
        · simp [blk, hi, hj]
        · simp only [blk, hi, false_and, if_false]
          have hInterP : Kof k * Qproj D = Qproj S * Kof k := by
            calc Kof k * Qproj D = (Kof k * Qproj D * (Kof k)ᴴ) * Kof k := by simp only [Matrix.mul_assoc, hKL k, Matrix.mul_one]
              _ = Qproj S * Kof k := by rw [hKMove k]
          have h := congrFun (congrFun hInterP (r, i)) (inQubit st.ε₁ r, j)
          have h1 : (Kof k * Qproj D) (r, i) (inQubit st.ε₁ r, j) = Kof k (r, i) (inQubit st.ε₁ r, j) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (inQubit st.ε₁ r)]
            · rw [Finset.sum_eq_single j]
              · simp [mediatorSupportProj, hj, Matrix.kroneckerMap_apply]
              · intro t _ htj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ htj]
              · simp
            · intro q _ hqr; exact Finset.sum_eq_zero (fun t _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqr])
            · simp
          have h2 : (Qproj S * Kof k) (r, i) (inQubit st.ε₁ r, j) = 0 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
            · rw [Finset.sum_eq_single i]
              · simp [mediatorSupportProj, hi, Matrix.kroneckerMap_apply]
              · intro t _ hti; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hti)]
              · simp
            · intro q _ hqr; exact Finset.sum_eq_zero (fun t _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
            · simp
          rw [h1, h2] at h; exact h
      · rw [if_neg hs]
        exact swappedFalse_K_entry_zero (Kof k) (hKL k) (hKMove k) st.ε₁ st.hε₁ (hKZ k) r s hs i j hj
    -- Now prove `∀ u ∈ U, F'.DK e3Vec u = 0` by contradiction!
    intro u hu; by_contra hdu_ne
    -- Component `U₁ := compSet H hH (compOf H hH u) ⊆ U`!
    set U₁ := compSet H hH (compOf H hH u)
    have huU1 : u ∈ U₁ := by simp [U₁, compSet]
    have hU1_sub : U₁ ⊆ U := by
      intro w hw
      have hPath := (compOf_eq_iff H hH u w).mp (Finset.mem_filter.mp hw).2.symm
      have hStay : ∀ {k : M}, Relation.ReflTransGen (graphAdj H) u k → k ∈ U := by
        intro k hP; induction hP with
        | refl => exact hu
        | @tail x y _ hxy ih => by_contra hy; exact (graphAdj_elim H hxy).2 (hUclosed x ih y hy)
      exact hStay hPath
    have hU1_closed : ∀ m ∈ U₁, ∀ n ∉ U₁, H m n = 0 := by
      intro m hm n hn; apply H_eq_zero_across_comp H hH; intro hEq
      have hmC : compOf H hH m = compOf H hH u := (Finset.mem_filter.mp hm).2
      exact hn (by simp [U₁, compSet, ← hEq, hmC])
    -- Could `3 ≤ U₁.card`? No: then `U₁ = U`, `largeWeight = w`, so `(B₀ * B₀) u u = (d_u/2)^2 + 1 = 1` forces `d_u = 0`!
    have hU1_le2 : U₁.card ≤ 2 := by
      by_contra hGe3; push_neg at hGe3
      have hCard4 := (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice (compOf H hH u) hGe3 g hg hG).1
      have hU1_eq : U₁ = U := Finset.eq_of_subset_of_card_le hU1_sub (by dsimp only [U₁]; omega)
      have hSq_u := r3_g16_cK_e3_sq_mul_largeWeight ctx H hH hDiag hNe hKern hSlice hr (compOf H hH u) hGe3 u huU1 g hg hG
      have hSq_c := r3_g16_cK_e3_sq_mul_largeWeight ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0 g hg hG
      dsimp only at hSq_u hSq_c
      have hW_eq : largeWeight H hH (compOf H hH u) u = largeWeight H hH c r0 := by
        have hcK_ne : (((r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1.cK e3Vec / 2 : ℝ) : ℂ) ^ 2 ≠ 0 := by
          intro hz; rw [hz, zero_mul] at hSq_c; exact zero_ne_one hSq_c
        exact mul_left_cancel₀ hcK_ne (hSq_u.trans hSq_c.symm)
      have hB0_uu : (B₀ * B₀) u u = 1 := by
        rw [hB0_sq]; simp [mediatorSupportProj, hu]
      have hB0_entry (j : M) : B₀ u j = if j = u then ((F'.DK e3Vec u / 2 : ℝ) : ℂ) else if j ∈ U then ((F'.cK e3Vec / 2 : ℝ) : ℂ) * H u j else 0 := by
        simp only [B₀, Matrix.smul_apply, smul_eq_mul]
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · rw [Matrix.mul_apply, Finset.sum_eq_single u]
          · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, hu, if_true, one_mul, Matrix.add_apply,
              Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
            by_cases hju : j = u
            · subst hju; simp [hu, hDiag]; ring
            · by_cases hjU : j ∈ U
              · simp [hju, Ne.symm hju, hjU]; ring
              · simp [hju, hjU]
          · intro k _ hku; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hku)]
          · simp
        · intro k _ hkj; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hkj]
        · simp
      rw [Matrix.mul_apply] at hB0_uu
      have hExpand : ∑ k : M, B₀ u k * B₀ k u = (((F'.DK e3Vec u / 2 : ℝ) : ℂ) ^ 2) +
          (((F'.cK e3Vec / 2 : ℝ) : ℂ) ^ 2) * largeWeight H hH (compOf H hH u) u := by
        have hSym (k : M) : B₀ k u = star (B₀ u k) := (congrFun (congrFun hB0_herm.eq k) u).symm
        rw [← Finset.add_sum_erase Finset.univ (fun k => B₀ u k * B₀ k u) (Finset.mem_univ u)]
        congr 1
        · rw [hB0_entry u, if_pos rfl]; ring
        · dsimp only [largeWeight]
          rw [sq (mediatorSupportProj (compSet H hH (compOf H hH u)) * H * mediatorSupportProj (compSet H hH (compOf H hH u))),
            Matrix.mul_apply, Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
          have hSelf0 : (mediatorSupportProj U₁ * H * mediatorSupportProj U₁) u u *
              (mediatorSupportProj U₁ * H * mediatorSupportProj U₁) u u = 0 := by
            have hM : (mediatorSupportProj U₁ * H * mediatorSupportProj U₁) u u = 0 := by
              rw [Matrix.mul_apply, Finset.sum_eq_single u]
              · rw [Matrix.mul_apply, Finset.sum_eq_single u]
                · simp [mediatorSupportProj, huU1, hDiag]
                · intro t _ htu; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm htu)]
                · simp
              · intro t _ htu; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ htu]
              · simp
            rw [hM, zero_mul]
          rw [hSelf0, mul_zero, zero_add]
          apply Finset.sum_congr rfl; intro k hk
          have hku : k ≠ u := (Finset.mem_erase.mp hk).1
          rw [hB0_entry k, if_neg hku, hSym k, hB0_entry k, if_neg hku]
          have hM1 : (mediatorSupportProj U₁ * H * mediatorSupportProj U₁) u k = if k ∈ U then H u k else 0 := by
            rw [hU1_eq, Matrix.mul_apply, Finset.sum_eq_single k]
            · rw [Matrix.mul_apply, Finset.sum_eq_single u]
              · by_cases hkU : k ∈ U <;> simp [mediatorSupportProj, hu, hkU]
              · intro t _ htu; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm htu)]
              · simp
            · intro t _ htk; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ htk]
            · simp
          have hM2 : (mediatorSupportProj U₁ * H * mediatorSupportProj U₁) k u = if k ∈ U then H k u else 0 := by
            rw [hU1_eq, Matrix.mul_apply, Finset.sum_eq_single u]
            · rw [Matrix.mul_apply, Finset.sum_eq_single k]
              · by_cases hkU : k ∈ U <;> simp [mediatorSupportProj, hu, hkU]
              · intro t _ htk; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm htk)]
              · simp
            · intro t _ htu; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ htu]
            · simp
          rw [hM1, hM2]
          by_cases hkU : k ∈ U
          · simp only [hkU, if_true, star_mul', Complex.star_def, Complex.conj_ofReal]
            have hHku : (starRingEnd ℂ) (H u k) = H k u := by
              simpa [Matrix.conjTranspose_apply, Complex.star_def] using congrFun (congrFun hH.eq k) u
            rw [hHku]; ring
          · simp [hkU]
      rw [hExpand, hW_eq, hSqW] at hB0_uu
      have hSq0 : ((F'.DK e3Vec u / 2 : ℝ) : ℂ) ^ 2 = 0 := by linear_combination hB0_uu
      have hZero : F'.DK e3Vec u / 2 = 0 := by exact_mod_cast (sq_eq_zero_iff.mp hSq0)
      exact hdu_ne (by linarith)
    -- Therefore EITHER `U₁.card = 1` (Theorem B1: isolated vertex `u`) OR `U₁.card = 2` (Theorem B2: lower-weight 2-vertex component)!
    have hU1_pos : 0 < U₁.card := Finset.card_pos.mpr ⟨u, huU1⟩
    by_cases hIso : U₁.card = 1
    · -- **THEOREM B1: Isolated vertex `u ∈ U` (`U₁ = {u}`)**
      have hU1_eq : U₁ = {u} := Finset.eq_singleton_iff_unique_mem.mpr ⟨huU1, fun x hx => by
        have := Finset.card_eq_one.mp hIso; obtain ⟨w, hw⟩ := this
        have h1 : u = w := Finset.mem_singleton.mp (hw ▸ huU1)
        have h2 : x = w := Finset.mem_singleton.mp (hw ▸ hx)
        exact h2.trans h1.symm⟩
      have hHu_zero : ∀ j, H u j = 0 := by
        intro j; by_cases hju : j = u
        · rw [hju]; exact hDiag u
        · exact hU1_closed u huU1 j (by rw [hU1_eq]; simp [hju])
      -- `B₀ * |u⟩⟨u| = (d_u / 2) • |u⟩⟨u|`, with `(d_u / 2)^2 = 1`!
      have hB0_u_col : ∀ j, B₀ j u = if j = u then ((F'.DK e3Vec u / 2 : ℝ) : ℂ) else 0 := by
        intro j; simp only [B₀, Matrix.smul_apply, smul_eq_mul]
        rw [Matrix.mul_apply, Finset.sum_eq_single u]
        · rw [Matrix.mul_apply, Finset.sum_eq_single j]
          · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, hu, if_true, mul_one, Matrix.add_apply,
              Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
            have hHju : H j u = 0 := by
              have h := congrFun (congrFun hH.eq j) u
              rw [Matrix.conjTranspose_apply, hHu_zero j, star_zero] at h; exact h.symm
            by_cases hju : j = u
            · subst hju; simp [hu, hHju]; ring
            · simp [hju, hHju]
          · intro k _ hkj; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hkj)]
          · simp
        · intro k _ hku; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hku]
        · simp
      have hdu_sq : ((F'.DK e3Vec u / 2 : ℝ) : ℂ) ^ 2 = 1 := by
        have h : (B₀ * B₀) u u = mediatorSupportProj U u u := congrFun (congrFun hB0_sq u) u
        rw [Matrix.mul_apply, Finset.sum_eq_single u, mediatorSupportProj, Matrix.diagonal_apply_eq, if_pos hu] at h
        · rw [hB0_u_col u, if_pos rfl] at h; linear_combination h
        · intro k _ hku; rw [hB0_u_col k, if_neg hku, mul_zero]
        · simp
      set s_u : ℂ := ((F'.DK e3Vec u / 2 : ℝ) : ℂ)
      have hsu : s_u = 1 ∨ s_u = -1 := sq_eq_one_iff.mp hdu_sq
      let r_u : Qubit := if s_u = 1 then 0 else 1
      have hZr_u : pauliZ r_u r_u = s_u := by
        have hNeg : (-1 : ℂ) ≠ 1 := by norm_num
        dsimp only [r_u]; rcases hsu with h | h <;> simp [h, hNeg, pauliZ]
      -- `aᴴ * (1_A ⊗ |u⟩⟨u|) * a` is supported ONLY on qubit `r_u`!
      have ha_pull_u : aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * a =
          (Matrix.diagonal (if r_u = 0 then ![1, 0] else ![0, 1]) ⊗ₖ
            (fun i j => (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * a) (r_u, i) (r_u, j))) := by
        have hB0_Eu : ((1 : QMat) ⊗ₖ B₀) * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) =
            s_u • ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.kronecker_smul]; congr 1
          ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single u]
          · simp only [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul, hB0_u_col i]
            by_cases hi : i = u
            · subst hi; by_cases hj : i = j <;> simp [hj]
            · simp [hi, Ne.symm hi]
          · intro k _ hku; simp [Ne.symm hku]
          · simp
        have hZ_pull : (pauliZ ⊗ₖ mediatorSupportProj S) * (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * a) =
            s_u • (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * a) := by
          calc (pauliZ ⊗ₖ mediatorSupportProj S) * (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * a)
              = aᴴ * ((a * (pauliZ ⊗ₖ mediatorSupportProj S) * aᴴ) * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ))) * a := by
                  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul]
            _ = s_u • (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * a) := by
                  rw [hZ_B0, hB0_Eu, Matrix.mul_smul, Matrix.smul_mul]
        have hHerm : (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * a).IsHermitian := by
          have hEu_h : ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)).IsHermitian := by
            rw [Matrix.IsHermitian]; ext ⟨p, i⟩ ⟨q, j⟩
            simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply]
            by_cases hpq : p = q <;> by_cases hi : i = u <;> by_cases hj : j = u <;> simp [hpq, hi, hj, Ne.symm]
          rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, hEu_h.eq, Matrix.mul_assoc]
        have hRow0 (r s : Qubit) (hr_ne : r ≠ r_u) (i j : M) :
            (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * a) (r, i) (s, j) = 0 := by
          have hInS : Qproj S * (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * a) =
              aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * a := by
            have h1 : Qproj U * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) =
                ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) := by
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]; congr 1; ext x y
              rw [Matrix.mul_apply, Finset.sum_eq_single x]
              · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, Matrix.single_apply]
                by_cases hx : u = x
                · subst hx; simp [hu]
                · simp [hx]
              · intro k _ hkx; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hkx)]
              · simp
            calc Qproj S * (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * a)
                = aᴴ * ((a * Qproj S * aᴴ) * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ))) * a := by
                    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul]
              _ = _ := by rw [hPushU, h1]
          by_cases hi : i ∈ S
          · have hAt := congrFun (congrFun hZ_pull (r, i)) (s, j)
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r] at hAt
            · rw [Finset.sum_eq_single i] at hAt
              · simp only [Matrix.kroneckerMap_apply, mediatorSupportProj, Matrix.diagonal_apply_eq, hi,
                  if_true, mul_one, Matrix.smul_apply, smul_eq_mul, ← hZr_u] at hAt
                have hDiff : pauliZ r r - pauliZ r_u r_u ≠ 0 := by
                  rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases r_u with hq | hq <;> rw [hq] at hr_ne ⊢
                  · exact absurd rfl hr_ne
                  · norm_num [pauliZ]
                  · norm_num [pauliZ]
                  · exact absurd rfl hr_ne
                have h0 : (pauliZ r r - pauliZ r_u r_u) * (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * a) (r, i) (s, j) = 0 := by
                  linear_combination hAt
                exact (mul_eq_zero.mp h0).resolve_left hDiff
              · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
              · simp
            · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by
                rcases qubit_cases q with rfl | rfl <;> rcases qubit_cases r with rfl | rfl <;>
                  simp [Matrix.kroneckerMap_apply, pauliZ] at hqr ⊢)
            · simp
          · rw [← congrFun (congrFun hInS (r, i)) (s, j), Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
            · rw [Finset.sum_eq_single i]
              · simp [mediatorSupportProj, hi, Matrix.kroneckerMap_apply]
              · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
              · simp
            · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
            · simp
        ext ⟨r, i⟩ ⟨s, j⟩
        by_cases hr_eq : r = r_u
        · subst hr_eq
          by_cases hs_eq : s = r_u
          · subst hs_eq
            rcases qubit_cases r_u with hq | hq <;> simp [hq, Matrix.kroneckerMap_apply]
          · have hCol0 : (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * a) (r_u, i) (s, j) = 0 := by
              have h := congrFun (congrFun hHerm.eq (r_u, i)) (s, j)
              rw [Matrix.conjTranspose_apply, hRow0 s r_u hs_eq j i, star_zero] at h; exact h.symm
            rw [hCol0]; rcases qubit_cases r_u with hq | hq <;> rcases qubit_cases s with rfl | rfl <;>
              rw [hq] at hs_eq ⊢ <;> simp [Matrix.kroneckerMap_apply] at hs_eq ⊢
        · rw [hRow0 r s hr_eq i j]
          rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases r_u with hq | hq <;> rw [hq] at hr_eq ⊢
          · exact absurd rfl hr_eq
          · simp [Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
          · simp [Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
          · exact absurd rfl hr_eq
      -- Extract the rank-1 `+`-eigenvector of `Ks` inside `Q_u` (`v_S := (aᴴ *ᵥ (|r_pos⟩ ⊗ |u⟩)) (r_u, ·)`):
      let r_pos : Qubit := if s' * st.ε₂ = 1 then 0 else 1
      let ψ_u : Qubit × M → ℂ := aᴴ.mulVec (fun p => if p.1 = r_pos ∧ p.2 = u then 1 else 0)
      let v_S : M → ℂ := fun i => ψ_u (r_u, i)
      let v₁ : M → ℂ := fun m => ((blk 0 r_u)ᴴ.mulVec v_S) m
      let v₂ : M → ℂ := fun m => ((blk 1 r_u)ᴴ.mulVec v_S) m
      -- Compute `D_u|_D = (1/4) • P_D`!
      obtain ⟨α_u, hDu_α⟩ := hDu_scalar u hu
      have hα_val : α_u = 1 / 4 := by
        -- Compute `∑ i ∈ D, D_u i i`: since `X_k` is Site-A diagonal at qubit `inQubit st.ε₁ r_u`,
        -- `∑ i ∈ D, D_u i i = (sp.μ₁ / 2) * tr(X₁) + (sp.μ₂ / 2) * tr(X₂) = (sp.μ₁ / 2) * 2 + (sp.μ₂ / 2) * 2 = 1`!
        have hTrX (k : Qubit) :
            (∑ i ∈ D, ∑ a₁ : Qubit, ∑ a₂ : Qubit,
              sliceA_r3 ctx.ω.matrix (if k = 0 then sp.P₁ else sp.P₂) a₁ a₂ *
                ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) (a₂, i) (a₁, i)) =
            (if k = 0 then (sp.μ₁ : ℂ) else (sp.μ₂ : ℂ)) := by
          -- Every `(a₂, a₁) ≠ (inQubit st.ε₁ r_u, inQubit st.ε₁ r_u)` entry vanishes!
          set q_u := inQubit st.ε₁ r_u
          have hXk_diag (a₁ a₂ : Qubit) (i : M) (hi : i ∈ D) (hNe : a₂ ≠ q_u ∨ a₁ ≠ q_u) :
              ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) (a₂, i) (a₁, i) = 0 := by
            have hEq : (a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k) =
                (Kof k)ᴴ * (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * a) * Kof k := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            rw [hEq, Matrix.mul_apply, Fintype.sum_prod_type]
            apply Finset.sum_eq_zero; intro q _; apply Finset.sum_eq_zero; intro m _
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            by_cases hq : q = r_u
            · subst hq
              rcases hNe with ha2 | ha1
              · rw [Finset.sum_eq_zero (fun p _ => Finset.sum_eq_zero (fun t _ => by
                  rw [ha_pull_u]; by_cases hp : p = r_u
                  · subst hp; rw [Matrix.conjTranspose_apply, hBlk_K k r_u t i hi a₂, if_neg ha2, star_zero, zero_mul]
                  · rcases qubit_cases p with rfl | rfl <;> rcases qubit_cases r_u with h0 | h0 <;> rw [h0] at hp ⊢
                    · exact absurd rfl hp
                    · simp [Matrix.kroneckerMap_apply]
                    · simp [Matrix.kroneckerMap_apply]
                    · exact absurd rfl hp)), zero_mul]
              · rw [hBlk_K k r_u m i hi a₁, if_neg ha1, mul_zero]
            · rw [Finset.sum_eq_zero (fun p _ => Finset.sum_eq_zero (fun t _ => by
                rw [ha_pull_u]
                rcases qubit_cases q with rfl | rfl <;> rcases qubit_cases r_u with h0 | h0 <;> rw [h0] at hq ⊢
                · exact absurd rfl hq
                · rcases qubit_cases p with rfl | rfl <;> simp [Matrix.kroneckerMap_apply]
                · rcases qubit_cases p with rfl | rfl <;> simp [Matrix.kroneckerMap_apply]
                · exact absurd rfl hq)), zero_mul]
          have hSumEq : (∑ i ∈ D, ∑ a₁ : Qubit, ∑ a₂ : Qubit,
              sliceA_r3 ctx.ω.matrix (if k = 0 then sp.P₁ else sp.P₂) a₁ a₂ *
                ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) (a₂, i) (a₁, i)) =
              sliceA_r3 ctx.ω.matrix (if k = 0 then sp.P₁ else sp.P₂) q_u q_u *
                ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)).trace := by
            have hQ_supp : Qproj D * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) =
                (a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k) := by
              have hMoveK : (a * Kof k) * Qproj D * (a * Kof k)ᴴ = Qproj U := by
                calc (a * Kof k) * Qproj D * (a * Kof k)ᴴ
                    = a * (Kof k * Qproj D * (Kof k)ᴴ) * aᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
                  _ = Qproj U := by rw [hKMove k, hPushU]
              have hUL : (a * Kof k)ᴴ * (a * Kof k) = 1 := by
                rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul, hKL k]
              have h1 : Qproj U * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) =
                  ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) := by
                rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]; congr 1; ext x y
                rw [Matrix.mul_apply, Finset.sum_eq_single x]
                · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, Matrix.single_apply]
                  by_cases hx : u = x
                  · subst hx; simp [hu]
                  · simp [hx]
                · intro m _ hmx; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hmx)]
                · simp
              calc Qproj D * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k))
                  = ((a * Kof k)ᴴ * (a * Kof k)) * Qproj D * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) := by
                        rw [hUL, Matrix.one_mul]
                _ = (a * Kof k)ᴴ * (((a * Kof k) * Qproj D * (a * Kof k)ᴴ) *
                      ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ))) * (a * Kof k) := by
                        simp only [Matrix.mul_assoc]
                _ = _ := by rw [hMoveK, h1]
            have hDiagOut (r : Qubit) (i : M) (hi : i ∉ D) :
                ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) (r, i) (r, i) = 0 := by
              rw [← congrFun (congrFun hQ_supp (r, i)) (r, i), Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
              · rw [Finset.sum_eq_single i]
                · simp [mediatorSupportProj, hi, Matrix.kroneckerMap_apply]
                · intro m _ hmi; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hmi)]
                · simp
              · intro q _ hq; exact Finset.sum_eq_zero (fun m _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hq)])
              · simp
            have hTr : ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)).trace =
                ∑ i ∈ D, ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) (q_u, i) (q_u, i) := by
              simp only [Matrix.trace, Matrix.diag_apply]
              rw [Fintype.sum_prod_type, Finset.sum_eq_single q_u]
              · symm; exact Finset.sum_subset (Finset.subset_univ D) (fun i _ hi => hDiagOut q_u i hi)
              · intro r _ hr; apply Finset.sum_eq_zero; intro i _
                by_cases hi : i ∈ D
                · exact hXk_diag r r i hi (Or.inl hr)
                · exact hDiagOut r i hi
              · simp
            rw [hTr, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi
            rw [Finset.sum_eq_single q_u]
            · rw [Finset.sum_eq_single q_u]
              · intro a₂ _ ha2; rw [hXk_diag q_u a₂ i hi (Or.inl ha2), mul_zero]
              · simp
            · intro a₁ _ ha1; apply Finset.sum_eq_zero; intro a₂ _
              rw [hXk_diag a₁ a₂ i hi (Or.inr ha1), mul_zero]
            · simp
          rw [hSumEq]
          have hTr2 : ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)).trace = 2 := by
            have hUR : (a * Kof k) * (a * Kof k)ᴴ = 1 := by
              rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Kof k), hKR k, Matrix.one_mul, haR]
            rw [Matrix.trace_mul_cycle, hUR, Matrix.one_mul, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin]
            have hTrS : (Matrix.single u u (1 : ℂ)).trace = 1 := by
              simp only [Matrix.trace, Matrix.diag_apply]
              rw [Finset.sum_eq_single u]
              · simp
              · intro m _ hmu; simp [Ne.symm hmu]
              · simp
            rw [hTrS, mul_one]; norm_num
          rw [hTr2]
          rcases qubit_cases k with rfl | rfl <;> rcases qubit_cases q_u with hq | hq <;> rw [hq]
          · simp [hDec.2.2.2.1]
          · simp [hDec.2.2.2.2.1]
          · simp [hDec.2.2.2.2.2.1]
          · simp [hDec.2.2.2.2.2.2.1]
        have hSum1 : ∑ i ∈ D, compressedEffect ctx.ω.matrix W_next u i i = 1 := by
          calc ∑ i ∈ D, compressedEffect ctx.ω.matrix W_next u i i
              = (∑ i ∈ D, ∑ a₁ : Qubit, ∑ a₂ : Qubit, sliceA_r3 ctx.ω.matrix sp.P₁ a₁ a₂ *
                  ((a * st.K₁)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * st.K₁)) (a₂, i) (a₁, i)) +
                (∑ i ∈ D, ∑ a₁ : Qubit, ∑ a₂ : Qubit, sliceA_r3 ctx.ω.matrix sp.P₂ a₁ a₂ *
                  ((a * st.K₂)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * st.K₂)) (a₂, i) (a₁, i)) := by
                    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i hi
                    exact tiltedWordState_pop_fwd_general ctx.ω.matrix D sp W_next (a * st.K₁) (a * st.K₂) st.U_B st.hUB_L hWn_decomp u i i hi hi
            _ = (sp.μ₁ : ℂ) + (sp.μ₂ : ℂ) := by
                  have h0 := hTrX 0; have h1 := hTrX 1
                  simp only [Kof, if_true, show (1 : Qubit) ≠ 0 by decide, if_false] at h0 h1
                  rw [h0, h1]
            _ = 1 := by exact_mod_cast sp.hμ_sum
        have hSum4 : ∑ i ∈ D, compressedEffect ctx.ω.matrix W_next u i i = 4 * α_u := by
          have h : ∑ i ∈ D, compressedEffect ctx.ω.matrix W_next u i i = ∑ i ∈ D, α_u := by
            apply Finset.sum_congr rfl; intro i hi; rw [hDu_α i i]; simp [mediatorSupportProj, hi]
          rw [h, Finset.sum_const, hc4]; simp [mul_comm]
        rw [hSum4] at hSum1; linear_combination hSum1 / 4
      -- Now project `D_u|_D = (1/4) • P_D` onto `V_+` (`P_plus * D_u * P_plus = (1/4) • P_plus`)!
      -- On `V_+`, `P_plus * X_k * P_plus = |v_k⟩⟨v_k|`! Apply `r3_g16_rank1_convex_contra` with `sp.μ₁ / 2 > 1 / 4`!
      have hV_props : (∑ i ∈ D, Complex.normSq (v₁ i) = 1) ∧
          (∀ i ∈ D, (∑ j ∈ D, P_plus i j * v₁ j) = v₁ i) ∧
          (∀ i ∈ D, ∀ j ∈ D, ((sp.μ₁ / 2 : ℝ) : ℂ) * (v₁ i * star (v₁ j)) +
            ((sp.μ₂ / 2 : ℝ) : ℂ) * (v₂ i * star (v₂ j)) = ((1 / 4 : ℝ) : ℂ) * P_plus i j) := by
        -- Cleanly: `P_plus * D_u * P_plus = (1/4) • P_plus`, AND `P_plus * (X_k|_{q_u, q_u}) * P_plus = |v_k⟩⟨v_k|`!
        have hPplus_D : ∀ i ∈ D, ∀ j ∈ D,
            (P_plus * compressedEffect ctx.ω.matrix W_next u * P_plus) i j = ((1 / 4 : ℝ) : ℂ) * P_plus i j := by
          have hPsq : P_plus * P_plus = P_plus := by
            have hKcP : Kc * mediatorSupportProj D = Kc := Hnorm_mul_proj_right H κ₀ D
            have hPKc : mediatorSupportProj D * Kc = Kc := proj_mul_Hnorm_left H κ₀ D
            simp only [P_plus, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
              mediatorSupportProj_mul_self, hKcP, hPKc, hKc_sq]
            ext x y; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
          have hDu_mat : compressedEffect ctx.ω.matrix W_next u = (1 / 4 : ℂ) • mediatorSupportProj D := by
            ext x y; rw [hDu_α x y, hα_val]; simp
          have hPP : P_plus * mediatorSupportProj D = P_plus := by
            have hKcP : Kc * mediatorSupportProj D = Kc := Hnorm_mul_proj_right H κ₀ D
            simp only [P_plus, Matrix.smul_mul, Matrix.add_mul, mediatorSupportProj_mul_self, hKcP]
          intro i _ j _
          rw [hDu_mat, Matrix.mul_smul P_plus (1 / 4 : ℂ), Matrix.smul_mul (1 / 4 : ℂ), hPP, hPsq]; simp
        -- Compute `P_plus * (X_k|_{q_u, q_u}) * P_plus = |v_k⟩⟨v_k|`!
        set q_u := inQubit st.ε₁ r_u
        have hψu_r : ∀ r i, r ≠ r_u → ψ_u (r, i) = 0 := by
          intro r i hr_ne
          have h1 : (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * a) (r, i) (r, i) = 0 := by
            rw [ha_pull_u]; rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases r_u with hq | hq <;> rw [hq] at hr_ne ⊢
            · exact absurd rfl hr_ne
            · simp [Matrix.kroneckerMap_apply]
            · simp [Matrix.kroneckerMap_apply]
            · exact absurd rfl hr_ne
          have hDiagSum : (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * a) (r, i) (r, i) =
              Complex.normSq (aᴴ (r, i) (0, u)) + Complex.normSq (aᴴ (r, i) (1, u)) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
            have hTerm (q : Qubit) : ∑ m : M, (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ))) (r, i) (q, m) * a (q, m) (r, i) =
                (Complex.normSq (aᴴ (r, i) (q, u)) : ℂ) := by
              rw [Finset.sum_eq_single u]
              · have h1' : (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ))) (r, i) (q, u) = aᴴ (r, i) (q, u) := by
                  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
                  · rw [Finset.sum_eq_single u]
                    · simp [Matrix.kroneckerMap_apply]
                    · intro t _ htu; simp [Matrix.kroneckerMap_apply, Ne.symm htu]
                    · simp
                  · intro p _ hpq; exact Finset.sum_eq_zero (fun t _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hpq])
                  · simp
                rw [h1', show a (q, u) (r, i) = star (aᴴ (r, i) (q, u)) by simp [Matrix.conjTranspose_apply],
                  Complex.star_def, Complex.mul_conj]
              · intro m _ hmu
                have h0' : (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ))) (r, i) (q, m) = 0 := by
                  rw [Matrix.mul_apply, Fintype.sum_prod_type]
                  exact Finset.sum_eq_zero (fun p _ => Finset.sum_eq_zero (fun t _ => by
                    simp [Matrix.kroneckerMap_apply, Ne.symm hmu]))
                rw [h0', zero_mul]
              · simp
            rw [hTerm 0, hTerm 1]
          rw [hDiagSum] at h1
          have hRe : Complex.normSq (aᴴ (r, i) (0, u)) + Complex.normSq (aᴴ (r, i) (1, u)) = 0 := by exact_mod_cast h1
          have h0 : aᴴ (r, i) (0, u) = 0 := Complex.normSq_eq_zero.mp (by linarith [Complex.normSq_nonneg (aᴴ (r, i) (0, u)), Complex.normSq_nonneg (aᴴ (r, i) (1, u))])
          have h1' : aᴴ (r, i) (1, u) = 0 := Complex.normSq_eq_zero.mp (by linarith [Complex.normSq_nonneg (aᴴ (r, i) (0, u)), Complex.normSq_nonneg (aᴴ (r, i) (1, u))])
          dsimp only [ψ_u]; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single r_pos]
          · rw [Finset.sum_eq_single u]
            · rcases qubit_cases r_pos with hq | hq
              · rw [hq, if_pos ⟨rfl, rfl⟩, mul_one]; exact h0
              · rw [hq, if_pos ⟨rfl, rfl⟩, mul_one]; exact h1'
            · intro m _ hmu; simp [hmu]
            · simp
          · intro q _ hq; exact Finset.sum_eq_zero (fun m _ => by simp [hq])
          · simp
        have hψu_entry (r : Qubit) (i : M) : ψ_u (r, i) = aᴴ (r, i) (r_pos, u) := by
          dsimp only [ψ_u]; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single r_pos]
          · rw [Finset.sum_eq_single u]
            · simp
            · intro m _ hmu; simp [hmu]
            · simp
          · intro q _ hq; exact Finset.sum_eq_zero (fun m _ => by simp [hq])
          · simp
        have hvS_norm : ∑ i : M, Complex.normSq (v_S i) = 1 := by
          have hEq : ∑ p : Qubit × M, Complex.normSq (ψ_u p) = 1 := by
            have hC : ∑ p : Qubit × M, star (ψ_u p) * ψ_u p = 1 := by
              have h := congrFun (congrFun haR (r_pos, u)) (r_pos, u)
              rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
              rw [← h]; apply Finset.sum_congr rfl; intro p _
              rw [hψu_entry p.1 p.2]; simp [Matrix.conjTranspose_apply]
            have hL : ∑ p : Qubit × M, star (ψ_u p) * ψ_u p = ((∑ p : Qubit × M, Complex.normSq (ψ_u p) : ℝ) : ℂ) := by
              push_cast; apply Finset.sum_congr rfl; intro p _; rw [Complex.star_def, mul_comm, Complex.mul_conj]
            rw [hL] at hC; exact_mod_cast hC
          rw [Fintype.sum_prod_type, Finset.sum_eq_single r_u] at hEq
          · exact hEq
          · intro r _ hr; exact Finset.sum_eq_zero (fun i _ => by rw [hψu_r r i hr, map_zero])
          · simp
        have hvS_Ks : Ks.mulVec v_S = st.ε₂ • v_S := by
          have hKs_ψ : ((1 : QMat) ⊗ₖ Ks).mulVec ψ_u = st.ε₂ • ψ_u := by
            have hs'_sq : s' * s' = 1 := by rcases hs' with h | h <;> rw [h] <;> ring
            have h1 : ((1 : QMat) ⊗ₖ Ks) * aᴴ = s' • (aᴴ * (pauliZ ⊗ₖ mediatorSupportProj U)) := by
              calc ((1 : QMat) ⊗ₖ Ks) * aᴴ = aᴴ * (a * ((1 : QMat) ⊗ₖ Ks) * aᴴ) := by
                    simp only [← Matrix.mul_assoc, haL, Matrix.one_mul]
                _ = s' • (aᴴ * (pauliZ ⊗ₖ mediatorSupportProj U)) := by rw [hH_Z, Matrix.mul_smul]
            have hZ_rpos : pauliZ r_pos r_pos = s' * st.ε₂ := by
              have hNeg : (-1 : ℂ) ≠ 1 := by norm_num
              dsimp only [r_pos]; rcases hs' with h1' | h1' <;> rcases st.hε₂ with h2' | h2' <;> simp [h1', h2', hNeg, pauliZ]
            have hAct : (pauliZ ⊗ₖ mediatorSupportProj U).mulVec (fun p => if p.1 = r_pos ∧ p.2 = u then (1 : ℂ) else 0) =
                (s' * st.ε₂) • (fun p => if p.1 = r_pos ∧ p.2 = u then (1 : ℂ) else 0) := by
              ext ⟨r, i⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single r_pos]
              · rw [Finset.sum_eq_single u]
                · simp only [Matrix.kroneckerMap_apply, mediatorSupportProj, Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul]
                  by_cases hr : r = r_pos
                  · subst hr; by_cases hi : i = u
                    · subst hi; simp [hu, hZ_rpos]
                    · simp [hi]
                  · rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases r_pos with hq | hq <;> rw [hq] at hr ⊢
                    · exact absurd rfl hr
                    · simp [pauliZ]
                    · simp [pauliZ]
                    · exact absurd rfl hr
                · intro m _ hmu; simp [hmu]
                · simp
              · intro q _ hq; exact Finset.sum_eq_zero (fun m _ => by simp [hq])
              · simp
            calc ((1 : QMat) ⊗ₖ Ks).mulVec ψ_u = (((1 : QMat) ⊗ₖ Ks) * aᴴ).mulVec _ := by rw [Matrix.mulVec_mulVec]
              _ = s' • (aᴴ.mulVec ((pauliZ ⊗ₖ mediatorSupportProj U).mulVec _)) := by
                    rw [h1, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
              _ = st.ε₂ • ψ_u := by rw [hAct, Matrix.mulVec_smul, smul_smul]; congr 1; linear_combination st.ε₂ * hs'_sq
          ext i; have h := congrFun hKs_ψ (r_u, i)
          rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single r_u] at h
          · simpa only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, v_S, Matrix.mulVec, dotProduct,
              Pi.smul_apply, smul_eq_mul] using h
          · intro q _ hqr; exact Finset.sum_eq_zero (fun m _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
          · simp
        -- Also `v_S` is supported on `S` (`Ks *ᵥ v_S = st.ε₂ • v_S`, `st.ε₂ ≠ 0`):
        have hvS_supp (i : M) (hi : i ∉ S) : v_S i = 0 := by
          have h := congrFun hvS_Ks i
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_zero (fun m _ => by simp [Ks, Hnorm, hi])] at h
          simp only [Pi.smul_apply, smul_eq_mul] at h
          exact (mul_eq_zero.mp h.symm).resolve_left (by rcases st.hε₂ with h' | h' <;> simp [h'])
        -- Show `v_k` is unit in `V_+` (`P_plus *ᵥ v_k = v_k`), and `P_plus * X_k|_{q_u,q_u} * P_plus = |v_k⟩⟨v_k|`!
        have hVk_eig (k : Qubit) :
            let vk : M → ℂ := fun m => ((blk k r_u)ᴴ.mulVec v_S) m
            (∑ i ∈ D, Complex.normSq (vk i) = 1) ∧ (∀ i ∈ D, (∑ j ∈ D, P_plus i j * vk j) = vk i) ∧
            (∀ i ∈ D, ∀ j ∈ D,
              (P_plus * Matrix.of (fun x y => ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) (q_u, x) (q_u, y)) * P_plus) i j =
              vk i * star (vk j)) := by
          dsimp only
          set vk : M → ℂ := fun m => ((blk k r_u)ᴴ.mulVec v_S) m
          have hvk_eq (m : M) (hm : m ∈ D) : vk m = ((Kof k)ᴴ.mulVec ψ_u) (q_u, m) := by
            conv_rhs => rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single r_u]
            · dsimp only [vk]; rw [Matrix.mulVec, dotProduct]; apply Finset.sum_congr rfl; intro i _
              rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, hBlk_K k r_u i m hm q_u, if_pos rfl]
            · intro q _ hq; exact Finset.sum_eq_zero (fun i _ => by rw [hψu_r q i hq, mul_zero])
            · simp
          -- `φ_k := (Kof k)ᴴ *ᵥ ψ_u` is unit, supported on `(q_u, D)`, and `+1`-eigenvector of `1_A ⊗ Kc`!
          have hφ_Kc : ((1 : QMat) ⊗ₖ Kc).mulVec ((Kof k)ᴴ.mulVec ψ_u) = (Kof k)ᴴ.mulVec ψ_u := by
            have hε2_sq : st.ε₂ * st.ε₂ = 1 := by rcases st.hε₂ with h | h <;> rw [h] <;> ring
            have h1 : ((1 : QMat) ⊗ₖ Kc) * (Kof k)ᴴ = st.ε₂ • ((Kof k)ᴴ * ((1 : QMat) ⊗ₖ Ks)) := by
              have hInt : (Kof k)ᴴ * ((1 : QMat) ⊗ₖ Ks) = st.ε₂ • (((1 : QMat) ⊗ₖ Kc) * (Kof k)ᴴ) := by
                calc (Kof k)ᴴ * ((1 : QMat) ⊗ₖ Ks)
                    = st.ε₂ • ((Kof k)ᴴ * (st.ε₂ • ((1 : QMat) ⊗ₖ Ks))) := by
                        rw [Matrix.mul_smul, smul_smul, hε2_sq, one_smul]
                  _ = st.ε₂ • ((Kof k)ᴴ * (Kof k * ((1 : QMat) ⊗ₖ Kc) * (Kof k)ᴴ)) := by rw [← hKH k]
                  _ = st.ε₂ • (((1 : QMat) ⊗ₖ Kc) * (Kof k)ᴴ) := by simp only [← Matrix.mul_assoc, hKL k, Matrix.one_mul]
              rw [hInt, smul_smul, hε2_sq, one_smul]
            have hKs_ψ : ((1 : QMat) ⊗ₖ Ks).mulVec ψ_u = st.ε₂ • ψ_u := by
              ext ⟨r, i⟩
              by_cases hr : r = r_u
              · subst hr; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single r_u]
                · have h := congrFun hvS_Ks i
                  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
                  simpa only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, v_S, Pi.smul_apply, smul_eq_mul] using h
                · intro q _ hq; exact Finset.sum_eq_zero (fun m _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hq)])
                · simp
              · rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single r]
                · simp only [Pi.smul_apply, smul_eq_mul, hψu_r r i hr, mul_zero]
                  exact Finset.sum_eq_zero (fun m _ => by rw [hψu_r r m hr, mul_zero])
                · intro q _ hq; exact Finset.sum_eq_zero (fun m _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hq)])
                · simp
            calc ((1 : QMat) ⊗ₖ Kc).mulVec ((Kof k)ᴴ.mulVec ψ_u)
                = (((1 : QMat) ⊗ₖ Kc) * (Kof k)ᴴ).mulVec ψ_u := by rw [Matrix.mulVec_mulVec]
              _ = st.ε₂ • ((Kof k)ᴴ.mulVec (((1 : QMat) ⊗ₖ Ks).mulVec ψ_u)) := by
                    rw [h1, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
              _ = (Kof k)ᴴ.mulVec ψ_u := by rw [hKs_ψ, Matrix.mulVec_smul, smul_smul, hε2_sq, one_smul]
          have hvk_P : ∀ i ∈ D, (∑ j ∈ D, P_plus i j * vk j) = vk i := by
            intro i hi
            have hKc_i := congrFun hφ_Kc (q_u, i)
            rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single q_u,
              ← Finset.sum_subset (Finset.subset_univ D)] at hKc_i
            · have hKeq : ∑ j ∈ D, Kc i j * vk j = vk i := by
                rw [hvk_eq i hi, ← hKc_i]; apply Finset.sum_congr rfl; intro j hj
                rw [hvk_eq j hj]; simp [Matrix.kroneckerMap_apply]
              have hPeq : ∑ j ∈ D, mediatorSupportProj D i j * vk j = vk i := by
                rw [Finset.sum_eq_single i]
                · simp [mediatorSupportProj, hi]
                · intro j _ hji; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hji)]
                · intro hni; exact absurd hi hni
              calc ∑ j ∈ D, P_plus i j * vk j
                  = (1 / 2 : ℂ) * ((∑ j ∈ D, mediatorSupportProj D i j * vk j) + (∑ j ∈ D, Kc i j * vk j)) := by
                      rw [← Finset.sum_add_distrib, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
                      simp only [P_plus, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
                _ = vk i := by rw [hPeq, hKeq]; ring
            · intro j _ hj; simp [Kc, Hnorm, Matrix.kroneckerMap_apply, hj]
            · intro q _ hq; exact Finset.sum_eq_zero (fun j _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hq)])
            · simp
          -- Norm `∑ i ∈ D, normSq (vk i) = 1`:
          have hvk_norm : ∑ i ∈ D, Complex.normSq (vk i) = 1 := by
            have hIn : ∑ p : Qubit × M, star (((Kof k)ᴴ.mulVec ψ_u) p) * ((Kof k)ᴴ.mulVec ψ_u) p = 1 := by
              have h1 : ∑ p : Qubit × M, star (((Kof k)ᴴ.mulVec ψ_u) p) * ((Kof k)ᴴ.mulVec ψ_u) p =
                  ∑ p : Qubit × M, star (ψ_u p) * ψ_u p := by
                calc ∑ p : Qubit × M, star (((Kof k)ᴴ.mulVec ψ_u) p) * ((Kof k)ᴴ.mulVec ψ_u) p
                    = ∑ p : Qubit × M, ∑ q : Qubit × M, ∑ r : Qubit × M,
                        star (ψ_u q) * Kof k q p * star (Kof k r p) * ψ_u r := by
                        apply Finset.sum_congr rfl; intro p _
                        simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Matrix.conjTranspose_apply, star_star]
                        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro q _
                        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
                  _ = ∑ q : Qubit × M, ∑ r : Qubit × M, ∑ p : Qubit × M,
                        star (ψ_u q) * Kof k q p * star (Kof k r p) * ψ_u r := by
                        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro q _; rw [Finset.sum_comm]
                  _ = ∑ q : Qubit × M, star (ψ_u q) * ((Kof k * (Kof k)ᴴ).mulVec ψ_u) q := by
                        apply Finset.sum_congr rfl; intro q _
                        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
                        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
                        rw [Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
                  _ = _ := by rw [hKR k, Matrix.one_mulVec]
              rw [h1, Fintype.sum_prod_type, Finset.sum_eq_single r_u]
              · have hL : ∑ i : M, star (v_S i) * v_S i = ((∑ i : M, Complex.normSq (v_S i) : ℝ) : ℂ) := by
                  push_cast; apply Finset.sum_congr rfl; intro i _; rw [Complex.star_def, mul_comm, Complex.mul_conj]
                change ∑ i : M, star (v_S i) * v_S i = 1; rw [hL, hvS_norm]; simp
              · intro r _ hr; exact Finset.sum_eq_zero (fun i _ => by rw [hψu_r r i hr, star_zero, zero_mul])
              · simp
            have hφ_only : ∀ r i, (r ≠ q_u ∨ i ∉ D) → ((Kof k)ᴴ.mulVec ψ_u) (r, i) = 0 := by
              intro r i hBad
              have hQ : (Qproj D).mulVec ((Kof k)ᴴ.mulVec ψ_u) = (Kof k)ᴴ.mulVec ψ_u := by
                have hInt : Qproj D * (Kof k)ᴴ = (Kof k)ᴴ * Qproj S := by
                  calc Qproj D * (Kof k)ᴴ = (Kof k)ᴴ * (Kof k * Qproj D * (Kof k)ᴴ) := by
                        simp only [← Matrix.mul_assoc, hKL k, Matrix.one_mul]
                    _ = (Kof k)ᴴ * Qproj S := by rw [hKMove k]
                rw [Matrix.mulVec_mulVec, hInt, ← Matrix.mulVec_mulVec]; congr 1
                ext ⟨q, m⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single q]
                · rw [Finset.sum_eq_single m]
                  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, mediatorSupportProj, Matrix.diagonal_apply_eq]
                    by_cases hq : q = r_u
                    · subst hq; by_cases hm : m ∈ S
                      · simp [hm]
                      · simp [hm, show ψ_u (r_u, m) = 0 from hvS_supp m hm]
                    · simp [hψu_r q m hq]
                  · intro t _ htm; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm htm)]
                  · simp
                · intro p _ hpq; exact Finset.sum_eq_zero (fun t _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hpq)])
                · simp
              by_cases hi : i ∈ D
              · have hr : r ≠ q_u := hBad.resolve_right (not_not.mpr hi)
                rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single r_u]
                · exact Finset.sum_eq_zero (fun m _ => by
                    rw [Matrix.conjTranspose_apply, hBlk_K k r_u m i hi r, if_neg hr, star_zero, zero_mul])
                · intro q _ hq; exact Finset.sum_eq_zero (fun m _ => by rw [hψu_r q m hq, mul_zero])
                · simp
              · rw [← congrFun hQ (r, i), Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single r]
                · rw [Finset.sum_eq_single i]
                  · simp [mediatorSupportProj, hi, Matrix.kroneckerMap_apply]
                  · intro m _ hmi; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hmi)]
                  · simp
                · intro q _ hq; exact Finset.sum_eq_zero (fun m _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hq)])
                · simp
            rw [Fintype.sum_prod_type, Finset.sum_eq_single q_u, ← Finset.sum_subset (Finset.subset_univ D)] at hIn
            · have hL : ∑ i ∈ D, star (((Kof k)ᴴ.mulVec ψ_u) (q_u, i)) * ((Kof k)ᴴ.mulVec ψ_u) (q_u, i) =
                  ((∑ i ∈ D, Complex.normSq (vk i) : ℝ) : ℂ) := by
                push_cast; apply Finset.sum_congr rfl; intro i hi
                rw [hvk_eq i hi, Complex.star_def, mul_comm, Complex.mul_conj]
              rw [hL] at hIn; exact_mod_cast hIn
            · intro i _ hi; rw [hφ_only q_u i (Or.inr hi), star_zero, zero_mul]
            · intro r _ hr; exact Finset.sum_eq_zero (fun i _ => by rw [hφ_only r i (Or.inl hr), star_zero, zero_mul])
            · simp
          -- And `P_plus * X_k|_{q_u, q_u} * P_plus = |v_k⟩⟨v_k|`!
          have hSand_vk (i j : M) (hi : i ∈ D) (hj : j ∈ D) :
              (P_plus * Matrix.of (fun x y => ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) (q_u, x) (q_u, y)) * P_plus) i j =
              vk i * star (vk j) := by
            let Pr_pos : QMat := Matrix.diagonal (if r_pos = 0 then ![1, 0] else ![0, 1])
            -- `((1 ⊗ P_plus) * X_k * (1 ⊗ P_plus)) (q_u, i) (q_u, j) = ((Kof k)ᴴ aᴴ (|r_pos⟩⟨r_pos| ⊗ |u⟩⟨u|) a Kof k) (q_u, i) (q_u, j)`!
            have hLiftSand : ((1 : QMat) ⊗ₖ P_plus) * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) *
                ((1 : QMat) ⊗ₖ P_plus) =
                (a * Kof k)ᴴ * (Pr_pos ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k) := by
              have hP_conj : (a * Kof k) * ((1 : QMat) ⊗ₖ P_plus) * (a * Kof k)ᴴ =
                  Pr_pos ⊗ₖ mediatorSupportProj U := by
                have h1 : (a * Kof k) * ((1 : QMat) ⊗ₖ Kc) * (a * Kof k)ᴴ =
                    (st.ε₂ * s') • (pauliZ ⊗ₖ mediatorSupportProj U) := by
                  calc (a * Kof k) * ((1 : QMat) ⊗ₖ Kc) * (a * Kof k)ᴴ
                      = a * (Kof k * ((1 : QMat) ⊗ₖ Kc) * (Kof k)ᴴ) * aᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
                    _ = (st.ε₂ * s') • (pauliZ ⊗ₖ mediatorSupportProj U) := by rw [hKH k, Matrix.mul_smul, Matrix.smul_mul, hH_Z, smul_smul]
                have hMoveK : (a * Kof k) * Qproj D * (a * Kof k)ᴴ = Qproj U := by
                  calc (a * Kof k) * Qproj D * (a * Kof k)ᴴ
                      = a * (Kof k * Qproj D * (Kof k)ᴴ) * aᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
                    _ = Qproj U := by rw [hKMove k, hPushU]
                have hP_def : ((1 : QMat) ⊗ₖ P_plus) = (1 / 2 : ℂ) • (Qproj D + ((1 : QMat) ⊗ₖ Kc)) := by
                  simp only [P_plus, Matrix.kronecker_smul, Matrix.kronecker_add]
                rw [hP_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hMoveK, h1]
                have hNeg : (-1 : ℂ) ≠ 1 := by norm_num
                ext ⟨r, x⟩ ⟨s, y⟩
                simp only [Pr_pos, Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, smul_eq_mul, r_pos]
                rcases hs' with h' | h' <;> rcases st.hε₂ with h2' | h2' <;>
                  rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl <;>
                  simp [h', h2', hNeg, pauliZ] <;> ring
              have hUL : (a * Kof k)ᴴ * (a * Kof k) = 1 := by
                rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul, hKL k]
              calc ((1 : QMat) ⊗ₖ P_plus) * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) * ((1 : QMat) ⊗ₖ P_plus)
                  = ((a * Kof k)ᴴ * (a * Kof k)) * ((1 : QMat) ⊗ₖ P_plus) *
                      ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) *
                      ((1 : QMat) ⊗ₖ P_plus) * ((a * Kof k)ᴴ * (a * Kof k)) := by
                        rw [hUL, Matrix.one_mul, Matrix.mul_one]
                _ = (a * Kof k)ᴴ * (((a * Kof k) * ((1 : QMat) ⊗ₖ P_plus) * (a * Kof k)ᴴ) *
                      ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) *
                      ((a * Kof k) * ((1 : QMat) ⊗ₖ P_plus) * (a * Kof k)ᴴ)) * (a * Kof k) := by
                        simp only [Matrix.mul_assoc]
                _ = (a * Kof k)ᴴ * ((Pr_pos ⊗ₖ mediatorSupportProj U) *
                      ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) *
                      (Pr_pos ⊗ₖ mediatorSupportProj U)) * (a * Kof k) := by
                        rw [hP_conj]
                _ = _ := by
                      congr 2; rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
                      congr 1
                      · dsimp only [Pr_pos]; rcases qubit_cases r_pos with hq | hq <;> rw [hq] <;>
                          (ext p q; fin_cases p <;> fin_cases q <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
                      · ext x y; rw [Matrix.mul_apply, Finset.sum_eq_single y]
                        · rw [Matrix.mul_apply, Finset.sum_eq_single x]
                          · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, Matrix.single_apply]
                            by_cases hx : x = u
                            · subst hx; by_cases hy : y = x
                              · subst hy; simp [hu]
                              · simp [Ne.symm hy]
                            · simp [Ne.symm hx]
                          · intro m _ hmx; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hmx)]
                          · simp
                        · intro m _ hmy; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hmy]
                        · simp
            have hAt := congrFun (congrFun hLiftSand (q_u, i)) (q_u, j)
            have hL : (((1 : QMat) ⊗ₖ P_plus) * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) *
                ((1 : QMat) ⊗ₖ P_plus)) (q_u, i) (q_u, j) =
                (P_plus * Matrix.of (fun x y => ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) (q_u, x) (q_u, y)) * P_plus) i j := by
              rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q_u, Matrix.mul_apply]
              · apply Finset.sum_congr rfl; intro m _
                simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
                congr 1; rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q_u, Matrix.mul_apply]
                · apply Finset.sum_congr rfl; intro t _; simp [Matrix.kroneckerMap_apply]
                · intro q _ hq; exact Finset.sum_eq_zero (fun t _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hq)])
                · simp
              · intro q _ hq; exact Finset.sum_eq_zero (fun m _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hq])
              · simp
            have hR : ((a * Kof k)ᴴ * (Pr_pos ⊗ₖ Matrix.single u u (1 : ℂ)) *
                (a * Kof k)) (q_u, i) (q_u, j) = vk i * star (vk j) := by
              rw [hvk_eq i hi, hvk_eq j hj]
              have hVec (x : M) : ((Kof k)ᴴ.mulVec ψ_u) (q_u, x) = (a * Kof k)ᴴ (q_u, x) (r_pos, u) := by
                rw [Matrix.conjTranspose_mul, Matrix.mul_apply, Matrix.mulVec, dotProduct]
                apply Finset.sum_congr rfl; intro p _; rw [hψu_entry p.1 p.2]
              rw [hVec i, hVec j, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r_pos]
              · rw [Finset.sum_eq_single u]
                · have h1 : ((a * Kof k)ᴴ * (Pr_pos ⊗ₖ Matrix.single u u (1 : ℂ))) (q_u, i) (r_pos, u) =
                      (a * Kof k)ᴴ (q_u, i) (r_pos, u) := by
                    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r_pos]
                    · rw [Finset.sum_eq_single u]
                      · dsimp only [Pr_pos]; rcases qubit_cases r_pos with hq | hq <;> simp [hq, Matrix.kroneckerMap_apply]
                      · intro t _ htu; simp [Matrix.kroneckerMap_apply, Ne.symm htu]
                      · simp
                    · intro q _ hq; exact Finset.sum_eq_zero (fun t _ => by
                        dsimp only [Pr_pos]; rcases qubit_cases q with rfl | rfl <;> rcases qubit_cases r_pos with h0 | h0 <;> rw [h0] at hq ⊢
                        · exact absurd rfl hq
                        · simp [Matrix.kroneckerMap_apply]
                        · simp [Matrix.kroneckerMap_apply]
                        · exact absurd rfl hq)
                    · simp
                  rw [h1]; simp [Matrix.conjTranspose_apply]
                · intro m _ hmu
                  have h0' : ((a * Kof k)ᴴ * (Pr_pos ⊗ₖ Matrix.single u u (1 : ℂ))) (q_u, i) (r_pos, m) = 0 := by
                    rw [Matrix.mul_apply, Fintype.sum_prod_type]
                    exact Finset.sum_eq_zero (fun p _ => Finset.sum_eq_zero (fun t _ => by
                      simp [Matrix.kroneckerMap_apply, Ne.symm hmu]))
                  rw [h0', zero_mul]
                · simp
              · intro q _ hq; apply Finset.sum_eq_zero; intro m _
                have h0' : ((a * Kof k)ᴴ * (Pr_pos ⊗ₖ Matrix.single u u (1 : ℂ))) (q_u, i) (q, m) = 0 := by
                  rw [Matrix.mul_apply, Fintype.sum_prod_type]
                  exact Finset.sum_eq_zero (fun p _ => Finset.sum_eq_zero (fun t _ => by
                    dsimp only [Pr_pos]; rcases qubit_cases q with rfl | rfl <;> rcases qubit_cases r_pos with h0 | h0 <;> rw [h0] at hq ⊢
                    · exact absurd rfl hq
                    · rcases qubit_cases p with rfl | rfl <;> simp [Matrix.kroneckerMap_apply]
                    · rcases qubit_cases p with rfl | rfl <;> simp [Matrix.kroneckerMap_apply]
                    · exact absurd rfl hq))
                rw [h0', zero_mul]
              · simp
            rw [← hL, hAt, hR]
          exact ⟨hvk_norm, hvk_P, fun i hi j hj => hSand_vk i j hi hj⟩
        obtain ⟨hv1_n, hv1_P, hv1_sand⟩ := hVk_eig 0
        obtain ⟨_, _, hv2_sand⟩ := hVk_eig 1
        refine ⟨hv1_n, hv1_P, fun i hi j hj => ?_⟩
        rw [← hPplus_D i hi j hj]
        -- Expand `P_plus * D_u * P_plus` via `tiltedWordState_pop_fwd_general`!
        have hP_supp (x y : M) (hx : x ∉ D ∨ y ∉ D) : P_plus x y = 0 := by
          rcases hx with hx | hy
          · simp only [P_plus, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mediatorSupportProj,
              Matrix.diagonal_apply, Kc, Hnorm, hx, false_and, if_false, add_zero]
            by_cases hxy : x = y <;> simp [hxy]
          · simp only [P_plus, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mediatorSupportProj,
              Matrix.diagonal_apply, Kc, Hnorm, hy, and_false, if_false, add_zero]
            by_cases hxy : x = y
            · subst hxy; simp [hy]
            · simp [hxy]
        have hDu_at (x y : M) (hx : x ∈ D) (hy : y ∈ D) :
            compressedEffect ctx.ω.matrix W_next u x y =
              ((sp.μ₁ / 2 : ℝ) : ℂ) * ((a * st.K₁)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * st.K₁)) (q_u, x) (q_u, y) +
              ((sp.μ₂ / 2 : ℝ) : ℂ) * ((a * st.K₂)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * st.K₂)) (q_u, x) (q_u, y) := by
          rw [tiltedWordState_pop_fwd_general ctx.ω.matrix D sp W_next (a * st.K₁) (a * st.K₂) st.U_B st.hUB_L hWn_decomp u x y hx hy]
          have hXk0 (k : Qubit) (a₁ a₂ : Qubit) (hNe : a₂ ≠ q_u ∨ a₁ ≠ q_u) :
              ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) (a₂, x) (a₁, y) = 0 := by
            have hEq : (a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k) =
                (Kof k)ᴴ * (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * a) * Kof k := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            rw [hEq, Matrix.mul_apply, Fintype.sum_prod_type]
            apply Finset.sum_eq_zero; intro q _; apply Finset.sum_eq_zero; intro m _
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            by_cases hq : q = r_u
            · subst hq; rcases hNe with ha2 | ha1
              · rw [Finset.sum_eq_zero (fun p _ => Finset.sum_eq_zero (fun t _ => by
                  rw [ha_pull_u]; by_cases hp : p = r_u
                  · subst hp; rw [Matrix.conjTranspose_apply, hBlk_K k r_u t x hx a₂, if_neg ha2, star_zero, zero_mul]
                  · rcases qubit_cases p with rfl | rfl <;> rcases qubit_cases r_u with h0 | h0 <;> rw [h0] at hp ⊢
                    · exact absurd rfl hp
                    · simp [Matrix.kroneckerMap_apply]
                    · simp [Matrix.kroneckerMap_apply]
                    · exact absurd rfl hp)), zero_mul]
              · rw [hBlk_K k r_u m y hy a₁, if_neg ha1, mul_zero]
            · rw [Finset.sum_eq_zero (fun p _ => Finset.sum_eq_zero (fun t _ => by
                rw [ha_pull_u]; rcases qubit_cases q with rfl | rfl <;> rcases qubit_cases r_u with h0 | h0 <;> rw [h0] at hq ⊢
                · exact absurd rfl hq
                · rcases qubit_cases p with rfl | rfl <;> simp [Matrix.kroneckerMap_apply]
                · rcases qubit_cases p with rfl | rfl <;> simp [Matrix.kroneckerMap_apply]
                · exact absurd rfl hq)), zero_mul]
          congr 1
          · rw [Finset.sum_eq_single q_u]
            · rw [Finset.sum_eq_single q_u]
              · rcases qubit_cases q_u with hq | hq <;> rw [hq]
                · rw [hDec.2.2.2.1]
                · rw [hDec.2.2.2.2.1]
              · intro a₂ _ ha2; have h := hXk0 0 q_u a₂ (Or.inl ha2); simp only [Kof, if_true] at h; rw [h, mul_zero]
              · simp
            · intro a₁ _ ha1; apply Finset.sum_eq_zero; intro a₂ _
              have h := hXk0 0 a₁ a₂ (Or.inr ha1); simp only [Kof, if_true] at h; rw [h, mul_zero]
            · simp
          · rw [Finset.sum_eq_single q_u]
            · rw [Finset.sum_eq_single q_u]
              · rcases qubit_cases q_u with hq | hq <;> rw [hq]
                · rw [hDec.2.2.2.2.2.1]
                · rw [hDec.2.2.2.2.2.2.1]
              · intro a₂ _ ha2; have h := hXk0 1 q_u a₂ (Or.inl ha2); simp only [Kof, show (1 : Qubit) ≠ 0 by decide, if_false] at h; rw [h, mul_zero]
              · simp
            · intro a₁ _ ha1; apply Finset.sum_eq_zero; intro a₂ _
              have h := hXk0 1 a₁ a₂ (Or.inr ha1); simp only [Kof, show (1 : Qubit) ≠ 0 by decide, if_false] at h; rw [h, mul_zero]
            · simp
        symm
        rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ D) (fun y _ hy => by rw [hP_supp y j (Or.inl hy), mul_zero])]
        simp_rw [Matrix.mul_apply]
        have hSub (y : M) (hy : y ∈ D) :
            (∑ x : M, P_plus i x * compressedEffect ctx.ω.matrix W_next u x y) =
            ∑ x ∈ D, P_plus i x * compressedEffect ctx.ω.matrix W_next u x y := by
          rw [Finset.sum_subset (Finset.subset_univ D)]
          intro x _ hx; rw [hP_supp i x (Or.inr hx), zero_mul]
        calc ∑ y ∈ D, (∑ x : M, P_plus i x * compressedEffect ctx.ω.matrix W_next u x y) * P_plus y j
            = ((sp.μ₁ / 2 : ℝ) : ℂ) * (P_plus * Matrix.of (fun x y => ((a * st.K₁)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * st.K₁)) (q_u, x) (q_u, y)) * P_plus) i j +
              ((sp.μ₂ / 2 : ℝ) : ℂ) * (P_plus * Matrix.of (fun x y => ((a * st.K₂)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * st.K₂)) (q_u, x) (q_u, y)) * P_plus) i j := by
                have hExpand (X : CMatrix M M) :
                    (P_plus * X * P_plus) i j = ∑ y ∈ D, (∑ x ∈ D, P_plus i x * X x y) * P_plus y j := by
                  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ D) (fun y _ hy => by rw [hP_supp y j (Or.inl hy), mul_zero])]
                  apply Finset.sum_congr rfl; intro y _; congr 1
                  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ D) (fun x _ hx => by rw [hP_supp i x (Or.inr hx), zero_mul])]
                rw [hExpand, hExpand, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl; intro y hy
                rw [hSub y hy]; simp_rw [← mul_assoc]; rw [← add_mul]; congr 1
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl; intro x hx
                rw [hDu_at x y hx hy]; simp only [Matrix.of_apply, Matrix.mul_assoc]; push_cast; ring
          _ = ((sp.μ₁ / 2 : ℝ) : ℂ) * (v₁ i * star (v₁ j)) + ((sp.μ₂ / 2 : ℝ) : ℂ) * (v₂ i * star (v₂ j)) := by
                have h1 := hv1_sand i hi j hj; have h2 := hv2_sand i hi j hj
                dsimp only [Kof] at h1 h2
                simp only [if_true, show (1 : Qubit) ≠ 0 by decide, if_false] at h1 h2
                rw [h1, h2]
      exact r3_g16_rank1_convex_contra D P_plus (by linarith [sp.hμ₂_pos]) (by linarith [sp.hμ_lt, sp.hμ_sum])
        v₁ v₂ hV_props.1 hV_props.2.1 hV_props.2.2
    · -- **THEOREM B2: Lower-weight 2-vertex component `U₁ = {u, v} ⊆ U` with `d_u ≠ 0`!**
      have hU1_card2 : U₁.card = 2 := by omega
      obtain ⟨v, hvU1, hvu⟩ : ∃ v ∈ U₁, v ≠ u := by
        have hPos : 0 < (U₁.erase u).card := by rw [Finset.card_erase_of_mem huU1, hU1_card2]; omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hPos
        exact ⟨v, Finset.mem_of_mem_erase hv, (Finset.mem_erase.mp hv).1⟩
      have huv : u ≠ v := hvu.symm
      have hU1_eq : U₁ = {u, v} := (Finset.eq_of_subset_of_card_le
        (by intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact huU1
            · rw [Finset.mem_singleton.mp hz']; exact hvU1)
        (by rw [Finset.card_pair huv, hU1_card2])).symm
      have hHuv : H u v ≠ 0 := by
        have hPath := (compOf_eq_iff H hH u v).mp ((Finset.mem_filter.mp huU1).2.trans (Finset.mem_filter.mp hvU1).2.symm)
        cases hPath with
        | refl => exact absurd rfl huv
        | @tail w _ hP hwv =>
          have hwU1 : w ∈ U₁ := by
            have := (compOf_eq_iff H hH u w).mpr hP
            simp [U₁, compSet, this.symm]
          rw [hU1_eq] at hwU1
          rcases Finset.mem_insert.mp hwU1 with rfl | hw'
          · exact (graphAdj_elim H hwv).2
          · exact absurd (Finset.mem_singleton.mp hw') (graphAdj_elim H hwv).1
      -- Apply ALREADY-COMPILED `r3_g16_matching_lower_weight_a_isolation` (`G16Cell1Isolation.lean`)!
      have hIsoA := r3_g16_matching_lower_weight_a_isolation ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0
        a ha hA x₁ y₁ x₂ y₂ hE1 hE2 hNeComp U hPushU u v huv hHuv (hU1_eq ▸ hU1_sub) (hU1_eq ▸ hU1_closed) hdu_ne
      -- Symmetric helper for `aᴴ * Qproj {u, v} * a = Qproj {xa, ya}`!
      have hContraB2 (xa ya : M) (hEa : EdgePair H hH (largeWeight H hH c r0) xa ya)
          (hSubA : ({xa, ya} : Finset M) ⊆ S)
          (hPullA : aᴴ * Qproj ({u, v} : Finset M) * a = Qproj ({xa, ya} : Finset M)) : False := by
        have hvU : v ∈ U := hU1_sub hvU1
        -- `a * Qproj {xa, ya} * aᴴ = Qproj {u, v}`!
        have hPushA : a * Qproj ({xa, ya} : Finset M) * aᴴ = Qproj ({u, v} : Finset M) := by
          rw [← hPullA]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc a aᴴ, haR, Matrix.one_mul, Matrix.mul_one]
        -- Extract unit `+1`-eigenvector `ea` of `Hnorm H κ₀ {xa, ya}` (via `r3_g16_edge_ket_extract`)!
        obtain ⟨ea, hea_supp, hea_norm, hea_eig⟩ := r3_g16_edge_ket_extract H hH hDiag (largeWeight H hH c r0) xa ya hEa κ₀ hκ₀_sq
        -- Actually we want the `st.ε₂`-eigenvector of `Hnorm H κ₀ {xa, ya}` so that `(blk k r)ᴴ *ᵥ ea_s` lies in `V_+`!
        let ea_s : M → ℂ := fun m => if st.ε₂ = 1 then ea m else if m = xa then ea xa else if m = ya then -ea ya else 0
        have hea_s_supp (m : M) (hmx : m ≠ xa) (hmy : m ≠ ya) : ea_s m = 0 := by
          dsimp only [ea_s]; by_cases h1 : st.ε₂ = 1
          · simp [h1, hea_supp m hmx hmy]
          · simp [h1, hmx, hmy]
        have hea_s_norm : ∑ m : M, Complex.normSq (ea_s m) = 1 := by
          rw [← hea_norm]; apply Finset.sum_congr rfl; intro m _
          dsimp only [ea_s]; split_ifs with h1 h2 h3
          · rfl
          · subst h2; rfl
          · subst h3; rw [Complex.normSq_neg]
          · rw [hea_supp m h2 h3]
        have hea_s_Ks : Ks.mulVec ea_s = st.ε₂ • ea_s := by
          have hxyA : xa ≠ ya := fun h => hEa.1 (by rw [h]; exact hDiag ya)
          ext i
          have h1 := congrFun hea_eig i
          rw [Matrix.mulVec, dotProduct] at h1 ⊢
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [← Finset.sum_subset (Finset.subset_univ ({xa, ya} : Finset M))
            (fun k _ hk => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; rw [hea_s_supp k hk.1 hk.2, mul_zero])]
          rw [← Finset.sum_subset (Finset.subset_univ ({xa, ya} : Finset M))
            (fun k _ hk => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; rw [hea_supp k hk.1 hk.2, mul_zero])] at h1
          rw [Finset.sum_pair hxyA] at h1 ⊢
          by_cases hi : i ∈ ({xa, ya} : Finset M)
          · have hiS : i ∈ S := hSubA hi
            have hxaS : xa ∈ S := hSubA (by simp)
            have hyaS : ya ∈ S := hSubA (by simp)
            rcases st.hε₂ with h2 | h2
            · simp only [ea_s, h2, if_true, one_mul, Ks, Hnorm, hi, hiS, hxaS, hyaS,
                Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self] at h1 ⊢
              exact h1
            · have hNeg : (-1 : ℂ) ≠ 1 := by norm_num
              simp only [ea_s, h2, hNeg, if_false, Ks, Hnorm, hi, hiS, hxaS, hyaS,
                Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self, if_true] at h1 ⊢
              rcases Finset.mem_insert.mp hi with rfl | hi'
              · simp only [hDiag, mul_zero, zero_mul, zero_add, if_true, hxyA.symm, if_false] at h1 ⊢
                linear_combination -h1
              · rw [Finset.mem_singleton.mp hi'] at h1 ⊢
                simp only [hDiag, mul_zero, zero_mul, add_zero, if_true, hxyA.symm, if_false] at h1 ⊢
                linear_combination h1
          · have hNotA : i ≠ xa ∧ i ≠ ya := by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hi
            have hH0 (z : M) (hz : z ∈ ({xa, ya} : Finset M)) : H i z = 0 := by
              apply H_eq_zero_across_comp H hH; intro hEq
              have hiC : i ∈ compSet H hH (compOf H hH xa) := by
                have hzC : z ∈ compSet H hH (compOf H hH xa) := by rw [hEa.2.1]; exact hz
                simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and] at hzC ⊢
                exact hEq.trans hzC
              rw [hEa.2.1] at hiC; exact hi hiC
            simp [Ks, Hnorm, hH0 xa (by simp), hH0 ya (by simp), hea_s_supp i hNotA.1 hNotA.2]
        -- Define the 4 unit vectors `e_kr := (blk k r)ᴴ *ᵥ ea_s` in `V_+`!
        let e_kr (k r : Qubit) : M → ℂ := fun m => ((blk k r)ᴴ.mulVec ea_s) m
        -- Shared unitarity of every block `blk k r`: `(blk k r)ᴴ * blk k r = P_D` and `blk k r * (blk k r)ᴴ = P_S`!
        have hBlk_unit (k r : Qubit) :
            (blk k r)ᴴ * blk k r = mediatorSupportProj D ∧ blk k r * (blk k r)ᴴ = mediatorSupportProj S := by
          set q_r := inQubit st.ε₁ r
          have hL : (blk k r)ᴴ * blk k r = mediatorSupportProj D := by
            ext x y; by_cases hx : x ∈ D
            · by_cases hy : y ∈ D
              · have h := congrFun (congrFun (hKL k) (q_r, x)) (q_r, y)
                rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r] at h
                · simp only [Matrix.one_apply, Prod.mk.injEq, true_and] at h
                  rw [Matrix.mul_apply, mediatorSupportProj, Matrix.diagonal_apply]
                  have hS : ∑ m : M, (blk k r)ᴴ x m * blk k r m y =
                      ∑ m : M, (Kof k)ᴴ (q_r, x) (r, m) * Kof k (r, m) (q_r, y) := by
                    apply Finset.sum_congr rfl; intro m _
                    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
                      hBlk_K k r m x hx q_r, hBlk_K k r m y hy q_r, if_pos rfl, if_pos rfl]
                  rw [hS, h]; by_cases hxy : x = y
                  · subst hxy; simp [hx]
                  · simp [hxy]
                · intro q _ hq; apply Finset.sum_eq_zero; intro m _
                  have hNe : q_r ≠ inQubit st.ε₁ q := fun heq => hq ((inQubit_ne_iff st.ε₁ r q).mp heq).symm
                  rw [hBlk_K k q m y hy q_r, if_neg hNe, mul_zero]
                · simp
              · rw [mediatorSupportProj, Matrix.diagonal_apply, if_neg (fun (heq : x = y) => hy (heq ▸ hx)), Matrix.mul_apply]
                exact Finset.sum_eq_zero (fun m _ => by simp [blk, hy])
            · rw [mediatorSupportProj, Matrix.diagonal_apply]
              by_cases hxy : x = y
              · subst hxy; rw [if_pos rfl, if_neg hx, Matrix.mul_apply]
                exact Finset.sum_eq_zero (fun m _ => by simp [blk, Matrix.conjTranspose_apply, hx])
              · rw [if_neg hxy, Matrix.mul_apply]
                exact Finset.sum_eq_zero (fun m _ => by simp [blk, Matrix.conjTranspose_apply, hx])
          have hR : blk k r * (blk k r)ᴴ = mediatorSupportProj S := by
            ext x y; by_cases hx : x ∈ S
            · by_cases hy : y ∈ S
              · have h := congrFun (congrFun (hKR k) (r, x)) (r, y)
                rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q_r] at h
                · simp only [Matrix.one_apply, Prod.mk.injEq, true_and] at h
                  rw [Matrix.mul_apply, mediatorSupportProj, Matrix.diagonal_apply]
                  have hS : ∑ m : M, blk k r x m * (blk k r)ᴴ m y =
                      ∑ m : M, Kof k (r, x) (q_r, m) * (Kof k)ᴴ (q_r, m) (r, y) := by
                    apply Finset.sum_congr rfl; intro m _
                    by_cases hm : m ∈ D
                    · rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
                        hBlk_K k r x m hm q_r, hBlk_K k r y m hm q_r, if_pos rfl, if_pos rfl]
                    · have h0 : Kof k (r, x) (q_r, m) = 0 := by
                        have hInt : Kof k * Qproj D = Qproj S * Kof k := by
                          calc Kof k * Qproj D = (Kof k * Qproj D * (Kof k)ᴴ) * Kof k := by simp only [Matrix.mul_assoc, hKL k, Matrix.mul_one]
                            _ = Qproj S * Kof k := by rw [hKMove k]
                        have h' := congrFun (congrFun hInt (r, x)) (q_r, m)
                        have h1 : (Kof k * Qproj D) (r, x) (q_r, m) = 0 := by
                          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q_r]
                          · rw [Finset.sum_eq_single m]
                            · simp [mediatorSupportProj, hm, Matrix.kroneckerMap_apply]
                            · intro t _ htm; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ htm]
                            · simp
                          · intro q _ hq; exact Finset.sum_eq_zero (fun t _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hq])
                          · simp
                        have h2 : (Qproj S * Kof k) (r, x) (q_r, m) = Kof k (r, x) (q_r, m) := by
                          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
                          · rw [Finset.sum_eq_single x]
                            · simp [mediatorSupportProj, hx, Matrix.kroneckerMap_apply]
                            · intro t _ htx; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm htx)]
                            · simp
                          · intro q _ hq; exact Finset.sum_eq_zero (fun t _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hq)])
                          · simp
                        rw [h1, h2] at h'; exact h'.symm
                      simp [blk, hm, h0]
                  rw [hS, h]; by_cases hxy : x = y
                  · subst hxy; simp [hx]
                  · simp [hxy]
                · intro q _ hq; apply Finset.sum_eq_zero; intro m _
                  by_cases hm : m ∈ D
                  · rw [hBlk_K k r x m hm q, if_neg hq, zero_mul]
                  · have hInt : Kof k * Qproj D = Qproj S * Kof k := by
                      calc Kof k * Qproj D = (Kof k * Qproj D * (Kof k)ᴴ) * Kof k := by simp only [Matrix.mul_assoc, hKL k, Matrix.mul_one]
                        _ = Qproj S * Kof k := by rw [hKMove k]
                    have h' := congrFun (congrFun hInt (r, x)) (q, m)
                    have h1 : (Kof k * Qproj D) (r, x) (q, m) = 0 := by
                      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
                      · rw [Finset.sum_eq_single m]
                        · simp [mediatorSupportProj, hm, Matrix.kroneckerMap_apply]
                        · intro t _ htm; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ htm]
                        · simp
                      · intro p _ hpq; exact Finset.sum_eq_zero (fun t _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hpq])
                      · simp
                    have h2 : (Qproj S * Kof k) (r, x) (q, m) = Kof k (r, x) (q, m) := by
                      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
                      · rw [Finset.sum_eq_single x]
                        · simp [mediatorSupportProj, hx, Matrix.kroneckerMap_apply]
                        · intro t _ htx; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm htx)]
                        · simp
                      · intro p _ hpr; exact Finset.sum_eq_zero (fun t _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hpr)])
                      · simp
                    rw [h1, h2] at h'; rw [h'.symm, zero_mul]
                · simp
              · rw [mediatorSupportProj, Matrix.diagonal_apply, if_neg (fun (heq : x = y) => hy (heq ▸ hx)), Matrix.mul_apply]
                exact Finset.sum_eq_zero (fun m _ => by simp [blk, Matrix.conjTranspose_apply, hy])
            · rw [mediatorSupportProj, Matrix.diagonal_apply]
              by_cases hxy : x = y
              · subst hxy; rw [if_pos rfl, if_neg hx, Matrix.mul_apply]
                exact Finset.sum_eq_zero (fun m _ => by simp [blk, hx])
              · rw [if_neg hxy, Matrix.mul_apply]
                exact Finset.sum_eq_zero (fun m _ => by simp [blk, hx])
          exact ⟨hL, hR⟩
        -- `D_u|_D = α_u • P_D` and `D_v|_D = α_v • P_D`, and `(D_u + D_v)|_D = (1/2) • P_D`!
        obtain ⟨α_u, hDu_α⟩ := hDu_scalar u hu
        obtain ⟨α_v, hDv_α⟩ := hDu_scalar v hvU
        -- On `P_plus`, compute `P_plus * (D_u + D_v) * P_plus = (α_u + α_v) • P_plus` AND evaluate its formula!
        have hSum_DuDv (i j : M) (hi : i ∈ D) (hj : j ∈ D) :
            compressedEffect ctx.ω.matrix W_next u i j + compressedEffect ctx.ω.matrix W_next v i j =
              ((sp.μ₁ / 2 : ℝ) : ℂ) * (((Kof 0)ᴴ * Qproj ({xa, ya} : Finset M) * Kof 0) (inQubit st.ε₁ 0, i) (inQubit st.ε₁ 0, j) +
                ((Kof 0)ᴴ * Qproj ({xa, ya} : Finset M) * Kof 0) (inQubit st.ε₁ 1, i) (inQubit st.ε₁ 1, j)) +
              ((sp.μ₂ / 2 : ℝ) : ℂ) * (((Kof 1)ᴴ * Qproj ({xa, ya} : Finset M) * Kof 1) (inQubit st.ε₁ 0, i) (inQubit st.ε₁ 0, j) +
                ((Kof 1)ᴴ * Qproj ({xa, ya} : Finset M) * Kof 1) (inQubit st.ε₁ 1, i) (inQubit st.ε₁ 1, j)) := by
          have hSingleSum : ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) + ((1 : QMat) ⊗ₖ Matrix.single v v (1 : ℂ)) =
              Qproj ({u, v} : Finset M) := by
            rw [← Matrix.kronecker_add]; congr 1; ext x y
            simp only [Matrix.add_apply, Matrix.single_apply, mediatorSupportProj, Matrix.diagonal_apply,
              Finset.mem_insert, Finset.mem_singleton]
            by_cases hx : x = u
            · rw [hx]; by_cases hy : y = u
              · rw [hy]; simp [huv.symm]
              · simp [Ne.symm hy, huv.symm]
            · by_cases hx2 : x = v
              · rw [hx2]; by_cases hy : y = v
                · rw [hy]; simp [huv]
                · simp [huv, Ne.symm hy]
              · by_cases hy : x = y
                · subst hy; simp [hx, hx2, Ne.symm hx, Ne.symm hx2]
                · simp [Ne.symm hx, Ne.symm hx2, hy]
          have hSumK (k : Qubit) :
              (a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k) +
              (a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single v v (1 : ℂ)) * (a * Kof k) =
              (Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k := by
            calc _ = (Kof k)ᴴ * (aᴴ * (((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) +
                      ((1 : QMat) ⊗ₖ Matrix.single v v (1 : ℂ))) * a) * Kof k := by
                        simp only [Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
              _ = _ := by rw [hSingleSum, hPullA]
          have hOff0 (k : Qubit) (a₁ a₂ : Qubit) (hne : a₁ ≠ a₂) :
              ((Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k) (a₂, i) (a₁, j) = 0 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            apply Finset.sum_eq_zero; intro r _; apply Finset.sum_eq_zero; intro m _
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
            · rw [Finset.sum_eq_single m]
              · rw [Matrix.conjTranspose_apply, hBlk_K k r m i hi a₂, hBlk_K k r m j hj a₁]
                by_cases ha2 : a₂ = inQubit st.ε₁ r
                · rw [if_pos ha2, if_neg (fun ha1 => hne (ha1.trans ha2.symm))]; simp
                · rw [if_neg ha2]; simp
              · intro t _ htm; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ htm]
              · simp
            · intro q _ hqr; exact Finset.sum_eq_zero (fun t _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqr])
            · simp
          rw [tiltedWordState_pop_fwd_general ctx.ω.matrix D sp W_next (a * st.K₁) (a * st.K₂) st.U_B st.hUB_L hWn_decomp u i j hi hj,
              tiltedWordState_pop_fwd_general ctx.ω.matrix D sp W_next (a * st.K₁) (a * st.K₂) st.U_B st.hUB_L hWn_decomp v i j hi hj]
          have hComb (k : Qubit) (R : QMat) (hR00 : R 0 0 = R 1 1) :
              (∑ a₁ : Qubit, ∑ a₂ : Qubit, R a₁ a₂ * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) (a₂, i) (a₁, j)) +
              (∑ a₁ : Qubit, ∑ a₂ : Qubit, R a₁ a₂ * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single v v (1 : ℂ)) * (a * Kof k)) (a₂, i) (a₁, j)) =
              R 0 0 * (((Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k) (inQubit st.ε₁ 0, i) (inQubit st.ε₁ 0, j) +
                ((Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k) (inQubit st.ε₁ 1, i) (inQubit st.ε₁ 1, j)) := by
            rw [← Finset.sum_add_distrib]
            have h1 : ∑ a₁ : Qubit, ((∑ a₂ : Qubit, R a₁ a₂ * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) (a₂, i) (a₁, j)) +
                ∑ a₂ : Qubit, R a₁ a₂ * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single v v (1 : ℂ)) * (a * Kof k)) (a₂, i) (a₁, j)) =
                ∑ a₁ : Qubit, ∑ a₂ : Qubit, R a₁ a₂ * ((Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k) (a₂, i) (a₁, j) := by
              apply Finset.sum_congr rfl; intro a₁ _
              rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro a₂ _
              rw [← mul_add, ← Matrix.add_apply, hSumK k]
            rw [h1, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
            rw [hOff0 k 0 1 (by decide), hOff0 k 1 0 (by decide), mul_zero, mul_zero, add_zero, zero_add, ← hR00]
            have hPerm01 : ((Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k) (0, i) (0, j) +
                ((Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k) (1, i) (1, j) =
                ((Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k) (inQubit st.ε₁ 0, i) (inQubit st.ε₁ 0, j) +
                ((Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k) (inQubit st.ε₁ 1, i) (inQubit st.ε₁ 1, j) := by
              have hNeg : (-1 : ℂ) ≠ 1 := by norm_num
              rcases st.hε₁ with h | h <;> simp [inQubit, h, hNeg, add_comm]
            rw [← mul_add, hPerm01]
          have hC0 := hComb 0 (sliceA_r3 ctx.ω.matrix sp.P₁) (hDec.2.2.2.1.trans hDec.2.2.2.2.1.symm)
          have hC1 := hComb 1 (sliceA_r3 ctx.ω.matrix sp.P₂) (hDec.2.2.2.2.2.1.trans hDec.2.2.2.2.2.2.1.symm)
          simp only [hDec.2.2.2.1, hDec.2.2.2.2.2.1] at hC0 hC1
          dsimp only [Kof] at hC0 hC1 ⊢
          simp only [if_true, show (1 : Qubit) ≠ 0 by decide, if_false] at hC0 hC1 ⊢
          linear_combination hC0 + hC1
        -- From trace of `D_u + D_v`, get `α_u + α_v = 1 / 2`!
        have hα_sum : α_u + α_v = 1 / 2 := by
          have hTrE (k : Qubit) :
              ∑ i ∈ D, (((Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k) (inQubit st.ε₁ 0, i) (inQubit st.ε₁ 0, i) +
                ((Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k) (inQubit st.ε₁ 1, i) (inQubit st.ε₁ 1, i)) = 4 := by
            have hTot : ((Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k).trace = 4 := by
              rw [Matrix.trace_mul_cycle, hKR k, Matrix.one_mul, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin]
              have hCardE : ({xa, ya} : Finset M).card = 2 := Finset.card_pair (fun h => hEa.1 (by rw [h]; exact hDiag ya))
              have hTrP : (mediatorSupportProj ({xa, ya} : Finset M)).trace = 2 := by
                simp only [Matrix.trace, Matrix.diag_apply, mediatorSupportProj, Matrix.diagonal_apply_eq, Finset.sum_boole]
                rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hCardE]; norm_num
              rw [hTrP]; norm_num
            rw [← hTot, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
            rw [← Finset.sum_subset (Finset.subset_univ D)]
            · apply Finset.sum_congr rfl; intro i _
              have hNeg : (-1 : ℂ) ≠ 1 := by norm_num
              rcases st.hε₁ with h | h <;> simp [inQubit, h, hNeg, add_comm]
            · intro i _ hi
              have hQ : Qproj D * ((Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k) =
                  (Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k := by
                have hInt : Qproj D * (Kof k)ᴴ = (Kof k)ᴴ * Qproj S := by
                  calc Qproj D * (Kof k)ᴴ = (Kof k)ᴴ * (Kof k * Qproj D * (Kof k)ᴴ) := by
                        simp only [← Matrix.mul_assoc, hKL k, Matrix.one_mul]
                    _ = (Kof k)ᴴ * Qproj S := by rw [hKMove k]
                have hSE : Qproj S * Qproj ({xa, ya} : Finset M) = Qproj ({xa, ya} : Finset M) := by
                  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]; congr 1; ext x y
                  simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
                  by_cases hxy : x = y
                  · subst hxy; by_cases hx : x ∈ ({xa, ya} : Finset M)
                    · simp [hx, hSubA hx]
                    · simp [hx]
                  · simp [hxy]
                calc Qproj D * ((Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k)
                    = (Qproj D * (Kof k)ᴴ) * Qproj ({xa, ya} : Finset M) * Kof k := by simp only [Matrix.mul_assoc]
                  _ = ((Kof k)ᴴ * (Qproj S * Qproj ({xa, ya} : Finset M))) * Kof k := by
                        rw [hInt]; simp only [Matrix.mul_assoc]
                  _ = _ := by rw [hSE]
              have hZero (q : Qubit) : ((Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k) (q, i) (q, i) = 0 := by
                rw [← congrFun (congrFun hQ (q, i)) (q, i), Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
                · rw [Finset.sum_eq_single i]
                  · simp [mediatorSupportProj, hi, Matrix.kroneckerMap_apply]
                  · intro m _ hmi; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hmi)]
                  · simp
                · intro p _ hpq; exact Finset.sum_eq_zero (fun m _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hpq)])
                · simp
              simp [hZero 0, hZero 1]
          have hSum2 : ∑ i ∈ D, (compressedEffect ctx.ω.matrix W_next u i i + compressedEffect ctx.ω.matrix W_next v i i) = 2 := by
            calc ∑ i ∈ D, (compressedEffect ctx.ω.matrix W_next u i i + compressedEffect ctx.ω.matrix W_next v i i)
                = ((sp.μ₁ / 2 : ℝ) : ℂ) * (∑ i ∈ D, (((Kof 0)ᴴ * Qproj ({xa, ya} : Finset M) * Kof 0) (inQubit st.ε₁ 0, i) (inQubit st.ε₁ 0, i) +
                    ((Kof 0)ᴴ * Qproj ({xa, ya} : Finset M) * Kof 0) (inQubit st.ε₁ 1, i) (inQubit st.ε₁ 1, i))) +
                  ((sp.μ₂ / 2 : ℝ) : ℂ) * (∑ i ∈ D, (((Kof 1)ᴴ * Qproj ({xa, ya} : Finset M) * Kof 1) (inQubit st.ε₁ 0, i) (inQubit st.ε₁ 0, i) +
                    ((Kof 1)ᴴ * Qproj ({xa, ya} : Finset M) * Kof 1) (inQubit st.ε₁ 1, i) (inQubit st.ε₁ 1, i))) := by
                    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                    apply Finset.sum_congr rfl; intro i hi; exact hSum_DuDv i i hi hi
              _ = ((sp.μ₁ / 2 : ℝ) : ℂ) * 4 + ((sp.μ₂ / 2 : ℝ) : ℂ) * 4 := by rw [hTrE 0, hTrE 1]
              _ = 2 := by have h1 : (sp.μ₁ : ℂ) + (sp.μ₂ : ℂ) = 1 := by exact_mod_cast sp.hμ_sum
                          push_cast; linear_combination 2 * h1
          have hSum4 : ∑ i ∈ D, (compressedEffect ctx.ω.matrix W_next u i i + compressedEffect ctx.ω.matrix W_next v i i) = 4 * (α_u + α_v) := by
            have h : ∑ i ∈ D, (compressedEffect ctx.ω.matrix W_next u i i + compressedEffect ctx.ω.matrix W_next v i i) =
                ∑ i ∈ D, (α_u + α_v) := by
              apply Finset.sum_congr rfl; intro i hi; rw [hDu_α i i, hDv_α i i]; simp [mediatorSupportProj, hi]
            rw [h, Finset.sum_const, hc4]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
          rw [hSum4] at hSum2; linear_combination hSum2 / 4
        -- Compute `P_plus * ((Kof k)ᴴ * Qproj {xa, ya} * Kof k)|_{inQubit r, inQubit r} * P_plus = |e_kr k r⟩⟨e_kr k r|`!
        have hekr_props (k r : Qubit) :
            (∑ i ∈ D, Complex.normSq (e_kr k r i) = 1) ∧
            (∀ i ∈ D, (∑ j ∈ D, P_plus i j * e_kr k r j) = e_kr k r i) ∧
            (∀ i ∈ D, ∀ j ∈ D,
              (P_plus * Matrix.of (fun x y => ((Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k) (inQubit st.ε₁ r, x) (inQubit st.ε₁ r, y)) * P_plus) i j =
              e_kr k r i * star (e_kr k r j)) := by
          -- Express `P_E_plus := (1/2) (P_{xa, ya} + st.ε₂ • Hnorm κ₀ {xa, ya}) = |ea_s⟩⟨ea_s|`!
          let P_E : CMatrix M M := (1 / 2 : ℂ) • (mediatorSupportProj ({xa, ya} : Finset M) + st.ε₂ • Hnorm H κ₀ ({xa, ya} : Finset M))
          have hPE_outer : ∀ x y : M, P_E x y = ea_s x * star (ea_s y) := by
            have hPE_h : P_E.IsHermitian := by
              have hε2_r : star st.ε₂ = st.ε₂ := by rcases st.hε₂ with h | h <;> rw [h] <;> simp
              have hPm_h : (mediatorSupportProj ({xa, ya} : Finset M))ᴴ = mediatorSupportProj ({xa, ya} : Finset M) := by
                ext x y; simp only [Matrix.conjTranspose_apply, mediatorSupportProj, Matrix.diagonal_apply]
                by_cases hxy : x = y
                · subst hxy; by_cases hx : x ∈ ({xa, ya} : Finset M) <;> simp [hx]
                · simp [hxy, Ne.symm hxy]
              rw [Matrix.IsHermitian]; simp only [P_E, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
                hPm_h, (Hnorm_isHermitian H hH κ₀ _).eq, hε2_r]; congr 1; norm_num
            have hHE_sq : Hnorm H κ₀ ({xa, ya} : Finset M) * Hnorm H κ₀ ({xa, ya} : Finset M) =
                mediatorSupportProj ({xa, ya} : Finset M) := by
              have hxyA : xa ≠ ya := fun h => hEa.1 (by rw [h]; exact hDiag ya)
              ext x y; rw [Matrix.mul_apply, mediatorSupportProj, Matrix.diagonal_apply]
              rw [← Finset.sum_subset (Finset.subset_univ ({xa, ya} : Finset M)) (fun m _ hm => by simp [Hnorm, hm])]
              rw [Finset.sum_pair hxyA]
              by_cases hx : x = xa
              · rw [hx]; by_cases hy : y = xa
                · rw [hy]; simp only [Hnorm, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self,
                    if_true, hDiag, mul_zero, zero_add]
                  calc (κ₀ : ℂ) * H xa ya * ((κ₀ : ℂ) * H ya xa) = ((κ₀ : ℂ) ^ 2) * (H xa ya * H ya xa) := by ring
                    _ = 1 := by rw [hEa.2.2, hκ₀_sq]
                · by_cases hy2 : y = ya
                  · rw [hy2]; simp [Hnorm, hxyA, hDiag]
                  · simp [Hnorm, hy, Ne.symm hy, hy2]
              · by_cases hx2 : x = ya
                · rw [hx2]; by_cases hy : y = xa
                  · rw [hy]; simp [Hnorm, hxyA, hxyA.symm, hDiag]
                  · by_cases hy2 : y = ya
                    · rw [hy2]; simp only [Hnorm, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self,
                        if_true, hDiag, mul_zero, add_zero]
                      calc (κ₀ : ℂ) * H ya xa * ((κ₀ : ℂ) * H xa ya) = ((κ₀ : ℂ) ^ 2) * (H xa ya * H ya xa) := by ring
                        _ = 1 := by rw [hEa.2.2, hκ₀_sq]
                    · simp [Hnorm, hy, hy2, Ne.symm hy2]
                · by_cases hxy : x = y
                  · subst hxy; simp [Hnorm, hx, hx2]
                  · simp [Hnorm, hx, hx2, hxy]
            have hPE_sq : P_E * P_E = P_E := by
              have hε2_sq : st.ε₂ * st.ε₂ = 1 := by rcases st.hε₂ with h | h <;> rw [h] <;> ring
              have hHP : Hnorm H κ₀ ({xa, ya} : Finset M) * mediatorSupportProj ({xa, ya} : Finset M) = Hnorm H κ₀ ({xa, ya} : Finset M) :=
                Hnorm_mul_proj_right H κ₀ _
              have hPH : mediatorSupportProj ({xa, ya} : Finset M) * Hnorm H κ₀ ({xa, ya} : Finset M) = Hnorm H κ₀ ({xa, ya} : Finset M) :=
                proj_mul_Hnorm_left H κ₀ _
              simp only [P_E, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
                mediatorSupportProj_mul_self, hHP, hPH, hHE_sq]
              ext x y; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
              linear_combination (1 / 4 : ℂ) * mediatorSupportProj ({xa, ya} : Finset M) x y * hε2_sq
            have hPE_tr : P_E.trace = 1 := by
              have hxyA : xa ≠ ya := fun h => hEa.1 (by rw [h]; exact hDiag ya)
              simp only [P_E, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
              have h1 : (mediatorSupportProj ({xa, ya} : Finset M)).trace = 2 := by
                simp only [Matrix.trace, Matrix.diag_apply, mediatorSupportProj, Matrix.diagonal_apply_eq, Finset.sum_boole]
                rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_pair hxyA]; norm_num
              have h2 : (Hnorm H κ₀ ({xa, ya} : Finset M)).trace = 0 := by
                simp only [Matrix.trace, Matrix.diag_apply]; exact Finset.sum_eq_zero (fun i _ => Hnorm_diag_zero H hDiag κ₀ _ i)
              rw [h1, h2]; ring
            have hPE_ne : P_E ≠ 0 := by intro hz; rw [hz, Matrix.trace_zero] at hPE_tr; exact zero_ne_one hPE_tr
            obtain ⟨e₀, he0_n, he0_P, he0_outer⟩ := herm_proj_extract_unit_vec P_E hPE_h hPE_sq hPE_ne
            have hOut := he0_outer hPE_tr
            -- Since `P_E *ᵥ ea_s = ea_s` and `‖ea_s‖ = 1` and `P_E = |e₀⟩⟨e₀|`, `ea_s = ⟨e₀, ea_s⟩ e₀` with `|⟨e₀, ea_s⟩| = 1`!
            have hPE_eas : P_E.mulVec ea_s = ea_s := by
              have hHE_eas : (Hnorm H κ₀ ({xa, ya} : Finset M)).mulVec ea_s = st.ε₂ • ea_s := by
                ext i; have h := congrFun hea_s_Ks i
                rw [Matrix.mulVec, dotProduct] at h ⊢
                rw [← h]; apply Finset.sum_congr rfl; intro m _
                by_cases hm : m = xa ∨ m = ya
                · have hmA : m ∈ ({xa, ya} : Finset M) := by rcases hm with rfl | rfl <;> simp
                  by_cases hi : i ∈ ({xa, ya} : Finset M)
                  · simp [Ks, Hnorm, hi, hmA, hSubA hi, hSubA hmA]
                  · have hHim : H i m = 0 := by
                      apply H_eq_zero_across_comp H hH; intro hEq
                      have hiC : i ∈ compSet H hH (compOf H hH xa) := by
                        have hmC : m ∈ compSet H hH (compOf H hH xa) := by rw [hEa.2.1]; exact hmA
                        simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmC ⊢
                        exact hEq.trans hmC
                      rw [hEa.2.1] at hiC; exact hi hiC
                    simp [Ks, Hnorm, hHim]
                · push_neg at hm; rw [hea_s_supp m hm.1 hm.2, mul_zero, mul_zero]
              have hPM_eas : (mediatorSupportProj ({xa, ya} : Finset M)).mulVec ea_s = ea_s := by
                ext i; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
                · by_cases hi : i ∈ ({xa, ya} : Finset M)
                  · rw [mediatorSupportProj, Matrix.diagonal_apply_eq, if_pos hi, one_mul]
                  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                    simp [mediatorSupportProj, hi, hea_s_supp i hi.1 hi.2]
                · intro m _ hmi; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hmi)]
                · simp
              have hε2_sq : st.ε₂ * st.ε₂ = 1 := by rcases st.hε₂ with h | h <;> rw [h] <;> ring
              simp only [P_E, Matrix.smul_mulVec, Matrix.add_mulVec, hPM_eas, hHE_eas, smul_smul, hε2_sq, one_smul]
              ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
            set lam : ℂ := ∑ m : M, star (e₀ m) * ea_s m
            have heas_eq (x : M) : ea_s x = lam * e₀ x := by
              rw [← congrFun hPE_eas x, Matrix.mulVec, dotProduct]
              simp only [hOut, lam, Finset.sum_mul]; apply Finset.sum_congr rfl; intro m _; ring
            have hlam_unit : lam * star lam = 1 := by
              have hN : ∑ x : M, Complex.normSq (ea_s x) = Complex.normSq lam * ∑ x : M, Complex.normSq (e₀ x) := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; rw [heas_eq x, map_mul]
              rw [hea_s_norm, he0_n, mul_one] at hN
              rw [Complex.star_def, Complex.mul_conj, ← hN]; simp
            intro x y; rw [hOut x y, heas_eq x, heas_eq y, star_mul']
            calc e₀ x * star (e₀ y) = (lam * star lam) * (e₀ x * star (e₀ y)) := by rw [hlam_unit, one_mul]
              _ = lam * e₀ x * (star (e₀ y) * star lam) := by ring
              _ = lam * e₀ x * (star lam * star (e₀ y)) := by ring
          -- Now relate `P_plus * ((Kof k)ᴴ * Qproj {xa, ya} * Kof k)|_{q_r, q_r} * P_plus` directly to `|e_kr k r⟩⟨e_kr k r|`!
          set q_r := inQubit st.ε₁ r
          have hP_conj : Kof k * ((1 : QMat) ⊗ₖ P_plus) * (Kof k)ᴴ =
              (1 : QMat) ⊗ₖ ((1 / 2 : ℂ) • (mediatorSupportProj S + st.ε₂ • Ks)) := by
            have hP_def : ((1 : QMat) ⊗ₖ P_plus) = (1 / 2 : ℂ) • (Qproj D + ((1 : QMat) ⊗ₖ Kc)) := by
              simp only [P_plus, Matrix.kronecker_smul, Matrix.kronecker_add]
            rw [hP_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hKMove k, hKH k]
            simp only [Matrix.kronecker_smul, Matrix.kronecker_add]
          have hLiftSand : ((1 : QMat) ⊗ₖ P_plus) * ((Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k) * ((1 : QMat) ⊗ₖ P_plus) =
              (Kof k)ᴴ * ((1 : QMat) ⊗ₖ P_E) * Kof k := by
            have hMid : ((1 / 2 : ℂ) • (mediatorSupportProj S + st.ε₂ • Ks)) * mediatorSupportProj ({xa, ya} : Finset M) *
                ((1 / 2 : ℂ) • (mediatorSupportProj S + st.ε₂ • Ks)) = P_E := by
              have hSE : mediatorSupportProj S * mediatorSupportProj ({xa, ya} : Finset M) = mediatorSupportProj ({xa, ya} : Finset M) := by
                ext x y; simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
                by_cases hxy : x = y
                · subst hxy; by_cases hx : x ∈ ({xa, ya} : Finset M)
                  · simp [hx, hSubA hx]
                  · simp [hx]
                · simp [hxy]
              have hKsE : Ks * mediatorSupportProj ({xa, ya} : Finset M) = Hnorm H κ₀ ({xa, ya} : Finset M) := by
                ext x y; rw [Matrix.mul_apply, Finset.sum_eq_single y]
                · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, Ks, Hnorm]
                  by_cases hy : y ∈ ({xa, ya} : Finset M)
                  · by_cases hx : x ∈ ({xa, ya} : Finset M)
                    · simp [hx, hy, hSubA hx, hSubA hy]
                    · have hHxy : H x y = 0 := by
                        apply H_eq_zero_across_comp H hH; intro hEq
                        have hxC : x ∈ compSet H hH (compOf H hH xa) := by
                          have hyC : y ∈ compSet H hH (compOf H hH xa) := by rw [hEa.2.1]; exact hy
                          simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and] at hyC ⊢
                          exact hEq.trans hyC
                        rw [hEa.2.1] at hxC; exact hx hxC
                      simp [hx, hy, hHxy]
                  · simp [hy]
                · intro m _ hmy; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hmy]
                · simp
              have hEKs : mediatorSupportProj ({xa, ya} : Finset M) * Ks = Hnorm H κ₀ ({xa, ya} : Finset M) := by
                have h := congrArg Matrix.conjTranspose hKsE
                have hPm_h : (mediatorSupportProj ({xa, ya} : Finset M))ᴴ = mediatorSupportProj ({xa, ya} : Finset M) := by
                  ext x y; simp only [Matrix.conjTranspose_apply, mediatorSupportProj, Matrix.diagonal_apply]
                  by_cases hxy : x = y
                  · subst hxy; by_cases hx : x ∈ ({xa, ya} : Finset M) <;> simp [hx]
                  · simp [hxy, Ne.symm hxy]
                rw [Matrix.conjTranspose_mul, hPm_h, (Hnorm_isHermitian H hH κ₀ S).eq, (Hnorm_isHermitian H hH κ₀ _).eq] at h
                exact h
              have hH_mul_S : Hnorm H κ₀ ({xa, ya} : Finset M) * mediatorSupportProj S = Hnorm H κ₀ ({xa, ya} : Finset M) := by
                ext x y; rw [Matrix.mul_apply, Finset.sum_eq_single y]
                · by_cases hy : y ∈ ({xa, ya} : Finset M)
                  · simp [mediatorSupportProj, hSubA hy]
                  · simp [Hnorm, hy]
                · intro m _ hmy; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hmy]
                · simp
              have hHE_Ks : Hnorm H κ₀ ({xa, ya} : Finset M) * Ks = mediatorSupportProj ({xa, ya} : Finset M) := by
                have h1 : Hnorm H κ₀ ({xa, ya} : Finset M) * Ks =
                    Hnorm H κ₀ ({xa, ya} : Finset M) * (mediatorSupportProj ({xa, ya} : Finset M) * Ks) := by
                  rw [← Matrix.mul_assoc, Hnorm_mul_proj_right]
                rw [h1, hEKs]
                have hxyA : xa ≠ ya := fun h => hEa.1 (by rw [h]; exact hDiag ya)
                ext x y; rw [Matrix.mul_apply, mediatorSupportProj, Matrix.diagonal_apply]
                rw [← Finset.sum_subset (Finset.subset_univ ({xa, ya} : Finset M)) (fun m _ hm => by simp [Hnorm, hm])]
                rw [Finset.sum_pair hxyA]
                by_cases hx : x = xa
                · rw [hx]; by_cases hy : y = xa
                  · rw [hy]; simp only [Hnorm, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self,
                      if_true, hDiag, mul_zero, zero_add]
                    calc (κ₀ : ℂ) * H xa ya * ((κ₀ : ℂ) * H ya xa) = ((κ₀ : ℂ) ^ 2) * (H xa ya * H ya xa) := by ring
                      _ = 1 := by rw [hEa.2.2, hκ₀_sq]
                  · by_cases hy2 : y = ya
                    · rw [hy2]; simp [Hnorm, hxyA, hDiag]
                    · simp [Hnorm, hy, Ne.symm hy, hy2]
                · by_cases hx2 : x = ya
                  · rw [hx2]; by_cases hy : y = xa
                    · rw [hy]; simp [Hnorm, hxyA, hxyA.symm, hDiag]
                    · by_cases hy2 : y = ya
                      · rw [hy2]; simp only [Hnorm, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self,
                          if_true, hDiag, mul_zero, add_zero]
                        calc (κ₀ : ℂ) * H ya xa * ((κ₀ : ℂ) * H xa ya) = ((κ₀ : ℂ) ^ 2) * (H xa ya * H ya xa) := by ring
                          _ = 1 := by rw [hEa.2.2, hκ₀_sq]
                      · simp [Hnorm, hy, hy2, Ne.symm hy2]
                  · by_cases hxy : x = y
                    · subst hxy; simp [Hnorm, hx, hx2]
                    · simp [Hnorm, hx, hx2, hxy]
              have hε2_sq : st.ε₂ * st.ε₂ = 1 := by rcases st.hε₂ with h | h <;> rw [h] <;> ring
              have hES : mediatorSupportProj ({xa, ya} : Finset M) * mediatorSupportProj S = mediatorSupportProj ({xa, ya} : Finset M) := by
                ext x y; simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
                by_cases hxy : x = y
                · subst hxy; by_cases hx : x ∈ ({xa, ya} : Finset M)
                  · simp [hx, hSubA hx]
                  · simp [hx]
                · simp [hxy]
              simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hSE, hKsE,
                hES, hEKs, hH_mul_S, hHE_Ks]
              ext x y; simp only [P_E, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
              linear_combination (1 / 4 : ℂ) * mediatorSupportProj ({xa, ya} : Finset M) x y * hε2_sq
            calc ((1 : QMat) ⊗ₖ P_plus) * ((Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k) * ((1 : QMat) ⊗ₖ P_plus)
                = ((Kof k)ᴴ * Kof k) * ((1 : QMat) ⊗ₖ P_plus) * ((Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k) *
                    ((1 : QMat) ⊗ₖ P_plus) * ((Kof k)ᴴ * Kof k) := by rw [hKL k, Matrix.one_mul, Matrix.mul_one]
              _ = (Kof k)ᴴ * ((Kof k * ((1 : QMat) ⊗ₖ P_plus) * (Kof k)ᴴ) * Qproj ({xa, ya} : Finset M) *
                    (Kof k * ((1 : QMat) ⊗ₖ P_plus) * (Kof k)ᴴ)) * Kof k := by simp only [Matrix.mul_assoc]
              _ = (Kof k)ᴴ * ((1 : QMat) ⊗ₖ P_E) * Kof k := by
                    rw [hP_conj, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hMid]
          have hSand_eq (i j : M) (hi : i ∈ D) (hj : j ∈ D) :
              (P_plus * Matrix.of (fun x y => ((Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k) (q_r, x) (q_r, y)) * P_plus) i j =
              e_kr k r i * star (e_kr k r j) := by
            have hAt := congrFun (congrFun hLiftSand (q_r, i)) (q_r, j)
            have hL : (((1 : QMat) ⊗ₖ P_plus) * ((Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k) * ((1 : QMat) ⊗ₖ P_plus)) (q_r, i) (q_r, j) =
                (P_plus * Matrix.of (fun x y => ((Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k) (q_r, x) (q_r, y)) * P_plus) i j := by
              rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q_r, Matrix.mul_apply]
              · apply Finset.sum_congr rfl; intro m _
                simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]; congr 1
                rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q_r, Matrix.mul_apply]
                · apply Finset.sum_congr rfl; intro t _; simp [Matrix.kroneckerMap_apply]
                · intro q _ hq; exact Finset.sum_eq_zero (fun t _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hq)])
                · simp
              · intro q _ hq; exact Finset.sum_eq_zero (fun m _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hq])
              · simp
            have hR : ((Kof k)ᴴ * ((1 : QMat) ⊗ₖ P_E) * Kof k) (q_r, i) (q_r, j) = e_kr k r i * star (e_kr k r j) := by
              rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
              · have hTerm (m : M) : (((Kof k)ᴴ * ((1 : QMat) ⊗ₖ P_E)) (q_r, i) (r, m)) =
                    (∑ t : M, (blk k r)ᴴ i t * ea_s t) * star (ea_s m) := by
                  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r, Finset.sum_mul]
                  · apply Finset.sum_congr rfl; intro t _
                    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, hPE_outer t m,
                      Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, hBlk_K k r t i hi q_r, if_pos rfl]; ring
                  · intro q _ hq; exact Finset.sum_eq_zero (fun t _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hq])
                  · simp
                simp_rw [hTerm]
                calc ∑ m : M, ((∑ t : M, (blk k r)ᴴ i t * ea_s t) * star (ea_s m)) * Kof k (r, m) (q_r, j)
                    = (∑ t : M, (blk k r)ᴴ i t * ea_s t) * (∑ m : M, star (ea_s m) * blk k r m j) := by
                        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
                        rw [hBlk_K k r m j hj q_r, if_pos rfl]; ring
                  _ = e_kr k r i * star (e_kr k r j) := by
                        simp only [e_kr, Matrix.mulVec, dotProduct, star_sum, star_mul', Matrix.conjTranspose_apply, star_star]
                        congr 1; apply Finset.sum_congr rfl; intro m _; ring
              · intro q _ hq; apply Finset.sum_eq_zero; intro m _
                have hNe : q_r ≠ inQubit st.ε₁ q := fun heq => hq ((inQubit_ne_iff st.ε₁ r q).mp heq).symm
                rw [hBlk_K k q m j hj q_r, if_neg hNe, mul_zero]
              · simp
            rw [← hL, hAt, hR]
          -- Norm & `P_plus` eigenvector property of `e_kr k r` directly from `hBlk_unit` and `hSand_eq`!
          have hekr_norm : ∑ i ∈ D, Complex.normSq (e_kr k r i) = 1 := by
            have hTr1 : ∑ i ∈ D, e_kr k r i * star (e_kr k r i) = 1 := by
              have hEq2 : ∑ i ∈ D, e_kr k r i * star (e_kr k r i) = ∑ x : M, ea_s x * star (ea_s x) := by
                rw [Finset.sum_subset (Finset.subset_univ D) (fun i _ hi => by simp [e_kr, Matrix.mulVec, dotProduct, blk, Matrix.conjTranspose_apply, hi])]
                calc ∑ i : M, e_kr k r i * star (e_kr k r i)
                    = ∑ i : M, ∑ x : M, ∑ y : M,
                        ea_s x * star (blk k r x i) * blk k r y i * star (ea_s y) := by
                        apply Finset.sum_congr rfl; intro i _
                        simp only [e_kr, Matrix.mulVec, dotProduct, star_sum, star_mul', Matrix.conjTranspose_apply, star_star]
                        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _
                        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
                  _ = ∑ x : M, ∑ y : M, ∑ i : M,
                        ea_s x * star (blk k r x i) * blk k r y i * star (ea_s y) := by
                        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_comm]
                  _ = ∑ x : M, ea_s x * star ((blk k r * (blk k r)ᴴ).mulVec ea_s x) := by
                        apply Finset.sum_congr rfl; intro x _
                        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
                          star_sum, star_mul', star_star]
                        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
                        rw [Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
                  _ = ∑ x : M, ea_s x * star (ea_s x) := by
                        rw [(hBlk_unit k r).2]; apply Finset.sum_congr rfl; intro x _; congr 2
                        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
                        · by_cases hx : x ∈ S
                          · simp [mediatorSupportProj, hx]
                          · have hNotE : x ∉ ({xa, ya} : Finset M) := fun hE => hx (hSubA hE)
                            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hNotE
                            simp [mediatorSupportProj, hx, hea_s_supp x hNotE.1 hNotE.2]
                        · intro m _ hmx; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hmx)]
                        · simp
              exact hEq2.trans (by
                have h : ∑ x : M, ea_s x * star (ea_s x) = ((∑ x : M, Complex.normSq (ea_s x) : ℝ) : ℂ) := by
                  push_cast; apply Finset.sum_congr rfl; intro x _; rw [Complex.star_def, Complex.mul_conj]
                rw [h, hea_s_norm]; simp)
            have hL : ∑ i ∈ D, e_kr k r i * star (e_kr k r i) = ((∑ i ∈ D, Complex.normSq (e_kr k r i) : ℝ) : ℂ) := by
              push_cast; apply Finset.sum_congr rfl; intro i _; rw [Complex.star_def, Complex.mul_conj]
            rw [hL] at hTr1; exact_mod_cast hTr1
          -- `P_plus *ᵥ e_kr k r = e_kr k r`:
          have hekr_P : ∀ i ∈ D, (∑ j ∈ D, P_plus i j * e_kr k r j) = e_kr k r i := by
            have hP_sq : P_plus * P_plus = P_plus := by
              have hKcP : Kc * mediatorSupportProj D = Kc := Hnorm_mul_proj_right H κ₀ D
              have hPKc : mediatorSupportProj D * Kc = Kc := proj_mul_Hnorm_left H κ₀ D
              simp only [P_plus, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
                mediatorSupportProj_mul_self, hKcP, hPKc, hKc_sq]
              ext x y; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
            have hP_supp (x y : M) (hx : x ∉ D ∨ y ∉ D) : P_plus x y = 0 := by
              rcases hx with hx | hy
              · simp only [P_plus, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mediatorSupportProj,
                  Matrix.diagonal_apply, Kc, Hnorm, hx, false_and, if_false, add_zero]
                by_cases hxy : x = y <;> simp [hxy]
              · simp only [P_plus, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mediatorSupportProj,
                  Matrix.diagonal_apply, Kc, Hnorm, hy, and_false, if_false, add_zero]
                by_cases hxy : x = y
                · subst hxy; simp [hy]
                · simp [hxy]
            let M_kr : CMatrix M M := Matrix.of (fun x y => ((Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k) (q_r, x) (q_r, y))
            have hMul (x : M) (hx : x ∈ D) :
                ∑ m ∈ D, (P_plus * M_kr * P_plus) x m * e_kr k r m = e_kr k r x := by
              calc ∑ m ∈ D, (P_plus * M_kr * P_plus) x m * e_kr k r m
                  = e_kr k r x * ∑ m ∈ D, star (e_kr k r m) * e_kr k r m := by
                      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m hm; rw [hSand_eq x m hx hm]; ring
                _ = e_kr k r x := by
                      have h1 : ∑ m ∈ D, star (e_kr k r m) * e_kr k r m = 1 := by
                        have h : ∑ m ∈ D, star (e_kr k r m) * e_kr k r m = ((∑ m ∈ D, Complex.normSq (e_kr k r m) : ℝ) : ℂ) := by
                          push_cast; apply Finset.sum_congr rfl; intro m _; rw [Complex.star_def, mul_comm, Complex.mul_conj]
                        rw [h, hekr_norm]; simp
                      rw [h1, mul_one]
            intro i hi
            have hLeft : ∑ j ∈ D, P_plus i j * (∑ m ∈ D, (P_plus * M_kr * P_plus) j m * e_kr k r m) =
                ∑ m ∈ D, (P_plus * M_kr * P_plus) i m * e_kr k r m := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro m _
              simp_rw [← mul_assoc]; rw [← Finset.sum_mul]; congr 1
              have hEq : (P_plus * (P_plus * M_kr * P_plus)) i m = (P_plus * M_kr * P_plus) i m := by
                simp only [← Matrix.mul_assoc, hP_sq]
              rw [← hEq, Matrix.mul_apply, Finset.sum_subset (Finset.subset_univ D)]
              · intro j _ hj; rw [hP_supp i j (Or.inr hj), zero_mul]
            calc ∑ j ∈ D, P_plus i j * e_kr k r j
                = ∑ j ∈ D, P_plus i j * (∑ m ∈ D, (P_plus * M_kr * P_plus) j m * e_kr k r m) := by
                    apply Finset.sum_congr rfl; intro j hj; rw [hMul j hj]
              _ = e_kr k r i := hLeft.trans (hMul i hi)
          exact ⟨hekr_norm, hekr_P, fun i hi j hj => hSand_eq i j hi hj⟩
        -- Now obtain the `V_+` sum identity `(μ₁/2)(|e_00⟩⟨e_00| + |e_01⟩⟨e_01|) + (μ₂/2)(|e_10⟩⟨e_10| + |e_11⟩⟨e_11|) = (1/2) P_plus`!
        have hPplus_sum (i j : M) (hi : i ∈ D) (hj : j ∈ D) :
            ((sp.μ₁ / 2 : ℝ) : ℂ) * (e_kr 0 0 i * star (e_kr 0 0 j) + e_kr 0 1 i * star (e_kr 0 1 j)) +
            ((sp.μ₂ / 2 : ℝ) : ℂ) * (e_kr 1 0 i * star (e_kr 1 0 j) + e_kr 1 1 i * star (e_kr 1 1 j)) =
            ((1 / 2 : ℝ) : ℂ) * P_plus i j := by
          have hPsq : P_plus * P_plus = P_plus := by
            have hKcP : Kc * mediatorSupportProj D = Kc := Hnorm_mul_proj_right H κ₀ D
            have hPKc : mediatorSupportProj D * Kc = Kc := proj_mul_Hnorm_left H κ₀ D
            simp only [P_plus, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
              mediatorSupportProj_mul_self, hKcP, hPKc, hKc_sq]
            ext x y; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
          have hPP : P_plus * mediatorSupportProj D = P_plus := by
            have hKcP : Kc * mediatorSupportProj D = Kc := Hnorm_mul_proj_right H κ₀ D
            simp only [P_plus, Matrix.smul_mul, Matrix.add_mul, mediatorSupportProj_mul_self, hKcP]
          have hSum_mat : compressedEffect ctx.ω.matrix W_next u + compressedEffect ctx.ω.matrix W_next v =
              (1 / 2 : ℂ) • mediatorSupportProj D := by
            ext x y; simp only [Matrix.add_apply, hDu_α x y, hDv_α x y, Matrix.smul_apply, smul_eq_mul]
            rw [← add_mul, hα_sum]
          have hRHS : (P_plus * (compressedEffect ctx.ω.matrix W_next u + compressedEffect ctx.ω.matrix W_next v) * P_plus) i j =
              ((1 / 2 : ℝ) : ℂ) * P_plus i j := by
            rw [hSum_mat, Matrix.mul_smul P_plus (1 / 2 : ℂ), Matrix.smul_mul (1 / 2 : ℂ), hPP, hPsq]; simp
          rw [← hRHS]
          have hP_supp (x y : M) (hx : x ∉ D ∨ y ∉ D) : P_plus x y = 0 := by
            rcases hx with hx | hy
            · simp only [P_plus, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mediatorSupportProj,
                Matrix.diagonal_apply, Kc, Hnorm, hx, false_and, if_false, add_zero]
              by_cases hxy : x = y <;> simp [hxy]
            · simp only [P_plus, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mediatorSupportProj,
                Matrix.diagonal_apply, Kc, Hnorm, hy, and_false, if_false, add_zero]
              by_cases hxy : x = y
              · subst hxy; simp [hy]
              · simp [hxy]
          have hExpand (X : CMatrix M M) :
              (P_plus * X * P_plus) i j = ∑ y ∈ D, (∑ x ∈ D, P_plus i x * X x y) * P_plus y j := by
            rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ D) (fun y _ hy => by rw [hP_supp y j (Or.inl hy), mul_zero])]
            apply Finset.sum_congr rfl; intro y _; congr 1
            rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ D) (fun x _ hx => by rw [hP_supp i x (Or.inr hx), zero_mul])]
          rw [← (hekr_props 0 0).2.2 i hi j hj, ← (hekr_props 0 1).2.2 i hi j hj,
              ← (hekr_props 1 0).2.2 i hi j hj, ← (hekr_props 1 1).2.2 i hi j hj]
          rw [hExpand, hExpand, hExpand, hExpand, hExpand]
          simp_rw [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro y hy
          simp_rw [← mul_assoc, ← add_mul]; congr 1
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro x hx
          have hS := hSum_DuDv x y hx hy
          simp only [Matrix.add_apply, Matrix.of_apply] at hS ⊢
          rw [hS]; ring
        -- NOW SPLIT ON `Y₁ 1 0 ≠ 0` vs `Y₁ 1 0 = 0`!
        by_cases hY1_ne : sliceA_r3 ctx.ω.matrix sp.P₁ 1 0 ≠ 0
        · -- `Y₁ 1 0 ≠ 0`: by `tiltedWordState_swappedFalse_rel_comm`, `(blk k 0)ᴴ * blk k 1 ∈ span(P_D, Kc)`,
          -- hence `e_kr k 1 i * star (e_kr k 1 j) = e_kr k 0 i * star (e_kr k 0 j)` for `i, j ∈ D`!
          obtain ⟨hBlk01, _⟩ := tiltedWordState_swappedFalse_rel_comm ctx H hH hDiag hNe hKern hSlice hr
            c hc r0 hr0 g hg hG κ₀ hκ₀_sq sp hS12_ne hS12_00 hS12_11 hY1_ne W hW S st hSw
          dsimp only at hBlk01
          have hSameOuter (k : Qubit) (i j : M) (hi : i ∈ D) (hj : j ∈ D) :
              e_kr k 1 i * star (e_kr k 1 j) = e_kr k 0 i * star (e_kr k 0 j) := by
            obtain ⟨a_k, b_k, hRel_k⟩ := hBlk01 k
            have hPD_h : (mediatorSupportProj D)ᴴ = mediatorSupportProj D := by
              ext x y; simp only [Matrix.conjTranspose_apply, mediatorSupportProj, Matrix.diagonal_apply]
              by_cases hxy : x = y
              · subst hxy; by_cases hx : x ∈ D <;> simp [hx]
              · simp [hxy, Ne.symm hxy]
            have hKc_h : Kcᴴ = Kc := (Hnorm_isHermitian H hH κ₀ D).eq
            have hBlk1_eq : (blk k 1)ᴴ = (star a_k • mediatorSupportProj D + star b_k • Kc) * (blk k 0)ᴴ := by
              have hAdj : (blk k 1)ᴴ * blk k 0 = star a_k • mediatorSupportProj D + star b_k • Kc := by
                have h := congrArg Matrix.conjTranspose hRel_k
                simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_add,
                  Matrix.conjTranspose_smul] at h
                change (blk k 1)ᴴ * blk k 0 = star a_k • (mediatorSupportProj D)ᴴ + star b_k • Kcᴴ at h
                rw [hPD_h, hKc_h] at h; exact h
              have hSuppL : (blk k 1)ᴴ * mediatorSupportProj S = (blk k 1)ᴴ := by
                ext x y; rw [Matrix.mul_apply, Finset.sum_eq_single y]
                · by_cases hy : y ∈ S <;> simp [blk, Matrix.conjTranspose_apply, mediatorSupportProj, hy]
                · intro m _ hmy; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hmy]
                · simp
              calc (blk k 1)ᴴ = (blk k 1)ᴴ * mediatorSupportProj S := hSuppL.symm
                _ = (blk k 1)ᴴ * (blk k 0 * (blk k 0)ᴴ) := by rw [(hBlk_unit k 0).2]
                _ = ((blk k 1)ᴴ * blk k 0) * (blk k 0)ᴴ := by simp only [Matrix.mul_assoc]
                _ = _ := by rw [hAdj]
            have hUnit : (a_k + b_k) * star (a_k + b_k) = 1 := by
              have hU : (a_k • mediatorSupportProj D + b_k • Kc) * (star a_k • mediatorSupportProj D + star b_k • Kc) =
                  mediatorSupportProj D := by
                have hAdj : ((blk k 0)ᴴ * blk k 1)ᴴ = star a_k • mediatorSupportProj D + star b_k • Kc := by
                  rw [hRel_k, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hPD_h, hKc_h]
                rw [← hRel_k, ← hAdj]
                have hSuppL : (blk k 0)ᴴ * mediatorSupportProj S = (blk k 0)ᴴ := by
                  ext x y; rw [Matrix.mul_apply, Finset.sum_eq_single y]
                  · by_cases hy : y ∈ S <;> simp [blk, Matrix.conjTranspose_apply, mediatorSupportProj, hy]
                  · intro m _ hmy; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hmy]
                  · simp
                calc ((blk k 0)ᴴ * blk k 1) * ((blk k 0)ᴴ * blk k 1)ᴴ
                    = (blk k 0)ᴴ * (blk k 1 * (blk k 1)ᴴ) * blk k 0 := by
                        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
                  _ = ((blk k 0)ᴴ * mediatorSupportProj S) * blk k 0 := by rw [(hBlk_unit k 1).2]
                  _ = mediatorSupportProj D := by rw [hSuppL, (hBlk_unit k 0).1]
              have hKcP : Kc * mediatorSupportProj D = Kc := Hnorm_mul_proj_right H κ₀ D
              have hPKc : mediatorSupportProj D * Kc = Kc := proj_mul_Hnorm_left H κ₀ D
              have hExpand : (a_k * star a_k + b_k * star b_k) • mediatorSupportProj D +
                  (a_k * star b_k + b_k * star a_k) • Kc = mediatorSupportProj D := by
                conv_rhs => rw [← hU]
                simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
                  mediatorSupportProj_mul_self, hKcP, hPKc, hKc_sq]
                ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
              have hDiag1 : a_k * star a_k + b_k * star b_k = 1 := by
                have h := congrFun (congrFun hExpand r0) r0
                have hKc0 : Kc r0 r0 = 0 := Hnorm_diag_zero H hDiag κ₀ D r0
                simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mediatorSupportProj,
                  Matrix.diagonal_apply_eq, hr0, if_true, mul_one, hKc0, mul_zero, add_zero] at h
                exact h
              have hEdgeD : ∃ q ∈ D, r0 ≠ q ∧ H r0 q ≠ 0 := by
                by_contra hAll; push_neg at hAll
                have hSq := congrFun (congrFun hKc_sq r0) r0
                rw [Matrix.mul_apply, mediatorSupportProj, Matrix.diagonal_apply_eq, if_pos hr0] at hSq
                have h0 : ∑ k : M, Kc r0 k * Kc k r0 = 0 := Finset.sum_eq_zero fun k _ => by
                  by_cases hk : k ∈ D
                  · by_cases hkr : r0 = k
                    · rw [← hkr, show Kc r0 r0 = 0 from Hnorm_diag_zero H hDiag κ₀ D r0, zero_mul]
                    · simp [Kc, Hnorm, hAll k hk hkr]
                  · simp [Kc, Hnorm, hk]
                rw [h0] at hSq; exact zero_ne_one hSq
              obtain ⟨q, hqD, hpq, hHpq⟩ := hEdgeD
              have hOff0 : a_k * star b_k + b_k * star a_k = 0 := by
                have h := congrFun (congrFun hExpand r0) q
                simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mediatorSupportProj,
                  Matrix.diagonal_apply_ne _ hpq, mul_zero, zero_add, Kc, Hnorm, hr0, hqD, and_self, if_true] at h
                exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (Complex.ofReal_ne_zero.mpr hκ₀_ne) hHpq)
              rw [star_add]; linear_combination hDiag1 + hOff0
            have hScale (x : M) (hx : x ∈ D) : e_kr k 1 x = star (a_k + b_k) * e_kr k 0 x := by
              have h1 : e_kr k 1 x = ((star a_k • mediatorSupportProj D + star b_k • Kc).mulVec (e_kr k 0)) x := by
                dsimp only [e_kr]; rw [hBlk1_eq, ← Matrix.mulVec_mulVec]
              rw [h1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
                Pi.smul_apply, smul_eq_mul, smul_eq_mul]
              have hPD_e : (mediatorSupportProj D).mulVec (e_kr k 0) x = e_kr k 0 x := by
                rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
                · simp [mediatorSupportProj, hx]
                · intro m _ hmx; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hmx)]
                · simp
              have hKc_e : Kc.mulVec (e_kr k 0) x = e_kr k 0 x := by
                have hP := (hekr_props k 0).2.1 x hx
                have hExpandP : ∑ m ∈ D, P_plus x m * e_kr k 0 m = (1 / 2 : ℂ) * (e_kr k 0 x + Kc.mulVec (e_kr k 0) x) := by
                  rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ D) (fun m _ hm => by simp [Kc, Hnorm, hm])]
                  have hSum1 : ∑ m ∈ D, mediatorSupportProj D x m * e_kr k 0 m = e_kr k 0 x := by
                    rw [Finset.sum_eq_single x]
                    · simp [mediatorSupportProj, hx]
                    · intro m _ hmx; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hmx)]
                    · intro hx'; exact absurd hx hx'
                  rw [← hSum1, ← Finset.sum_add_distrib, Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro m _
                  simp only [P_plus, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
                rw [hExpandP] at hP; linear_combination 2 * hP
              rw [hPD_e, hKc_e, star_add]; ring
            rw [hScale i hi, hScale j hj, star_mul', star_star]
            calc star (a_k + b_k) * e_kr k 0 i * ((a_k + b_k) * star (e_kr k 0 j))
                = ((a_k + b_k) * star (a_k + b_k)) * (e_kr k 0 i * star (e_kr k 0 j)) := by ring
              _ = e_kr k 0 i * star (e_kr k 0 j) := by rw [hUnit, one_mul]
          refine r3_g16_rank1_convex_contra D P_plus (c₁ := sp.μ₁) (c₂ := sp.μ₂) (α := 1 / 2)
            (by linarith [sp.hμ₂_pos]) (by linarith [sp.hμ_lt, sp.hμ_sum])
            (e_kr 0 0) (e_kr 1 0) (hekr_props 0 0).1 (hekr_props 0 0).2.1 (fun i hi j hj => ?_)
          have h := hPplus_sum i j hi hj
          rw [hSameOuter 0 i j hi hj, hSameOuter 1 i j hi hj] at h
          push_cast at h ⊢; linear_combination h
        · -- `Y₁ 1 0 = 0`: BOTH `Y₁` and `Y₂` are diagonal, so `α_u = 1/4 = α_v`, hence `D_u - D_v = 0`!
          -- On `V_+`, `0 = d_u' * ((μ₁/2)(|e_00⟩⟨e_00| - |e_01⟩⟨e_01|) + (μ₂/2)(|e_10⟩⟨e_10| - |e_11⟩⟨e_11|))`!
          -- Divide by `d_u' ≠ 0` and add to `hPplus_sum` → `μ₁ |e_00⟩⟨e_00| + μ₂ |e_10⟩⟨e_10| = (1/2) P_plus`, contra `μ₁ > 1/2`!
          push_neg at hY1_ne
          have hY1_01 : sliceA_r3 ctx.ω.matrix sp.P₁ 0 1 = 0 := by
            have h01 : sliceA_r3 ctx.ω.matrix sp.P₁ 0 1 = star (sliceA_r3 ctx.ω.matrix sp.P₁ 1 0) :=
              (congrFun (congrFun hDec.1.eq 0) 1).symm
            rw [h01, hY1_ne, star_zero]
          have hY2_10 : sliceA_r3 ctx.ω.matrix sp.P₂ 1 0 = 0 := by
            rw [hDec.2.2.2.2.2.2.2.2, hY1_ne, neg_zero]
          have hY2_01 : sliceA_r3 ctx.ω.matrix sp.P₂ 0 1 = 0 := by
            have h01 : sliceA_r3 ctx.ω.matrix sp.P₂ 0 1 = star (sliceA_r3 ctx.ω.matrix sp.P₂ 1 0) :=
              (congrFun (congrFun hDec.2.1.eq 0) 1).symm
            rw [h01, hY2_10, star_zero]
          -- Compute `compressedEffect ω W_next z` for ANY `z ∈ U` using diagonal `Y₁, Y₂`:
          have hDz_diagY (z : M) (i j : M) (hi : i ∈ D) (hj : j ∈ D) :
              compressedEffect ctx.ω.matrix W_next z i j =
                ((sp.μ₁ / 2 : ℝ) : ℂ) * (((a * Kof 0)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single z z (1 : ℂ)) * (a * Kof 0)) (inQubit st.ε₁ 0, i) (inQubit st.ε₁ 0, j) +
                  ((a * Kof 0)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single z z (1 : ℂ)) * (a * Kof 0)) (inQubit st.ε₁ 1, i) (inQubit st.ε₁ 1, j)) +
                ((sp.μ₂ / 2 : ℝ) : ℂ) * (((a * Kof 1)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single z z (1 : ℂ)) * (a * Kof 1)) (inQubit st.ε₁ 0, i) (inQubit st.ε₁ 0, j) +
                  ((a * Kof 1)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single z z (1 : ℂ)) * (a * Kof 1)) (inQubit st.ε₁ 1, i) (inQubit st.ε₁ 1, j)) := by
            rw [tiltedWordState_pop_fwd_general ctx.ω.matrix D sp W_next (a * st.K₁) (a * st.K₂) st.U_B st.hUB_L hWn_decomp z i j hi hj]
            simp only [Fin.sum_univ_two, hDec.2.2.2.1, hDec.2.2.2.2.1, hDec.2.2.2.2.2.1, hDec.2.2.2.2.2.2.1,
              hY1_ne, hY1_01, hY2_10, hY2_01, zero_mul, add_zero, zero_add]
            have hPerm (X : Gate) : X (0, i) (0, j) + X (1, i) (1, j) =
                X (inQubit st.ε₁ 0, i) (inQubit st.ε₁ 0, j) + X (inQubit st.ε₁ 1, i) (inQubit st.ε₁ 1, j) := by
              have hNeg : (-1 : ℂ) ≠ 1 := by norm_num
              rcases st.hε₁ with h | h <;> simp [inQubit, h, hNeg, add_comm]
            have hP0 := hPerm ((a * Kof 0)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single z z (1 : ℂ)) * (a * Kof 0))
            have hP1 := hPerm ((a * Kof 1)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single z z (1 : ℂ)) * (a * Kof 1))
            simp only [Kof, if_true, show (1 : Qubit) ≠ 0 by decide, if_false] at hP0 hP1 ⊢
            linear_combination ((sp.μ₁ / 2 : ℝ) : ℂ) * hP0 + ((sp.μ₂ / 2 : ℝ) : ℂ) * hP1
          -- Trace gives `α_u = 1/4` and `α_v = 1/4`, so `D_u - D_v = 0` on `D`!
          have hAlphaQuarter (z : M) (hz : z ∈ U) (α_z : ℂ)
              (hDz_α : ∀ i j, compressedEffect ctx.ω.matrix W_next z i j = α_z * mediatorSupportProj D i j) :
              α_z = 1 / 4 := by
            have hTrZ (k : Qubit) :
                ∑ i ∈ D, (((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single z z (1 : ℂ)) * (a * Kof k)) (inQubit st.ε₁ 0, i) (inQubit st.ε₁ 0, i) +
                  ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single z z (1 : ℂ)) * (a * Kof k)) (inQubit st.ε₁ 1, i) (inQubit st.ε₁ 1, i)) = 2 := by
              have hUL : (a * Kof k)ᴴ * (a * Kof k) = 1 := by
                rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul, hKL k]
              have hUR : (a * Kof k) * (a * Kof k)ᴴ = 1 := mul_eq_one_comm.mp hUL
              have hTot : ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single z z (1 : ℂ)) * (a * Kof k)).trace = 2 := by
                rw [Matrix.trace_mul_cycle, hUR, Matrix.one_mul, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin]
                have hTrS : (Matrix.single z z (1 : ℂ)).trace = 1 := by
                  simp only [Matrix.trace, Matrix.diag_apply, Matrix.single_apply]
                  rw [Finset.sum_eq_single z]
                  · simp
                  · intro x _ hxz; simp [Ne.symm hxz]
                  · simp
                rw [hTrS]; norm_num
              rw [← hTot, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
              rw [← Finset.sum_subset (Finset.subset_univ D)]
              · apply Finset.sum_congr rfl; intro i _
                have hNeg : (-1 : ℂ) ≠ 1 := by norm_num
                rcases st.hε₁ with h | h <;> simp [inQubit, h, hNeg, add_comm]
              · intro i _ hi
                have hQ : Qproj D * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single z z (1 : ℂ)) * (a * Kof k)) =
                    (a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single z z (1 : ℂ)) * (a * Kof k) := by
                  have hMoveK : (a * Kof k) * Qproj D * (a * Kof k)ᴴ = Qproj U := by
                    calc (a * Kof k) * Qproj D * (a * Kof k)ᴴ
                        = a * (Kof k * Qproj D * (Kof k)ᴴ) * aᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
                      _ = Qproj U := by rw [hKMove k, hPushU]
                  have hUz : Qproj U * ((1 : QMat) ⊗ₖ Matrix.single z z (1 : ℂ)) =
                      ((1 : QMat) ⊗ₖ Matrix.single z z (1 : ℂ)) := by
                    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]; congr 1; ext x y
                    rw [Matrix.mul_apply, Finset.sum_eq_single x]
                    · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, Matrix.single_apply]
                      by_cases hx : x = z
                      · rw [hx]; simp [hz]
                      · simp [Ne.symm hx]
                    · intro m _ hmx; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hmx)]
                    · simp
                  calc Qproj D * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single z z (1 : ℂ)) * (a * Kof k))
                      = ((a * Kof k)ᴴ * (a * Kof k)) * Qproj D * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single z z (1 : ℂ)) * (a * Kof k)) := by
                            rw [hUL, Matrix.one_mul]
                    _ = (a * Kof k)ᴴ * (((a * Kof k) * Qproj D * (a * Kof k)ᴴ) *
                          ((1 : QMat) ⊗ₖ Matrix.single z z (1 : ℂ))) * (a * Kof k) := by
                            simp only [Matrix.mul_assoc]
                    _ = _ := by rw [hMoveK, hUz]
                have hZero (q : Qubit) : ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single z z (1 : ℂ)) * (a * Kof k)) (q, i) (q, i) = 0 := by
                  rw [← congrFun (congrFun hQ (q, i)) (q, i), Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
                  · rw [Finset.sum_eq_single i]
                    · simp [mediatorSupportProj, hi, Matrix.kroneckerMap_apply]
                    · intro m _ hmi; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hmi)]
                    · simp
                  · intro p _ hpq; exact Finset.sum_eq_zero (fun m _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hpq)])
                  · simp
                simp only [Matrix.diag_apply, hZero 0, hZero 1, add_zero]
            have hSum1 : ∑ i ∈ D, compressedEffect ctx.ω.matrix W_next z i i = 1 := by
              calc ∑ i ∈ D, compressedEffect ctx.ω.matrix W_next z i i
                  = ((sp.μ₁ / 2 : ℝ) : ℂ) * (∑ i ∈ D, (((a * Kof 0)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single z z (1 : ℂ)) * (a * Kof 0)) (inQubit st.ε₁ 0, i) (inQubit st.ε₁ 0, i) +
                      ((a * Kof 0)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single z z (1 : ℂ)) * (a * Kof 0)) (inQubit st.ε₁ 1, i) (inQubit st.ε₁ 1, i))) +
                    ((sp.μ₂ / 2 : ℝ) : ℂ) * (∑ i ∈ D, (((a * Kof 1)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single z z (1 : ℂ)) * (a * Kof 1)) (inQubit st.ε₁ 0, i) (inQubit st.ε₁ 0, i) +
                      ((a * Kof 1)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single z z (1 : ℂ)) * (a * Kof 1)) (inQubit st.ε₁ 1, i) (inQubit st.ε₁ 1, i))) := by
                      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                      apply Finset.sum_congr rfl; intro i hi; exact hDz_diagY z i i hi hi
                _ = ((sp.μ₁ / 2 : ℝ) : ℂ) * 2 + ((sp.μ₂ / 2 : ℝ) : ℂ) * 2 := by rw [hTrZ 0, hTrZ 1]
                _ = 1 := by have h1 : (sp.μ₁ : ℂ) + (sp.μ₂ : ℂ) = 1 := by exact_mod_cast sp.hμ_sum
                            push_cast; linear_combination h1
            have hSum4 : ∑ i ∈ D, compressedEffect ctx.ω.matrix W_next z i i = 4 * α_z := by
              have h : ∑ i ∈ D, compressedEffect ctx.ω.matrix W_next z i i = ∑ i ∈ D, α_z := by
                apply Finset.sum_congr rfl; intro i hi; rw [hDz_α i i]; simp [mediatorSupportProj, hi]
              rw [h, Finset.sum_const, hc4]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
            rw [hSum4] at hSum1; linear_combination hSum1 / 4
          have hDiff0 (i j : M) : compressedEffect ctx.ω.matrix W_next u i j - compressedEffect ctx.ω.matrix W_next v i j = 0 := by
            rw [hDu_α i j, hDv_α i j, hAlphaQuarter u hu α_u hDu_α, hAlphaQuarter v hvU α_v hDv_α, sub_self]
          -- Now compute `Q_+ * Z_2 * Q_+ = d_u' • Q_+` and `Q_- * Z_2 * Q_- = (-d_u') • Q_-` on `U₁ = {u, v}`!
          let M2 : CMatrix M M := B₀ * mediatorSupportProj ({u, v} : Finset M)
          let Z2 : CMatrix M M := Matrix.single u u (1 : ℂ) - Matrix.single v v (1 : ℂ)
          let Qp : CMatrix M M := (1 / 2 : ℂ) • (mediatorSupportProj ({u, v} : Finset M) + M2)
          let Qm : CMatrix M M := (1 / 2 : ℂ) • (mediatorSupportProj ({u, v} : Finset M) - M2)
          set du' : ℂ := ((F'.DK e3Vec u / 2 : ℝ) : ℂ)
          have hdu'_ne : du' ≠ 0 := by
            intro hz; have hR : F'.DK e3Vec u / 2 = 0 := Complex.ofReal_eq_zero.mp hz
            exact hdu_ne (by linarith)
          -- `aᴴ * (1_A ⊗ M2) * a = pauliZ ⊗ P_{xa, ya}`!
          have hPull_M2 : aᴴ * ((1 : QMat) ⊗ₖ M2) * a = pauliZ ⊗ₖ mediatorSupportProj ({xa, ya} : Finset M) := by
            have hB0_pull : aᴴ * ((1 : QMat) ⊗ₖ B₀) * a = pauliZ ⊗ₖ mediatorSupportProj S := by
              calc aᴴ * ((1 : QMat) ⊗ₖ B₀) * a = aᴴ * (a * (pauliZ ⊗ₖ mediatorSupportProj S) * aᴴ) * a := by rw [hZ_B0]
                _ = (aᴴ * a) * (pauliZ ⊗ₖ mediatorSupportProj S) * (aᴴ * a) := by simp only [Matrix.mul_assoc]
                _ = pauliZ ⊗ₖ mediatorSupportProj S := by rw [haL, Matrix.one_mul, Matrix.mul_one]
            calc aᴴ * ((1 : QMat) ⊗ₖ M2) * a
                = (aᴴ * ((1 : QMat) ⊗ₖ B₀) * a) * (aᴴ * Qproj ({u, v} : Finset M) * a) := by
                    calc aᴴ * ((1 : QMat) ⊗ₖ M2) * a
                        = aᴴ * (((1 : QMat) ⊗ₖ B₀) * (a * aᴴ) * Qproj ({u, v} : Finset M)) * a := by
                            rw [haR, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
                      _ = _ := by simp only [Matrix.mul_assoc]
              _ = (pauliZ ⊗ₖ mediatorSupportProj S) * Qproj ({xa, ya} : Finset M) := by rw [hB0_pull, hPullA]
              _ = pauliZ ⊗ₖ mediatorSupportProj ({xa, ya} : Finset M) := by
                    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]; congr 1; ext x y
                    simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
                    by_cases hxy : x = y
                    · subst hxy; by_cases hx : x ∈ ({xa, ya} : Finset M)
                      · simp [hx, hSubA hx]
                      · simp [hx]
                    · simp [hxy]
          -- Trace gives `B₀ u u + B₀ v v = 0`, so `M2 v v = -du'`!
          have hM2_tr0 : M2.trace = 0 := by
            have h1 : ((1 : QMat) ⊗ₖ M2).trace = (pauliZ ⊗ₖ mediatorSupportProj ({xa, ya} : Finset M)).trace := by
              rw [← hPull_M2, Matrix.trace_mul_cycle, haR, Matrix.one_mul]
            rw [Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin] at h1
            have hTrZ : pauliZ.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two, pauliZ]
            rw [hTrZ, zero_mul] at h1; norm_num at h1; exact h1
          have hM2_uu : M2 u u = du' := by
            dsimp only [M2]; rw [Matrix.mul_apply, Finset.sum_eq_single u]
            · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, Finset.mem_insert, true_or, if_true, mul_one,
                B₀, Matrix.smul_apply, smul_eq_mul]
              rw [Matrix.mul_apply, Finset.sum_eq_single u]
              · rw [Matrix.mul_apply, Finset.sum_eq_single u]
                · simp [hu, hDiag, du']; ring
                · intro k _ hku; simp [Matrix.diagonal_apply_ne _ (Ne.symm hku)]
                · simp
              · intro k _ hku; simp [Matrix.diagonal_apply_ne _ hku]
              · simp
            · intro k _ hku; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hku]
            · simp
          have hM2_vv : M2 v v = -du' := by
            have hTr : M2.trace = M2 u u + M2 v v := by
              simp only [Matrix.trace, Matrix.diag_apply]
              rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset M)), Finset.sum_pair huv]
              intro x _ hx
              dsimp only [M2]; rw [Matrix.mul_apply, Finset.sum_eq_single x]
              · rw [mediatorSupportProj, Matrix.diagonal_apply_eq, if_neg hx, mul_zero]
              · intro k _ hkx; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hkx]
              · simp
            rw [hM2_tr0, hM2_uu] at hTr; linear_combination -hTr
          -- `M2` is supported in `{u, v} × {u, v}` (since `U₁ = {u, v}` is closed in `H`), and `M2 * M2 = P_{u,v}`!
          have hM2_supp (x y : M) (hOut : x ∉ ({u, v} : Finset M) ∨ y ∉ ({u, v} : Finset M)) : M2 x y = 0 := by
            dsimp only [M2]; rw [Matrix.mul_apply, Finset.sum_eq_single y]
            · rcases hOut with hx | hy
              · by_cases hy' : y ∈ ({u, v} : Finset M)
                · have hxy : x ≠ y := fun h => hx (h ▸ hy')
                  have hHxy : H x y = 0 := by
                    have h := congrFun (congrFun hH.eq x) y
                    rw [Matrix.conjTranspose_apply, hU1_closed y (hU1_eq.symm ▸ hy') x (fun hx' => hx (hU1_eq ▸ hx')), star_zero] at h
                    exact h.symm
                  have hBxy : B₀ x y = 0 := by
                    simp only [B₀, Matrix.smul_apply, smul_eq_mul]
                    rw [Matrix.mul_apply, Finset.sum_eq_single y]
                    · rw [Matrix.mul_apply, Finset.sum_eq_single x]
                      · simp [mediatorSupportProj, hxy, hHxy]
                      · intro k _ hkx; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hkx)]
                      · simp
                    · intro k _ hky; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hky]
                    · simp
                  rw [hBxy, zero_mul]
                · rw [mediatorSupportProj, Matrix.diagonal_apply_eq, if_neg hy', mul_zero]
              · rw [mediatorSupportProj, Matrix.diagonal_apply_eq, if_neg hy, mul_zero]
            · intro k _ hky; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hky]
            · simp
          have hM2_sq : M2 * M2 = mediatorSupportProj ({u, v} : Finset M) := by
            have h1 : aᴴ * ((1 : QMat) ⊗ₖ (M2 * M2)) * a = Qproj ({xa, ya} : Finset M) := by
              calc aᴴ * ((1 : QMat) ⊗ₖ (M2 * M2)) * a
                  = (aᴴ * ((1 : QMat) ⊗ₖ M2) * a) * (aᴴ * ((1 : QMat) ⊗ₖ M2) * a) := by
                      calc aᴴ * ((1 : QMat) ⊗ₖ (M2 * M2)) * a
                          = aᴴ * (((1 : QMat) ⊗ₖ M2) * (a * aᴴ) * ((1 : QMat) ⊗ₖ M2)) * a := by
                              rw [haR, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
                        _ = _ := by simp only [Matrix.mul_assoc]
                _ = (pauliZ ⊗ₖ mediatorSupportProj ({xa, ya} : Finset M)) *
                    (pauliZ ⊗ₖ mediatorSupportProj ({xa, ya} : Finset M)) := by rw [hPull_M2]
                _ = Qproj ({xa, ya} : Finset M) := by
                      rw [← Matrix.mul_kronecker_mul, mediatorSupportProj_mul_self]
                      congr 1; ext p q; fin_cases p <;> fin_cases q <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pauliZ]
            have h2 : ((1 : QMat) ⊗ₖ (M2 * M2)) = Qproj ({u, v} : Finset M) := by
              calc ((1 : QMat) ⊗ₖ (M2 * M2))
                  = (a * aᴴ) * ((1 : QMat) ⊗ₖ (M2 * M2)) * (a * aᴴ) := by rw [haR, Matrix.one_mul, Matrix.mul_one]
                _ = a * (aᴴ * ((1 : QMat) ⊗ₖ (M2 * M2)) * a) * aᴴ := by simp only [Matrix.mul_assoc]
                _ = a * (aᴴ * Qproj ({u, v} : Finset M) * a) * aᴴ := by rw [h1, hPullA]
                _ = (a * aᴴ) * Qproj ({u, v} : Finset M) * (a * aᴴ) := by simp only [Matrix.mul_assoc]
                _ = Qproj ({u, v} : Finset M) := by rw [haR, Matrix.one_mul, Matrix.mul_one]
            ext x y; have hAt := congrFun (congrFun h2 (0, x)) (0, y)
            simpa only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul] using hAt
          -- Exact `2 × 2` anticommutator `M2 * Z2 + Z2 * M2 = (2 * du') • P_{u, v}`!
          have hAnti : M2 * Z2 + Z2 * M2 = (2 * du') • mediatorSupportProj ({u, v} : Finset M) := by
            ext x y
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mediatorSupportProj, Matrix.diagonal_apply]
            have hMZ : (M2 * Z2) x y = if y = u then M2 x u else if y = v then -M2 x v else 0 := by
              rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset M)), Finset.sum_pair huv]
              · simp only [Z2, Matrix.sub_apply, Matrix.single_apply]
                by_cases hy : y = u
                · rw [hy]; simp [huv, huv.symm]
                · by_cases hy2 : y = v
                  · rw [hy2]; simp [huv, huv.symm]
                  · simp [hy, Ne.symm hy, hy2, Ne.symm hy2]
              · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
                simp [Z2, Ne.symm hk.1, Ne.symm hk.2]
            have hZM : (Z2 * M2) x y = if x = u then M2 u y else if x = v then -M2 v y else 0 := by
              rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset M)), Finset.sum_pair huv]
              · simp only [Z2, Matrix.sub_apply, Matrix.single_apply]
                by_cases hx : x = u
                · rw [hx]; simp [huv, huv.symm]
                · by_cases hx2 : x = v
                  · rw [hx2]; simp [huv, huv.symm]
                  · simp [hx, Ne.symm hx, hx2, Ne.symm hx2]
              · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
                simp [Z2, Ne.symm hk.1, Ne.symm hk.2]
            rw [hMZ, hZM]
            by_cases hx : x = u
            · rw [hx]; by_cases hy : y = u
              · rw [hy]; simp [hM2_uu]; ring
              · by_cases hy2 : y = v
                · rw [hy2]; simp [huv, huv.symm]
                · simp [hy, Ne.symm hy, hy2, hM2_supp u y (Or.inr (by simp [hy, hy2]))]
            · by_cases hx2 : x = v
              · rw [hx2]; by_cases hy : y = u
                · rw [hy]; simp [huv.symm]
                · by_cases hy2 : y = v
                  · rw [hy2]; simp [huv.symm, hM2_vv]; ring
                  · simp [hy, hy2, Ne.symm hy2, huv.symm, hM2_supp v y (Or.inr (by simp [hy, hy2]))]
              · by_cases hxy : x = y
                · subst hxy; simp [hx, hx2]
                · simp [hx, hx2, hxy]
                  split_ifs
                  · exact hM2_supp x u (Or.inl (by simp [hx, hx2]))
                  · simp [hM2_supp x v (Or.inl (by simp [hx, hx2]))]
                  · rfl
          have hPuv_M2 : mediatorSupportProj ({u, v} : Finset M) * M2 = M2 := by
            ext x y; rw [Matrix.mul_apply, Finset.sum_eq_single x]
            · by_cases hx : x ∈ ({u, v} : Finset M)
              · rw [mediatorSupportProj, Matrix.diagonal_apply_eq, if_pos hx, one_mul]
              · rw [mediatorSupportProj, Matrix.diagonal_apply_eq, if_neg hx, zero_mul, hM2_supp x y (Or.inl hx)]
            · intro k _ hkx; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hkx)]
            · simp
          have hM2_Puv : M2 * mediatorSupportProj ({u, v} : Finset M) = M2 := by
            simp only [M2, Matrix.mul_assoc, mediatorSupportProj_mul_self]
          have hPuv_Z2 : mediatorSupportProj ({u, v} : Finset M) * Z2 = Z2 := by
            ext x y; rw [Matrix.mul_apply, Finset.sum_eq_single x]
            · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, Z2, Matrix.sub_apply, Matrix.single_apply]
              by_cases hx : x = u
              · rw [hx]; simp
              · by_cases hx2 : x = v
                · rw [hx2]; simp
                · simp [hx, Ne.symm hx, hx2, Ne.symm hx2]
            · intro k _ hkx; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hkx)]
            · simp
          have hZ2_Puv : Z2 * mediatorSupportProj ({u, v} : Finset M) = Z2 := by
            ext x y; rw [Matrix.mul_apply, Finset.sum_eq_single y]
            · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, Z2, Matrix.sub_apply, Matrix.single_apply]
              by_cases hy : y = u
              · rw [hy]; simp
              · by_cases hy2 : y = v
                · rw [hy2]; simp
                · simp [hy, Ne.symm hy, hy2, Ne.symm hy2]
            · intro k _ hky; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hky]
            · simp
          have hMZM : M2 * Z2 * M2 = (2 * du') • M2 - Z2 := by
            have h1 : M2 * (M2 * Z2 + Z2 * M2) = M2 * ((2 * du') • mediatorSupportProj ({u, v} : Finset M)) :=
              congrArg (M2 * ·) hAnti
            rw [Matrix.mul_add, ← Matrix.mul_assoc, hM2_sq, hPuv_Z2, Matrix.mul_smul, hM2_Puv, ← Matrix.mul_assoc] at h1
            exact eq_sub_of_add_eq' h1
          have hQp_Z2 : Qp * Z2 * Qp = du' • Qp := by
            have hMid : (mediatorSupportProj ({u, v} : Finset M) + M2) * Z2 *
                (mediatorSupportProj ({u, v} : Finset M) + M2) =
                (2 * du') • (mediatorSupportProj ({u, v} : Finset M) + M2) := by
              rw [Matrix.add_mul, hPuv_Z2, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
                hZ2_Puv, Matrix.mul_assoc M2 Z2, hZ2_Puv, hMZM]
              ext x y
              have hA := congrFun (congrFun hAnti x) y
              simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hA ⊢
              linear_combination hA
            calc Qp * Z2 * Qp = ((1 / 2 : ℂ) * (1 / 2 : ℂ)) • ((mediatorSupportProj ({u, v} : Finset M) + M2) * Z2 *
                    (mediatorSupportProj ({u, v} : Finset M) + M2)) := by
                      simp only [Qp, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
              _ = du' • Qp := by rw [hMid, smul_smul]; simp only [Qp, smul_smul]; congr 1; ring
          have hQm_Z2 : Qm * Z2 * Qm = (-du') • Qm := by
            have hMid : (mediatorSupportProj ({u, v} : Finset M) - M2) * Z2 *
                (mediatorSupportProj ({u, v} : Finset M) - M2) =
                (-2 * du') • (mediatorSupportProj ({u, v} : Finset M) - M2) := by
              rw [Matrix.sub_mul (mediatorSupportProj ({u, v} : Finset M)) M2 Z2, hPuv_Z2, Matrix.mul_sub,
                Matrix.sub_mul Z2 (M2 * Z2) (mediatorSupportProj ({u, v} : Finset M)),
                Matrix.sub_mul Z2 (M2 * Z2) M2,
                hZ2_Puv, Matrix.mul_assoc M2 Z2, hZ2_Puv, hMZM]
              ext x y
              have hA := congrFun (congrFun hAnti x) y
              simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hA ⊢
              linear_combination -hA
            calc Qm * Z2 * Qm = ((1 / 2 : ℂ) * (1 / 2 : ℂ)) • ((mediatorSupportProj ({u, v} : Finset M) - M2) * Z2 *
                    (mediatorSupportProj ({u, v} : Finset M) - M2)) := by
                      simp only [Qm, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
              _ = (-du') • Qm := by rw [hMid, smul_smul]; simp only [Qm, smul_smul]; congr 1; ring
          have hKronSub (A : QMat) (X Y : CMatrix M M) : A ⊗ₖ (X - Y) = A ⊗ₖ X - A ⊗ₖ Y := by
            ext ⟨p, x⟩ ⟨q, y⟩; simp [Matrix.kroneckerMap_apply]; ring
          have hSubKron (A B' : QMat) (X : CMatrix M M) : (A - B') ⊗ₖ X = A ⊗ₖ X - B' ⊗ₖ X := by
            ext ⟨p, x⟩ ⟨q, y⟩; simp [Matrix.kroneckerMap_apply]; ring
          -- Pull `Qp, Qm` back through `a`:
          have hPull_Qp : aᴴ * ((1 : QMat) ⊗ₖ Qp) * a = Matrix.diagonal ![1, 0] ⊗ₖ mediatorSupportProj ({xa, ya} : Finset M) := by
            have hD : (1 / 2 : ℂ) • ((1 : QMat) + pauliZ) = Matrix.diagonal ![1, 0] := by
              ext p q; fin_cases p <;> fin_cases q <;> simp [pauliZ]; norm_num
            simp only [Qp, Matrix.kronecker_smul, Matrix.kronecker_add, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_add, Matrix.add_mul, hPullA, hPull_M2, ← Matrix.add_kronecker, ← Matrix.smul_kronecker, hD]
          have hPull_Qm : aᴴ * ((1 : QMat) ⊗ₖ Qm) * a = Matrix.diagonal ![0, 1] ⊗ₖ mediatorSupportProj ({xa, ya} : Finset M) := by
            have hD : (1 / 2 : ℂ) • ((1 : QMat) - pauliZ) = Matrix.diagonal ![0, 1] := by
              ext p q; fin_cases p <;> fin_cases q <;> simp [pauliZ]; norm_num
            simp only [Qm, Matrix.kronecker_smul, hKronSub, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_sub, Matrix.sub_mul, hPullA, hPull_M2, ← hSubKron, ← Matrix.smul_kronecker, hD]
          -- Extract diagonal Site-A blocks of `(a * Kof k)ᴴ * (1_A ⊗ Z2) * (a * Kof k)` at `(inQubit r, i), (inQubit r, j)`!
          have hBlockZ2 (k r : Qubit) (i j : M) (hi : i ∈ D) (hj : j ∈ D) :
              ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Z2) * (a * Kof k)) (inQubit st.ε₁ r, i) (inQubit st.ε₁ r, j) =
              (if r = 0 then du' else -du') *
                ((Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k) (inQubit st.ε₁ r, i) (inQubit st.ε₁ r, j) := by
            set q_r := inQubit st.ε₁ r
            let Pr : QMat := if r = 0 then Matrix.diagonal ![1, 0] else Matrix.diagonal ![0, 1]
            let Qr : CMatrix M M := if r = 0 then Qp else Qm
            have hPullQr : aᴴ * ((1 : QMat) ⊗ₖ Qr) * a = Pr ⊗ₖ mediatorSupportProj ({xa, ya} : Finset M) := by
              rcases qubit_cases r with rfl | rfl
              · exact hPull_Qp
              · exact hPull_Qm
            have hQrZ : Qr * Z2 * Qr = (if r = 0 then du' else -du') • Qr := by
              rcases qubit_cases r with rfl | rfl
              · exact hQp_Z2
              · exact hQm_Z2
            have hSandA : (Pr ⊗ₖ mediatorSupportProj ({xa, ya} : Finset M)) * (aᴴ * ((1 : QMat) ⊗ₖ Z2) * a) *
                (Pr ⊗ₖ mediatorSupportProj ({xa, ya} : Finset M)) =
                (if r = 0 then du' else -du') • (Pr ⊗ₖ mediatorSupportProj ({xa, ya} : Finset M)) := by
              rw [← hPullQr]
              calc (aᴴ * ((1 : QMat) ⊗ₖ Qr) * a) * (aᴴ * ((1 : QMat) ⊗ₖ Z2) * a) * (aᴴ * ((1 : QMat) ⊗ₖ Qr) * a)
                  = aᴴ * (((1 : QMat) ⊗ₖ Qr) * (a * aᴴ) * ((1 : QMat) ⊗ₖ Z2) * (a * aᴴ) * ((1 : QMat) ⊗ₖ Qr)) * a := by
                      simp only [Matrix.mul_assoc]
                _ = aᴴ * ((1 : QMat) ⊗ₖ (Qr * Z2 * Qr)) * a := by
                      rw [haR, Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
                        Matrix.one_mul, Matrix.one_mul]
                _ = (if r = 0 then du' else -du') • (aᴴ * ((1 : QMat) ⊗ₖ Qr) * a) := by
                      rw [hQrZ, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
            have hInEa : Qproj ({xa, ya} : Finset M) * (aᴴ * ((1 : QMat) ⊗ₖ Z2) * a) * Qproj ({xa, ya} : Finset M) =
                aᴴ * ((1 : QMat) ⊗ₖ Z2) * a := by
              rw [← hPullA]
              calc (aᴴ * Qproj ({u, v} : Finset M) * a) * (aᴴ * ((1 : QMat) ⊗ₖ Z2) * a) * (aᴴ * Qproj ({u, v} : Finset M) * a)
                  = aᴴ * (Qproj ({u, v} : Finset M) * (a * aᴴ) * ((1 : QMat) ⊗ₖ Z2) * (a * aᴴ) * Qproj ({u, v} : Finset M)) * a := by
                      simp only [Matrix.mul_assoc]
                _ = aᴴ * ((1 : QMat) ⊗ₖ Z2) * a := by
                      rw [haR, Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
                        Matrix.one_mul, Matrix.one_mul, hPuv_Z2, hZ2_Puv]
            have hK_Pr (X : Gate) :
                ((Kof k)ᴴ * ((Pr ⊗ₖ mediatorSupportProj ({xa, ya} : Finset M)) * X *
                  (Pr ⊗ₖ mediatorSupportProj ({xa, ya} : Finset M))) * Kof k) (q_r, i) (q_r, j) =
                ((Kof k)ᴴ * (Qproj ({xa, ya} : Finset M) * X * Qproj ({xa, ya} : Finset M)) * Kof k) (q_r, i) (q_r, j) := by
              have hSide (A1 A2 : Gate) (hEqOnR : ∀ x y, A1 (r, x) (r, y) = A2 (r, x) (r, y)) :
                  ((Kof k)ᴴ * A1 * Kof k) (q_r, i) (q_r, j) = ((Kof k)ᴴ * A2 * Kof k) (q_r, i) (q_r, j) := by
                conv_lhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
                conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
                rw [Finset.sum_eq_single r, Finset.sum_eq_single r]
                · apply Finset.sum_congr rfl; intro m _; congr 1
                  conv_lhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
                  conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
                  rw [Finset.sum_eq_single r, Finset.sum_eq_single r]
                  · apply Finset.sum_congr rfl; intro t _; rw [hEqOnR t m]
                  · intro q _ hq; apply Finset.sum_eq_zero; intro t _
                    have hNe : q_r ≠ inQubit st.ε₁ q := fun heq => hq ((inQubit_ne_iff st.ε₁ r q).mp heq).symm
                    rw [Matrix.conjTranspose_apply, hBlk_K k q t i hi q_r, if_neg hNe, star_zero, zero_mul]
                  · simp
                  · intro q _ hq; apply Finset.sum_eq_zero; intro t _
                    have hNe : q_r ≠ inQubit st.ε₁ q := fun heq => hq ((inQubit_ne_iff st.ε₁ r q).mp heq).symm
                    rw [Matrix.conjTranspose_apply, hBlk_K k q t i hi q_r, if_neg hNe, star_zero, zero_mul]
                  · simp
                · intro q _ hq; apply Finset.sum_eq_zero; intro m _
                  have hNe : q_r ≠ inQubit st.ε₁ q := fun heq => hq ((inQubit_ne_iff st.ε₁ r q).mp heq).symm
                  rw [hBlk_K k q m j hj q_r, if_neg hNe, mul_zero]
                · simp
                · intro q _ hq; apply Finset.sum_eq_zero; intro m _
                  have hNe : q_r ≠ inQubit st.ε₁ q := fun heq => hq ((inQubit_ne_iff st.ε₁ r q).mp heq).symm
                  rw [hBlk_K k q m j hj q_r, if_neg hNe, mul_zero]
                · simp
              apply hSide; intro x y
              have hPr_eq (q : Qubit) : Pr r q = (1 : QMat) r q ∧ Pr q r = (1 : QMat) q r := by
                rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases q with rfl | rfl <;>
                  simp [Pr]
              conv_lhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
              conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
              rw [Finset.sum_eq_single r, Finset.sum_eq_single r]
              · apply Finset.sum_congr rfl; intro m _
                rw [Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, (hPr_eq r).2]; congr 1
                conv_lhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
                conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
                rw [Finset.sum_eq_single r, Finset.sum_eq_single r]
                · apply Finset.sum_congr rfl; intro t _
                  rw [Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, (hPr_eq r).1]
                · intro q _ hq; exact Finset.sum_eq_zero (fun t _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hq)])
                · simp
                · intro q _ hq; exact Finset.sum_eq_zero (fun t _ => by
                    rw [Matrix.kroneckerMap_apply, (hPr_eq q).1, Matrix.one_apply_ne (Ne.symm hq), zero_mul, zero_mul])
                · simp
              · intro q _ hq; exact Finset.sum_eq_zero (fun m _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hq])
              · simp
              · intro q _ hq; exact Finset.sum_eq_zero (fun m _ => by
                  rw [Matrix.kroneckerMap_apply, (hPr_eq q).2, Matrix.one_apply_ne hq, zero_mul, mul_zero])
              · simp
            have hK_Pr_one : ((Kof k)ᴴ * (Pr ⊗ₖ mediatorSupportProj ({xa, ya} : Finset M)) * Kof k) (q_r, i) (q_r, j) =
                ((Kof k)ᴴ * Qproj ({xa, ya} : Finset M) * Kof k) (q_r, i) (q_r, j) := by
              have hPr_sq : (Pr ⊗ₖ mediatorSupportProj ({xa, ya} : Finset M)) * (1 : Gate) *
                  (Pr ⊗ₖ mediatorSupportProj ({xa, ya} : Finset M)) = Pr ⊗ₖ mediatorSupportProj ({xa, ya} : Finset M) := by
                rw [Matrix.mul_one, ← Matrix.mul_kronecker_mul, mediatorSupportProj_mul_self]; congr 1
                rcases qubit_cases r with rfl | rfl <;> (ext p q; fin_cases p <;> fin_cases q <;> simp [Pr, Matrix.mul_apply, Fin.sum_univ_two])
              have hQ_sq : Qproj ({xa, ya} : Finset M) * (1 : Gate) * Qproj ({xa, ya} : Finset M) = Qproj ({xa, ya} : Finset M) := by
                rw [Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, mediatorSupportProj_mul_self]
              rw [← hPr_sq, ← hQ_sq]; exact hK_Pr 1
            have hStep : ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Z2) * (a * Kof k)) (q_r, i) (q_r, j) =
                ((Kof k)ᴴ * (Qproj ({xa, ya} : Finset M) * (aᴴ * ((1 : QMat) ⊗ₖ Z2) * a) * Qproj ({xa, ya} : Finset M)) * Kof k) (q_r, i) (q_r, j) := by
              rw [hInEa]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            rw [hStep, ← hK_Pr, hSandA, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, hK_Pr_one]
          -- Plug `hBlockZ2` into `D_u - D_v = 0` on `D`, sandwich with `P_plus`, divide by `du' ≠ 0`, and add to `hPplus_sum`!
          have hPplus_diff (i j : M) (hi : i ∈ D) (hj : j ∈ D) :
              ((sp.μ₁ / 2 : ℝ) : ℂ) * (e_kr 0 0 i * star (e_kr 0 0 j) - e_kr 0 1 i * star (e_kr 0 1 j)) +
              ((sp.μ₂ / 2 : ℝ) : ℂ) * (e_kr 1 0 i * star (e_kr 1 0 j) - e_kr 1 1 i * star (e_kr 1 1 j)) = 0 := by
            have hDiff_entry (x y : M) (hx : x ∈ D) (hy : y ∈ D) :
                du' * (((sp.μ₁ / 2 : ℝ) : ℂ) *
                    (((Kof 0)ᴴ * Qproj ({xa, ya} : Finset M) * Kof 0) (inQubit st.ε₁ 0, x) (inQubit st.ε₁ 0, y) -
                     ((Kof 0)ᴴ * Qproj ({xa, ya} : Finset M) * Kof 0) (inQubit st.ε₁ 1, x) (inQubit st.ε₁ 1, y)) +
                  ((sp.μ₂ / 2 : ℝ) : ℂ) *
                    (((Kof 1)ᴴ * Qproj ({xa, ya} : Finset M) * Kof 1) (inQubit st.ε₁ 0, x) (inQubit st.ε₁ 0, y) -
                     ((Kof 1)ᴴ * Qproj ({xa, ya} : Finset M) * Kof 1) (inQubit st.ε₁ 1, x) (inQubit st.ε₁ 1, y))) = 0 := by
              have h0 := hDiff0 x y
              rw [hDz_diagY u x y hx hy, hDz_diagY v x y hx hy] at h0
              have hSub (k r : Qubit) :
                  ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) (inQubit st.ε₁ r, x) (inQubit st.ε₁ r, y) -
                  ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single v v (1 : ℂ)) * (a * Kof k)) (inQubit st.ε₁ r, x) (inQubit st.ε₁ r, y) =
                  ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Z2) * (a * Kof k)) (inQubit st.ε₁ r, x) (inQubit st.ε₁ r, y) := by
                simp only [Z2, hKronSub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
              have h00 := (hSub 0 0).trans (hBlockZ2 0 0 x y hx hy)
              have h01 := (hSub 0 1).trans (hBlockZ2 0 1 x y hx hy)
              have h10 := (hSub 1 0).trans (hBlockZ2 1 0 x y hx hy)
              have h11 := (hSub 1 1).trans (hBlockZ2 1 1 x y hx hy)
              simp only [if_true, show (1 : Qubit) ≠ 0 by decide, if_false] at h00 h01 h10 h11
              linear_combination h0 - ((sp.μ₁ / 2 : ℝ) : ℂ) * (h00 + h01) - ((sp.μ₂ / 2 : ℝ) : ℂ) * (h10 + h11)
            have hP_supp (x y : M) (hx : x ∉ D ∨ y ∉ D) : P_plus x y = 0 := by
              rcases hx with hx | hy
              · simp only [P_plus, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mediatorSupportProj,
                  Matrix.diagonal_apply, Kc, Hnorm, hx, false_and, if_false, add_zero]
                by_cases hxy : x = y <;> simp [hxy]
              · simp only [P_plus, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mediatorSupportProj,
                  Matrix.diagonal_apply, Kc, Hnorm, hy, and_false, if_false, add_zero]
                by_cases hxy : x = y
                · subst hxy; simp [hy]
                · simp [hxy]
            have hExpand (X : CMatrix M M) :
                (P_plus * X * P_plus) i j = ∑ y ∈ D, (∑ x ∈ D, P_plus i x * X x y) * P_plus y j := by
              rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ D) (fun y _ hy => by rw [hP_supp y j (Or.inl hy), mul_zero])]
              apply Finset.sum_congr rfl; intro y _; congr 1
              rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ D) (fun x _ hx => by rw [hP_supp i x (Or.inr hx), zero_mul])]
            rw [← (hekr_props 0 0).2.2 i hi j hj, ← (hekr_props 0 1).2.2 i hi j hj,
                ← (hekr_props 1 0).2.2 i hi j hj, ← (hekr_props 1 1).2.2 i hi j hj]
            rw [hExpand, hExpand, hExpand, hExpand]
            have h0 : ∑ y ∈ D, (∑ x ∈ D, P_plus i x *
                (((sp.μ₁ / 2 : ℝ) : ℂ) *
                    (((Kof 0)ᴴ * Qproj ({xa, ya} : Finset M) * Kof 0) (inQubit st.ε₁ 0, x) (inQubit st.ε₁ 0, y) -
                     ((Kof 0)ᴴ * Qproj ({xa, ya} : Finset M) * Kof 0) (inQubit st.ε₁ 1, x) (inQubit st.ε₁ 1, y)) +
                  ((sp.μ₂ / 2 : ℝ) : ℂ) *
                    (((Kof 1)ᴴ * Qproj ({xa, ya} : Finset M) * Kof 1) (inQubit st.ε₁ 0, x) (inQubit st.ε₁ 0, y) -
                     ((Kof 1)ᴴ * Qproj ({xa, ya} : Finset M) * Kof 1) (inQubit st.ε₁ 1, x) (inQubit st.ε₁ 1, y)))) * P_plus y j = 0 := by
              apply Finset.sum_eq_zero; intro y hy
              rw [Finset.sum_eq_zero (fun x hx => by
                rw [(mul_eq_zero.mp (hDiff_entry x y hx hy)).resolve_left hdu'_ne, mul_zero]), zero_mul]
            rw [← h0]
            simp_rw [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro y _
            simp_rw [← mul_assoc, ← sub_mul, ← add_mul]; congr 1
            simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro x _; simp only [Matrix.of_apply]; ring
          refine r3_g16_rank1_convex_contra D P_plus (c₁ := sp.μ₁) (c₂ := sp.μ₂) (α := 1 / 2)
            (by linarith [sp.hμ₂_pos]) (by linarith [sp.hμ_lt, sp.hμ_sum])
            (e_kr 0 0) (e_kr 1 0) (hekr_props 0 0).1 (hekr_props 0 0).2.1 (fun i hi j hj => ?_)
          have h1 := hPplus_sum i j hi hj
          have h2 := hPplus_diff i j hi hj
          push_cast at h1 h2 ⊢
          linear_combination h1 + h2
      rcases hIsoA with h1 | h2
      · exact hContraB2 x₁ y₁ hE1 Finset.subset_union_left h1
      · exact hContraB2 x₂ y₂ hE2 Finset.subset_union_right h2
  · -- =========================================================================
    -- CASE 2: `st.swapped = true` (15-line exact trace identity!)
    -- =========================================================================
    have hZ := st.hZ_conj; rw [hSw] at hZ; simp only [if_true] at hZ
    have hHc := st.hH_conj; rw [hSw] at hHc; simp only [if_true] at hHc
    intro u hu
    -- 1. `(Kc * D_u).trace = 0` (since `D_u` is diagonal and `Kc` has zero diagonal!)
    have hTrZero : (Kc * compressedEffect ctx.ω.matrix W_next u).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply]
      apply Finset.sum_eq_zero; intro i _
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [show Kc i i = 0 from Hnorm_diag_zero H hDiag κ₀ D i, zero_mul]
      · intro j _ hji; rw [hDu_diag u hu j i hji, mul_zero]
      · simp
    -- 2. `X_k := (a * K_k)ᴴ * (1_A ⊗ |u⟩⟨u|) * (a * K_k)` is Site-A block-diagonal on `D`!
    let Kof (k : Qubit) : Gate := if k = 0 then st.K₁ else st.K₂
    have hKL (k : Qubit) : (Kof k)ᴴ * Kof k = 1 := by rcases qubit_cases k with rfl | rfl; exact st.hK₁_L; exact st.hK₂_L
    have hKR (k : Qubit) : Kof k * (Kof k)ᴴ = 1 := mul_eq_one_comm.mp (hKL k)
    have hKMove (k : Qubit) : Kof k * Qproj D * (Kof k)ᴴ = Qproj S := by
      rcases qubit_cases k with rfl | rfl; exact st.hK₁_move; exact st.hK₂_move
    have hKZ (k : Qubit) : Kof k * (pauliZ ⊗ₖ mediatorSupportProj D) * (Kof k)ᴴ = st.ε₁ • ((1 : QMat) ⊗ₖ Ks) := by
      rcases qubit_cases k with rfl | rfl; exact hZ.1; exact hZ.2
    have hKH (k : Qubit) : Kof k * ((1 : QMat) ⊗ₖ Kc) * (Kof k)ᴴ = st.ε₂ • (pauliZ ⊗ₖ mediatorSupportProj S) := by
      rcases qubit_cases k with rfl | rfl; exact hHc.1; exact hHc.2
    have hXk_off0 (k : Qubit) (a₁ a₂ : Qubit) (hne : a₁ ≠ a₂) (i j : M) (hi : i ∈ D) (hj : j ∈ D) :
        ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) (a₂, i) (a₁, j) = 0 := by
      -- `a * K_k * (pauliZ ⊗ P_D) * (a * K_k)ᴴ = (st.ε₁ * s') • (pauliZ ⊗ P_U)` commutes with `1_A ⊗ |u⟩⟨u|`!
      have h1 : (a * Kof k) * (pauliZ ⊗ₖ mediatorSupportProj D) * (a * Kof k)ᴴ =
          (st.ε₁ * s') • (pauliZ ⊗ₖ mediatorSupportProj U) := by
        calc (a * Kof k) * (pauliZ ⊗ₖ mediatorSupportProj D) * (a * Kof k)ᴴ
            = a * (Kof k * (pauliZ ⊗ₖ mediatorSupportProj D) * (Kof k)ᴴ) * aᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (st.ε₁ * s') • (pauliZ ⊗ₖ mediatorSupportProj U) := by
                rw [hKZ k, Matrix.mul_smul, Matrix.smul_mul, hH_Z, smul_smul]
      have hComm_U : ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (pauliZ ⊗ₖ mediatorSupportProj U) =
          (pauliZ ⊗ₖ mediatorSupportProj U) * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) := by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
        congr 1; ext x y; rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single y, Finset.sum_eq_single x]
        · simp only [Matrix.single_apply, mediatorSupportProj, Matrix.diagonal_apply_eq]
          by_cases hx : x = u
          · rw [hx]; by_cases hy : y = u
            · rw [hy]; simp [hu]
            · simp [Ne.symm hy]
          · simp [Ne.symm hx]
        · intro m _ hmx; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hmx)]
        · simp
        · intro m _ hmy; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hmy]
        · simp
      have hUL : (a * Kof k)ᴴ * (a * Kof k) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul, hKL k]
      have hComm : ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) *
          (pauliZ ⊗ₖ mediatorSupportProj D) =
          (pauliZ ⊗ₖ mediatorSupportProj D) *
          ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) := by
        have h2 : (a * Kof k) * (pauliZ ⊗ₖ mediatorSupportProj D) =
            ((st.ε₁ * s') • (pauliZ ⊗ₖ mediatorSupportProj U)) * (a * Kof k) := by
          calc (a * Kof k) * (pauliZ ⊗ₖ mediatorSupportProj D)
              = ((a * Kof k) * (pauliZ ⊗ₖ mediatorSupportProj D) * (a * Kof k)ᴴ) * (a * Kof k) := by
                  simp only [Matrix.mul_assoc, hUL, Matrix.mul_one]
            _ = _ := by rw [h1]
        have h3 : (pauliZ ⊗ₖ mediatorSupportProj D) * (a * Kof k)ᴴ =
            (a * Kof k)ᴴ * ((st.ε₁ * s') • (pauliZ ⊗ₖ mediatorSupportProj U)) := by
          calc (pauliZ ⊗ₖ mediatorSupportProj D) * (a * Kof k)ᴴ
              = (a * Kof k)ᴴ * ((a * Kof k) * (pauliZ ⊗ₖ mediatorSupportProj D) * (a * Kof k)ᴴ) := by
                  simp only [← Matrix.mul_assoc, hUL, Matrix.one_mul]
            _ = _ := by rw [h1]
        calc _ = (a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) *
                  (((st.ε₁ * s') • (pauliZ ⊗ₖ mediatorSupportProj U)) * (a * Kof k)) := by
                    rw [Matrix.mul_assoc _ (a * Kof k), h2]
          _ = (st.ε₁ * s') • ((a * Kof k)ᴴ * (((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) *
                (pauliZ ⊗ₖ mediatorSupportProj U)) * (a * Kof k)) := by
                  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
          _ = (st.ε₁ * s') • ((a * Kof k)ᴴ * ((pauliZ ⊗ₖ mediatorSupportProj U) *
                ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ))) * (a * Kof k)) := by rw [hComm_U]
          _ = ((a * Kof k)ᴴ * ((st.ε₁ * s') • (pauliZ ⊗ₖ mediatorSupportProj U))) *
                ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k) := by
                  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
          _ = _ := by rw [← h3]; simp only [Matrix.mul_assoc]
      have hAt := congrFun (congrFun hComm (a₂, i)) (a₁, j)
      have hL : (((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) *
          (pauliZ ⊗ₖ mediatorSupportProj D)) (a₂, i) (a₁, j) =
          pauliZ a₁ a₁ * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) (a₂, i) (a₁, j) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single j]
          · simp [mediatorSupportProj, hj, Matrix.kroneckerMap_apply]; ring
          · intro m _ hmj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hmj]
          · simp
        · intro q _ hqa; exact Finset.sum_eq_zero (fun m _ => by
            rcases qubit_cases q with rfl | rfl <;> rcases qubit_cases a₁ with rfl | rfl <;>
              simp [Matrix.kroneckerMap_apply, pauliZ] at hqa ⊢)
        · simp
      have hR : ((pauliZ ⊗ₖ mediatorSupportProj D) *
          ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k))) (a₂, i) (a₁, j) =
          pauliZ a₂ a₂ * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) (a₂, i) (a₁, j) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a₂]
        · rw [Finset.sum_eq_single i]
          · simp [mediatorSupportProj, hi, Matrix.kroneckerMap_apply]
          · intro m _ hmi; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hmi)]
          · simp
        · intro q _ hqa; exact Finset.sum_eq_zero (fun m _ => by
            rcases qubit_cases q with rfl | rfl <;> rcases qubit_cases a₂ with rfl | rfl <;>
              simp [Matrix.kroneckerMap_apply, pauliZ] at hqa ⊢)
        · simp
      rw [hL, hR] at hAt
      have hDiff : pauliZ a₁ a₁ - pauliZ a₂ a₂ ≠ 0 := by
        rcases qubit_cases a₁ with rfl | rfl <;> rcases qubit_cases a₂ with rfl | rfl
        · exact absurd rfl hne
        · norm_num [pauliZ]
        · norm_num [pauliZ]
        · exact absurd rfl hne
      have h0 : (pauliZ a₁ a₁ - pauliZ a₂ a₂) *
          ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) (a₂, i) (a₁, j) = 0 := by
        linear_combination hAt
      exact (mul_eq_zero.mp h0).resolve_left hDiff
    -- 3. Compute `(Kc * D_u).trace = (1/2) * st.ε₂ * F'.DK e3Vec u`!
    have hTrVal : (Kc * compressedEffect ctx.ω.matrix W_next u).trace = (1 / 2 : ℂ) * st.ε₂ * (F'.DK e3Vec u : ℂ) := by
      have hTrK (k : Qubit) : (((1 : QMat) ⊗ₖ Kc) *
          ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k))).trace =
          st.ε₂ * (F'.DK e3Vec u : ℂ) := by
        calc (((1 : QMat) ⊗ₖ Kc) * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k))).trace
            = ((((1 : QMat) ⊗ₖ Kc) * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)))) * (a * Kof k)).trace := by
                simp only [Matrix.mul_assoc]
          _ = ((a * Kof k) * (((1 : QMat) ⊗ₖ Kc) * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ))))).trace :=
                Matrix.trace_mul_comm _ _
          _ = (((a * Kof k) * ((1 : QMat) ⊗ₖ Kc) * (a * Kof k)ᴴ) * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ))).trace := by
                simp only [Matrix.mul_assoc]
          _ = ((st.ε₂ • ((1 : QMat) ⊗ₖ B₀)) * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ))).trace := by
                have h1 : (a * Kof k) * ((1 : QMat) ⊗ₖ Kc) * (a * Kof k)ᴴ = st.ε₂ • ((1 : QMat) ⊗ₖ B₀) := by
                  calc (a * Kof k) * ((1 : QMat) ⊗ₖ Kc) * (a * Kof k)ᴴ
                      = a * (Kof k * ((1 : QMat) ⊗ₖ Kc) * (Kof k)ᴴ) * aᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
                    _ = st.ε₂ • (a * (pauliZ ⊗ₖ mediatorSupportProj S) * aᴴ) := by rw [hKH k, Matrix.mul_smul, Matrix.smul_mul]
                    _ = st.ε₂ • ((1 : QMat) ⊗ₖ B₀) := by rw [hZ_B0]
                rw [h1]
          _ = st.ε₂ * (2 * B₀ u u) := by
                rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
                  Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin]
                have hTrB : (B₀ * Matrix.single u u (1 : ℂ)).trace = B₀ u u := by
                  rw [Matrix.trace, Finset.sum_eq_single u]
                  · rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single u]
                    · simp
                    · intro m _ hmu; simp [Ne.symm hmu]
                    · simp
                  · intro m _ hmu; rw [Matrix.diag_apply, Matrix.mul_apply]
                    exact Finset.sum_eq_zero (fun t _ => by simp [Ne.symm hmu])
                  · simp
                rw [hTrB]; norm_num
          _ = st.ε₂ * (F'.DK e3Vec u : ℂ) := by
                have hB0_uu : B₀ u u = (1 / 2 : ℂ) * (F'.DK e3Vec u : ℂ) := by
                  simp only [B₀, Matrix.smul_apply, smul_eq_mul]
                  rw [Matrix.mul_apply, Finset.sum_eq_single u]
                  · rw [Matrix.mul_apply, Finset.sum_eq_single u]
                    · simp [mediatorSupportProj, hu, hDiag]
                    · intro m _ hmu; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hmu)]
                    · simp
                  · intro m _ hmu; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hmu]
                  · simp
                rw [hB0_uu]; ring
      have hDu_at (i j : M) (hi : i ∈ D) (hj : j ∈ D) :
          compressedEffect ctx.ω.matrix W_next u i j =
            ((sp.μ₁ / 2 : ℝ) : ℂ) *
              (((a * st.K₁)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * st.K₁)) (0, i) (0, j) +
               ((a * st.K₁)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * st.K₁)) (1, i) (1, j)) +
            ((sp.μ₂ / 2 : ℝ) : ℂ) *
              (((a * st.K₂)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * st.K₂)) (0, i) (0, j) +
               ((a * st.K₂)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * st.K₂)) (1, i) (1, j)) := by
        rw [tiltedWordState_pop_fwd_general ctx.ω.matrix D sp W_next (a * st.K₁) (a * st.K₂) st.U_B st.hUB_L hWn_decomp u i j hi hj]
        have h01_0 := hXk_off0 0 0 1 (by decide) i j hi hj
        have h10_0 := hXk_off0 0 1 0 (by decide) i j hi hj
        have h01_1 := hXk_off0 1 0 1 (by decide) i j hi hj
        have h10_1 := hXk_off0 1 1 0 (by decide) i j hi hj
        simp only [Kof, if_true, show (1 : Qubit) ≠ 0 by decide, if_false] at h01_0 h10_0 h01_1 h10_1
        simp only [Fin.sum_univ_two, h01_0, h10_0, h01_1, h10_1, mul_zero, add_zero, zero_add,
          hDec.2.2.2.1, hDec.2.2.2.2.1, hDec.2.2.2.2.2.1, hDec.2.2.2.2.2.2.1]
        ring
      have hTr_split (k : Qubit) :
          ∑ i ∈ D, ∑ j ∈ D, Kc i j *
            (((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) (0, j) (0, i) +
             ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) (1, j) (1, i)) =
          (((1 : QMat) ⊗ₖ Kc) * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k))).trace := by
        symm; rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
        rw [← Finset.sum_subset (Finset.subset_univ D)]
        · apply Finset.sum_congr rfl; intro i _
          have h1 (r : Qubit) : (((1 : QMat) ⊗ₖ Kc) * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k))) (r, i) (r, i) =
              ∑ j ∈ D, Kc i j * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) (r, j) (r, i) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r, ← Finset.sum_subset (Finset.subset_univ D)]
            · apply Finset.sum_congr rfl; intro j _; simp [Matrix.kroneckerMap_apply]
            · intro j _ hj; simp [Kc, Hnorm, Matrix.kroneckerMap_apply, hj]
            · intro q _ hqr; exact Finset.sum_eq_zero (fun j _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
            · simp
          rw [Matrix.diag_apply, Matrix.diag_apply, h1 0, h1 1, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _; ring
        · intro i _ hi
          have h0 (r : Qubit) : (((1 : QMat) ⊗ₖ Kc) * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k))) (r, i) (r, i) = 0 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            exact Finset.sum_eq_zero (fun q _ => Finset.sum_eq_zero (fun j _ => by simp [Kc, Hnorm, Matrix.kroneckerMap_apply, hi]))
          simp only [Matrix.diag_apply, h0 0, h0 1, add_zero]
      calc (Kc * compressedEffect ctx.ω.matrix W_next u).trace
          = ∑ i ∈ D, ∑ j ∈ D, Kc i j * compressedEffect ctx.ω.matrix W_next u j i := by
              rw [Matrix.trace, ← Finset.sum_subset (Finset.subset_univ D)]
              · apply Finset.sum_congr rfl; intro i _
                rw [Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ D)]
                intro j _ hj; simp [Kc, Hnorm, hj]
              · intro i _ hi; rw [Matrix.diag_apply, Matrix.mul_apply]
                exact Finset.sum_eq_zero (fun j _ => by simp [Kc, Hnorm, hi])
        _ = ((sp.μ₁ / 2 : ℝ) : ℂ) * (((1 : QMat) ⊗ₖ Kc) * ((a * st.K₁)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * st.K₁))).trace +
            ((sp.μ₂ / 2 : ℝ) : ℂ) * (((1 : QMat) ⊗ₖ Kc) * ((a * st.K₂)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * st.K₂))).trace := by
              have hS0 := hTr_split 0; have hS1 := hTr_split 1
              simp only [Kof, if_true, show (1 : Qubit) ≠ 0 by decide, if_false] at hS0 hS1
              rw [← hS0, ← hS1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro i hi
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro j hj
              rw [hDu_at j i hj hi]; ring
        _ = ((sp.μ₁ / 2 : ℝ) : ℂ) * (st.ε₂ * (F'.DK e3Vec u : ℂ)) +
            ((sp.μ₂ / 2 : ℝ) : ℂ) * (st.ε₂ * (F'.DK e3Vec u : ℂ)) := by
              have hT0 := hTrK 0; have hT1 := hTrK 1
              simp only [Kof, if_true, show (1 : Qubit) ≠ 0 by decide, if_false] at hT0 hT1
              rw [hT0, hT1]
        _ = (1 / 2 : ℂ) * st.ε₂ * (F'.DK e3Vec u : ℂ) := by
              have h1 : (sp.μ₁ : ℂ) + (sp.μ₂ : ℂ) = 1 := by exact_mod_cast sp.hμ_sum
              push_cast; linear_combination (1 / 2 : ℂ) * st.ε₂ * (F'.DK e3Vec u : ℂ) * h1
    rw [hTrVal] at hTrZero
    have hNe0 : (1 / 2 : ℂ) * st.ε₂ ≠ 0 := mul_ne_zero (by norm_num) (by rcases st.hε₂ with h | h <;> simp [h])
    exact_mod_cast (mul_eq_zero.mp hTrZero).resolve_left hNe0

end SixBirdsQGGR.Verdict.G16Cell1Dev
