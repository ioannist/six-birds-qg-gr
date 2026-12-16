import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1Base
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1Core
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1State

/-!
# Theorem A (`P₀ = P₁`) for Whole-Cell `G16_C1_TILTED_B_V2`

Proves `r3_g16_tilted_matching_P0_eq_P1`: for ANY `st : TiltedWordState H hH c r0 κ₀ sp W S`
(covering BOTH Branch 1 and Branch 2, BOTH `swapped = false` and `swapped = true`) where `S = E₁ ∪ E₂`
is a weight-`w` matching and `a` is a G16 Alice gate (`localLiftA a ∈ ctx.G`), there exists a finset
`U : Finset M` such that `a * Qproj S * aᴴ = Qproj U`.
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

open private Hnorm_isHermitian Hnorm_diag_zero Hnorm_mul_proj_right proj_mul_Hnorm_left
  r3_g16_comp_eigenvector_support_ge_three r3_g16_tiltedB_slice_decomp
  r3_g16_matching_P0_P1_scalar_compression from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1Base
open private EdgePair from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Stabilizer
open private largeWeight from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16MixedEqB
open private qubit_cases from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AllLargeClose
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

omit [Nonempty B] in
/-- Quantitative contradiction for two orthogonal unit pairs `(u₁, v₁)` and `(u₂, v₂)` in the
same 2D eigenspace `V_s` of `Hnorm H κ₀ (compSet c)` with strictly distinct positive weights `w₁ > w₂ > 0`:
cannot have `∀ m ∈ compSet c, w₁ * u₁ m * star (v₁ m) + w₂ * u₂ m * star (v₂ m) = 0`! -/
private lemma r3_g16_two_pair_zero_diag_contra
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (c : GraphComp H hH) (hc4 : (compSet H hH c).card = 4)
    (κ₀ : ℝ) (hκ₀ : κ₀ ≠ 0)
    (hKc_sq : Hnorm H κ₀ (compSet H hH c) * Hnorm H κ₀ (compSet H hH c) =
      mediatorSupportProj (compSet H hH c))
    (s_eig : ℝ) (hs_eig : s_eig = 1 ∨ s_eig = -1)
    {w₁ w₂ : ℝ} (hw₂ : 0 < w₂) (hw : w₂ < w₁)
    (u₁ v₁ u₂ v₂ : M → ℂ)
    (hu₁_supp : ∀ m, m ∉ compSet H hH c → u₁ m = 0)
    (hv₁_supp : ∀ m, m ∉ compSet H hH c → v₁ m = 0)
    (hu₂_supp : ∀ m, m ∉ compSet H hH c → u₂ m = 0)
    (hv₂_supp : ∀ m, m ∉ compSet H hH c → v₂ m = 0)
    (hu₁_n : ∑ m ∈ compSet H hH c, Complex.normSq (u₁ m) = 1)
    (hv₁_n : ∑ m ∈ compSet H hH c, Complex.normSq (v₁ m) = 1)
    (huv₁ : ∑ m ∈ compSet H hH c, star (u₁ m) * v₁ m = 0)
    (hu₂_n : ∑ m ∈ compSet H hH c, Complex.normSq (u₂ m) = 1)
    (hv₂_n : ∑ m ∈ compSet H hH c, Complex.normSq (v₂ m) = 1)
    (huv₂ : ∑ m ∈ compSet H hH c, star (u₂ m) * v₂ m = 0)
    (hu₁_eig : (Hnorm H κ₀ (compSet H hH c)).mulVec u₁ = (s_eig : ℂ) • u₁)
    (hv₁_eig : (Hnorm H κ₀ (compSet H hH c)).mulVec v₁ = (s_eig : ℂ) • v₁)
    (hu₂_eig : (Hnorm H κ₀ (compSet H hH c)).mulVec u₂ = (s_eig : ℂ) • u₂)
    (hv₂_eig : (Hnorm H κ₀ (compSet H hH c)).mulVec v₂ = (s_eig : ℂ) • v₂)
    (hZero : ∀ m ∈ compSet H hH c, (w₁ : ℂ) * (u₁ m * star (v₁ m)) + (w₂ : ℂ) * (u₂ m * star (v₂ m)) = 0) :
    False := by
  set D := compSet H hH c
  set Kc := Hnorm H κ₀ D
  have hs_sq : (s_eig : ℂ) * (s_eig : ℂ) = 1 := by rcases hs_eig with rfl | rfl <;> simp
  have hs_star : star (s_eig : ℂ) = (s_eig : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
  let P_s : CMatrix M M := (1 / 2 : ℂ) • (mediatorSupportProj D + (s_eig : ℂ) • Kc)
  have hPs_herm : P_s.IsHermitian := by
    have hPD_h : (mediatorSupportProj D)ᴴ = mediatorSupportProj D := by
      ext i j; simp only [Matrix.conjTranspose_apply, mediatorSupportProj, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ D <;> simp [hi]
      · simp [hij, Ne.symm hij]
    have hKc_h : Kcᴴ = Kc := (Hnorm_isHermitian H hH κ₀ D).eq
    rw [Matrix.IsHermitian]
    simp only [P_s, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hPD_h, hKc_h, hs_star]
    congr 1; norm_num
  have hPs_sq : P_s * P_s = P_s := by
    have hKcP : Kc * mediatorSupportProj D = Kc := Hnorm_mul_proj_right H κ₀ D
    have hPKc : mediatorSupportProj D * Kc = Kc := proj_mul_Hnorm_left H κ₀ D
    simp only [P_s, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      mediatorSupportProj_mul_self, hKcP, hPKc, hKc_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    have hsC : (s_eig : ℂ) * (s_eig : ℂ) = 1 := hs_sq
    linear_combination (1 / 4 : ℂ) * mediatorSupportProj D i j * hsC
  have hPs_tr : P_s.trace = 2 := by
    simp only [P_s, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
    have hTrD : (mediatorSupportProj D).trace = 4 := by
      simp only [Matrix.trace, Matrix.diag_apply, mediatorSupportProj, Matrix.diagonal_apply_eq, Finset.sum_boole]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hc4]; norm_num
    have hTrK : Kc.trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply]
      exact Finset.sum_eq_zero (fun i _ => Hnorm_diag_zero H hDiag κ₀ D i)
    rw [hTrD, hTrK]; ring
  obtain ⟨e₀, e₁, he0N, he1N, he01, he0P, he1P, hPs_outer⟩ := herm_proj_trace2_ONB P_s hPs_herm hPs_sq hPs_tr
  have hPs_supp (i j : M) (hi : i ∉ D) : P_s i j = 0 := by
    simp only [P_s, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mediatorSupportProj,
      Matrix.diagonal_apply, Kc, Hnorm, hi, false_and, if_false, mul_zero, add_zero]
    by_cases hij : i = j <;> simp [hij]
  have he_supp (e : M → ℂ) (heP : P_s.mulVec e = e) (i : M) (hi : i ∉ D) : e i = 0 := by
    rw [← congrFun heP i, Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero (fun k _ => by rw [hPs_supp i k hi, zero_mul])
  have he0_supp := he_supp e₀ he0P
  have he1_supp := he_supp e₁ he1P
  have hPs_on_vec (x : M → ℂ) (hx_supp : ∀ m, m ∉ D → x m = 0) (hx_eig : Kc.mulVec x = (s_eig : ℂ) • x) :
      P_s.mulVec x = x := by
    ext i
    simp only [P_s, Matrix.smul_mulVec, Matrix.add_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hx_eig]
    have hPDx : (mediatorSupportProj D).mulVec x i = x i := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
      · by_cases hi : i ∈ D
        · simp [mediatorSupportProj, hi]
        · simp [mediatorSupportProj, hi, hx_supp i hi]
      · intro k _ hki; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
      · simp
    rw [hPDx]; linear_combination (1 / 2 : ℂ) * x i * hs_sq
  -- Expand any `x ∈ V_s` in the ONB `(e₀, e₁)`: `x i = ⟨e₀, x⟩ e₀ i + ⟨e₁, x⟩ e₁ i`!
  let coord (x : M → ℂ) : Qubit → ℂ := fun r =>
    if r = 0 then ∑ m ∈ D, star (e₀ m) * x m else ∑ m ∈ D, star (e₁ m) * x m
  have hExpand (x : M → ℂ) (hx_supp : ∀ m, m ∉ D → x m = 0) (hx_eig : Kc.mulVec x = (s_eig : ℂ) • x)
      (i : M) : x i = coord x 0 * e₀ i + coord x 1 * e₁ i := by
    have h := congrFun (hPs_on_vec x hx_supp hx_eig) i
    rw [Matrix.mulVec, dotProduct] at h
    rw [← h, ← Finset.sum_subset (Finset.subset_univ D)]
    · simp only [coord, if_true, show (1 : Qubit) ≠ 0 by decide, if_false, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro m _
      rw [hPs_outer i m]; ring
    · intro m _ hm; rw [hx_supp m hm, mul_zero]
  have hInnerEq (x y : M → ℂ) (hx_supp : ∀ m, m ∉ D → x m = 0) (hy_supp : ∀ m, m ∉ D → y m = 0)
      (hx_eig : Kc.mulVec x = (s_eig : ℂ) • x) (hy_eig : Kc.mulVec y = (s_eig : ℂ) • y) :
      star (coord x 0) * coord y 0 + star (coord x 1) * coord y 1 = ∑ m ∈ D, star (x m) * y m := by
    have hON0 : ∑ m ∈ D, star (e₀ m) * e₀ m = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ D) (fun m _ hm => by rw [he0_supp m hm, mul_zero])]
      have h : ∑ m : M, (Complex.normSq (e₀ m) : ℂ) = 1 := by exact_mod_cast he0N
      rw [← h]; apply Finset.sum_congr rfl; intro m _; rw [Complex.star_def, mul_comm, Complex.mul_conj]
    have hON1 : ∑ m ∈ D, star (e₁ m) * e₁ m = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ D) (fun m _ hm => by rw [he1_supp m hm, mul_zero])]
      have h : ∑ m : M, (Complex.normSq (e₁ m) : ℂ) = 1 := by exact_mod_cast he1N
      rw [← h]; apply Finset.sum_congr rfl; intro m _; rw [Complex.star_def, mul_comm, Complex.mul_conj]
    have hON01 : ∑ m ∈ D, star (e₀ m) * e₁ m = 0 := by
      rw [← he01, Finset.sum_subset (Finset.subset_univ D)]
      intro m _ hm; rw [he0_supp m hm, star_zero, zero_mul]
    have hON10 : ∑ m ∈ D, star (e₁ m) * e₀ m = 0 := by
      have h := congrArg star hON01
      simp only [star_sum, star_mul', star_star, star_zero] at h
      simpa only [mul_comm] using h
    symm
    calc ∑ m ∈ D, star (x m) * y m
        = ∑ m ∈ D, star (coord x 0 * e₀ m + coord x 1 * e₁ m) * (coord y 0 * e₀ m + coord y 1 * e₁ m) := by
            apply Finset.sum_congr rfl; intro m _; rw [hExpand x hx_supp hx_eig m, hExpand y hy_supp hy_eig m]
      _ = (star (coord x 0) * coord y 0) * (∑ m ∈ D, star (e₀ m) * e₀ m) +
          (star (coord x 0) * coord y 1) * (∑ m ∈ D, star (e₀ m) * e₁ m) +
          (star (coord x 1) * coord y 0) * (∑ m ∈ D, star (e₁ m) * e₀ m) +
          (star (coord x 1) * coord y 1) * (∑ m ∈ D, star (e₁ m) * e₁ m) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro m _; rw [star_add, star_mul', star_mul']; ring
      _ = star (coord x 0) * coord y 0 + star (coord x 1) * coord y 1 := by
            rw [hON0, hON1, hON01, hON10]; ring
  have hNormCoord (x : M → ℂ) (hx_supp : ∀ m, m ∉ D → x m = 0) (hx_eig : Kc.mulVec x = (s_eig : ℂ) • x)
      (hx_n : ∑ m ∈ D, Complex.normSq (x m) = 1) :
      Complex.normSq (coord x 0) + Complex.normSq (coord x 1) = 1 := by
    have h := hInnerEq x x hx_supp hx_supp hx_eig hx_eig
    have hL : star (coord x 0) * coord x 0 + star (coord x 1) * coord x 1 =
        ((Complex.normSq (coord x 0) + Complex.normSq (coord x 1) : ℝ) : ℂ) := by
      push_cast; simp only [Complex.star_def, mul_comm _ (coord x _), Complex.mul_conj]
    have hR : ∑ m ∈ D, star (x m) * x m = ((∑ m ∈ D, Complex.normSq (x m) : ℝ) : ℂ) := by
      push_cast; apply Finset.sum_congr rfl; intro m _; rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [hL, hR, hx_n] at h; exact_mod_cast h
  let N : QMat := (w₁ : ℂ) • outer2 (coord u₁) (coord v₁) + (w₂ : ℂ) • outer2 (coord u₂) (coord v₂)
  have hGap : 2 * ‖N.det‖ < frobSq2 N :=
    r3_g16_rank1_sum_frob_det_gap hw₂ hw (coord u₁) (coord v₁) (coord u₂) (coord v₂)
      (hNormCoord u₁ hu₁_supp hu₁_eig hu₁_n) (hNormCoord v₁ hv₁_supp hv₁_eig hv₁_n)
      ((hInnerEq u₁ v₁ hu₁_supp hv₁_supp hu₁_eig hv₁_eig).trans huv₁)
      (hNormCoord u₂ hu₂_supp hu₂_eig hu₂_n) (hNormCoord v₂ hv₂_supp hv₂_eig hv₂_n)
      ((hInnerEq u₂ v₂ hu₂_supp hv₂_supp hu₂_eig hv₂_eig).trans huv₂)
  have hEqBloch : frobSq2 N = 2 * ‖N.det‖ := by
    apply r3_g16_bloch_ker_Adiag H hH hDiag c hc4 κ₀ hκ₀ s_eig hs_eig hKc_sq e₀ e₁
    · intro i hi j _
      have h := hPs_outer i j
      simp only [P_s, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mediatorSupportProj,
        Matrix.diagonal_apply] at h
      by_cases hij : i = j
      · subst hij; have hi' : i ∈ D := hi; simp only [if_true, hi'] at h ⊢; exact h.symm
      · simp only [hij, if_false] at h ⊢; exact h.symm
    · rw [Finset.sum_subset (Finset.subset_univ D) (fun m _ hm => by rw [he0_supp m hm, mul_zero])]
      have h : ∑ m : M, (Complex.normSq (e₀ m) : ℂ) = 1 := by exact_mod_cast he0N
      rw [← h]; apply Finset.sum_congr rfl; intro m _; rw [Complex.star_def, mul_comm, Complex.mul_conj]
    · rw [Finset.sum_subset (Finset.subset_univ D) (fun m _ hm => by rw [he1_supp m hm, mul_zero])]
      have h : ∑ m : M, (Complex.normSq (e₁ m) : ℂ) = 1 := by exact_mod_cast he1N
      rw [← h]; apply Finset.sum_congr rfl; intro m _; rw [Complex.star_def, mul_comm, Complex.mul_conj]
    · rw [← he01, Finset.sum_subset (Finset.subset_univ D)]
      intro m _ hm; rw [he0_supp m hm, star_zero, zero_mul]
    · intro i hi
      have h0 := hZero i hi
      rw [hExpand u₁ hu₁_supp hu₁_eig i, hExpand v₁ hv₁_supp hv₁_eig i,
          hExpand u₂ hu₂_supp hu₂_eig i, hExpand v₂ hv₂_supp hv₂_eig i] at h0
      simp only [N, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, outer2]
      simp only [star_add, star_mul'] at h0
      linear_combination h0
  linarith

/-- **Theorem A (`P₀ = P₁`) Across 100% of `G16_C1_TILTED_B_V2`:**
For ANY `st : TiltedWordState H hH c r0 κ₀ sp W S` (Branch 1 OR Branch 2, `swapped = false` OR `true`)
on a weight-`w` matching `S = {x₁, y₁} ∪ {x₂, y₂}` and ANY G16 Alice gate `a` (`localLiftA a ∈ ctx.G`),
`a` transports `Qproj S` to a coordinate projector `Qproj U` (`∃ U : Finset M, a * Qproj S * aᴴ = Qproj U`)! -/
theorem r3_g16_tilted_matching_P0_eq_P1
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
    (hA : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1) :
    ∃ U : Finset M, a * Qproj (({x₁, y₁} : Finset M) ∪ {x₂, y₂}) * aᴴ = Qproj U := by
  set D := compSet H hH c
  set S : Finset M := ({x₁, y₁} : Finset M) ∪ {x₂, y₂}
  set Kc := Hnorm H κ₀ D
  set Ks := Hnorm H κ₀ S
  have hc4 : D.card = 4 := (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG).1
  have hκ₀_ne : κ₀ ≠ 0 := by intro h0; rw [h0] at hκ₀_sq; norm_num at hκ₀_sq
  have hKc_sq : Kc * Kc = mediatorSupportProj D :=
    r3_g16_Hnorm_sq_good4 ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0 g hg hG κ₀ hκ₀_sq D (Or.inl ⟨c, hc, rfl⟩)
  have haL : aᴴ * a = 1 := localLiftA_unitary_left a (ctx.hG_unit _ ha).1
  have haR : a * aᴴ = 1 := localLiftA_unitary_right a (ctx.hG_unit _ ha).2
  have ha' : localLiftA aᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ ha
  have hA' : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice aᴴ ha').1 :=
    r3_g16_adj ctx hr H hH hDiag hNe hKern hSlice c hc a ha hA
  obtain ⟨dec⟩ := r3_g16_matching_P0_P1_scalar_compression ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0
    aᴴ ha' hA' x₁ y₁ x₂ y₂ hE1 hE2 hNeComp
  -- Notice `aᴴᴴ = a`, so `dec` describes the PUSHFORWARD `a * Qproj S * aᴴ`!
  set P₀ := dec.P₀₁ + dec.P₀₂
  set P₁ := dec.P₁₁ + dec.P₁₂
  have hPushS : ∀ r s i j, (a * Qproj S * aᴴ) (r, i) (s, j) =
      if r = 0 ∧ s = 0 then P₀ i j else if r = 1 ∧ s = 1 then P₁ i j else 0 := by
    intro r s i j; simpa only [Matrix.conjTranspose_conjTranspose] using dec.hMatch_block r s i j
  have hPushE1 : ∀ r s i j, (a * Qproj ({x₁, y₁} : Finset M) * aᴴ) (r, i) (s, j) =
      if r = 0 ∧ s = 0 then dec.P₀₁ i j else if r = 1 ∧ s = 1 then dec.P₁₁ i j else 0 := by
    intro r s i j; simpa only [Matrix.conjTranspose_conjTranspose] using dec.hEdge1_block r s i j
  have hPushE2 : ∀ r s i j, (a * Qproj ({x₂, y₂} : Finset M) * aᴴ) (r, i) (s, j) =
      if r = 0 ∧ s = 0 then dec.P₀₂ i j else if r = 1 ∧ s = 1 then dec.P₁₂ i j else 0 := by
    intro r s i j; simpa only [Matrix.conjTranspose_conjTranspose] using dec.hEdge2_block r s i j
  have hHE1 : a * ((1 : QMat) ⊗ₖ Hnorm H dec.c' ({x₁, y₁} : Finset M)) * aᴴ =
      (Matrix.diagonal ![1, 0] ⊗ₖ dec.P₀₁) - (Matrix.diagonal ![0, 1] ⊗ₖ dec.P₁₁) := by
    simpa only [Matrix.conjTranspose_conjTranspose] using dec.hH_E1
  have hHE2 : a * ((1 : QMat) ⊗ₖ Hnorm H dec.c' ({x₂, y₂} : Finset M)) * aᴴ =
      (Matrix.diagonal ![1, 0] ⊗ₖ dec.P₀₂) - (Matrix.diagonal ![0, 1] ⊗ₖ dec.P₁₂) := by
    simpa only [Matrix.conjTranspose_conjTranspose] using dec.hH_E2
  have hP0_herm : P₀.IsHermitian := dec.hP₀₁_herm.add dec.hP₀₂_herm
  have hP1_herm : P₁.IsHermitian := dec.hP₁₁_herm.add dec.hP₁₂_herm
  have hP02_P01 : dec.P₀₂ * dec.P₀₁ = 0 := by
    have h := congrArg Matrix.conjTranspose dec.hP₀_orth
    rw [Matrix.conjTranspose_mul, dec.hP₀₁_herm.eq, dec.hP₀₂_herm.eq, Matrix.conjTranspose_zero] at h; exact h
  have hP12_P11 : dec.P₁₂ * dec.P₁₁ = 0 := by
    have h := congrArg Matrix.conjTranspose dec.hP₁_orth
    rw [Matrix.conjTranspose_mul, dec.hP₁₁_herm.eq, dec.hP₁₂_herm.eq, Matrix.conjTranspose_zero] at h; exact h
  have hP0_sq : P₀ * P₀ = P₀ := by
    simp only [P₀, Matrix.add_mul, Matrix.mul_add, dec.hP₀₁_sq, dec.hP₀₂_sq, dec.hP₀_orth, hP02_P01, add_zero, zero_add]
  have hP1_sq : P₁ * P₁ = P₁ := by
    simp only [P₁, Matrix.add_mul, Matrix.mul_add, dec.hP₁₁_sq, dec.hP₁₂_sq, dec.hP₁_orth, hP12_P11, add_zero, zero_add]
  have hP0_add_P1 : P₀ + P₁ = Matrix.diagonal (fun m => ((dec.d₁ m + dec.d₂ m : ℝ) : ℂ)) := by
    ext i j
    have h1 := congrFun (congrFun dec.hSum1 i) j
    have h2 := congrFun (congrFun dec.hSum2 i) j
    simp only [P₀, P₁, Matrix.add_apply, Matrix.diagonal_apply, Complex.ofReal_add] at h1 h2 ⊢
    by_cases hij : i = j <;> simp only [hij, if_true, if_false] at h1 h2 ⊢ <;> linear_combination h1 + h2
  -- First show: if `P₀ = P₁`, then `∃ U, a * Qproj S * aᴴ = Qproj U`!
  have hDoneOfEq (hEq : P₀ = P₁) : ∃ U : Finset M, a * Qproj S * aᴴ = Qproj U := by
    have hDiagP0 : P₀ = Matrix.diagonal (fun m => (((dec.d₁ m + dec.d₂ m) / 2 : ℝ) : ℂ)) := by
      ext i j; have h := congrFun (congrFun hP0_add_P1 i) j
      rw [← hEq] at h
      simp only [Matrix.add_apply, Matrix.diagonal_apply] at h ⊢
      by_cases hij : i = j
      · rw [if_pos hij] at h ⊢; simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat] at h ⊢
        linear_combination h / 2
      · rw [if_neg hij] at h ⊢; linear_combination h / 2
    let U : Finset M := Finset.univ.filter (fun m => P₀ m m = 1)
    have hP0_U : P₀ = mediatorSupportProj U := by
      ext i j; rw [hDiagP0]
      simp only [mediatorSupportProj, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp only [if_true, U, Finset.mem_filter, Finset.mem_univ, true_and]
        have hSq := congrFun (congrFun hP0_sq i) i
        rw [hDiagP0, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at hSq
        have h01 : (((dec.d₁ i + dec.d₂ i) / 2 : ℝ) : ℂ) = 0 ∨ (((dec.d₁ i + dec.d₂ i) / 2 : ℝ) : ℂ) = 1 := by
          have hFac : (((dec.d₁ i + dec.d₂ i) / 2 : ℝ) : ℂ) * ((((dec.d₁ i + dec.d₂ i) / 2 : ℝ) : ℂ) - 1) = 0 := by
            linear_combination hSq
          rcases mul_eq_zero.mp hFac with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (sub_eq_zero.mp h1)
        have hVal : P₀ i i = (((dec.d₁ i + dec.d₂ i) / 2 : ℝ) : ℂ) := by
          rw [hDiagP0, Matrix.diagonal_apply_eq]
        rw [hVal]
        rcases h01 with h0 | h1
        · rw [h0, if_neg (by norm_num)]
        · rw [h1, if_pos rfl]
      · simp [hij]
    refine ⟨U, ?_⟩
    ext ⟨r, i⟩ ⟨s, j⟩
    rw [hPushS r s i j, ← hEq, hP0_U]
    rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl <;>
      simp [Matrix.kroneckerMap_apply]
  rcases dec.hDichotomy with hEq | hFail
  · exact hDoneOfEq hEq
  -- Otherwise derive `False` from either branch of `hFail`!
  exfalso
  -- Match `dec.c'` to `± κ₀` so `Hnorm H dec.c' S = s_c • Ks`!
  have hDecC_sq : ((dec.c' : ℂ) ^ 2) * largeWeight H hH c r0 = 1 := by
    have hE1_sq := congrArg (fun X => X * X) hHE1
    have hRHS_sq : ((Matrix.diagonal ![1, 0] ⊗ₖ dec.P₀₁) - (Matrix.diagonal ![0, 1] ⊗ₖ dec.P₁₁)) *
        ((Matrix.diagonal ![1, 0] ⊗ₖ dec.P₀₁) - (Matrix.diagonal ![0, 1] ⊗ₖ dec.P₁₁)) =
        (Matrix.diagonal ![1, 0] ⊗ₖ dec.P₀₁) + (Matrix.diagonal ![0, 1] ⊗ₖ dec.P₁₁) := by
      have h00 : (Matrix.diagonal ![1, 0] : QMat) * Matrix.diagonal ![1, 0] = Matrix.diagonal ![1, 0] := by
        ext p q; fin_cases p <;> fin_cases q <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      have h11 : (Matrix.diagonal ![0, 1] : QMat) * Matrix.diagonal ![0, 1] = Matrix.diagonal ![0, 1] := by
        ext p q; fin_cases p <;> fin_cases q <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      have h01 : (Matrix.diagonal ![1, 0] : QMat) * Matrix.diagonal ![0, 1] = 0 := by
        ext p q; fin_cases p <;> fin_cases q <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      have h10 : (Matrix.diagonal ![0, 1] : QMat) * Matrix.diagonal ![1, 0] = 0 := by
        ext p q; fin_cases p <;> fin_cases q <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_kronecker_mul, h00, h11, h01, h10,
        dec.hP₀₁_sq, dec.hP₁₁_sq, Matrix.zero_kronecker, sub_zero, zero_sub, sub_neg_eq_add]
    have hPushE1_mat : a * Qproj ({x₁, y₁} : Finset M) * aᴴ =
        (Matrix.diagonal ![1, 0] ⊗ₖ dec.P₀₁) + (Matrix.diagonal ![0, 1] ⊗ₖ dec.P₁₁) := by
      ext ⟨r, i⟩ ⟨s, j⟩; rw [hPushE1 r s i j]
      rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl <;>
        simp [Matrix.kroneckerMap_apply]
    have hLHS_sq : (a * ((1 : QMat) ⊗ₖ Hnorm H dec.c' ({x₁, y₁} : Finset M)) * aᴴ) *
        (a * ((1 : QMat) ⊗ₖ Hnorm H dec.c' ({x₁, y₁} : Finset M)) * aᴴ) =
        a * ((1 : QMat) ⊗ₖ (Hnorm H dec.c' ({x₁, y₁} : Finset M) * Hnorm H dec.c' ({x₁, y₁} : Finset M))) * aᴴ := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul]
      rw [← Matrix.mul_assoc ((1 : QMat) ⊗ₖ Hnorm H dec.c' _), ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    dsimp only at hE1_sq
    rw [hLHS_sq, hRHS_sq, ← hPushE1_mat] at hE1_sq
    have hConj : ((1 : QMat) ⊗ₖ (Hnorm H dec.c' ({x₁, y₁} : Finset M) * Hnorm H dec.c' ({x₁, y₁} : Finset M))) =
        Qproj ({x₁, y₁} : Finset M) := by
      calc _ = aᴴ * (a * ((1 : QMat) ⊗ₖ (Hnorm H dec.c' ({x₁, y₁} : Finset M) * Hnorm H dec.c' ({x₁, y₁} : Finset M))) * aᴴ) * a := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul, Matrix.mul_one]
        _ = aᴴ * (a * Qproj ({x₁, y₁} : Finset M) * aᴴ) * a := by rw [hE1_sq]
        _ = Qproj ({x₁, y₁} : Finset M) := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul, Matrix.mul_one]
    have hAt := congrFun (congrFun hConj (0, x₁)) (0, x₁)
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, mediatorSupportProj,
      Matrix.diagonal_apply_eq, Finset.mem_insert, true_or, if_true] at hAt
    rw [Matrix.mul_apply, Finset.sum_eq_single y₁] at hAt
    · simp only [Hnorm, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self, if_true] at hAt
      rw [← hE1.2.2]; linear_combination hAt
    · intro k _ hky
      by_cases hkx : k = x₁
      · subst hkx; simp [Hnorm, hDiag]
      · simp [Hnorm, hkx, hky]
    · simp
  have hw_ne : largeWeight H hH c r0 ≠ 0 := by intro hz; rw [hz, mul_zero] at hκ₀_sq; exact zero_ne_one hκ₀_sq
  have hRatio : (dec.c' : ℂ) = (κ₀ : ℂ) ∨ (dec.c' : ℂ) = -(κ₀ : ℂ) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (mul_right_cancel₀ hw_ne (hDecC_sq.trans hκ₀_sq.symm))
  let s_c : ℂ := if (dec.c' : ℂ) = (κ₀ : ℂ) then 1 else -1
  have hsc : s_c = 1 ∨ s_c = -1 := by dsimp only [s_c]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hsc_c' : (dec.c' : ℂ) = s_c * (κ₀ : ℂ) := by
    dsimp only [s_c]; rcases hRatio with h | h
    · rw [if_pos h, h, one_mul]
    · by_cases hEq : (dec.c' : ℂ) = (κ₀ : ℂ)
      · rw [if_pos hEq, hEq, one_mul]
      · rw [if_neg hEq, h]; ring
  -- `W_next := localLiftA a * W ∈ ctx.G`!
  set W_next : WMat := localLiftA a * W
  have hWn_mem : W_next ∈ ctx.G := ctx.hG_mul _ ha _ hW
  have hWn_adj : W_nextᴴ ∈ ctx.G := ctx.hG_adj _ hWn_mem
  have hWn_decomp : W_next * Wproj D =
      (embedB (a * st.K₁) (st.U_B * sp.P₁) + embedB (a * st.K₂) (st.U_B * sp.P₂)) * Wproj D := by
    calc W_next * Wproj D = localLiftA a * (W * Wproj D) := by simp only [W_next, Matrix.mul_assoc]
      _ = embedB a 1 * ((embedB st.K₁ (st.U_B * sp.P₁) + embedB st.K₂ (st.U_B * sp.P₂)) * Wproj D) := by
            rw [localLiftA_eq_embedB, st.hDecomp]
      _ = _ := by simp only [← Matrix.mul_assoc, Matrix.mul_add, embedB_mul, Matrix.one_mul]
  -- For EVERY `m ∈ D`, `F_m := compressedEffect ctx.ω.matrix W_nextᴴ m` is in `InStrictB2L H` and supported in `{d₁ + d₂ ≠ 0}`!
  have hFm_inL (m : M) : InStrictB2L H (compressedEffect ctx.ω.matrix W_nextᴴ m) := by
    obtain ⟨d_r, c_r, hEq⟩ := compressedEffect_in_L_real ctx H hH hDiag hNe hKern W_nextᴴ hWn_adj m
    exact ⟨fun i => (d_r i : ℂ), (c_r : ℂ), hEq⟩
  have hP01_row_zero (i : M) (hi0 : dec.d₁ i + dec.d₂ i = 0) : ∀ j, P₀ i j = 0 ∧ P₁ i j = 0 := by
    have hP0_ii_nn : 0 ≤ (P₀ i i).re := by
      have h := congrArg Complex.re (congrFun (congrFun hP0_sq i) i)
      rw [Matrix.mul_apply, Complex.re_sum] at h
      rw [← h]; apply Finset.sum_nonneg; intro k _
      have hSym : P₀ k i = star (P₀ i k) := (congrFun (congrFun hP0_herm.eq k) i).symm
      rw [hSym, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _
    have hP1_ii_nn : 0 ≤ (P₁ i i).re := by
      have h := congrArg Complex.re (congrFun (congrFun hP1_sq i) i)
      rw [Matrix.mul_apply, Complex.re_sum] at h
      rw [← h]; apply Finset.sum_nonneg; intro k _
      have hSym : P₁ k i = star (P₁ i k) := (congrFun (congrFun hP1_herm.eq k) i).symm
      rw [hSym, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _
    have hSum0 : (P₀ i i).re + (P₁ i i).re = 0 := by
      have h := congrArg Complex.re (congrFun (congrFun hP0_add_P1 i) i)
      simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Complex.add_re, Complex.ofReal_re, hi0] at h
      exact h
    have hP0_0 : (P₀ i i).re = 0 := by linarith
    have hP1_0 : (P₁ i i).re = 0 := by linarith
    intro j
    have h0 : P₀ i j = 0 := by
      have h := congrArg Complex.re (congrFun (congrFun hP0_sq i) i)
      rw [hP0_0, Matrix.mul_apply, Complex.re_sum] at h
      have hSum : ∑ k : M, Complex.normSq (P₀ i k) = 0 := by
        rw [← h]; apply Finset.sum_congr rfl; intro k _
        have hSym : P₀ k i = star (P₀ i k) := (congrFun (congrFun hP0_herm.eq k) i).symm
        rw [hSym, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hSum j (Finset.mem_univ j))
    have h1 : P₁ i j = 0 := by
      have h := congrArg Complex.re (congrFun (congrFun hP1_sq i) i)
      rw [hP1_0, Matrix.mul_apply, Complex.re_sum] at h
      have hSum : ∑ k : M, Complex.normSq (P₁ i k) = 0 := by
        rw [← h]; apply Finset.sum_congr rfl; intro k _
        have hSym : P₁ k i = star (P₁ i k) := (congrFun (congrFun hP1_herm.eq k) i).symm
        rw [hSym, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hSum j (Finset.mem_univ j))
    exact ⟨h0, h1⟩
  have hFm_supp (m : M) (hm : m ∈ D) (i j : M) (h0 : dec.d₁ i + dec.d₂ i = 0 ∨ dec.d₁ j + dec.d₂ j = 0) :
      compressedEffect ctx.ω.matrix W_nextᴴ m i j = 0 := by
    have hProjOut : W_next * Wproj D * W_nextᴴ = localLiftA (a * Qproj S * aᴴ) := by
      calc W_next * Wproj D * W_nextᴴ
          = localLiftA a * (W * Wproj D * Wᴴ) * (localLiftA a)ᴴ := by
              simp only [W_next, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = localLiftA a * localLiftA (Qproj S) * localLiftA aᴴ := by
              have hWproj : Wproj S = localLiftA (Qproj S) := by
                ext ⟨⟨p1, p2⟩, i⟩ ⟨⟨q1, q2⟩, j⟩
                simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
                by_cases h1 : p1 = q1 <;> by_cases h2 : p2 = q2 <;> simp [h1, h2]
              rw [st.hMove, hWproj, ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
        _ = localLiftA (a * Qproj S * aᴴ) := by
              rw [← HeadlineShadowGQFTExclusion.localLiftA_mul, ← HeadlineShadowGQFTExclusion.localLiftA_mul]
    have hSand : W_next * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W_nextᴴ =
        localLiftA (a * Qproj S * aᴴ) * (W_next * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W_nextᴴ) *
          localLiftA (a * Qproj S * aᴴ) := by
      have hEmD : Wproj D * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Wproj D =
          ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) := by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
        congr 1; ext x y
        rw [Matrix.mul_apply, Finset.sum_eq_single y]
        · rw [Matrix.mul_apply, Finset.sum_eq_single x]
          · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, Matrix.single_apply]
            by_cases hx : x = m
            · subst hx; by_cases hy : y = x
              · subst hy; simp [hm]
              · simp [Ne.symm hy]
            · simp [Ne.symm hx]
          · intro k _ hkx; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hkx)]
          · simp
        · intro k _ hky; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hky]
        · simp
      have hWnL : W_nextᴴ * W_next = 1 := (ctx.hG_unit _ hWn_mem).1
      rw [← hProjOut]
      calc W_next * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W_nextᴴ
          = W_next * (Wproj D * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Wproj D) * W_nextᴴ := by rw [hEmD]
        _ = (W_next * Wproj D * W_nextᴴ) * (W_next * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W_nextᴴ) *
              (W_next * Wproj D * W_nextᴴ) := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc W_nextᴴ W_next, hWnL, Matrix.one_mul]
    simp only [compressedEffect, Matrix.conjTranspose_conjTranspose]
    rw [hSand]
    apply Finset.sum_eq_zero; intro p _; apply Finset.sum_eq_zero; intro q _
    rcases h0 with hi0 | hj0
    · have hZero : (localLiftA (a * Qproj S * aᴴ) * (W_next * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W_nextᴴ) *
          localLiftA (a * Qproj S * aᴴ)) (q, i) (p, j) = 0 := by
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        apply Finset.sum_eq_zero; intro ⟨r, k⟩ _
        rw [HeadlineShadowGQFTExclusion.localLiftA_apply]
        by_cases hbq : q.2 = r.2
        · rw [if_pos hbq, one_mul, hPushS q.1 r.1 i k]
          split_ifs <;> simp [(hP01_row_zero i hi0 k).1, (hP01_row_zero i hi0 k).2]
        · simp [hbq]
      rw [hZero, mul_zero]
    · have hZero : (localLiftA (a * Qproj S * aᴴ) * (W_next * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W_nextᴴ) *
          localLiftA (a * Qproj S * aᴴ)) (q, i) (p, j) = 0 := by
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero; intro ⟨r, k⟩ _
        rw [HeadlineShadowGQFTExclusion.localLiftA_apply]
        by_cases hbp : r.2 = p.2
        · rw [if_pos hbp, one_mul, hPushS r.1 p.1 k j]
          have hCol0 : P₀ k j = 0 ∧ P₁ k j = 0 := by
            have h0' := congrFun (congrFun hP0_herm.eq k) j
            have h1' := congrFun (congrFun hP1_herm.eq k) j
            rw [Matrix.conjTranspose_apply, (hP01_row_zero j hj0 k).1, star_zero] at h0'
            rw [Matrix.conjTranspose_apply, (hP01_row_zero j hj0 k).2, star_zero] at h1'
            exact ⟨h0'.symm, h1'.symm⟩
          split_ifs <;> simp [hCol0.1, hCol0.2]
        · simp [hbp]
      rw [hZero, mul_zero]
  -- Unified symmetric contradiction helper covering BOTH branches of `hFail`!
  have hContra
      (xa ya xb yb : M)
      (hEa : EdgePair H hH (largeWeight H hH c r0) xa ya)
      (hEb : EdgePair H hH (largeWeight H hH c r0) xb yb)
      (hNeAB : compOf H hH xa ≠ compOf H hH xb)
      (hSubA : ({xa, ya} : Finset M) ⊆ S) (hSubB : ({xb, yb} : Finset M) ⊆ S)
      (P0a P1a P0b P1b : CMatrix M M) (ca cb : ℂ)
      (hP0_sum : P₀ = P0a + P0b)
      (hP0a_sq : P0a * P0a = P0a) (hP0b_sq : P0b * P0b = P0b)
      (hP0a_herm : P0a.IsHermitian) (hP0b_herm : P0b.IsHermitian)
      (hP0ab : P0a * P0b = 0)
      (hCompA : P0a * P₁ * P0a = ca • P0a) (hCompB : P0b * P₁ * P0b = cb • P0b)
      (hP0a_P1_P0b : P0a * P₁ * P0b = 0)
      (hPushEa : ∀ r s i j, (a * Qproj ({xa, ya} : Finset M) * aᴴ) (r, i) (s, j) =
        if r = 0 ∧ s = 0 then P0a i j else if r = 1 ∧ s = 1 then P1a i j else 0)
      (hPushEb : ∀ r s i j, (a * Qproj ({xb, yb} : Finset M) * aᴴ) (r, i) (s, j) =
        if r = 0 ∧ s = 0 then P0b i j else if r = 1 ∧ s = 1 then P1b i j else 0)
      (hHEa : a * ((1 : QMat) ⊗ₖ Hnorm H dec.c' ({xa, ya} : Finset M)) * aᴴ =
        (Matrix.diagonal ![1, 0] ⊗ₖ P0a) - (Matrix.diagonal ![0, 1] ⊗ₖ P1a))
      (hHEb : a * ((1 : QMat) ⊗ₖ Hnorm H dec.c' ({xb, yb} : Finset M)) * aᴴ =
        (Matrix.diagonal ![1, 0] ⊗ₖ P0b) - (Matrix.diagonal ![0, 1] ⊗ₖ P1b))
      (hca_ne : ca ≠ 1)
      (hAnnPair : ∀ (F : CMatrix M M), InStrictB2L H F →
        (∀ i j, (dec.d₁ i + dec.d₂ i = 0 ∨ dec.d₁ j + dec.d₂ j = 0) → F i j = 0) →
        ∀ (e₁ e₂ : M → ℂ), P0a.mulVec e₁ = e₁ → P0b.mulVec e₂ = e₂ →
          ∑ i : M, ∑ j : M, star (((1 - P₁).mulVec e₁) i) * F i j *
            ((if cb = 1 then e₂ else (1 - P₁).mulVec e₂) j) = 0) : False := by
    have hDisjAB : Disjoint ({xa, ya} : Finset M) ({xb, yb} : Finset M) := by
      rw [Finset.disjoint_left]; intro z hza hzb
      have h1 : z ∈ compSet H hH (compOf H hH xa) := by rw [hEa.2.1]; exact hza
      have h2 : z ∈ compSet H hH (compOf H hH xb) := by rw [hEb.2.1]; exact hzb
      exact hNeAB ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    -- Extract explicit unit `+1`-eigenvectors `ea, eb` of `Hnorm H dec.c'` on `{xa, ya}` and `{xb, yb}`!
    obtain ⟨ea, hea_supp, hea_norm, hea_eig⟩ := r3_g16_edge_ket_extract H hH hDiag (largeWeight H hH c r0) xa ya hEa dec.c' hDecC_sq
    obtain ⟨eb, heb_supp, heb_norm, heb_eig⟩ := r3_g16_edge_ket_extract H hH hDiag (largeWeight H hH c r0) xb yb hEb dec.c' hDecC_sq
    let ψa : Qubit × M → ℂ := fun p => if p.1 = 0 then ea p.2 else 0
    let ψb : Qubit × M → ℂ := fun p => if p.1 = 0 then eb p.2 else 0
    let e₁ : M → ℂ := fun i => (a.mulVec ψa) (0, i)
    let e₂ : M → ℂ := fun i => (a.mulVec ψb) (0, i)
    -- Show `a *ᵥ ψa = |0⟩ ⊗ e₁` and `P0a *ᵥ e₁ = e₁` (and identically for `b`, `e₂`)!
    have hEdgeVec (x y : M) (e_edge : M → ℂ) (he_supp : ∀ m, m ≠ x → m ≠ y → e_edge m = 0)
        (he_eig : (Hnorm H dec.c' ({x, y} : Finset M)).mulVec e_edge = e_edge)
        (P0e P1e : CMatrix M M)
        (hPushE : ∀ r s i j, (a * Qproj ({x, y} : Finset M) * aᴴ) (r, i) (s, j) =
          if r = 0 ∧ s = 0 then P0e i j else if r = 1 ∧ s = 1 then P1e i j else 0)
        (hHE : a * ((1 : QMat) ⊗ₖ Hnorm H dec.c' ({x, y} : Finset M)) * aᴴ =
          (Matrix.diagonal ![1, 0] ⊗ₖ P0e) - (Matrix.diagonal ![0, 1] ⊗ₖ P1e)) :
        let ψ : Qubit × M → ℂ := fun p => if p.1 = 0 then e_edge p.2 else 0
        let ev : M → ℂ := fun i => (a.mulVec ψ) (0, i)
        (∀ i, (a.mulVec ψ) (1, i) = 0) ∧ P0e.mulVec ev = ev ∧
        aᴴ.mulVec (fun p => if p.1 = 0 then ev p.2 else 0) = ψ := by
      dsimp only
      set ψ : Qubit × M → ℂ := fun p => if p.1 = 0 then e_edge p.2 else 0
      set ev : M → ℂ := fun i => (a.mulVec ψ) (0, i)
      have hPushE_mat : a * Qproj ({x, y} : Finset M) * aᴴ =
          (Matrix.diagonal ![1, 0] ⊗ₖ P0e) + (Matrix.diagonal ![0, 1] ⊗ₖ P1e) := by
        ext ⟨r, i⟩ ⟨s, j⟩; rw [hPushE r s i j]
        rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl <;>
          simp [Matrix.kroneckerMap_apply]
      have hAvg : (1 / 2 : ℂ) • (a * Qproj ({x, y} : Finset M) * aᴴ +
          a * ((1 : QMat) ⊗ₖ Hnorm H dec.c' ({x, y} : Finset M)) * aᴴ) = Matrix.diagonal ![1, 0] ⊗ₖ P0e := by
        rw [hPushE_mat, hHE]; ext ⟨r, i⟩ ⟨s, j⟩
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring
      have hQ_fix : (Qproj ({x, y} : Finset M)).mulVec ψ = ψ := by
        ext ⟨r, i⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single i]
          · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, mediatorSupportProj,
              Matrix.diagonal_apply_eq, ψ]
            by_cases hi : i ∈ ({x, y} : Finset M)
            · simp [hi]
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              simp [hi, he_supp i hi.1 hi.2]
          · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
          · simp
        · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
        · simp
      have hH_fix : ((1 : QMat) ⊗ₖ Hnorm H dec.c' ({x, y} : Finset M)).mulVec ψ = ψ := by
        ext ⟨r, i⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single r]
        · rcases qubit_cases r with rfl | rfl
          · have h := congrFun he_eig i
            rw [Matrix.mulVec, dotProduct] at h
            simpa only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, ψ, if_true] using h
          · exact Finset.sum_eq_zero (fun k _ => by simp [ψ])
        · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
        · simp
      have hProj_aψ : (Matrix.diagonal ![1, 0] ⊗ₖ P0e).mulVec (a.mulVec ψ) = a.mulVec ψ := by
        rw [← hAvg, Matrix.smul_mulVec, Matrix.add_mulVec]
        have h1 : (a * Qproj ({x, y} : Finset M) * aᴴ).mulVec (a.mulVec ψ) = a.mulVec ψ := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, haL,
            Matrix.mul_one, ← Matrix.mulVec_mulVec, hQ_fix]
        have h2 : (a * ((1 : QMat) ⊗ₖ Hnorm H dec.c' ({x, y} : Finset M)) * aᴴ).mulVec (a.mulVec ψ) = a.mulVec ψ := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, haL,
            Matrix.mul_one, ← Matrix.mulVec_mulVec, hH_fix]
        rw [h1, h2]; ext p; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
      have h1_zero : ∀ i, (a.mulVec ψ) (1, i) = 0 := by
        intro i; rw [← congrFun hProj_aψ (1, i), Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        exact Finset.sum_eq_zero (fun q _ => Finset.sum_eq_zero (fun k _ => by
          simp [Matrix.kroneckerMap_apply, Matrix.diagonal_apply]))
      have hP0e_ev : P0e.mulVec ev = ev := by
        ext i; have h := congrFun hProj_aψ (0, i)
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)] at h
        · simpa only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, one_mul,
            ev, Matrix.mulVec, dotProduct] using h
        · intro q _ hq0; exact Finset.sum_eq_zero (fun k _ => by
            rcases qubit_cases q with rfl | rfl
            · exact absurd rfl hq0
            · simp [Matrix.kroneckerMap_apply])
        · simp
      have hFull : (fun p : Qubit × M => if p.1 = 0 then ev p.2 else 0) = a.mulVec ψ := by
        ext ⟨r, i⟩; rcases qubit_cases r with rfl | rfl
        · rfl
        · simp [h1_zero i]
      refine ⟨h1_zero, hP0e_ev, ?_⟩
      rw [hFull, Matrix.mulVec_mulVec, haL, Matrix.one_mulVec]
    obtain ⟨_, he1_mem, ha_e1⟩ := hEdgeVec xa ya ea hea_supp hea_eig P0a P1a hPushEa hHEa
    obtain ⟨_, he2_mem, ha_e2⟩ := hEdgeVec xb yb eb heb_supp heb_eig P0b P1b hPushEb hHEb
    let ξ₁ : M → ℂ := (1 - P₁).mulVec e₁
    let ξ₂ : M → ℂ := if cb = 1 then e₂ else (1 - P₁).mulVec e₂
    -- Compute `Qproj S * aᴴ * (|r⟩ ⊗ ξ₁)` and `Qproj S * aᴴ * (|0⟩ ⊗ ξ₂)`!
    have hP1_ξ₁ : P₁.mulVec ξ₁ = 0 := by
      simp only [ξ₁, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hP1_sq, sub_self, Matrix.zero_mulVec]
    have hP0_ξ₁ : P₀.mulVec ξ₁ = (1 - ca) • e₁ := by
      have hP0b_e1 : P0b.mulVec e₁ = 0 := by
        have hP0ba : P0b * P0a = 0 := by
          have h := congrArg Matrix.conjTranspose hP0ab
          rw [Matrix.conjTranspose_mul, hP0a_herm.eq, hP0b_herm.eq, Matrix.conjTranspose_zero] at h; exact h
        calc P0b.mulVec e₁ = P0b.mulVec (P0a.mulVec e₁) := by rw [he1_mem]
          _ = (P0b * P0a).mulVec e₁ := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hP0ba, Matrix.zero_mulVec]
      have hP0b_P1_P0a : P0b * P₁ * P0a = 0 := by
        have h := congrArg Matrix.conjTranspose hP0a_P1_P0b
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP0a_herm.eq, hP0b_herm.eq, hP1_herm.eq,
          Matrix.conjTranspose_zero, ← Matrix.mul_assoc] at h; exact h
      have hP0_e1 : P₀.mulVec e₁ = e₁ := by
        rw [hP0_sum, Matrix.add_mulVec, he1_mem, hP0b_e1, add_zero]
      have hP0_P1_e1 : (P₀ * P₁).mulVec e₁ = ca • e₁ := by
        calc (P₀ * P₁).mulVec e₁ = (P₀ * P₁).mulVec (P0a.mulVec e₁) := by rw [he1_mem]
          _ = ((P0a + P0b) * P₁ * P0a).mulVec e₁ := by rw [Matrix.mulVec_mulVec, hP0_sum, Matrix.mul_assoc]
          _ = (P0a * P₁ * P0a + P0b * P₁ * P0a).mulVec e₁ := by rw [Matrix.add_mul, Matrix.add_mul]
          _ = (ca • P0a).mulVec e₁ := by rw [hCompA, hP0b_P1_P0a, add_zero]
          _ = ca • e₁ := by rw [Matrix.smul_mulVec, he1_mem]
      calc P₀.mulVec ξ₁ = (P₀ * (1 - P₁)).mulVec e₁ := by rw [Matrix.mulVec_mulVec]
        _ = P₀.mulVec e₁ - (P₀ * P₁).mulVec e₁ := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mulVec]
        _ = e₁ - ca • e₁ := by rw [hP0_e1, hP0_P1_e1]
        _ = (1 - ca) • e₁ := by ext i; simp [sub_mul]
    set sc₂ : ℂ := if cb = 1 then 1 else 1 - cb
    have hsc₂_ne : sc₂ ≠ 0 := by
      dsimp only [sc₂]; split_ifs with h
      · exact one_ne_zero
      · exact sub_ne_zero.mpr (Ne.symm h)
    have hP0_ξ₂ : P₀.mulVec ξ₂ = sc₂ • e₂ := by
      have hP0a_e2 : P0a.mulVec e₂ = 0 := by
        calc P0a.mulVec e₂ = P0a.mulVec (P0b.mulVec e₂) := by rw [he2_mem]
          _ = (P0a * P0b).mulVec e₂ := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hP0ab, Matrix.zero_mulVec]
      have hP0_e2 : P₀.mulVec e₂ = e₂ := by
        rw [hP0_sum, Matrix.add_mulVec, hP0a_e2, he2_mem, zero_add]
      dsimp only [ξ₂, sc₂]; split_ifs with hcb
      · rw [one_smul]; exact hP0_e2
      · have hP0_P1_e2 : (P₀ * P₁).mulVec e₂ = cb • e₂ := by
          calc (P₀ * P₁).mulVec e₂ = (P₀ * P₁).mulVec (P0b.mulVec e₂) := by rw [he2_mem]
            _ = ((P0a + P0b) * P₁ * P0b).mulVec e₂ := by rw [Matrix.mulVec_mulVec, hP0_sum, Matrix.mul_assoc]
            _ = (P0a * P₁ * P0b + P0b * P₁ * P0b).mulVec e₂ := by rw [Matrix.add_mul, Matrix.add_mul]
            _ = (cb • P0b).mulVec e₂ := by rw [hCompB, hP0a_P1_P0b, zero_add]
            _ = cb • e₂ := by rw [Matrix.smul_mulVec, he2_mem]
        calc P₀.mulVec ((1 - P₁).mulVec e₂) = P₀.mulVec e₂ - (P₀ * P₁).mulVec e₂ := by
              rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mulVec]
          _ = e₂ - cb • e₂ := by rw [hP0_e2, hP0_P1_e2]
          _ = (1 - cb) • e₂ := by ext i; simp [sub_mul]
    -- Helper: `(Qproj S * aᴴ) *ᵥ (|r⟩ ⊗ x) = aᴴ *ᵥ (|r⟩ ⊗ (if r = 0 then P₀ else P₁) *ᵥ x)`!
    have hQS_aH (r : Qubit) (x : M → ℂ) :
        (Qproj S * aᴴ).mulVec (fun p => if p.1 = r then x p.2 else 0) =
          aᴴ.mulVec (fun p => if p.1 = r then ((if r = 0 then P₀ else P₁).mulVec x) p.2 else 0) := by
      have hInter : Qproj S * aᴴ = aᴴ * (a * Qproj S * aᴴ) := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul]
      rw [hInter, ← Matrix.mulVec_mulVec]; congr 1
      ext ⟨q, i⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single r]
      · rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases q with rfl | rfl
        · simp only [if_true, hPushS 0 0, and_self, Matrix.mulVec, dotProduct]
        · exact Finset.sum_eq_zero (fun k _ => by simp [hPushS 1 0])
        · exact Finset.sum_eq_zero (fun k _ => by simp [hPushS 0 1])
        · simp only [show (1 : Qubit) ≠ 0 by decide, if_false, if_true, hPushS 1 1, and_self, Matrix.mulVec, dotProduct]
      · intro q' _ hq'; exact Finset.sum_eq_zero (fun k _ => by simp [hq'])
      · simp
    -- Now compute the exact `m ∈ D` annihilation equation from `hAnnPair (compressedEffect ω W_nextᴴ m)`!
    let Kof (k : Qubit) : Gate := if k = 0 then st.K₁ else st.K₂
    have hKL (k : Qubit) : (Kof k)ᴴ * Kof k = 1 := by
      rcases qubit_cases k with rfl | rfl; exact st.hK₁_L; exact st.hK₂_L
    have hKMove (k : Qubit) : Kof k * Qproj D * (Kof k)ᴴ = Qproj S := by
      rcases qubit_cases k with rfl | rfl; exact st.hK₁_move; exact st.hK₂_move
    have hK_QprojS (k : Qubit) : (Kof k)ᴴ * Qproj S = Qproj D * (Kof k)ᴴ := by
      calc (Kof k)ᴴ * Qproj S = (Kof k)ᴴ * (Kof k * Qproj D * (Kof k)ᴴ) := by rw [hKMove k]
        _ = Qproj D * (Kof k)ᴴ := by simp only [← Matrix.mul_assoc, hKL k, Matrix.one_mul]
    have hAnnEq (m : M) (hm : m ∈ D) :
        (∑ r' : Qubit,
          (sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₁ * st.U_Bᴴ) 0 0 *
            (sc₂ * star ((st.K₁ᴴ.mulVec ψa) (r', m)) * (st.K₁ᴴ.mulVec ψb) (r', m)) +
           sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₁ * st.U_Bᴴ) 1 0 *
            (star ((st.K₁ᴴ.mulVec ψa) (r', m)) * ((st.K₁ᴴ * aᴴ).mulVec (fun p => if p.1 = 1 then ξ₂ p.2 else 0)) (r', m)))) +
        (∑ r' : Qubit,
          (sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₂ * st.U_Bᴴ) 0 0 *
            (sc₂ * star ((st.K₂ᴴ.mulVec ψa) (r', m)) * (st.K₂ᴴ.mulVec ψb) (r', m)) +
           sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₂ * st.U_Bᴴ) 1 0 *
            (star ((st.K₂ᴴ.mulVec ψa) (r', m)) * ((st.K₂ᴴ * aᴴ).mulVec (fun p => if p.1 = 1 then ξ₂ p.2 else 0)) (r', m)))) = 0 := by
      have h0 := hAnnPair (compressedEffect ctx.ω.matrix W_nextᴴ m) (hFm_inL m) (hFm_supp m hm) e₁ e₂ he1_mem he2_mem
      have hEvalTerm (K : Gate) (hKL_K : Kᴴ * K = 1) (hKMove_K : K * Qproj D * Kᴴ = Qproj S) (R_B : QMat) :
          (∑ i : M, ∑ j : M, star (ξ₁ i) *
            (∑ a₁ : Qubit, ∑ a₂ : Qubit, sliceA_r3 ctx.ω.matrix R_B a₁ a₂ *
              ((a * K) * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * (a * K)ᴴ) (a₂, i) (a₁, j)) * ξ₂ j) =
          star (1 - ca) * ∑ r' : Qubit,
            (sliceA_r3 ctx.ω.matrix R_B 0 0 * (sc₂ * star ((Kᴴ.mulVec ψa) (r', m)) * (Kᴴ.mulVec ψb) (r', m)) +
             sliceA_r3 ctx.ω.matrix R_B 1 0 *
              (star ((Kᴴ.mulVec ψa) (r', m)) * ((Kᴴ * aᴴ).mulVec (fun p => if p.1 = 1 then ξ₂ p.2 else 0)) (r', m))) := by
        have hFactor (a₁ a₂ : Qubit) :
            (∑ i : M, ∑ j : M, star (ξ₁ i) *
              ((a * K) * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * (a * K)ᴴ) (a₂, i) (a₁, j) * ξ₂ j) =
            ∑ r' : Qubit,
              star (((Kᴴ * aᴴ).mulVec (fun p => if p.1 = a₂ then ξ₁ p.2 else 0)) (r', m)) *
              ((Kᴴ * aᴴ).mulVec (fun p => if p.1 = a₁ then ξ₂ p.2 else 0)) (r', m) := by
          have hEntry (i j : M) :
              ((a * K) * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * (a * K)ᴴ) (a₂, i) (a₁, j) =
              ∑ r' : Qubit, (a * K) (a₂, i) (r', m) * (a * K)ᴴ (r', m) (a₁, j) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            apply Finset.sum_congr rfl; intro r' _
            rw [Finset.sum_eq_single m]
            · congr 1; rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r']
              · rw [Finset.sum_eq_single m]
                · simp [Matrix.kroneckerMap_apply]
                · intro k _ hkm; simp [Matrix.kroneckerMap_apply, Ne.symm hkm]
                · simp
              · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqr])
              · simp
            · intro k _ hkm
              have h0' : ((a * K) * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ))) (a₂, i) (r', k) = 0 := by
                rw [Matrix.mul_apply, Fintype.sum_prod_type]
                exact Finset.sum_eq_zero (fun q _ => Finset.sum_eq_zero (fun t _ => by
                  simp [Matrix.kroneckerMap_apply, Ne.symm hkm]))
              rw [h0', zero_mul]
            · simp
          simp_rw [hEntry]
          calc ∑ i : M, ∑ j : M, star (ξ₁ i) * (∑ r' : Qubit, (a * K) (a₂, i) (r', m) * (a * K)ᴴ (r', m) (a₁, j)) * ξ₂ j
              = ∑ r' : Qubit, (∑ i : M, star (ξ₁ i) * (a * K) (a₂, i) (r', m)) *
                  (∑ j : M, (a * K)ᴴ (r', m) (a₁, j) * ξ₂ j) := by
                    simp only [Fin.sum_univ_two, mul_add, add_mul, Finset.sum_add_distrib]
                    congr 1 <;>
                    · rw [Finset.sum_mul_sum]
                      apply Finset.sum_congr rfl; intro i _
                      apply Finset.sum_congr rfl; intro j _; ring
            _ = _ := by
                  apply Finset.sum_congr rfl; intro r' _
                  have hL : ∑ i : M, star (ξ₁ i) * (a * K) (a₂, i) (r', m) =
                      star (((Kᴴ * aᴴ).mulVec (fun p => if p.1 = a₂ then ξ₁ p.2 else 0)) (r', m)) := by
                    conv_rhs => rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
                    rw [Finset.sum_eq_single a₂]
                    · rw [star_sum]; apply Finset.sum_congr rfl; intro i _
                      simp only [if_true, ← Matrix.conjTranspose_mul, Matrix.conjTranspose_apply, star_mul', star_star]
                      ring
                    · intro q _ hq; exact Finset.sum_eq_zero (fun i _ => by simp [hq])
                    · simp
                  have hR : ∑ j : M, (a * K)ᴴ (r', m) (a₁, j) * ξ₂ j =
                      ((Kᴴ * aᴴ).mulVec (fun p => if p.1 = a₁ then ξ₂ p.2 else 0)) (r', m) := by
                    conv_rhs => rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
                    rw [Finset.sum_eq_single a₁]
                    · apply Finset.sum_congr rfl; intro j _
                      simp only [if_true, Matrix.conjTranspose_mul]
                    · intro q _ hq; exact Finset.sum_eq_zero (fun j _ => by simp [hq])
                    · simp
                  rw [hL, hR]
        -- Simplify `(Kᴴ * aᴴ) *ᵥ (|a₂⟩ ⊗ ξ₁)` at `(r', m)` using `m ∈ D`!
        have hEvalOnD (v : Qubit × M → ℂ) (r' : Qubit) :
            ((Kᴴ * aᴴ).mulVec v) (r', m) = (Kᴴ.mulVec ((Qproj S * aᴴ).mulVec v)) (r', m) := by
          have h1 : Qproj D * Kᴴ = Kᴴ * Qproj S := by
            calc Qproj D * Kᴴ = Kᴴ * (K * Qproj D * Kᴴ) := by simp only [← Matrix.mul_assoc, hKL_K, Matrix.one_mul]
              _ = Kᴴ * Qproj S := by rw [hKMove_K]
          have h2 : ((Qproj D * (Kᴴ * aᴴ)).mulVec v) (r', m) = ((Kᴴ * aᴴ).mulVec v) (r', m) := by
            rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single r']
            · rw [Finset.sum_eq_single m]
              · simp [mediatorSupportProj, hm, Matrix.kroneckerMap_apply]
              · intro k _ hkm; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hkm)]
              · simp
            · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
            · simp
          rw [← h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, Matrix.mulVec_mulVec]
        have hξ1_1 (r' : Qubit) : ((Kᴴ * aᴴ).mulVec (fun p => if p.1 = 1 then ξ₁ p.2 else 0)) (r', m) = 0 := by
          rw [hEvalOnD, hQS_aH 1 ξ₁]
          simp only [show (1 : Qubit) ≠ 0 by decide, if_false, hP1_ξ₁, Pi.zero_apply, ite_self]
          change (Kᴴ.mulVec (aᴴ.mulVec 0)) (r', m) = 0
          simp
        have hξ1_0 (r' : Qubit) : ((Kᴴ * aᴴ).mulVec (fun p => if p.1 = 0 then ξ₁ p.2 else 0)) (r', m) =
            (1 - ca) * (Kᴴ.mulVec ψa) (r', m) := by
          rw [hEvalOnD, hQS_aH 0 ξ₁]
          simp only [if_true, hP0_ξ₁, Pi.smul_apply, smul_eq_mul]
          have hSmul : (fun p : Qubit × M => if p.1 = 0 then (1 - ca) * e₁ p.2 else 0) =
              (1 - ca) • (fun p : Qubit × M => if p.1 = 0 then e₁ p.2 else 0) := by
            ext p; by_cases h : p.1 = 0 <;> simp [h]
          rw [hSmul, Matrix.mulVec_smul, ha_e1, Matrix.mulVec_smul]; rfl
        have hξ2_0 (r' : Qubit) : ((Kᴴ * aᴴ).mulVec (fun p => if p.1 = 0 then ξ₂ p.2 else 0)) (r', m) =
            sc₂ * (Kᴴ.mulVec ψb) (r', m) := by
          rw [hEvalOnD, hQS_aH 0 ξ₂]
          simp only [if_true, hP0_ξ₂, Pi.smul_apply, smul_eq_mul]
          have hSmul : (fun p : Qubit × M => if p.1 = 0 then sc₂ * e₂ p.2 else 0) =
              sc₂ • (fun p : Qubit × M => if p.1 = 0 then e₂ p.2 else 0) := by
            ext p; by_cases h : p.1 = 0 <;> simp [h]
          rw [hSmul, Matrix.mulVec_smul, ha_e2, Matrix.mulVec_smul]; rfl
        calc ∑ i : M, ∑ j : M, star (ξ₁ i) *
              (∑ a₁ : Qubit, ∑ a₂ : Qubit, sliceA_r3 ctx.ω.matrix R_B a₁ a₂ *
                ((a * K) * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * (a * K)ᴴ) (a₂, i) (a₁, j)) * ξ₂ j
            = ∑ a₁ : Qubit, ∑ a₂ : Qubit, sliceA_r3 ctx.ω.matrix R_B a₁ a₂ *
                (∑ i : M, ∑ j : M, star (ξ₁ i) *
                  ((a * K) * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * (a * K)ᴴ) (a₂, i) (a₁, j) * ξ₂ j) := by
                    have hPull (f : Qubit → Qubit → M → M → ℂ) (g : Qubit → Qubit → ℂ) :
                        ∑ i : M, ∑ j : M, star (ξ₁ i) * (∑ a₁ : Qubit, ∑ a₂ : Qubit, g a₁ a₂ * f a₁ a₂ i j) * ξ₂ j =
                        ∑ a₁ : Qubit, ∑ a₂ : Qubit, g a₁ a₂ * (∑ i : M, ∑ j : M, star (ξ₁ i) * f a₁ a₂ i j * ξ₂ j) := by
                      simp only [Fin.sum_univ_two, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
                      have h1 (a₁ a₂ : Qubit) :
                          ∑ i : M, ∑ j : M, star (ξ₁ i) * (g a₁ a₂ * f a₁ a₂ i j) * ξ₂ j =
                          ∑ i : M, ∑ j : M, g a₁ a₂ * (star (ξ₁ i) * f a₁ a₂ i j * ξ₂ j) :=
                        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
                      rw [h1 0 0, h1 0 1, h1 1 0, h1 1 1]
                    exact hPull _ _
          _ = ∑ a₁ : Qubit, ∑ a₂ : Qubit, sliceA_r3 ctx.ω.matrix R_B a₁ a₂ *
                ∑ r' : Qubit,
                  star (((Kᴴ * aᴴ).mulVec (fun p => if p.1 = a₂ then ξ₁ p.2 else 0)) (r', m)) *
                  ((Kᴴ * aᴴ).mulVec (fun p => if p.1 = a₁ then ξ₂ p.2 else 0)) (r', m) := by
                    apply Finset.sum_congr rfl; intro a₁ _; apply Finset.sum_congr rfl; intro a₂ _
                    rw [hFactor a₁ a₂]
          _ = _ := by
                simp only [Fin.sum_univ_two, hξ1_1, star_zero, zero_mul, add_zero, mul_zero,
                  hξ1_0, hξ2_0, star_mul']
                ring
      have hSplit : (∑ i : M, ∑ j : M, star (ξ₁ i) * compressedEffect ctx.ω.matrix W_nextᴴ m i j * ξ₂ j) =
          (∑ i : M, ∑ j : M, star (ξ₁ i) *
            (∑ a₁ : Qubit, ∑ a₂ : Qubit, sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₁ * st.U_Bᴴ) a₁ a₂ *
              ((a * st.K₁) * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * (a * st.K₁)ᴴ) (a₂, i) (a₁, j)) * ξ₂ j) +
          (∑ i : M, ∑ j : M, star (ξ₁ i) *
            (∑ a₁ : Qubit, ∑ a₂ : Qubit, sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₂ * st.U_Bᴴ) a₁ a₂ *
              ((a * st.K₂) * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * (a * st.K₂)ᴴ) (a₂, i) (a₁, j)) * ξ₂ j) := by
        simp_rw [tiltedWordState_pop_adj_general ctx.ω.matrix D sp W_next (a * st.K₁) (a * st.K₂) st.U_B hWn_decomp m hm]
        simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
      rw [hSplit, hEvalTerm st.K₁ st.hK₁_L st.hK₁_move (st.U_B * sp.P₁ * st.U_Bᴴ),
          hEvalTerm st.K₂ st.hK₂_L st.hK₂_move (st.U_B * sp.P₂ * st.U_Bᴴ), ← mul_add] at h0
      have hCa_ne : star (1 - ca) ≠ 0 := fun hz => hca_ne (sub_eq_zero.mp (star_eq_zero.mp hz)).symm
      exact (mul_eq_zero.mp h0).resolve_left hCa_ne
    -- Now extract the exact single-qubit + `V_{s_eig}` vectors `u_k, v_k` for BOTH `swapped = false` and `swapped = true`!
    have hψ_Ks (x y : M) (hEp : EdgePair H hH (largeWeight H hH c r0) x y)
        (e_edge : M → ℂ) (he_supp : ∀ m, m ≠ x → m ≠ y → e_edge m = 0)
        (hSubE : ({x, y} : Finset M) ⊆ S)
        (he_eig : (Hnorm H dec.c' ({x, y} : Finset M)).mulVec e_edge = e_edge) :
        Ks.mulVec e_edge = s_c • e_edge := by
      have hsc_sq : s_c * s_c = 1 := by rcases hsc with h | h <;> rw [h] <;> ring
      ext i
      have h := congrFun he_eig i
      rw [Matrix.mulVec, dotProduct] at h ⊢
      have hSum : ∑ k : M, Ks i k * e_edge k = s_c * ∑ k : M, Hnorm H dec.c' ({x, y} : Finset M) i k * e_edge k := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
        by_cases hk : k = x ∨ k = y
        · have hkE : k ∈ ({x, y} : Finset M) := by rcases hk with rfl | rfl <;> simp
          have hkS : k ∈ S := hSubE hkE
          by_cases hiE : i ∈ ({x, y} : Finset M)
          · have hiS : i ∈ S := hSubE hiE
            simp only [Ks, Hnorm, hiE, hkE, hiS, hkS, and_self, if_true, hsc_c']
            linear_combination ((κ₀ : ℂ) * H i k * e_edge k) * hsc_sq.symm
          · have hHik : H i k = 0 := by
              apply H_eq_zero_across_comp H hH; intro hEq
              have hiC : i ∈ compSet H hH (compOf H hH x) := by
                have hkC : k ∈ compSet H hH (compOf H hH x) := by rw [hEp.2.1]; exact hkE
                simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and] at hkC ⊢
                exact hEq.trans hkC
              rw [hEp.2.1] at hiC; exact hiE hiC
            simp [Ks, Hnorm, hHik]
        · push_neg at hk; rw [he_supp k hk.1 hk.2, mul_zero, mul_zero, mul_zero]
      rw [hSum, h]; rfl
    have hea_Ks : Ks.mulVec ea = s_c • ea := hψ_Ks xa ya hEa ea hea_supp hSubA hea_eig
    have heb_Ks : Ks.mulVec eb = s_c • eb := hψ_Ks xb yb hEb eb heb_supp hSubB heb_eig
    -- Both `ψa, ψb` are eigenvectors of `Qproj S`, `pauliZ ⊗ P_S` (`+1`), and `1_A ⊗ Ks` (`s_c`), unit, orthogonal!
    have hψ_props (x y : M) (e_edge : M → ℂ) (he_supp : ∀ m, m ≠ x → m ≠ y → e_edge m = 0)
        (hSubE : ({x, y} : Finset M) ⊆ S) (he_norm : ∑ m : M, Complex.normSq (e_edge m) = 1)
        (he_Ks : Ks.mulVec e_edge = s_c • e_edge) :
        let ψ : Qubit × M → ℂ := fun p => if p.1 = 0 then e_edge p.2 else 0
        (Qproj S).mulVec ψ = ψ ∧
        (pauliZ ⊗ₖ mediatorSupportProj S).mulVec ψ = ψ ∧
        ((1 : QMat) ⊗ₖ Ks).mulVec ψ = s_c • ψ ∧
        ∑ p : Qubit × M, Complex.normSq (ψ p) = 1 := by
      dsimp only
      set ψ : Qubit × M → ℂ := fun p => if p.1 = 0 then e_edge p.2 else 0
      have he_S (m : M) (hm : m ∉ S) : e_edge m = 0 := by
        have hNotE : m ∉ ({x, y} : Finset M) := fun hE => hm (hSubE hE)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hNotE
        exact he_supp m hNotE.1 hNotE.2
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext ⟨r, i⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single i]
          · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, mediatorSupportProj,
              Matrix.diagonal_apply_eq, ψ]
            by_cases hi : i ∈ S
            · simp [hi]
            · simp [hi, he_S i hi]
          · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
          · simp
        · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
        · simp
      · ext ⟨r, i⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single i]
          · rcases qubit_cases r with rfl | rfl
            · simp only [Matrix.kroneckerMap_apply, pauliZ, mediatorSupportProj,
                Matrix.diagonal_apply_eq, ψ, if_true]
              by_cases hi : i ∈ S
              · simp [hi]
              · simp [hi, he_S i hi]
            · simp [ψ]
          · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
          · simp
        · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by
            rcases qubit_cases q with rfl | rfl <;> rcases qubit_cases r with rfl | rfl <;>
              simp [Matrix.kroneckerMap_apply, pauliZ] at hqr ⊢)
        · simp
      · ext ⟨r, i⟩; simp only [Pi.smul_apply, smul_eq_mul]; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single r]
        · rcases qubit_cases r with rfl | rfl
          · have h := congrFun he_Ks i
            rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
            simpa only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, ψ, if_true] using h
          · simp only [ψ, show (1 : Qubit) ≠ 0 by decide, if_false, mul_zero]
            exact Finset.sum_eq_zero (fun k _ => by simp)
        · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
        · simp
      · rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        simp only [if_true, show (1 : Qubit) ≠ 0 by decide, if_false, map_zero, Finset.sum_const_zero, add_zero]
        exact he_norm
    obtain ⟨hψa_Q, hψa_Z, hψa_H, hψa_norm⟩ := hψ_props xa ya ea hea_supp hSubA hea_norm hea_Ks
    obtain ⟨hψb_Q, hψb_Z, hψb_H, hψb_norm⟩ := hψ_props xb yb eb heb_supp hSubB heb_norm heb_Ks
    have hψab_orth : ∑ p : Qubit × M, star (ψa p) * ψb p = 0 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [ψa, ψb, if_true, show (1 : Qubit) ≠ 0 by decide, if_false, star_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
      apply Finset.sum_eq_zero; intro m _
      by_cases hma : m = xa ∨ m = ya
      · have hmA : m ∈ ({xa, ya} : Finset M) := by rcases hma with rfl | rfl <;> simp
        have hmNotB : m ∉ ({xb, yb} : Finset M) := Finset.disjoint_left.mp hDisjAB hmA
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmNotB
        rw [heb_supp m hmNotB.1 hmNotB.2, mul_zero]
      · push_neg at hma; rw [hea_supp m hma.1 hma.2, star_zero, zero_mul]
    -- Determine the common Site-A qubit `r₀` and common `Kc` eigenvalue `s_eig ∈ {1, -1}` of `K_kᴴ ψa, K_kᴴ ψb`!
    let r₀ : Qubit := if st.swapped then (if st.ε₁ * s_c = 1 then 0 else 1) else inQubit st.ε₁ 0
    let s_eig : ℝ := if st.swapped then (if st.ε₂ = 1 then 1 else -1) else (if st.ε₂ * s_c = 1 then 1 else -1)
    have hs_eig : s_eig = 1 ∨ s_eig = -1 := by dsimp only [s_eig]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl; exact Or.inl rfl; exact Or.inr rfl]
    have hPullVec (k : Qubit) (ψ : Qubit × M → ℂ)
        (hψQ : (Qproj S).mulVec ψ = ψ) (hψZ : (pauliZ ⊗ₖ mediatorSupportProj S).mulVec ψ = ψ)
        (hψH : ((1 : QMat) ⊗ₖ Ks).mulVec ψ = s_c • ψ) :
        let φ := (Kof k)ᴴ.mulVec ψ
        (∀ r i, r ≠ r₀ → φ (r, i) = 0) ∧
        (∀ i, i ∉ D → φ (r₀, i) = 0) ∧
        Kc.mulVec (fun i => φ (r₀, i)) = (s_eig : ℂ) • (fun i => φ (r₀, i)) := by
      dsimp only
      set φ := (Kof k)ᴴ.mulVec ψ
      have hφQ : (Qproj D).mulVec φ = φ := by
        rw [Matrix.mulVec_mulVec, ← hK_QprojS k, ← Matrix.mulVec_mulVec, hψQ]
      have hφ_supp (r : Qubit) (i : M) (hi : i ∉ D) : φ (r, i) = 0 := by
        rw [← congrFun hφQ (r, i), Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single i]
          · simp [mediatorSupportProj, hi, Matrix.kroneckerMap_apply]
          · intro j _ hji; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hji)]
          · simp
        · intro q _ hqr; exact Finset.sum_eq_zero (fun j _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
        · simp
      have hε1_sq : st.ε₁ * st.ε₁ = 1 := by rcases st.hε₁ with h | h <;> rw [h] <;> ring
      have hε2_sq : st.ε₂ * st.ε₂ = 1 := by rcases st.hε₂ with h | h <;> rw [h] <;> ring
      have hZ_pull : (pauliZ ⊗ₖ mediatorSupportProj D).mulVec φ =
          (if st.swapped then st.ε₁ * s_c else st.ε₁) • φ := by
        have hZc := st.hZ_conj
        cases hSw : st.swapped
        · rw [hSw] at hZc; simp only [Bool.false_eq_true, if_false] at hZc ⊢
          have h1 : (Kof k)ᴴ * (pauliZ ⊗ₖ mediatorSupportProj S) =
              st.ε₁ • ((pauliZ ⊗ₖ mediatorSupportProj D) * (Kof k)ᴴ) := by
            have hKeq : Kof k * (pauliZ ⊗ₖ mediatorSupportProj D) * (Kof k)ᴴ =
                st.ε₁ • (pauliZ ⊗ₖ mediatorSupportProj S) := by
              rcases qubit_cases k with rfl | rfl; exact hZc.1; exact hZc.2
            calc (Kof k)ᴴ * (pauliZ ⊗ₖ mediatorSupportProj S)
                = st.ε₁ • ((Kof k)ᴴ * (st.ε₁ • (pauliZ ⊗ₖ mediatorSupportProj S))) := by
                    rw [Matrix.mul_smul, smul_smul, hε1_sq, one_smul]
              _ = st.ε₁ • ((Kof k)ᴴ * (Kof k * (pauliZ ⊗ₖ mediatorSupportProj D) * (Kof k)ᴴ)) := by rw [← hKeq]
              _ = st.ε₁ • ((pauliZ ⊗ₖ mediatorSupportProj D) * (Kof k)ᴴ) := by
                    simp only [← Matrix.mul_assoc, hKL k, Matrix.one_mul]
          calc (pauliZ ⊗ₖ mediatorSupportProj D).mulVec φ
              = st.ε₁ • (st.ε₁ • ((pauliZ ⊗ₖ mediatorSupportProj D) * (Kof k)ᴴ)).mulVec ψ := by
                  rw [Matrix.smul_mulVec, smul_smul, hε1_sq, one_smul, Matrix.mulVec_mulVec]
            _ = st.ε₁ • ((Kof k)ᴴ * (pauliZ ⊗ₖ mediatorSupportProj S)).mulVec ψ := by rw [← h1]
            _ = st.ε₁ • φ := by rw [← Matrix.mulVec_mulVec, hψZ]
        · rw [hSw] at hZc; simp only [if_true] at hZc ⊢
          have h1 : (Kof k)ᴴ * ((1 : QMat) ⊗ₖ Ks) =
              st.ε₁ • ((pauliZ ⊗ₖ mediatorSupportProj D) * (Kof k)ᴴ) := by
            have hKeq : Kof k * (pauliZ ⊗ₖ mediatorSupportProj D) * (Kof k)ᴴ =
                st.ε₁ • ((1 : QMat) ⊗ₖ Ks) := by
              rcases qubit_cases k with rfl | rfl; exact hZc.1; exact hZc.2
            calc (Kof k)ᴴ * ((1 : QMat) ⊗ₖ Ks)
                = st.ε₁ • ((Kof k)ᴴ * (st.ε₁ • ((1 : QMat) ⊗ₖ Ks))) := by
                    rw [Matrix.mul_smul, smul_smul, hε1_sq, one_smul]
              _ = st.ε₁ • ((Kof k)ᴴ * (Kof k * (pauliZ ⊗ₖ mediatorSupportProj D) * (Kof k)ᴴ)) := by rw [← hKeq]
              _ = st.ε₁ • ((pauliZ ⊗ₖ mediatorSupportProj D) * (Kof k)ᴴ) := by
                    simp only [← Matrix.mul_assoc, hKL k, Matrix.one_mul]
          calc (pauliZ ⊗ₖ mediatorSupportProj D).mulVec φ
              = st.ε₁ • (st.ε₁ • ((pauliZ ⊗ₖ mediatorSupportProj D) * (Kof k)ᴴ)).mulVec ψ := by
                  rw [Matrix.smul_mulVec, smul_smul, hε1_sq, one_smul, Matrix.mulVec_mulVec]
            _ = st.ε₁ • ((Kof k)ᴴ * ((1 : QMat) ⊗ₖ Ks)).mulVec ψ := by rw [← h1]
            _ = (st.ε₁ * s_c) • φ := by rw [← Matrix.mulVec_mulVec, hψH, Matrix.mulVec_smul, smul_smul]
      have hH_pull : ((1 : QMat) ⊗ₖ Kc).mulVec φ = (s_eig : ℂ) • φ := by
        have hHc := st.hH_conj
        have hNeg : (-1 : ℂ) ≠ 1 := by norm_num
        have hSc_eq : (s_eig : ℂ) = if st.swapped then st.ε₂ else st.ε₂ * s_c := by
          dsimp only [s_eig]; cases st.swapped
          · simp only [Bool.false_eq_true, if_false]
            rcases st.hε₂ with h2 | h2 <;> rcases hsc with hc' | hc' <;> simp [h2, hc', hNeg]
          · simp only [if_true]
            rcases st.hε₂ with h2 | h2 <;> simp [h2, hNeg]
        rw [hSc_eq]
        cases hSw : st.swapped
        · rw [hSw] at hHc; simp only [Bool.false_eq_true, if_false] at hHc ⊢
          have h1 : (Kof k)ᴴ * ((1 : QMat) ⊗ₖ Ks) = st.ε₂ • (((1 : QMat) ⊗ₖ Kc) * (Kof k)ᴴ) := by
            have hKeq : Kof k * ((1 : QMat) ⊗ₖ Kc) * (Kof k)ᴴ = st.ε₂ • ((1 : QMat) ⊗ₖ Ks) := by
              rcases qubit_cases k with rfl | rfl; exact hHc.1; exact hHc.2
            calc (Kof k)ᴴ * ((1 : QMat) ⊗ₖ Ks)
                = st.ε₂ • ((Kof k)ᴴ * (st.ε₂ • ((1 : QMat) ⊗ₖ Ks))) := by
                    rw [Matrix.mul_smul, smul_smul, hε2_sq, one_smul]
              _ = st.ε₂ • ((Kof k)ᴴ * (Kof k * ((1 : QMat) ⊗ₖ Kc) * (Kof k)ᴴ)) := by rw [← hKeq]
              _ = st.ε₂ • (((1 : QMat) ⊗ₖ Kc) * (Kof k)ᴴ) := by
                    simp only [← Matrix.mul_assoc, hKL k, Matrix.one_mul]
          calc ((1 : QMat) ⊗ₖ Kc).mulVec φ
              = st.ε₂ • (st.ε₂ • (((1 : QMat) ⊗ₖ Kc) * (Kof k)ᴴ)).mulVec ψ := by
                  rw [Matrix.smul_mulVec, smul_smul, hε2_sq, one_smul, Matrix.mulVec_mulVec]
            _ = st.ε₂ • ((Kof k)ᴴ * ((1 : QMat) ⊗ₖ Ks)).mulVec ψ := by rw [← h1]
            _ = (st.ε₂ * s_c) • φ := by rw [← Matrix.mulVec_mulVec, hψH, Matrix.mulVec_smul, smul_smul]
        · rw [hSw] at hHc; simp only [if_true] at hHc ⊢
          have h1 : (Kof k)ᴴ * (pauliZ ⊗ₖ mediatorSupportProj S) =
              st.ε₂ • (((1 : QMat) ⊗ₖ Kc) * (Kof k)ᴴ) := by
            have hKeq : Kof k * ((1 : QMat) ⊗ₖ Kc) * (Kof k)ᴴ =
                st.ε₂ • (pauliZ ⊗ₖ mediatorSupportProj S) := by
              rcases qubit_cases k with rfl | rfl; exact hHc.1; exact hHc.2
            calc (Kof k)ᴴ * (pauliZ ⊗ₖ mediatorSupportProj S)
                = st.ε₂ • ((Kof k)ᴴ * (st.ε₂ • (pauliZ ⊗ₖ mediatorSupportProj S))) := by
                    rw [Matrix.mul_smul, smul_smul, hε2_sq, one_smul]
              _ = st.ε₂ • ((Kof k)ᴴ * (Kof k * ((1 : QMat) ⊗ₖ Kc) * (Kof k)ᴴ)) := by rw [← hKeq]
              _ = st.ε₂ • (((1 : QMat) ⊗ₖ Kc) * (Kof k)ᴴ) := by
                    simp only [← Matrix.mul_assoc, hKL k, Matrix.one_mul]
          calc ((1 : QMat) ⊗ₖ Kc).mulVec φ
              = st.ε₂ • (st.ε₂ • (((1 : QMat) ⊗ₖ Kc) * (Kof k)ᴴ)).mulVec ψ := by
                  rw [Matrix.smul_mulVec, smul_smul, hε2_sq, one_smul, Matrix.mulVec_mulVec]
            _ = st.ε₂ • ((Kof k)ᴴ * (pauliZ ⊗ₖ mediatorSupportProj S)).mulVec ψ := by rw [← h1]
            _ = st.ε₂ • φ := by rw [← Matrix.mulVec_mulVec, hψZ]
      have hZ_r0 : pauliZ r₀ r₀ = if st.swapped then st.ε₁ * s_c else st.ε₁ := by
        have hNeg : (-1 : ℂ) ≠ 1 := by norm_num
        dsimp only [r₀]; cases st.swapped
        · simp only [Bool.false_eq_true, if_false]
          rcases st.hε₁ with h1 | h1 <;> simp [inQubit, h1, hNeg, pauliZ]
        · simp only [if_true]
          rcases st.hε₁ with h1 | h1 <;> rcases hsc with hc' | hc' <;> simp [h1, hc', hNeg, pauliZ]
      refine ⟨fun r i hr_ne => ?_, hφ_supp r₀, ?_⟩
      · by_cases hi : i ∈ D
        · have h := congrFun hZ_pull (r, i)
          rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single r] at h
          · rw [Finset.sum_eq_single i] at h
            · simp only [Matrix.kroneckerMap_apply, mediatorSupportProj, Matrix.diagonal_apply_eq, hi,
                if_true, mul_one, Pi.smul_apply, smul_eq_mul, ← hZ_r0] at h
              have hDiff : pauliZ r r - pauliZ r₀ r₀ ≠ 0 := by
                rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases r₀ with h0 | h0 <;> rw [h0] at hr_ne ⊢
                · exact absurd rfl hr_ne
                · norm_num [pauliZ]
                · norm_num [pauliZ]
                · exact absurd rfl hr_ne
              have h0 : (pauliZ r r - pauliZ r₀ r₀) * φ (r, i) = 0 := by linear_combination h
              exact (mul_eq_zero.mp h0).resolve_left hDiff
            · intro j _ hji; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hji)]
            · simp
          · intro q _ hqr; exact Finset.sum_eq_zero (fun j _ => by
              rcases qubit_cases q with rfl | rfl <;> rcases qubit_cases r with rfl | rfl <;>
                simp [Matrix.kroneckerMap_apply, pauliZ] at hqr ⊢)
          · simp
        · exact hφ_supp r i hi
      · ext i; have h := congrFun hH_pull (r₀, i)
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single r₀] at h
        · simpa only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.mulVec, dotProduct,
            Pi.smul_apply, smul_eq_mul] using h
        · intro q _ hqr; exact Finset.sum_eq_zero (fun j _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
        · simp
    let u₁ : M → ℂ := fun m => ((Kof 0)ᴴ.mulVec ψa) (r₀, m)
    let v₁ : M → ℂ := fun m => ((Kof 0)ᴴ.mulVec ψb) (r₀, m)
    let u₂ : M → ℂ := fun m => ((Kof 1)ᴴ.mulVec ψa) (r₀, m)
    let v₂ : M → ℂ := fun m => ((Kof 1)ᴴ.mulVec ψb) (r₀, m)
    obtain ⟨hu1_r, hu1_supp, hu1_eig⟩ := hPullVec 0 ψa hψa_Q hψa_Z hψa_H
    obtain ⟨hv1_r, hv1_supp, hv1_eig⟩ := hPullVec 0 ψb hψb_Q hψb_Z hψb_H
    obtain ⟨hu2_r, hu2_supp, hu2_eig⟩ := hPullVec 1 ψa hψa_Q hψa_Z hψa_H
    obtain ⟨hv2_r, hv2_supp, hv2_eig⟩ := hPullVec 1 ψb hψb_Q hψb_Z hψb_H
    -- Norm and orthogonality preservation under unitary `K_kᴴ`:
    have hUnitaryInner (K : Gate) (hKL_K : Kᴴ * K = 1) (ψ₁ ψ₂ : Qubit × M → ℂ) :
        ∑ p : Qubit × M, star ((Kᴴ.mulVec ψ₁) p) * (Kᴴ.mulVec ψ₂) p =
        ∑ p : Qubit × M, star (ψ₁ p) * ψ₂ p := by
      have hKR_K : K * Kᴴ = 1 := mul_eq_one_comm.mp hKL_K
      calc ∑ p : Qubit × M, star ((Kᴴ.mulVec ψ₁) p) * (Kᴴ.mulVec ψ₂) p
          = ∑ p : Qubit × M, ∑ q : Qubit × M, ∑ r : Qubit × M,
              star (ψ₁ q) * K q p * star (K r p) * ψ₂ r := by
              apply Finset.sum_congr rfl; intro p _
              simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Matrix.conjTranspose_apply, star_star]
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro q _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
        _ = ∑ q : Qubit × M, ∑ r : Qubit × M, ∑ p : Qubit × M,
              star (ψ₁ q) * K q p * star (K r p) * ψ₂ r := by
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro q _; rw [Finset.sum_comm]
        _ = ∑ q : Qubit × M, star (ψ₁ q) * ((K * Kᴴ).mulVec ψ₂) q := by
              apply Finset.sum_congr rfl; intro q _
              simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
              rw [Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
        _ = ∑ q : Qubit × M, star (ψ₁ q) * ψ₂ q := by rw [hKR_K, Matrix.one_mulVec]
    have hPairNormOrth (k : Qubit) :
        let u := fun m => ((Kof k)ᴴ.mulVec ψa) (r₀, m)
        let v := fun m => ((Kof k)ᴴ.mulVec ψb) (r₀, m)
        (∑ m ∈ D, Complex.normSq (u m) = 1) ∧ (∑ m ∈ D, Complex.normSq (v m) = 1) ∧
        (∑ m ∈ D, star (u m) * v m = 0) := by
      dsimp only
      have hR_a : ∀ r m, r ≠ r₀ → ((Kof k)ᴴ.mulVec ψa) (r, m) = 0 := (hPullVec k ψa hψa_Q hψa_Z hψa_H).1
      have hS_a : ∀ m, m ∉ D → ((Kof k)ᴴ.mulVec ψa) (r₀, m) = 0 := (hPullVec k ψa hψa_Q hψa_Z hψa_H).2.1
      have hR_b : ∀ r m, r ≠ r₀ → ((Kof k)ᴴ.mulVec ψb) (r, m) = 0 := (hPullVec k ψb hψb_Q hψb_Z hψb_H).1
      have hS_b : ∀ m, m ∉ D → ((Kof k)ᴴ.mulVec ψb) (r₀, m) = 0 := (hPullVec k ψb hψb_Q hψb_Z hψb_H).2.1
      have hIn (ψ₁ ψ₂ : Qubit × M → ℂ) (hR1 : ∀ r m, r ≠ r₀ → ((Kof k)ᴴ.mulVec ψ₁) (r, m) = 0)
          (hS1 : ∀ m, m ∉ D → ((Kof k)ᴴ.mulVec ψ₁) (r₀, m) = 0) :
          ∑ m ∈ D, star (((Kof k)ᴴ.mulVec ψ₁) (r₀, m)) * ((Kof k)ᴴ.mulVec ψ₂) (r₀, m) =
          ∑ p : Qubit × M, star (ψ₁ p) * ψ₂ p := by
        rw [← hUnitaryInner (Kof k) (hKL k) ψ₁ ψ₂, Fintype.sum_prod_type, Finset.sum_eq_single r₀]
        · rw [Finset.sum_subset (Finset.subset_univ D)]
          intro m _ hm; rw [hS1 m hm, star_zero, zero_mul]
        · intro r _ hr; exact Finset.sum_eq_zero (fun m _ => by rw [hR1 r m hr, star_zero, zero_mul])
        · simp
      have hNa : ∑ m ∈ D, Complex.normSq (((Kof k)ᴴ.mulVec ψa) (r₀, m)) = 1 := by
        have h := hIn ψa ψa hR_a hS_a
        have hL : ∑ m ∈ D, star (((Kof k)ᴴ.mulVec ψa) (r₀, m)) * ((Kof k)ᴴ.mulVec ψa) (r₀, m) =
            ((∑ m ∈ D, Complex.normSq (((Kof k)ᴴ.mulVec ψa) (r₀, m)) : ℝ) : ℂ) := by
          push_cast; apply Finset.sum_congr rfl; intro m _; rw [Complex.star_def, mul_comm, Complex.mul_conj]
        have hR : ∑ p : Qubit × M, star (ψa p) * ψa p = ((∑ p : Qubit × M, Complex.normSq (ψa p) : ℝ) : ℂ) := by
          push_cast; apply Finset.sum_congr rfl; intro p _; rw [Complex.star_def, mul_comm, Complex.mul_conj]
        rw [hL, hR, hψa_norm] at h; exact_mod_cast h
      have hNb : ∑ m ∈ D, Complex.normSq (((Kof k)ᴴ.mulVec ψb) (r₀, m)) = 1 := by
        have h := hIn ψb ψb hR_b hS_b
        have hL : ∑ m ∈ D, star (((Kof k)ᴴ.mulVec ψb) (r₀, m)) * ((Kof k)ᴴ.mulVec ψb) (r₀, m) =
            ((∑ m ∈ D, Complex.normSq (((Kof k)ᴴ.mulVec ψb) (r₀, m)) : ℝ) : ℂ) := by
          push_cast; apply Finset.sum_congr rfl; intro m _; rw [Complex.star_def, mul_comm, Complex.mul_conj]
        have hR : ∑ p : Qubit × M, star (ψb p) * ψb p = ((∑ p : Qubit × M, Complex.normSq (ψb p) : ℝ) : ℂ) := by
          push_cast; apply Finset.sum_congr rfl; intro p _; rw [Complex.star_def, mul_comm, Complex.mul_conj]
        rw [hL, hR, hψb_norm] at h; exact_mod_cast h
      exact ⟨hNa, hNb, (hIn ψa ψb hR_a hS_a).trans hψab_orth⟩
    obtain ⟨hu1_n, hv1_n, huv1⟩ := hPairNormOrth 0
    obtain ⟨hu2_n, hv2_n, huv2⟩ := hPairNormOrth 1
    -- Collapse `r'` in `hAnnEq` to `r' = r₀`!
    let w₁ : M → ℂ := fun m => ((st.K₁ᴴ * aᴴ).mulVec (fun p => if p.1 = 1 then ξ₂ p.2 else 0)) (r₀, m)
    let w₂ : M → ℂ := fun m => ((st.K₂ᴴ * aᴴ).mulVec (fun p => if p.1 = 1 then ξ₂ p.2 else 0)) (r₀, m)
    have hAnnR0 (m : M) (hm : m ∈ D) :
        sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₁ * st.U_Bᴴ) 0 0 * (sc₂ * star (u₁ m) * v₁ m) +
        sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₁ * st.U_Bᴴ) 1 0 * (star (u₁ m) * w₁ m) +
        (sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₂ * st.U_Bᴴ) 0 0 * (sc₂ * star (u₂ m) * v₂ m) +
         sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₂ * st.U_Bᴴ) 1 0 * (star (u₂ m) * w₂ m)) = 0 := by
      have h := hAnnEq m hm
      rw [Finset.sum_eq_single r₀, Finset.sum_eq_single r₀] at h
      · exact h
      · intro r' _ hr'; have h0 : (st.K₂ᴴ.mulVec ψa) (r', m) = 0 := hu2_r r' m hr'; simp [h0]
      · simp
      · intro r' _ hr'; have h0 : (st.K₁ᴴ.mulVec ψa) (r', m) = 0 := hu1_r r' m hr'; simp [h0]
      · simp
    -- NOW SPLIT ON `st.hMode` (Branch 1 `K₁ = K₂` vs Branch 2 `U_B` permutes `{P₁, P₂}`)!
    have hDec := r3_g16_tiltedB_slice_decomp ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG sp
    dsimp only at hDec
    rcases st.hMode with hKeq | hPerm
    · -- **BRANCH 1 (`st.K₁ = st.K₂`):** `U_B * (P₁ + P₂) * U_Bᴴ = 1`, so `sliceA` sums to `(1/2) • 1`!
      have hSumUB : st.U_B * sp.P₁ * st.U_Bᴴ + st.U_B * sp.P₂ * st.U_Bᴴ = 1 := by
        rw [← Matrix.add_mul, ← Matrix.mul_add, sp.hP_sum, Matrix.mul_one, mul_eq_one_comm.mp st.hUB_L]
      have hRedA : reducedA_r3 ctx.ω.matrix = (1 / 2 : ℂ) • (1 : QMat) :=
        (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG).2.1
      have hSlSum (p q : Qubit) :
          sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₁ * st.U_Bᴴ) p q +
          sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₂ * st.U_Bᴴ) p q =
          if p = q then (1 / 2 : ℂ) else 0 := by
        have h1 : sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₁ * st.U_Bᴴ) +
            sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₂ * st.U_Bᴴ) = (1 / 2 : ℂ) • (1 : QMat) := by
          have hAdd : sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₁ * st.U_Bᴴ) +
              sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₂ * st.U_Bᴴ) =
              sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₁ * st.U_Bᴴ + st.U_B * sp.P₂ * st.U_Bᴴ) := by
            ext i j; simp only [Matrix.add_apply, sliceA_r3, mul_add, Finset.sum_add_distrib]
          rw [hAdd, hSumUB, ← reducedA_r3_eq_sliceA_one, hRedA]
        have h2 := congrFun (congrFun h1 p) q
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h2
        rw [h2]; split_ifs <;> ring
      have hDisjUV : ∀ m ∈ D, u₁ m = 0 ∨ v₁ m = 0 := by
        intro m hm
        have h := hAnnR0 m hm
        have huEq : u₂ m = u₁ m := by dsimp only [u₁, u₂, Kof]; rw [hKeq]; simp
        have hvEq : v₂ m = v₁ m := by dsimp only [v₁, v₂, Kof]; rw [hKeq]; simp
        have hwEq : w₂ m = w₁ m := by simp [w₁, w₂, hKeq]
        rw [huEq, hvEq, hwEq] at h
        have hComb : (sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₁ * st.U_Bᴴ) 0 0 +
            sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₂ * st.U_Bᴴ) 0 0) * (sc₂ * star (u₁ m) * v₁ m) +
            (sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₁ * st.U_Bᴴ) 1 0 +
            sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₂ * st.U_Bᴴ) 1 0) * (star (u₁ m) * w₁ m) = 0 := by
          linear_combination h
        rw [hSlSum 0 0, if_pos rfl, hSlSum 1 0, if_neg (by decide), zero_mul, add_zero] at hComb
        have hProd0 : star (u₁ m) * v₁ m = 0 := by
          have h1 : ((1 / 2 : ℂ) * sc₂) * (star (u₁ m) * v₁ m) = 0 := by linear_combination hComb
          exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) hsc₂_ne)
        rcases mul_eq_zero.mp hProd0 with hu0 | hv0
        · exact Or.inl (star_eq_zero.mp hu0)
        · exact Or.inr hv0
      -- `|supp u₁| ≥ 3` and `|supp v₁| ≥ 3`, disjoint inside `D` (`|D| = 4`): `3 + 3 ≤ 4` contradiction!
      have hu1_ne : ∃ m ∈ D, u₁ m ≠ 0 := by
        by_contra hAll; push_neg at hAll
        have h0 : ∑ m ∈ D, Complex.normSq (u₁ m) = 0 := Finset.sum_eq_zero (fun m hm => by rw [hAll m hm, map_zero])
        linarith [show ∑ m ∈ D, Complex.normSq (u₁ m) = 1 from hu1_n]
      have hv1_ne : ∃ m ∈ D, v₁ m ≠ 0 := by
        by_contra hAll; push_neg at hAll
        have h0 : ∑ m ∈ D, Complex.normSq (v₁ m) = 0 := Finset.sum_eq_zero (fun m hm => by rw [hAll m hm, map_zero])
        linarith [show ∑ m ∈ D, Complex.normSq (v₁ m) = 1 from hv1_n]
      have hEigD (x : M → ℂ) (hx_eig : Kc.mulVec x = (s_eig : ℂ) • x) :
          ∀ i ∈ D, (∑ j ∈ D, Kc i j * x j) = (s_eig : ℂ) * x i := by
        intro i _; have h := congrFun hx_eig i
        rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ D)] at h
        · simpa only [Pi.smul_apply, smul_eq_mul] using h
        · intro j _ hj; simp [Kc, Hnorm, hj]
      have hsC : (s_eig : ℂ) = 1 ∨ (s_eig : ℂ) = -1 := by rcases hs_eig with h | h <;> rw [h] <;> simp
      have hCardU := r3_g16_comp_eigenvector_support_ge_three H hH hDiag c hc4 κ₀ hκ₀_ne hKc_sq u₁ hu1_ne (s_eig : ℂ) hsC (hEigD u₁ hu1_eig)
      have hCardV := r3_g16_comp_eigenvector_support_ge_three H hH hDiag c hc4 κ₀ hκ₀_ne hKc_sq v₁ hv1_ne (s_eig : ℂ) hsC (hEigD v₁ hv1_eig)
      have hDisjSupp : Disjoint (D.filter (fun i => u₁ i ≠ 0)) (D.filter (fun i => v₁ i ≠ 0)) := by
        rw [Finset.disjoint_left]; intro i hiu hiv
        rw [Finset.mem_filter] at hiu hiv
        rcases hDisjUV i hiu.1 with h0 | h0
        · exact hiu.2 h0
        · exact hiv.2 h0
      have hCardLe : (D.filter (fun i => u₁ i ≠ 0) ∪ D.filter (fun i => v₁ i ≠ 0)).card ≤ D.card :=
        Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      rw [Finset.card_union_of_disjoint hDisjSupp, hc4] at hCardLe
      dsimp only [D] at hCardLe; omega
    · -- **BRANCH 2 (`U_B` permutes `{P₁, P₂}`):**
      have hVanishW_contra (hNoW : ∀ m ∈ D,
          sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₁ * st.U_Bᴴ) 1 0 * (star (u₁ m) * w₁ m) +
          sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₂ * st.U_Bᴴ) 1 0 * (star (u₂ m) * w₂ m) = 0) : False := by
        have hPure (m : M) (hm : m ∈ D) :
            sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₁ * st.U_Bᴴ) 0 0 * (star (u₁ m) * v₁ m) +
            sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₂ * st.U_Bᴴ) 0 0 * (star (u₂ m) * v₂ m) = 0 := by
          have h := hAnnR0 m hm
          have hW0 := hNoW m hm
          have hSc : sc₂ * (sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₁ * st.U_Bᴴ) 0 0 * (star (u₁ m) * v₁ m) +
              sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₂ * st.U_Bᴴ) 0 0 * (star (u₂ m) * v₂ m)) = 0 := by
            linear_combination h - hW0
          exact (mul_eq_zero.mp hSc).resolve_left hsc₂_ne
        have hPos2 : 0 < sp.μ₂ / 2 := by linarith [sp.hμ₂_pos]
        have hLt : sp.μ₂ / 2 < sp.μ₁ / 2 := by linarith [sp.hμ_lt]
        have hStarR (r : ℝ) : star (r : ℂ) = (r : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
        rcases hPerm with ⟨hU1, hU2⟩ | ⟨hU1, hU2⟩
        · apply r3_g16_two_pair_zero_diag_contra H hH hDiag c hc4 κ₀ hκ₀_ne hKc_sq s_eig hs_eig
            hPos2 hLt u₁ v₁ u₂ v₂ hu1_supp hv1_supp hu2_supp hv2_supp hu1_n hv1_n huv1 hu2_n hv2_n huv2
            hu1_eig hv1_eig hu2_eig hv2_eig
          intro m hm
          have h := congrArg star (hPure m hm)
          rw [hU1, hU2, hDec.2.2.2.1, hDec.2.2.2.2.2.1] at h
          simp only [star_add, star_mul', star_star, star_zero, hStarR] at h
          linear_combination h
        · apply r3_g16_two_pair_zero_diag_contra H hH hDiag c hc4 κ₀ hκ₀_ne hKc_sq s_eig hs_eig
            hPos2 hLt u₂ v₂ u₁ v₁ hu2_supp hv2_supp hu1_supp hv1_supp hu2_n hv2_n huv2 hu1_n hv1_n huv1
            hu2_eig hv2_eig hu1_eig hv1_eig
          intro m hm
          have h := congrArg star (hPure m hm)
          rw [hU1, hU2, hDec.2.2.2.1, hDec.2.2.2.2.2.1] at h
          simp only [star_add, star_mul', star_star, star_zero, hStarR] at h
          linear_combination h
      by_cases hcb : cb ≠ 1
      · -- `cb ≠ 1`: `ξ₂ = (1 - P₁) e₂` has `P₁ ξ₂ = 0`, so `w₁ m = w₂ m = 0`!
        apply hVanishW_contra; intro m hm
        have hP1_ξ₂ : P₁.mulVec ξ₂ = 0 := by
          simp only [ξ₂, if_neg hcb, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hP1_sq, sub_self, Matrix.zero_mulVec]
        have hw0 (K : Gate) (hKL_K : Kᴴ * K = 1) (hKMove_K : K * Qproj D * Kᴴ = Qproj S) :
            ((Kᴴ * aᴴ).mulVec (fun p => if p.1 = 1 then ξ₂ p.2 else 0)) (r₀, m) = 0 := by
          have h1 : Qproj D * Kᴴ = Kᴴ * Qproj S := by
            calc Qproj D * Kᴴ = Kᴴ * (K * Qproj D * Kᴴ) := by simp only [← Matrix.mul_assoc, hKL_K, Matrix.one_mul]
              _ = Kᴴ * Qproj S := by rw [hKMove_K]
          have h2 : ((Qproj D * (Kᴴ * aᴴ)).mulVec (fun p => if p.1 = 1 then ξ₂ p.2 else 0)) (r₀, m) =
              ((Kᴴ * aᴴ).mulVec (fun p => if p.1 = 1 then ξ₂ p.2 else 0)) (r₀, m) := by
            rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single r₀]
            · rw [Finset.sum_eq_single m]
              · simp [mediatorSupportProj, hm, Matrix.kroneckerMap_apply]
              · intro j _ hjm; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hjm)]
              · simp
            · intro q _ hqr; exact Finset.sum_eq_zero (fun j _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
            · simp
          rw [← h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hQS_aH 1 ξ₂]
          simp only [show (1 : Qubit) ≠ 0 by decide, if_false, hP1_ξ₂, Pi.zero_apply, ite_self]
          change (Kᴴ.mulVec (aᴴ.mulVec 0)) (r₀, m) = 0; simp
        dsimp only [w₁, w₂]; rw [hw0 st.K₁ st.hK₁_L st.hK₁_move, hw0 st.K₂ st.hK₂_L st.hK₂_move]; simp
      · push_neg at hcb
        by_cases hY0 : sliceA_r3 ctx.ω.matrix sp.P₁ 1 0 = 0
        · apply hVanishW_contra; intro m _
          rcases hPerm with ⟨hU1, hU2⟩ | ⟨hU1, hU2⟩ <;>
            simp [hU1, hU2, hDec.2.2.2.2.2.2.2.2, hY0]
        · cases hSw : st.swapped
          · -- **`swapped = false`, `cb = 1`, `Y₁ 1 0 ≠ 0`:** use `tiltedWordState_swappedFalse_rel_comm` + `r3_g16_rank1_vplus_vminus_bound`!
            obtain ⟨_, ⟨a₀, b₀, hRel⟩⟩ := tiltedWordState_swappedFalse_rel_comm ctx H hH hDiag hNe hKern hSlice hr
              c hc r0 hr0 g hg hG κ₀ hκ₀_sq sp hS12_ne hS12_00 hS12_11 hY0 W hW S st hSw
            dsimp only at hRel
            let blk (k r : Qubit) : CMatrix M M := fun i j =>
              if i ∈ S ∧ j ∈ D then (if k = 0 then st.K₁ else st.K₂) (r, i) (inQubit st.ε₁ r, j) else 0
            -- Note `r₀ = inQubit st.ε₁ 0`!
            have hr0_eq : r₀ = inQubit st.ε₁ 0 := by simp [r₀, hSw]
            -- On `V_{±s_eig}`, `(blk 0 0)ᴴ * blk 1 0 = (a₀ ± s_eig * b₀) • P_D`, unit modulus!
            let ζp : ℂ := a₀ + (s_eig : ℂ) * b₀
            let ζm : ℂ := a₀ - (s_eig : ℂ) * b₀
            -- Express `u_k, v_k, w_k` via `blk k 0`!
            have hBlk_K (k : Qubit) (x : M → ℂ) (hx_S : ∀ i, i ∉ S → x i = 0) (m : M) (hm : m ∈ D) :
                ((Kof k)ᴴ.mulVec (fun p => if p.1 = 0 then x p.2 else 0)) (r₀, m) = ((blk k 0)ᴴ.mulVec x) m := by
              rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit),
                Matrix.mulVec, dotProduct]
              · apply Finset.sum_congr rfl; intro i _
                by_cases hi : i ∈ S
                · simp [blk, Kof, Matrix.conjTranspose_apply, hi, hm, hr0_eq]
                · simp [hx_S i hi]
              · intro q _ hq0; exact Finset.sum_eq_zero (fun i _ => by simp [hq0])
              · simp
            -- Wait: `K_k` maps `|r₀⟩ ⊗ D` onto `|0⟩ ⊗ S` (via `blk k 0`) and `|1-r₀⟩ ⊗ D` onto `|1⟩ ⊗ S`!
            have hK_off_r0 (k : Qubit) (i : M) (m : M) (hm : m ∈ D) : (Kof k) (1, i) (r₀, m) = 0 := by
              have hZ := st.hZ_conj; rw [hSw] at hZ; simp only [Bool.false_eq_true, if_false] at hZ
              apply swappedFalse_K_entry_zero (Kof k) (hKL k) (hKMove k) st.ε₁ st.hε₁
                (by rcases qubit_cases k with rfl | rfl; exact hZ.1; exact hZ.2) 1 r₀ _ i m hm
              rw [hr0_eq]; intro hEq; have h01 := (inQubit_ne_iff st.ε₁ 0 1).mp hEq; exact absurd h01 (by decide)
            have hBlk0_unit (k : Qubit) : (blk k 0)ᴴ * blk k 0 = mediatorSupportProj D ∧
                blk k 0 * (blk k 0)ᴴ = mediatorSupportProj S := by
              have hZ := st.hZ_conj; rw [hSw] at hZ; simp only [Bool.false_eq_true, if_false] at hZ
              have hL : (blk k 0)ᴴ * blk k 0 = mediatorSupportProj D := by
                ext i j
                by_cases hi : i ∈ D
                · by_cases hj : j ∈ D
                  · have h := congrFun (congrFun (hKL k) (r₀, i)) (r₀, j)
                    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)] at h
                    · simp only [Matrix.one_apply, Prod.mk.injEq, true_and] at h
                      rw [Matrix.mul_apply, mediatorSupportProj, Matrix.diagonal_apply]
                      have hEq : ∑ m : M, (blk k 0)ᴴ i m * blk k 0 m j =
                          ∑ m : M, (Kof k)ᴴ (r₀, i) (0, m) * Kof k (0, m) (r₀, j) := by
                        apply Finset.sum_congr rfl; intro m _
                        by_cases hm : m ∈ S
                        · simp [blk, Kof, Matrix.conjTranspose_apply, hm, hi, hj, hr0_eq]
                        · have hSupp0 : Kof k (0, m) (r₀, j) = 0 := by
                            have hInterP : Kof k * Qproj D = Qproj S * Kof k := by
                              calc Kof k * Qproj D = (Kof k * Qproj D * (Kof k)ᴴ) * Kof k := by simp only [Matrix.mul_assoc, hKL k, Matrix.mul_one]
                                _ = Qproj S * Kof k := by rw [hKMove k]
                            have h' := congrFun (congrFun hInterP (0, m)) (r₀, j)
                            have h1 : (Kof k * Qproj D) (0, m) (r₀, j) = Kof k (0, m) (r₀, j) := by
                              rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r₀]
                              · rw [Finset.sum_eq_single j]
                                · simp [mediatorSupportProj, hj, Matrix.kroneckerMap_apply]
                                · intro t _ htj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ htj]
                                · simp
                              · intro q _ hqr; exact Finset.sum_eq_zero (fun t _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqr])
                              · simp
                            have h2 : (Qproj S * Kof k) (0, m) (r₀, j) = 0 := by
                              rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)]
                              · rw [Finset.sum_eq_single m]
                                · simp [mediatorSupportProj, hm, Matrix.kroneckerMap_apply]
                                · intro t _ htm; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm htm)]
                                · simp
                              · intro q _ hq0; exact Finset.sum_eq_zero (fun t _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hq0)])
                              · simp
                            rw [h1, h2] at h'; exact h'
                          simp [blk, Matrix.conjTranspose_apply, hm, hSupp0]
                      rw [hEq, h]; by_cases hij : i = j
                      · subst hij; simp [hi]
                      · simp [hij]
                    · intro q _ hq0; apply Finset.sum_eq_zero; intro m _
                      rcases qubit_cases q with rfl | rfl
                      · exact absurd rfl hq0
                      · rw [hK_off_r0 k m j hj, mul_zero]
                    · simp
                  · rw [mediatorSupportProj, Matrix.diagonal_apply, if_neg (fun (heq : i = j) => hj (heq ▸ hi)), Matrix.mul_apply]
                    exact Finset.sum_eq_zero (fun m _ => by simp [blk, hj])
                · rw [mediatorSupportProj, Matrix.diagonal_apply]
                  by_cases hij : i = j
                  · subst hij; rw [if_pos rfl, if_neg hi, Matrix.mul_apply]
                    exact Finset.sum_eq_zero (fun m _ => by simp [blk, Matrix.conjTranspose_apply, hi])
                  · rw [if_neg hij, Matrix.mul_apply]
                    exact Finset.sum_eq_zero (fun m _ => by simp [blk, Matrix.conjTranspose_apply, hi])
              have hR : blk k 0 * (blk k 0)ᴴ = mediatorSupportProj S := by
                have hKR_k : Kof k * (Kof k)ᴴ = 1 := mul_eq_one_comm.mp (hKL k)
                ext i j
                by_cases hi : i ∈ S
                · by_cases hj : j ∈ S
                  · have h := congrFun (congrFun hKR_k (0, i)) (0, j)
                    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r₀] at h
                    · simp only [Matrix.one_apply, Prod.mk.injEq, true_and] at h
                      rw [Matrix.mul_apply, mediatorSupportProj, Matrix.diagonal_apply]
                      have hEq : ∑ m : M, blk k 0 i m * (blk k 0)ᴴ m j =
                          ∑ m : M, Kof k (0, i) (r₀, m) * (Kof k)ᴴ (r₀, m) (0, j) := by
                        apply Finset.sum_congr rfl; intro m _
                        by_cases hm : m ∈ D
                        · simp [blk, Kof, Matrix.conjTranspose_apply, hi, hj, hm, hr0_eq]
                        · have hSupp0 : Kof k (0, i) (r₀, m) = 0 := by
                            have hInterP : Kof k * Qproj D = Qproj S * Kof k := by
                              calc Kof k * Qproj D = (Kof k * Qproj D * (Kof k)ᴴ) * Kof k := by simp only [Matrix.mul_assoc, hKL k, Matrix.mul_one]
                                _ = Qproj S * Kof k := by rw [hKMove k]
                            have h' := congrFun (congrFun hInterP (0, i)) (r₀, m)
                            have h1 : (Kof k * Qproj D) (0, i) (r₀, m) = 0 := by
                              rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r₀]
                              · rw [Finset.sum_eq_single m]
                                · simp [mediatorSupportProj, hm, Matrix.kroneckerMap_apply]
                                · intro t _ htm; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ htm]
                                · simp
                              · intro q _ hqr; exact Finset.sum_eq_zero (fun t _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqr])
                              · simp
                            have h2 : (Qproj S * Kof k) (0, i) (r₀, m) = Kof k (0, i) (r₀, m) := by
                              rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)]
                              · rw [Finset.sum_eq_single i]
                                · simp [mediatorSupportProj, hi, Matrix.kroneckerMap_apply]
                                · intro t _ hti; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hti)]
                                · simp
                              · intro q _ hq0; exact Finset.sum_eq_zero (fun t _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hq0)])
                              · simp
                            rw [h1, h2] at h'; exact h'.symm
                          simp [blk, Matrix.conjTranspose_apply, hm, hSupp0]
                      rw [hEq, h]; by_cases hij : i = j
                      · subst hij; simp [hi]
                      · simp [hij]
                    · intro q _ hqr; apply Finset.sum_eq_zero; intro m _
                      by_cases hm : m ∈ D
                      · rw [swappedFalse_K_entry_zero (Kof k) (hKL k) (hKMove k) st.ε₁ st.hε₁
                          (by rcases qubit_cases k with rfl | rfl; exact hZ.1; exact hZ.2) 0 q (hr0_eq ▸ hqr) i m hm, zero_mul]
                      · have hInterP : Kof k * Qproj D = Qproj S * Kof k := by
                          calc Kof k * Qproj D = (Kof k * Qproj D * (Kof k)ᴴ) * Kof k := by simp only [Matrix.mul_assoc, hKL k, Matrix.mul_one]
                            _ = Qproj S * Kof k := by rw [hKMove k]
                        have h' := congrFun (congrFun hInterP (0, i)) (q, m)
                        have h1 : (Kof k * Qproj D) (0, i) (q, m) = 0 := by
                          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
                          · rw [Finset.sum_eq_single m]
                            · simp [mediatorSupportProj, hm, Matrix.kroneckerMap_apply]
                            · intro t _ htm; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ htm]
                            · simp
                          · intro p _ hpq; exact Finset.sum_eq_zero (fun t _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hpq])
                          · simp
                        have h2 : (Qproj S * Kof k) (0, i) (q, m) = Kof k (0, i) (q, m) := by
                          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)]
                          · rw [Finset.sum_eq_single i]
                            · simp [mediatorSupportProj, hi, Matrix.kroneckerMap_apply]
                            · intro t _ hti; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hti)]
                            · simp
                          · intro p _ hp0; exact Finset.sum_eq_zero (fun t _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hp0)])
                          · simp
                        rw [h1, h2] at h'; rw [h'.symm, zero_mul]
                    · simp
                  · rw [mediatorSupportProj, Matrix.diagonal_apply, if_neg (fun (heq : i = j) => hj (heq ▸ hi)), Matrix.mul_apply]
                    exact Finset.sum_eq_zero (fun m _ => by simp [blk, Matrix.conjTranspose_apply, hj])
                · rw [mediatorSupportProj, Matrix.diagonal_apply]
                  by_cases hij : i = j
                  · subst hij; rw [if_pos rfl, if_neg hi, Matrix.mul_apply]
                    exact Finset.sum_eq_zero (fun m _ => by simp [blk, hi])
                  · rw [if_neg hij, Matrix.mul_apply]
                    exact Finset.sum_eq_zero (fun m _ => by simp [blk, hi])
              exact ⟨hL, hR⟩
            -- From `hRel : (blk 0 0)ᴴ * blk 1 0 = a₀ • P_D + b₀ • Kc`, derive `blk 1 0ᴴ = (star a₀ • P_D + star b₀ • Kc) * blk 0 0ᴴ`!
            have hBlk1_eq : (blk 1 0)ᴴ = (star a₀ • mediatorSupportProj D + star b₀ • Kc) * (blk 0 0)ᴴ := by
              have hAdj : (blk 1 0)ᴴ * blk 0 0 = star a₀ • mediatorSupportProj D + star b₀ • Kc := by
                have hPD_h : (mediatorSupportProj D)ᴴ = mediatorSupportProj D := by
                  ext i j; simp only [Matrix.conjTranspose_apply, mediatorSupportProj, Matrix.diagonal_apply]
                  by_cases hij : i = j
                  · subst hij; by_cases hi : i ∈ D <;> simp [hi]
                  · simp [hij, Ne.symm hij]
                have hKc_h : Kcᴴ = Kc := (Hnorm_isHermitian H hH κ₀ D).eq
                have hRel' : (blk 0 0)ᴴ * blk 1 0 = a₀ • mediatorSupportProj D + b₀ • Kc := hRel
                have h := congrArg Matrix.conjTranspose hRel'
                simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_add,
                  Matrix.conjTranspose_smul, hPD_h, hKc_h] at h
                exact h
              have hSuppL : (blk 1 0)ᴴ * mediatorSupportProj S = (blk 1 0)ᴴ := by
                ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single j]
                · by_cases hj : j ∈ S <;> simp [blk, Matrix.conjTranspose_apply, mediatorSupportProj, hj]
                · intro m _ hmj; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hmj]
                · simp
              calc (blk 1 0)ᴴ = (blk 1 0)ᴴ * mediatorSupportProj S := hSuppL.symm
                _ = (blk 1 0)ᴴ * (blk 0 0 * (blk 0 0)ᴴ) := by rw [(hBlk0_unit 0).2]
                _ = ((blk 1 0)ᴴ * blk 0 0) * (blk 0 0)ᴴ := by simp only [Matrix.mul_assoc]
                _ = (star a₀ • mediatorSupportProj D + star b₀ • Kc) * (blk 0 0)ᴴ := by rw [hAdj]
            -- Unit modulus of `ζp` and `ζm`:
            have hζ_unit : ζp * star ζp = 1 ∧ ζm * star ζm = 1 := by
              have hU : (a₀ • mediatorSupportProj D + b₀ • Kc) * (star a₀ • mediatorSupportProj D + star b₀ • Kc) =
                  mediatorSupportProj D := by
                have hPD_h : (mediatorSupportProj D)ᴴ = mediatorSupportProj D := by
                  ext i j; simp only [Matrix.conjTranspose_apply, mediatorSupportProj, Matrix.diagonal_apply]
                  by_cases hij : i = j
                  · subst hij; by_cases hi : i ∈ D <;> simp [hi]
                  · simp [hij, Ne.symm hij]
                have hKc_h : Kcᴴ = Kc := (Hnorm_isHermitian H hH κ₀ D).eq
                have hRel' : (blk 0 0)ᴴ * blk 1 0 = a₀ • mediatorSupportProj D + b₀ • Kc := hRel
                have hAdj : ((blk 0 0)ᴴ * blk 1 0)ᴴ = star a₀ • mediatorSupportProj D + star b₀ • Kc := by
                  rw [hRel', Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hPD_h, hKc_h]
                rw [← hRel', ← hAdj]
                have hSuppL : (blk 0 0)ᴴ * mediatorSupportProj S = (blk 0 0)ᴴ := by
                  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single j]
                  · by_cases hj : j ∈ S <;> simp [blk, Matrix.conjTranspose_apply, mediatorSupportProj, hj]
                  · intro m _ hmj; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hmj]
                  · simp
                calc ((blk 0 0)ᴴ * blk 1 0) * ((blk 0 0)ᴴ * blk 1 0)ᴴ
                    = (blk 0 0)ᴴ * (blk 1 0 * (blk 1 0)ᴴ) * blk 0 0 := by
                        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
                  _ = ((blk 0 0)ᴴ * mediatorSupportProj S) * blk 0 0 := by rw [(hBlk0_unit 1).2]
                  _ = mediatorSupportProj D := by rw [hSuppL, (hBlk0_unit 0).1]
              have hKcP : Kc * mediatorSupportProj D = Kc := Hnorm_mul_proj_right H κ₀ D
              have hPKc : mediatorSupportProj D * Kc = Kc := proj_mul_Hnorm_left H κ₀ D
              have hExpand : (a₀ * star a₀ + b₀ * star b₀) • mediatorSupportProj D +
                  (a₀ * star b₀ + b₀ * star a₀) • Kc = mediatorSupportProj D := by
                conv_rhs => rw [← hU]
                simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
                  mediatorSupportProj_mul_self, hKcP, hPKc, hKc_sq]
                ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
              -- Diagonal at `r0 ∈ D`: `a₀ * star a₀ + b₀ * star b₀ = 1`!
              have hDiag1 : a₀ * star a₀ + b₀ * star b₀ = 1 := by
                have h := congrFun (congrFun hExpand r0) r0
                have hKc0 : Kc r0 r0 = 0 := Hnorm_diag_zero H hDiag κ₀ D r0
                simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mediatorSupportProj,
                  Matrix.diagonal_apply_eq, hr0, if_true, mul_one, hKc0, mul_zero, add_zero] at h
                exact h
              -- Off-diagonal on an edge in `D`: `a₀ * star b₀ + b₀ * star a₀ = 0`!
              have hEdgeD : ∃ q ∈ D, r0 ≠ q ∧ H r0 q ≠ 0 := by
                by_contra hAll; push_neg at hAll
                have hSq := congrFun (congrFun hKc_sq r0) r0
                rw [Matrix.mul_apply, mediatorSupportProj, Matrix.diagonal_apply_eq, if_pos hr0] at hSq
                have h0 : ∑ k : M, Kc r0 k * Kc k r0 = 0 := Finset.sum_eq_zero fun k _ => by
                  by_cases hk : k ∈ D
                  · by_cases hkr : r0 = k
                    · subst hkr; have hKc0 : Kc r0 r0 = 0 := Hnorm_diag_zero H hDiag κ₀ D r0; rw [hKc0, zero_mul]
                    · simp [Kc, Hnorm, hAll k hk hkr]
                  · simp [Kc, Hnorm, hk]
                rw [h0] at hSq; exact zero_ne_one hSq
              obtain ⟨q, hqD, hpq, hHpq⟩ := hEdgeD
              have hOff0 : a₀ * star b₀ + b₀ * star a₀ = 0 := by
                have h := congrFun (congrFun hExpand r0) q
                simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mediatorSupportProj,
                  Matrix.diagonal_apply_ne _ hpq, mul_zero, zero_add, Kc, Hnorm, hr0, hqD, and_self, if_true] at h
                exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (Complex.ofReal_ne_zero.mpr hκ₀_ne) hHpq)
              have hs_r : star (s_eig : ℂ) = (s_eig : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
              have hs_sq : (s_eig : ℂ) * (s_eig : ℂ) = 1 := by rcases hs_eig with h | h <;> rw [h] <;> simp
              constructor
              · simp only [ζp, star_add, star_mul', hs_r]
                linear_combination hDiag1 + (s_eig : ℂ) * hOff0 + (b₀ * star b₀) * hs_sq
              · simp only [ζm, star_sub, star_mul', hs_r]
                linear_combination hDiag1 - (s_eig : ℂ) * hOff0 + (b₀ * star b₀) * hs_sq
            -- Now show: `u₂ = star ζp • u₁`, `v₂ = star ζp • v₁`, AND `w₁` lies in `V_{-s_eig}` with `‖w₁‖² ≤ 1` and `w₂ = star ζm • w₁`!
            have hScaleEig (x : M → ℂ) (hx_S : ∀ i, i ∉ S → x i = 0) (s_val : ℂ)
                (hEig1 : Kc.mulVec (fun m => ((blk 0 0)ᴴ.mulVec x) m) = s_val • (fun m => ((blk 0 0)ᴴ.mulVec x) m)) :
                ∀ m ∈ D, ((blk 1 0)ᴴ.mulVec x) m = (star a₀ + s_val * star b₀) * ((blk 0 0)ᴴ.mulVec x) m := by
              intro m hm
              rw [hBlk1_eq, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              have hPD : (mediatorSupportProj D).mulVec ((blk 0 0)ᴴ.mulVec x) m = ((blk 0 0)ᴴ.mulVec x) m := by
                rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single m]
                · simp [mediatorSupportProj, hm]
                · intro k _ hkm; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hkm)]
                · simp
              have hK : Kc.mulVec ((blk 0 0)ᴴ.mulVec x) m = s_val * ((blk 0 0)ᴴ.mulVec x) m := by
                simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hEig1 m
              rw [hPD, hK]; ring
            have hs_r' : star (s_eig : ℂ) = (s_eig : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
            have hNorm_star_ζp : star ζp = star a₀ + (s_eig : ℂ) * star b₀ := by
              simp only [ζp, star_add, star_mul', hs_r']
            have hNorm_star_ζm : star ζm = star a₀ + (-(s_eig : ℂ)) * star b₀ := by
              simp only [ζm, star_sub, star_mul', hs_r']; ring
            have hea_S (i : M) (hi : i ∉ S) : ea i = 0 := by
              have hNotE : i ∉ ({xa, ya} : Finset M) := fun hE => hi (hSubA hE)
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hNotE
              exact hea_supp i hNotE.1 hNotE.2
            have heb_S (i : M) (hi : i ∉ S) : eb i = 0 := by
              have hNotE : i ∉ ({xb, yb} : Finset M) := fun hE => hi (hSubB hE)
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hNotE
              exact heb_supp i hNotE.1 hNotE.2
            have hu2_eq (m : M) (hm : m ∈ D) : u₂ m = star ζp * u₁ m := by
              have h1 : u₁ = fun i => ((blk 0 0)ᴴ.mulVec ea) i := by
                ext i; by_cases hi : i ∈ D
                · exact hBlk_K 0 ea hea_S i hi
                · dsimp only [u₁]; rw [hu1_supp i hi, Matrix.mulVec, dotProduct]
                  symm; exact Finset.sum_eq_zero (fun k _ => by simp [blk, Matrix.conjTranspose_apply, hi])
              have h2 : u₂ m = ((blk 1 0)ᴴ.mulVec ea) m := hBlk_K 1 ea hea_S m hm
              rw [h2, hNorm_star_ζp, hScaleEig ea hea_S (s_eig : ℂ) (by rw [← h1]; exact hu1_eig) m hm, ← congrFun h1 m]
            have hv2_eq (m : M) (hm : m ∈ D) : v₂ m = star ζp * v₁ m := by
              have h1 : v₁ = fun i => ((blk 0 0)ᴴ.mulVec eb) i := by
                ext i; by_cases hi : i ∈ D
                · exact hBlk_K 0 eb heb_S i hi
                · dsimp only [v₁]; rw [hv1_supp i hi, Matrix.mulVec, dotProduct]
                  symm; exact Finset.sum_eq_zero (fun k _ => by simp [blk, Matrix.conjTranspose_apply, hi])
              have h2 : v₂ m = ((blk 1 0)ᴴ.mulVec eb) m := hBlk_K 1 eb heb_S m hm
              rw [h2, hNorm_star_ζp, hScaleEig eb heb_S (s_eig : ℂ) (by rw [← h1]; exact hv1_eig) m hm, ← congrFun h1 m]
            -- Now analyze `w₁, w₂`: `φ_w := Qproj S * aᴴ *ᵥ (|1⟩ ⊗ e₂)` is in the `-s_c` eigenspace of `1_A ⊗ Ks`!
            let η : Qubit × M → ℂ := (Qproj S * aᴴ).mulVec (fun p => if p.1 = 1 then ξ₂ p.2 else 0)
            let η₀ : M → ℂ := fun i => η (0, i)
            have hη_supp (r : Qubit) (i : M) (hi : i ∉ S) : η (r, i) = 0 := by
              simp only [η, ← Matrix.mulVec_mulVec]
              rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single r]
              · rw [Finset.sum_eq_single i]
                · simp [mediatorSupportProj, hi, Matrix.kroneckerMap_apply]
                · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
                · simp
              · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
              · simp
            have hη_eig : ((1 : QMat) ⊗ₖ Ks).mulVec η = (-s_c) • η := by
              -- `a * (1_A ⊗ Hnorm H dec.c' S) * aᴴ = |0⟩⟨0| ⊗ P₀ - |1⟩⟨1| ⊗ P₁`!
              have hHS_tot : a * ((1 : QMat) ⊗ₖ Ks) * aᴴ =
                  s_c • ((Matrix.diagonal ![1, 0] ⊗ₖ P₀) - (Matrix.diagonal ![0, 1] ⊗ₖ P₁)) := by
                have hH_sum : Hnorm H dec.c' S = Hnorm H dec.c' ({x₁, y₁} : Finset M) + Hnorm H dec.c' ({x₂, y₂} : Finset M) := by
                  have hDisj12 : Disjoint ({x₁, y₁} : Finset M) ({x₂, y₂} : Finset M) := by
                    rw [Finset.disjoint_left]; intro z hz1 hz2
                    have h1 : z ∈ compSet H hH (compOf H hH x₁) := by rw [hE1.2.1]; exact hz1
                    have h2 : z ∈ compSet H hH (compOf H hH x₂) := by rw [hE2.2.1]; exact hz2
                    exact hNeComp ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
                  ext i j; simp only [Matrix.add_apply, Hnorm]
                  by_cases hi1 : i ∈ ({x₁, y₁} : Finset M) <;> by_cases hj1 : j ∈ ({x₁, y₁} : Finset M)
                  · have hiS : i ∈ S := Finset.mem_union_left _ hi1
                    have hjS : j ∈ S := Finset.mem_union_left _ hj1
                    have hi2 : i ∉ ({x₂, y₂} : Finset M) := Finset.disjoint_left.mp hDisj12 hi1
                    simp [hi1, hj1, hiS, hjS, hi2]
                  · by_cases hj2 : j ∈ ({x₂, y₂} : Finset M)
                    · have hHij : H i j = 0 := by
                        apply H_eq_zero_across_comp H hH
                        have h1 : compOf H hH i = compOf H hH x₁ := (Finset.mem_filter.mp (show i ∈ compSet H hH (compOf H hH x₁) by rw [hE1.2.1]; exact hi1)).2
                        have h2 : compOf H hH j = compOf H hH x₂ := (Finset.mem_filter.mp (show j ∈ compSet H hH (compOf H hH x₂) by rw [hE2.2.1]; exact hj2)).2
                        rw [h1, h2]; exact hNeComp
                      simp [hHij]
                    · have hjS : j ∉ S := fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> [exact hj1 h1; exact hj2 h2]
                      simp [hj1, hj2, hjS]
                  · by_cases hi2 : i ∈ ({x₂, y₂} : Finset M)
                    · have hHij : H i j = 0 := by
                        apply H_eq_zero_across_comp H hH
                        have h1 : compOf H hH i = compOf H hH x₂ := (Finset.mem_filter.mp (show i ∈ compSet H hH (compOf H hH x₂) by rw [hE2.2.1]; exact hi2)).2
                        have h2 : compOf H hH j = compOf H hH x₁ := (Finset.mem_filter.mp (show j ∈ compSet H hH (compOf H hH x₁) by rw [hE1.2.1]; exact hj1)).2
                        rw [h1, h2]; exact hNeComp.symm
                      simp [hHij]
                    · have hiS : i ∉ S := fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> [exact hi1 h1; exact hi2 h2]
                      simp [hi1, hi2, hiS]
                  · by_cases hi2 : i ∈ ({x₂, y₂} : Finset M) <;> by_cases hj2 : j ∈ ({x₂, y₂} : Finset M)
                    · have hiS : i ∈ S := Finset.mem_union_right _ hi2
                      have hjS : j ∈ S := Finset.mem_union_right _ hj2
                      simp [hi1, hj1, hi2, hj2, hiS, hjS]
                    · have hjS : j ∉ S := fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> [exact hj1 h1; exact hj2 h2]
                      simp [hj1, hj2, hjS]
                    · have hiS : i ∉ S := fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> [exact hi1 h1; exact hi2 h2]
                      simp [hi1, hi2, hiS]
                    · have hiS : i ∉ S := fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> [exact hi1 h1; exact hi2 h2]
                      simp [hi1, hi2, hiS]
                have hKs_eq : Ks = s_c • Hnorm H dec.c' S := by
                  have hsc_sq : s_c * s_c = 1 := by rcases hsc with h | h <;> rw [h] <;> ring
                  ext i j; simp only [Ks, Matrix.smul_apply, smul_eq_mul, Hnorm]
                  by_cases h : i ∈ S ∧ j ∈ S
                  · rw [if_pos h, if_pos h, hsc_c']; linear_combination ((κ₀ : ℂ) * H i j) * hsc_sq.symm
                  · simp [h]
                rw [hKs_eq, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, hH_sum, Matrix.kronecker_add,
                  Matrix.mul_add, Matrix.add_mul, hHE1, hHE2]
                congr 1; simp only [P₀, P₁, Matrix.kronecker_add]; abel
              have hInter : ((1 : QMat) ⊗ₖ Ks) * aᴴ = aᴴ * (a * ((1 : QMat) ⊗ₖ Ks) * aᴴ) := by
                simp only [Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul]
              rw [show η = aᴴ.mulVec (fun p => if p.1 = 1 then (P₁.mulVec ξ₂) p.2 else 0) by
                simpa only [η, show (1 : Qubit) ≠ 0 by decide, if_false] using hQS_aH 1 ξ₂]
              rw [Matrix.mulVec_mulVec, hInter, hHS_tot, Matrix.mul_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
              have hAct : ((Matrix.diagonal ![1, 0] ⊗ₖ P₀) - (Matrix.diagonal ![0, 1] ⊗ₖ P₁)).mulVec
                  (fun p : Qubit × M => if p.1 = 1 then (P₁.mulVec ξ₂) p.2 else 0) =
                  (-1 : ℂ) • (fun p : Qubit × M => if p.1 = 1 then (P₁.mulVec ξ₂) p.2 else 0) := by
                ext ⟨r, i⟩
                rw [Matrix.sub_mulVec, Pi.sub_apply]
                simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
                rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
                rw [Finset.sum_eq_single (1 : Qubit), Finset.sum_eq_single (1 : Qubit)]
                · rcases qubit_cases r with rfl | rfl
                  · simp [Matrix.kroneckerMap_apply]
                  · simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.cons_val_one,
                      Matrix.cons_val_zero, if_true, zero_mul, one_mul, Finset.sum_const_zero, zero_sub]
                    have hSq := congrFun (by rw [Matrix.mulVec_mulVec, hP1_sq] : P₁.mulVec (P₁.mulVec ξ₂) = P₁.mulVec ξ₂) i
                    simp only [Matrix.mulVec, dotProduct] at hSq
                    rw [hSq]; ring
                · intro q _ hq1; exact Finset.sum_eq_zero (fun k _ => by simp [hq1])
                · simp
                · intro q _ hq1; exact Finset.sum_eq_zero (fun k _ => by simp [hq1])
                · simp
              rw [hAct, Matrix.mulVec_smul, smul_smul]; congr 1; ring
            have hη0_eig : Ks.mulVec η₀ = (-s_c) • η₀ := by
              ext i; have h := congrFun hη_eig (0, i)
              rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)] at h
              · simpa only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, η₀, Matrix.mulVec, dotProduct,
                  Pi.smul_apply, smul_eq_mul] using h
              · intro q _ hq0; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hq0)])
              · simp
            -- Express `w_k m = ((blk k 0)ᴴ.mulVec η₀) m` for `m ∈ D`, prove `Kc *ᵥ w₁ = (-s_eig) • w₁`, `w₂ = star ζm • w₁`, `‖w₁‖² ≤ 1`!
            have hw_eq_blk (k : Qubit) (m : M) (hm : m ∈ D) :
                (((Kof k)ᴴ * aᴴ).mulVec (fun p => if p.1 = 1 then ξ₂ p.2 else 0)) (r₀, m) =
                  ((blk k 0)ᴴ.mulVec η₀) m := by
              have h1 : (((Kof k)ᴴ * aᴴ).mulVec (fun p => if p.1 = 1 then ξ₂ p.2 else 0)) (r₀, m) =
                  ((Kof k)ᴴ.mulVec η) (r₀, m) := by
                have hQ : ((Qproj D * ((Kof k)ᴴ * aᴴ)).mulVec (fun p => if p.1 = 1 then ξ₂ p.2 else 0)) (r₀, m) =
                    (((Kof k)ᴴ * aᴴ).mulVec (fun p => if p.1 = 1 then ξ₂ p.2 else 0)) (r₀, m) := by
                  rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single r₀]
                  · rw [Finset.sum_eq_single m]
                    · simp [mediatorSupportProj, hm, Matrix.kroneckerMap_apply]
                    · intro j _ hjm; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hjm)]
                    · simp
                  · intro q _ hqr; exact Finset.sum_eq_zero (fun j _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
                  · simp
                rw [← hQ, ← Matrix.mul_assoc, ← hK_QprojS k, Matrix.mul_assoc, Matrix.mulVec_mulVec]
              rw [h1, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)]
              · rw [Matrix.mulVec, dotProduct]; apply Finset.sum_congr rfl; intro i _
                by_cases hi : i ∈ S
                · simp [blk, Kof, η₀, Matrix.conjTranspose_apply, hi, hm, hr0_eq]
                · simp [η₀, hη_supp 0 i hi]
              · intro q _ hq0; apply Finset.sum_eq_zero; intro i _
                rcases qubit_cases q with rfl | rfl
                · exact absurd rfl hq0
                · rw [Matrix.conjTranspose_apply, hK_off_r0 k i m hm, star_zero, zero_mul]
              · simp
            let w₁D : M → ℂ := fun m => ((blk 0 0)ᴴ.mulVec η₀) m
            have hw1D_eig : Kc.mulVec w₁D = (-(s_eig : ℂ)) • w₁D := by
              have hHc := st.hH_conj; rw [hSw] at hHc; simp only [Bool.false_eq_true, if_false] at hHc
              have hNeg : (-1 : ℂ) ≠ 1 := by norm_num
              have hSc_eq : (s_eig : ℂ) = st.ε₂ * s_c := by
                dsimp only [s_eig]; rw [hSw]; simp only [Bool.false_eq_true, if_false]
                rcases st.hε₂ with h2 | h2 <;> rcases hsc with hc' | hc' <;> simp [h2, hc', hNeg]
              have hε2_sq : st.ε₂ * st.ε₂ = 1 := by rcases st.hε₂ with h | h <;> rw [h] <;> ring
              have hInter : Kc * (blk 0 0)ᴴ = st.ε₂ • ((blk 0 0)ᴴ * Ks) := by
                have hInt : st.K₁ᴴ * ((1 : QMat) ⊗ₖ Ks) = st.ε₂ • (((1 : QMat) ⊗ₖ Kc) * st.K₁ᴴ) := by
                  calc st.K₁ᴴ * ((1 : QMat) ⊗ₖ Ks)
                      = st.ε₂ • (st.K₁ᴴ * (st.ε₂ • ((1 : QMat) ⊗ₖ Ks))) := by
                          rw [Matrix.mul_smul, smul_smul, hε2_sq, one_smul]
                    _ = st.ε₂ • (st.K₁ᴴ * (st.K₁ * ((1 : QMat) ⊗ₖ Kc) * st.K₁ᴴ)) := by rw [← hHc.1]
                    _ = st.ε₂ • (((1 : QMat) ⊗ₖ Kc) * st.K₁ᴴ) := by
                          simp only [← Matrix.mul_assoc, st.hK₁_L, Matrix.one_mul]
                ext i j
                by_cases hi : i ∈ D
                · by_cases hj : j ∈ S
                  · have h := congrFun (congrFun hInt (r₀, i)) (0, j)
                    have hL : (st.K₁ᴴ * ((1 : QMat) ⊗ₖ Ks)) (r₀, i) (0, j) = ((blk 0 0)ᴴ * Ks) i j := by
                      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit), Matrix.mul_apply]
                      · apply Finset.sum_congr rfl; intro m _
                        by_cases hm : m ∈ S
                        · simp [blk, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, hi, hm, hr0_eq]
                        · simp [Ks, Hnorm, Matrix.kroneckerMap_apply, hm]
                      · intro q _ hq0; exact Finset.sum_eq_zero (fun m _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hq0])
                      · simp
                    have hR : (st.ε₂ • (((1 : QMat) ⊗ₖ Kc) * st.K₁ᴴ)) (r₀, i) (0, j) =
                        (st.ε₂ • (Kc * (blk 0 0)ᴴ)) i j := by
                      rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]; congr 1
                      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r₀, Matrix.mul_apply]
                      · apply Finset.sum_congr rfl; intro m _
                        by_cases hm : m ∈ D
                        · simp [blk, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, hm, hj, hr0_eq]
                        · simp [Kc, Hnorm, Matrix.kroneckerMap_apply, hm]
                      · intro q _ hqr; exact Finset.sum_eq_zero (fun m _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
                      · simp
                    rw [hL, hR] at h
                    simp only [Matrix.smul_apply, smul_eq_mul] at h ⊢
                    calc (Kc * (blk 0 0)ᴴ) i j = (st.ε₂ * st.ε₂) * (Kc * (blk 0 0)ᴴ) i j := by rw [hε2_sq, one_mul]
                      _ = st.ε₂ * ((blk 0 0)ᴴ * Ks) i j := by rw [mul_assoc, ← h]
                  · simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
                    rw [Finset.sum_eq_zero (fun m _ => by simp [blk, Matrix.conjTranspose_apply, hj]),
                        Finset.sum_eq_zero (fun m _ => by simp [Ks, Hnorm, hj]), mul_zero]
                · simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
                  rw [Finset.sum_eq_zero (fun m _ => by simp [Kc, Hnorm, hi]),
                      Finset.sum_eq_zero (fun m _ => by simp [blk, Matrix.conjTranspose_apply, hi]), mul_zero]
              calc Kc.mulVec w₁D = (Kc * (blk 0 0)ᴴ).mulVec η₀ := by rw [Matrix.mulVec_mulVec]
                _ = st.ε₂ • ((blk 0 0)ᴴ.mulVec (Ks.mulVec η₀)) := by
                      rw [hInter, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
                _ = (-(s_eig : ℂ)) • w₁D := by
                      rw [hη0_eig, Matrix.mulVec_smul, smul_smul, hSc_eq]; congr 1; ring
            have hw2_eq (m : M) (hm : m ∈ D) : w₂ m = star ζm * w₁ m := by
              rw [show w₁ m = w₁D m from hw_eq_blk 0 m hm, show w₂ m = ((blk 1 0)ᴴ.mulVec η₀) m from hw_eq_blk 1 m hm,
                hNorm_star_ζm]
              exact hScaleEig η₀ (hη_supp 0) (-(s_eig : ℂ)) hw1D_eig m hm
            -- Bound `∑ m ∈ D, normSq (w₁D m) ≤ 1`!
            have hw1_norm_le : ∑ m ∈ D, Complex.normSq (w₁D m) ≤ 1 := by
              have h1 : ∑ m ∈ D, Complex.normSq (w₁D m) = ∑ i ∈ S, Complex.normSq (η₀ i) := by
                have hEq : ∑ m ∈ D, star (w₁D m) * w₁D m = ∑ i ∈ S, star (η₀ i) * η₀ i := by
                  have hLHS : ∑ m ∈ D, star (w₁D m) * w₁D m = ∑ m : M, star (w₁D m) * w₁D m := by
                    rw [Finset.sum_subset (Finset.subset_univ D)]
                    intro m _ hm; simp [w₁D, Matrix.mulVec, dotProduct, blk, Matrix.conjTranspose_apply, hm]
                  have hRHS : ∑ i ∈ S, star (η₀ i) * η₀ i = ∑ i : M, star (η₀ i) * η₀ i := by
                    rw [Finset.sum_subset (Finset.subset_univ S)]
                    intro i _ hi; dsimp only [η₀]; rw [hη_supp 0 i hi, star_zero, zero_mul]
                  rw [hLHS, hRHS]
                  calc ∑ m : M, star (w₁D m) * w₁D m
                      = ∑ m : M, ∑ i : M, ∑ j : M,
                          star (η₀ i) * blk 0 0 i m * star (blk 0 0 j m) * η₀ j := by
                          apply Finset.sum_congr rfl; intro m _
                          simp only [w₁D, Matrix.mulVec, dotProduct, star_sum, star_mul', Matrix.conjTranspose_apply, star_star]
                          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
                          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
                    _ = ∑ i : M, ∑ j : M, ∑ m : M,
                          star (η₀ i) * blk 0 0 i m * star (blk 0 0 j m) * η₀ j := by
                          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
                    _ = ∑ i : M, star (η₀ i) * ((blk 0 0 * (blk 0 0)ᴴ).mulVec η₀) i := by
                          apply Finset.sum_congr rfl; intro i _
                          simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
                          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
                          rw [Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
                    _ = ∑ i : M, star (η₀ i) * η₀ i := by
                          rw [(hBlk0_unit 0).2]; apply Finset.sum_congr rfl; intro i _
                          congr 1; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
                          · by_cases hi : i ∈ S
                            · simp [mediatorSupportProj, hi]
                            · dsimp only [η₀]; simp [mediatorSupportProj, hi, hη_supp 0 i hi]
                          · intro j _ hji; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hji)]
                          · simp
                have hL : ∑ m ∈ D, star (w₁D m) * w₁D m = ((∑ m ∈ D, Complex.normSq (w₁D m) : ℝ) : ℂ) := by
                  push_cast; apply Finset.sum_congr rfl; intro m _; rw [Complex.star_def, mul_comm, Complex.mul_conj]
                have hR : ∑ i ∈ S, star (η₀ i) * η₀ i = ((∑ i ∈ S, Complex.normSq (η₀ i) : ℝ) : ℂ) := by
                  push_cast; apply Finset.sum_congr rfl; intro i _; rw [Complex.star_def, mul_comm, Complex.mul_conj]
                rw [hL, hR] at hEq; exact_mod_cast hEq
              have h2 : ∑ i ∈ S, Complex.normSq (η₀ i) ≤ ∑ p : Qubit × M, Complex.normSq (η p) := by
                rw [Fintype.sum_prod_type, Fin.sum_univ_two]
                have hLe1 : ∑ i ∈ S, Complex.normSq (η (0, i)) ≤ ∑ i : M, Complex.normSq (η (0, i)) :=
                  Finset.sum_le_univ_sum_of_nonneg (fun _ => Complex.normSq_nonneg _)
                have hNN : 0 ≤ ∑ i : M, Complex.normSq (η (1, i)) :=
                  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
                linarith
              have h3 : ∑ p : Qubit × M, Complex.normSq (η p) ≤ ∑ i : M, Complex.normSq (e₂ i) := by
                -- `η = aᴴ *ᵥ (|1⟩ ⊗ (P₁ *ᵥ e₂))`, `P₁` projector, `a` unitary!
                have hη_eq : η = aᴴ.mulVec (fun p => if p.1 = 1 then (P₁.mulVec e₂) p.2 else 0) := by
                  simpa only [η, ξ₂, if_pos hcb, show (1 : Qubit) ≠ 0 by decide, if_false] using hQS_aH 1 e₂
                have hIn := hUnitaryInner a haL (fun p => if p.1 = 1 then (P₁.mulVec e₂) p.2 else 0)
                  (fun p => if p.1 = 1 then (P₁.mulVec e₂) p.2 else 0)
                rw [← hη_eq] at hIn
                have hEq1 : ∑ p : Qubit × M, Complex.normSq (η p) = ∑ i : M, Complex.normSq ((P₁.mulVec e₂) i) := by
                  have hL : ∑ p : Qubit × M, star (η p) * η p = ((∑ p : Qubit × M, Complex.normSq (η p) : ℝ) : ℂ) := by
                    push_cast; apply Finset.sum_congr rfl; intro p _; rw [Complex.star_def, mul_comm, Complex.mul_conj]
                  have hR : ∑ p : Qubit × M, star (if p.1 = 1 then (P₁.mulVec e₂) p.2 else 0) *
                      (if p.1 = 1 then (P₁.mulVec e₂) p.2 else 0) =
                      ((∑ i : M, Complex.normSq ((P₁.mulVec e₂) i) : ℝ) : ℂ) := by
                    conv_lhs => rw [Fintype.sum_prod_type, Fin.sum_univ_two]
                    simp only [show (0 : Qubit) ≠ 1 by decide, if_false, if_true, star_zero, zero_mul,
                      Finset.sum_const_zero, zero_add]
                    push_cast; apply Finset.sum_congr rfl; intro i _; rw [Complex.star_def, mul_comm, Complex.mul_conj]
                  rw [hL, hR] at hIn; exact_mod_cast hIn
                rw [hEq1]
                -- `‖P₁ e₂‖² + ‖(1 - P₁) e₂‖² = ‖e₂‖²`!
                have hPyth : (∑ i : M, Complex.normSq ((P₁.mulVec e₂) i)) +
                    (∑ i : M, Complex.normSq (((1 - P₁).mulVec e₂) i)) = ∑ i : M, Complex.normSq (e₂ i) := by
                  have hC : (∑ i : M, star ((P₁.mulVec e₂) i) * (P₁.mulVec e₂) i) +
                      (∑ i : M, star (((1 - P₁).mulVec e₂) i) * ((1 - P₁).mulVec e₂) i) =
                      ∑ i : M, star (e₂ i) * e₂ i := by
                    have hQuad (Q : CMatrix M M) (hQh : Q.IsHermitian) (hQsq : Q * Q = Q) :
                        ∑ i : M, star ((Q.mulVec e₂) i) * (Q.mulVec e₂) i = ∑ i : M, star (e₂ i) * (Q.mulVec e₂) i := by
                      calc ∑ i : M, star ((Q.mulVec e₂) i) * (Q.mulVec e₂) i
                          = ∑ i : M, ∑ j : M, ∑ k : M,
                              star (e₂ j) * star (Q i j) * Q i k * e₂ k := by
                              apply Finset.sum_congr rfl; intro i _
                              simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
                              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _
                              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
                        _ = ∑ j : M, ∑ k : M, ∑ i : M,
                              star (e₂ j) * star (Q i j) * Q i k * e₂ k := by
                              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_comm]
                        _ = ∑ j : M, star (e₂ j) * ((Qᴴ * Q).mulVec e₂) j := by
                              apply Finset.sum_congr rfl; intro j _
                              simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
                              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
                              rw [Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
                        _ = ∑ j : M, star (e₂ j) * (Q.mulVec e₂) j := by rw [hQh.eq, hQsq]
                    have h1mP_h : (1 - P₁).IsHermitian := Matrix.isHermitian_one.sub hP1_herm
                    have h1mP_sq : (1 - P₁) * (1 - P₁) = 1 - P₁ := by
                      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP1_sq]; abel
                    rw [hQuad P₁ hP1_herm hP1_sq, hQuad (1 - P₁) h1mP_h h1mP_sq, ← Finset.sum_add_distrib]
                    apply Finset.sum_congr rfl; intro i _
                    rw [← mul_add, ← Pi.add_apply, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
                  have hL1 : ∑ i : M, star ((P₁.mulVec e₂) i) * (P₁.mulVec e₂) i =
                      ((∑ i : M, Complex.normSq ((P₁.mulVec e₂) i) : ℝ) : ℂ) := by
                    push_cast; apply Finset.sum_congr rfl; intro i _; rw [Complex.star_def, mul_comm, Complex.mul_conj]
                  have hL2 : ∑ i : M, star (((1 - P₁).mulVec e₂) i) * ((1 - P₁).mulVec e₂) i =
                      ((∑ i : M, Complex.normSq (((1 - P₁).mulVec e₂) i) : ℝ) : ℂ) := by
                    push_cast; apply Finset.sum_congr rfl; intro i _; rw [Complex.star_def, mul_comm, Complex.mul_conj]
                  have hR : ∑ i : M, star (e₂ i) * e₂ i = ((∑ i : M, Complex.normSq (e₂ i) : ℝ) : ℂ) := by
                    push_cast; apply Finset.sum_congr rfl; intro i _; rw [Complex.star_def, mul_comm, Complex.mul_conj]
                  rw [hL1, hL2, hR] at hC; exact_mod_cast hC
                linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => Complex.normSq_nonneg (((1 - P₁).mulVec e₂) i))]
              have h4 : ∑ i : M, Complex.normSq (e₂ i) = 1 := by
                have hIn := hUnitaryInner a haL (fun p => if p.1 = 0 then e₂ p.2 else 0)
                  (fun p => if p.1 = 0 then e₂ p.2 else 0)
                rw [ha_e2] at hIn
                have hL : ∑ p : Qubit × M, star (ψb p) * ψb p = ((∑ p : Qubit × M, Complex.normSq (ψb p) : ℝ) : ℂ) := by
                  push_cast; apply Finset.sum_congr rfl; intro p _; rw [Complex.star_def, mul_comm, Complex.mul_conj]
                have hR : ∑ p : Qubit × M, star (if p.1 = 0 then e₂ p.2 else 0) * (if p.1 = 0 then e₂ p.2 else 0) =
                    ((∑ i : M, Complex.normSq (e₂ i) : ℝ) : ℂ) := by
                  conv_lhs => rw [Fintype.sum_prod_type, Fin.sum_univ_two]
                  simp only [if_true, show (1 : Qubit) ≠ 0 by decide, if_false, star_zero, zero_mul,
                    Finset.sum_const_zero, add_zero]
                  push_cast; apply Finset.sum_congr rfl; intro i _; rw [Complex.star_def, mul_comm, Complex.mul_conj]
                rw [hL, hR, hψb_norm] at hIn; exact_mod_cast hIn.symm
              linarith
            -- Now plug `u₂ = star ζp • u₁`, `v₂ = star ζp • v₁`, `w₂ = star ζm • w₁` into `hAnnR0`!
            let z_off : ℂ := sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₁ * st.U_Bᴴ) 1 0
            have hz_off_norm : Complex.normSq z_off ≤ (sp.μ₂ / 2) ^ 2 := by
              have hBnd := r3_g16_slice_psd_offdiag_bound ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG sp
              rcases hPerm with ⟨hU1, _⟩ | ⟨hU1, _⟩
              · simpa only [z_off, hU1] using hBnd
              · simpa only [z_off, hU1, hDec.2.2.2.2.2.2.2.2, Complex.normSq_neg] using hBnd
            let c_w : ℂ := z_off * (1 - ζp * star ζm)
            have hZeroBound (m : M) (hm : m ∈ D) :
                u₁ m * star (((1 / 2 : ℂ) • v₁ + c_w • w₁D) m) = 0 := by
              have h := hAnnR0 m hm
              have hSum00 : sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₁ * st.U_Bᴴ) 0 0 +
                  sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₂ * st.U_Bᴴ) 0 0 = (1 / 2 : ℂ) := by
                have hSum1 : (sp.μ₁ : ℂ) + (sp.μ₂ : ℂ) = 1 := by exact_mod_cast sp.hμ_sum
                rcases hPerm with ⟨hU1, hU2⟩ | ⟨hU1, hU2⟩ <;>
                  rw [hU1, hU2, hDec.2.2.2.1, hDec.2.2.2.2.2.1] <;> push_cast <;> linear_combination hSum1 / 2
              have hOpp10 : sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₂ * st.U_Bᴴ) 1 0 = -z_off := by
                rcases hPerm with ⟨hU1, hU2⟩ | ⟨hU1, hU2⟩ <;>
                  simp [z_off, hU1, hU2, hDec.2.2.2.2.2.2.2.2]
              have hSc1 : sc₂ = 1 := by simp [sc₂, hcb]
              rw [hSc1, one_mul, one_mul, hu2_eq m hm, hv2_eq m hm, hw2_eq m hm,
                show w₁ m = w₁D m from hw_eq_blk 0 m hm, hOpp10] at h
              have hSimp : (1 / 2 : ℂ) * (star (u₁ m) * v₁ m) +
                  c_w * (star (u₁ m) * w₁D m) = 0 := by
                have hZ1 : star (star ζp * u₁ m) * (star ζp * v₁ m) = star (u₁ m) * v₁ m := by
                  rw [star_mul', star_star]; calc ζp * star (u₁ m) * (star ζp * v₁ m) = (ζp * star ζp) * (star (u₁ m) * v₁ m) := by ring
                    _ = star (u₁ m) * v₁ m := by rw [hζ_unit.1, one_mul]
                have hZ2 : star (star ζp * u₁ m) * (star ζm * w₁D m) = (ζp * star ζm) * (star (u₁ m) * w₁D m) := by
                  rw [star_mul', star_star]; ring
                rw [hZ1, hZ2] at h
                have hz1 : sliceA_r3 ctx.ω.matrix (st.U_B * sp.P₁ * st.U_Bᴴ) 1 0 = z_off := rfl
                rw [hz1] at h
                dsimp only [c_w]
                linear_combination h - (star (u₁ m) * v₁ m) * hSum00
              have hConj := congrArg star hSimp
              have hHalf_s : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
              simp only [star_add, star_mul', star_star, star_zero, hHalf_s] at hConj
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul', hHalf_s]
              linear_combination hConj
            -- Apply `r3_g16_rank1_vplus_vminus_bound`!
            have hu1_ne : ∃ m ∈ D, u₁ m ≠ 0 := by
              by_contra hAll; push_neg at hAll
              have h0 : ∑ m ∈ D, Complex.normSq (u₁ m) = 0 := Finset.sum_eq_zero (fun m hm => by rw [hAll m hm, map_zero])
              linarith [show ∑ m ∈ D, Complex.normSq (u₁ m) = 1 from hu1_n]
            have hEigD (x : M → ℂ) (s_val : ℂ) (hx_eig : Kc.mulVec x = s_val • x) :
                ∀ i ∈ D, (∑ j ∈ D, Kc i j * x j) = s_val * x i := by
              intro i _; have h := congrFun hx_eig i
              rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ D)] at h
              · simpa only [Pi.smul_apply, smul_eq_mul] using h
              · intro j _ hj; simp [Kc, Hnorm, hj]
            have hsC : (s_eig : ℂ) = 1 ∨ (s_eig : ℂ) = -1 := by rcases hs_eig with h | h <;> rw [h] <;> simp
            have hv1_eig' : Kc.mulVec v₁ = (s_eig : ℂ) • v₁ := hv1_eig
            have hBnd := r3_g16_rank1_vplus_vminus_bound H hH hDiag c hc4 κ₀ hκ₀_ne hKc_sq (s_eig : ℂ) hsC
              u₁ ((1 / 2 : ℂ) • v₁) (c_w • w₁D) hu1_ne (hEigD u₁ (s_eig : ℂ) hu1_eig)
              (hEigD ((1 / 2 : ℂ) • v₁) (s_eig : ℂ) (by rw [Matrix.mulVec_smul, hv1_eig', smul_comm]))
              (hEigD (c_w • w₁D) (-(s_eig : ℂ)) (by rw [Matrix.mulVec_smul, hw1D_eig, smul_comm]))
              hZeroBound
            have hLHS_n : ∑ i ∈ D, Complex.normSq (((1 / 2 : ℂ) • v₁) i) = 1 / 4 := by
              have hHalfN : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by norm_num [Complex.normSq_apply]
              have hv1_n' : ∑ i ∈ D, Complex.normSq (v₁ i) = 1 := hv1_n
              simp only [Pi.smul_apply, smul_eq_mul, map_mul, hHalfN, ← Finset.mul_sum, hv1_n', mul_one]
            have hcw_le : Complex.normSq c_w ≤ sp.μ₂ ^ 2 := by
              have h1m_le : Complex.normSq (1 - ζp * star ζm) ≤ 4 := by
                have hN1 : ‖ζp * star ζm‖ = 1 := by
                  have h1 : Complex.normSq (ζp * star ζm) = 1 := by
                    rw [map_mul, Complex.star_def, Complex.normSq_conj]
                    have hp : Complex.normSq ζp = 1 := by
                      have h := congrArg Complex.re hζ_unit.1
                      rwa [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at h
                    have hm' : Complex.normSq ζm = 1 := by
                      have h := congrArg Complex.re hζ_unit.2
                      rwa [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at h
                    rw [hp, hm', mul_one]
                  rw [Complex.normSq_eq_norm_sq] at h1; nlinarith [norm_nonneg (ζp * star ζm)]
                have hTri : ‖(1 : ℂ) - ζp * star ζm‖ ≤ 2 := by
                  calc ‖(1 : ℂ) - ζp * star ζm‖ ≤ ‖(1 : ℂ)‖ + ‖ζp * star ζm‖ := norm_sub_le _ _
                    _ = 2 := by rw [norm_one, hN1]; norm_num
                rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg ((1 : ℂ) - ζp * star ζm)]
              simp only [c_w, map_mul]
              nlinarith [hz_off_norm, h1m_le, Complex.normSq_nonneg z_off, Complex.normSq_nonneg (1 - ζp * star ζm)]
            have hRHS_n : ∑ i ∈ D, Complex.normSq ((c_w • w₁D) i) ≤ sp.μ₂ ^ 2 := by
              simp only [Pi.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum]
              nlinarith [Complex.normSq_nonneg c_w,
                Finset.sum_nonneg (fun i (_ : i ∈ D) => Complex.normSq_nonneg (w₁D i))]
            have hμ2_lt : sp.μ₂ < 1 / 2 := by linarith [sp.hμ_lt, sp.hμ_sum]
            nlinarith [sp.hμ₂_pos]
          · -- **`swapped = true`:** `aᴴ (|1⟩ ⊗ ξ₂)` is in `-s_c` eigenspace of `1_A ⊗ Ks`, so `K_kᴴ` sends it to qubit `r₁ ≠ r₀`, hence `w₁ m = w₂ m = 0`!
            apply hVanishW_contra; intro m hm
            have hH_sum : Hnorm H dec.c' S = Hnorm H dec.c' ({x₁, y₁} : Finset M) + Hnorm H dec.c' ({x₂, y₂} : Finset M) := by
              have hDisj12 : Disjoint ({x₁, y₁} : Finset M) ({x₂, y₂} : Finset M) := by
                rw [Finset.disjoint_left]; intro z hz1 hz2
                have h1 : z ∈ compSet H hH (compOf H hH x₁) := by rw [hE1.2.1]; exact hz1
                have h2 : z ∈ compSet H hH (compOf H hH x₂) := by rw [hE2.2.1]; exact hz2
                exact hNeComp ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
              ext i j; simp only [Matrix.add_apply, Hnorm]
              by_cases hi1 : i ∈ ({x₁, y₁} : Finset M) <;> by_cases hj1 : j ∈ ({x₁, y₁} : Finset M)
              · have hiS : i ∈ S := Finset.mem_union_left _ hi1
                have hjS : j ∈ S := Finset.mem_union_left _ hj1
                have hi2 : i ∉ ({x₂, y₂} : Finset M) := Finset.disjoint_left.mp hDisj12 hi1
                simp [hi1, hj1, hiS, hjS, hi2]
              · by_cases hj2 : j ∈ ({x₂, y₂} : Finset M)
                · have hHij : H i j = 0 := by
                    apply H_eq_zero_across_comp H hH
                    have h1 : compOf H hH i = compOf H hH x₁ := (Finset.mem_filter.mp (show i ∈ compSet H hH (compOf H hH x₁) by rw [hE1.2.1]; exact hi1)).2
                    have h2 : compOf H hH j = compOf H hH x₂ := (Finset.mem_filter.mp (show j ∈ compSet H hH (compOf H hH x₂) by rw [hE2.2.1]; exact hj2)).2
                    rw [h1, h2]; exact hNeComp
                  simp [hHij]
                · have hjS : j ∉ S := fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> [exact hj1 h1; exact hj2 h2]
                  simp [hj1, hj2, hjS]
              · by_cases hi2 : i ∈ ({x₂, y₂} : Finset M)
                · have hHij : H i j = 0 := by
                    apply H_eq_zero_across_comp H hH
                    have h1 : compOf H hH i = compOf H hH x₂ := (Finset.mem_filter.mp (show i ∈ compSet H hH (compOf H hH x₂) by rw [hE2.2.1]; exact hi2)).2
                    have h2 : compOf H hH j = compOf H hH x₁ := (Finset.mem_filter.mp (show j ∈ compSet H hH (compOf H hH x₁) by rw [hE1.2.1]; exact hj1)).2
                    rw [h1, h2]; exact hNeComp.symm
                  simp [hHij]
                · have hiS : i ∉ S := fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> [exact hi1 h1; exact hi2 h2]
                  simp [hi1, hi2, hiS]
              · by_cases hi2 : i ∈ ({x₂, y₂} : Finset M) <;> by_cases hj2 : j ∈ ({x₂, y₂} : Finset M)
                · have hiS : i ∈ S := Finset.mem_union_right _ hi2
                  have hjS : j ∈ S := Finset.mem_union_right _ hj2
                  simp [hi1, hj1, hi2, hj2, hiS, hjS]
                · have hjS : j ∉ S := fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> [exact hj1 h1; exact hj2 h2]
                  simp [hj1, hj2, hjS]
                · have hiS : i ∉ S := fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> [exact hi1 h1; exact hi2 h2]
                  simp [hi1, hi2, hiS]
                · have hiS : i ∉ S := fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> [exact hi1 h1; exact hi2 h2]
                  simp [hi1, hi2, hiS]
            have hHS_tot : a * ((1 : QMat) ⊗ₖ Ks) * aᴴ =
                s_c • ((Matrix.diagonal ![1, 0] ⊗ₖ P₀) - (Matrix.diagonal ![0, 1] ⊗ₖ P₁)) := by
              have hKs_eq : Ks = s_c • Hnorm H dec.c' S := by
                have hsc_sq : s_c * s_c = 1 := by rcases hsc with h | h <;> rw [h] <;> ring
                ext i j; simp only [Ks, Matrix.smul_apply, smul_eq_mul, Hnorm]
                by_cases h : i ∈ S ∧ j ∈ S
                · rw [if_pos h, if_pos h, hsc_c']; linear_combination ((κ₀ : ℂ) * H i j) * hsc_sq.symm
                · simp [h]
              rw [hKs_eq, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, hH_sum, Matrix.kronecker_add,
                Matrix.mul_add, Matrix.add_mul, hHE1, hHE2]
              congr 1; simp only [P₀, P₁, Matrix.kronecker_add]; abel
            let η : Qubit × M → ℂ := (Qproj S * aᴴ).mulVec (fun p => if p.1 = 1 then ξ₂ p.2 else 0)
            have hη_eig : ((1 : QMat) ⊗ₖ Ks).mulVec η = (-s_c) • η := by
              have hInter : ((1 : QMat) ⊗ₖ Ks) * aᴴ = aᴴ * (a * ((1 : QMat) ⊗ₖ Ks) * aᴴ) := by
                simp only [Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul]
              rw [show η = aᴴ.mulVec (fun p => if p.1 = 1 then (P₁.mulVec ξ₂) p.2 else 0) by
                simpa only [η, show (1 : Qubit) ≠ 0 by decide, if_false] using hQS_aH 1 ξ₂]
              rw [Matrix.mulVec_mulVec, hInter, hHS_tot, Matrix.mul_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
              have hAct : ((Matrix.diagonal ![1, 0] ⊗ₖ P₀) - (Matrix.diagonal ![0, 1] ⊗ₖ P₁)).mulVec
                  (fun p : Qubit × M => if p.1 = 1 then (P₁.mulVec ξ₂) p.2 else 0) =
                  (-1 : ℂ) • (fun p : Qubit × M => if p.1 = 1 then (P₁.mulVec ξ₂) p.2 else 0) := by
                ext ⟨r, i⟩
                rw [Matrix.sub_mulVec, Pi.sub_apply]
                simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
                rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
                rw [Finset.sum_eq_single (1 : Qubit), Finset.sum_eq_single (1 : Qubit)]
                · rcases qubit_cases r with rfl | rfl
                  · simp [Matrix.kroneckerMap_apply]
                  · simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.cons_val_one,
                      Matrix.cons_val_zero, if_true, zero_mul, one_mul, Finset.sum_const_zero, zero_sub]
                    have hSq := congrFun (by rw [Matrix.mulVec_mulVec, hP1_sq] : P₁.mulVec (P₁.mulVec ξ₂) = P₁.mulVec ξ₂) i
                    simp only [Matrix.mulVec, dotProduct] at hSq
                    rw [hSq]; ring
                · intro q _ hq1; exact Finset.sum_eq_zero (fun k _ => by simp [hq1])
                · simp
                · intro q _ hq1; exact Finset.sum_eq_zero (fun k _ => by simp [hq1])
                · simp
              rw [hAct, Matrix.mulVec_smul, smul_smul]; congr 1; ring
            have hw_zero_swT (k : Qubit) :
                (((Kof k)ᴴ * aᴴ).mulVec (fun p => if p.1 = 1 then ξ₂ p.2 else 0)) (r₀, m) = 0 := by
              have hEqη : (((Kof k)ᴴ * aᴴ).mulVec (fun p => if p.1 = 1 then ξ₂ p.2 else 0)) (r₀, m) =
                  ((Kof k)ᴴ.mulVec η) (r₀, m) := by
                have hQ : ((Qproj D * ((Kof k)ᴴ * aᴴ)).mulVec (fun p => if p.1 = 1 then ξ₂ p.2 else 0)) (r₀, m) =
                    (((Kof k)ᴴ * aᴴ).mulVec (fun p => if p.1 = 1 then ξ₂ p.2 else 0)) (r₀, m) := by
                  rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single r₀]
                  · rw [Finset.sum_eq_single m]
                    · simp [mediatorSupportProj, hm, Matrix.kroneckerMap_apply]
                    · intro j _ hjm; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hjm)]
                    · simp
                  · intro q _ hqr; exact Finset.sum_eq_zero (fun j _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
                  · simp
                rw [← hQ, ← Matrix.mul_assoc, ← hK_QprojS k, Matrix.mul_assoc, Matrix.mulVec_mulVec]
              rw [hEqη]
              have hZc := st.hZ_conj; rw [hSw] at hZc; simp only [if_true] at hZc
              have hε1_sq : st.ε₁ * st.ε₁ = 1 := by rcases st.hε₁ with h | h <;> rw [h] <;> ring
              have hZ_act : (pauliZ ⊗ₖ mediatorSupportProj D).mulVec ((Kof k)ᴴ.mulVec η) =
                  (-(st.ε₁ * s_c)) • ((Kof k)ᴴ.mulVec η) := by
                have h1 : (Kof k)ᴴ * ((1 : QMat) ⊗ₖ Ks) =
                    st.ε₁ • ((pauliZ ⊗ₖ mediatorSupportProj D) * (Kof k)ᴴ) := by
                  have hKeq : Kof k * (pauliZ ⊗ₖ mediatorSupportProj D) * (Kof k)ᴴ =
                      st.ε₁ • ((1 : QMat) ⊗ₖ Ks) := by
                    rcases qubit_cases k with rfl | rfl; exact hZc.1; exact hZc.2
                  calc (Kof k)ᴴ * ((1 : QMat) ⊗ₖ Ks)
                      = st.ε₁ • ((Kof k)ᴴ * (st.ε₁ • ((1 : QMat) ⊗ₖ Ks))) := by
                          rw [Matrix.mul_smul, smul_smul, hε1_sq, one_smul]
                    _ = st.ε₁ • ((Kof k)ᴴ * (Kof k * (pauliZ ⊗ₖ mediatorSupportProj D) * (Kof k)ᴴ)) := by rw [← hKeq]
                    _ = st.ε₁ • ((pauliZ ⊗ₖ mediatorSupportProj D) * (Kof k)ᴴ) := by
                          simp only [← Matrix.mul_assoc, hKL k, Matrix.one_mul]
                calc (pauliZ ⊗ₖ mediatorSupportProj D).mulVec ((Kof k)ᴴ.mulVec η)
                    = st.ε₁ • (st.ε₁ • ((pauliZ ⊗ₖ mediatorSupportProj D) * (Kof k)ᴴ)).mulVec η := by
                        rw [Matrix.smul_mulVec, smul_smul, hε1_sq, one_smul, Matrix.mulVec_mulVec]
                  _ = st.ε₁ • ((Kof k)ᴴ * ((1 : QMat) ⊗ₖ Ks)).mulVec η := by rw [← h1]
                  _ = (-(st.ε₁ * s_c)) • ((Kof k)ᴴ.mulVec η) := by
                        rw [← Matrix.mulVec_mulVec, hη_eig, Matrix.mulVec_smul, smul_smul]; congr 1; ring
              have hAt := congrFun hZ_act (r₀, m)
              rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single r₀] at hAt
              · rw [Finset.sum_eq_single m] at hAt
                · simp only [Matrix.kroneckerMap_apply, mediatorSupportProj, Matrix.diagonal_apply_eq, hm,
                    if_true, mul_one, Pi.smul_apply, smul_eq_mul] at hAt
                  have hZr0 : pauliZ r₀ r₀ = st.ε₁ * s_c := by
                    have hNeg : (-1 : ℂ) ≠ 1 := by norm_num
                    dsimp only [r₀]; rw [hSw]; simp only [if_true]
                    rcases st.hε₁ with h1 | h1 <;> rcases hsc with hc' | hc' <;> simp [h1, hc', hNeg, pauliZ]
                  rw [hZr0] at hAt
                  have hNe0 : (2 : ℂ) * (st.ε₁ * s_c) ≠ 0 := by
                    rcases st.hε₁ with h1 | h1 <;> rcases hsc with hc' | hc' <;> norm_num [h1, hc']
                  have h0 : ((2 : ℂ) * (st.ε₁ * s_c)) * ((Kof k)ᴴ.mulVec η) (r₀, m) = 0 := by linear_combination hAt
                  exact (mul_eq_zero.mp h0).resolve_left hNe0
                · intro j _ hjm; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hjm)]
                · simp
              · intro q _ hqr; exact Finset.sum_eq_zero (fun j _ => by
                  rcases qubit_cases q with rfl | rfl <;> rcases qubit_cases r₀ with h0 | h0 <;> rw [h0] at hqr ⊢ <;>
                    simp [Matrix.kroneckerMap_apply, pauliZ] at hqr ⊢)
              · simp
            rw [show w₁ m = 0 from hw_zero_swT 0, show w₂ m = 0 from hw_zero_swT 1]; simp
  rcases hFail with ⟨hc1_ne, hAnn1⟩ | ⟨hc2_ne, hAnn2⟩
  · exact hContra x₁ y₁ x₂ y₂ hE1 hE2 hNeComp Finset.subset_union_left Finset.subset_union_right
      dec.P₀₁ dec.P₁₁ dec.P₀₂ dec.P₁₂ dec.c₁ dec.c₂ rfl dec.hP₀₁_sq dec.hP₀₂_sq
      dec.hP₀₁_herm dec.hP₀₂_herm dec.hP₀_orth dec.hComp1 dec.hComp2 dec.hP01_P1_P02
      hPushE1 hPushE2 hHE1 hHE2 hc1_ne hAnn1
  · exact hContra x₂ y₂ x₁ y₁ hE2 hE1 hNeComp.symm Finset.subset_union_right Finset.subset_union_left
      dec.P₀₂ dec.P₁₂ dec.P₀₁ dec.P₁₁ dec.c₂ dec.c₁ (add_comm _ _) dec.hP₀₂_sq dec.hP₀₁_sq
      dec.hP₀₂_herm dec.hP₀₁_herm hP02_P01 dec.hComp2 dec.hComp1
      (by have h := congrArg Matrix.conjTranspose dec.hP01_P1_P02
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, dec.hP₀₁_herm.eq, dec.hP₀₂_herm.eq,
            hP1_herm.eq, Matrix.conjTranspose_zero, ← Matrix.mul_assoc] at h; exact h)
      hPushE2 hPushE1 hHE2 hHE1 hc2_ne (fun F hF hS e₁ e₂ h1 h2 => hAnn2 F hF hS e₂ e₁ h2 h1)

end SixBirdsQGGR.Verdict.G16Cell1Dev
